const express = require('express');
const { WebSocketServer } = require('ws');
const http = require('http');
const path = require('path');

const app = express();
const server = http.createServer(app);
const wss = new WebSocketServer({ server });

app.get('/', (req, res) => res.sendFile(path.join(__dirname, 'index.html')));
app.get('/admin_plz_no_one_open', (req, res) => res.sendFile(path.join(__dirname, 'admin.html')));

// ═══════════════════════════════════════════════════════════════════════════════
// ALGORITHM 1 — Optimal strategy for binary bets
// ═══════════════════════════════════════════════════════════════════════════════

// Single step: given current state (a,b), a binary bet, and remaining depth d
// Returns updated (a, b) and the next odds r
function alg1Step(a, b, bet, d) {
  if (bet === 0) {
    // Bet on Team 0: Team 0 budget (a) updates, Team 1 budget (b) unchanged
    // new_a = f_d(b) = d * (b - (d-1)) / (b - d)
    a = d * (b - (d - 1)) / (b - d);
  } else {
    // Bet on Team 1: Team 1 budget (b) updates, Team 0 budget (a) unchanged
    // new_b = f_d(a) = d * (a - (d-1)) / (a - d)
    b = d * (a - (d - 1)) / (a - d);
  }

  // Next odds: r = 1 / (b - b_plus)
  // where b_plus = what b would become if next bet is on Team 1
  let r;
  if (d > 1) {
    const dn = d - 1;
    const bPlus = dn * (a - (dn - 1)) / (a - dn);
    r = 1.0 / (b - bPlus);
  } else if (d === 1) {
    r = 1.0 / b;
  } else {
    r = 0.5;
  }

  return { a, b, r: clamp(r, 1e-6, 1 - 1e-6) };
}

// ═══════════════════════════════════════════════════════════════════════════════
// ALGORITHM 2 — Monte Carlo extension for fractional bets
// ═══════════════════════════════════════════════════════════════════════════════

// One Monte Carlo step: given N parallel Algorithm 1 states,
// a fractional bet q, and remaining depth d, return updated states + averaged odds
function alg2Step(mcStates, q, d, N) {
  const newStates = [];
  const copyOdds = [];

  for (let j = 0; j < N; j++) {
    const { a, b } = mcStates[j];
    // Binarise: each copy flips its own coin
    const coin = Math.random() < q ? 1 : 0;
    const result = alg1Step(a, b, coin, d);
    newStates.push({ a: result.a, b: result.b });
    copyOdds.push(result.r);
  }

  const rAvg = copyOdds.reduce((s, r) => s + r, 0) / N;
  return {
    newStates,
    r: clamp(rAvg, 1e-6, 1 - 1e-6),
    // Also return spread for admin diagnostics
    rMin: Math.min(...copyOdds),
    rMax: Math.max(...copyOdds),
    rStd: std(copyOdds),
  };
}

// ═══════════════════════════════════════════════════════════════════════════════
// GAME STATE
// ═══════════════════════════════════════════════════════════════════════════════

const STARTING_BALANCE = 100;
const MC_COPIES = 500;

let game = {
  phase: 'waiting',    // waiting | betting | declaring | finished
  T: 10,
  currentRound: 0,
  overround: 1.10,
  currentOdds: 0.5,
  rounds: [],          // completed round records
  roundBets: [],       // bets placed in current open round
  mcStates: null,      // N Algorithm 1 states for Monte Carlo
  winner: null,
};

let users = {};       // id -> user object
let nextId = 1;

// ═══════════════════════════════════════════════════════════════════════════════
// USER MANAGEMENT
// ═══════════════════════════════════════════════════════════════════════════════

function createUser(ws, name) {
  const id = `u${nextId++}`;
  users[id] = {
    id, name, ws,
    balance: STARTING_BALANCE,
    roundBet: null,     // bet placed in current round (or null)
    history: [],        // [{round, team, amount, payout}]
    stats: { won: 0, lost: 0, profit: 0 },
  };
  return id;
}

function removeUser(id) {
  const name = users[id]?.name;
  delete users[id];
  return name;
}

// ═══════════════════════════════════════════════════════════════════════════════
// GAME ACTIONS
// ═══════════════════════════════════════════════════════════════════════════════

function startGame(T, overround) {
  const Lstar = T + Math.sqrt(T);
  game = {
    phase: 'betting',
    T,
    currentRound: 1,
    overround,
    currentOdds: 0.5,
    rounds: [],
    roundBets: [],
    mcStates: Array.from({ length: MC_COPIES }, () => ({ a: Lstar, b: Lstar })),
    winner: null,
  };
  // Reset round bets for all users
  Object.values(users).forEach(u => { u.roundBet = null; });
  broadcastAll();
  notify(`🎰 Game started! ${T} rounds, overround ${overround}. Round 1 is open.`);
}

function placeBet(userId, team, amount) {
  if (game.phase !== 'betting') return { error: 'Betting is not open right now' };
  const u = users[userId];
  if (!u) return { error: 'User not found' };
  if (u.roundBet) return { error: 'You already bet this round' };
  if (typeof amount !== 'number' || amount <= 0) return { error: 'Invalid amount' };
  if (amount > u.balance) return { error: `Insufficient balance ($${u.balance.toFixed(2)} available)` };
  if (team !== 0 && team !== 1) return { error: 'Invalid team' };

  u.balance -= amount;
  u.roundBet = { team, amount };
  game.roundBets.push({ userId, team, amount });

  broadcastAll();
  return { ok: true, balance: u.balance };
}

function closeRound() {
  if (game.phase !== 'betting') return { error: 'Not in betting phase' };

  const bets   = game.roundBets;
  const totalPot = bets.reduce((s, b) => s + b.amount, 0);
  const t1Total  = bets.filter(b => b.team === 1).reduce((s, b) => s + b.amount, 0);
  const t0Total  = totalPot - t1Total;
  const q = totalPot > 0 ? t1Total / totalPot : 0.5;

  // Remaining depth after this round
  const d = game.T - game.currentRound;

  // Run Algorithm 2 to get next odds
  let nextOdds = 0.5, diagnostics = {};
  if (d >= 1 && game.mcStates) {
    const result = alg2Step(game.mcStates, q, d, MC_COPIES);
    game.mcStates = result.newStates;
    nextOdds = result.r;
    diagnostics = { rMin: result.rMin, rMax: result.rMax, rStd: result.rStd };
  }

  // Record completed round
  game.rounds.push({
    round: game.currentRound,
    r: game.currentOdds,     // odds that were ACTIVE this round
    q,
    totalPot, t0Total, t1Total,
    betCount: bets.length,
    nextOdds,
    diagnostics,
    bets: bets.map(b => ({
      userId: b.userId,
      name: users[b.userId]?.name || '?',
      team: b.team,
      amount: b.amount,
    })),
  });

  // Advance state
  game.currentRound++;
  game.roundBets = [];
  Object.values(users).forEach(u => { u.roundBet = null; });

  if (game.currentRound > game.T) {
    game.phase = 'declaring';
    game.currentOdds = nextOdds;
    broadcastAll();
    notify(`✅ All ${game.T} rounds complete. Admin is declaring the winner...`);
  } else {
    game.currentOdds = nextOdds;
    game.phase = 'betting';
    broadcastAll();
    const d0 = (1 / (game.overround * (1 - nextOdds))).toFixed(3);
    const d1 = (1 / (game.overround * nextOdds)).toFixed(3);
    notify(`🔄 Round ${game.currentRound - 1} closed. Round ${game.currentRound} open. New odds → T0: ${d0}x  T1: ${d1}x`);
  }

  return { ok: true };
}

function declareWinner(winningTeam) {
  if (game.phase !== 'declaring' && game.phase !== 'betting') {
    return { error: 'Cannot declare winner in current phase' };
  }
  game.winner = winningTeam;
  game.phase = 'finished';

  // Compute payouts for each bet in each round
  const payouts = {};  // userId -> total payout
  Object.keys(users).forEach(id => { payouts[id] = 0; });

  game.rounds.forEach(round => {
    round.bets.forEach(bet => {
      if (bet.team === winningTeam) {
        const decOdds = winningTeam === 1
          ? 1 / (game.overround * round.r)
          : 1 / (game.overround * (1 - round.r));
        const payout = bet.amount * decOdds;
        payouts[bet.userId] = (payouts[bet.userId] || 0) + payout;
      }
    });
  });

  // Apply payouts and update stats
  Object.entries(payouts).forEach(([id, payout]) => {
    const u = users[id];
    if (!u) return;
    u.balance += payout;
    if (payout > 0) {
      u.stats.won++;
      u.stats.profit += payout;
    }
  });

  // Update history for each user
  game.rounds.forEach(round => {
    round.bets.forEach(bet => {
      const u = users[bet.userId];
      if (!u) return;
      const payout = (bet.team === winningTeam)
        ? bet.amount * (winningTeam === 1
            ? 1 / (game.overround * round.r)
            : 1 / (game.overround * (1 - round.r)))
        : 0;
      u.history.push({
        round: round.round,
        team: bet.team,
        amount: bet.amount,
        payout,
        won: bet.team === winningTeam,
      });
      if (payout === 0) u.stats.lost++;
    });
  });

  broadcastAll();

  // Send personalised result to each user
  Object.values(users).forEach(u => {
    send(u.ws, {
      type: 'result',
      winner: winningTeam,
      payout: payouts[u.id] || 0,
      balance: u.balance,
    });
  });

  notify(`🏆 Team ${winningTeam === 0 ? '0 (Blue)' : '1 (Red)'} wins! Payouts distributed.`);
  return { ok: true };
}

function resetGame() {
  game = {
    phase: 'waiting',
    T: 10,
    currentRound: 0,
    overround: 1.10,
    currentOdds: 0.5,
    rounds: [],
    roundBets: [],
    mcStates: null,
    winner: null,
  };
  Object.values(users).forEach(u => {
    u.balance = STARTING_BALANCE;
    u.roundBet = null;
    u.history = [];
    u.stats = { won: 0, lost: 0, profit: 0 };
  });
  broadcastAll();
  notify('🔁 Game reset. Everyone restored to $100.');
}

// ═══════════════════════════════════════════════════════════════════════════════
// STATE SERIALISATION
// ═══════════════════════════════════════════════════════════════════════════════

function getLstar() { return game.T + Math.sqrt(game.T); }
function getMinGamma() { return 1 + 1 / Math.sqrt(game.T); }

function getLossFactors() {
  let lT0 = 0, lT1 = 0;
  game.rounds.forEach(r => {
    if (r.totalPot > 0) {
      lT0 += (1 - r.q) / (1 - r.r);
      lT1 += r.q / r.r;
    }
  });
  return { lT0, lT1 };
}

function publicGameState() {
  const { lT0, lT1 } = getLossFactors();
  const Lstar = getLstar();
  return {
    phase: game.phase,
    T: game.T,
    currentRound: game.currentRound,
    overround: game.overround,
    currentOdds: game.currentOdds,
    decOdds0: 1 / (game.overround * (1 - game.currentOdds)),
    decOdds1: 1 / (game.overround * game.currentOdds),
    rounds: game.rounds,
    roundBets: game.roundBets.map(b => ({
      userId: b.userId,
      name: users[b.userId]?.name || '?',
      team: b.team,
      amount: b.amount,
    })),
    winner: game.winner,
    Lstar,
    minGamma: getMinGamma(),
    lT0, lT1,
    worstLoss: Math.max(lT0, lT1),
    // Estimated profit if game ended now
    collected: (game.currentRound > 0 ? game.currentRound - 1 : 0),
    users: Object.values(users).map(u => ({
      id: u.id,
      name: u.name,
      balance: +u.balance.toFixed(2),
      roundBet: u.roundBet,
      stats: u.stats,
      history: u.history,
    })),
  };
}

// ═══════════════════════════════════════════════════════════════════════════════
// BROADCAST HELPERS
// ═══════════════════════════════════════════════════════════════════════════════

function send(ws, msg) {
  if (ws && ws.readyState === 1) ws.send(JSON.stringify(msg));
}

function broadcastAll() {
  const base = publicGameState();
  Object.values(users).forEach(u => {
    send(u.ws, {
      type: 'state',
      state: {
        ...base,
        myBalance: +u.balance.toFixed(2),
        myRoundBet: u.roundBet,
        myHistory: u.history,
      },
    });
  });
  // Send to admin connections
  adminSockets.forEach(ws => {
    send(ws, { type: 'state', state: base });
  });
}

function notify(message) {
  const msg = JSON.stringify({ type: 'notify', message, ts: Date.now() });
  Object.values(users).forEach(u => {
    if (u.ws.readyState === 1) u.ws.send(msg);
  });
  adminSockets.forEach(ws => {
    if (ws.readyState === 1) ws.send(msg);
  });
}

const adminSockets = new Set();

// ═══════════════════════════════════════════════════════════════════════════════
// WEBSOCKET HANDLER
// ═══════════════════════════════════════════════════════════════════════════════

wss.on('connection', (ws) => {
  let userId = null;
  let isAdmin = false;

  ws.on('message', (raw) => {
    let msg;
    try { msg = JSON.parse(raw.toString()); } catch { return; }

    // ── JOIN ──────────────────────────────────────────────────────────────────
    if (msg.type === 'join') {
      if (msg.name === 'admin') {
        isAdmin = true;
        adminSockets.add(ws);
        send(ws, { type: 'admin_ok', state: publicGameState() });
        return;
      }
      const name = (msg.name || 'Anonymous').slice(0, 24);
      userId = createUser(ws, name);
      const u = users[userId];
      send(ws, {
        type: 'welcome',
        userId,
        balance: u.balance,
        state: {
          ...publicGameState(),
          myBalance: u.balance,
          myRoundBet: null,
          myHistory: [],
        },
      });
      broadcastAll();
      notify(`👤 ${name} joined with $${STARTING_BALANCE}`);
      return;
    }

    // ── USER: PLACE BET ───────────────────────────────────────────────────────
    if (msg.type === 'bet') {
      if (!userId) { send(ws, { type: 'error', error: 'Not joined' }); return; }
      const result = placeBet(userId, msg.team, msg.amount);
      send(ws, { type: 'bet_ack', ...result });
      return;
    }

    // ── ADMIN COMMANDS ────────────────────────────────────────────────────────
    if (!isAdmin) return;

    if (msg.type === 'admin_start') {
      const T = Math.max(2, Math.min(100, parseInt(msg.T) || 10));
      const ov = Math.max(1.01, parseFloat(msg.overround) || 1.10);
      startGame(T, ov);
    }
    if (msg.type === 'admin_close_round') {
      const result = closeRound();
      send(ws, { type: 'close_ack', ...result });
    }
    if (msg.type === 'admin_declare') {
      const result = declareWinner(msg.team);
      send(ws, { type: 'declare_ack', ...result });
    }
    if (msg.type === 'admin_reset') {
      resetGame();
    }
    if (msg.type === 'get_state') {
      send(ws, { type: 'state', state: publicGameState() });
    }
  });

  ws.on('close', () => {
    adminSockets.delete(ws);
    if (userId) {
      const name = removeUser(userId);
      if (name) {
        notify(`👋 ${name} disconnected`);
        broadcastAll();
      }
    }
  });
});

// ═══════════════════════════════════════════════════════════════════════════════
// UTILS
// ═══════════════════════════════════════════════════════════════════════════════

function clamp(x, lo, hi) { return Math.max(lo, Math.min(hi, x)); }
function std(arr) {
  if (arr.length < 2) return 0;
  const m = arr.reduce((s, x) => s + x, 0) / arr.length;
  return Math.sqrt(arr.reduce((s, x) => s + (x - m) ** 2, 0) / arr.length);
}

// ═══════════════════════════════════════════════════════════════════════════════
// START
// ═══════════════════════════════════════════════════════════════════════════════

const PORT = process.env.PORT || 3000;
server.listen(PORT, () => {
  console.log(`\n  ████████╗██╗  ██╗███████╗    ██████╗  ██████╗  ██████╗ ██╗  ██╗`);
  console.log(`  ╚══██╔══╝██║  ██║██╔════╝    ██╔══██╗██╔═══██╗██╔═══██╗██║ ██╔╝`);
  console.log(`     ██║   ███████║█████╗      ██████╔╝██║   ██║██║   ██║█████╔╝ `);
  console.log(`     ██║   ██╔══██║██╔══╝      ██╔══██╗██║   ██║██║   ██║██╔═██╗ `);
  console.log(`     ██║   ██║  ██║███████╗    ██████╔╝╚██████╔╝╚██████╔╝██║  ██╗`);
  console.log(`     ╚═╝   ╚═╝  ╚═╝╚══════╝    ╚═════╝  ╚═════╝  ╚═════╝ ╚═╝  ╚═╝\n`);
  console.log(`  Server:    http://localhost:${PORT}`);
  console.log(`  Users:     http://localhost:${PORT}/`);
  console.log(`  Admin:     http://localhost:${PORT}/admin.html`);
  console.log(`  Algorithm: Optimal Online Bookmaking (Bhatt, Ordentlich, Sabag 2025)\n`);
});
