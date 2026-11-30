# Carry floor-moment factorization (CRT carry identity)

A self-contained arithmetic identity for the Goldbach spatial/kernel estimates.

## Statement
Let Q = {q_1, ..., q_k} be distinct odd primes, k >= 2, and let N be coprime to N_Q = prod Q. For each q in Q fix the CRT basis A_q mod N_Q with A_q = 1 (mod q) and A_q = 0 (mod q') for q' != q. Define the residue weight

  omega_q(r) = 2 * [q | r] + [r = N mod q] + [r = -N mod q] - 4/q.

Then the carry moment factorizes:

  sum over r mod N_Q of floor( (sum_{q in Q} A_q (r mod q)) / N_Q ) * prod_{q in Q} omega_q(r mod q)
    = 2^(k-1) * prod_{q in Q} (1 - 2/q).

Companion r-moment (all k >= 1):

  sum over r mod N_Q of prod_{q in Q} omega_q(r mod q) = -N_Q * 2^(k-1) * prod_{q in Q} (1 - 2/q).

## Proof sketch (four elementary steps)
1. Linearize the floor: for k >= 2, sum_r S(r) * prod omega_q = 0 with S(r) = (sum A_q r_q) / N_Q, so K_Q = sum_r (S - floor S) * prod omega.
2. The fractional-part moment is the DFT of fhat(a) = -1/2 + (i/2) cot(pi a / N_Q) against the residue-weighted product; the q-factor depends only on a mod q, so the sum factors as prod_q (sum_{t mod q} omega_q(t) e(a t / q)).
3. The cot terms cancel in pairs a <-> N_Q - a, because the q-part sums are unchanged under a -> -a (omega_q is symmetric in the two residue classes r = +-N).
4. The surviving constant terms evaluate through the Ramanujan sum c_N(f) = mu(N/g) phi(N) / phi(N/g): each residue class contributes 2^(k-1) prod(1 - 2/q) times the class count.

Numerics: verified for k = 2..7 with random odd-prime sets and residues to <= 3e-12 (carry_verify.py, local workspace).

## Downstream use
The same class {0, +-2*6^-1} structure appears in the physical-space off-diagonal of the fourth-moment decomposition kappa = kappa_diag + kappa_off (see the companion PR note): kappa_diag_infinity = 2/C_2, layer/den = -0.571, delta_sec ~ -0.65 + 2.72/L, F_infinity ~ 1.35 (numerical, 10 blocks up to N = 2.4e7). This identity is proposed as a shared foundation module for the frontier-spatial-sinc-conjectures route; a registered gap request accompanies this note in research/proposals/carry-floor-moment-factorization-v1.json.

## Proposed Lean statement (foundation, real-valued)
Let Q be a finite set of distinct odd primes, N coprime to prod Q, NQ = Q.prod id, and define
  omega q r := 2 * (if q | r then 1 else 0) + (if Nat.mod r q = Nat.mod N q then 1 else 0)
             + (if Nat.mod r q = Nat.mod NQ (NQ - Nat.mod N q) then 1 else 0) - 4 / (q : Real).
Then
  (sum r in Finset.range NQ, prod q in Q, omega q r) = -(NQ : Real) * 2^(Q.card - 1) * prod q in Q, (1 - 2 / (q : Real)).

The floor version is the k >= 2 extension with the CRT basis sum, matching the statement above.
