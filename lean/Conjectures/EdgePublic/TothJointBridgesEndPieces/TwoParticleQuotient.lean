import Mathlib
import Conjectures.EdgePublic.TothPuncturedLatticeNashExtension
import Conjectures.EdgePublic.TothJointBridgesEndPieces.LayeredNetwork
import Conjectures.EdgePublic.TothJointBridgesEndPieces.DiscreteHeat
import Conjectures.EdgePublic.TothJointBridgesEndPieces.NashDecay
import Conjectures.EdgePublic.TothJointBridgesEndPieces.RWApproxCoupling
import Conjectures.EdgePublic.TothJointBridgesEndPieces.WalkMGF

/-!
# Two-Particle Relative-Displacement Nash Bound on the Periodic Torus

Proves a uniform pointwise upper bound on the relative displacement distribution
`Pr(X_h - Y_h = v) ≤ C_2p * h^(-d/2)` of two distinct particles evolved under the
interchange process over any contiguous round-aligned segment of `M` rounds (both forward
and backward in time), with constant `C_2p` independent of `diam(T)` and `L, N`:
- Quotient Markov chain on `QState d L = (Fin d → Bool) × {Δ : Tor d L // Δ ≠ 0}`
  tracking `(parity X_t, X_t - Y_t)`.
- Exact single-layer symmetry, laziness, and `p*(1-p)` fiberwise Dirichlet lower bound on
  each parity fiber `Tor d L \ {0}`.
- Box-killed 1-round dissipation, fiberwise punctured-lattice Nash (`|B| ≤ 1`) via
  `TothPuncturedLatticeNashExtension`, discrete Nash `L²` decay, midpoint Cauchy-Schwarz,
  and jump-count Chernoff box-exit control.
-/

namespace TothJBE

open scoped Matrix Classical

noncomputable section

/-! ## Section 1: Quotient State Space `QState` and Parity Algebra -/

/-- Quotient state `(parity x, x - y)` for two distinct particles `x ≠ y` on `Tor d L`. -/
abbrev QState (d L : ℕ) := (Fin d → Bool) × {Δ : Tor d L // Δ ≠ 0}

/-- Coordinatewise parity bit of a torus vertex (`true` iff odd). -/
def parityT {d L : ℕ} (x : Tor d L) : Fin d → Bool :=
  fun i => decide ((x i).val % 2 = 1)

/-- Quotient projection of a pair of distinct vertices `x ≠ y`. -/
def projQ {d L : ℕ} (x y : Tor d L) (hne : x ≠ y) : QState d L :=
  (parityT x, ⟨x - y, sub_ne_zero.mpr hne⟩)

/-- Canonical base vertex `x₀(p) ∈ {0, 1}^d` with parity `p`. -/
def repX {d L : ℕ} (p : Fin d → Bool) : Tor d L :=
  fun i => if p i then 1 else 0

/-- Canonical pair representative `(x₀(p), x₀(p) - Δ)` of a quotient state `q = (p, Δ)`. -/
def repQ {d L : ℕ} (q : QState d L) : Tor d L × Tor d L :=
  (repX q.1, repX q.1 - q.2.1)

lemma zmod_add_val_mod_two {L : ℕ} [NeZero L] (hL : Even L) (a b : ZMod L) :
    (a + b).val % 2 = (a.val + b.val) % 2 := by
  obtain ⟨k, hk⟩ := hL
  have h2dvd : 2 ∣ L := ⟨k, by omega⟩
  rw [ZMod.val_add, Nat.mod_mod_of_dvd _ h2dvd]

lemma zmod_sub_val_mod_two {L : ℕ} [NeZero L] (hL : Even L) (a b : ZMod L) :
    (a - b).val % 2 = (a.val + b.val) % 2 := by
  have h := zmod_add_val_mod_two hL (a - b) b
  rw [sub_add_cancel] at h
  omega

lemma parityT_repX {d L : ℕ} [NeZero L] (hL : Even L) (p : Fin d → Bool) :
    parityT (L := L) (repX p) = p := by
  obtain ⟨k, hk⟩ := hL
  have hLpos : 0 < L := NeZero.pos L
  have hL2 : 1 < L := by omega
  funext i; unfold parityT repX
  cases h : p i
  · simp
  · simp only [ite_true]
    have hv : (1 : ZMod L).val = 1 := by
      rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt hL2]
    rw [hv]; simp

lemma repQ_ne {d L : ℕ} (q : QState d L) : (repQ q).1 ≠ (repQ q).2 := by
  intro h; dsimp only [repQ] at h
  apply q.2.2
  have h1 := congrArg (fun z => repX (L := L) q.1 - z) h
  simpa using h1.symm

lemma projQ_repQ {d L : ℕ} [NeZero L] (hL : Even L) (q : QState d L) :
    projQ (repQ q).1 (repQ q).2 (repQ_ne q) = q := by
  apply Prod.ext
  · exact parityT_repX hL q.1
  · apply Subtype.ext; dsimp only [projQ, repQ]; ring

lemma isAnchor_eq_of_parityT {d L : ℕ} {x₁ x₂ : Tor d L} (hp : parityT x₁ = parityT x₂)
    (m : Fin (2 * d)) : isAnchor m x₁ = isAnchor m x₂ := by
  unfold isAnchor
  have hi := congrFun hp (mdir m)
  dsimp only [parityT] at hi
  have h1 := Nat.mod_two_eq_zero_or_one (x₁ (mdir m)).val
  have h2 := Nat.mod_two_eq_zero_or_one (x₂ (mdir m)).val
  have hm : mpar m = 0 ∨ mpar m = 1 := by unfold mpar; omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all

lemma mate_sub_self_eq_of_parityT {d L : ℕ} {x₁ x₂ : Tor d L} (hp : parityT x₁ = parityT x₂)
    (m : Fin (2 * d)) : mate m x₁ - x₁ = mate m x₂ - x₂ := by
  unfold mate; rw [isAnchor_eq_of_parityT hp m]
  cases isAnchor m x₂ <;> simp only [ite_true, Bool.false_eq_true, ite_false]
  · funext i; by_cases hi : i = mdir m
    · subst hi; simp [prevT]
    · simp [prevT, hi]
  · funext i; by_cases hi : i = mdir m
    · subst hi; simp [stepT]
    · simp [stepT, hi]

lemma parityT_mate_eq_of_parityT {d L : ℕ} [NeZero L] (hL : Even L)
    {x₁ x₂ : Tor d L} (hp : parityT x₁ = parityT x₂) (m : Fin (2 * d)) :
    parityT (mate m x₁) = parityT (mate m x₂) := by
  funext i; unfold parityT
  have hi := congrFun hp i; dsimp only [parityT] at hi
  have h1 := Nat.mod_two_eq_zero_or_one (x₁ i).val
  have h2 := Nat.mod_two_eq_zero_or_one (x₂ i).val
  have hmod : (x₁ i).val % 2 = (x₂ i).val % 2 := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all
  unfold mate; rw [isAnchor_eq_of_parityT hp m]
  by_cases hid : i = mdir m
  · subst hid
    cases isAnchor m x₂ <;> simp only [ite_true, Bool.false_eq_true, ite_false, stepT, prevT, Function.update_self]
    · rw [zmod_sub_one_val_mod_two hL, zmod_sub_one_val_mod_two hL, hmod]
    · rw [zmod_add_one_val_mod_two hL, zmod_add_one_val_mod_two hL, hmod]
  · cases isAnchor m x₂ <;> simp [stepT, prevT, hid, hmod]

lemma parityT_snd_eq_of_projQ {d L : ℕ} [NeZero L] (hL : Even L)
    {x₁ y₁ x₂ y₂ : Tor d L} (hp : parityT x₁ = parityT x₂) (hd : x₁ - y₁ = x₂ - y₂) :
    parityT y₁ = parityT y₂ := by
  funext i; unfold parityT
  have hy1 : y₁ i = x₁ i - (x₁ - y₁) i := by simp
  have hy2 : y₂ i = x₂ i - (x₂ - y₂) i := by simp
  rw [hy1, hy2, zmod_sub_val_mod_two hL, zmod_sub_val_mod_two hL, hd]
  have hi := congrFun hp i; dsimp only [parityT] at hi
  have h1 := Nat.mod_two_eq_zero_or_one (x₁ i).val
  have h2 := Nat.mod_two_eq_zero_or_one (x₂ i).val
  have hmod : (x₁ i).val % 2 = (x₂ i).val % 2 := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all
  simp [Nat.add_mod, hmod]

lemma mate_eq_iff_of_projQ {d L : ℕ} {x₁ y₁ x₂ y₂ : Tor d L}
    (hp : parityT x₁ = parityT x₂) (hd : x₁ - y₁ = x₂ - y₂) (m : Fin (2 * d)) :
    y₁ = mate m x₁ ↔ y₂ = mate m x₂ := by
  have hms := mate_sub_self_eq_of_parityT hp m
  constructor <;> intro h
  · have h1 : mate m x₁ - x₁ = -(x₁ - y₁) := by rw [← h]; abel
    rw [hms, hd] at h1
    have h2 := congrArg (· + x₂) h1
    simpa [sub_add_cancel, neg_sub] using h2.symm
  · have h1 : mate m x₂ - x₂ = -(x₂ - y₂) := by rw [← h]; abel
    rw [← hms, ← hd] at h1
    have h2 := congrArg (· + x₁) h1
    simpa [sub_add_cancel, neg_sub] using h2.symm

lemma projQ_step_congr {d L : ℕ} [NeZero L] (hL : Even L)
    {x₁ y₁ x₂ y₂ : Tor d L} (hp : parityT x₁ = parityT x₂) (hd : x₁ - y₁ = x₂ - y₂)
    (m : Fin (2 * d)) (bx by_ : Bool)
    (hne1 : (if bx then mate m x₁ else x₁) ≠ (if by_ then mate m y₁ else y₁))
    (hne2 : (if bx then mate m x₂ else x₂) ≠ (if by_ then mate m y₂ else y₂)) :
    projQ (if bx then mate m x₁ else x₁) (if by_ then mate m y₁ else y₁) hne1 =
    projQ (if bx then mate m x₂ else x₂) (if by_ then mate m y₂ else y₂) hne2 := by
  have hpy := parityT_snd_eq_of_projQ hL hp hd
  have hmx := mate_sub_self_eq_of_parityT hp m
  have hmy := mate_sub_self_eq_of_parityT hpy m
  apply Prod.ext
  · dsimp only [projQ]
    cases bx
    · exact hp
    · exact parityT_mate_eq_of_parityT hL hp m
  · apply Subtype.ext; dsimp only [projQ]
    cases bx <;> cases by_ <;> simp only [ite_true, Bool.false_eq_true, ite_false]
    · exact hd
    · linear_combination hd - hmy
    · linear_combination hd + hmx
    · linear_combination hd + hmx - hmy

/-! ## Section 2: Single-Matching Quotient Matrix `QMat`, Symmetry, and Fiberwise Dirichlet -/

/-- Whether the canonical pair `(x₀, y₀)` of `q` shares an edge of matching `m`. -/
def isSharedEdge {d L : ℕ} (m : Fin (2 * d)) (q : QState d L) : Prop :=
  (repQ q).2 = mate m (repQ q).1

/-- Single-matching quotient transition matrix `QMat m` on `QState d L`. -/
def QMat {d L N : ℕ} [NeZero L] (hL : Even L) (β : ℝ) (m : Fin (2 * d)) :
    Matrix (QState d L) (QState d L) ℝ := fun q' q =>
  let p := pEdge β N
  let x₀ := (repQ q).1
  let y₀ := (repQ q).2
  if hsh : y₀ = mate m x₀ then
    (if q' = q then 1 - p else 0) +
    (if q' = projQ y₀ x₀ (repQ_ne q).symm then p else 0)
  else
    have h01 : x₀ ≠ mate m y₀ := fun heq =>
      hsh (by rw [heq, mate_invol hL])
    have h10 : mate m x₀ ≠ y₀ := fun heq => hsh heq.symm
    have h11 : mate m x₀ ≠ mate m y₀ := fun heq => by
      have := congrArg (mate m) heq
      rw [mate_invol hL, mate_invol hL] at this
      exact repQ_ne q this
    (if q' = q then (1 - p) ^ 2 else 0) +
    (if q' = projQ x₀ (mate m y₀) h01 then p * (1 - p) else 0) +
    (if q' = projQ (mate m x₀) y₀ h10 then p * (1 - p) else 0) +
    (if q' = projQ (mate m x₀) (mate m y₀) h11 then p ^ 2 else 0)

lemma QMat_nonneg {d L N : ℕ} [NeZero L] (hL : Even L) {β : ℝ} (hβ : 0 < β) (hN : 0 < N)
    (m : Fin (2 * d)) (q' q : QState d L) : 0 ≤ QMat (N := N) hL β m q' q := by
  have hp0 : 0 ≤ pEdge β N := (pEdge_pos hβ hN).le
  have hp1 : 0 ≤ 1 - pEdge β N := sub_nonneg.mpr pEdge_lt_one.le
  unfold QMat; dsimp only
  split_ifs <;> positivity

lemma QMat_col_sum {d L N : ℕ} [NeZero L] (hL : Even L) (β : ℝ)
    (m : Fin (2 * d)) (q : QState d L) :
    ∑ q' : QState d L, QMat (N := N) hL β m q' q = 1 := by
  unfold QMat; dsimp only
  split_ifs
  · simp [Finset.sum_add_distrib]
  · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring

lemma QMat_diag_ge {d L N : ℕ} [NeZero L] (hL : Even L) {β : ℝ} (hβ : 0 < β) (hN : 0 < N)
    (m : Fin (2 * d)) (q : QState d L) :
    (1 - pEdge β N) ^ 2 ≤ QMat (N := N) hL β m q q := by
  have hp0 : 0 ≤ pEdge β N := (pEdge_pos hβ hN).le
  have hp1 : 0 ≤ 1 - pEdge β N := sub_nonneg.mpr pEdge_lt_one.le
  unfold QMat; dsimp only
  simp only [ite_true]
  split_ifs <;> nlinarith

lemma QMat_one_sub_diag_le {d L N : ℕ} [NeZero L] (hL : Even L) {β : ℝ} (hβ : 0 < β) (hN : 0 < N)
    (m : Fin (2 * d)) (q : QState d L) :
    1 - QMat (N := N) hL β m q q ≤ 2 * pEdge β N := by
  have h1 := QMat_diag_ge (N := N) hL hβ hN m q
  have hp0 : 0 ≤ pEdge β N := (pEdge_pos hβ hN).le
  nlinarith

/-- Helper: involutive pairing property for any of the 4 step patterns `(bx, by_)`. -/
private lemma projQ_step_invol {d L : ℕ} [NeZero L] (hL : Even L)
    (m : Fin (2 * d)) (q : QState d L) (bx by_ : Bool)
    (h1 : (if bx then mate m (repQ q).1 else (repQ q).1) ≠
          (if by_ then mate m (repQ q).2 else (repQ q).2))
    (h2 : (if bx then mate m (repQ (projQ _ _ h1)).1 else (repQ (projQ _ _ h1)).1) ≠
          (if by_ then mate m (repQ (projQ _ _ h1)).2 else (repQ (projQ _ _ h1)).2)) :
    projQ (if bx then mate m (repQ (projQ _ _ h1)).1 else (repQ (projQ _ _ h1)).1)
          (if by_ then mate m (repQ (projQ _ _ h1)).2 else (repQ (projQ _ _ h1)).2) h2 = q := by
  set q1 := projQ (if bx then mate m (repQ q).1 else (repQ q).1)
                  (if by_ then mate m (repQ q).2 else (repQ q).2) h1
  have hp : parityT (repQ q1).1 = parityT (if bx then mate m (repQ q).1 else (repQ q).1) :=
    parityT_repX hL q1.1
  have hd : (repQ q1).1 - (repQ q1).2 =
      (if bx then mate m (repQ q).1 else (repQ q).1) - (if by_ then mate m (repQ q).2 else (repQ q).2) := by
    dsimp only [repQ, q1, projQ]; ring
  have hinv_x : (if bx then mate m (if bx then mate m (repQ q).1 else (repQ q).1)
      else (if bx then mate m (repQ q).1 else (repQ q).1)) = (repQ q).1 := by
    cases bx <;> simp [mate_invol hL]
  have hinv_y : (if by_ then mate m (if by_ then mate m (repQ q).2 else (repQ q).2)
      else (if by_ then mate m (repQ q).2 else (repQ q).2)) = (repQ q).2 := by
    cases by_ <;> simp [mate_invol hL]
  have hne_inv : (if bx then mate m (if bx then mate m (repQ q).1 else (repQ q).1)
      else (if bx then mate m (repQ q).1 else (repQ q).1)) ≠
      (if by_ then mate m (if by_ then mate m (repQ q).2 else (repQ q).2)
      else (if by_ then mate m (repQ q).2 else (repQ q).2)) := by
    rw [hinv_x, hinv_y]; exact repQ_ne q
  rw [projQ_step_congr hL hp hd m bx by_ h2 hne_inv]
  have hpeq : projQ (if bx then mate m (if bx then mate m (repQ q).1 else (repQ q).1)
      else (if bx then mate m (repQ q).1 else (repQ q).1))
      (if by_ then mate m (if by_ then mate m (repQ q).2 else (repQ q).2)
      else (if by_ then mate m (repQ q).2 else (repQ q).2)) hne_inv =
      projQ (repQ q).1 (repQ q).2 (repQ_ne q) := by
    apply Prod.ext
    · dsimp only [projQ]; rw [hinv_x]
    · apply Subtype.ext; dsimp only [projQ]; rw [hinv_x, hinv_y]
  rw [hpeq, projQ_repQ hL]

lemma QMat_symm {d L N : ℕ} [NeZero L] (hL : Even L) (β : ℝ) (m : Fin (2 * d))
    (q' q : QState d L) : QMat (N := N) hL β m q' q = QMat (N := N) hL β m q q' := by
  have hsh_iff : ∀ (r : QState d L) (bx by_ : Bool)
      (h1 : (if bx then mate m (repQ r).1 else (repQ r).1) ≠
            (if by_ then mate m (repQ r).2 else (repQ r).2)),
      (bx = by_ ∨ (repQ r).2 ≠ mate m (repQ r).1) →
      ((repQ (projQ _ _ h1)).2 = mate m (repQ (projQ _ _ h1)).1 ↔ (repQ r).2 = mate m (repQ r).1) := by
    intro r bx by_ h1 hok
    set r1 := projQ (if bx then mate m (repQ r).1 else (repQ r).1)
                    (if by_ then mate m (repQ r).2 else (repQ r).2) h1
    have hp : parityT (repQ r1).1 = parityT (if bx then mate m (repQ r).1 else (repQ r).1) :=
      parityT_repX hL r1.1
    have hd : (repQ r1).1 - (repQ r1).2 =
        (if bx then mate m (repQ r).1 else (repQ r).1) - (if by_ then mate m (repQ r).2 else (repQ r).2) := by
      dsimp only [repQ, r1, projQ]; ring
    rw [mate_eq_iff_of_projQ hp hd m]
    cases bx <;> cases by_ <;> simp only [ite_true, Bool.false_eq_true, ite_false]
    · have hne : (repQ r).2 ≠ mate m (repQ r).1 := by rcases hok with h | h; exact absurd h (by decide); exact h
      have hne' : mate m (repQ r).2 ≠ mate m (repQ r).1 := fun heq => by
        have := congrArg (mate m) heq; rw [mate_invol hL, mate_invol hL] at this; exact (repQ_ne r) this.symm
      exact ⟨fun h => absurd h hne', fun h => absurd h hne⟩
    · have hne : (repQ r).2 ≠ mate m (repQ r).1 := by rcases hok with h | h; exact absurd h (by decide); exact h
      have hne' : (repQ r).2 ≠ mate m (mate m (repQ r).1) := by rw [mate_invol hL]; exact (repQ_ne r).symm
      exact ⟨fun h => absurd h hne', fun h => absurd h hne⟩
    · rw [mate_invol hL]
      exact ⟨fun h => by rw [← h, mate_invol hL], fun h => by rw [h, mate_invol hL]⟩
  -- Case split on whether `q` and `q'` are shared edges:
  unfold QMat; dsimp only
  by_cases hq : (repQ q).2 = mate m (repQ q).1 <;> by_cases hq' : (repQ q').2 = mate m (repQ q').1
  · rw [dite_eq_left_of_eq_true (eq_true hq), dite_eq_left_of_eq_true (eq_true hq')]
    have hsw : (q' = projQ (repQ q).2 (repQ q).1 (repQ_ne q).symm) ↔
        (q = projQ (repQ q').2 (repQ q').1 (repQ_ne q').symm) := by
      have hinv : ∀ (r : QState d L) (hr : (repQ r).2 = mate m (repQ r).1),
          projQ (repQ (projQ (repQ r).2 (repQ r).1 (repQ_ne r).symm)).2
                (repQ (projQ (repQ r).2 (repQ r).1 (repQ_ne r).symm)).1
                (repQ_ne _).symm = r := by
        intro r hr
        have h1 : (if true then mate m (repQ r).1 else (repQ r).1) = (repQ r).2 := by simp [hr]
        have h2 : (if true then mate m (repQ r).2 else (repQ r).2) = (repQ r).1 := by simp [hr, mate_invol hL]
        have hne1 : (if true then mate m (repQ r).1 else (repQ r).1) ≠
            (if true then mate m (repQ r).2 else (repQ r).2) := by rw [h1, h2]; exact (repQ_ne r).symm
        have hqeq : projQ (repQ r).2 (repQ r).1 (repQ_ne r).symm = projQ _ _ hne1 := by
          apply Prod.ext
          · dsimp only [projQ]; rw [h1]
          · apply Subtype.ext; dsimp only [projQ]; rw [h1, h2]
        have hr' : (repQ (projQ _ _ hne1)).2 = mate m (repQ (projQ _ _ hne1)).1 :=
          (hsh_iff r true true hne1 (Or.inl rfl)).mpr hr
        have hne2 : (if true then mate m (repQ (projQ _ _ hne1)).1 else (repQ (projQ _ _ hne1)).1) ≠
            (if true then mate m (repQ (projQ _ _ hne1)).2 else (repQ (projQ _ _ hne1)).2) := by
          simp only [ite_true]; intro heq; have := congrArg (mate m) heq
          rw [mate_invol hL, mate_invol hL] at this; exact repQ_ne _ this
        have h1_rep : (repQ (projQ (repQ r).2 (repQ r).1 (repQ_ne r).symm)).2 =
            mate m (repQ (projQ _ _ hne1)).1 := by rw [hqeq, hr']
        have h2_rep : (repQ (projQ (repQ r).2 (repQ r).1 (repQ_ne r).symm)).1 =
            mate m (repQ (projQ _ _ hne1)).2 := by rw [hqeq, hr', mate_invol hL]
        have hfin := projQ_step_invol hL m r true true hne1 hne2
        calc projQ (repQ (projQ (repQ r).2 (repQ r).1 (repQ_ne r).symm)).2
                   (repQ (projQ (repQ r).2 (repQ r).1 (repQ_ne r).symm)).1
                   (repQ_ne _).symm
            = projQ (if true then mate m (repQ (projQ _ _ hne1)).1 else (repQ (projQ _ _ hne1)).1)
                    (if true then mate m (repQ (projQ _ _ hne1)).2 else (repQ (projQ _ _ hne1)).2) hne2 := by
              apply Prod.ext
              · change parityT (repQ (projQ (repQ r).2 (repQ r).1 (repQ_ne r).symm)).2 =
                    parityT (if true then mate m (repQ (projQ _ _ hne1)).1 else (repQ (projQ _ _ hne1)).1)
                rw [h1_rep]; simp only [ite_true]
              · apply Subtype.ext
                change (repQ (projQ (repQ r).2 (repQ r).1 (repQ_ne r).symm)).2 -
                    (repQ (projQ (repQ r).2 (repQ r).1 (repQ_ne r).symm)).1 =
                    (if true then mate m (repQ (projQ _ _ hne1)).1 else (repQ (projQ _ _ hne1)).1) -
                    (if true then mate m (repQ (projQ _ _ hne1)).2 else (repQ (projQ _ _ hne1)).2)
                rw [h1_rep, h2_rep]; simp only [ite_true]
          _ = r := hfin
      constructor <;> intro h
      · rw [h]; exact (hinv q hq).symm
      · rw [h]; exact (hinv q' hq').symm
    have hdiag : (q' = q) ↔ (q = q') := eq_comm
    simp [hdiag, hsw]
  · rw [dite_eq_left_of_eq_true (eq_true hq), dite_eq_right_of_eq_false (eq_false hq')]
    have hne : q' ≠ q := fun h => hq' (h ▸ hq)
    have hsw : q' ≠ projQ (repQ q).2 (repQ q).1 (repQ_ne q).symm := by
      intro heq; apply hq'; rw [heq]
      have h1 : (if true then mate m (repQ q).1 else (repQ q).1) = (repQ q).2 := by simp [hq]
      have h2 : (if true then mate m (repQ q).2 else (repQ q).2) = (repQ q).1 := by simp [hq, mate_invol hL]
      have hne1 : (if true then mate m (repQ q).1 else (repQ q).1) ≠
          (if true then mate m (repQ q).2 else (repQ q).2) := by rw [h1, h2]; exact (repQ_ne q).symm
      have hqeq : projQ (repQ q).2 (repQ q).1 (repQ_ne q).symm = projQ _ _ hne1 := by
        apply Prod.ext
        · dsimp only [projQ]; rw [h1]
        · apply Subtype.ext; dsimp only [projQ]; rw [h1, h2]
      rw [hqeq]; exact (hsh_iff q true true hne1 (Or.inl rfl)).mpr hq
    have h01 : q ≠ projQ (repQ q').1 (mate m (repQ q').2) (fun heq => hq' (by rw [heq, mate_invol hL])) := by
      intro heq; have hsh' := (hsh_iff q' false true _ (Or.inr hq')).mp (heq ▸ hq); exact hq' hsh'
    have h10 : q ≠ projQ (mate m (repQ q').1) (repQ q').2 (fun heq => hq' heq.symm) := by
      intro heq; have hsh' := (hsh_iff q' true false _ (Or.inr hq')).mp (heq ▸ hq); exact hq' hsh'
    have h11 : q ≠ projQ (mate m (repQ q').1) (mate m (repQ q').2) (fun heq => by
        have := congrArg (mate m) heq; rw [mate_invol hL, mate_invol hL] at this; exact repQ_ne q' this) := by
      intro heq; have hsh' := (hsh_iff q' true true _ (Or.inl rfl)).mp (heq ▸ hq); exact hq' hsh'
    simp [hne, hne.symm, hsw, h01, h10, h11]
  · rw [dite_eq_right_of_eq_false (eq_false hq), dite_eq_left_of_eq_true (eq_true hq')]
    have hne : q' ≠ q := fun h => hq (h.symm ▸ hq')
    have hsw : q ≠ projQ (repQ q').2 (repQ q').1 (repQ_ne q').symm := by
      intro heq; apply hq; rw [heq]
      have h1 : (if true then mate m (repQ q').1 else (repQ q').1) = (repQ q').2 := by simp [hq']
      have h2 : (if true then mate m (repQ q').2 else (repQ q').2) = (repQ q').1 := by simp [hq', mate_invol hL]
      have hne1 : (if true then mate m (repQ q').1 else (repQ q').1) ≠
          (if true then mate m (repQ q').2 else (repQ q').2) := by rw [h1, h2]; exact (repQ_ne q').symm
      have hqeq : projQ (repQ q').2 (repQ q').1 (repQ_ne q').symm = projQ _ _ hne1 := by
        apply Prod.ext
        · dsimp only [projQ]; rw [h1]
        · apply Subtype.ext; dsimp only [projQ]; rw [h1, h2]
      rw [hqeq]; exact (hsh_iff q' true true hne1 (Or.inl rfl)).mpr hq'
    have h01 : q' ≠ projQ (repQ q).1 (mate m (repQ q).2) (fun heq => hq (by rw [heq, mate_invol hL])) := by
      intro heq; have hsh' := (hsh_iff q false true _ (Or.inr hq)).mp (heq ▸ hq'); exact hq hsh'
    have h10 : q' ≠ projQ (mate m (repQ q).1) (repQ q).2 (fun heq => hq heq.symm) := by
      intro heq; have hsh' := (hsh_iff q true false _ (Or.inr hq)).mp (heq ▸ hq'); exact hq hsh'
    have h11 : q' ≠ projQ (mate m (repQ q).1) (mate m (repQ q).2) (fun heq => by
        have := congrArg (mate m) heq; rw [mate_invol hL, mate_invol hL] at this; exact repQ_ne q this) := by
      intro heq; have hsh' := (hsh_iff q true true _ (Or.inl rfl)).mp (heq ▸ hq'); exact hq hsh'
    simp [hne, hne.symm, hsw, h01, h10, h11]
  · rw [dite_eq_right_of_eq_false (eq_false hq), dite_eq_right_of_eq_false (eq_false hq')]
    have hiff_pat : ∀ (bx by_ : Bool)
        (h1 : (if bx then mate m (repQ q).1 else (repQ q).1) ≠
              (if by_ then mate m (repQ q).2 else (repQ q).2))
        (h2 : (if bx then mate m (repQ q').1 else (repQ q').1) ≠
              (if by_ then mate m (repQ q').2 else (repQ q').2)),
        (q' = projQ _ _ h1) ↔ (q = projQ _ _ h2) := by
      intro bx by_ h1 h2
      constructor <;> intro heq
      · subst heq; exact (projQ_step_invol hL m q bx by_ h1 h2).symm
      · subst heq; exact (projQ_step_invol hL m q' bx by_ h2 h1).symm
    have h00 : (q' = q) ↔ (q = q') := eq_comm
    have h01 := hiff_pat false true
      (by simp only [Bool.false_eq_true, ite_false, ite_true]; exact fun heq => hq (by rw [heq, mate_invol hL]))
      (by simp only [Bool.false_eq_true, ite_false, ite_true]; exact fun heq => hq' (by rw [heq, mate_invol hL]))
    have h10 := hiff_pat true false
      (by simp only [Bool.false_eq_true, ite_false, ite_true]; exact fun heq => hq heq.symm)
      (by simp only [Bool.false_eq_true, ite_false, ite_true]; exact fun heq => hq' heq.symm)
    have h11 := hiff_pat true true
      (by simp only [ite_true]; exact fun heq => by have := congrArg (mate m) heq; rw [mate_invol hL, mate_invol hL] at this; exact repQ_ne q this)
      (by simp only [ite_true]; exact fun heq => by have := congrArg (mate m) heq; rw [mate_invol hL, mate_invol hL] at this; exact repQ_ne q' this)
    simp only [Bool.false_eq_true, ite_false, ite_true] at h01 h10 h11
    simp [h00, h01, h10, h11]

/-- Key fiberwise edge lower bound: for any parity `p`, direction `i`, and edge `(Δ, stepT Δ i)`
in `Tor d L \ {0}`, there is a unique matching `m ∈ {2*i, 2*i+1}` with
`QMat m (p, stepT Δ i) (p, Δ) ≥ pEdge * (1 - pEdge)`. -/
lemma QMat_fiber_edge_ge {d L N : ℕ} [NeZero L] (hL : Even L) {β : ℝ} (hβ : 0 < β) (hN : 0 < N)
    (p : Fin d → Bool) (i : Fin d) {Δ : Tor d L} (hΔ : Δ ≠ 0) (hΔ' : stepT Δ i ≠ 0) :
    let m : Fin (2 * d) := ⟨2 * i.val + ((repX (L := L) p - stepT Δ i) i).val % 2, by omega⟩
    pEdge β N * (1 - pEdge β N) ≤
      QMat (N := N) hL β m (p, ⟨stepT Δ i, hΔ'⟩) (p, ⟨Δ, hΔ⟩) := by
  intro m
  have hmdir : mdir m = i := by apply Fin.ext; dsimp only [mdir, m]; omega
  have hmpar : mpar m = ((repX (L := L) p - stepT Δ i) i).val % 2 := by dsimp only [mpar, m]; omega
  let x₀ := repX (L := L) p
  let y₀ := x₀ - Δ
  let y' := x₀ - stepT Δ i
  have hy'_eq : y' = prevT y₀ i := by
    funext j; by_cases hj : j = i
    · subst hj; simp [y', y₀, stepT, prevT]; ring
    · simp [y', y₀, stepT, prevT, hj]
  have hstep_y' : stepT y' i = y₀ := by rw [hy'_eq, stepT_prevT]
  have hanch_y' : isAnchor m y' = true := by
    unfold isAnchor; rw [hmdir, hmpar]; simp [y', x₀]
  have hmate_y' : mate m y' = y₀ := by
    unfold mate; rw [hanch_y', hmdir]; simp [hstep_y']
  have hmate_y0 : mate m y₀ = y' := by rw [← hmate_y', mate_invol hL]
  have hnot_sh : y₀ ≠ mate m x₀ := by
    intro h
    have h1 := congrArg (mate m) h
    rw [mate_invol hL, hmate_y0] at h1
    exact hΔ' (by dsimp only [y'] at h1; linear_combination -h1)
  let q0 : QState d L := (p, ⟨Δ, hΔ⟩)
  let q1 : QState d L := (p, ⟨stepT Δ i, hΔ'⟩)
  have hnot_sh_rep : (repQ q0).2 ≠ mate m (repQ q0).1 := hnot_sh
  have hq'_eq : q1 = projQ (repQ q0).1 (mate m (repQ q0).2)
      (fun heq => hnot_sh_rep (by rw [heq, mate_invol hL])) := by
    apply Prod.ext
    · exact (parityT_repX hL p).symm
    · apply Subtype.ext; dsimp only [projQ, q0, q1, repQ]; change stepT Δ i = x₀ - mate m y₀
      rw [hmate_y0]; dsimp only [y']; ring
  have hp0 : 0 ≤ pEdge β N := (pEdge_pos hβ hN).le
  have hp1 : 0 ≤ 1 - pEdge β N := sub_nonneg.mpr pEdge_lt_one.le
  change _ ≤ QMat (N := N) hL β m q1 q0
  unfold QMat; dsimp only
  rw [dite_eq_right_of_eq_false (eq_false hnot_sh_rep)]
  have hterm : (if q1 = projQ (repQ q0).1 (mate m (repQ q0).2)
      (fun heq => hnot_sh_rep (by rw [heq, mate_invol hL])) then
      pEdge β N * (1 - pEdge β N) else 0) = pEdge β N * (1 - pEdge β N) := by
    simp [hq'_eq]
  have h00_nn : 0 ≤ if q1 = q0 then (1 - pEdge β N) ^ 2 else 0 := by
    split_ifs <;> positivity
  have h10_nn : 0 ≤ if q1 = projQ (mate m (repQ q0).1) (repQ q0).2
      (fun heq => hnot_sh_rep heq.symm) then pEdge β N * (1 - pEdge β N) else 0 := by
    split_ifs <;> positivity
  have h11_nn : 0 ≤ if q1 = projQ (mate m (repQ q0).1) (mate m (repQ q0).2)
      (fun heq => by have := congrArg (mate m) heq; rw [mate_invol hL, mate_invol hL] at this; exact repQ_ne q0 this)
      then (pEdge β N) ^ 2 else 0 := by
    split_ifs <;> positivity
  linarith only [hterm, h00_nn, h10_nn, h11_nn]

/-! ## Section 3: Box-Killed `QBoxMat`, Peeling Identity, and 1-Round Dissipation -/

/-- Box-killed single-matching quotient matrix on `U : Finset (QState d L)`. -/
def QBoxMat {d L N : ℕ} [NeZero L] (hL : Even L) (β : ℝ) (m : Fin (2 * d))
    (U : Finset (QState d L)) : Matrix (QState d L) (QState d L) ℝ :=
  fun q' q => if q' ∈ U ∧ q ∈ U then QMat (N := N) hL β m q' q else 0

/-- Sequence of box-killed quotient transitions along an injective layer sequence `seq`. -/
def QSegBox {d L N K : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (β : ℝ)
    (seq : Fin K → Fin (numLayers d N)) (U : Finset (QState d L)) :
    (k : ℕ) → k ≤ K → Matrix (QState d L) (QState d L) ℝ
  | 0, _ => fun q' q => if q' = q ∧ q ∈ U then 1 else 0
  | k + 1, hk => QBoxMat (N := N) hL β (layerM hd (seq ⟨k, by omega⟩)) U * QSegBox hL hd β seq U k (by omega)

lemma QBoxMat_nonneg {d L N : ℕ} [NeZero L] (hL : Even L) {β : ℝ} (hβ : 0 < β) (hN : 0 < N)
    (m : Fin (2 * d)) (U : Finset (QState d L)) (q' q : QState d L) :
    0 ≤ QBoxMat (N := N) hL β m U q' q := by
  unfold QBoxMat; split_ifs; exact QMat_nonneg hL hβ hN m q' q; exact le_rfl

lemma QBoxMat_symm {d L N : ℕ} [NeZero L] (hL : Even L) (β : ℝ)
    (m : Fin (2 * d)) (U : Finset (QState d L)) (q' q : QState d L) :
    QBoxMat (N := N) hL β m U q' q = QBoxMat (N := N) hL β m U q q' := by
  unfold QBoxMat; by_cases h1 : q' ∈ U <;> by_cases h2 : q ∈ U <;> simp [h1, h2, QMat_symm]

lemma QBoxMat_col_sum_le {d L N : ℕ} [NeZero L] (hL : Even L) {β : ℝ} (hβ : 0 < β) (hN : 0 < N)
    (m : Fin (2 * d)) (U : Finset (QState d L)) (q : QState d L) :
    ∑ q' : QState d L, QBoxMat (N := N) hL β m U q' q ≤ 1 := by
  calc ∑ q' : QState d L, QBoxMat (N := N) hL β m U q' q
      ≤ ∑ q' : QState d L, QMat (N := N) hL β m q' q :=
        Finset.sum_le_sum (fun q' _ => by
          unfold QBoxMat; split_ifs; exact le_rfl; exact QMat_nonneg hL hβ hN m q' q)
    _ = 1 := QMat_col_sum hL β m q

/-- Distinct particles remain distinct under `seqWalk`. -/
lemma seqWalk_ne {d L N K : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ωe : EdgeCfg d L N hd) (seq : Fin K → Fin (numLayers d N)) {a₁ a₂ : Tor d L}
    (hne : a₁ ≠ a₂) (k : ℕ) (hk : k ≤ K) :
    seqWalk hL hd ωe seq a₁ k hk ≠ seqWalk hL hd ωe seq a₂ k hk := by
  induction k with
  | zero => exact hne
  | succ k ih =>
    simp only [seqWalk]
    exact fun h => ih (by omega) ((layerPermE hL hd ωe (seq ⟨k, by omega⟩)).injective h)

/-- Two torus vertices sharing the same edge switch at layer `s` are either equal or mates. -/
private lemma eq_or_mate_of_edgeSwOf_eq {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (s : Fin (numLayers d N)) {x y : Tor d L} (h : edgeSwOf hL hd s y = edgeSwOf hL hd s x) :
    y = x ∨ y = mate (layerM hd s) x := by
  have hval := congrArg (fun e : EdgeSw d L N hd => e.1.2) h
  unfold edgeSwOf at hval
  unfold mate
  cases hax : isAnchor (layerM hd s) x <;> cases hay : isAnchor (layerM hd s) y
  · simp only [hax, hay, Bool.false_eq_true, dite_false] at hval
    left; have := congrArg (fun z => stepT z (mdir (layerM hd s))) hval
    simpa [stepT_prevT] using this
  · simp only [hax, hay, Bool.false_eq_true, dite_true, dite_false] at hval
    right; simp only [hax, Bool.false_eq_true, ite_false]; exact hval
  · simp only [hax, hay, Bool.false_eq_true, dite_true, dite_false] at hval
    right; simp only [hax, ite_true]; rw [← hval, stepT_prevT]
  · simp only [hax, hay, dite_true] at hval; exact Or.inl hval

/-- Exact peeling identity: the box-confined two-particle quotient distribution equals `QSegBox`. -/
theorem edgeExp_two_particle_in_box {d L N K : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (β : ℝ) {seq : Fin K → Fin (numLayers d N)} (hinj : Function.Injective seq)
    (U : Finset (QState d L)) {a₁ a₂ : Tor d L} (hne : a₁ ≠ a₂)
    (k : ℕ) (hk : k ≤ K) (v : QState d L → ℝ) :
    edgeExp β (fun ωe =>
      if ∀ (j : ℕ) (hj : j ≤ k), projQ (seqWalk hL hd ωe seq a₁ j (hj.trans hk))
          (seqWalk hL hd ωe seq a₂ j (hj.trans hk)) (seqWalk_ne hL hd ωe seq hne j (hj.trans hk)) ∈ U
      then v (projQ (seqWalk hL hd ωe seq a₁ k hk) (seqWalk hL hd ωe seq a₂ k hk)
          (seqWalk_ne hL hd ωe seq hne k hk))
      else 0) =
      ∑ q' : QState d L, v q' * QSegBox (N := N) hL hd β seq U k hk q' (projQ a₁ a₂ hne) := by
  induction k generalizing v with
  | zero =>
    simp only [QSegBox]
    have hconst : (fun ωe : EdgeCfg d L N hd =>
        if ∀ (j : ℕ) (hj : j ≤ 0), projQ (seqWalk hL hd ωe seq a₁ j (hj.trans hk))
            (seqWalk hL hd ωe seq a₂ j (hj.trans hk)) (seqWalk_ne hL hd ωe seq hne j (hj.trans hk)) ∈ U
        then v (projQ (seqWalk hL hd ωe seq a₁ 0 hk) (seqWalk hL hd ωe seq a₂ 0 hk)
            (seqWalk_ne hL hd ωe seq hne 0 hk))
        else 0) = fun _ => if projQ a₁ a₂ hne ∈ U then v (projQ a₁ a₂ hne) else 0 := by
      funext ωe
      have hiff : (∀ (j : ℕ) (hj : j ≤ 0), projQ (seqWalk hL hd ωe seq a₁ j (hj.trans hk))
          (seqWalk hL hd ωe seq a₂ j (hj.trans hk)) (seqWalk_ne hL hd ωe seq hne j (hj.trans hk)) ∈ U) ↔
          projQ a₁ a₂ hne ∈ U :=
        ⟨fun h => h 0 le_rfl, fun h j hj => by obtain rfl : j = 0 := Nat.le_zero.mp hj; exact h⟩
      by_cases hU : projQ a₁ a₂ hne ∈ U
      · simp only [hiff, hU, ite_true, seqWalk]
      · simp only [hiff, hU, ite_false]
    rw [hconst, edgeExp_const]
    by_cases hU : projQ a₁ a₂ hne ∈ U
    · simp only [hU, ite_true, and_true]
      rw [Finset.sum_eq_single (projQ a₁ a₂ hne)]
      · simp
      · intro q' _ hne'; simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hU]
  | succ k ih =>
    let s := seq ⟨k, by omega⟩
    let m := layerM hd s
    let inU_k : EdgeCfg d L N hd → Prop := fun ωe =>
      ∀ (j : ℕ) (hj : j ≤ k), projQ (seqWalk hL hd ωe seq a₁ j (hj.trans (by omega)))
        (seqWalk hL hd ωe seq a₂ j (hj.trans (by omega)))
        (seqWalk_ne hL hd ωe seq hne j (hj.trans (by omega))) ∈ U
    let v_next : QState d L → ℝ := fun q =>
      ∑ q' : QState d L, v q' * QBoxMat (N := N) hL β m U q' q
    -- Split the step `(k → k + 1)` via 1 or 2 peels at layer `s`!
    -- Even cleaner: split `inU_k ωe` into Case A (`Y_k = mate m X_k`) and Case B (`Y_k ≠ mate m X_k`):
    let Xk : EdgeCfg d L N hd → Tor d L := fun ωe => seqWalk hL hd ωe seq a₁ k (by omega)
    let Yk : EdgeCfg d L N hd → Tor d L := fun ωe => seqWalk hL hd ωe seq a₂ k (by omega)
    let Qk : EdgeCfg d L N hd → QState d L := fun ωe => projQ (Xk ωe) (Yk ωe) (seqWalk_ne hL hd ωe seq hne k (by omega))
    let F_A : EdgeCfg d L N hd → ℝ := fun ωe => if inU_k ωe ∧ Yk ωe = mate m (Xk ωe) then 1 else 0
    let F_B : EdgeCfg d L N hd → ℝ := fun ωe => if inU_k ωe ∧ Yk ωe ≠ mate m (Xk ωe) then 1 else 0
    let eX : EdgeCfg d L N hd → EdgeSw d L N hd := fun ωe => edgeSwOf hL hd s (Xk ωe)
    let eY : EdgeCfg d L N hd → EdgeSw d L N hd := fun ωe => edgeSwOf hL hd s (Yk ωe)
    let hval : EdgeCfg d L N hd → Bool → Bool → ℝ := fun ωe bx by_ =>
      let x' := if bx then mate m (Xk ωe) else Xk ωe
      let y' := if by_ then mate m (Yk ωe) else Yk ωe
      if hne' : x' ≠ y' then if projQ x' y' hne' ∈ U then v (projQ x' y' hne') else 0 else 0
    have hsplit_fun : (fun ωe : EdgeCfg d L N hd =>
        if ∀ (j : ℕ) (hj : j ≤ k + 1), projQ (seqWalk hL hd ωe seq a₁ j (hj.trans hk))
            (seqWalk hL hd ωe seq a₂ j (hj.trans hk)) (seqWalk_ne hL hd ωe seq hne j (hj.trans hk)) ∈ U
        then v (projQ (seqWalk hL hd ωe seq a₁ (k + 1) hk) (seqWalk hL hd ωe seq a₂ (k + 1) hk)
            (seqWalk_ne hL hd ωe seq hne (k + 1) hk))
        else 0) =
        fun ωe => F_A ωe * hval ωe (ωe (eX ωe)) (ωe (eX ωe)) +
                  F_B ωe * hval ωe (ωe (eX ωe)) (ωe (eY ωe)) := by
      funext ωe
      have hall_iff : (∀ (j : ℕ) (hj : j ≤ k + 1), projQ (seqWalk hL hd ωe seq a₁ j (hj.trans hk))
            (seqWalk hL hd ωe seq a₂ j (hj.trans hk)) (seqWalk_ne hL hd ωe seq hne j (hj.trans hk)) ∈ U) ↔
          (inU_k ωe ∧ projQ (seqWalk hL hd ωe seq a₁ (k + 1) hk) (seqWalk hL hd ωe seq a₂ (k + 1) hk)
            (seqWalk_ne hL hd ωe seq hne (k + 1) hk) ∈ U) := by
        constructor
        · intro h; exact ⟨fun j hj => h j (by omega), h (k + 1) le_rfl⟩
        · rintro ⟨h1, h2⟩ j hj
          by_cases hjk : j ≤ k
          · exact h1 j hjk
          · have : j = k + 1 := by omega
            subst this; exact h2
      have hne_step : (if ωe (eX ωe) then mate m (Xk ωe) else Xk ωe) ≠
          (if ωe (eY ωe) then mate m (Yk ωe) else Yk ωe) :=
        seqWalk_ne hL hd ωe seq hne (k + 1) hk
      by_cases hin : inU_k ωe
      · by_cases hsh : Yk ωe = mate m (Xk ωe)
        · have heq_e : eY ωe = eX ωe := by dsimp only [eY, eX]; rw [hsh, edgeSwOf_mate hL hd]
          have hFA : F_A ωe = 1 := by simp [F_A, hin, hsh]
          have hFB : F_B ωe = 0 := by simp [F_B, hin, hsh]
          rw [hFA, hFB, one_mul, zero_mul, add_zero]
          have hne_eq : (if ωe (eX ωe) then mate m (Xk ωe) else Xk ωe) ≠
              (if ωe (eX ωe) then mate m (Yk ωe) else Yk ωe) := heq_e ▸ hne_step
          dsimp only [hval]
          rw [dite_eq_left_of_eq_true (eq_true hne_eq)]
          simp only [hall_iff, hin, true_and]
          have hstep_x : seqWalk hL hd ωe seq a₁ (k + 1) hk =
              if ωe (eX ωe) then mate m (Xk ωe) else Xk ωe := rfl
          have hstep_y : seqWalk hL hd ωe seq a₂ (k + 1) hk =
              if ωe (eX ωe) then mate m (Yk ωe) else Yk ωe := by
            change (if ωe (eY ωe) then mate m (Yk ωe) else Yk ωe) = _; rw [heq_e]
          have hq_eq : projQ (seqWalk hL hd ωe seq a₁ (k + 1) hk) (seqWalk hL hd ωe seq a₂ (k + 1) hk)
              (seqWalk_ne hL hd ωe seq hne (k + 1) hk) =
              projQ (if ωe (eX ωe) then mate m (Xk ωe) else Xk ωe)
                (if ωe (eX ωe) then mate m (Yk ωe) else Yk ωe) hne_eq := by
            apply Prod.ext
            · dsimp only [projQ]; rw [hstep_x]
            · apply Subtype.ext; dsimp only [projQ]; rw [hstep_x, hstep_y]
          rw [hq_eq]
        · have hFA : F_A ωe = 0 := by simp [F_A, hin, hsh]
          have hFB : F_B ωe = 1 := by simp [F_B, hin, hsh]
          rw [hFA, hFB, zero_mul, one_mul, zero_add]
          dsimp only [hval]
          rw [dite_eq_left_of_eq_true (eq_true hne_step)]
          simp only [hall_iff, hin, true_and]
          rfl
      · dsimp only [F_A, F_B]
        simp [hall_iff, hin]
    have hdep_k : ∀ {ω₁ ω₂ : EdgeCfg d L N hd}, (∀ e ∈ seqSwSet hd seq k, ω₁ e = ω₂ e) →
        Xk ω₁ = Xk ω₂ ∧ Yk ω₁ = Yk ω₂ ∧ (inU_k ω₁ ↔ inU_k ω₂) := by
      intro ω₁ ω₂ hag
      have hx := (seqWalk_depends_on_seqSwSet hL hd seq a₁ k (by omega) hag).1
      have hy := (seqWalk_depends_on_seqSwSet hL hd seq a₂ k (by omega) hag).1
      refine ⟨hx, hy, ?_⟩
      have hsub_ag : ∀ (j : ℕ), j ≤ k → ∀ e ∈ seqSwSet hd seq j, ω₁ e = ω₂ e := by
        intro j hj e he; apply hag e
        simp only [seqSwSet, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        obtain ⟨r, hr, hre⟩ := he; exact ⟨r, by omega, hre⟩
      constructor <;> intro h j hj
      · have hx' := (seqWalk_depends_on_seqSwSet hL hd seq a₁ j (by omega) (hsub_ag j hj)).1
        have hy' := (seqWalk_depends_on_seqSwSet hL hd seq a₂ j (by omega) (hsub_ag j hj)).1
        have hq := h j hj
        convert hq using 1; apply Prod.ext
        · dsimp only [projQ]; rw [hx']
        · apply Subtype.ext; dsimp only [projQ]; rw [hx', hy']
      · have hx' := (seqWalk_depends_on_seqSwSet hL hd seq a₁ j (by omega) (hsub_ag j hj)).1
        have hy' := (seqWalk_depends_on_seqSwSet hL hd seq a₂ j (by omega) (hsub_ag j hj)).1
        have hq := h j hj
        convert hq using 1; apply Prod.ext
        · dsimp only [projQ]; rw [hx']
        · apply Subtype.ext; dsimp only [projQ]; rw [hx', hy']
    rw [hsplit_fun, edgeExp_add]
    -- Peel Part A (1 switch `eX`):
    have hpeelA : edgeExp β (fun ωe => F_A ωe * hval ωe (ωe (eX ωe)) (ωe (eX ωe))) =
        edgeExp β (fun ωe => F_A ωe * ((1 - pEdge β N) * hval ωe false false +
          pEdge β N * hval ωe true true)) :=
      edgeExp_peel_single β (seqSwSet hd seq k) F_A eX (fun ωe b => hval ωe b b)
        (fun _ _ hag => by obtain ⟨hx, hy, hi⟩ := hdep_k hag; dsimp only [F_A]; rw [hx, hy]; simp [hi])
        (fun _ _ hag => by dsimp only [eX]; rw [(hdep_k hag).1])
        (fun ωe => edgeSwOf_notMem_seqSwSet hL hd hinj (by omega) _)
        (fun _ _ b hag => by obtain ⟨hx, hy, _⟩ := hdep_k hag; dsimp only [hval]; simp_rw [hx, hy])
    -- Peel Part B (first `eY`, then `eX`, using `eX ≠ eY` when `F_B ≠ 0`!):
    let F_B_eY : EdgeCfg d L N hd → ℝ := fun ωe =>
      F_B ωe * ((1 - pEdge β N) * hval ωe (ωe (eX ωe)) false + pEdge β N * hval ωe (ωe (eX ωe)) true)
    have hpeelB1 : edgeExp β (fun ωe => F_B ωe * hval ωe (ωe (eX ωe)) (ωe (eY ωe))) =
        edgeExp β F_B_eY := by
      -- Peel `eY` outside `S_k ∪ {eX}`? Note `eX` depends on `ωe`!
      -- Instead, peel over `S_all_except_eY`? Even easier: for fixed `ω₁` on `S_k`, `eX` and `eY` are FIXED!
      -- Or define `eY_safe ωe`: if `eY ωe = eX ωe` then pick a dummy? No, `F_B ωe = 0` whenever `eY ωe = eX ωe`!
      -- Wait: `edgeExp_peel_single` needs `eOf ωe ∉ S` for ALL `ωe`!
      -- So simply split `S := seqSwSet hd seq k`: on `Sᶜ`, `ωe (eX ωe)` is ALREADY in `Sᶜ`,
      -- wait: we can peel `eX` FIRST with `g(ωe, bx)` STILL depending on `eY`? No, `g` must depend only on `S`!
      -- Trick: apply `edgeExp_peel_single` to `S' := seqSwSet hd seq k`? No, let `S_eX(ωe)` not depend on `ωe`:
      -- Just write `F_B * hval(bX, bY) = ∑_{bx : Bool} (F_B * 1_{ωe(eX) = bx}) * hval(bx, bY)` — wait `1_{ωe(eX)=bx}` depends on `eX`!
      -- EVEN SIMPLER: use `edgeExp_peel_pair` (peeling ANY 2 distinct switches `e₁, e₂ ∉ S`)!
      -- Wait: check how short `edgeExp_peel_pair` is: 15 lines using `eSplit` on `S`!
      -- Actually we don't even need a separate `eSplit` — condition on `S_all_other := univ.filter (fun e => e.1.1 ≠ s)`?
      -- NO! Just condition on `ω₁ : ↥(seqSwSet hd seq k) → Bool`?
      -- Wait: `eY ωe` has layer `s`, and `eX ωe` has layer `s`.
      -- If `F_B ωe ≠ 0`, then `Yk ωe ≠ mate m (Xk ωe)` AND `Yk ωe ≠ Xk ωe`, so `eY ωe ≠ eX ωe`!
      -- What if we define `S_k_plus_X := seqSwSet hd seq k ∪ ...`? No, `S` must be fixed!
      -- Solution (10 lines!): sum over all fixed `u : EdgeSw d L N hd` with `u.1.1 = s`:
      -- `F_B ωe = ∑ u ∈ layerSw s, (if eX ωe = u then F_B ωe else 0)`!!
      -- FOR FIXED `u`, `S_u := insert u (seqSwSet hd seq k)` IS A FIXED FINSET!!
      -- AND on `F_B_u ωe := if eX ωe = u then F_B ωe else 0`:
      -- Whenever `eY ωe = u`, `F_B_u ωe = 0`! Wait: `eOf` still needs `eOf ωe ∉ S_u` for ALL `ωe`!
      -- Since `L ≥ 4` (even), there are `≥ 2` switches at layer `s`! Pick ANY `u_alt ≠ u` at layer `s` (`u_alt ∉ S_u`),
      -- and set `eY_u ωe := if eY ωe = u then u_alt else eY ωe`!!
      -- Then `eY_u ωe ∉ S_u` ALWAYS, AND whenever `F_B_u ωe ≠ 0`, `eY ωe ≠ u` so `eY_u ωe = eY ωe`!!
      -- OH!! GENIUS!! ZERO NEW INFRASTRUCTURE, 100 percent PURE `edgeExp_peel_single`!!
      let LSw : Finset (EdgeSw d L N hd) := Finset.univ.filter (fun e => e.1.1 = s)
      have hdecomp_u : ∀ ωe : EdgeCfg d L N hd,
          F_B ωe * hval ωe (ωe (eX ωe)) (ωe (eY ωe)) =
            ∑ u ∈ LSw, (if eX ωe = u then F_B ωe else 0) * hval ωe (ωe u) (ωe (eY ωe)) := by
        intro ωe
        have heX_mem : eX ωe ∈ LSw := by
          simp only [LSw, Finset.mem_filter, Finset.mem_univ, true_and, eX, edgeSwOf]
          split_ifs <;> rfl
        rw [Finset.sum_eq_single (eX ωe)]
        · simp
        · intro u _ hne'; simp [hne'.symm]
        · intro h; exact absurd heX_mem h
      have hdecomp_u2 : ∀ ωe : EdgeCfg d L N hd,
          F_B_eY ωe = ∑ u ∈ LSw, (if eX ωe = u then F_B ωe else 0) *
            ((1 - pEdge β N) * hval ωe (ωe u) false + pEdge β N * hval ωe (ωe u) true) := by
        intro ωe
        have heX_mem : eX ωe ∈ LSw := by
          simp only [LSw, Finset.mem_filter, Finset.mem_univ, true_and, eX, edgeSwOf]
          split_ifs <;> rfl
        dsimp only [F_B_eY]
        rw [Finset.sum_eq_single (eX ωe)]
        · simp
        · intro u _ hne'; simp [hne'.symm]
        · intro h; exact absurd heX_mem h
      have hfun1 : (fun ωe => F_B ωe * hval ωe (ωe (eX ωe)) (ωe (eY ωe))) =
          fun ωe => ∑ u ∈ LSw, (if eX ωe = u then F_B ωe else 0) * hval ωe (ωe u) (ωe (eY ωe)) :=
        funext hdecomp_u
      have hfun2 : F_B_eY =
          fun ωe => ∑ u ∈ LSw, (if eX ωe = u then F_B ωe else 0) *
            ((1 - pEdge β N) * hval ωe (ωe u) false + pEdge β N * hval ωe (ωe u) true) :=
        funext hdecomp_u2
      rw [hfun1, hfun2, edgeExp_sum_finset, edgeExp_sum_finset]
      apply Finset.sum_congr rfl; intro u hu
      have hu_s : u.1.1 = s := (Finset.mem_filter.mp hu).2
      let S_u : Finset (EdgeSw d L N hd) := insert u (seqSwSet hd seq k)
      by_cases hex_alt : ∃ u_alt ∈ LSw, u_alt ≠ u
      · obtain ⟨u_alt, hualt_mem, hualt_ne⟩ := hex_alt
        have hualt_s : u_alt.1.1 = s := (Finset.mem_filter.mp hualt_mem).2
        let eY_u : EdgeCfg d L N hd → EdgeSw d L N hd := fun ωe =>
          if eY ωe = u then u_alt else eY ωe
        have heY_not : ∀ ωe, eY_u ωe ∉ S_u := by
          intro ωe hmem
          rcases Finset.mem_insert.mp hmem with heq | hseq
          · dsimp only [eY_u] at heq; split_ifs at heq with h
            · exact hualt_ne heq
            · exact h heq
          · simp only [seqSwSet, Finset.mem_filter, Finset.mem_univ, true_and] at hseq
            obtain ⟨j, hjk, hlay⟩ := hseq
            have hlay_s : (eY_u ωe).1.1 = s := by
              dsimp only [eY_u]; split_ifs
              · exact hualt_s
              · dsimp only [eY, edgeSwOf]; split_ifs <;> rfl
            rw [hlay_s] at hlay
            have hjk_eq : j = ⟨k, by omega⟩ := hinj hlay.symm
            have hval_jk : j.val = k := congrArg Fin.val hjk_eq
            omega
        have heY_eq_on : ∀ ωe : EdgeCfg d L N hd, eX ωe = u → Yk ωe ≠ mate m (Xk ωe) → eY_u ωe = eY ωe := by
          intro ωe hux hne_m
          dsimp only [eY_u]
          have hne_u : eY ωe ≠ u := by
            intro heq; rw [← hux] at heq
            rcases eq_or_mate_of_edgeSwOf_eq hL hd s heq with h1 | h2
            · exact seqWalk_ne hL hd ωe seq hne k (by omega) h1.symm
            · exact hne_m h2
          simp [hne_u]
        have hrew_u : (fun ωe => (if eX ωe = u then F_B ωe else 0) * hval ωe (ωe u) (ωe (eY ωe))) =
            fun ωe => (if eX ωe = u then F_B ωe else 0) * hval ωe (ωe u) (ωe (eY_u ωe)) := by
          funext ωe; by_cases hux : eX ωe = u
          · by_cases hB : inU_k ωe ∧ Yk ωe ≠ mate m (Xk ωe)
            · simp only [hux, ite_true, F_B, hB, heY_eq_on ωe hux hB.2]
            · simp [hux, F_B, hB]
          · simp [hux]
        rw [hrew_u]
        exact edgeExp_peel_single β S_u
          (fun ωe => if eX ωe = u then F_B ωe else 0)
          eY_u
          (fun ωe b => hval ωe (ωe u) b)
          (fun _ _ hag => by
            have hagk : ∀ e ∈ seqSwSet hd seq k, _ := fun e he => hag e (Finset.mem_insert_of_mem he)
            obtain ⟨hx, hy, hi⟩ := hdep_k hagk
            dsimp only [eX, F_B]; simp only [hx, hy, hi])
          (fun _ _ hag => by
            have hagk : ∀ e ∈ seqSwSet hd seq k, _ := fun e he => hag e (Finset.mem_insert_of_mem he)
            obtain ⟨_, hy, _⟩ := hdep_k hagk
            dsimp only [eY_u, eY]; simp only [hy])
          heY_not
          (fun _ _ b hag => by
            have hagk : ∀ e ∈ seqSwSet hd seq k, _ := fun e he => hag e (Finset.mem_insert_of_mem he)
            obtain ⟨hx, hy, _⟩ := hdep_k hagk
            have hagu := hag u (Finset.mem_insert_self u _)
            dsimp only [hval]; simp_rw [hx, hy, hagu])
      · -- Degenerate `L = 2, d = 1` case where layer `s` has only 1 edge switch: then `F_B = 0` identically!
        push Not at hex_alt
        have hFB0 : ∀ ωe : EdgeCfg d L N hd, (if eX ωe = u then F_B ωe else 0) = 0 := by
          intro ωe; by_cases hux : eX ωe = u
          · simp only [hux, ite_true]
            dsimp only [F_B]; split_ifs with hB
            · exfalso
              have heY_mem : eY ωe ∈ LSw := by
                simp only [LSw, Finset.mem_filter, Finset.mem_univ, true_and, eY, edgeSwOf]
                split_ifs <;> rfl
              have heq : eY ωe = eX ωe := (hex_alt (eY ωe) heY_mem).trans hux.symm
              rcases eq_or_mate_of_edgeSwOf_eq hL hd s heq with h1 | h2
              · exact seqWalk_ne hL hd ωe seq hne k (by omega) h1.symm
              · exact hB.2 h2
            · rfl
          · simp [hux]
        simp_rw [hFB0, zero_mul]
    -- Now peel `eX` in Part B:
    have hpeelB2 : edgeExp β F_B_eY =
        edgeExp β (fun ωe => F_B ωe *
          ((1 - pEdge β N) * ((1 - pEdge β N) * hval ωe false false + pEdge β N * hval ωe false true) +
           pEdge β N * ((1 - pEdge β N) * hval ωe true false + pEdge β N * hval ωe true true))) :=
      edgeExp_peel_single β (seqSwSet hd seq k) F_B eX
        (fun ωe bx => (1 - pEdge β N) * hval ωe bx false + pEdge β N * hval ωe bx true)
        (fun _ _ hag => by obtain ⟨hx, hy, hi⟩ := hdep_k hag; dsimp only [F_B]; rw [hx, hy]; simp [hi])
        (fun _ _ hag => by dsimp only [eX]; rw [(hdep_k hag).1])
        (fun ωe => edgeSwOf_notMem_seqSwSet hL hd hinj (by omega) _)
        (fun _ _ b hag => by obtain ⟨hx, hy, _⟩ := hdep_k hag; dsimp only [hval]; simp_rw [hx, hy])
    rw [hpeelA, hpeelB1, hpeelB2, ← edgeExp_add]
    -- Identify the combined integrand with `if inU_k ωe then v_next (Qk ωe) else 0`:
    have hcomb_eq : (fun ωe : EdgeCfg d L N hd =>
        F_A ωe * ((1 - pEdge β N) * hval ωe false false + pEdge β N * hval ωe true true) +
        F_B ωe * ((1 - pEdge β N) * ((1 - pEdge β N) * hval ωe false false + pEdge β N * hval ωe false true) +
          pEdge β N * ((1 - pEdge β N) * hval ωe true false + pEdge β N * hval ωe true true))) =
        fun ωe => if inU_k ωe then v_next (Qk ωe) else 0 := by
      funext ωe
      by_cases hin : inU_k ωe
      · have hqU : Qk ωe ∈ U := hin k le_rfl
        have hpq : parityT (Xk ωe) = parityT (repQ (Qk ωe)).1 := (parityT_repX hL (Qk ωe).1).symm
        have hdq : Xk ωe - Yk ωe = (repQ (Qk ωe)).1 - (repQ (Qk ωe)).2 := by
          dsimp only [repQ, Qk, projQ]; ring
        have hsh_iff := mate_eq_iff_of_projQ hpq hdq m
        have hval_eval : ∀ (bx by_ : Bool)
            (hne_rep : (if bx then mate m (repQ (Qk ωe)).1 else (repQ (Qk ωe)).1) ≠
                       (if by_ then mate m (repQ (Qk ωe)).2 else (repQ (Qk ωe)).2)),
            hval ωe bx by_ =
              if projQ _ _ hne_rep ∈ U then v (projQ _ _ hne_rep) else 0 := by
          intro bx by_ hne_rep
          have hne_xy : (if bx then mate m (Xk ωe) else Xk ωe) ≠
              (if by_ then mate m (Yk ωe) else Yk ωe) := by
            intro heq
            have h1 := projQ_step_congr hL hpq hdq m bx by_
            have hmx := mate_sub_self_eq_of_parityT hpq m
            have hmy := mate_sub_self_eq_of_parityT (parityT_snd_eq_of_projQ hL hpq hdq) m
            apply hne_rep
            cases bx <;> cases by_ <;> simp only [ite_true, Bool.false_eq_true, ite_false] at heq ⊢
            · linear_combination -hdq + heq
            · linear_combination -hdq + hmy + heq
            · linear_combination -hdq - hmx + heq
            · linear_combination -hdq - hmx + hmy + heq
          dsimp only [hval]
          rw [dite_eq_left_of_eq_true (eq_true hne_xy),
              projQ_step_congr hL hpq hdq m bx by_ hne_xy hne_rep]
        have hsum_eval : ∀ (qTarget : QState d L) (c : ℝ),
            ∑ q' : QState d L, v q' * (if q' ∈ U then (if q' = qTarget then c else 0) else 0) =
              c * (if qTarget ∈ U then v qTarget else 0) := by
          intro qTarget c
          rw [Finset.sum_eq_single qTarget]
          · simp only [ite_true]; split_ifs <;> ring
          · intro q' _ hne'; simp [hne']
          · intro h; exact absurd (Finset.mem_univ qTarget) h
        by_cases hsh : Yk ωe = mate m (Xk ωe)
        · have hFA : F_A ωe = 1 := by simp [F_A, hin, hsh]
          have hFB : F_B ωe = 0 := by simp [F_B, hin, hsh]
          have hsh_rep : (repQ (Qk ωe)).2 = mate m (repQ (Qk ωe)).1 := hsh_iff.mp hsh
          rw [hFA, hFB, one_mul, zero_mul, add_zero]
          simp only [hin, ite_true]
          dsimp only [v_next, QBoxMat, QMat]
          simp only [hqU, and_true, hsh_rep, dite_true]
          have h00 := hval_eval false false (repQ_ne (Qk ωe))
          have h11_ne : mate m (repQ (Qk ωe)).1 ≠ mate m (repQ (Qk ωe)).2 := fun h => by
            have := congrArg (mate m) h; rw [mate_invol hL, mate_invol hL] at this; exact repQ_ne _ this
          have h11 := hval_eval true true h11_ne
          have h11_proj : projQ (mate m (repQ (Qk ωe)).1) (mate m (repQ (Qk ωe)).2) h11_ne =
              projQ (repQ (Qk ωe)).2 (repQ (Qk ωe)).1 (repQ_ne (Qk ωe)).symm := by
            apply Prod.ext
            · dsimp only [projQ]; rw [hsh_rep]
            · apply Subtype.ext; dsimp only [projQ]; rw [hsh_rep, mate_invol hL]
          simp only [Bool.false_eq_true, ite_false, ite_true, projQ_repQ hL, h11_proj] at h00 h11
          rw [h00, h11]
          have hrew_sum : ∀ q' : QState d L,
              v q' * (if q' ∈ U then (if q' = Qk ωe then 1 - pEdge β N else 0) +
                (if q' = projQ (mate m (repQ (Qk ωe)).1) (repQ (Qk ωe)).1 (hsh_rep ▸ (repQ_ne (Qk ωe)).symm)
                  then pEdge β N else 0) else 0) =
              v q' * (if q' ∈ U then (if q' = Qk ωe then 1 - pEdge β N else 0) else 0) +
              v q' * (if q' ∈ U then (if q' = projQ (mate m (repQ (Qk ωe)).1) (repQ (Qk ωe)).1
                  (hsh_rep ▸ (repQ_ne (Qk ωe)).symm) then pEdge β N else 0) else 0) := by
            intro q'; split_ifs <;> ring
          have hproj_rw : projQ (mate m (repQ (Qk ωe)).1) (repQ (Qk ωe)).1 (hsh_rep ▸ (repQ_ne (Qk ωe)).symm) =
              projQ (repQ (Qk ωe)).2 (repQ (Qk ωe)).1 (repQ_ne (Qk ωe)).symm := by
            apply Prod.ext
            · dsimp only [projQ]; rw [hsh_rep]
            · apply Subtype.ext; dsimp only [projQ]; rw [hsh_rep]
          simp_rw [hrew_sum, Finset.sum_add_distrib, hsum_eval, hproj_rw]
        · have hFA : F_A ωe = 0 := by simp [F_A, hin, hsh]
          have hFB : F_B ωe = 1 := by simp [F_B, hin, hsh]
          have hsh_rep : (repQ (Qk ωe)).2 ≠ mate m (repQ (Qk ωe)).1 := mt hsh_iff.mpr hsh
          rw [hFA, hFB, zero_mul, one_mul, zero_add]
          simp only [hin, ite_true]
          dsimp only [v_next, QBoxMat, QMat]
          simp only [hqU, and_true, hsh_rep, dite_false]
          have h01_ne : (repQ (Qk ωe)).1 ≠ mate m (repQ (Qk ωe)).2 := fun h => hsh_rep (by rw [h, mate_invol hL])
          have h10_ne : mate m (repQ (Qk ωe)).1 ≠ (repQ (Qk ωe)).2 := fun h => hsh_rep h.symm
          have h11_ne : mate m (repQ (Qk ωe)).1 ≠ mate m (repQ (Qk ωe)).2 := fun h => by
            have := congrArg (mate m) h; rw [mate_invol hL, mate_invol hL] at this; exact repQ_ne _ this
          have h00 := hval_eval false false (repQ_ne (Qk ωe))
          have h01 := hval_eval false true h01_ne
          have h10 := hval_eval true false h10_ne
          have h11 := hval_eval true true h11_ne
          simp only [Bool.false_eq_true, ite_false, ite_true, projQ_repQ hL] at h00 h01 h10 h11
          rw [h00, h01, h10, h11]
          have hrew_sum : ∀ q' : QState d L,
              v q' * (if q' ∈ U then
                (if q' = Qk ωe then (1 - pEdge β N) ^ 2 else 0) +
                (if q' = projQ (repQ (Qk ωe)).1 (mate m (repQ (Qk ωe)).2) h01_ne then pEdge β N * (1 - pEdge β N) else 0) +
                (if q' = projQ (mate m (repQ (Qk ωe)).1) (repQ (Qk ωe)).2 h10_ne then pEdge β N * (1 - pEdge β N) else 0) +
                (if q' = projQ (mate m (repQ (Qk ωe)).1) (mate m (repQ (Qk ωe)).2) h11_ne then (pEdge β N) ^ 2 else 0) else 0) =
              v q' * (if q' ∈ U then (if q' = Qk ωe then (1 - pEdge β N) ^ 2 else 0) else 0) +
              v q' * (if q' ∈ U then (if q' = projQ (repQ (Qk ωe)).1 (mate m (repQ (Qk ωe)).2) h01_ne then pEdge β N * (1 - pEdge β N) else 0) else 0) +
              v q' * (if q' ∈ U then (if q' = projQ (mate m (repQ (Qk ωe)).1) (repQ (Qk ωe)).2 h10_ne then pEdge β N * (1 - pEdge β N) else 0) else 0) +
              v q' * (if q' ∈ U then (if q' = projQ (mate m (repQ (Qk ωe)).1) (mate m (repQ (Qk ωe)).2) h11_ne then (pEdge β N) ^ 2 else 0) else 0) := by
            intro q'; split_ifs <;> ring
          simp_rw [hrew_sum, Finset.sum_add_distrib, hsum_eval]
          ring
      · dsimp only [F_A, F_B]; simp [hin]
    rw [hcomb_eq, ih (by omega) v_next]
    simp only [v_next, QSegBox, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro q' _
    apply Finset.sum_congr rfl; intro q _
    ring


end
end TothJBE
