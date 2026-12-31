import Mathlib
import Conjectures.EdgePublic.TothJointBridgesEndPieces.LayeredNetwork
import Conjectures.EdgePublic.TothJointBridgesEndPieces.ExposureKernel

open scoped BigOperators Matrix Classical

namespace TothJBE
noncomputable section

/-! ## Section 1: Torus metric `rhoT`, lifting `liftT`, and boxes -/

/-- Coordinate distance on `ZMod L` (matches `TothAdaptiveMultisourceFlowsAndDuality`). -/
def deltaL {L : ℕ} (u v : ZMod L) : ℕ := ((u.val : ℤ) - (v.val : ℤ)).natAbs

/-- Sup-norm torus metric on `Tor d L` (matches `TothAdaptiveMultisourceFlowsAndDuality`). -/
def rhoT {d L : ℕ} (x y : Tor d L) : ℝ :=
  ‖fun j : Fin d => (min (deltaL (x j) (y j)) (L - deltaL (x j) (y j)) : ℝ)‖

/-- Reduction map `ℤ^d → Tor d L`. -/
def redT {d L : ℕ} (x : Fin d → ℤ) : Tor d L := fun j => (x j : ZMod L)

/-- Sup-norm metric on `ℤ^d` (matches `TothPuncturedLatticeNashExtension`). -/
def rhoZ {d : ℕ} (x y : Fin d → ℤ) : ℝ := ‖fun j : Fin d => (x j : ℝ) - (y j : ℝ)‖

/-- Lattice cube centered at `x₀` of radius `r`. -/
def cubeZ {d : ℕ} (x₀ : Fin d → ℤ) (r : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun i : Fin d => Finset.Icc (x₀ i - (r : ℤ)) (x₀ i + (r : ℤ)))

/-- Torus box centered at `redT x₀` of radius `A`. -/
def boxT {d L : ℕ} [NeZero L] (x₀ : Fin d → ℤ) (A : ℝ) : Finset (Tor d L) :=
  Finset.univ.filter (fun z => rhoT z (redT x₀) ≤ A)

lemma card_cubeZ {d : ℕ} (x₀ : Fin d → ℤ) (r : ℕ) :
    (cubeZ x₀ r).card = (2 * r + 1) ^ d := by
  unfold cubeZ
  rw [Fintype.card_piFinset]
  have h : ∀ i : Fin d, (Finset.Icc (x₀ i - (r : ℤ)) (x₀ i + (r : ℤ))).card = 2 * r + 1 := by
    intro i; rw [Int.card_Icc]; omega
  simp [h]

lemma mem_cubeZ_iff_rhoZ_le {d : ℕ} {x₀ y : Fin d → ℤ} {r : ℕ} :
    y ∈ cubeZ x₀ r ↔ rhoZ y x₀ ≤ (r : ℝ) := by
  unfold cubeZ rhoZ
  rw [Fintype.mem_piFinset, pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ (r : ℝ))]
  constructor
  · intro h i
    have hi := Finset.mem_Icc.mp (h i)
    rw [Real.norm_eq_abs, abs_le]
    exact_mod_cast (show -(r : ℤ) ≤ y i - x₀ i ∧ y i - x₀ i ≤ (r : ℤ) by omega)
  · intro h i
    have hi := h i
    rw [Real.norm_eq_abs, abs_le] at hi
    have h1 : -(r : ℤ) ≤ y i - x₀ i := by exact_mod_cast hi.1
    have h2 : y i - x₀ i ≤ (r : ℤ) := by exact_mod_cast hi.2
    rw [Finset.mem_Icc]; omega

lemma deltaL_self {L : ℕ} (u : ZMod L) : deltaL u u = 0 := by simp [deltaL]

lemma deltaL_symm {L : ℕ} (u v : ZMod L) : deltaL u v = deltaL v u := by
  unfold deltaL; rw [← Int.natAbs_neg, neg_sub]

lemma rhoT_nonneg {d L : ℕ} (x y : Tor d L) : 0 ≤ rhoT x y := norm_nonneg _

lemma rhoT_self {d L : ℕ} (x : Tor d L) : rhoT x x = 0 := by
  unfold rhoT
  have h0 : (fun j : Fin d => (min (deltaL (x j) (x j)) (L - deltaL (x j) (x j)) : ℝ)) = 0 := by
    funext j; simp [deltaL_self]
  rw [h0, norm_zero]

lemma rhoT_symm {d L : ℕ} (x y : Tor d L) : rhoT x y = rhoT y x := by
  unfold rhoT; congr 1; funext j; rw [deltaL_symm]

lemma rhoZ_nonneg {d : ℕ} (x y : Fin d → ℤ) : 0 ≤ rhoZ x y := norm_nonneg _

lemma rhoZ_self {d : ℕ} (x : Fin d → ℤ) : rhoZ x x = 0 := by
  unfold rhoZ
  have h0 : (fun j : Fin d => (x j : ℝ) - (x j : ℝ)) = 0 := by funext j; simp
  rw [h0, norm_zero]

lemma rhoZ_symm {d : ℕ} (x y : Fin d → ℤ) : rhoZ x y = rhoZ y x :=
  norm_sub_rev (fun j => (x j : ℝ)) (fun j => (y j : ℝ))

lemma rhoZ_tri {d : ℕ} (x y z : Fin d → ℤ) : rhoZ x z ≤ rhoZ x y + rhoZ y z :=
  norm_sub_le_norm_sub_add_norm_sub (fun j => (x j : ℝ)) (fun j => (y j : ℝ)) (fun j => (z j : ℝ))

lemma deltaL_le {L : ℕ} [NeZero L] (u v : ZMod L) : deltaL u v ≤ L := by
  have hu := ZMod.val_lt u; have hv := ZMod.val_lt v; unfold deltaL; omega

lemma min_deltaL_cast {L : ℕ} [NeZero L] (u v : ZMod L) :
    (min (deltaL u v) (L - deltaL u v) : ℝ) = ((min (deltaL u v) (L - deltaL u v) : ℕ) : ℝ) := by
  rw [Nat.cast_min, Nat.cast_sub (deltaL_le u v)]

lemma coord_le_rhoT {d L : ℕ} [NeZero L] (x y : Tor d L) (j : Fin d) :
    ((min (deltaL (x j) (y j)) (L - deltaL (x j) (y j)) : ℕ) : ℝ) ≤ rhoT x y := by
  unfold rhoT
  have h := norm_le_pi_norm (fun i : Fin d => (min (deltaL (x i) (y i)) (L - deltaL (x i) (y i)) : ℝ)) j
  rw [Real.norm_eq_abs, min_deltaL_cast, abs_of_nonneg (Nat.cast_nonneg _)] at h
  exact h

private lemma min_deltaL_tri {L : ℕ} [NeZero L] (a b c : ZMod L) :
    min (deltaL a c) (L - deltaL a c) ≤
      min (deltaL a b) (L - deltaL a b) + min (deltaL b c) (L - deltaL b c) := by
  have ha : a.val < L := ZMod.val_lt a
  have hb : b.val < L := ZMod.val_lt b
  have hc : c.val < L := ZMod.val_lt c
  unfold deltaL
  omega

lemma rhoT_tri {d L : ℕ} [NeZero L] (x y z : Tor d L) :
    rhoT x z ≤ rhoT x y + rhoT y z := by
  change ‖fun j => (min (deltaL (x j) (z j)) (L - deltaL (x j) (z j)) : ℝ)‖ ≤ rhoT x y + rhoT y z
  rw [pi_norm_le_iff_of_nonneg (add_nonneg (rhoT_nonneg x y) (rhoT_nonneg y z))]
  intro j
  rw [Real.norm_eq_abs, min_deltaL_cast, abs_of_nonneg (Nat.cast_nonneg _)]
  have h1 := coord_le_rhoT x y j
  have h2 := coord_le_rhoT y z j
  have h3 : ((min (deltaL (x j) (z j)) (L - deltaL (x j) (z j)) : ℕ) : ℝ) ≤
      ((min (deltaL (x j) (y j)) (L - deltaL (x j) (y j)) : ℕ) : ℝ) +
      ((min (deltaL (y j) (z j)) (L - deltaL (y j) (z j)) : ℕ) : ℝ) := by
    exact_mod_cast min_deltaL_tri (x j) (y j) (z j)
  linarith

private lemma min_deltaL_add_one {L : ℕ} [NeZero L] (u : ZMod L) :
    min (deltaL (u + 1) u) (L - deltaL (u + 1) u) ≤ 1 := by
  have hLpos : 0 < L := NeZero.pos L
  have hu : u.val < L := ZMod.val_lt u
  have hv : (u + 1).val = (u.val + 1) % L := by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  unfold deltaL
  rw [hv]
  by_cases h1 : u.val + 1 < L
  · rw [Nat.mod_eq_of_lt h1]; omega
  · have h2 : u.val + 1 = L := by omega
    rw [h2, Nat.mod_self]; omega

lemma rhoT_stepT_le_one {d L : ℕ} [NeZero L] (x : Tor d L) (i : Fin d) :
    rhoT (stepT x i) x ≤ 1 := by
  unfold rhoT
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  rw [Real.norm_eq_abs, min_deltaL_cast, abs_of_nonneg (Nat.cast_nonneg _)]
  by_cases h : j = i
  · subst h; simp only [stepT, Function.update_self]
    exact_mod_cast min_deltaL_add_one (x j)
  · simp [stepT, h, deltaL_self]

lemma rhoT_prevT_le_one {d L : ℕ} [NeZero L] (x : Tor d L) (i : Fin d) :
    rhoT (prevT x i) x ≤ 1 := by
  rw [rhoT_symm]
  simpa [stepT_prevT] using rhoT_stepT_le_one (prevT x i) i

lemma rhoT_mate_le_one {d L : ℕ} [NeZero L] (m : Fin (2 * d)) (x : Tor d L) :
    rhoT (mate m x) x ≤ 1 := by
  unfold mate
  split_ifs
  · exact rhoT_stepT_le_one x (mdir m)
  · exact rhoT_prevT_le_one x (mdir m)

/-- Canonical nearest-integer lift of `v : Tor d L` around basepoint `x₀ : Fin d → ℤ`. -/
def liftT {d L : ℕ} (x₀ : Fin d → ℤ) (v : Tor d L) : Fin d → ℤ :=
  fun j =>
    let u := (v j - (x₀ j : ZMod L)).val
    if 2 * u ≤ L then x₀ j + (u : ℤ) else x₀ j + (u : ℤ) - (L : ℤ)

lemma redT_liftT {d L : ℕ} [NeZero L] (x₀ : Fin d → ℤ) (v : Tor d L) :
    redT (liftT x₀ v) = v := by
  funext j
  unfold redT liftT
  dsimp only
  split_ifs
  · push_cast; rw [ZMod.natCast_zmod_val]; ring
  · push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_self]; ring

private lemma min_sub_val_eq {L : ℕ} [NeZero L] (a b : ZMod L) :
    min (a - b).val (L - (a - b).val) = min (deltaL a b) (L - deltaL a b) := by
  have ha : a.val < L := ZMod.val_lt a
  have hb : b.val < L := ZMod.val_lt b
  have hsub : (a - b).val = if b.val ≤ a.val then a.val - b.val else L + a.val - b.val := by
    have hLpos : 0 < L := NeZero.pos L
    have h1 : (a - b).val = (a.val + (L - b.val)) % L := by
      rw [sub_eq_add_neg, ZMod.val_add, ZMod.neg_val]
      by_cases hb0 : b = 0
      · subst hb0; simp [ZMod.val_zero, Nat.mod_eq_of_lt ha]
      · simp [hb0]
    rw [h1]
    split_ifs with h
    · have : a.val + (L - b.val) = L + (a.val - b.val) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  unfold deltaL
  rw [hsub]
  split_ifs <;> omega

lemma rhoZ_liftT {d L : ℕ} [NeZero L] (x₀ : Fin d → ℤ) (v : Tor d L) :
    rhoZ (liftT x₀ v) x₀ = rhoT v (redT x₀) := by
  have hcoord : ∀ j : Fin d,
      |(liftT x₀ v j : ℝ) - (x₀ j : ℝ)| =
        ((min (deltaL (v j) (redT x₀ j)) (L - deltaL (v j) (redT x₀ j)) : ℕ) : ℝ) := by
    intro j
    unfold liftT redT
    dsimp only
    set u := (v j - (x₀ j : ZMod L)).val
    have hu : u < L := ZMod.val_lt _
    rw [← min_sub_val_eq (v j) (x₀ j : ZMod L)]
    change |(if 2 * u ≤ L then x₀ j + (u : ℤ) else x₀ j + (u : ℤ) - (L : ℤ) : ℤ) - (x₀ j : ℝ)| =
      ((min u (L - u) : ℕ) : ℝ)
    split_ifs with h
    · push_cast
      rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg u)]
      exact_mod_cast (min_eq_left (by omega : u ≤ L - u)).symm
    · push_cast
      have h1 : (x₀ j : ℝ) + (u : ℝ) - (L : ℝ) - (x₀ j : ℝ) = -((L - u : ℕ) : ℝ) := by
        rw [Nat.cast_sub hu.le]; ring
      rw [h1, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (min_eq_right (by omega : L - u ≤ u)).symm
  apply le_antisymm
  · unfold rhoZ
    rw [pi_norm_le_iff_of_nonneg (rhoT_nonneg _ _)]
    intro j
    rw [Real.norm_eq_abs, hcoord j]
    exact coord_le_rhoT v (redT x₀) j
  · unfold rhoT
    rw [pi_norm_le_iff_of_nonneg (rhoZ_nonneg _ _)]
    intro j
    rw [Real.norm_eq_abs, min_deltaL_cast, abs_of_nonneg (Nat.cast_nonneg _), ← hcoord j]
    have := norm_le_pi_norm (fun i : Fin d => (liftT x₀ v i : ℝ) - (x₀ i : ℝ)) j
    simpa [Real.norm_eq_abs, rhoZ] using this

lemma liftT_redT {d L : ℕ} [NeZero L] {x₀ y : Fin d → ℤ}
    (h : rhoZ y x₀ < (L : ℝ) / 2) :
    liftT (L := L) x₀ (redT (L := L) y) = y := by
  funext j
  have hj : |(y j : ℝ) - (x₀ j : ℝ)| < (L : ℝ) / 2 := by
    have := norm_le_pi_norm (fun i : Fin d => (y i : ℝ) - (x₀ i : ℝ)) j
    rw [Real.norm_eq_abs] at this
    exact lt_of_le_of_lt this h
  rw [abs_lt] at hj
  have h1 : -(L : ℤ) < 2 * (y j - x₀ j) := by
    have : -((L : ℝ)) < 2 * ((y j : ℝ) - (x₀ j : ℝ)) := by linarith
    exact_mod_cast this
  have h2 : 2 * (y j - x₀ j) < (L : ℤ) := by
    have : 2 * ((y j : ℝ) - (x₀ j : ℝ)) < (L : ℝ) := by linarith
    exact_mod_cast this
  unfold liftT redT
  dsimp only
  set k : ℤ := y j - x₀ j
  have hcast : ((y j : ZMod L) - (x₀ j : ZMod L)) = (k : ZMod L) := by push_cast [k]; ring
  rw [hcast]
  by_cases hk : 0 ≤ k
  · have hval : (k : ZMod L).val = k.toNat := by
      have hk_eq : (k : ZMod L) = ((k.toNat : ℕ) : ZMod L) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hk]
      rw [hk_eq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hval, ite_eq_left (by omega)]
    omega
  · have hval : (k : ZMod L).val = (L + k).toNat := by
      have hk_eq : (k : ZMod L) = (((L + k).toNat : ℕ) : ZMod L) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; push_cast; simp
      rw [hk_eq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hval, ite_eq_right (by omega)]
    omega

lemma rhoT_redT_eq_rhoZ {d L : ℕ} [NeZero L] {x₀ y : Fin d → ℤ}
    (h : rhoZ y x₀ < (L : ℝ) / 2) :
    rhoT (redT (L := L) y) (redT (L := L) x₀) = rhoZ y x₀ := by
  rw [← rhoZ_liftT, liftT_redT (L := L) h]

lemma liftT_stepT {d L : ℕ} [NeZero L] {x₀ : Fin d → ℤ} {v : Tor d L} {i : Fin d}
    (h : rhoT v (redT x₀) + 1 < (L : ℝ) / 2) :
    liftT x₀ (stepT v i) = Function.update (liftT x₀ v) i (liftT x₀ v i + 1) := by
  set z := Function.update (liftT x₀ v) i (liftT x₀ v i + 1)
  have hred : redT (L := L) z = stepT v i := by
    funext j
    unfold redT z stepT
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, Int.cast_add, Int.cast_one]
      have h0 : (liftT x₀ v j : ZMod L) = v j := congrFun (redT_liftT x₀ v) j
      rw [h0]
    · simp only [Function.update_of_ne hj]
      exact congrFun (redT_liftT x₀ v) j
  have hrho : rhoZ z x₀ < (L : ℝ) / 2 := by
    have hstep : rhoZ z (liftT x₀ v) ≤ 1 := by
      unfold rhoZ
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      by_cases hj : j = i
      · subst hj; simp [z]
      · simp [z, hj]
    calc rhoZ z x₀ ≤ rhoZ z (liftT x₀ v) + rhoZ (liftT x₀ v) x₀ := rhoZ_tri _ _ _
      _ = rhoZ z (liftT x₀ v) + rhoT v (redT x₀) := by rw [rhoZ_liftT]
      _ ≤ 1 + rhoT v (redT x₀) := by linarith
      _ < (L : ℝ) / 2 := by linarith
  rw [← hred, liftT_redT (L := L) hrho]

lemma liftT_injective {d L : ℕ} [NeZero L] (x₀ : Fin d → ℤ) :
    Function.Injective (liftT (L := L) x₀) := by
  intro u v h
  have := congrArg (redT (L := L)) h
  simpa [redT_liftT] using this

lemma boxT_card_le {d L : ℕ} [NeZero L] (x₀ : Fin d → ℤ) {A : ℝ} (_hA : 0 ≤ A) :
    (boxT (L := L) x₀ A).card ≤ (2 * Nat.floor A + 1) ^ d := by
  rw [← card_cubeZ x₀ (Nat.floor A)]
  refine Finset.card_le_card_of_injOn (liftT x₀) ?_ (fun u _ v _ h => liftT_injective x₀ h)
  intro v hv
  have hle : rhoT v (redT x₀) ≤ A := (Finset.mem_filter.mp hv).2
  rw [Finset.mem_coe, mem_cubeZ_iff_rhoZ_le, rhoZ_liftT]
  have hnat : ∃ k : ℕ, rhoT v (redT x₀) = (k : ℝ) := by
    by_cases hd0 : d = 0
    · subst hd0; refine ⟨0, ?_⟩
      unfold rhoT
      have h0 : (fun j : Fin 0 => (min (deltaL (v j) (redT x₀ j)) (L - deltaL (v j) (redT x₀ j)) : ℝ)) = 0 := by
        funext j; exact Fin.elim0 j
      rw [h0, norm_zero]; simp
    · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd0⟩⟩
      let f : Fin d → ℕ := fun j => min (deltaL (v j) (redT x₀ j)) (L - deltaL (v j) (redT x₀ j))
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
      refine ⟨f j₀, ?_⟩
      apply le_antisymm
      · unfold rhoT
        rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
        intro j
        rw [Real.norm_eq_abs, min_deltaL_cast, abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast hj₀ j (Finset.mem_univ j)
      · exact coord_le_rhoT v (redT x₀) j₀
  obtain ⟨k, hk⟩ := hnat
  rw [hk] at hle ⊢
  exact_mod_cast (Nat.le_floor hle)

/-! ## Section 2: Open-edge Dirichlet forms and lifting equality -/

/-- Matching-layer open-edge energy for matching `m` and blocked set `B`. -/
def dirEdge {d L : ℕ} [NeZero L] (B : Finset (Tor d L)) (m : Fin (2 * d)) (v : Tor d L → ℝ) : ℝ :=
  ∑ x : Tor d L,
    if isAnchor m x = true ∧ x ∉ B ∧ stepT x (mdir m) ∉ B then
      (v (stepT x (mdir m)) - v x) ^ 2
    else 0

/-- Full open-edge Dirichlet form on `Tor d L` outside blocked set `B`. -/
def dirAll {d L : ℕ} [NeZero L] (B : Finset (Tor d L)) (v : Tor d L → ℝ) : ℝ :=
  ∑ x : Tor d L, ∑ i : Fin d,
    if x ∉ B ∧ stepT x i ∉ B then (v (stepT x i) - v x) ^ 2 else 0

lemma dirEdge_nonneg {d L : ℕ} [NeZero L] (B : Finset (Tor d L)) (m : Fin (2 * d)) (v : Tor d L → ℝ) :
    0 ≤ dirEdge B m v :=
  Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)

lemma dirAll_nonneg {d L : ℕ} [NeZero L] (B : Finset (Tor d L)) (v : Tor d L → ℝ) :
    0 ≤ dirAll B v :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity))

/-- Summing `dirEdge` over all `2*d` perfect matchings equals `dirAll`. -/
lemma sum_dirEdge_eq_dirAll {d L : ℕ} [NeZero L] (B : Finset (Tor d L)) (v : Tor d L → ℝ) :
    (∑ m : Fin (2 * d), dirEdge B m v) = dirAll B v := by
  unfold dirEdge dirAll
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  let e : Fin d × Bool ≃ Fin (2 * d) :=
    { toFun := fun p => ⟨2 * p.1.val + (if p.2 then 1 else 0), by
        cases p.2 with
        | false => simp
        | true => simp; omega⟩
      invFun := fun m => (mdir m, decide (mpar m = 1))
      left_inv := fun ⟨i, b⟩ => Prod.ext
        (Fin.ext (by
          cases b with
          | false => simp [mdir]
          | true => simp [mdir]; omega))
        (by cases b <;> simp [mpar])
      right_inv := fun m => Fin.ext (by
        dsimp only [mdir, mpar]
        by_cases h : m.val % 2 = 1 <;> simp [h] <;> omega) }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  have hdir_f : mdir (e (i, false)) = i := Fin.ext (by simp [e, mdir])
  have hdir_t : mdir (e (i, true)) = i := Fin.ext (by simp [e, mdir]; omega)
  have hpar_f : mpar (e (i, false)) = 0 := by simp [e, mpar]
  have hpar_t : mpar (e (i, true)) = 1 := by simp [e, mpar]
  simp only [isAnchor, hdir_f, hdir_t, hpar_f, hpar_t]
  have hmod : (x i).val % 2 = 0 ∨ (x i).val % 2 = 1 := by omega
  rcases hmod with hm | hm <;> simp [hm]

lemma dirAll_eq_prod_sum {d L : ℕ} [NeZero L] (B : Finset (Tor d L)) (v : Tor d L → ℝ) :
    dirAll B v = ∑ e : Tor d L × Fin d,
      if e.1 ∉ B ∧ stepT e.1 e.2 ∉ B then (v (stepT e.1 e.2) - v e.1) ^ 2 else 0 := by
  unfold dirAll
  exact (Fintype.sum_prod_type (fun e : Tor d L × Fin d =>
    if e.1 ∉ B ∧ stepT e.1 e.2 ∉ B then (v (stepT e.1 e.2) - v e.1) ^ 2 else 0)).symm

/-- Exact lifting equality between torus `dirAll` and `ℤ^d` punctured Dirichlet energy
(as used in `TothPuncturedLatticeNashExtension`). -/
lemma dirAll_lift_eq {d L : ℕ} [NeZero L] (x₀ : Fin d → ℤ) {A : ℝ} (hA0 : 0 ≤ A)
    {R_lift : ℕ} (hRA : A + 2 ≤ (R_lift : ℝ)) (hRL : (R_lift : ℝ) < (L : ℝ) / 2)
    (B : Finset (Tor d L)) (v : Tor d L → ℝ)
    (hv_supp : ∀ x : Tor d L, A < rhoT x (redT x₀) → v x = 0) :
    let B_lift := (cubeZ x₀ R_lift).filter (fun z => redT z ∈ B)
    let v_lift : (Fin d → ℤ) → ℝ := fun z => if rhoZ z x₀ ≤ A then v (redT z) else 0
    let stepZ := fun (z : Fin d → ℤ) (i : Fin d) => Function.update z i (z i + 1)
    (Function.support v_lift).Finite ∧
    (∑' z : Fin d → ℤ, |v_lift z| ^ 2) = ∑ x : Tor d L, (v x) ^ 2 ∧
    (∑' z : Fin d → ℤ, |v_lift z|) = ∑ x : Tor d L, |v x| ∧
    (∑' e : (Fin d → ℤ) × Fin d,
      if e.1 ∉ B_lift ∧ stepZ e.1 e.2 ∉ B_lift then (v_lift (stepZ e.1 e.2) - v_lift e.1) ^ 2 else 0) =
      dirAll B v := by
  intro B_lift v_lift stepZ
  have hfin_v : (Function.support v_lift).Finite := by
    apply (cubeZ x₀ R_lift).finite_toSet.subset
    intro z hz
    simp only [Function.mem_support, v_lift] at hz
    have hle : rhoZ z x₀ ≤ A := by
      by_contra h; exact hz (ite_eq_right h)
    exact Finset.mem_coe.mpr (mem_cubeZ_iff_rhoZ_le.mpr (by linarith))
  have hv_zero_out : ∀ z : Fin d → ℤ, z ∉ cubeZ x₀ R_lift → v_lift z = 0 := by
    intro z hz
    have hgt : (R_lift : ℝ) < rhoZ z x₀ := lt_of_not_ge (fun h => hz (mem_cubeZ_iff_rhoZ_le.mpr h))
    exact ite_eq_right (by linarith)
  have hred_inj : Set.InjOn (redT (L := L)) (cubeZ x₀ R_lift : Set (Fin d → ℤ)) := by
    intro a ha b hb hab
    have ha' : rhoZ a x₀ < (L : ℝ) / 2 := lt_of_le_of_lt (mem_cubeZ_iff_rhoZ_le.mp ha) hRL
    have hb' : rhoZ b x₀ < (L : ℝ) / 2 := lt_of_le_of_lt (mem_cubeZ_iff_rhoZ_le.mp hb) hRL
    rw [← liftT_redT ha', ← liftT_redT hb', hab]
  have hlift_mem : ∀ x : Tor d L, rhoT x (redT x₀) ≤ A → liftT x₀ x ∈ cubeZ x₀ R_lift := by
    intro x hx
    rw [mem_cubeZ_iff_rhoZ_le, rhoZ_liftT]; linarith
  have hv_sum_fn : ∀ (φ : ℝ → ℝ), φ 0 = 0 →
      (∑' z : Fin d → ℤ, φ (v_lift z)) = ∑ x : Tor d L, φ (v x) := by
    intro φ hφ0
    rw [tsum_eq_sum (s := cubeZ x₀ R_lift) (fun z hz => by rw [hv_zero_out z hz, hφ0])]
    symm
    rw [← Finset.sum_subset (s₁ := boxT x₀ A) (Finset.subset_univ _)]
    · rw [← Finset.sum_subset (s₁ := (cubeZ x₀ R_lift).filter (fun z => rhoZ z x₀ ≤ A))
          (Finset.filter_subset _ _)]
      · refine Finset.sum_nbij (liftT x₀) ?_ ?_ ?_ ?_
        · intro x hx
          have hle : rhoT x (redT x₀) ≤ A := (Finset.mem_filter.mp hx).2
          exact Finset.mem_filter.mpr ⟨hlift_mem x hle, by rw [rhoZ_liftT]; exact hle⟩
        · intro a _ b _ h; exact liftT_injective x₀ h
        · intro z hz
          have hle : rhoZ z x₀ ≤ A := (Finset.mem_filter.mp hz).2
          have hlt : rhoZ z x₀ < (L : ℝ) / 2 := by linarith
          refine ⟨redT z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [rhoT_redT_eq_rhoZ hlt]; exact hle⟩,
            liftT_redT hlt⟩
        · intro x hx
          have hle : rhoT x (redT x₀) ≤ A := (Finset.mem_filter.mp hx).2
          simp [v_lift, rhoZ_liftT, hle, redT_liftT]
      · intro z _ hz
        have hgt : ¬ (rhoZ z x₀ ≤ A) := fun h => hz (Finset.mem_filter.mpr ⟨‹_›, h⟩)
        simp [v_lift, hgt, hφ0]
    · intro x _ hx
      have hgt : A < rhoT x (redT x₀) := lt_of_not_ge (fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      rw [hv_supp x hgt, hφ0]
  refine ⟨hfin_v, ?_, ?_, ?_⟩
  · have h := hv_sum_fn (fun t => |t| ^ 2) (by simp)
    rw [h]; apply Finset.sum_congr rfl; intro x _; exact sq_abs (v x)
  · exact hv_sum_fn (fun t => |t|) (by simp)
  · let S_e : Finset ((Fin d → ℤ) × Fin d) := (cubeZ x₀ R_lift) ×ˢ Finset.univ
    have hstep_dist : ∀ z : Fin d → ℤ, ∀ i : Fin d, rhoZ (stepZ z i) z ≤ 1 := by
      intro z i; unfold rhoZ
      rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro j
      by_cases hj : j = i <;> simp [stepZ, hj]
    have hzero_out : ∀ e : (Fin d → ℤ) × Fin d, e ∉ S_e →
        (if e.1 ∉ B_lift ∧ stepZ e.1 e.2 ∉ B_lift then (v_lift (stepZ e.1 e.2) - v_lift e.1) ^ 2 else 0) = 0 := by
      intro e he
      have hz1 : e.1 ∉ cubeZ x₀ R_lift := fun h => he (Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩)
      have hgt1 : (R_lift : ℝ) < rhoZ e.1 x₀ := lt_of_not_ge (fun h => hz1 (mem_cubeZ_iff_rhoZ_le.mpr h))
      have hgt2 : A < rhoZ (stepZ e.1 e.2) x₀ := by
        have ht := rhoZ_tri e.1 (stepZ e.1 e.2) x₀
        have hs : rhoZ e.1 (stepZ e.1 e.2) ≤ 1 := by rw [rhoZ_symm]; exact hstep_dist e.1 e.2
        linarith
      have hv1 : v_lift e.1 = 0 := ite_eq_right (by linarith)
      have hv2 : v_lift (stepZ e.1 e.2) = 0 := ite_eq_right (by linarith)
      simp [hv1, hv2]
    rw [tsum_eq_sum hzero_out, dirAll_eq_prod_sum]
    -- Restrict both finite sums to edges whose endpoints stay within `R_lift - 1`:
    let S_in : Finset ((Fin d → ℤ) × Fin d) := (cubeZ x₀ (R_lift - 1)) ×ˢ Finset.univ
    let T_in : Finset (Tor d L × Fin d) := (boxT x₀ (A + 1)) ×ˢ Finset.univ
    have hR1 : (A + 1 : ℝ) ≤ ((R_lift - 1 : ℕ) : ℝ) := by
      have : 1 ≤ R_lift := by
        have : (1 : ℝ) ≤ (R_lift : ℝ) := by linarith
        exact_mod_cast this
      rw [Nat.cast_sub this]; push_cast; linarith
    have hS_sub : S_in ⊆ S_e := by
      intro e he
      rcases Finset.mem_product.mp he with ⟨h1, h2⟩
      refine Finset.mem_product.mpr ⟨mem_cubeZ_iff_rhoZ_le.mpr ?_, h2⟩
      have hle := mem_cubeZ_iff_rhoZ_le.mp h1
      have : ((R_lift - 1 : ℕ) : ℝ) ≤ (R_lift : ℝ) := by exact_mod_cast Nat.sub_le R_lift 1
      linarith
    rw [← Finset.sum_subset hS_sub]
    · symm
      rw [← Finset.sum_subset (s₁ := T_in) (Finset.subset_univ _)]
      · -- Map `T_in` injectively into `S_in` via `(x, i) ↦ (liftT x₀ x, i)`:
        have hS_sub2 : (S_in.filter (fun e => rhoZ e.1 x₀ ≤ A + 1)) ⊆ S_in := Finset.filter_subset _ _
        rw [← Finset.sum_subset hS_sub2]
        · refine Finset.sum_nbij (fun e => (liftT x₀ e.1, e.2)) ?_ ?_ ?_ ?_
          · intro e he
            have hle : rhoT e.1 (redT x₀) ≤ A + 1 := (Finset.mem_filter.mp (Finset.mem_product.mp he).1).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_cubeZ_iff_rhoZ_le.mpr ?_, Finset.mem_univ _⟩, ?_⟩
            · rw [rhoZ_liftT]; linarith
            · rw [rhoZ_liftT]; exact hle
          · intro a _ b _ h
            injection h with h1 h2
            exact Prod.ext (liftT_injective x₀ h1) h2
          · intro e he
            have hle : rhoZ e.1 x₀ ≤ A + 1 := (Finset.mem_filter.mp he).2
            have hlt : rhoZ e.1 x₀ < (L : ℝ) / 2 := by linarith
            refine ⟨(redT e.1, e.2), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by rw [rhoT_redT_eq_rhoZ hlt]; exact hle⟩, Finset.mem_univ _⟩, ?_⟩
            exact Prod.ext (liftT_redT hlt) rfl
          · intro e he
            have hle : rhoT e.1 (redT x₀) ≤ A + 1 := (Finset.mem_filter.mp (Finset.mem_product.mp he).1).2
            have hlt1 : rhoZ (liftT x₀ e.1) x₀ < (L : ℝ) / 2 := by rw [rhoZ_liftT]; linarith
            have hstep_eq : stepZ (liftT x₀ e.1) e.2 = liftT x₀ (stepT e.1 e.2) :=
              (liftT_stepT (by linarith)).symm
            have h1_in : liftT x₀ e.1 ∈ cubeZ x₀ R_lift := mem_cubeZ_iff_rhoZ_le.mpr (by rw [rhoZ_liftT]; linarith)
            have h2_in : stepZ (liftT x₀ e.1) e.2 ∈ cubeZ x₀ R_lift := by
              rw [hstep_eq, mem_cubeZ_iff_rhoZ_le, rhoZ_liftT]
              have := rhoT_tri (stepT e.1 e.2) e.1 (redT x₀)
              have := rhoT_stepT_le_one e.1 e.2
              linarith
            have hiff : (e.1 ∉ B ∧ stepT e.1 e.2 ∉ B) ↔
                (liftT x₀ e.1 ∉ B_lift ∧ stepZ (liftT x₀ e.1) e.2 ∉ B_lift) := by
              rw [hstep_eq] at h2_in
              simp [B_lift, h1_in, h2_in, hstep_eq, redT_liftT]
            have hv1 : v_lift (liftT x₀ e.1) = v e.1 := by
              unfold v_lift; rw [rhoZ_liftT, redT_liftT]
              split_ifs with h
              · rfl
              · exact (hv_supp e.1 (lt_of_not_ge h)).symm
            have hv2 : v_lift (stepZ (liftT x₀ e.1) e.2) = v (stepT e.1 e.2) := by
              rw [hstep_eq]; unfold v_lift; rw [rhoZ_liftT, redT_liftT]
              split_ifs with h
              · rfl
              · exact (hv_supp (stepT e.1 e.2) (lt_of_not_ge h)).symm
            exact ite_eq_ite_of_iff hiff (fun _ => by rw [hv1, hv2]) (fun _ => rfl)
        · intro e _ he
          have hgt : A + 1 < rhoZ e.1 x₀ := lt_of_not_ge (fun h => he (Finset.mem_filter.mpr ⟨‹_›, h⟩))
          have hgt2 : A < rhoZ (stepZ e.1 e.2) x₀ := by
            have := rhoZ_tri e.1 (stepZ e.1 e.2) x₀
            have : rhoZ e.1 (stepZ e.1 e.2) ≤ 1 := by rw [rhoZ_symm]; exact hstep_dist e.1 e.2
            linarith
          simp [v_lift, show ¬(rhoZ e.1 x₀ ≤ A) by linarith, show ¬(rhoZ (stepZ e.1 e.2) x₀ ≤ A) by linarith]
      · intro e _ he
        have hgt : A + 1 < rhoT e.1 (redT x₀) := lt_of_not_ge (fun h => he (Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, Finset.mem_univ _⟩))
        have hgt2 : A < rhoT (stepT e.1 e.2) (redT x₀) := by
          have := rhoT_tri e.1 (stepT e.1 e.2) (redT x₀)
          have : rhoT e.1 (stepT e.1 e.2) ≤ 1 := by rw [rhoT_symm]; exact rhoT_stepT_le_one e.1 e.2
          linarith
        rw [hv_supp e.1 (by linarith), hv_supp (stepT e.1 e.2) hgt2]
        simp
    · intro e _ he
      have hgt : ((R_lift - 1 : ℕ) : ℝ) < rhoZ e.1 x₀ := lt_of_not_ge (fun h =>
        he (Finset.mem_product.mpr ⟨mem_cubeZ_iff_rhoZ_le.mpr h, Finset.mem_univ _⟩))
      have hgt2 : A < rhoZ (stepZ e.1 e.2) x₀ := by
        have := rhoZ_tri e.1 (stepZ e.1 e.2) x₀
        have : rhoZ e.1 (stepZ e.1 e.2) ≤ 1 := by rw [rhoZ_symm]; exact hstep_dist e.1 e.2
        linarith
      simp [v_lift, show ¬(rhoZ e.1 x₀ ≤ A) by linarith, show ¬(rhoZ (stepZ e.1 e.2) x₀ ≤ A) by linarith]

/-! ## Section 3: Symmetry, box-killed propagation, and exact 1-layer/1-round dissipation -/

lemma sum_sub_tele {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ k : Fin n, (f k.castSucc - f k.succ) = f 0 - f ⟨n, by omega⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hstep : ∀ i : Fin n, f i.castSucc.succ = f i.succ.castSucc :=
      fun i => congrArg f (Fin.ext rfl)
    simp_rw [hstep]
    rw [ih (fun i => f i.castSucc)]
    have h0 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
    have h1 : (⟨n, by omega⟩ : Fin (n + 1)).castSucc = (⟨n, by omega⟩ : Fin (n + 2)) := rfl
    have h2 : (Fin.last n).castSucc = (⟨n, by omega⟩ : Fin (n + 2)) := rfl
    have h3 : (Fin.last n).succ = (⟨n + 1, by omega⟩ : Fin (n + 2)) := Fin.ext (by simp [Fin.last])
    rw [h0, h1, h2, h3]; ring

lemma isAnchor_mate {d L : ℕ} [NeZero L] (hL : Even L) (m : Fin (2 * d)) (x : Tor d L) :
    isAnchor m (mate m x) = !isAnchor m x := by
  unfold mate
  split_ifs with h
  · exact isAnchor_stepT hL m x
  · have h1 := isAnchor_stepT hL m (prevT x (mdir m))
    rw [stepT_prevT] at h1
    cases hb : isAnchor m (prevT x (mdir m)) <;> simp [hb] at h1 <;> simp [h1]

lemma layerPerm_eq_self_or_mate {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ω : SwCfg d L N hd) (s : Fin (numLayers d N)) (x : Tor d L) :
    layerPerm hL hd ω s x = x ∨ layerPerm hL hd ω s x = mate (layerM hd s) x := by
  unfold layerPerm; dsimp only [Equiv.coe_fn_mk]
  split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

lemma layerPerm_involutive {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ω : SwCfg d L N hd) (s : Fin (numLayers d N)) (x : Tor d L) :
    layerPerm hL hd ω s (layerPerm hL hd ω s x) = x :=
  (layerPerm hL hd ω s).left_inv x

/-- `extLayerMat` is symmetric at every single layer `s`. -/
lemma extLayerMat_symm {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (s : Fin (numLayers d N)) :
    (extLayerMat hL hd hN β P ω s)ᵀ = extLayerMat hL hd hN β P ω s := by
  ext x y
  simp only [Matrix.transpose_apply]
  unfold extLayerMat
  set B := blockedAtLayer hL hd hN P s ω
  set m := layerM hd s
  by_cases hy : y ∉ B ∧ mate m y ∉ B
  · by_cases hxy : x = y
    · subst hxy; simp [hy]
    · by_cases hxm : x = mate m y
      · subst hxm
        have hmy : mate m (mate m y) = y := mate_invol hL m y
        have hne : y ≠ mate m y := (mate_ne hL m y).symm
        simp [hy, hmy, hne, hne.symm]
      · simp only [hy, and_self, hxy, hxm, ite_false]
        by_cases hx : x ∉ B ∧ mate m x ∉ B
        · have hyx : y ≠ x := Ne.symm hxy
          have hymx : y ≠ mate m x := fun h => hxm (by rw [h, mate_invol hL m x])
          simp [hx, hyx, hymx]
        · have hlp : y ≠ layerPerm hL hd ω s x := by
            intro h
            rcases layerPerm_eq_self_or_mate hL hd ω s x with heq | heq
            · rw [heq] at h; exact hxy h.symm
            · rw [heq] at h; exact hxm (by rw [h, mate_invol hL m x])
          simp [hx, hlp]
  · by_cases hx : x ∉ B ∧ mate m x ∉ B
    · have hne1 : x ≠ y := fun h => hy (h ▸ hx)
      have hne2 : y ≠ mate m x := by
        intro h
        have hm := mate_invol hL m x
        exact hy ⟨h ▸ hx.2, by rw [h, hm]; exact hx.1⟩
      have hlp : x ≠ layerPerm hL hd ω s y := by
        intro h
        rcases layerPerm_eq_self_or_mate hL hd ω s y with heq | heq
        · rw [heq] at h; exact hne1 h
        · rw [heq] at h; exact hne2 (by rw [h, mate_invol hL m y])
      simp [hy, hx, hne1.symm, hne2, hlp]
    · simp only [hy, hx, ite_false]
      have hiff : (x = layerPerm hL hd ω s y) ↔ (y = layerPerm hL hd ω s x) := by
        constructor <;> intro h <;> rw [h, layerPerm_involutive]
      exact ite_eq_ite_of_iff hiff.symm (fun _ => rfl) (fun _ => rfl)

/-- `extLayerMat` for `P = Finset.univ` equals ordinary `rwLayerMat` (since `blockedSet = ∅`). -/
lemma blockedSet_univ_empty {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (ω : SwCfg d L N hd) :
    blockedSet hL hd hN Finset.univ ω = ∅ := by
  ext v
  simp only [blockedSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
    not_forall, not_not]
  exact ⟨0, trivial⟩

lemma extLayerMat_univ_eq_rwLayerMat {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (ω : SwCfg d L N hd) (s : Fin (numLayers d N)) :
    extLayerMat hL hd hN β Finset.univ ω s = rwLayerMat hd β s := by
  ext y x
  unfold extLayerMat rwLayerMat blockedAtLayer
  simp [blockedSet_univ_empty]

/-- Box-killed single-layer matrix on `boxT x₀ A`. -/
def extLayerBox {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (s : Fin (numLayers d N)) : Matrix (Tor d L) (Tor d L) ℝ :=
  fun y x => if y ∈ boxT x₀ A ∧ x ∈ boxT x₀ A then extLayerMat hL hd hN β P ω s y x else 0

/-- Box-killed `k`-layer propagation matrix starting at layer `s`. -/
def extSegBox {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (s : Fin (numLayers d N)) : ℕ → Matrix (Tor d L) (Tor d L) ℝ
  | 0 => 1
  | k + 1 => extLayerBox hL hd hN β P ω x₀ A (cycLayer s k) *
      extSegBox hL hd hN β P ω x₀ A s k

lemma extLayerBox_symm {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (s : Fin (numLayers d N)) :
    (extLayerBox hL hd hN β P ω x₀ A s)ᵀ = extLayerBox hL hd hN β P ω x₀ A s := by
  ext y x
  simp only [Matrix.transpose_apply, extLayerBox]
  exact ite_eq_ite_of_iff and_comm (fun _ => congrFun (congrFun (extLayerMat_symm hL hd hN β P ω s) y) x)
    (fun _ => rfl)

lemma extLayerBox_nonneg {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (x₀ : Fin d → ℤ) (A : ℝ) (s : Fin (numLayers d N)) (y x : Tor d L) :
    0 ≤ extLayerBox hL hd hN β P ω x₀ A s y x := by
  unfold extLayerBox
  split_ifs
  · exact extLayerMat_nonneg hL hd hN hβ P ω s y x
  · exact le_rfl

lemma extLayerBox_le_extLayerMat {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (x₀ : Fin d → ℤ) (A : ℝ) (s : Fin (numLayers d N)) (y x : Tor d L) :
    extLayerBox hL hd hN β P ω x₀ A s y x ≤ extLayerMat hL hd hN β P ω s y x := by
  unfold extLayerBox
  split_ifs
  · exact le_rfl
  · exact extLayerMat_nonneg hL hd hN hβ P ω s y x

lemma extSegBox_nonneg {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (x₀ : Fin d → ℤ) (A : ℝ) (s : Fin (numLayers d N)) (k : ℕ) (y x : Tor d L) :
    0 ≤ extSegBox hL hd hN β P ω x₀ A s k y x := by
  induction k generalizing y x with
  | zero => simp [extSegBox, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    change 0 ≤ (extLayerBox hL hd hN β P ω x₀ A (cycLayer s k) *
      extSegBox hL hd hN β P ω x₀ A s k) y x
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg (fun z _ => mul_nonneg
      (extLayerBox_nonneg hL hd hN hβ P ω x₀ A _ y z) (ih z x))

lemma extSegBox_le_extSegMat {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (x₀ : Fin d → ℤ) (A : ℝ) (s : Fin (numLayers d N)) (k : ℕ) (y x : Tor d L) :
    extSegBox hL hd hN β P ω x₀ A s k y x ≤ extSegMat hL hd hN β P ω s k y x := by
  induction k generalizing y x with
  | zero => simp [extSegBox, extSegMat]
  | succ k ih =>
    change (extLayerBox hL hd hN β P ω x₀ A (cycLayer s k) *
      extSegBox hL hd hN β P ω x₀ A s k) y x ≤
      (extLayerMat hL hd hN β P ω (cycLayer s k) * extSegMat hL hd hN β P ω s k) y x
    rw [Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_le_sum
    intro z _
    exact mul_le_mul (extLayerBox_le_extLayerMat hL hd hN hβ P ω x₀ A _ y z) (ih z x)
      (extSegBox_nonneg hL hd hN hβ P ω x₀ A s k z x)
      (extLayerMat_nonneg hL hd hN hβ P ω _ y z)

lemma extSegBox_col_sum_le {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (x₀ : Fin d → ℤ) (A : ℝ) (s : Fin (numLayers d N)) (k : ℕ) (x : Tor d L) :
    ∑ y : Tor d L, extSegBox hL hd hN β P ω x₀ A s k y x ≤ 1 := by
  calc ∑ y : Tor d L, extSegBox hL hd hN β P ω x₀ A s k y x
      ≤ ∑ y : Tor d L, extSegMat hL hd hN β P ω s k y x :=
        Finset.sum_le_sum (fun y _ => extSegBox_le_extSegMat hL hd hN hβ P ω x₀ A s k y x)
    _ = 1 := (extSegMat_doubly_stoch hL hd hN hβ P ω s k).2.2 x

lemma extSegBox_row_sum_le {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (x₀ : Fin d → ℤ) (A : ℝ) (s : Fin (numLayers d N)) (k : ℕ) (y : Tor d L) :
    ∑ x : Tor d L, extSegBox hL hd hN β P ω x₀ A s k y x ≤ 1 := by
  calc ∑ x : Tor d L, extSegBox hL hd hN β P ω x₀ A s k y x
      ≤ ∑ x : Tor d L, extSegMat hL hd hN β P ω s k y x :=
        Finset.sum_le_sum (fun x _ => extSegBox_le_extSegMat hL hd hN hβ P ω x₀ A s k y x)
    _ = 1 := (extSegMat_doubly_stoch hL hd hN hβ P ω s k).2.1 y

lemma extSegBox_add {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (x₀ : Fin d → ℤ) (A : ℝ) (s : Fin (numLayers d N)) (k₁ k₂ : ℕ) :
    extSegBox hL hd hN β P ω x₀ A s (k₁ + k₂) =
      extSegBox hL hd hN β P ω x₀ A (cycLayer s k₁) k₂ *
      extSegBox hL hd hN β P ω x₀ A s k₁ := by
  induction k₂ with
  | zero => simp [extSegBox]
  | succ k₂ ih =>
    rw [← Nat.add_assoc]
    change extLayerBox hL hd hN β P ω x₀ A (cycLayer s (k₁ + k₂)) *
        extSegBox hL hd hN β P ω x₀ A s (k₁ + k₂) =
      (extLayerBox hL hd hN β P ω x₀ A (cycLayer (cycLayer s k₁) k₂) *
        extSegBox hL hd hN β P ω x₀ A (cycLayer s k₁) k₂) *
        extSegBox hL hd hN β P ω x₀ A s k₁
    rw [ih, Matrix.mul_assoc]
    congr 2
    apply Fin.ext
    simp [cycLayer, Nat.add_assoc]

lemma extLayerBox_mulVec_of_supp {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (x₀ : Fin d → ℤ) (A : ℝ) (s : Fin (numLayers d N)) (v : Tor d L → ℝ)
    (hv : ∀ x, x ∉ boxT x₀ A → v x = 0) (y : Tor d L) :
    (extLayerBox hL hd hN β P ω x₀ A s *ᵥ v) y =
      if y ∈ boxT x₀ A then (extLayerMat hL hd hN β P ω s *ᵥ v) y else 0 := by
  simp only [Matrix.mulVec, dotProduct, extLayerBox]
  by_cases hy : y ∈ boxT x₀ A
  · simp only [hy, true_and, ite_true]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ boxT x₀ A
    · simp [hx]
    · simp [hx, hv x hx]
  · simp [hy]

/-- Squared `L²` norm on `Tor d L`. -/
def normSqT {d L : ℕ} [NeZero L] (v : Tor d L → ℝ) : ℝ := ∑ x : Tor d L, (v x) ^ 2

lemma normSqT_nonneg {d L : ℕ} [NeZero L] (v : Tor d L → ℝ) : 0 ≤ normSqT v :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- Exact pairing sum identity over anchor vertices of a matching `m`. -/
private lemma sum_tor_eq_sum_anchors {d L : ℕ} [NeZero L] (hL : Even L)
    (m : Fin (2 * d)) (f : Tor d L → ℝ) :
    (∑ x : Tor d L, f x) =
      ∑ x : Tor d L, if isAnchor m x = true then f x + f (stepT x (mdir m)) else 0 := by
  have hpart : (∑ x : Tor d L, f x) =
      (∑ x : Tor d L, if isAnchor m x = true then f x else 0) +
      (∑ x : Tor d L, if isAnchor m x = false then f x else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    cases isAnchor m x <;> simp
  rw [hpart]
  have hnon : (∑ x : Tor d L, if isAnchor m x = false then f x else 0) =
      ∑ x : Tor d L, if isAnchor m x = true then f (stepT x (mdir m)) else 0 := by
    let e : Tor d L ≃ Tor d L :=
      { toFun := fun x => stepT x (mdir m)
        invFun := fun x => prevT x (mdir m)
        left_inv := fun x => prevT_stepT x (mdir m)
        right_inv := fun x => stepT_prevT x (mdir m) }
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro x _
    have hflip : isAnchor m (stepT x (mdir m)) = !(isAnchor m x) := by
      have hm : mate m (if isAnchor m x = true then x else prevT x (mdir m)) = _ := rfl
      have hfl := isAnchor_mate hL m x
      by_cases ha : isAnchor m x = true
      · simp [mate, ha] at hfl; simp [ha, hfl]
      · have hfa : isAnchor m x = false := Bool.eq_false_iff.mpr ha
        have hfl2 := isAnchor_mate hL m (stepT x (mdir m))
        have hprev : prevT (stepT x (mdir m)) (mdir m) = x := prevT_stepT x (mdir m)
        cases hb : isAnchor m (stepT x (mdir m))
        · exfalso
          simp [mate, hb, hprev, hfa] at hfl2
        · simp [hfa]
    change (if isAnchor m (stepT x (mdir m)) = false then f (stepT x (mdir m)) else 0) = _
    rw [hflip]
    cases isAnchor m x <;> simp
  rw [hnon, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases isAnchor m x <;> simp

/-- Exact single-layer action of `extLayerMat` on an anchor pair `(a, b = stepT a i)`. -/
private lemma extLayerMat_mulVec_pair {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (s : Fin (numLayers d N))
    (v : Tor d L → ℝ) (a : Tor d L) (ha : isAnchor (layerM hd s) a = true) :
    let m := layerM hd s
    let b := stepT a (mdir m)
    let B := blockedAtLayer hL hd hN P s ω
    let p := pEdge β N
    let w := extLayerMat hL hd hN β P ω s *ᵥ v
    (a ∉ B ∧ b ∉ B → w a = (1 - p) * v a + p * v b ∧ w b = p * v a + (1 - p) * v b) ∧
    (¬ (a ∉ B ∧ b ∉ B) →
      (w a = v a ∧ w b = v b ∧ ω (Sum.inl (edgeSwOf hL hd s a)) = false) ∨
      (w a = v b ∧ w b = v a ∧ ω (Sum.inl (edgeSwOf hL hd s a)) = true)) := by
  intro m b B p w
  have hm_a : mate m a = b := by unfold mate; simp [m, ha, b]
  have hm_b : mate m b = a := by rw [← hm_a]; exact mate_invol hL m a
  have hne : a ≠ b := by rw [← hm_a]; exact (mate_ne hL m a).symm
  have heval : ∀ y : Tor d L, w y =
      ∑ x : Tor d L, extLayerMat hL hd hN β P ω s x y * v x := by
    intro y
    change ∑ x, extLayerMat hL hd hN β P ω s y x * v x = _
    apply Finset.sum_congr rfl
    intro x _
    have hsym := congrFun (congrFun (extLayerMat_symm hL hd hN β P ω s) y) x
    simp only [Matrix.transpose_apply] at hsym
    rw [hsym]
  constructor
  · intro hopen
    have haB : a ∉ blockedAtLayer hL hd hN P s ω := hopen.1
    have hbB : b ∉ blockedAtLayer hL hd hN P s ω := hopen.2
    have hma : mate (layerM hd s) a = b := hm_a
    have hmb : mate (layerM hd s) b = a := hm_b
    constructor
    · rw [heval a, ← Finset.sum_subset (s₁ := {a, b}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne]; unfold extLayerMat
        simp [haB, hbB, hma, hne.symm, p]
      · intro x _ hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        unfold extLayerMat
        simp [haB, hbB, hma, hx.1, hx.2]
    · rw [heval b, ← Finset.sum_subset (s₁ := {a, b}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne]; unfold extLayerMat
        simp [haB, hbB, hmb, hne, p]
      · intro x _ hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        unfold extLayerMat
        simp [haB, hbB, hmb, hx.1, hx.2]
  · intro hblk
    have hblk_a : ¬ (a ∉ B ∧ mate m a ∉ B) := hm_a.symm ▸ hblk
    have hblk_b : ¬ (b ∉ B ∧ mate m b ∉ B) := fun h => hblk ⟨hm_b ▸ h.2, h.1⟩
    have hwa : w a = v (layerPerm hL hd ω s a) := by
      rw [heval a, Finset.sum_eq_single (layerPerm hL hd ω s a)]
      · unfold extLayerMat; simp [hblk_a, B, m]
      · intro x _ hne'; unfold extLayerMat; simp [hblk_a, hne', B, m]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hwb : w b = v (layerPerm hL hd ω s b) := by
      rw [heval b, Finset.sum_eq_single (layerPerm hL hd ω s b)]
      · unfold extLayerMat; simp [hblk_b, B, m]
      · intro x _ hne'; unfold extLayerMat; simp [hblk_b, hne', B, m]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsw_b : edgeSwOf hL hd s b = edgeSwOf hL hd s a := by
      have hb_not : isAnchor m b = false := by
        have := isAnchor_mate hL m a; rw [hm_a, ha] at this; exact this
      unfold edgeSwOf
      simp [m, ha, hb_not, b, prevT_stepT]
    cases hbit : ω (Sum.inl (edgeSwOf hL hd s a)) with
    | false =>
      left
      have hlpa : layerPerm hL hd ω s a = a := by unfold layerPerm; simp [hbit]
      have hlpb : layerPerm hL hd ω s b = b := by unfold layerPerm; simp [hsw_b, hbit]
      exact ⟨by rw [hwa, hlpa], by rw [hwb, hlpb], rfl⟩
    | true =>
      right
      have hlpa : layerPerm hL hd ω s a = b := by unfold layerPerm; simp [hbit, hm_a, m]
      have hlpb : layerPerm hL hd ω s b = a := by unfold layerPerm; simp [hsw_b, hbit, hm_b, m]
      exact ⟨by rw [hwa, hlpa], by rw [hwb, hlpb], rfl⟩

/-- Exact single-layer `L²` norm drop identity (holds ALWAYS, even with exposed jumps!). -/
lemma extLayerMat_normSq_drop {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (s : Fin (numLayers d N))
    (v : Tor d L → ℝ) :
    normSqT v - normSqT (extLayerMat hL hd hN β P ω s *ᵥ v) =
      2 * pEdge β N * (1 - pEdge β N) * dirEdge (blockedAtLayer hL hd hN P s ω) (layerM hd s) v := by
  unfold normSqT dirEdge
  rw [sum_tor_eq_sum_anchors hL (layerM hd s) (fun x => (v x) ^ 2),
    sum_tor_eq_sum_anchors hL (layerM hd s) (fun x => ((extLayerMat hL hd hN β P ω s *ᵥ v) x) ^ 2),
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : isAnchor (layerM hd s) a = true
  · simp only [ha, true_and, ite_true]
    have hpair := extLayerMat_mulVec_pair hL hd hN β P ω s v a ha
    by_cases hopen : a ∉ blockedAtLayer hL hd hN P s ω ∧
        stepT a (mdir (layerM hd s)) ∉ blockedAtLayer hL hd hN P s ω
    · simp only [hopen.1, hopen.2, not_false_eq_true, and_self, ite_true]
      obtain ⟨hwa, hwb⟩ := hpair.1 hopen
      rw [hwa, hwb]; ring
    · simp only [hopen, ite_false, mul_zero]
      rcases hpair.2 hopen with ⟨hwa, hwb, _⟩ | ⟨hwa, hwb, _⟩ <;> rw [hwa, hwb] <;> ring
  · simp [ha]

/-- Layer `s` has no exposed (used) switch turned ON. -/
def JumpFreeLayer {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (s : Fin (numLayers d N)) : Prop :=
  ∀ e : EdgeSw d L N hd, e.1.1 = s → Sum.inl e ∈ usedSw (blockedSet hL hd hN P ω) →
    ω (Sum.inl e) = false

/-- Round of `2*d` layers starting at `s` has no exposed (used) switch turned ON. -/
def JumpFreeRound {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (s : Fin (numLayers d N)) : Prop :=
  ∀ k : Fin (2 * d), JumpFreeLayer hL hd hN P ω (cycLayer s k.val)

lemma extLayerMat_step_sq_of_jumpFree {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (s : Fin (numLayers d N))
    (hjf : JumpFreeLayer hL hd hN P ω s) (v : Tor d L → ℝ) :
    normSqT (extLayerMat hL hd hN β P ω s *ᵥ v - v) =
      2 * (pEdge β N) ^ 2 * dirEdge (blockedAtLayer hL hd hN P s ω) (layerM hd s) v := by
  unfold normSqT dirEdge
  rw [sum_tor_eq_sum_anchors hL (layerM hd s) (fun x => ((extLayerMat hL hd hN β P ω s *ᵥ v - v) x) ^ 2),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : isAnchor (layerM hd s) a = true
  · simp only [ha, true_and, ite_true, Pi.sub_apply]
    have hpair := extLayerMat_mulVec_pair hL hd hN β P ω s v a ha
    by_cases hopen : a ∉ blockedAtLayer hL hd hN P s ω ∧
        stepT a (mdir (layerM hd s)) ∉ blockedAtLayer hL hd hN P s ω
    · simp only [hopen.1, hopen.2, not_false_eq_true, and_self, ite_true]
      obtain ⟨hwa, hwb⟩ := hpair.1 hopen
      rw [hwa, hwb]; ring
    · simp only [hopen, ite_false, mul_zero]
      have hused : Sum.inl (edgeSwOf hL hd s a) ∈ usedSw (blockedSet hL hd hN P ω) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hor : a ∈ blockedAtLayer hL hd hN P s ω ∨
            stepT a (mdir (layerM hd s)) ∈ blockedAtLayer hL hd hN P s ω := by
          rw [not_and_or, not_not, not_not] at hopen; exact hopen
        have hpa : portA (Sum.inl (edgeSwOf hL hd s a)) = Sum.inl (s, a) := by
          simp [portA, edgeSwOf, ha]
        have hpb : portB (Sum.inl (edgeSwOf hL hd s a)) =
            Sum.inl (s, stepT a (mdir (layerM hd s))) := by
          simp [portB, edgeSwOf, ha]
        rcases hor with haB | hbB
        · left; rw [hpa]; exact (Finset.mem_filter.mp haB).2
        · right; rw [hpb]; exact (Finset.mem_filter.mp hbB).2
      have hlayer : (edgeSwOf hL hd s a).1.1 = s := by simp [edgeSwOf, ha]
      have hfalse : ω (Sum.inl (edgeSwOf hL hd s a)) = false := hjf _ hlayer hused
      rcases hpair.2 hopen with ⟨hwa, hwb, _⟩ | ⟨_, _, htrue⟩
      · rw [hwa, hwb]; ring
      · rw [hfalse] at htrue; exact absurd htrue (by decide)
  · simp [ha]

lemma blockedAtLayer_next_of_jumpFree_of {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {P : Finset (VNet d L N)} (hSoft : softPins d L N ⊆ P) (ω : SwCfg d L N hd)
    (s : Fin (numLayers d N))
    (hjf : JumpFreeLayer hL hd hN P ω s) :
    blockedAtLayer hL hd hN P (nextLayer s) ω =
      blockedAtLayer hL hd hN P s ω := by
  have hstay : ∀ z, z ∈ blockedAtLayer hL hd hN P s ω → layerPerm hL hd ω s z = z := by
    intro z hz
    have hused : Sum.inl (edgeSwOf hL hd s z) ∈ usedSw (blockedSet hL hd hN P ω) := by
      simp only [usedSw, Finset.mem_filter, Finset.mem_univ, true_and]
      have hz' : Sum.inl (s, z) ∈ blockedSet hL hd hN P ω := (Finset.mem_filter.mp hz).2
      by_cases ha : isAnchor (layerM hd s) z = true
      · left; simp [portA, edgeSwOf, ha]; exact hz'
      · right; simp [portB, edgeSwOf, ha, stepT_prevT]; exact hz'
    have hlay : (edgeSwOf hL hd s z).1.1 = s := by unfold edgeSwOf; split_ifs <;> rfl
    have hf := hjf _ hlay hused
    unfold layerPerm; simp [hf]
  ext x
  have h1 := layerPerm_mem_blockedAtLayer_of hL hd hN hSoft ω s x
  constructor
  · intro hx'
    by_contra hx
    have hlp_in : layerPerm hL hd ω s x ∈ blockedAtLayer hL hd hN P s ω := by
      have := layerPerm_mem_blockedAtLayer_of hL hd hN hSoft ω s (layerPerm hL hd ω s x)
      rw [layerPerm_involutive] at this
      exact this.mp hx'
    have hstay2 := hstay (layerPerm hL hd ω s x) hlp_in
    rw [layerPerm_involutive] at hstay2
    exact hx (hstay2 ▸ hlp_in)
  · intro hx
    rw [← hstay x hx]
    exact h1.mpr hx

lemma blockedAtLayer_next_of_jumpFree {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (ω : SwCfg d L N hd)
    (s : Fin (numLayers d N))
    (hjf : JumpFreeLayer hL hd hN (softPins d L N ∪ testPins s₀ T₀) ω s) :
    blockedAtLayer hL hd hN (softPins d L N ∪ testPins s₀ T₀) (nextLayer s) ω =
      blockedAtLayer hL hd hN (softPins d L N ∪ testPins s₀ T₀) s ω :=
  blockedAtLayer_next_of_jumpFree_of hL hd hN Finset.subset_union_left ω s hjf

lemma blockedAtLayer_const_of_jumpFreeRound_of {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (hN : 0 < N) {P : Finset (VNet d L N)} (hSoft : softPins d L N ⊆ P) (ω : SwCfg d L N hd)
    (s : Fin (numLayers d N))
    (hjf : JumpFreeRound hL hd hN P ω s) :
    ∀ k ≤ 2 * d,
      blockedAtLayer hL hd hN P (cycLayer s k) ω =
      blockedAtLayer hL hd hN P s ω := by
  intro k hk
  induction k with
  | zero => rw [cycLayer_zero]
  | succ k ih =>
    rw [cycLayer_succ s k, blockedAtLayer_next_of_jumpFree_of hL hd hN hSoft ω _ (hjf ⟨k, by omega⟩),
      ih (by omega)]

lemma blockedAtLayer_const_of_jumpFreeRound {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (hN : 0 < N) (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (ω : SwCfg d L N hd)
    (s : Fin (numLayers d N))
    (hjf : JumpFreeRound hL hd hN (softPins d L N ∪ testPins s₀ T₀) ω s) :
    ∀ k ≤ 2 * d,
      blockedAtLayer hL hd hN (softPins d L N ∪ testPins s₀ T₀) (cycLayer s k) ω =
      blockedAtLayer hL hd hN (softPins d L N ∪ testPins s₀ T₀) s ω :=
  blockedAtLayer_const_of_jumpFreeRound_of hL hd hN Finset.subset_union_left ω s hjf

/-- Union bound: probability that a round is NOT jump-free is at most `d * L^d * β / N`. -/
lemma cfgProb_not_jumpFreeRound_le {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (P : Finset (VNet d L N)) (s : Fin (numLayers d N)) :
    cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => ¬ JumpFreeRound hL hd hN P ω s) ≤
      (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) := by
  let S_sw : Finset (EdgeSw d L N hd) :=
    Finset.univ.filter (fun e => ∃ k : Fin (2 * d), e.1.1 = cycLayer s k.val)
  have hsub : ∀ ω : SwCfg d L N hd, ¬ JumpFreeRound hL hd hN P ω s →
      ∃ e ∈ S_sw, ω (Sum.inl e) = true := by
    intro ω hnot
    simp only [JumpFreeRound, JumpFreeLayer, not_forall] at hnot
    obtain ⟨k, e, hlay, _, hne⟩ := hnot
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hlay⟩, Bool.eq_true_of_not_eq_false hne⟩
  have hprob_single : ∀ e : EdgeSw d L N hd,
      cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => ω (Sum.inl e) = true) = pEdge β N := by
    intro e
    unfold cfgProb cfgMass
    have hpt : ∀ ω : SwCfg d L N hd,
        (if (fun ω : SwCfg d L N hd => ω (Sum.inl e) = true) ω then
          ∏ j : SwIdx d L N hd, (if ω j then swProb β q j else 1 - swProb β q j) else 0) =
        ∏ j : SwIdx d L N hd,
          (if j = Sum.inl e then (if ω j then swProb β q j else 0)
           else (if ω j then swProb β q j else 1 - swProb β q j)) := by
      intro ω
      by_cases h : ω (Sum.inl e) = true
      · simp only [h, ite_true]
        apply Finset.prod_congr rfl; intro j _
        by_cases hj : j = Sum.inl e
        · subst hj; simp [h]
        · simp [hj]
      · simp only [h]
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ (Sum.inl e)) (by simp [h])
    trans (∑ ω : SwCfg d L N hd, ∏ j : SwIdx d L N hd,
      (if j = Sum.inl e then (if ω j then swProb β q j else 0)
       else (if ω j then swProb β q j else 1 - swProb β q j)))
    · exact Finset.sum_congr rfl (fun ω _ => by convert hpt ω)
    rw [← Fintype.prod_sum (fun (j : SwIdx d L N hd) (b : Bool) =>
      if j = Sum.inl e then (if b then swProb β q j else 0)
      else (if b then swProb β q j else 1 - swProb β q j))]
    rw [Finset.prod_eq_single (Sum.inl e)]
    · simp [swProb]
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hle_sum : cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => ¬ JumpFreeRound hL hd hN P ω s) ≤
      ∑ e ∈ S_sw, cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => ω (Sum.inl e) = true) := by
    unfold cfgProb
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro ω _
    have hm : 0 ≤ cfgMass β q ω := cfgMass_nonneg hβ hN hq0 hq1 ω
    by_cases hnot : ¬ JumpFreeRound hL hd hN P ω s
    · simp only [hnot, not_false_eq_true, ite_true]
      obtain ⟨e₀, he₀, hbit⟩ := hsub ω hnot
      have h0 : cfgMass β q ω =
          @ite ℝ (ω (Sum.inl e₀) = true) (Classical.propDecidable _) (cfgMass β q ω) 0 := by
        simp [hbit]
      exact h0.le.trans (Finset.single_le_sum
        (f := fun e => @ite ℝ (ω (Sum.inl e) = true) (Classical.propDecidable _) (cfgMass β q ω) 0)
        (fun _ _ => by split_ifs <;> linarith) he₀)
    · simp only [hnot, ite_false]
      exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> linarith)
  have hcard : S_sw.card ≤ d * L ^ d := by
    -- Each of the `2*d` layers has at most `L^d / 2` anchor vertices, or simply `2 * S_sw.card ≤ 2 * d * L^d`:
    have h2 : 2 * S_sw.card ≤ 2 * d * L ^ d := by
      let fA : EdgeSw d L N hd → Fin (2 * d) × Tor d L :=
        fun e => (⟨((e.1.1.val + numLayers d N - s.val) % numLayers d N) % (2 * d),
          Nat.mod_lt _ (by omega)⟩, e.1.2)
      -- Simpler: map `S_sw × Bool` injectively into `Fin (2*d) × Tor d L` via `portA / portB`!
      have hcard_prod : Fintype.card (Fin (2 * d) × Tor d L) = 2 * d * L ^ d := by
        simp [Tor, ZMod.card]
      rw [← hcard_prod, mul_comm, ← Fintype.card_bool, ← Finset.card_univ, ← Finset.card_product]
      refine Finset.card_le_card_of_injOn
        (fun p : EdgeSw d L N hd × Bool =>
          let lay := p.1.1.1
          let k : Fin (2 * d) := ⟨(lay.val + numLayers d N - s.val) % numLayers d N % (2 * d),
            Nat.mod_lt _ (by omega)⟩
          (k, if p.2 then stepT p.1.1.2 (mdir (layerM hd lay)) else p.1.1.2))
        (fun _ _ => Finset.mem_univ _) ?_
      intro a ha b hb heq
      have ha1 := (Finset.mem_filter.mp (Finset.mem_product.mp ha).1).2
      have hb1 := (Finset.mem_filter.mp (Finset.mem_product.mp hb).1).2
      obtain ⟨ka, hka⟩ := ha1
      obtain ⟨kb, hkb⟩ := hb1
      have hka_val : (a.1.1.1.val + numLayers d N - s.val) % numLayers d N = ka.val := by
        rw [hka]; simp only [cycLayer]
        have hs := s.isLt
        have hka_lt : ka.val < numLayers d N := lt_of_lt_of_le ka.isLt (by
          unfold numLayers; nlinarith)
        have hS := numLayers_pos hd hN
        by_cases hsum : s.val + ka.val < numLayers d N
        · rw [Nat.mod_eq_of_lt hsum]
          have : s.val + ka.val + numLayers d N - s.val = numLayers d N + ka.val := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hka_lt]
        · have hlt2 : s.val + ka.val - numLayers d N < numLayers d N := by omega
          have hmod : (s.val + ka.val) % numLayers d N = s.val + ka.val - numLayers d N := by
            have : s.val + ka.val = numLayers d N + (s.val + ka.val - numLayers d N) := by omega
            conv_lhs => rw [this]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
          rw [hmod]
          have : s.val + ka.val - numLayers d N + numLayers d N - s.val = ka.val := by omega
          rw [this, Nat.mod_eq_of_lt hka_lt]
      have hkb_val : (b.1.1.1.val + numLayers d N - s.val) % numLayers d N = kb.val := by
        rw [hkb]; simp only [cycLayer]
        have hs := s.isLt
        have hkb_lt : kb.val < numLayers d N := lt_of_lt_of_le kb.isLt (by
          unfold numLayers; nlinarith)
        by_cases hsum : s.val + kb.val < numLayers d N
        · rw [Nat.mod_eq_of_lt hsum]
          have : s.val + kb.val + numLayers d N - s.val = numLayers d N + kb.val := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hkb_lt]
        · have hlt2 : s.val + kb.val - numLayers d N < numLayers d N := by omega
          have hmod : (s.val + kb.val) % numLayers d N = s.val + kb.val - numLayers d N := by
            have : s.val + kb.val = numLayers d N + (s.val + kb.val - numLayers d N) := by omega
            conv_lhs => rw [this]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
          rw [hmod]
          have : s.val + kb.val - numLayers d N + numLayers d N - s.val = kb.val := by omega
          rw [this, Nat.mod_eq_of_lt hkb_lt]
      have hk_eq : ka = kb := by
        have h1 := congrArg (fun z => z.1.val) heq
        dsimp only at h1
        rw [hka_val, hkb_val, Nat.mod_eq_of_lt ka.isLt, Nat.mod_eq_of_lt kb.isLt] at h1
        exact Fin.ext h1
      have hlay_eq : a.1.1.1 = b.1.1.1 := by rw [hka, hkb, hk_eq]
      have hv_eq : (if a.2 then portB (Sum.inl a.1) else portA (Sum.inl a.1)) =
          (if b.2 then portB (Sum.inl b.1) else portA (Sum.inl b.1)) := by
        have h2 := congrArg Prod.snd heq
        dsimp only at h2
        rw [hlay_eq] at h2
        cases ha2 : a.2 <;> cases hb2 : b.2 <;> simp [ha2, hb2] at h2 ⊢
        · simp [portA, hlay_eq, h2]
        · simp [portA, portB, hlay_eq, h2]
        · simp [portA, portB, hlay_eq, h2]
        · simp [portB, hlay_eq, h2]
      have hinj := ports_injective (L := L) (N := N) hL hd
      have hp := hinj (a₁ := (Sum.inl a.1, a.2)) (a₂ := (Sum.inl b.1, b.2)) hv_eq
      injection hp with h1 h2
      exact Prod.ext (Sum.inl.inj h1) h2
    have hmul : 2 * d * L ^ d = 2 * (d * L ^ d) := by ring
    rw [hmul] at h2
    exact Nat.le_of_mul_le_mul_left h2 (by norm_num)
  have hp_le : pEdge β N ≤ β / (N : ℝ) := by
    unfold pEdge
    have h1 := Real.add_one_le_exp (-β / (N : ℝ))
    have h2 : -β / (N : ℝ) + 1 = 1 - β / (N : ℝ) := by ring
    linarith
  calc cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => ¬ JumpFreeRound hL hd hN P ω s)
      ≤ ∑ e ∈ S_sw, pEdge β N := by simpa [hprob_single] using hle_sum
    _ = (S_sw.card : ℝ) * pEdge β N := by simp
    _ ≤ ((d * L ^ d : ℕ) : ℝ) * (β / (N : ℝ)) :=
        mul_le_mul (by exact_mod_cast hcard) hp_le (pEdge_pos hβ hN).le (by positivity)
    _ = (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) := by push_cast; ring

/-- Abstract `2*d`-step round dissipation lemma (works for BOTH `extSegMat` and `extSegBox`,
BOTH forward and backward, and BOTH start `v 0` and end `v (2*d)`!). -/
lemma round_dissipation_abstract {d L : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    {β : ℝ} (hβ : 0 < β) {N : ℕ}
    (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
    (B : Finset (Tor d L)) (perm : Fin (2 * d) ≃ Fin (2 * d))
    (v : Fin (2 * d + 1) → Tor d L → ℝ)
    (hdrop : ∀ k : Fin (2 * d),
      normSqT (v k.castSucc) - normSqT (v k.succ) ≥
        2 * pEdge β N * (1 - pEdge β N) * dirEdge B (perm k) (v k.castSucc))
    (hstep : ∀ k : Fin (2 * d),
      normSqT (v k.succ - v k.castSucc) ≤
        2 * (pEdge β N) ^ 2 * dirEdge B (perm k) (v k.castSucc)) :
    (β / (2 * (N : ℝ))) * dirAll B (v 0) ≤ normSqT (v 0) - normSqT (v ⟨2 * d, by omega⟩) ∧
    (β / (2 * (N : ℝ))) * dirAll B (v ⟨2 * d, by omega⟩) ≤
      normSqT (v 0) - normSqT (v ⟨2 * d, by omega⟩) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hN_pos : (0 : ℝ) < (N : ℝ) := by nlinarith
  have hN_nat : 0 < N := by exact_mod_cast hN_pos
  set p := pEdge β N
  have hp_pos : 0 < p := pEdge_pos hβ hN_nat
  have hβN_le : β / (N : ℝ) ≤ 1 / (8 * (d : ℝ)) := by
    rw [div_le_div_iff₀ hN_pos (by positivity)]
    linarith
  have hp_le_βN : p ≤ β / (N : ℝ) := by
    unfold p pEdge
    have h1 := Real.add_one_le_exp (-β / (N : ℝ))
    have h2 : -β / (N : ℝ) + 1 = 1 - β / (N : ℝ) := by ring
    linarith
  have hp_le : p ≤ 1 / (8 * (d : ℝ)) := hp_le_βN.trans hβN_le
  have h1mp : (7 : ℝ) / 8 ≤ 1 - p := by
    have : 1 / (8 * (d : ℝ)) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    linarith
  have hp_ge : (7 : ℝ) / 8 * (β / (N : ℝ)) ≤ p := by
    set t := β / (N : ℝ)
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 / 8 := by
      have : 1 / (8 * (d : ℝ)) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      linarith
    have hexp : Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
      have h1 : 1 ≤ Real.exp t * (1 - t + t ^ 2 / 2) := by
        have hsum := Real.sum_le_exp_of_nonneg ht0 3
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        have hpos : 0 ≤ 1 - t + t ^ 2 / 2 := by nlinarith
        calc (1 : ℝ) = 1 - t ^ 3 / 2 + t ^ 3 / 2 := by ring
          _ ≤ (1 + t + t ^ 2 / 2) * (1 - t + t ^ 2 / 2) := by nlinarith
          _ ≤ Real.exp t * (1 - t + t ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right (by linarith) hpos
      rw [Real.exp_neg]
      have hpos : 0 < Real.exp t := Real.exp_pos t
      rw [inv_eq_one_div, div_le_iff₀ hpos]
      linarith
    unfold p pEdge
    rw [← neg_div] at hexp
    nlinarith
  have h2p1mp : (3 : ℝ) / 2 * (β / (N : ℝ)) ≤ 2 * p * (1 - p) := by
    have : (7 / 8 : ℝ) * (β / (N : ℝ)) * (7 / 8) ≤ p * (1 - p) :=
      mul_le_mul hp_ge h1mp (by linarith) hp_pos.le
    nlinarith
  let E_sum : ℝ := ∑ k : Fin (2 * d), dirEdge B (perm k) (v k.castSucc)
  have hE_nonneg : 0 ≤ E_sum := Finset.sum_nonneg (fun k _ => dirEdge_nonneg B _ _)
  have htelesc : 2 * p * (1 - p) * E_sum ≤ normSqT (v 0) - normSqT (v ⟨2 * d, by omega⟩) := by
    have htele : normSqT (v 0) - normSqT (v ⟨2 * d, by omega⟩) =
        ∑ k : Fin (2 * d), (normSqT (v k.castSucc) - normSqT (v k.succ)) :=
      (sum_sub_tele (fun i => normSqT (v i))).symm
    rw [htele, Finset.mul_sum]
    exact Finset.sum_le_sum (fun k _ => hdrop k)
  have hcmp : ∀ (w : Tor d L → ℝ) (k : Fin (2 * d)),
      dirEdge B (perm k) w ≤ 2 * dirEdge B (perm k) (v k.castSucc) + 4 * normSqT (w - v k.castSucc) := by
    intro w k
    set m := perm k
    have h1 : dirEdge B m w ≤ 2 * dirEdge B m (v k.castSucc) +
        4 * ∑ x : Tor d L, if isAnchor m x = true then
          (w x - v k.castSucc x) ^ 2 +
          (w (stepT x (mdir m)) - v k.castSucc (stepT x (mdir m))) ^ 2 else 0 := by
      unfold dirEdge
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro x _
      by_cases ha : isAnchor m x = true
      · by_cases ho : x ∉ B ∧ stepT x (mdir m) ∉ B
        · simp only [ha, ho.1, ho.2, not_false_eq_true, and_self, ite_true]
          have hsq1 : (w (stepT x (mdir m)) - w x) ^ 2 ≤
              2 * (v k.castSucc (stepT x (mdir m)) - v k.castSucc x) ^ 2 +
              2 * ((w (stepT x (mdir m)) - v k.castSucc (stepT x (mdir m))) - (w x - v k.castSucc x)) ^ 2 := by
            nlinarith [sq_nonneg ((v k.castSucc (stepT x (mdir m)) - v k.castSucc x) -
              ((w (stepT x (mdir m)) - v k.castSucc (stepT x (mdir m))) - (w x - v k.castSucc x)))]
          have hsq2 : ((w (stepT x (mdir m)) - v k.castSucc (stepT x (mdir m))) - (w x - v k.castSucc x)) ^ 2 ≤
              2 * (w x - v k.castSucc x) ^ 2 + 2 * (w (stepT x (mdir m)) - v k.castSucc (stepT x (mdir m))) ^ 2 := by
            nlinarith [sq_nonneg ((w (stepT x (mdir m)) - v k.castSucc (stepT x (mdir m))) + (w x - v k.castSucc x))]
          linarith
        · simp only [ha, ho, and_false, ite_false, ite_true, mul_zero, zero_add]
          positivity
      · simp [ha]
    have h2 : (∑ x : Tor d L, if isAnchor m x = true then
        (w x - v k.castSucc x) ^ 2 +
        (w (stepT x (mdir m)) - v k.castSucc (stepT x (mdir m))) ^ 2 else 0) = normSqT (w - v k.castSucc) := by
      symm; unfold normSqT
      rw [sum_tor_eq_sum_anchors hL m (fun x => ((w - v k.castSucc) x) ^ 2)]
      rfl
    linarith
  have hdiff_bound : ∀ (a b : Fin (2 * d + 1)),
      normSqT (v b - v a) ≤ 4 * (d : ℝ) * p ^ 2 * E_sum := by
    intro a b
    suffices hle_case : ∀ (i j : Fin (2 * d + 1)), i.val ≤ j.val →
        normSqT (v j - v i) ≤ 4 * (d : ℝ) * p ^ 2 * E_sum by
      rcases le_total a.val b.val with h | h
      · exact hle_case a b h
      · have hsym : normSqT (v b - v a) = normSqT (v a - v b) := by
          unfold normSqT; apply Finset.sum_congr rfl; intro x _; simp only [Pi.sub_apply]; ring
        rw [hsym]; exact hle_case b a h
    intro i j hij
    let S : Finset (Fin (2 * d)) := Finset.univ.filter (fun k => i.val ≤ k.val ∧ k.val < j.val)
    have htele_pt : ∀ x : Tor d L, (v j x - v i x) = ∑ k ∈ S, (v k.succ x - v k.castSucc x) := by
      intro x
      have hsub_ind : ∀ m : ℕ, (hm : i.val + m ≤ 2 * d) →
          v ⟨i.val + m, by omega⟩ x - v i x =
            ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * d) => i.val ≤ k.val ∧ k.val < i.val + m),
              (v k.succ x - v k.castSucc x) := by
        intro m
        induction m with
        | zero =>
          intro _
          have hempty : Finset.univ.filter (fun k : Fin (2 * d) => i.val ≤ k.val ∧ k.val < i.val + 0) = ∅ := by
            ext k; simp
          rw [hempty, Finset.sum_empty]
          have : (⟨i.val + 0, by omega⟩ : Fin (2 * d + 1)) = i := Fin.ext (by simp)
          rw [this, sub_self]
        | succ m ih =>
          intro hm
          let k₀ : Fin (2 * d) := ⟨i.val + m, by omega⟩
          have hfilt : Finset.univ.filter (fun k : Fin (2 * d) => i.val ≤ k.val ∧ k.val < i.val + (m + 1)) =
              insert k₀ (Finset.univ.filter (fun k : Fin (2 * d) => i.val ≤ k.val ∧ k.val < i.val + m)) := by
            ext k; simp [k₀, Fin.ext_iff]; omega
          have hnot : k₀ ∉ Finset.univ.filter (fun k : Fin (2 * d) => i.val ≤ k.val ∧ k.val < i.val + m) := by
            simp [k₀]
          rw [hfilt, Finset.sum_insert hnot, ← ih (by omega)]
          have h1 : k₀.succ = ⟨i.val + (m + 1), by omega⟩ := Fin.ext (by simp [k₀]; omega)
          have h2 : k₀.castSucc = ⟨i.val + m, by omega⟩ := Fin.ext (by simp [k₀])
          rw [h1, h2]; ring
      have hji : i.val + (j.val - i.val) = j.val := Nat.add_sub_of_le hij
      have hres := hsub_ind (j.val - i.val) (by omega)
      have hj_eq : (⟨i.val + (j.val - i.val), by omega⟩ : Fin (2 * d + 1)) = j := Fin.ext hji
      rw [hj_eq] at hres
      simpa [S, hji] using hres
    have hcs : normSqT (v j - v i) ≤ (S.card : ℝ) * ∑ k ∈ S, normSqT (v k.succ - v k.castSucc) := by
      unfold normSqT
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro x _
      simp only [Pi.sub_apply]
      rw [htele_pt x, ← Finset.mul_sum]
      exact sq_sum_le_card_mul_sum_sq
    have hScard : (S.card : ℝ) ≤ 2 * (d : ℝ) := by
      have : S.card ≤ 2 * d := (Finset.card_le_univ S).trans (by simp)
      exact_mod_cast this
    have hsum_le : ∑ k ∈ S, normSqT (v k.succ - v k.castSucc) ≤ 2 * p ^ 2 * E_sum := by
      calc ∑ k ∈ S, normSqT (v k.succ - v k.castSucc)
          ≤ ∑ k : Fin (2 * d), normSqT (v k.succ - v k.castSucc) :=
            Finset.sum_le_univ_sum_of_nonneg (fun k => normSqT_nonneg _)
        _ ≤ ∑ k : Fin (2 * d), 2 * p ^ 2 * dirEdge B (perm k) (v k.castSucc) :=
            Finset.sum_le_sum (fun k _ => hstep k)
        _ = 2 * p ^ 2 * E_sum := (Finset.mul_sum _ _ _).symm
    calc normSqT (v j - v i)
        ≤ (S.card : ℝ) * ∑ k ∈ S, normSqT (v k.succ - v k.castSucc) := hcs
      _ ≤ (2 * (d : ℝ)) * (2 * p ^ 2 * E_sum) :=
          mul_le_mul hScard hsum_le (Finset.sum_nonneg (fun _ _ => normSqT_nonneg _)) (by positivity)
      _ = 4 * (d : ℝ) * p ^ 2 * E_sum := by ring
  have hdir_le : ∀ a : Fin (2 * d + 1), dirAll B (v a) ≤ 3 * E_sum := by
    intro a
    rw [← sum_dirEdge_eq_dirAll B (v a), ← Equiv.sum_comp perm (fun m => dirEdge B m (v a))]
    calc ∑ k : Fin (2 * d), dirEdge B (perm k) (v a)
        ≤ ∑ k : Fin (2 * d), (2 * dirEdge B (perm k) (v k.castSucc) + 4 * normSqT (v a - v k.castSucc)) :=
          Finset.sum_le_sum (fun k _ => hcmp (v a) k)
      _ ≤ ∑ k : Fin (2 * d), (2 * dirEdge B (perm k) (v k.castSucc) + 4 * (4 * (d : ℝ) * p ^ 2 * E_sum)) :=
          Finset.sum_le_sum (fun k _ => by linarith [hdiff_bound k.castSucc a])
      _ = 2 * E_sum + (2 * (d : ℝ)) * (16 * (d : ℝ) * p ^ 2 * E_sum) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ = (2 + 32 * (d : ℝ) ^ 2 * p ^ 2) * E_sum := by ring
      _ ≤ 3 * E_sum := by
          have hdp : (d : ℝ) * p ≤ 1 / 8 := by
            have := mul_le_mul_of_nonneg_left hp_le hd_pos.le
            have h1 : (d : ℝ) * (1 / (8 * (d : ℝ))) = 1 / 8 := by field_simp
            linarith
          have hdp2 : (d : ℝ) ^ 2 * p ^ 2 ≤ 1 / 64 := by
            have : ((d : ℝ) * p) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
              sq_le_sq' (by nlinarith [mul_nonneg hd_pos.le hp_pos.le]) hdp
            nlinarith
          nlinarith
  have hfin : ∀ a : Fin (2 * d + 1),
      (β / (2 * (N : ℝ))) * dirAll B (v a) ≤ normSqT (v 0) - normSqT (v ⟨2 * d, by omega⟩) := by
    intro a
    calc (β / (2 * (N : ℝ))) * dirAll B (v a)
        ≤ (β / (2 * (N : ℝ))) * (3 * E_sum) :=
          mul_le_mul_of_nonneg_left (hdir_le a) (by positivity)
      _ = (3 / 2 * (β / (N : ℝ))) * E_sum := by ring
      _ ≤ (2 * p * (1 - p)) * E_sum := mul_le_mul_of_nonneg_right h2p1mp hE_nonneg
      _ ≤ normSqT (v 0) - normSqT (v ⟨2 * d, by omega⟩) := htelesc
  exact ⟨hfin 0, hfin ⟨2 * d, by omega⟩⟩

/-- Bijection between `k : Fin (2 * d)` and the matching indices `layerM (cycLayer s k)` in one round. -/
def roundLayerEquiv {d N : ℕ} (hd : 0 < d) (_hN : 0 < N) (s : Fin (numLayers d N)) :
    Fin (2 * d) ≃ Fin (2 * d) where
  toFun k := layerM hd (cycLayer s k.val)
  invFun m := ⟨(m.val + (2 * d - s.val % (2 * d))) % (2 * d), Nat.mod_lt _ (by omega)⟩
  left_inv k := by
    apply Fin.ext
    simp only [layerM, cycLayer]
    have hdiv : (2 * d) ∣ numLayers d N := ⟨N, rfl⟩
    rw [Nat.mod_mod_of_dvd _ hdiv]
    have hk : k.val < 2 * d := k.isLt
    have hs : s.val % (2 * d) < 2 * d := Nat.mod_lt _ (by omega)
    have h1 : (s.val + k.val) % (2 * d) = (s.val % (2 * d) + k.val) % (2 * d) := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hk]
    rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h2 : s.val % (2 * d) + k.val + (2 * d - s.val % (2 * d)) = 2 * d + k.val := by omega
    rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt hk]
  right_inv m := by
    apply Fin.ext
    simp only [layerM, cycLayer]
    have hdiv : (2 * d) ∣ numLayers d N := ⟨N, rfl⟩
    rw [Nat.mod_mod_of_dvd _ hdiv]
    have hm : m.val < 2 * d := m.isLt
    have hs : s.val % (2 * d) < 2 * d := Nat.mod_lt _ (by omega)
    have h1 : s.val % (2 * d) + (m.val + (2 * d - s.val % (2 * d))) = 2 * d + m.val := by omega
    rw [Nat.add_mod s.val, Nat.mod_mod, Nat.add_mod_mod, h1, Nat.add_mod_left, Nat.mod_eq_of_lt hm]

lemma extSegMat_normSq_le {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (s : Fin (numLayers d N)) (k : ℕ) (v : Tor d L → ℝ) :
    normSqT (extSegMat hL hd hN β P ω s k *ᵥ v) ≤ normSqT v := by
  induction k with
  | zero => simp [extSegMat]
  | succ k ih =>
    change normSqT ((extLayerMat hL hd hN β P ω (cycLayer s k) *
      extSegMat hL hd hN β P ω s k) *ᵥ v) ≤ normSqT v
    rw [← Matrix.mulVec_mulVec]
    have hdrop := extLayerMat_normSq_drop hL hd hN β P ω (cycLayer s k)
      (extSegMat hL hd hN β P ω s k *ᵥ v)
    have hnn : 0 ≤ 2 * pEdge β N * (1 - pEdge β N) *
        dirEdge (blockedAtLayer hL hd hN P (cycLayer s k) ω) (layerM hd (cycLayer s k))
          (extSegMat hL hd hN β P ω s k *ᵥ v) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (pEdge_pos hβ hN).le)
        (sub_nonneg.mpr pEdge_lt_one.le)) (dirEdge_nonneg _ _ _)
    linarith

lemma extSegMat_transpose_normSq_le {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (s : Fin (numLayers d N)) (k : ℕ) (v : Tor d L → ℝ) :
    normSqT ((extSegMat hL hd hN β P ω s k)ᵀ *ᵥ v) ≤ normSqT v := by
  induction k generalizing v with
  | zero => simp [extSegMat]
  | succ k ih =>
    change normSqT ((extLayerMat hL hd hN β P ω (cycLayer s k) *
      extSegMat hL hd hN β P ω s k)ᵀ *ᵥ v) ≤ normSqT v
    rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, extLayerMat_symm]
    have hdrop := extLayerMat_normSq_drop hL hd hN β P ω (cycLayer s k) v
    have hnn : 0 ≤ 2 * pEdge β N * (1 - pEdge β N) *
        dirEdge (blockedAtLayer hL hd hN P (cycLayer s k) ω) (layerM hd (cycLayer s k)) v :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (pEdge_pos hβ hN).le)
        (sub_nonneg.mpr pEdge_lt_one.le)) (dirEdge_nonneg _ _ _)
    exact (ih _).trans (by linarith)

/-- 1-round dissipation for forward `extSegMat` on any jump-free round (general `P ⊇ softPins`). -/
lemma one_round_dissipation_extSegMat_of {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
    {P : Finset (VNet d L N)} (hSoft : softPins d L N ⊆ P) (ω : SwCfg d L N hd)
    (s : Fin (numLayers d N)) (hjf : JumpFreeRound hL hd hN P ω s) (v : Tor d L → ℝ) :
    let B := blockedAtLayer hL hd hN P s ω
    (β / (2 * (N : ℝ))) * dirAll B v ≤
      normSqT v - normSqT (extSegMat hL hd hN β P ω s (2 * d) *ᵥ v) ∧
    (β / (2 * (N : ℝ))) * dirAll B (extSegMat hL hd hN β P ω s (2 * d) *ᵥ v) ≤
      normSqT v - normSqT (extSegMat hL hd hN β P ω s (2 * d) *ᵥ v) := by
  intro B
  let u : Fin (2 * d + 1) → Tor d L → ℝ := fun k => extSegMat hL hd hN β P ω s k.val *ᵥ v
  have hBconst := blockedAtLayer_const_of_jumpFreeRound_of hL hd hN hSoft ω s hjf
  have hres := round_dissipation_abstract hL hd hβ hN_big B (roundLayerEquiv hd hN s) u
    (fun k => by
      have hsucc : u k.succ = extLayerMat hL hd hN β P ω (cycLayer s k.val) *ᵥ u k.castSucc := by
        change (extLayerMat hL hd hN β P ω (cycLayer s k.val) *
          extSegMat hL hd hN β P ω s k.val) *ᵥ v = _
        rw [← Matrix.mulVec_mulVec]; rfl
      rw [hsucc, extLayerMat_normSq_drop, hBconst k.val (by omega)]
      rfl)
    (fun k => by
      have hsucc : u k.succ = extLayerMat hL hd hN β P ω (cycLayer s k.val) *ᵥ u k.castSucc := by
        change (extLayerMat hL hd hN β P ω (cycLayer s k.val) *
          extSegMat hL hd hN β P ω s k.val) *ᵥ v = _
        rw [← Matrix.mulVec_mulVec]; rfl
      rw [hsucc, extLayerMat_step_sq_of_jumpFree hL hd hN β P ω _ (hjf k), hBconst k.val (by omega)]
      rfl)
  simpa [u, extSegMat] using hres

lemma one_round_dissipation_extSegMat {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (ω : SwCfg d L N hd)
    (s : Fin (numLayers d N))
    (hjf : JumpFreeRound hL hd hN (softPins d L N ∪ testPins s₀ T₀) ω s)
    (v : Tor d L → ℝ) :
    let P := softPins d L N ∪ testPins s₀ T₀
    let B := blockedAtLayer hL hd hN P s ω
    (β / (2 * (N : ℝ))) * dirAll B v ≤
      normSqT v - normSqT (extSegMat hL hd hN β P ω s (2 * d) *ᵥ v) ∧
    (β / (2 * (N : ℝ))) * dirAll B (extSegMat hL hd hN β P ω s (2 * d) *ᵥ v) ≤
      normSqT v - normSqT (extSegMat hL hd hN β P ω s (2 * d) *ᵥ v) :=
  one_round_dissipation_extSegMat_of hL hd hN hβ hN_big Finset.subset_union_left ω s hjf v

/-- 1-round dissipation for backward `(extSegMat s (2*d))ᵀ` on any jump-free round (general `P ⊇ softPins`). -/
lemma one_round_dissipation_extSegMat_bwd_of {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (hN : 0 < N) {β : ℝ} (hβ : 0 < β) (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
    {P : Finset (VNet d L N)} (hSoft : softPins d L N ⊆ P) (ω : SwCfg d L N hd)
    (s : Fin (numLayers d N)) (hjf : JumpFreeRound hL hd hN P ω s) (v : Tor d L → ℝ) :
    let B := blockedAtLayer hL hd hN P s ω
    (β / (2 * (N : ℝ))) * dirAll B v ≤
      normSqT v - normSqT ((extSegMat hL hd hN β P ω s (2 * d))ᵀ *ᵥ v) ∧
    (β / (2 * (N : ℝ))) * dirAll B ((extSegMat hL hd hN β P ω s (2 * d))ᵀ *ᵥ v) ≤
      normSqT v - normSqT ((extSegMat hL hd hN β P ω s (2 * d))ᵀ *ᵥ v) := by
  intro B
  let u : Fin (2 * d + 1) → Tor d L → ℝ :=
    fun k => (extSegMat hL hd hN β P ω (cycLayer s (2 * d - k.val)) k.val)ᵀ *ᵥ v
  have hu_step : ∀ k : Fin (2 * d),
      u k.succ = extLayerMat hL hd hN β P ω (cycLayer s (2 * d - 1 - k.val)) *ᵥ u k.castSucc := by
    intro k
    dsimp only [u]
    have hsub : 2 * d - (k.val + 1) = 2 * d - 1 - k.val := by omega
    have hnext : nextLayer (cycLayer s (2 * d - 1 - k.val)) = cycLayer s (2 * d - k.val) := by
      have h1 := cycLayer_succ s (2 * d - 1 - k.val)
      have h2 : 2 * d - 1 - k.val + 1 = 2 * d - k.val := by omega
      rw [h2] at h1; exact h1.symm
    change (extSegMat hL hd hN β P ω (cycLayer s (2 * d - (k.val + 1))) (k.val + 1))ᵀ *ᵥ v = _
    rw [hsub, extSegMat_shift_one, hnext, Matrix.transpose_mul, extLayerMat_symm,
      ← Matrix.mulVec_mulVec]
    rfl
  have hBconst := blockedAtLayer_const_of_jumpFreeRound_of hL hd hN hSoft ω s hjf
  let perm : Fin (2 * d) ≃ Fin (2 * d) := (Equiv.ofBijective (fun k : Fin (2 * d) =>
    (⟨2 * d - 1 - k.val, by omega⟩ : Fin (2 * d))) ⟨fun a b h => by
      have := congrArg Fin.val h; dsimp only at this; exact Fin.ext (by omega),
    fun b => ⟨⟨2 * d - 1 - b.val, by omega⟩, Fin.ext (by dsimp only; omega)⟩⟩).trans
      (roundLayerEquiv hd hN s)
  have hres := round_dissipation_abstract hL hd hβ hN_big B perm u
    (fun k => by
      rw [hu_step k, extLayerMat_normSq_drop, hBconst (2 * d - 1 - k.val) (by omega)]
      rfl)
    (fun k => by
      rw [hu_step k, extLayerMat_step_sq_of_jumpFree hL hd hN β P ω _ (hjf ⟨2 * d - 1 - k.val, by omega⟩),
        hBconst (2 * d - 1 - k.val) (by omega)]
      rfl)
  have hu0 : u 0 = v := by simp [u, extSegMat]
  have hu2d : u ⟨2 * d, by omega⟩ = (extSegMat hL hd hN β P ω s (2 * d))ᵀ *ᵥ v := by
    dsimp only [u]; rw [Nat.sub_self, cycLayer_zero]
  rw [hu0, hu2d] at hres
  exact hres

lemma one_round_dissipation_extSegMat_bwd {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (hN : 0 < N) {β : ℝ} (hβ : 0 < β) (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (ω : SwCfg d L N hd)
    (s : Fin (numLayers d N))
    (hjf : JumpFreeRound hL hd hN (softPins d L N ∪ testPins s₀ T₀) ω s)
    (v : Tor d L → ℝ) :
    let P := softPins d L N ∪ testPins s₀ T₀
    let B := blockedAtLayer hL hd hN P s ω
    (β / (2 * (N : ℝ))) * dirAll B v ≤
      normSqT v - normSqT ((extSegMat hL hd hN β P ω s (2 * d))ᵀ *ᵥ v) ∧
    (β / (2 * (N : ℝ))) * dirAll B ((extSegMat hL hd hN β P ω s (2 * d))ᵀ *ᵥ v) ≤
      normSqT v - normSqT ((extSegMat hL hd hN β P ω s (2 * d))ᵀ *ᵥ v) :=
  one_round_dissipation_extSegMat_bwd_of hL hd hN hβ hN_big Finset.subset_union_left ω s hjf v

lemma dirichletTP_eq_normSq_sub_ip {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β q : ℝ) (P : Finset (VNet d L N)) (s₀ : Fin (numLayers d N))
    (ω : SwCfg d L N hd) (g : Tor d L → ℝ) :
    dirichletTP hL hd hN β q P s₀ ω g =
      normSqT g - (1 - q) * ipT g (KextP hL hd hN β P s₀ ω *ᵥ g) := by
  unfold dirichletTP normSqT UextP
  set K := KextP hL hd hN β P s₀ ω
  have hip_sym : ipT g (((1 - q) • K)ᵀ *ᵥ g) = ipT g (((1 - q) • K) *ᵥ g) := by
    rw [← ipT_mulVec]
    unfold ipT; apply Finset.sum_congr rfl; intro x _; ring
  have hlin : ipT g (g - (1 / 2 : ℝ) • (((1 - q) • K) *ᵥ g + ((1 - q) • K)ᵀ *ᵥ g)) =
      ipT g g - (1 / 2 : ℝ) * (ipT g (((1 - q) • K) *ᵥ g) + ipT g (((1 - q) • K)ᵀ *ᵥ g)) := by
    unfold ipT
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_sub, mul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∀ v : Tor d L → ℝ, ∑ x : Tor d L, g x * (1 / 2 * v x) = (1 / 2) * ∑ x : Tor d L, g x * v x := by
      intro v; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
    simp_rw [h1]
  have hsmul : ipT g (((1 - q) • K) *ᵥ g) = (1 - q) * ipT g (K *ᵥ g) := by
    unfold ipT
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _; ring
  have hgg : ipT g g = ∑ x : Tor d L, (g x) ^ 2 := by
    unfold ipT; apply Finset.sum_congr rfl; intro x _; ring
  rw [hlin, hip_sym, hsmul, hgg]; ring

lemma dirichletT_eq_normSq_sub_ip {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β q : ℝ) (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L))
    (ω : SwCfg d L N hd) (g : Tor d L → ℝ) :
    dirichletT hL hd hN β q s₀ T₀ ω g =
      normSqT g - (1 - q) * ipT g (Kext hL hd hN β s₀ T₀ ω *ᵥ g) :=
  dirichletTP_eq_normSq_sub_ip hL hd hN β q _ s₀ ω g

private lemma normSq_sub_le_two_dir {d L : ℕ} [NeZero L] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (g v : Tor d L → ℝ) :
    normSqT g - normSqT v ≤ 2 * (normSqT g - (1 - q) * ipT g v) := by
  have hdiff : 2 * (normSqT g - (1 - q) * ipT g v) - (normSqT g - normSqT v) =
      q * (normSqT g + normSqT v) + (1 - q) * normSqT (g - v) := by
    unfold normSqT ipT
    simp only [Pi.sub_apply]
    have h1 : ∑ x : Tor d L, (g x - v x) ^ 2 =
        (∑ x : Tor d L, (g x) ^ 2) - 2 * (∑ x : Tor d L, g x * v x) + ∑ x : Tor d L, (v x) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro x _; ring
    rw [h1]; ring
  have hnn : 0 ≤ q * (normSqT g + normSqT v) + (1 - q) * normSqT (g - v) := by
    have h1 := normSqT_nonneg g
    have h2 := normSqT_nonneg v
    have h3 := normSqT_nonneg (g - v)
    nlinarith
  linarith

/-- Discrete Eq. `(7)` (forward, general `P ⊇ softPins`). -/
theorem sum_jumpFree_dirAll_fwd_le_dirichletTP {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (hN : 0 < N) {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
    {P : Finset (VNet d L N)} (hSoft : softPins d L N ⊆ P)
    (s₀ : Fin (numLayers d N)) (ω : SwCfg d L N hd) (g : Tor d L → ℝ) :
    (β / (N : ℝ)) * ∑ r : Fin N,
      (if JumpFreeRound hL hd hN P ω (cycLayer s₀ (2 * d * r.val)) then
        dirAll (blockedAtLayer hL hd hN P (cycLayer s₀ (2 * d * r.val)) ω)
          (extSegMat hL hd hN β P ω s₀ (2 * d * r.val) *ᵥ g)
      else 0) ≤ 4 * dirichletTP hL hd hN β q P s₀ ω g := by
  let Y : Fin (N + 1) → Tor d L → ℝ := fun r => extSegMat hL hd hN β P ω s₀ (2 * d * r.val) *ᵥ g
  have hstep_le : ∀ r : Fin N,
      (β / (2 * (N : ℝ))) *
        (if JumpFreeRound hL hd hN P ω (cycLayer s₀ (2 * d * r.val)) then
          dirAll (blockedAtLayer hL hd hN P (cycLayer s₀ (2 * d * r.val)) ω) (Y r.castSucc)
        else 0) ≤ normSqT (Y r.castSucc) - normSqT (Y r.succ) := by
    intro r
    have hYsucc : Y r.succ = extSegMat hL hd hN β P ω (cycLayer s₀ (2 * d * r.val)) (2 * d) *ᵥ Y r.castSucc := by
      dsimp only [Y]
      have hmul : 2 * d * (r.val + 1) = 2 * d * r.val + 2 * d := by ring
      change extSegMat hL hd hN β P ω s₀ (2 * d * (r.val + 1)) *ᵥ g = _
      rw [hmul, ← extSegMat_add, ← Matrix.mulVec_mulVec]; rfl
    rw [hYsucc]
    by_cases hjf : JumpFreeRound hL hd hN P ω (cycLayer s₀ (2 * d * r.val))
    · simp only [hjf, ite_true]
      exact (one_round_dissipation_extSegMat_of hL hd hN hβ hN_big hSoft ω _ hjf (Y r.castSucc)).1
    · simp only [hjf, ite_false, mul_zero, sub_nonneg]
      exact extSegMat_normSq_le hL hd hN hβ P ω _ (2 * d) (Y r.castSucc)
  have hsum : (β / (2 * (N : ℝ))) * ∑ r : Fin N,
      (if JumpFreeRound hL hd hN P ω (cycLayer s₀ (2 * d * r.val)) then
        dirAll (blockedAtLayer hL hd hN P (cycLayer s₀ (2 * d * r.val)) ω) (Y r.castSucc)
      else 0) ≤ normSqT g - normSqT (KextP hL hd hN β P s₀ ω *ᵥ g) := by
    have htele : normSqT (Y 0) - normSqT (Y ⟨N, by omega⟩) =
        ∑ r : Fin N, (normSqT (Y r.castSucc) - normSqT (Y r.succ)) :=
      (sum_sub_tele (fun i => normSqT (Y i))).symm
    have hY0 : Y 0 = g := by simp [Y, extSegMat]
    have hYN : Y ⟨N, by omega⟩ = KextP hL hd hN β P s₀ ω *ᵥ g := rfl
    have hdiff : normSqT g - normSqT (KextP hL hd hN β P s₀ ω *ᵥ g) =
        normSqT (Y 0) - normSqT (Y ⟨N, by omega⟩) := by rw [hY0, hYN]
    rw [hdiff, htele, Finset.mul_sum]
    exact Finset.sum_le_sum (fun r _ => hstep_le r)
  have hdir : normSqT g - normSqT (KextP hL hd hN β P s₀ ω *ᵥ g) ≤
      2 * dirichletTP hL hd hN β q P s₀ ω g := by
    rw [dirichletTP_eq_normSq_sub_ip]
    exact normSq_sub_le_two_dir hq0 hq1 g (KextP hL hd hN β P s₀ ω *ᵥ g)
  have hhalf : β / (2 * (N : ℝ)) = (1 / 2 : ℝ) * (β / (N : ℝ)) := by ring
  rw [hhalf, mul_assoc] at hsum
  dsimp only [Y] at hsum
  simp only [Fin.val_castSucc] at hsum
  linarith

theorem sum_jumpFree_dirAll_fwd_le_dirichletT {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (hN : 0 < N) {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (ω : SwCfg d L N hd) (g : Tor d L → ℝ) :
    let P := softPins d L N ∪ testPins s₀ T₀
    (β / (N : ℝ)) * ∑ r : Fin N,
      (if JumpFreeRound hL hd hN P ω (cycLayer s₀ (2 * d * r.val)) then
        dirAll (blockedAtLayer hL hd hN P (cycLayer s₀ (2 * d * r.val)) ω)
          (extSegMat hL hd hN β P ω s₀ (2 * d * r.val) *ᵥ g)
      else 0) ≤ 4 * dirichletT hL hd hN β q s₀ T₀ ω g :=
  sum_jumpFree_dirAll_fwd_le_dirichletTP hL hd hN hβ hq0 hq1 hN_big Finset.subset_union_left s₀ ω g

/-- Discrete Eq. `(7)` (backward, general `P ⊇ softPins`). -/
theorem sum_jumpFree_dirAll_bwd_le_dirichletTP {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (hN : 0 < N) {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
    {P : Finset (VNet d L N)} (hSoft : softPins d L N ⊆ P)
    (s₀ : Fin (numLayers d N)) (ω : SwCfg d L N hd) (g : Tor d L → ℝ) :
    (β / (N : ℝ)) * ∑ r : Fin N,
      (if JumpFreeRound hL hd hN P ω (cycLayer s₀ (2 * d * (N - 1 - r.val))) then
        dirAll (blockedAtLayer hL hd hN P (cycLayer s₀ (2 * d * (N - 1 - r.val))) ω)
          ((extSegMat hL hd hN β P ω (cycLayer s₀ (2 * d * (N - r.val))) (2 * d * r.val))ᵀ *ᵥ g)
      else 0) ≤ 4 * dirichletTP hL hd hN β q P s₀ ω g := by
  let Z : Fin (N + 1) → Tor d L → ℝ :=
    fun r => (extSegMat hL hd hN β P ω (cycLayer s₀ (2 * d * (N - r.val))) (2 * d * r.val))ᵀ *ᵥ g
  have hstep_le : ∀ r : Fin N,
      (β / (2 * (N : ℝ))) *
        (if JumpFreeRound hL hd hN P ω (cycLayer s₀ (2 * d * (N - 1 - r.val))) then
          dirAll (blockedAtLayer hL hd hN P (cycLayer s₀ (2 * d * (N - 1 - r.val))) ω) (Z r.castSucc)
        else 0) ≤ normSqT (Z r.castSucc) - normSqT (Z r.succ) := by
    intro r
    have hZsucc : Z r.succ =
        (extSegMat hL hd hN β P ω (cycLayer s₀ (2 * d * (N - 1 - r.val))) (2 * d))ᵀ *ᵥ Z r.castSucc := by
      dsimp only [Z]
      have hsub : N - (r.val + 1) = N - 1 - r.val := by omega
      have hmul : 2 * d * (r.val + 1) = 2 * d + 2 * d * r.val := by ring
      have hcyc : cycLayer (cycLayer s₀ (2 * d * (N - 1 - r.val))) (2 * d) =
          cycLayer s₀ (2 * d * (N - r.val)) := by
        apply Fin.ext
        simp only [cycLayer]
        have hadd : s₀.val + 2 * d * (N - 1 - r.val) + 2 * d = s₀.val + 2 * d * (N - r.val) := by
          have hr : r.val < N := r.isLt
          have h1 : N - r.val = (N - 1 - r.val) + 1 := by omega
          rw [h1]; ring
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hadd]
      change (extSegMat hL hd hN β P ω (cycLayer s₀ (2 * d * (N - (r.val + 1)))) (2 * d * (r.val + 1)))ᵀ *ᵥ g = _
      rw [hsub, hmul, ← extSegMat_add, hcyc, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]; rfl
    rw [hZsucc]
    by_cases hjf : JumpFreeRound hL hd hN P ω (cycLayer s₀ (2 * d * (N - 1 - r.val)))
    · simp only [hjf, ite_true]
      exact (one_round_dissipation_extSegMat_bwd_of hL hd hN hβ hN_big hSoft ω _ hjf (Z r.castSucc)).1
    · simp only [hjf, ite_false, mul_zero, sub_nonneg]
      exact extSegMat_transpose_normSq_le hL hd hN hβ P ω _ (2 * d) (Z r.castSucc)
  have hsum : (β / (2 * (N : ℝ))) * ∑ r : Fin N,
      (if JumpFreeRound hL hd hN P ω (cycLayer s₀ (2 * d * (N - 1 - r.val))) then
        dirAll (blockedAtLayer hL hd hN P (cycLayer s₀ (2 * d * (N - 1 - r.val))) ω) (Z r.castSucc)
      else 0) ≤ normSqT g - normSqT ((KextP hL hd hN β P s₀ ω)ᵀ *ᵥ g) := by
    have htele : normSqT (Z 0) - normSqT (Z ⟨N, by omega⟩) =
        ∑ r : Fin N, (normSqT (Z r.castSucc) - normSqT (Z r.succ)) :=
      (sum_sub_tele (fun i => normSqT (Z i))).symm
    have hZ0 : Z 0 = g := by simp [Z, extSegMat]
    have hZN : Z ⟨N, by omega⟩ = (KextP hL hd hN β P s₀ ω)ᵀ *ᵥ g := by
      dsimp only [Z]; rw [Nat.sub_self, mul_zero, cycLayer_zero]; rfl
    have hdiff : normSqT g - normSqT ((KextP hL hd hN β P s₀ ω)ᵀ *ᵥ g) =
        normSqT (Z 0) - normSqT (Z ⟨N, by omega⟩) := by rw [hZ0, hZN]
    rw [hdiff, htele, Finset.mul_sum]
    exact Finset.sum_le_sum (fun r _ => hstep_le r)
  have hdir : normSqT g - normSqT ((KextP hL hd hN β P s₀ ω)ᵀ *ᵥ g) ≤
      2 * dirichletTP hL hd hN β q P s₀ ω g := by
    rw [dirichletTP_eq_normSq_sub_ip]
    have hip : ipT g (KextP hL hd hN β P s₀ ω *ᵥ g) = ipT g ((KextP hL hd hN β P s₀ ω)ᵀ *ᵥ g) := by
      rw [← ipT_mulVec]
      unfold ipT; apply Finset.sum_congr rfl; intro x _; ring
    rw [hip]
    exact normSq_sub_le_two_dir hq0 hq1 g ((KextP hL hd hN β P s₀ ω)ᵀ *ᵥ g)
  have hhalf : β / (2 * (N : ℝ)) = (1 / 2 : ℝ) * (β / (N : ℝ)) := by ring
  rw [hhalf, mul_assoc] at hsum
  dsimp only [Z] at hsum
  simp only [Fin.val_castSucc] at hsum
  linarith

theorem sum_jumpFree_dirAll_bwd_le_dirichletT {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (hN : 0 < N) {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (ω : SwCfg d L N hd) (g : Tor d L → ℝ) :
    let P := softPins d L N ∪ testPins s₀ T₀
    (β / (N : ℝ)) * ∑ r : Fin N,
      (if JumpFreeRound hL hd hN P ω (cycLayer s₀ (2 * d * (N - 1 - r.val))) then
        dirAll (blockedAtLayer hL hd hN P (cycLayer s₀ (2 * d * (N - 1 - r.val))) ω)
          ((extSegMat hL hd hN β P ω (cycLayer s₀ (2 * d * (N - r.val))) (2 * d * r.val))ᵀ *ᵥ g)
      else 0) ≤ 4 * dirichletT hL hd hN β q s₀ T₀ ω g :=
  sum_jumpFree_dirAll_bwd_le_dirichletTP hL hd hN hβ hq0 hq1 hN_big Finset.subset_union_left s₀ ω g


end
end TothJBE
