import Conjectures.EdgePublic.FerroOrderedDistinctCycleMoments.BlockSpin5

/-
Free-vs-periodic cube comparison, pressure limit for free cubes, and
block-magnetization variance identity via SU(2) Casimir difference.
Adapted from EDGE-Public (quantum-ferromagnets-cycles-diffusion V01, commit
966754083afb10833d85582cd4d2590ecd8db476).
-/

noncomputable section
namespace FerroODCM

open Equiv Equiv.Perm Finset Function Matrix Filter Topology
open scoped Classical BigOperators Matrix

section Cubes2

private lemma swap_left_matKron {X : Type*} [Fintype X] [DecidableEq X] (A : Finset X)
    (a b : A) :
    permMat (Equiv.swap a.1 b.1) = matKron A (permMat (Equiv.swap a b)) 1 := by
  ext w v; simp only [permMat, matKron, Matrix.one_apply]
  have hiff : w ∘ Equiv.swap a.1 b.1 = v ↔
      (fun x : A => w x.1) ∘ Equiv.swap a b = (fun x => v x.1) ∧
      (fun x : {x : X // x ∉ A} => w x.1) = (fun x => v x.1) := by
    constructor
    · intro hw; refine ⟨funext fun ⟨x, hx⟩ => ?_, funext fun ⟨x, hx⟩ => ?_⟩
      · have := congrFun hw x
        by_cases h1 : x = a.1
        · subst h1; simpa [Equiv.swap_apply_left] using this
        · by_cases h2 : x = b.1
          · subst h2; simpa [Equiv.swap_apply_right] using this
          · have h1' : (⟨x, hx⟩ : A) ≠ a := fun h => h1 (congrArg Subtype.val h)
            have h2' : (⟨x, hx⟩ : A) ≠ b := fun h => h2 (congrArg Subtype.val h)
            simpa [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2'] using this
      · have h1 : x ≠ a.1 := fun h => hx (h ▸ a.2)
        have h2 : x ≠ b.1 := fun h => hx (h ▸ b.2)
        simpa [Equiv.swap_apply_of_ne_of_ne h1 h2] using congrFun hw x
    · rintro ⟨h1, h2⟩; funext x
      by_cases hx : x ∈ A
      · have := congrFun h1 ⟨x, hx⟩
        by_cases ha : x = a.1
        · subst ha; simpa [Equiv.swap_apply_left] using this
        · by_cases hb : x = b.1
          · subst hb; simpa [Equiv.swap_apply_right] using this
          · have ha' : (⟨x, hx⟩ : A) ≠ a := fun h => ha (congrArg Subtype.val h)
            have hb' : (⟨x, hx⟩ : A) ≠ b := fun h => hb (congrArg Subtype.val h)
            simpa [Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne ha' hb'] using this
      · have ha : x ≠ a.1 := fun h => hx (h ▸ a.2)
        have hb : x ≠ b.1 := fun h => hx (h ▸ b.2)
        simpa [Equiv.swap_apply_of_ne_of_ne ha hb] using congrFun h2 ⟨x, hx⟩
  by_cases h1 : (fun x : A => w x.1) ∘ Equiv.swap a b = (fun x => v x.1) <;>
  by_cases h2 : (fun x : {x : X // x ∉ A} => w x.1) = (fun x => v x.1) <;>
  simp [hiff, h1, h2]

private lemma swap_right_matKron {X : Type*} [Fintype X] [DecidableEq X] (A : Finset X)
    (a b : {x : X // x ∉ A}) :
    permMat (Equiv.swap a.1 b.1) = matKron A 1 (permMat (Equiv.swap a b)) := by
  ext w v; simp only [permMat, matKron, Matrix.one_apply]
  have hiff : w ∘ Equiv.swap a.1 b.1 = v ↔
      (fun x : A => w x.1) = (fun x => v x.1) ∧
      (fun x : {x : X // x ∉ A} => w x.1) ∘ Equiv.swap a b = (fun x => v x.1) := by
    constructor
    · intro hw; refine ⟨funext fun ⟨x, hx⟩ => ?_, funext fun ⟨x, hx⟩ => ?_⟩
      · have h1 : x ≠ a.1 := fun h => a.2 (h ▸ hx)
        have h2 : x ≠ b.1 := fun h => b.2 (h ▸ hx)
        simpa [Equiv.swap_apply_of_ne_of_ne h1 h2] using congrFun hw x
      · have := congrFun hw x
        by_cases h1 : x = a.1
        · subst h1; simpa [Equiv.swap_apply_left] using this
        · by_cases h2 : x = b.1
          · subst h2; simpa [Equiv.swap_apply_right] using this
          · have h1' : (⟨x, hx⟩ : {x : X // x ∉ A}) ≠ a := fun h => h1 (congrArg Subtype.val h)
            have h2' : (⟨x, hx⟩ : {x : X // x ∉ A}) ≠ b := fun h => h2 (congrArg Subtype.val h)
            simpa [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2'] using this
    · rintro ⟨h1, h2⟩; funext x
      by_cases hx : x ∈ A
      · have ha : x ≠ a.1 := fun h => a.2 (h ▸ hx)
        have hb : x ≠ b.1 := fun h => b.2 (h ▸ hx)
        simpa [Equiv.swap_apply_of_ne_of_ne ha hb] using congrFun h1 ⟨x, hx⟩
      · have := congrFun h2 ⟨x, hx⟩
        by_cases ha : x = a.1
        · subst ha; simpa [Equiv.swap_apply_left] using this
        · by_cases hb : x = b.1
          · subst hb; simpa [Equiv.swap_apply_right] using this
          · have ha' : (⟨x, hx⟩ : {x : X // x ∉ A}) ≠ a := fun h => ha (congrArg Subtype.val h)
            have hb' : (⟨x, hx⟩ : {x : X // x ∉ A}) ≠ b := fun h => hb (congrArg Subtype.val h)
            simpa [Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne ha' hb'] using this
  by_cases h1 : (fun x : A => w x.1) = (fun x => v x.1) <;>
  by_cases h2 : (fun x : {x : X // x ∉ A} => w x.1) ∘ Equiv.swap a b = (fun x => v x.1) <;>
  simp [hiff, h1, h2]

private lemma one_sub_swap_left_matKron {X : Type*} [Fintype X] [DecidableEq X] (A : Finset X)
    (a b : A) :
    (1 : Matrix (X → Bool) (X → Bool) ℝ) - permMat (Equiv.swap a.1 b.1) =
    matKron A ((1 : Matrix (A → Bool) (A → Bool) ℝ) - permMat (Equiv.swap a b)) 1 := by
  rw [swap_left_matKron A a b]
  ext w v; simp only [Matrix.sub_apply, matKron, Matrix.one_apply]
  by_cases hw : w = v
  · subst hw; simp
  · have hne : (fun x : A => w x.1) ≠ (fun x => v x.1) ∨
        (fun x : {x : X // x ∉ A} => w x.1) ≠ (fun x => v x.1) := by
      by_contra h; push Not at h; exact hw ((eq_iff_split A w v).mpr h)
    rcases hne with ha | hb
    · simp only [hw, ha, ite_false]; ring
    · simp only [hw, hb, ite_false]; ring

private lemma one_sub_swap_right_matKron {X : Type*} [Fintype X] [DecidableEq X] (A : Finset X)
    (a b : {x : X // x ∉ A}) :
    (1 : Matrix (X → Bool) (X → Bool) ℝ) - permMat (Equiv.swap a.1 b.1) =
    matKron A 1 ((1 : Matrix ({x : X // x ∉ A} → Bool) _ ℝ) - permMat (Equiv.swap a b)) := by
  rw [swap_right_matKron A a b]
  ext w v; simp only [Matrix.sub_apply, matKron, Matrix.one_apply]
  by_cases hw : w = v
  · subst hw; simp
  · have hne : (fun x : A => w x.1) ≠ (fun x => v x.1) ∨
        (fun x : {x : X // x ∉ A} => w x.1) ≠ (fun x => v x.1) := by
      by_contra h; push Not at h; exact hw ((eq_iff_split A w v).mpr h)
    rcases hne with ha | hb
    · simp only [hw, ha, ite_false]; ring
    · simp only [hw, hb, ite_false]; ring

private lemma exp_magMat_trace (X : Type*) [Fintype X] [DecidableEq X] (h : ℝ) :
    (NormedSpace.exp (h • magMat (X := X))).trace =
    (2 * Real.cosh (h / 2)) ^ Fintype.card X := by
  unfold magMat
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq]
  have hpt : ∀ w : X → Bool,
      NormedSpace.exp (h • fun u : X → Bool => magZ u) w = Real.exp (h * magZ w) := fun w => by
    have h0 : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • (h • fun u : X → Bool => magZ u) ^ k)
        (NormedSpace.exp (h • fun u : X → Bool => magZ u)) := by
      rw [NormedSpace.exp_eq_tsum ℝ]
      exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) _).hasSum
    have h1 : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • (h * magZ w) ^ k)
        (NormedSpace.exp (h • fun u : X → Bool => magZ u) w) :=
      Pi.hasSum.mp h0 w
    rw [Real.exp_eq_exp_ℝ]
    exact h1.unique (by
      rw [NormedSpace.exp_eq_tsum ℝ]
      exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) _).hasSum)
  simp_rw [hpt]
  have hprod : ∑ w : X → Bool, Real.exp (h * magZ w) =
      ∏ _x : X, (Real.exp (h / 2) + Real.exp (-(h / 2))) := by
    have h0 : ∀ w : X → Bool, Real.exp (h * magZ w) =
        ∏ x : X, Real.exp (h * if w x then (1 / 2 : ℝ) else -1 / 2) := fun w => by
      rw [← Real.exp_sum, magZ, Finset.mul_sum]
    simp_rw [h0]
    rw [← Fintype.prod_sum (fun (_x : X) (b : Bool) => Real.exp (h * if b then (1 / 2 : ℝ) else -1 / 2))]
    refine Finset.prod_congr rfl fun _ _ => ?_
    simp; ring_nf
  rw [hprod, Finset.prod_const, card_univ]
  congr 1; rw [Real.cosh_eq]; ring

private lemma trace_exp_cube_conj {l r : ℕ} (hr : r ≤ l + 2) (β h : ℝ) (z : Tor l) :
    let Su := boxSet l r z
    let Hu_loc : Matrix (Su → Bool) (Su → Bool) ℝ :=
      (1 / 2 : ℝ) • ∑ e : CubeEdge r,
        (1 - permMat (Equiv.swap (boxEquiv hr z e.1.1) (boxEquiv hr z (cubeTip e))))
    (NormedSpace.exp ((-β) • Hu_loc + h • magMat)).trace =
    (NormedSpace.exp ((-β) • cubeHam r + h • magMat)).trace := by
  intro Su Hu_loc
  let e := boxConfEquiv hr z
  have hconj : ∀ w v : Su → Bool, ((-β) • Hu_loc + h • (magMat (X := Su))) w v =
      ((-β) • cubeHam r + h • (magMat (X := Cube r))) (e w) (e v) := by
    intro w v
    have hH : Hu_loc w v = cubeHam r (e w) (e v) := by
      unfold Hu_loc cubeHam spinHam
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.sum_apply,
        Matrix.one_apply]
      have heq_wv : w = v ↔ e w = e v := e.injective.eq_iff.symm
      have hsw : ∀ ce : CubeEdge r,
          permMat (Equiv.swap (boxEquiv hr z ce.1.1) (boxEquiv hr z (cubeTip ce))) w v =
          permMat (cubeSwap ce) (e w) (e v) := by
        intro ce; simp only [permMat, cubeSwap]
        have hiff : w ∘ Equiv.swap (boxEquiv hr z ce.1.1) (boxEquiv hr z (cubeTip ce)) = v ↔
            e w ∘ Equiv.swap ce.1.1 (cubeTip ce) = e v := by
          constructor
          · intro h0; funext x; have := congrFun h0 (boxEquiv hr z x)
            by_cases h1 : x = ce.1.1
            · subst h1; simpa [e, boxConfEquiv] using this
            · by_cases h2 : x = cubeTip ce
              · subst h2; simpa [e, boxConfEquiv] using this
              · have h1' : boxEquiv hr z x ≠ boxEquiv hr z ce.1.1 :=
                  fun h' => h1 ((boxEquiv hr z).injective h')
                have h2' : boxEquiv hr z x ≠ boxEquiv hr z (cubeTip ce) :=
                  fun h' => h2 ((boxEquiv hr z).injective h')
                simpa [Equiv.swap_apply_of_ne_of_ne h1 h2,
                  Equiv.swap_apply_of_ne_of_ne h1' h2', e, boxConfEquiv] using this
          · intro h0; funext y; have := congrFun h0 ((boxEquiv hr z).symm y)
            by_cases h1 : (boxEquiv hr z).symm y = ce.1.1
            · have hy := (boxEquiv hr z).symm_apply_eq.mp h1; subst hy
              simpa [e, boxConfEquiv] using this
            · by_cases h2 : (boxEquiv hr z).symm y = cubeTip ce
              · have hy := (boxEquiv hr z).symm_apply_eq.mp h2; subst hy
                simpa [e, boxConfEquiv] using this
              · have h1' : y ≠ boxEquiv hr z ce.1.1 :=
                  fun h' => h1 ((boxEquiv hr z).symm_apply_eq.mpr h')
                have h2' : y ≠ boxEquiv hr z (cubeTip ce) :=
                  fun h' => h2 ((boxEquiv hr z).symm_apply_eq.mpr h')
                simpa [Equiv.swap_apply_of_ne_of_ne h1 h2,
                  Equiv.swap_apply_of_ne_of_ne h1' h2', e, boxConfEquiv] using this
        exact if_congr hiff rfl rfl
      rw [Finset.sum_sub_distrib, Finset.sum_const, card_univ, nsmul_eq_mul]
      simp_rw [hsw, heq_wv]; ring
    have hmag : magMat w v = magMat (e w) (e v) := by
      simp only [magMat, Matrix.diagonal_apply, e.injective.eq_iff]
      congr 1; unfold magZ
      rw [← (boxEquiv hr z).sum_comp (fun y : Su => if w y then (1 / 2 : ℝ) else -1 / 2)]
      refine Finset.sum_congr rfl fun x _ => ?_
      change (if w (boxEquiv hr z x) = true then (1 / 2 : ℝ) else -1 / 2) =
        if w ((boxEquiv hr z).symm.symm x) = true then (1 / 2 : ℝ) else -1 / 2
      simp
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hH, hmag]
  set A : Matrix (Su → Bool) (Su → Bool) ℝ := (-β) • Hu_loc + h • (magMat (X := Su))
  set B : Matrix (Cube r → Bool) (Cube r → Bool) ℝ := (-β) • cubeHam r + h • (magMat (X := Cube r))
  have hB_h : B.IsHermitian :=
    (isHerm_smul (-β) (cubeHam_isHermitian r)).add
      (isHerm_smul h (by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, magMat_symm]))
  have hA_h : A.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext w v
    change A v w = A w v
    rw [hconj v w, hconj w v]
    have hBT : Bᵀ = B := by simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hB_h
    exact congrFun (congrFun hBT (e w)) (e v)
  set U := (hB_h.eigenvectorUnitary : Matrix (Cube r → Bool) (Cube r → Bool) ℝ)
  have hU1 : U * Uᵀ = 1 := unitary_mul_transpose B hB_h
  have hU2 : Uᵀ * U = 1 := transpose_mul_unitary B hB_h
  let V : Matrix (Su → Bool) (Su → Bool) ℝ := Matrix.of fun i j => U (e i) (e j)
  have hV1 : V * Vᵀ = 1 := by
    ext i j
    have h1 : (V * Vᵀ) i j = ∑ k : Su → Bool, U (e i) (e k) * U (e j) (e k) := by
      simp [Matrix.mul_apply, V]
    rw [h1, e.sum_comp (fun k => U (e i) k * U (e j) k)]
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, e.injective.eq_iff] using
      congrFun (congrFun hU1 (e i)) (e j)
  have hV2 : Vᵀ * V = 1 := by
    ext i j
    have h1 : (Vᵀ * V) i j = ∑ k : Su → Bool, U (e k) (e i) * U (e k) (e j) := by
      simp [Matrix.mul_apply, V]
    rw [h1, e.sum_comp (fun k => U k (e i) * U k (e j))]
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, e.injective.eq_iff] using
      congrFun (congrFun hU2 (e i)) (e j)
  have hAV : A = V * diagonal (fun j => hB_h.eigenvalues (e j)) * Vᵀ := by
    ext i j
    have hB_diag := congrFun (congrFun (matFun_id_eq B hB_h) (e i)) (e j)
    rw [hconj i j, hB_diag]
    have h1 : (V * diagonal (fun j => hB_h.eigenvalues (e j)) * Vᵀ) i j =
        ∑ k : Su → Bool, U (e i) (e k) * hB_h.eigenvalues (e k) * U (e j) (e k) := by
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, V, Matrix.of_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, ite_true]
      rfl
    rw [h1, e.sum_comp (fun k => U (e i) k * hB_h.eigenvalues k * U (e j) k)]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, U,
      mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, ite_true]
  rw [← matFun_exp A hA_h, ← matFun_exp B hB_h,
    matFun_eq_of_diag A hA_h V hV1 hV2 (fun j => hB_h.eigenvalues (e j)) hAV Real.exp]
  have htrV : (V * diagonal (fun j => Real.exp (hB_h.eigenvalues (e j))) * Vᵀ).trace =
      (diagonal (fun j => Real.exp (hB_h.eigenvalues (e j)))).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV2, one_mul]
  rw [htrV, Matrix.trace_diagonal, matFun_trace]
  exact e.sum_comp (fun k => Real.exp (hB_h.eigenvalues k))

lemma free_cube_bounds {l r : ℕ} (hr : r ≤ l + 2) {β : ℝ} (hβ : 0 ≤ β) (h : ℝ) :
    let q := (l + 3) / (r + 1)
    let rem : ℕ := Vol l - q ^ 3 * (r + 1) ^ 3
    let bdry : ℕ := 3 * rem + q ^ 3 * (3 * (r + 1) ^ 2)
    let Ztor := Real.log (NormedSpace.exp ((-β) • torHam l + h • magMat)).trace
    q ^ 3 * cubeZ β h r + (rem : ℝ) * Real.log (2 * Real.cosh (h / 2)) - β * (bdry : ℝ) ≤ Ztor ∧
    Ztor ≤ q ^ 3 * cubeZ β h r + (rem : ℝ) * Real.log (2 * Real.cosh (h / 2)) ∧
    (rem : ℝ) ≤ 3 * (r : ℝ) * (l + 3 : ℝ) ^ 2 ∧
    (bdry : ℝ) ≤ 9 * (r : ℝ) * (l + 3 : ℝ) ^ 2 + 3 * (l + 3 : ℝ) ^ 3 / (r + 1 : ℝ) := by
  intro q rem bdry Ztor
  have hq_le : q * (r + 1) ≤ l + 3 := Nat.div_mul_le_self (l + 3) (r + 1)
  have hq_ge : l + 3 ≤ q * (r + 1) + r := by
    have hdm := Nat.div_add_mod (l + 3) (r + 1)
    have hm := Nat.mod_lt (l + 3) (show 0 < r + 1 by omega)
    dsimp only [q]
    nlinarith
  have hq3_le : q ^ 3 * (r + 1) ^ 3 ≤ Vol l := by
    unfold Vol; rw [← mul_pow]; exact Nat.pow_le_pow_left hq_le 3
  have hrem_bd : (rem : ℝ) ≤ 3 * (r : ℝ) * (l + 3 : ℝ) ^ 2 := by
    have hrem_cast : (rem : ℝ) = ((l + 3 : ℝ) ^ 3) - ((q * (r + 1) : ℝ) ^ 3) := by
      have := Nat.cast_sub (R := ℝ) hq3_le
      unfold rem Vol at this ⊢; push_cast at this ⊢; linarith
    have hdiff : (l + 3 : ℝ) - (q * (r + 1) : ℝ) ≤ r := by
      have : (l + 3 : ℝ) ≤ (q * (r + 1) : ℝ) + r := by exact_mod_cast hq_ge
      linarith
    have hleR : (q * (r + 1) : ℝ) ≤ (l + 3 : ℝ) := by exact_mod_cast hq_le
    rw [hrem_cast]
    have hfac : (l + 3 : ℝ) ^ 3 - (q * (r + 1) : ℝ) ^ 3 =
        ((l + 3 : ℝ) - (q * (r + 1) : ℝ)) *
        ((l + 3 : ℝ) ^ 2 + (l + 3 : ℝ) * (q * (r + 1) : ℝ) + (q * (r + 1) : ℝ) ^ 2) := by ring
    rw [hfac]
    have hq_nn : (0 : ℝ) ≤ q * (r + 1) := by positivity
    have hsq3 : (l + 3 : ℝ) ^ 2 + (l + 3 : ℝ) * (q * (r + 1) : ℝ) + (q * (r + 1) : ℝ) ^ 2 ≤
        3 * (l + 3 : ℝ) ^ 2 := by nlinarith
    calc ((l + 3 : ℝ) - (q * (r + 1) : ℝ)) *
            ((l + 3 : ℝ) ^ 2 + (l + 3 : ℝ) * (q * (r + 1) : ℝ) + (q * (r + 1) : ℝ) ^ 2)
        ≤ ((l + 3 : ℝ) - (q * (r + 1) : ℝ)) * (3 * (l + 3 : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq3 (by linarith)
      _ ≤ (r : ℝ) * (3 * (l + 3 : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hdiff (by positivity)
      _ = 3 * (r : ℝ) * (l + 3 : ℝ) ^ 2 := by ring
  have hbdry_bd : (bdry : ℝ) ≤ 9 * (r : ℝ) * (l + 3 : ℝ) ^ 2 + 3 * (l + 3 : ℝ) ^ 3 / (r + 1 : ℝ) := by
    have hq3_r : (q : ℝ) ^ 3 * (3 * (r + 1 : ℝ) ^ 2) ≤ 3 * (l + 3 : ℝ) ^ 3 / (r + 1 : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : (q * (r + 1) : ℝ) ^ 3 ≤ (l + 3 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast hq_le) 3
      rw [mul_pow] at h1; linarith
    unfold bdry; push_cast; linarith
  let S : (Fin 3 → Fin q) → Finset (Tor l) := fun u => boxSet l r (tileOrigin l r u)
  let U : Finset (Tor l) := univ.biUnion S
  let R : Finset (Tor l) := univ \ U
  have hcard_U : U.card = q ^ 3 * (r + 1) ^ 3 := by
    rw [Finset.card_biUnion (fun u _ v _ hne => tile_disjoint hr u v hne)]
    rw [Finset.sum_congr rfl fun u _ => card_boxSet hr (tileOrigin l r u)]
    rw [Finset.sum_const, card_univ, Fintype.card_pi, smul_eq_mul]
    rw [Finset.prod_const, card_univ, Fintype.card_fin, Fintype.card_fin]
  have hcard_R : R.card = rem := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), card_univ, card_tor, hcard_U]
  let isTileEdge : (Fin 3 → Fin q) → Edge l → Prop := fun u e =>
    ∃ ce : CubeEdge r, boxEmbed l r (tileOrigin l r u) ce.1.1 = e.1 ∧ ce.1.2 = e.2
  let Eint : Finset (Edge l) := univ.filter fun e => ∃ u : Fin 3 → Fin q, isTileEdge u e
  let Ebdry : Finset (Edge l) := univ \ Eint
  have hEbdry_card : Ebdry.card ≤ bdry := by
    have hsub : Ebdry ⊆ (R ×ˢ univ) ∪
        univ.biUnion (fun u : Fin 3 → Fin q =>
          (univ.filter (fun p : Cube r × Fin 3 => (p.1 p.2).val = r)).image
            (fun p => (boxEmbed l r (tileOrigin l r u) p.1, p.2))) := by
      intro e he
      rw [Finset.mem_sdiff, mem_filter] at he
      have hnot : ¬∃ u, isTileEdge u e := fun h => he.2 ⟨mem_univ e, h⟩
      by_cases hU : e.1 ∈ U
      · obtain ⟨u, _, hxu⟩ := mem_biUnion.mp hU
        obtain ⟨x, _, hx⟩ := mem_image.mp hxu
        have hface : (x e.2).val = r := by
          by_contra hne
          have hlt : (x e.2).val + 1 < r + 1 := by have := (x e.2).isLt; omega
          exact hnot ⟨u, ⟨(x, e.2), hlt⟩, hx, rfl⟩
        refine mem_union_right _ (mem_biUnion.mpr ⟨u, mem_univ u, ?_⟩)
        refine mem_image.mpr ⟨(x, e.2), mem_filter.mpr ⟨mem_univ _, hface⟩, Prod.ext hx rfl⟩
      · exact mem_union_left _ (mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_univ _, hU⟩, mem_univ _⟩)
    calc Ebdry.card
        ≤ (R ×ˢ (univ : Finset (Fin 3))).card +
            (univ.biUnion fun u : Fin 3 → Fin q =>
              (univ.filter (fun p : Cube r × Fin 3 => (p.1 p.2).val = r)).image
                (fun p => (boxEmbed l r (tileOrigin l r u) p.1, p.2))).card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      _ ≤ R.card * 3 + ∑ _u : Fin 3 → Fin q,
            (univ.filter (fun p : Cube r × Fin 3 => (p.1 p.2).val = r)).card := by
          refine add_le_add (by simp [Finset.card_product]) ?_
          exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
      _ = bdry := by
          have hface_card : (univ.filter (fun p : Cube r × Fin 3 => (p.1 p.2).val = r)).card =
              3 * (r + 1) ^ 2 := by
            have : ∀ d : Fin 3, (univ.filter (fun x : Cube r => (x d).val = r)).card = (r + 1) ^ 2 := by
              intro d
              let e : {x : Cube r // (x d).val = r} ≃ ({i : Fin 3 // i ≠ d} → Fin (r + 1)) := {
                toFun := fun x i => x.1 i.1
                invFun := fun f => ⟨fun i => if h : i = d then ⟨r, by omega⟩ else f ⟨i, h⟩, by simp⟩
                left_inv := fun ⟨x, hx⟩ => Subtype.ext (funext fun i => by
                  by_cases h : i = d
                  · subst h; simp; exact Fin.ext hx.symm
                  · simp [h])
                right_inv := fun f => funext fun ⟨i, h⟩ => by simp [h]
              }
              have h1 := Fintype.card_congr e
              rw [Fintype.card_subtype] at h1
              rw [h1, Fintype.card_pi]
              have hc : Fintype.card {i : Fin 3 // i ≠ d} = 2 := by
                rw [Fintype.card_subtype_compl, Fintype.card_fin,
                  show Fintype.card {i : Fin 3 // i = d} = 1 from Fintype.card_unique]
              simp [hc]
            calc (univ.filter (fun p : Cube r × Fin 3 => (p.1 p.2).val = r)).card
                = ∑ d : Fin 3, (univ.filter (fun x : Cube r => (x d).val = r)).card := by
                  rw [← Fintype.card_subtype]
                  have he : {p : Cube r × Fin 3 // (p.1 p.2).val = r} ≃
                      Σ d : Fin 3, {x : Cube r // (x d).val = r} :=
                    { toFun := fun ⟨⟨x, d⟩, h⟩ => ⟨d, ⟨x, h⟩⟩
                      invFun := fun ⟨d, ⟨x, h⟩⟩ => ⟨⟨x, d⟩, h⟩
                      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
                  rw [Fintype.card_congr he, Fintype.card_sigma]
                  simp_rw [Fintype.card_subtype]
              _ = 3 * (r + 1) ^ 2 := by simp [this]
          rw [hcard_R, hface_card, Finset.sum_const, card_univ, Fintype.card_pi, Fintype.card_fin]
          simp [bdry]; ring
  let Hdec : Matrix (Tor l → Bool) (Tor l → Bool) ℝ :=
    (1 / 2 : ℝ) • ∑ e ∈ Eint, ((1 : Matrix (Tor l → Bool) (Tor l → Bool) ℝ) - permMat (edgeSwap e))
  have hHdiff : torHam l - Hdec =
      (1 / 2 : ℝ) • ∑ e ∈ Ebdry, ((1 : Matrix (Tor l → Bool) (Tor l → Bool) ℝ) - permMat (edgeSwap e)) := by
    have htor_eq : torHam l = (1 / 2 : ℝ) • ∑ e : Edge l,
        ((1 : Matrix (Tor l → Bool) (Tor l → Bool) ℝ) - permMat (edgeSwap e)) := by
      ext w v
      simp only [torHam, spinHam, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const, card_univ, nsmul_eq_mul,
        Matrix.one_apply, mul_ite, mul_one, mul_zero, Matrix.natCast_apply]
      by_cases hw : w = v <;> simp [hw] <;> ring
    rw [htor_eq]; dsimp only [Hdec]
    rw [← smul_sub, ← Finset.sum_sdiff (Finset.subset_univ Eint)]
    congr 1; abel
  have hHdec_h : Hdec.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp only [Hdec, transpose_smul, transpose_sum, transpose_sub, transpose_one, permMat_transpose,
      edgeSwap, Equiv.swap_inv]
  have hZdec : Real.log (NormedSpace.exp ((-β) • Hdec + h • magMat)).trace =
      q ^ 3 * cubeZ β h r + (rem : ℝ) * Real.log (2 * Real.cosh (h / 2)) := by
    have hHdec_split : ∀ (T : Finset (Fin 3 → Fin q)),
        let UT := T.biUnion S
        let RT := univ \ UT
        let eT : Finset (Edge l) := univ.filter fun e => ∃ u ∈ T, isTileEdge u e
        let HT : Matrix (Tor l → Bool) (Tor l → Bool) ℝ :=
          (1 / 2 : ℝ) • ∑ e ∈ eT, (1 - permMat (edgeSwap e))
        (NormedSpace.exp ((-β) • HT + h • magMat)).trace =
        (NormedSpace.exp ((-β) • cubeHam r + h • magMat)).trace ^ T.card *
        (2 * Real.cosh (h / 2)) ^ RT.card := by
      intro T; induction T using Finset.induction_on with
      | empty =>
        simp only [Finset.biUnion_empty, Finset.sdiff_empty, Finset.notMem_empty, false_and,
          exists_false, Finset.filter_false, Finset.sum_empty, smul_zero, zero_add,
          Finset.card_empty, pow_zero, one_mul, card_univ, card_tor]
        rw [← card_tor l]; exact exp_magMat_trace (Tor l) h
      | @insert u T hu ih =>
        dsimp only at ih ⊢
        set Su := S u
        set Rc := univ \ (insert u T).biUnion S
        set e_u : Finset (Edge l) := univ.filter fun e => isTileEdge u e
        set e_T : Finset (Edge l) := univ.filter fun e => ∃ v ∈ T, isTileEdge v e
        have he_mem_S : ∀ (v : Fin 3 → Fin q) (e : Edge l), isTileEdge v e →
            e.1 ∈ S v ∧ tip e ∈ S v := fun v e ⟨ce, h1, h2⟩ =>
          ⟨h1 ▸ mem_image_of_mem _ (mem_univ ce.1.1),
           mem_image.mpr ⟨cubeTip ce, mem_univ _, funext fun i => by
             simp only [tip, boxEmbed, cubeTip, ← h1, ← h2]
             by_cases hi : i = ce.1.2
             · subst hi; simp only [dite_true, ite_true]; push_cast; ring
             · simp [hi]⟩⟩
        have he_disj : Disjoint e_u e_T := by
          rw [Finset.disjoint_left]; intro e he1 he2
          have hx1 := (he_mem_S u e (mem_filter.mp he1).2).1
          obtain ⟨v, hv, hve⟩ := (mem_filter.mp he2).2
          have hx2 := (he_mem_S v e hve).1
          exact Finset.disjoint_left.mp (tile_disjoint hr u v (fun h => hu (h ▸ hv))) hx1 hx2
        have he_union : (univ.filter fun e : Edge l => ∃ v ∈ insert u T, isTileEdge v e) =
            e_u ∪ e_T := by
          ext e; simp only [e_u, e_T, mem_filter, mem_univ, true_and, mem_union, mem_insert]
          constructor
          · rintro ⟨v, rfl | hv, hve⟩
            · exact Or.inl hve
            · exact Or.inr ⟨v, hv, hve⟩
          · rintro (hu_e | ⟨v, hv, hve⟩)
            · exact ⟨u, Or.inl rfl, hu_e⟩
            · exact ⟨v, Or.inr hv, hve⟩
        let Hu_loc : Matrix (Su → Bool) (Su → Bool) ℝ :=
          (1 / 2 : ℝ) • ∑ e : CubeEdge r,
            (1 - permMat (Equiv.swap (boxEquiv hr (tileOrigin l r u) e.1.1)
              (boxEquiv hr (tileOrigin l r u) (cubeTip e))))
        let notInSu : ∀ e : {e // e ∈ e_T}, e.1.1 ∉ Su ∧ tip e.1 ∉ Su := fun e => by
          obtain ⟨v, hv, hve⟩ := (mem_filter.mp e.2).2
          obtain ⟨h1, h2⟩ := he_mem_S v e.1 hve
          have hd := tile_disjoint hr u v (fun h => hu (h ▸ hv))
          exact ⟨fun hx => Finset.disjoint_left.mp hd hx h1,
            fun hx => Finset.disjoint_left.mp hd hx h2⟩
        let HT_loc : Matrix ({x : Tor l // x ∉ Su} → Bool) ({x : Tor l // x ∉ Su} → Bool) ℝ :=
          (1 / 2 : ℝ) • ∑ e ∈ e_T.attach,
            (1 - permMat (Equiv.swap ⟨e.1.1, (notInSu e).1⟩ ⟨tip e.1, (notInSu e).2⟩))
        let M : Matrix (Su → Bool) (Su → Bool) ℝ := (-β) • Hu_loc + h • magMat
        let N : Matrix ({x : Tor l // x ∉ Su} → Bool) ({x : Tor l // x ∉ Su} → Bool) ℝ :=
          (-β) • HT_loc + h • magMat
        have hlinL : ∀ (c : ℝ) (P Q : Matrix (Su → Bool) (Su → Bool) ℝ),
            matKron Su (c • P + Q) 1 = c • matKron Su P 1 + matKron Su Q 1 := by
          intro c P Q; ext w v; simp [matKron]; ring
        have hlinR : ∀ (c : ℝ) (P Q : Matrix ({x : Tor l // x ∉ Su} → Bool) _ ℝ),
            matKron Su 1 (c • P + Q) = c • matKron Su 1 P + matKron Su 1 Q := by
          intro c P Q; ext w v; simp [matKron]; ring
        have hsmulL : ∀ (c : ℝ) (P : Matrix (Su → Bool) (Su → Bool) ℝ),
            matKron Su (c • P) 1 = c • matKron Su P 1 := by
          intro c P; ext w v; simp [matKron]; ring
        have hsmulR : ∀ (c : ℝ) (P : Matrix ({x : Tor l // x ∉ Su} → Bool) _ ℝ),
            matKron Su 1 (c • P) = c • matKron Su 1 P := by
          intro c P; ext w v; simp [matKron]; ring
        have hsumL : ∀ (f : CubeEdge r → Matrix (Su → Bool) (Su → Bool) ℝ),
            matKron Su (∑ e, f e) 1 = ∑ e, matKron Su (f e) 1 := by
          intro f; ext w v; simp [matKron, Finset.sum_mul]
        have hsumR : ∀ (s : Finset {e // e ∈ e_T})
            (f : {e // e ∈ e_T} → Matrix ({x : Tor l // x ∉ Su} → Bool) _ ℝ),
            matKron Su 1 (∑ e ∈ s, f e) = ∑ e ∈ s, matKron Su 1 (f e) := by
          intro s f; ext w v; simp [matKron, Finset.mul_sum]
        have heu_bij : ∑ e ∈ e_u, ((1 : Matrix (Tor l → Bool) (Tor l → Bool) ℝ) - permMat (edgeSwap e)) =
            ∑ e : CubeEdge r, (1 - permMat (Equiv.swap (boxEquiv hr (tileOrigin l r u) e.1.1).1
              (boxEquiv hr (tileOrigin l r u) (cubeTip e)).1)) := by
          symm
          refine Finset.sum_bij (fun e _ => (boxEmbed l r (tileOrigin l r u) e.1.1, e.1.2))
            (fun e _ => mem_filter.mpr ⟨mem_univ _, e, rfl, rfl⟩)
            (fun e₁ _ e₂ _ heq => by
              have h1 := Prod.mk.inj heq
              exact Subtype.ext (Prod.ext (boxEmbed_injective hr _ h1.1) h1.2))
            (fun e he => by
              obtain ⟨ce, h1, h2⟩ := (mem_filter.mp he).2
              exact ⟨ce, mem_univ _, Prod.ext h1 h2⟩)
            (fun e _ => by
              have ht : tip (boxEmbed l r (tileOrigin l r u) e.1.1, e.1.2) =
                  boxEmbed l r (tileOrigin l r u) (cubeTip e) := by
                funext i
                simp only [tip, boxEmbed, cubeTip]
                by_cases hi : i = e.1.2
                · subst hi; simp only [dite_true, ite_true]; push_cast; ring
                · simp [hi]
              congr 2; rw [edgeSwap, ht]; rfl)
        have hM_eq : matKron Su M 1 =
            (-β) • ((1 / 2 : ℝ) • ∑ e ∈ e_u,
              ((1 : Matrix (Tor l → Bool) (Tor l → Bool) ℝ) - permMat (edgeSwap e))) +
            matKron Su (h • magMat) 1 := by
          have hs_eq : matKron Su (∑ e : CubeEdge r,
              ((1 : Matrix (Su → Bool) (Su → Bool) ℝ) -
                permMat (Equiv.swap (boxEquiv hr (tileOrigin l r u) e.1.1)
                  (boxEquiv hr (tileOrigin l r u) (cubeTip e))))) 1 =
              ∑ e : CubeEdge r, ((1 : Matrix (Tor l → Bool) (Tor l → Bool) ℝ) -
                permMat (Equiv.swap (boxEquiv hr (tileOrigin l r u) e.1.1).1
                  (boxEquiv hr (tileOrigin l r u) (cubeTip e)).1)) := by
            rw [hsumL]
            exact Finset.sum_congr rfl fun e _ => (one_sub_swap_left_matKron Su _ _).symm
          rw [show M = (-β) • Hu_loc + h • magMat from rfl, hlinL,
            show Hu_loc = (1 / 2 : ℝ) • _ from rfl, hsmulL, hs_eq, heu_bij]
        have hN_eq : matKron Su 1 N =
            (-β) • ((1 / 2 : ℝ) • ∑ e ∈ e_T,
              ((1 : Matrix (Tor l → Bool) (Tor l → Bool) ℝ) - permMat (edgeSwap e))) +
            matKron Su 1 (h • magMat) := by
          have hs_eq : matKron Su 1 (∑ e ∈ e_T.attach,
              ((1 : Matrix ({x : Tor l // x ∉ Su} → Bool) _ ℝ) -
                permMat (Equiv.swap ⟨e.1.1, (notInSu e).1⟩ ⟨tip e.1, (notInSu e).2⟩))) =
              ∑ e ∈ e_T, ((1 : Matrix (Tor l → Bool) (Tor l → Bool) ℝ) - permMat (edgeSwap e)) := by
            rw [hsumR, ← Finset.sum_attach e_T]
            exact Finset.sum_congr rfl fun e _ => (one_sub_swap_right_matKron Su _ _).symm
          rw [show N = (-β) • HT_loc + h • magMat from rfl, hlinR,
            show HT_loc = (1 / 2 : ℝ) • _ from rfl, hsmulR, hs_eq]
        have hmag_split : h • magMat (X := Tor l) =
            matKron Su (h • magMat) 1 + matKron Su 1 (h • magMat) := by
          rw [magMat_matKron_split Su, smul_add, hsmulL, hsmulR]
        have hdecomp : (-β) • ((1 / 2 : ℝ) • ∑ e ∈ univ.filter (fun e : Edge l =>
              ∃ v ∈ insert u T, isTileEdge v e),
              ((1 : Matrix (Tor l → Bool) (Tor l → Bool) ℝ) - permMat (edgeSwap e))) + h • magMat =
            matKron Su M 1 + matKron Su 1 N := by
          rw [he_union, Finset.sum_union he_disj, hM_eq, hN_eq, hmag_split, smul_add, smul_add]
          abel
        rw [hdecomp, exp_matKron_add, trace_exp_cube_conj hr β h (tileOrigin l r u)]
        have hdec_T : (-β) • ((1 / 2 : ℝ) • ∑ e ∈ e_T,
              ((1 : Matrix (Tor l → Bool) (Tor l → Bool) ℝ) - permMat (edgeSwap e))) +
              h • magMat =
            matKron Su (h • magMat) 1 + matKron Su 1 N := by
          rw [hN_eq, hmag_split]; abel
        have hN_tr : (NormedSpace.exp N).trace * (2 * Real.cosh (h / 2)) ^ Su.card =
            (NormedSpace.exp ((-β) • ((1 / 2 : ℝ) • ∑ e ∈ e_T, (1 - permMat (edgeSwap e))) +
              h • magMat)).trace := by
          rw [hdec_T, exp_matKron_add, exp_magMat_trace Su h, Fintype.card_coe, mul_comm]
        have hRT_card : (univ \ T.biUnion S).card = Rc.card + Su.card := by
          have : univ \ T.biUnion S = Rc ∪ Su := by
            ext x; simp only [Rc, Su, Finset.mem_sdiff, mem_univ, true_and,
              Finset.biUnion_insert, mem_union]
            by_cases hxu : x ∈ S u
            · simp only [hxu, or_true, iff_true, not_true_eq_false]
              rw [Finset.mem_biUnion]; rintro ⟨v, hv, hxv⟩
              exact Finset.disjoint_left.mp (tile_disjoint hr u v (fun h => hu (h ▸ hv))) hxu hxv
            · simp [hxu]
          have hd : Disjoint Rc Su := Finset.disjoint_left.mpr fun x hx1 hx2 =>
            (Finset.mem_sdiff.mp hx1).2 (by rw [Finset.biUnion_insert]; exact mem_union_left _ hx2)
          rw [this, Finset.card_union_of_disjoint hd]
        have hmul : (NormedSpace.exp N).trace * (2 * Real.cosh (h / 2)) ^ Su.card =
            (NormedSpace.exp ((-β) • cubeHam r + h • magMat)).trace ^ T.card *
            (2 * Real.cosh (h / 2)) ^ Rc.card * (2 * Real.cosh (h / 2)) ^ Su.card := by
          rw [hN_tr, ih, hRT_card, pow_add, mul_assoc]
        have hcpos : 0 < (2 * Real.cosh (h / 2)) ^ Su.card :=
          pow_pos (by linarith [Real.cosh_pos (h / 2)]) _
        rw [mul_right_cancel₀ hcpos.ne' hmul, Finset.card_insert_of_notMem hu, pow_succ']
        ring
    have hsp := hHdec_split univ
    simp only [card_univ, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
      Finset.card_univ] at hsp
    have hpos_cube : 0 < (NormedSpace.exp ((-β) • cubeHam r + h • magMat)).trace :=
      exp_neg_inv_trace_pos ((isHerm_smul (-β) (cubeHam_isHermitian r)).add
        (isHerm_smul h (by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, magMat_symm])))
    have hpos_cosh : 0 < 2 * Real.cosh (h / 2) := by linarith [Real.cosh_pos (h / 2)]
    change Real.log (NormedSpace.exp ((-β) • Hdec + h • magMat)).trace = _
    have hsp' : (NormedSpace.exp ((-β) • Hdec + h • magMat)).trace =
        (NormedSpace.exp ((-β) • cubeHam r + h • magMat)).trace ^ q ^ 3 *
        (2 * Real.cosh (h / 2)) ^ rem := by
      have hcard_R' : (univ \ (univ : Finset (Fin 3 → Fin q)).biUnion S).card = rem := by
        rw [← hcard_R]
      rw [hcard_R'] at hsp
      exact hsp
    rw [hsp', Real.log_mul (pow_pos hpos_cube _).ne' (pow_pos hpos_cosh _).ne',
      Real.log_pow, Real.log_pow]
    simp [cubeZ]
  have hAtor_h : ((-β) • torHam l + h • magMat).IsHermitian :=
    (isHerm_smul (-β) (torHam_isHermitian l)).add
      (isHerm_smul h (by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, magMat_symm]))
  have hAdec_h : ((-β) • Hdec + h • magMat).IsHermitian :=
    (isHerm_smul (-β) hHdec_h).add
      (isHerm_smul h (by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, magMat_symm]))
  have hupper : Ztor ≤ q ^ 3 * cubeZ β h r + (rem : ℝ) * Real.log (2 * Real.cosh (h / 2)) := by
    rw [← hZdec]
    set At := (-β) • torHam l + h • magMat
    set Zt := (NormedSpace.exp At).trace
    set ρ := Zt⁻¹ • NormedSpace.exp At
    have hρ_h : ρ.IsHermitian := isHerm_smul Zt⁻¹ (by rw [← matFun_exp At hAtor_h]; exact matFun_isHerm _ hAtor_h _)
    have hρ_nn := gibbs_state_eig_nn At hAtor_h
    have hρ_tr : ρ.trace = 1 := by
      rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ (exp_neg_inv_trace_pos hAtor_h).ne']
    have hgv := gibbs_var ρ hρ_h hρ_nn hρ_tr ((-β) • Hdec + h • magMat) hAdec_h
    have heq := gibbs_state_eq At hAtor_h
    have hdiff_nn : 0 ≤ (ρ * (torHam l - Hdec)).trace := by
      rw [hHdiff, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum, Matrix.trace_sum]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun e _ =>
        sum_swap_psd e.1 (tip e) ρ hρ_h hρ_nn)
    have hdiff_eq : (ρ * ((-β) • Hdec + h • magMat)).trace - (ρ * At).trace =
        β * (ρ * (torHam l - Hdec)).trace := by
      rw [← Matrix.trace_sub, ← mul_sub,
        show (-β) • Hdec + h • magMat - At = β • (torHam l - Hdec) by dsimp only [At]; module,
        Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    linarith [mul_nonneg hβ hdiff_nn]
  have hlower : q ^ 3 * cubeZ β h r + (rem : ℝ) * Real.log (2 * Real.cosh (h / 2)) - β * (bdry : ℝ) ≤ Ztor := by
    rw [← hZdec]
    set Ad := (-β) • Hdec + h • magMat
    set Zd := (NormedSpace.exp Ad).trace
    set ρ := Zd⁻¹ • NormedSpace.exp Ad
    have hρ_h : ρ.IsHermitian := isHerm_smul Zd⁻¹ (by rw [← matFun_exp Ad hAdec_h]; exact matFun_isHerm _ hAdec_h _)
    have hρ_nn := gibbs_state_eig_nn Ad hAdec_h
    have hρ_tr : ρ.trace = 1 := by
      rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ (exp_neg_inv_trace_pos hAdec_h).ne']
    have hgv := gibbs_var ρ hρ_h hρ_nn hρ_tr ((-β) • torHam l + h • magMat) hAtor_h
    have heq := gibbs_state_eq Ad hAdec_h
    have hdiff_le : (ρ * (torHam l - Hdec)).trace ≤ (bdry : ℝ) := by
      rw [hHdiff, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum, Matrix.trace_sum]
      calc (1 / 2 : ℝ) * ∑ e ∈ Ebdry, (ρ * (1 - permMat (edgeSwap e))).trace
          ≤ (1 / 2 : ℝ) * ∑ _e ∈ Ebdry, (2 : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_) (by norm_num)
            set Q := (1 : Matrix (Tor l → Bool) (Tor l → Bool) ℝ) + permMat (edgeSwap e)
            have hQT : Qᵀ = Q := by simp [Q, permMat_transpose, edgeSwap]
            have hQ2 : Q * Q = (2 : ℝ) • Q := by
              simp only [Q, add_mul, mul_add, one_mul, mul_one, permMat_mul, edgeSwap,
                Equiv.swap_mul_self, permMat_one]; module
            have hQ_nn : 0 ≤ (ρ * Q).trace := by
              rw [show Q = (1 / 2 : ℝ) • (Q * Q) by rw [hQ2, smul_smul]; norm_num,
                Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
              exact mul_nonneg (by norm_num) (trace_mul_self_psd_nonneg ρ Q hρ_h hρ_nn hQT)
            rw [mul_sub, mul_one, Matrix.trace_sub, hρ_tr]
            rw [mul_add, mul_one, Matrix.trace_add, hρ_tr] at hQ_nn
            linarith
        _ = (Ebdry.card : ℝ) := by simp; ring
        _ ≤ (bdry : ℝ) := by exact_mod_cast hEbdry_card
    have hdiff_eq : (ρ * ((-β) • torHam l + h • magMat)).trace - (ρ * Ad).trace =
        -β * (ρ * (torHam l - Hdec)).trace := by
      rw [← Matrix.trace_sub, ← mul_sub,
        show (-β) • torHam l + h • magMat - Ad = (-β) • (torHam l - Hdec) by dsimp only [Ad]; module,
        Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left hdiff_le hβ]
  exact ⟨hlower, hupper, hrem_bd, hbdry_bd⟩

lemma cubeZ_tendsto_pressure {β m : ℝ} (hβ : 0 < β) (hm : mag β m) (h : ℝ) :
    let P := hm.choose
    ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℕ, ∀ r ≥ r₀, |cubeZ β h r / (r + 1 : ℝ) ^ 3 - P h| < ε := by
  intro P ε hε
  have hP := hm.choose_spec.1 h
  refine ⟨Nat.ceil (3 * β / ε) + 1, fun r hr => ?_⟩
  have hrbd : 3 * β / (r + 1 : ℝ) < ε := by
    have h1 : 3 * β / ε < (r + 1 : ℝ) := by
      have := Nat.le_ceil (3 * β / ε)
      have : (Nat.ceil (3 * β / ε) : ℝ) + 1 ≤ r := by exact_mod_cast hr
      linarith
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at h1; linarith
  set qfn : ℕ → ℝ := fun l => (((l + 3) / (r + 1) : ℕ) : ℝ) ^ 3 / (Vol l : ℝ)
  set rfn : ℕ → ℝ := fun l => ((Vol l - ((l + 3) / (r + 1)) ^ 3 * (r + 1) ^ 3 : ℕ) : ℝ) / (Vol l : ℝ)
  have hrfn_tend : Tendsto rfn atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun l : ℕ => 3 * (r : ℝ) / (l + 3 : ℝ)) atTop (nhds 0) by
        simpa [Function.comp_def, Nat.cast_add] using
          (tendsto_const_div_atTop_nhds_zero_nat (3 * (r : ℝ))).comp (tendsto_add_atTop_nat 3))
      (Eventually.of_forall fun l => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (eventually_atTop.mpr ⟨r, fun l hl => by
        obtain ⟨_, _, hrem, _⟩ := free_cube_bounds (l := l) (r := r) (by omega) hβ.le h
        calc rfn l ≤ (3 * (r : ℝ) * (l + 3 : ℝ) ^ 2) / (l + 3 : ℝ) ^ 3 := by
              dsimp only [rfn]; unfold Vol; push_cast
              exact div_le_div_of_nonneg_right hrem (by positivity)
          _ = 3 * (r : ℝ) / (l + 3 : ℝ) := by field_simp⟩)
  have hqfn_tend : Tendsto qfn atTop (nhds (1 / (r + 1 : ℝ) ^ 3)) := by
    have : ∀ l ≥ r, qfn l = (1 - rfn l) / (r + 1 : ℝ) ^ 3 := fun l _ => by
      have hle : ((l + 3) / (r + 1)) ^ 3 * (r + 1) ^ 3 ≤ Vol l := by
        unfold Vol; rw [← mul_pow]; exact Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) 3
      dsimp only [qfn, rfn]
      rw [Nat.cast_sub hle]; push_cast
      have hv : (Vol l : ℝ) ≠ 0 := by exact_mod_cast (vol_pos l).ne'
      have hr1 : (r + 1 : ℝ) ^ 3 ≠ 0 := by positivity
      field_simp; ring
    have ht : Tendsto (fun l => (1 - rfn l) / (r + 1 : ℝ) ^ 3) atTop (nhds ((1 - 0) / (r + 1 : ℝ) ^ 3)) :=
      (tendsto_const_nhds.sub hrfn_tend).div_const _
    rw [sub_zero] at ht
    exact ht.congr' (eventually_atTop.mpr ⟨r, fun l hl => (this l hl).symm⟩)
  have hpress_eq : ∀ l : ℕ, press β h l =
      Real.log (NormedSpace.exp ((-β) • torHam l + h • magMat)).trace / (Vol l : ℝ) := fun l => by
    have htr := trace_exp_tor (l := l) β h
    rw [torHam, htr, Real.log_mul (Real.exp_pos _).ne' (tot_wt_pos hβ.le h).ne', Real.log_exp, add_div]
    unfold press
    have hv : (Vol l : ℝ) ≠ 0 := by exact_mod_cast (vol_pos l).ne'
    have : -3 * (Vol l : ℝ) * β / 2 / (Vol l : ℝ) = -(3 * β / 2) := by field_simp
    linarith
  have hP_le : P h ≤ cubeZ β h r / (r + 1 : ℝ) ^ 3 := by
    have hR := (hqfn_tend.mul_const (cubeZ β h r)).add
      (hrfn_tend.mul_const (Real.log (2 * Real.cosh (h / 2))))
    simp only [one_div, zero_mul, add_zero] at hR
    have hle := le_of_tendsto_of_tendsto hP hR (eventually_atTop.mpr ⟨r, fun l hl => by
      obtain ⟨_, hup, _, _⟩ := free_cube_bounds (l := l) (r := r) (by omega) hβ.le h
      rw [hpress_eq l]
      have hv : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
      have hdiv := div_le_div_of_nonneg_right hup hv.le
      rw [add_div] at hdiv
      simpa [qfn, rfn, mul_div_right_comm] using hdiv⟩)
    simpa [div_eq_mul_inv, mul_comm] using hle
  have hP_ge : cubeZ β h r / (r + 1 : ℝ) ^ 3 - 3 * β / (r + 1 : ℝ) ≤ P h := by
    have hbfn_tend : Tendsto (fun l : ℕ =>
        (9 * (r : ℝ) * (l + 3 : ℝ) ^ 2 + 3 * (l + 3 : ℝ) ^ 3 / (r + 1 : ℝ)) / (Vol l : ℝ))
        atTop (nhds (3 / (r + 1 : ℝ))) := by
      have heq : ∀ l : ℕ, (9 * (r : ℝ) * (l + 3 : ℝ) ^ 2 + 3 * (l + 3 : ℝ) ^ 3 / (r + 1 : ℝ)) / (Vol l : ℝ) =
          9 * (r : ℝ) / (l + 3 : ℝ) + 3 / (r + 1 : ℝ) := fun l => by
        unfold Vol; push_cast
        have : (l + 3 : ℝ) ≠ 0 := by positivity
        have : (r + 1 : ℝ) ≠ 0 := by positivity
        field_simp
      simp_rw [heq]
      have h0 : Tendsto (fun l : ℕ => 9 * (r : ℝ) / (l + 3 : ℝ)) atTop (nhds 0) := by
        simpa [Function.comp_def, Nat.cast_add] using
          (tendsto_const_div_atTop_nhds_zero_nat (9 * (r : ℝ))).comp (tendsto_add_atTop_nat 3)
      simpa using h0.add tendsto_const_nhds
    have hL := ((hqfn_tend.mul_const (cubeZ β h r)).add
      (hrfn_tend.mul_const (Real.log (2 * Real.cosh (h / 2))))).sub (hbfn_tend.const_mul β)
    have hge := le_of_tendsto_of_tendsto hL hP (eventually_atTop.mpr ⟨r, fun l hl => by
      obtain ⟨hlo, _, _, hbdry⟩ := free_cube_bounds (l := l) (r := r) (by omega) hβ.le h
      rw [hpress_eq l]
      have hv : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
      have hlo' : (((l + 3) / (r + 1) : ℕ) : ℝ) ^ 3 * cubeZ β h r +
          ((Vol l - ((l + 3) / (r + 1)) ^ 3 * (r + 1) ^ 3 : ℕ) : ℝ) * Real.log (2 * Real.cosh (h / 2)) -
          β * (9 * (r : ℝ) * (l + 3 : ℝ) ^ 2 + 3 * (l + 3 : ℝ) ^ 3 / (r + 1 : ℝ)) ≤
          Real.log (NormedSpace.exp ((-β) • torHam l + h • magMat)).trace := by
        linarith [mul_le_mul_of_nonneg_left hbdry hβ.le]
      have hdiv := div_le_div_of_nonneg_right hlo' hv.le
      rw [sub_div, add_div] at hdiv
      have hrw1 : (((l + 3) / (r + 1) : ℕ) : ℝ) ^ 3 * cubeZ β h r / (Vol l : ℝ) =
          qfn l * cubeZ β h r := by dsimp only [qfn]; ring
      have hrw2 : ((Vol l - ((l + 3) / (r + 1)) ^ 3 * (r + 1) ^ 3 : ℕ) : ℝ) *
          Real.log (2 * Real.cosh (h / 2)) / (Vol l : ℝ) =
          rfn l * Real.log (2 * Real.cosh (h / 2)) := by dsimp only [rfn]; ring
      have hrw3 : β * (9 * (r : ℝ) * (l + 3 : ℝ) ^ 2 + 3 * (l + 3 : ℝ) ^ 3 / (r + 1 : ℝ)) / (Vol l : ℝ) =
          β * ((9 * (r : ℝ) * (l + 3 : ℝ) ^ 2 + 3 * (l + 3 : ℝ) ^ 3 / (r + 1 : ℝ)) / (Vol l : ℝ)) := by ring
      rw [hrw1, hrw2, hrw3] at hdiv
      exact hdiv⟩)
    simp only [one_div, zero_mul, add_zero] at hge
    have hc1 : ((r + 1 : ℝ) ^ 3)⁻¹ * cubeZ β h r = cubeZ β h r / (r + 1 : ℝ) ^ 3 := by
      rw [div_eq_mul_inv, mul_comm]
    have hc2 : β * (3 / (r + 1 : ℝ)) = 3 * β / (r + 1 : ℝ) := by ring
    linarith
  rw [abs_lt]; constructor <;> linarith

/- Exact cycle-collision variance identity and spin L^2 triangle inequality. -/
lemma trace_Lsq_eq_sum_same (l : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    (torState l β * Lsq (Tor l)).trace =
    (3 / 4 : ℝ) * av l β 0 (fun σ => ∑ x : Tor l, ∑ y : Tor l, if same σ x y then (1 : ℝ) else 0) := by
  rw [torState_eq_sum_prob l hβ, Finset.sum_mul, Matrix.trace_sum, av_eq_sum_prob, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Lsq_trace_permMat]
  unfold prob
  rw [wt_zero_eq_pow]
  have hlen : ∑ x : Tor l, (len σ x : ℝ) =
      ∑ x : Tor l, ∑ y : Tor l, if same σ x y then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have : (univ.filter fun y : Tor l => same σ x y) = cycSet σ x := by
      ext y; simp [mem_cycSet, same_iff_sameCycle]
    rw [Finset.sum_boole, this, card_cycSet, len_eq_minimalPeriod]
  have hcard : ∑ x : Tor l, ((cycSet σ x).card : ℝ) = ∑ x : Tor l, (len σ x : ℝ) :=
    Finset.sum_congr rfl fun x _ => by rw [card_cycSet, len_eq_minimalPeriod]
  rw [hcard, hlen]; ring

lemma cubeState_trace_Lsq_eq_sum_same {l r : ℕ} (hr : r ≤ l + 2) {β : ℝ} (hβ : 0 ≤ β) (z : Tor l) :
    (cubeState l r hr β z * Lsq (Cube r)).trace =
    (3 / 4 : ℝ) * av l β 0 (fun σ =>
      ∑ x : Cube r, ∑ y : Cube r, if same σ (boxEmbed l r z x) (boxEmbed l r z y) then (1 : ℝ) else 0) := by
  have hptr_swap : ∀ a b : Cube r,
      (cubeState l r hr β z * permMat (Equiv.swap a b)).trace =
      (torState l β * permMat (Equiv.swap (boxEmbed l r z a) (boxEmbed l r z b))).trace := by
    intro a b
    let S := boxSet l r z
    set a' : S := boxEquiv hr z a
    set b' : S := boxEquiv hr z b
    have hL : (cubeState l r hr β z * permMat (Equiv.swap a b)).trace =
        (ptr S (torState l β) * permMat (Equiv.swap a' b')).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, cubeState]
      rw [← (boxConfEquiv hr z).symm.sum_comp]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← (boxConfEquiv hr z).symm.sum_comp]
      refine Finset.sum_congr rfl fun v _ => ?_
      congr 1; simp only [permMat]
      have hiff : v ∘ Equiv.swap a b = u ↔
          (boxConfEquiv hr z).symm v ∘ Equiv.swap a' b' = (boxConfEquiv hr z).symm u := by
        constructor
        · intro h0; funext y; have := congrFun h0 ((boxEquiv hr z).symm y)
          by_cases h1 : y = a'
          · subst h1; simpa [boxConfEquiv, a', b'] using this
          · by_cases h2 : y = b'
            · subst h2; simpa [boxConfEquiv, a', b'] using this
            · have h1' : (boxEquiv hr z).symm y ≠ a := fun h' => h1 ((boxEquiv hr z).symm_apply_eq.mp h')
              have h2' : (boxEquiv hr z).symm y ≠ b := fun h' => h2 ((boxEquiv hr z).symm_apply_eq.mp h')
              simpa [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2', boxConfEquiv] using this
        · intro h0; funext x; have := congrFun h0 (boxEquiv hr z x)
          by_cases h1 : x = a
          · subst h1; simpa [boxConfEquiv, a', b'] using this
          · by_cases h2 : x = b
            · subst h2; simpa [boxConfEquiv, a', b'] using this
            · have h1' : boxEquiv hr z x ≠ a' := fun h' => h1 ((boxEquiv hr z).injective h')
              have h2' : boxEquiv hr z x ≠ b' := fun h' => h2 ((boxEquiv hr z).injective h')
              simpa [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2', boxConfEquiv] using this
      exact if_congr hiff rfl rfl
    rw [hL]
    let e := splitConfEquiv S
    have he_fst : ∀ (u : S → Bool) (r0 : {x : Tor l // x ∉ S} → Bool), (fun x : S => e.symm (u, r0) x.1) = u :=
      fun u r0 => funext fun ⟨x, hx⟩ => by simp [e, splitConfEquiv, hx]
    have he_snd : ∀ (u : S → Bool) (r0 : {x : Tor l // x ∉ S} → Bool), (fun x : {x : Tor l // x ∉ S} => e.symm (u, r0) x.1) = r0 :=
      fun u r0 => funext fun ⟨x, hx⟩ => by simp [e, splitConfEquiv, hx]
    have he_fst' : ∀ (u : S → Bool) (r0 : {x : Tor l // x ∉ S} → Bool),
        (fun x : S => if hx : x.1 ∈ S then u ⟨x.1, hx⟩ else r0 ⟨x.1, hx⟩) = u :=
      fun u r0 => funext fun ⟨x, hx⟩ => by simp [hx]
    have he_snd' : ∀ (u : S → Bool) (r0 : {x : Tor l // x ∉ S} → Bool),
        (fun x : {x : Tor l // x ∉ S} => if hx : x.1 ∈ S then u ⟨x.1, hx⟩ else r0 ⟨x.1, hx⟩) = r0 :=
      fun u r0 => funext fun ⟨x, hx⟩ => by simp [hx]
    have hsw : permMat (Equiv.swap a'.1 b'.1) = matKron S (permMat (Equiv.swap a' b')) 1 :=
      swap_left_matKron S a' b'
    change (ptr S (torState l β) * permMat (Equiv.swap a' b')).trace =
      (torState l β * permMat (Equiv.swap a'.1 b'.1)).trace
    rw [hsw]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ptr, matKron, Matrix.one_apply]
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r0 _ => ?_
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_eq_single r0]
    · simp only [he_fst, he_snd, ite_true, mul_one]; rfl
    · intro r' _ hne
      rw [he_snd u r0, he_snd v r', ite_eq_right hne, mul_zero, mul_zero]
    · intro hn; exact (hn (mem_univ r0)).elim
  rw [Lsq_eq_casimir, mul_add, mul_smul_comm, mul_smul_comm, Finset.mul_sum,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_sum,
    smul_eq_mul, smul_eq_mul, mul_one, cubeState_trace hr hβ z, mul_one, card_cube]
  simp_rw [Finset.mul_sum, Matrix.trace_sum, hptr_swap]
  rw [torState_eq_sum_prob l hβ, av_eq_sum_prob, Finset.mul_sum]
  have hrew : ∑ x : Cube r, ∑ y : Cube r,
      ((∑ σ : Perm (Tor l), (ww l β σ / tot l β (wt 0)) • permMat σ) *
        permMat (Equiv.swap (boxEmbed l r z x) (boxEmbed l r z y))).trace =
      ∑ σ : Perm (Tor l), (ww l β σ / tot l β (wt 0)) *
        ∑ x : Cube r, ∑ y : Cube r,
          (permMat (Equiv.swap (boxEmbed l r z x) (boxEmbed l r z y)) * permMat σ).trace := by
    simp_rw [Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have htrc : ∀ (x y : Cube r) (σ : Perm (Tor l)),
        (permMat σ * permMat (Equiv.swap (boxEmbed l r z x) (boxEmbed l r z y))).trace =
        (permMat (Equiv.swap (boxEmbed l r z x) (boxEmbed l r z y)) * permMat σ).trace :=
      fun _ _ _ => Matrix.trace_mul_comm _ _
    simp_rw [htrc]
    trans ∑ x : Cube r, ∑ σ : Perm (Tor l), ∑ y : Cube r,
        (ww l β σ / tot l β (wt 0)) *
          (permMat (Equiv.swap (boxEmbed l r z x) (boxEmbed l r z y)) * permMat σ).trace
    · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
  have hpull : ∑ x : Cube r, (1 / 2 : ℝ) * ∑ y : Cube r,
      ((∑ σ : Perm (Tor l), (ww l β σ / tot l β (wt 0)) • permMat σ) *
        permMat (Equiv.swap (boxEmbed l r z x) (boxEmbed l r z y))).trace =
      (1 / 2 : ℝ) * ∑ σ : Perm (Tor l), (ww l β σ / tot l β (wt 0)) *
        ∑ x : Cube r, ∑ y : Cube r,
          (permMat (Equiv.swap (boxEmbed l r z x) (boxEmbed l r z y)) * permMat σ).trace := by
    rw [← Finset.mul_sum, hrew]
  rw [hpull]
  have hprob_sum : ∑ σ : Perm (Tor l), prob l β σ = 1 := prob_sum_one hβ
  have h1_rew : (2 * (((r + 1 : ℕ) ^ 3 : ℕ) : ℝ) - (((r + 1 : ℕ) ^ 3 : ℕ) : ℝ) ^ 2) / 4 =
      ∑ σ : Perm (Tor l), prob l β σ *
        ((2 * (((r + 1 : ℕ) ^ 3 : ℕ) : ℝ) - (((r + 1 : ℕ) ^ 3 : ℕ) : ℝ) ^ 2) / 4) := by
    rw [← Finset.sum_mul, hprob_sum, one_mul]
  rw [h1_rew, show (1 / 2 : ℝ) * ∑ σ : Perm (Tor l), (ww l β σ / tot l β (wt 0)) *
      ∑ x : Cube r, ∑ y : Cube r,
        (permMat (Equiv.swap (boxEmbed l r z x) (boxEmbed l r z y)) * permMat σ).trace =
      ∑ σ : Perm (Tor l), (ww l β σ / tot l β (wt 0)) *
        ((1 / 2 : ℝ) * ∑ x : Cube r, ∑ y : Cube r,
          (permMat (Equiv.swap (boxEmbed l r z x) (boxEmbed l r z y)) * permMat σ).trace) by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hinner : ∑ x : Cube r, ∑ y : Cube r,
      (permMat (Equiv.swap (boxEmbed l r z x) (boxEmbed l r z y)) * permMat σ).trace =
      (2 : ℝ) ^ numCyc σ *
        (((r + 1 : ℕ) ^ 3 : ℝ) ^ 2 / 2 - ((r + 1 : ℕ) ^ 3 : ℝ) +
         (3 / 2 : ℝ) * (∑ x : Cube r, ∑ y : Cube r,
           if same σ (boxEmbed l r z x) (boxEmbed l r z y) then (1 : ℝ) else 0)) := by
    have hpt : ∀ x y : Cube r,
        (permMat (Equiv.swap (boxEmbed l r z x) (boxEmbed l r z y)) * permMat σ).trace =
        (2 : ℝ) ^ numCyc σ *
          (if x = y then 1 else if same σ (boxEmbed l r z x) (boxEmbed l r z y) then 2 else 1 / 2) := by
      intro x y
      rw [Matrix.trace_mul_comm, trace_permMat_swap_mul σ (boxEmbed l r z x) (boxEmbed l r z y)]
      simp only [(boxEmbed_injective hr z).eq_iff, same_iff_sameCycle]
    simp_rw [hpt, ← Finset.mul_sum]
    congr 1
    have hterm : ∀ x y : Cube r,
        (if x = y then (1 : ℝ) else if same σ (boxEmbed l r z x) (boxEmbed l r z y) then 2 else 1 / 2) =
        (1 / 2 : ℝ) + (3 / 2 : ℝ) * (if same σ (boxEmbed l r z x) (boxEmbed l r z y) then (1 : ℝ) else 0) -
        (if x = y then (1 : ℝ) else 0) := by
      intro x y; by_cases h : x = y
      · subst h; simp [same_iff_sameCycle, SameCycle.rfl]; norm_num
      · by_cases hs : same σ (boxEmbed l r z x) (boxEmbed l r z y) <;> simp [h, hs] <;> norm_num
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [card_cube]; ring
  rw [hinner]; unfold prob; rw [wt_zero_eq_pow]; push_cast; ring

lemma cycle_var_eq_Lsq_diff {l r : ℕ} (hr : r ≤ l + 2) {β : ℝ} (hβ : 0 ≤ β) :
    let B := boxSet l r 0
    av l β 0 (fun σ => ∑ C ∈ univ.image (cycSet σ),
      (((C ∩ B).card : ℝ) / (B.card : ℝ) - (C.card : ℝ) / (Vol l : ℝ)) ^ 2) =
    (1 / 3 : ℝ) * ((4 / (r + 1 : ℝ) ^ 6) * (cubeState l r hr β 0 * Lsq (Cube r)).trace -
      (4 / (Vol l : ℝ) ^ 2) * (torState l β * Lsq (Tor l)).trace) := by
  intro B
  have hBcard : (B.card : ℝ) = (r + 1 : ℝ) ^ 3 := by
    have := card_boxSet hr (0 : Tor l); exact_mod_cast this
  have hBpos : (0 : ℝ) < B.card := by rw [hBcard]; positivity
  have hVpos : (0 : ℝ) < Vol l := by exact_mod_cast vol_pos l
  have hsum_cyc : ∀ σ : Perm (Tor l),
      ∑ C ∈ univ.image (cycSet σ),
        (((C ∩ B).card : ℝ) / (B.card : ℝ) - (C.card : ℝ) / (Vol l : ℝ)) ^ 2 =
      (∑ x ∈ B, ∑ y ∈ B, if same σ x y then (1 : ℝ) else 0) / (B.card : ℝ) ^ 2 -
      2 * (∑ x ∈ B, ∑ y : Tor l, if same σ x y then (1 : ℝ) else 0) / ((B.card : ℝ) * (Vol l : ℝ)) +
      (∑ x : Tor l, ∑ y : Tor l, if same σ x y then (1 : ℝ) else 0) / (Vol l : ℝ) ^ 2 := by
    intro σ
    have hpair : ∀ (S T : Finset (Tor l)),
        ∑ C ∈ univ.image (cycSet σ), ((C ∩ S).card : ℝ) * ((C ∩ T).card : ℝ) =
        ∑ x ∈ S, ∑ y ∈ T, if same σ x y then (1 : ℝ) else 0 := fun S T => by
      have h1 : ∀ C : Finset (Tor l), ((C ∩ S).card : ℝ) * ((C ∩ T).card : ℝ) =
          ∑ x ∈ S, ∑ y ∈ T, if x ∈ C ∧ y ∈ C then (1 : ℝ) else 0 := fun C => by
        rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_sum,
          Finset.sum_mul]
        have hs : ∀ U : Finset (Tor l), C ∩ U = U.filter (· ∈ C) := fun U => by
          ext x; simp [and_comm]
        rw [hs S, hs T, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ C
        · simp only [hx, ite_true, true_and, Nat.cast_one, one_mul, Finset.sum_filter]
        · simp [hx]
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hs : same σ x y
      · rw [ite_eq_left hs]
        rw [Finset.sum_eq_single (cycSet σ x)]
        · have hx : x ∈ cycSet σ x := (mem_cycSet σ x x).mpr SameCycle.rfl
          have hy : y ∈ cycSet σ x := (mem_cycSet σ x y).mpr ((same_iff_sameCycle σ x y).mp hs)
          simp [hx, hy]
        · intro C hC hne; rw [ite_eq_right]; rintro ⟨hxC, _⟩
          apply hne; obtain ⟨z, _, rfl⟩ := mem_image.mp hC
          exact cycSet_eq_of_sameCycle ((mem_cycSet σ z x).mp hxC)
        · intro hn; exact (hn (mem_image_of_mem _ (mem_univ x))).elim
      · rw [ite_eq_right hs]
        refine Finset.sum_eq_zero fun C hC => ?_
        rw [ite_eq_right]; rintro ⟨hxC, hyC⟩
        obtain ⟨z, _, rfl⟩ := mem_image.mp hC
        exact hs ((same_iff_sameCycle σ x y).mpr
          (((mem_cycSet σ z x).mp hxC).symm.trans ((mem_cycSet σ z y).mp hyC)))
    have hsq : ∀ C ∈ univ.image (cycSet σ),
        (((C ∩ B).card : ℝ) / (B.card : ℝ) - (C.card : ℝ) / (Vol l : ℝ)) ^ 2 =
        ((C ∩ B).card : ℝ) * ((C ∩ B).card : ℝ) / (B.card : ℝ) ^ 2 -
        2 * (((C ∩ B).card : ℝ) * ((C ∩ univ).card : ℝ)) / ((B.card : ℝ) * (Vol l : ℝ)) +
        ((C ∩ univ).card : ℝ) * ((C ∩ univ).card : ℝ) / (Vol l : ℝ) ^ 2 := by
      intro C _; rw [Finset.inter_univ]; ring
    rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum,
      hpair B B, hpair B univ, hpair univ univ]
  have hcross : av l β 0 (fun σ => ∑ x ∈ B, ∑ y : Tor l, if same σ x y then (1 : ℝ) else 0) =
      ((B.card : ℝ) / (Vol l : ℝ)) *
      av l β 0 (fun σ => ∑ x : Tor l, ∑ y : Tor l, if same σ x y then (1 : ℝ) else 0) := by
    have htrans_same : ∀ x : Tor l,
        av l β 0 (fun σ => ∑ y : Tor l, if same σ x y then (1 : ℝ) else 0) =
        av l β 0 (fun σ => ∑ y : Tor l, if same σ 0 y then (1 : ℝ) else 0) := by
      intro x
      have hww_shift : ∀ σ : Perm (Tor l),
          ww l β (torShift l x * σ * (torShift l x)⁻¹) = ww l β σ := by
        intro σ
        unfold ww tot
        refine tsum_congr fun n => congrArg _ ?_
        let shiftE : (Fin n → Edge l) ≃ (Fin n → Edge l) :=
          Equiv.arrowCongr (Equiv.refl (Fin n)) (Equiv.prodCongr (Equiv.addLeft x) (Equiv.refl (Fin 3)))
        rw [← shiftE.sum_comp]
        refine Finset.sum_congr rfl fun e _ => ?_
        have hnet : ∀ {m : ℕ} (f : Fin m → Edge l),
            net (fun i => (x + (f i).1, (f i).2)) = torShift l x * net f * (torShift l x)⁻¹ := by
          intro m; induction m with
          | zero => intro f; simp [net]
          | succ m ihm =>
            intro f
            have hf : f = Fin.snoc (Fin.init f) (f (Fin.last m)) := (Fin.snoc_init_self f).symm
            have hfs : (fun i : Fin (m + 1) => (x + (f i).1, (f i).2)) =
                Fin.snoc (fun i : Fin m => (x + (Fin.init f i).1, (Fin.init f i).2))
                  (x + (f (Fin.last m)).1, (f (Fin.last m)).2) := by
              funext i; refine Fin.lastCases ?_ ?_ i
              · simp
              · intro j; simp [Fin.init]
            have hsw : edgeSwap (x + (f (Fin.last m)).1, (f (Fin.last m)).2) =
                torShift l x * edgeSwap (f (Fin.last m)) * (torShift l x)⁻¹ := by
              apply Equiv.ext; intro z
              simp only [Perm.mul_apply, torShift, Equiv.coe_addLeft, edgeSwap]
              have htip : x + tip (f (Fin.last m)) =
                  tip (x + (f (Fin.last m)).1, (f (Fin.last m)).2) := by
                funext i; simp only [tip, Pi.add_apply]; by_cases hi : i = (f (Fin.last m)).2 <;> simp [hi]; ring
              by_cases h1 : z = x + (f (Fin.last m)).1
              · subst h1; simp [htip]
              · by_cases h2 : z = tip (x + (f (Fin.last m)).1, (f (Fin.last m)).2)
                · subst h2; rw [Equiv.swap_apply_right, ← htip]
                  change _ = x + (Equiv.swap (f (Fin.last m)).1 (tip (f (Fin.last m)))) (-x + (x + tip (f (Fin.last m))))
                  simp
                · have h1' : -x + z ≠ (f (Fin.last m)).1 := fun h => h1 (by rw [← h]; abel)
                  have h2' : -x + z ≠ tip (f (Fin.last m)) := fun h =>
                    h2 (by rw [← htip, ← h]; abel)
                  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
                  have hinv_z : (Equiv.addLeft x)⁻¹ z = -x + z := by simp
                  rw [hinv_z, Equiv.swap_apply_of_ne_of_ne h1' h2']; abel
            have hne_rhs : net f = edgeSwap (f (Fin.last m)) * net (Fin.init f) := by
              conv_lhs => rw [hf]
              rw [net_snoc]; rfl
            rw [hfs, net_snoc]
            change edgeSwap (x + (f (Fin.last m)).1, (f (Fin.last m)).2) *
                net (fun i => (x + (Fin.init f i).1, (Fin.init f i).2)) = _
            rw [hne_rhs, ihm (Fin.init f), hsw]; group
        have hcond : net (shiftE e) = torShift l x * σ * (torShift l x)⁻¹ ↔ net e = σ := by
          have h := hnet e
          change net (fun i => (x + (e i).1, (e i).2)) = _ ↔ _
          rw [h]
          constructor
          · intro h0
            have h1 := congrArg (fun p => (torShift l x)⁻¹ * p * torShift l x) h0
            change (torShift l x)⁻¹ * (torShift l x * net e * (torShift l x)⁻¹) * torShift l x =
              (torShift l x)⁻¹ * (torShift l x * σ * (torShift l x)⁻¹) * torShift l x at h1
            simpa [mul_assoc] using h1
          · intro h0; rw [h0]
        exact if_congr hcond rfl rfl
      let conj : Perm (Tor l) ≃ Perm (Tor l) :=
        { toFun := fun σ => torShift l x * σ * (torShift l x)⁻¹
          invFun := fun σ => (torShift l x)⁻¹ * σ * torShift l x
          left_inv := fun σ => by group
          right_inv := fun σ => by group }
      rw [av_eq_sum_prob, av_eq_sum_prob, ← conj.sum_comp]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hprob : prob l β (conj σ) = prob l β σ := by
        unfold prob
        have hnc : numCyc (conj σ) = numCyc σ := by
          have h := numCyc_conj (torShift l x) σ
          have heq : (torShift l x).permCongr σ = conj σ := by
            apply Equiv.ext; intro z; simp [conj, Perm.mul_apply]
          rw [heq] at h; exact h
        rw [show conj σ = torShift l x * σ * (torShift l x)⁻¹ from rfl,
          hww_shift σ, wt_zero_eq_pow, wt_zero_eq_pow,
          show torShift l x * σ * (torShift l x)⁻¹ = conj σ from rfl, hnc]
      rw [hprob]; congr 1
      rw [← Equiv.sum_comp (torShift l x : Tor l ≃ Tor l)]
      refine Finset.sum_congr rfl fun y _ => ?_
      have : same (conj σ) x (x + y) ↔ same σ 0 y := by
        simp only [same_iff_sameCycle]
        have h := sameCycle_conj (torShift l x) σ 0 y
        have heq : (torShift l x).permCongr σ = conj σ := by
          apply Equiv.ext; intro z; simp [conj, Perm.mul_apply]
        rw [heq] at h
        have hx0 : torShift l x 0 = x := by simp [torShift]
        have hxy : torShift l x y = x + y := by simp [torShift]
        rw [hx0, hxy] at h; exact h
      exact if_congr this rfl rfl
    have hsum_lin : ∀ (S : Finset (Tor l)),
        av l β 0 (fun σ => ∑ x ∈ S, ∑ y : Tor l, if same σ x y then (1 : ℝ) else 0) =
        ∑ x ∈ S, av l β 0 (fun σ => ∑ y : Tor l, if same σ x y then (1 : ℝ) else 0) := fun S => by
      simp_rw [av_eq_sum_prob, Finset.mul_sum]; exact Finset.sum_comm
    rw [hsum_lin B, hsum_lin univ]
    simp_rw [htrans_same, Finset.sum_const, nsmul_eq_mul, card_univ, card_tor]
    field_simp
  have hlin : av l β 0 (fun σ => ∑ C ∈ univ.image (cycSet σ),
        (((C ∩ B).card : ℝ) / (B.card : ℝ) - (C.card : ℝ) / (Vol l : ℝ)) ^ 2) =
      av l β 0 (fun σ => ∑ x ∈ B, ∑ y ∈ B, if same σ x y then (1 : ℝ) else 0) / (B.card : ℝ) ^ 2 -
      2 * av l β 0 (fun σ => ∑ x ∈ B, ∑ y : Tor l, if same σ x y then (1 : ℝ) else 0) /
        ((B.card : ℝ) * (Vol l : ℝ)) +
      av l β 0 (fun σ => ∑ x : Tor l, ∑ y : Tor l, if same σ x y then (1 : ℝ) else 0) /
        (Vol l : ℝ) ^ 2 := by
    rw [av_eq_sum_prob, av_eq_sum_prob, av_eq_sum_prob, av_eq_sum_prob]
    simp_rw [hsum_cyc, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have d1 : ∀ (f : Perm (Tor l) → ℝ) (c : ℝ),
        ∑ σ : Perm (Tor l), prob l β σ * (f σ / c) = (∑ σ, prob l β σ * f σ) / c := fun f c => by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun σ _ => by ring
    have d2 : ∀ (f : Perm (Tor l) → ℝ) (c : ℝ),
        ∑ σ : Perm (Tor l), prob l β σ * (2 * f σ / c) = 2 * (∑ σ, prob l β σ * f σ) / c := fun f c => by
      rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun σ _ => by ring
    rw [d1, d2, d1]
  rw [hlin, hcross]
  have hB_eq : av l β 0 (fun σ => ∑ x ∈ B, ∑ y ∈ B, if same σ x y then (1 : ℝ) else 0) =
      (4 / 3 : ℝ) * (cubeState l r hr β 0 * Lsq (Cube r)).trace := by
    rw [cubeState_trace_Lsq_eq_sum_same hr hβ 0]
    have : ∀ σ : Perm (Tor l),
        (∑ x ∈ B, ∑ y ∈ B, if same σ x y then (1 : ℝ) else 0) =
        ∑ x : Cube r, ∑ y : Cube r,
          if same σ (boxEmbed l r 0 x) (boxEmbed l r 0 y) then (1 : ℝ) else 0 := fun σ => by
      dsimp only [B, boxSet]
      rw [Finset.sum_image (fun x _ y _ h => boxEmbed_injective hr 0 h)]
      exact Finset.sum_congr rfl fun x _ =>
        Finset.sum_image (fun a _ b _ h => boxEmbed_injective hr 0 h)
    have hB_rew : av l β 0 (fun σ => ∑ x ∈ B, ∑ y ∈ B, if same σ x y then (1 : ℝ) else 0) =
        av l β 0 (fun σ => ∑ x : Cube r, ∑ y : Cube r,
          if same σ (boxEmbed l r 0 x) (boxEmbed l r 0 y) then (1 : ℝ) else 0) :=
      congrArg (av l β 0) (funext this)
    rw [hB_rew]; ring
  have hX_eq : av l β 0 (fun σ => ∑ x : Tor l, ∑ y : Tor l, if same σ x y then (1 : ℝ) else 0) =
      (4 / 3 : ℝ) * (torState l β * Lsq (Tor l)).trace := by
    rw [trace_Lsq_eq_sum_same l hβ]; ring
  rw [hB_eq, hX_eq, hBcard]
  have h1 : (r + 1 : ℝ) ^ 3 ≠ 0 := by positivity
  have h2 : (Vol l : ℝ) ≠ 0 := by positivity
  field_simp; ring

end Cubes2

end FerroODCM
end
