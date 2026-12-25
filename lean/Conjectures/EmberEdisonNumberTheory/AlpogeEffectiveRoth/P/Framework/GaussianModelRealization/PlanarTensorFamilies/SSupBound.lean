module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.AevalEqRange

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SumFiberwiseProdNeZeroIffTheory
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  (F : TensorValuation P)

theorem sSupBound_11 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X v → ℝ)
    (wt : ∀ v, Y v → ℝ) : (polynomialGNonneg F y).sSupInProof_2 S ws + (polynomialGNonneg F y).sSupInProof_2 T wt ≤
      (polynomialGNonneg F y).sSupInProof_2 (tensorKroneckerProduct S T) (fun v a => ws v a.1 + wt v a.2) := by
  refine aLeB_5
    (C := F.g y * ∑ v, (Fintype.card (X v) : ℝ) + F.g y * ∑ v, (Fintype.card (Y v) : ℝ)) fun n => ?_
  obtain ⟨σ, hσ, h1⟩ := (polynomialGNonneg F y).coeffDistinct (fun _ a => a) ws hS n
  obtain ⟨τ, hτ, h2⟩ := (polynomialGNonneg F y).coeffDistinct (fun _ a => a) wt hT n
  have h3 := (polynomialGNonneg F y).addLeSSup_2 (valueNeZero_9 hS hT) (fun v a => ws v a.1 + wt v a.2) (valueNeZero_9 hσ hτ)
    (fun v a => IteNeRightIffCondition a.1 (σ v) ∧ IteNeRightIffCondition a.2 (τ v)) (fun _ a i => (a.1 i, a.2 i))
    (fun z hz => by
      simp only [tensorKroneckerProduct, unfoldGt, tensorPower]
      rw [ite_eq_left fun v => (hz v).1, ite_eq_left fun v => (hz v).2, prod_mul_distrib])
    (fun z hz v => ⟨(valueNeZero_40 (left_ne_zero_of_mul hz)).1 v, (valueNeZero_40 (right_ne_zero_of_mul hz)).1 v⟩)
    (w := gNonneg ws σ + gNonneg wt τ) fun z hz => by
      rw [← sumIdentity_133 (left_ne_zero_of_mul hz), ← sumIdentity_133 (right_ne_zero_of_mul hz)]
      simp only [sum_add_distrib, le_refl]
  rw [polynomialGNonnegEqPolynomial, F.mul _ _ y hσ hτ] at h3
  simp only [polynomialGNonnegEqPolynomial, polynomialGNonnegIdentity] at h1 h2
  linarith

omit [DecidableEq V] [∀ v, Fintype (X v)] in
theorem powIdentity_32 (c : ℚ) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, X v → ℕ) :
    zMemRange (fun _ a => a) (c • T) n τ = c ^ n • zMemRange (fun _ a => a) T n τ := by
  funext z
  simp only [unfoldGt, tensorPower, Pi.smul_apply, smul_eq_mul, prod_mul_distrib, prod_const, card_fin, mul_ite, mul_zero]

theorem sSupBound_18 {c : ℚ} (hc : c ≠ 0) {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (y : V → P) (wt : ∀ v, X v → ℝ) :
    (polynomialGNonneg F y).sSupInProof_2 T wt ≤ (polynomialGNonneg F y).sSupInProof_2 (c • T) wt := by
  refine (polynomialGNonneg F y).sSupLeB hT wt fun n τ h => ?_
  have h1 := (polynomialGNonneg F y).addLeSSup (fun _ a => a) wt (c • T) n τ
    (by rw [powIdentity_32]; exact smul_ne_zero (pow_ne_zero n hc) h)
  rwa [powIdentity_32, polynomialGNonnegEqPolynomial, F.smul (pow_ne_zero n hc)] at h1

theorem polynomialNeCastRingHom {ι : Type} [Fintype ι] (A : ι → Polynomial ℚ) : ∃ (q : ℚ) (B : ι → Polynomial ℤ),
    q ≠ 0 ∧ ∀ i, (B i).map (Int.castRingHom ℚ) = Polynomial.C q * A i := by
  classical
  choose b hb hb' using fun i => IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (A i)
  refine ⟨∏ i, (b i : ℚ), fun i => Polynomial.C (∏ j ∈ univ.erase i, b j) *
    IsLocalization.integerNormalization (nonZeroDivisors ℤ) (A i), ?_, fun i => ?_⟩
  · exact prod_ne_zero_iff.2 fun i _ => Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero (hb i))
  · have h : (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (A i)).map (Int.castRingHom ℚ) =
        Polynomial.C (b i : ℚ) * A i := by
      rw [Polynomial.C_mul', Int.cast_smul_eq_zsmul]
      exact hb' i
    rw [Polynomial.map_mul, h, Polynomial.map_C, ← mul_assoc, ← Polynomial.C_mul, ← prod_erase_mul _ _ (mem_univ i)]
    simp

theorem sSupBound_5 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ)
    (h : PolynomialCoeffCondition A e S T) (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    (polynomialGNonneg F y).sSupInProof_2 S ws ≤ (polynomialGNonneg F y).sSupInProof_2 T wt := by
  obtain ⟨q, B, hq, hB⟩ := polynomialNeCastRingHom fun p : Σ v, X v × Y v => A p.1 p.2.1 p.2.2
  have hc : q ^ Fintype.card V ≠ 0 := pow_ne_zero _ hq
  refine (sSupBound_18 F hc h0 y ws).trans ((polynomialGNonneg F y).sSupBound_4 (A := fun v a b => B ⟨v, a, b⟩) (e := e)
    (fun x i hi => ?_) (smul_ne_zero hc h0) fun x z hz hB' => hw x z hz fun v hvImpl => hB' v ?_)
  · simp only [hB, prod_mul_distrib, prod_const, card_univ, mul_assoc, ← mul_sum, ← Polynomial.C_pow,
      Polynomial.coeff_C_mul, h x i hi, mul_ite, mul_zero, Pi.smul_apply, smul_eq_mul]
  · apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [hB, Polynomial.map_zero]
    simp [hvImpl]

section push
variable {V' : Type} [Fintype V'] [DecidableEq V'] (h : V → V') {T : (∀ v, X v) → ℚ}

omit [DecidableEq V] in
theorem pushEqSum_3 {n : ℕ} (f : V → Fin n → ℝ) : ∑ v', ∑ i, ∑ v with h v = v', f v i = ∑ v, ∑ i, f v i := by
  rw [sum_comm, sum_comm (s := (univ : Finset V))]
  exact sum_congr rfl fun i _ => sum_fiberwise univ h fun v => f v i

theorem sSupBound_13 (h0 : T ≠ 0) (y : V' → P) (wt : ∀ v, X v → ℝ) : (polynomialGNonneg F (y ∘ h)).sSupInProof_2 T wt ≤
    (polynomialGNonneg F y).sSupInProof_2 (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) := by
  refine (polynomialGNonneg F (y ∘ h)).sSupLeB h0 wt fun n τ hτ => ?_
  rw [polynomialGNonnegEqPolynomial, ← F.push' h, ← polynomialGNonnegEqPolynomial]
  refine (polynomialGNonneg F y).addLeSSup_2 (pushNeZero h0 h) _ (pushNeZero hτ h)
    (fun v' a => ∀ v, h v = v' → IteNeRightIffCondition (a v) (τ v)) (fun _ a i v => a v i) (fun z hz => ?_) (fun z hz => ?_)
    fun z hz => ?_
  · simp only [push, unfoldGt, tensorPower]
    rw [ite_eq_left fun v => hz (h v) v rfl]
  · rintro _ v rfl
    exact (valueNeZero_40 hz).1 v
  · rw [← sumIdentity_133 hz wt, ← pushEqSum_3 h]
    refine (sum_congr rfl fun v' _ => sum_congr rfl fun i _ => sum_congr rfl fun v hvImpl => ?_).le
    rw [(mem_filter.1 hvImpl).2]

theorem sSupBound_14 (h0 : T ≠ 0) (y : V' → P) (wt : ∀ v, X v → ℝ) :
    (polynomialGNonneg F y).sSupInProof_2 (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) ≤ (polynomialGNonneg F (y ∘ h)).sSupInProof_2 T wt := by
  refine (polynomialGNonneg F y).sSupLeB (pushNeZero h0 h) _ fun n τ hτ => ?_
  set c : V → ℝ := fun v => ∑ a : ∀ v, X v, wt v (a v) * τ (h v) a with hc
  have hres : IsRationalTensorRestriction (zMemRange (fun _ a => a) (push h T) n τ) (push h (aevalEqRange T wt n c)) := by
    refine prodBooleOneMul (fun v' a => IteNeRightIffCondition a (τ v')) (fun _ a v i => a i v) (fun z hz => ?_)
      fun z hz => (valueNeZero_40 hz).1
    simp only [push, unfoldGt, aevalEqRange, tensorPower]
    rw [ite_eq_left hz, ite_eq_left fun v => (hz (h v)).supportEqHeight fun a => wt v (a v)]
  have hCutEqMin : aevalEqRange T wt n c ≠ 0 := fun h1 => hres.lamNeZero hτ (by rw [h1]; rfl)
  have h1 := (polynomialGNonneg F (y ∘ h)).sumLeSSup h0 wt hCutEqMin
  have h2 := F.finrankBound hres y
  have h3 : gNonneg (fun v' (a : ∀ v, X v) => ∑ v with h v = v', wt v (a v)) τ = ∑ v, c v := by
    rw [gNonneg, ← sum_fiberwise univ h c]
    refine sum_congr rfl fun v' _ => ?_
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun v hvImpl => by simp only [hc, (mem_filter.1 hvImpl).2]
  rw [F.push'] at h2
  simp only [polynomialGNonnegEqPolynomial] at h1 ⊢
  linarith

end push
end ArithmeticProofFramework.FlatRealization.SumFiberwiseProdNeZeroIffTheory
