import New.Derivatives.Vacuum.GeneralThetaModel
import New.Derivatives.Vacuum.EtaleMatchedPoint
import New.Derivatives.Vacuum.SignedOrdinaryDoubling
import New.Derivatives.Vacuum.MarkedRosatiGerms
import New.Derivatives.Vacuum.SignedDivisionCommutator
import New.Derivatives.Vacuum.GlobalCMModelToTheta

/-!
# General-`k` Marked Tangent/Frame Descent and Host CM Model Comparison

Generalizes the marked tangent/frame comparison needed by `carbon-24`'s `GeneralThetaModel.lean`
from the rational case (`RelativeThetaUpperRat.lean`, `StandardDataProducts.lean`) to the chosen
general CM model over EVERY totally real number field `k`:

1. **Multivariate formal inverse function theorem over any commutative ring `R`
   (`New.MarkedFrame.exists_subst_inv_of_isUnit_det`):**
   inverts any centered power-series tuple `F : X → MvPowerSeries X R` with invertible Jacobian
   determinant (used over `valRingCp p` to prove `ERH.HostTheta.IsIntegralAt.smul` for every
   `c : 𝓞 P.F` and `p.Coprime N`).
2. **All-order coordinate descent from 1st-order marked tangent derivatives
   (`New.MarkedFrame.exists_descend_of_formalGroup_ode`):**
   given a complex exponential series `L : Y → MvPowerSeries X ℂ` satisfying a formal group law
   `G : Y → MvPowerSeries (Fin 2 × Y) K` over `K : IntermediateField ℚ ℂ`, proves that ALL Taylor
   coefficients of `L` lie in `K` as soon as the 1st-order tangent derivatives at `0` lie in `K`.
3. **All-order rigidified frame descent from cubical doubling & CM-Rosati comparison
   (`New.MarkedFrame.exists_descend_of_doubling_and_hessian`,
   `New.MarkedFrame.exists_descend_of_doubling_and_rosati`):**
   given `B(2 w) = B(w)^4 * Q(w)` with `Q ∈ K[[X]]`, proves ALL coefficients of `B` of degree
   `≠ 2` lie in `K`, and discharges degree `2` directly from a single algebraic CM-Rosati
   comparison `poincare B a 1 / poincare B 1 (-a) ∈ K[[Fin 2 × X]]` with `a i + a j ≠ 0`.
4. **Field 1 (`frame_one`) upgrade for `GeneralThetaModel.lean`
   (`ERH.VacuumDescent.CubicalFibreModel.exists_frame_one_of_signedCharts_firstOrderTangent`):**
   eliminates BOTH all-order hypotheses `(l, hl)` and `(B_K, hB_K)` from
   `GeneralThetaModel.exists_frame_one_of_signedCharts_etaleChart`, reducing Field 1(i) to the
   1st-order marked tangent derivatives at `0` and the degree-2 Hessian (or single CM-Rosati frame).
5. **Fields 2 & 4 (`ERH.HostTheta`, `IsIntegralAt`, `HasShiftAt`, `HasSplitUnitAt`) on a general host CM model:**
   - `ERH.HostTheta.hasSplitUnitAt_of_integral_addition_and_frame` (all primes, from integral frame in `T.Y`),
   - `ERH.HostTheta.hasSplitUnitAt_of_integral_cubical_and_deg2` (odd primes `p ≠ 2`, primitive-root
     induction from `T.IsIntegralAt.{unit, frame, add}` + 1st-order tangents + degree-2 `p`-integrality
     alone — **ZERO `hF`, ZERO `OrdinaryFrameChart`**!),
   - `ERH.HostTheta.hasSplitUnitAt_of_integral_cubical_and_poincare` (odd primes `p ≠ 2`, from
     `K = 2` doubling + integral Poincaré biextension via `exists_subst_inv_of_isUnit_det` — **ZERO `hF`
     AND ZERO `h_deg2`**!),
   - `ERH.HostTheta.hasShiftAt_of_integral_hostSections` (derives `T.HasShiftAt p S` directly from
     integral sections `s_L` on base changes of `M_F` to `Spec (𝓞 L)`, `K₀ ≤ L`, via the universal
     `valRingCp p`-integral formal point `I_p` of `M_F`),
   - `ERH.HostTheta.exists_ofIntegralCMModel{,_rosati}` (generalizes `RelativeThetaUpperRat.lean` from
     `k = ℚ` to arbitrary totally real `k`, supplying `T`, `K₀`-rational `(U₀, Y₀)`,
     `IsIntegralAt.{unit, frame, add, smul}`, `HasShiftAt` from integral base-changed sections, and
     odd-prime `HasSplitUnitAt` from degree-2 `p`-integrality).
6. **`ReducedThetaStructure`-free vacuum scalar & unified `ERH.ThetaModel` bridges (Section 4):**
   - `ERH.VacuumDescent.CubicalFibreModel.sectionScalarOfMarkedUniformisation` + `_spec` +
     `_primitive_and_torsion_readings` (via `SignedCharts.exists_unit_ratShift_of_markedUniformisation`,
     eliminating `ReducedThetaStructure` / `hpair`),
   - `ERH.ThetaModel.exists_ofHostThetaAndMarkedUniformisation`,
   - `ERH.ThetaModel.exists_ofIntegralCMHostModel_and_geometricSection`,
   - `ERH.ThetaModel.exists_ofIntegralCMHostModel_and_completed_models` &
     `ERH.ThetaModel.exists_ofIntegralCMHostModel_sections_and_completed_models` (wiring our integral
     CM host model + 1st-order tangent/Hessian descent + `ReducedThetaStructure`-free scalar directly
     into `GlobalCMModelToTheta.exists_markedPrincipalCMStage_of_completed_models`).

Next consumers: `New.Derivatives.Vacuum.GeneralThetaModel` (`carbon-24`),
`New.Derivatives.Vacuum.GlobalCMModelToTheta` (`carbon-27`).
-/

noncomputable section

namespace New.MarkedFrame

open MvPowerSeries Finset

/-! ### Section 1: Multivariate Formal Inverse Function Theorem, ODE Descent, & Doubling/Rosati Descent -/

section FormalInverse

variable {X R : Type} [Fintype X] [DecidableEq X] [CommRing R]

omit [Fintype X] [DecidableEq X] in
private lemma orderIdeal_pow_le {n k : ℕ} {f : MvPowerSeries X R}
    (hf : f ∈ orderIdeal X R n) : f ^ k ∈ orderIdeal X R (n * k) := by
  induction k with
  | zero =>
    rw [pow_zero, mul_zero]
    intro d hd
    omega
  | succ k ih =>
    rw [pow_succ, mul_add, mul_one]
    exact orderIdeal_mul_le (n * k) n (Ideal.mul_mem_mul ih hf)

omit [Fintype X] [DecidableEq X] in
private lemma mem_orderIdeal_one_iff {f : MvPowerSeries X R} :
    f ∈ orderIdeal X R 1 ↔ constantCoeff f = 0 := by
  constructor
  · intro hf
    rw [← coeff_zero_eq_constantCoeff]
    exact hf 0 (by simp)
  · intro h0 d hd
    have hd0 : d = 0 := (Finsupp.degree_eq_zero_iff d).1 (by omega)
    rw [hd0, coeff_zero_eq_constantCoeff]
    exact h0

omit [Fintype X] [DecidableEq X] in
private lemma finsuppProd_mem_orderIdeal_of_degree_ge {Y : Type} {A : Y → MvPowerSeries X R}
    (hA : ∀ i, A i ∈ orderIdeal X R 1) (d : Y →₀ ℕ) :
    (d.prod fun i k ↦ (A i) ^ k) ∈ orderIdeal X R d.degree := by
  induction d using Finsupp.induction with
  | zero =>
    simp only [Finsupp.prod_zero_index, map_zero]
    intro α hα; omega
  | single_add i k γ hi hk ih =>
    rw [Finsupp.prod_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [pow_add]),
      Finsupp.prod_single_index (by simp), map_add, Finsupp.degree_single]
    have h1 : (A i) ^ k ∈ orderIdeal X R k := by
      simpa [one_mul] using orderIdeal_pow_le (hA i) (k := k)
    exact orderIdeal_mul_le k γ.degree (Ideal.mul_mem_mul h1 ih)

omit [Fintype X] [DecidableEq X] in
private lemma pow_add_sub_pow_mem_orderIdeal {n : ℕ} (hn : 1 ≤ n)
    {a b : MvPowerSeries X R} (ha : a ∈ orderIdeal X R 1) (hb : b ∈ orderIdeal X R n) (k : ℕ) :
    (a + b) ^ k - a ^ k ∈ orderIdeal X R (n + k - 1) := by
  have hb1 : b ∈ orderIdeal X R 1 := orderIdeal_antitone hn hb
  have hab1 : a + b ∈ orderIdeal X R 1 := add_mem ha hb1
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have h_id : (a + b) ^ (k + 1) - a ^ (k + 1) =
        ((a + b) ^ k - a ^ k) * a + (a + b) ^ k * b := by ring
    rw [h_id]
    have h_term1 : ((a + b) ^ k - a ^ k) * a ∈ orderIdeal X R (n + (k + 1) - 1) := by
      cases k with
      | zero => simp
      | succ k' =>
        have h_ord : n + (k' + 1) - 1 + 1 = n + (k' + 1 + 1) - 1 := by omega
        rw [← h_ord]
        exact orderIdeal_mul_le _ 1 (Ideal.mul_mem_mul ih ha)
    have h_term2 : (a + b) ^ k * b ∈ orderIdeal X R (n + (k + 1) - 1) := by
      have h_pow : (a + b) ^ k ∈ orderIdeal X R k := by
        simpa [one_mul] using orderIdeal_pow_le hab1 (k := k)
      have h_ord : k + n = n + (k + 1) - 1 := by omega
      rw [← h_ord]
      exact orderIdeal_mul_le k n (Ideal.mul_mem_mul h_pow hb)
    exact add_mem h_term1 h_term2

omit [Fintype X] [DecidableEq X] in
private lemma finsuppProd_add_sub_mem_orderIdeal {n : ℕ} (hn : 1 ≤ n)
    {A B : X → MvPowerSeries X R}
    (hA : ∀ i, A i ∈ orderIdeal X R 1) (hB : ∀ i, B i ∈ orderIdeal X R n)
    (d : X →₀ ℕ) (hd : 2 ≤ d.degree) :
    (d.prod fun i k ↦ (A i + B i) ^ k) - (d.prod fun i k ↦ (A i) ^ k) ∈
      orderIdeal X R (n + 1) := by
  have hAB : ∀ i, A i + B i ∈ orderIdeal X R 1 := fun i ↦ add_mem (hA i) (orderIdeal_antitone hn (hB i))
  suffices h_gen : ∀ d : X →₀ ℕ, 1 ≤ d.degree →
      (d.prod fun i k ↦ (A i + B i) ^ k) - (d.prod fun i k ↦ (A i) ^ k) ∈
        orderIdeal X R (n + d.degree - 1) by
    exact orderIdeal_antitone (by omega) (h_gen d (by omega))
  intro d
  induction d using Finsupp.induction with
  | zero => intro h; simp at h
  | single_add i k γ hi hk ih =>
    intro hdeg
    have h1 : ((Finsupp.single i k + γ).prod fun j m ↦ (A j + B j) ^ m) =
        (A i + B i) ^ k * (γ.prod fun j m ↦ (A j + B j) ^ m) := by
      rw [Finsupp.prod_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [pow_add]),
        Finsupp.prod_single_index (by simp)]
    have h2 : ((Finsupp.single i k + γ).prod fun j m ↦ (A j) ^ m) =
        (A i) ^ k * (γ.prod fun j m ↦ (A j) ^ m) := by
      rw [Finsupp.prod_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [pow_add]),
        Finsupp.prod_single_index (by simp)]
    rw [h1, h2, map_add, Finsupp.degree_single]
    have h_split :
        (A i + B i) ^ k * (γ.prod fun j m ↦ (A j + B j) ^ m) -
          (A i) ^ k * (γ.prod fun j m ↦ (A j) ^ m) =
        ((A i + B i) ^ k - (A i) ^ k) * (γ.prod fun j m ↦ (A j + B j) ^ m) +
          (A i) ^ k * ((γ.prod fun j m ↦ (A j + B j) ^ m) - (γ.prod fun j m ↦ (A j) ^ m)) := by
      ring
    rw [h_split]
    have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk
    have ht1 : ((A i + B i) ^ k - (A i) ^ k) * (γ.prod fun j m ↦ (A j + B j) ^ m) ∈
        orderIdeal X R (n + (k + γ.degree) - 1) := by
      have hp1 := pow_add_sub_pow_mem_orderIdeal hn (hA i) (hB i) k
      have hp2 := finsuppProd_mem_orderIdeal_of_degree_ge hAB γ
      have h_eq : (n + k - 1) + γ.degree = n + (k + γ.degree) - 1 := by omega
      rw [← h_eq]
      exact orderIdeal_mul_le _ _ (Ideal.mul_mem_mul hp1 hp2)
    have ht2 : (A i) ^ k * ((γ.prod fun j m ↦ (A j + B j) ^ m) - (γ.prod fun j m ↦ (A j) ^ m)) ∈
        orderIdeal X R (n + (k + γ.degree) - 1) := by
      by_cases hγ0 : γ.degree = 0
      · have hγz : γ = 0 := (Finsupp.degree_eq_zero_iff γ).1 hγ0
        subst hγz; simp
      · have hγ1 : 1 ≤ γ.degree := Nat.pos_of_ne_zero hγ0
        have hp1 : (A i) ^ k ∈ orderIdeal X R k := by
          simpa [one_mul] using orderIdeal_pow_le (hA i) (k := k)
        have hp2 := ih hγ1
        have h_eq : k + (n + γ.degree - 1) = n + (k + γ.degree) - 1 := by omega
        rw [← h_eq]
        exact orderIdeal_mul_le _ _ (Ideal.mul_mem_mul hp1 hp2)
    exact add_mem ht1 ht2

/-- First-order Taylor expansion of multivariate substitution modulo `orderIdeal (n + 1)`:
if `A i ∈ orderIdeal 1` and `B i ∈ orderIdeal n` (`1 ≤ n`), then
`f.subst (A + B) ≡ f.subst A + ∑ j, C (coeff (single j 1) f) * B j  (mod orderIdeal (n + 1))`. -/
lemma subst_add_sub_linear_mem_orderIdeal {n : ℕ} (hn : 1 ≤ n)
    {A B : X → MvPowerSeries X R}
    (hA : ∀ i, constantCoeff (A i) = 0) (hB : ∀ i, B i ∈ orderIdeal X R n)
    (f : MvPowerSeries X R) :
    f.subst (A + B) - f.subst A - ∑ j : X, C (coeff (Finsupp.single j 1) f) * B j ∈
      orderIdeal X R (n + 1) := by
  have hA1 : ∀ i, A i ∈ orderIdeal X R 1 := fun i ↦ mem_orderIdeal_one_iff.2 (hA i)
  have hB0 : ∀ i, constantCoeff (B i) = 0 := fun i ↦
    mem_orderIdeal_one_iff.1 (orderIdeal_antitone hn (hB i))
  have hAB0 : ∀ i, constantCoeff ((A + B) i) = 0 := fun i ↦ by simp [hA i, hB0 i]
  have hsA : HasSubst A := hasSubst_of_constantCoeff_zero hA
  have hsAB : HasSubst (A + B) := hasSubst_of_constantCoeff_zero hAB0
  intro α hα
  rw [map_sub, map_sub, coeff_subst hsAB, coeff_subst hsA, map_sum]
  let S : Finset (X →₀ ℕ) := (Finsupp.finite_of_degree_le α.degree).toFinset
  have h_supp_sub {C' : X → MvPowerSeries X R} (hC' : ∀ i, C' i ∈ orderIdeal X R 1) :
      (Function.support fun d : X →₀ ℕ ↦ coeff d f • coeff α (d.prod fun i k ↦ (C' i) ^ k)) ⊆ S := by
    intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    change d.degree ≤ α.degree
    by_contra hgt
    push Not at hgt
    have h0 : coeff α (d.prod fun i k ↦ (C' i) ^ k) = 0 :=
      finsuppProd_mem_orderIdeal_of_degree_ge hC' d α hgt
    exact hd (by rw [h0, smul_zero])
  rw [finsum_eq_sum_of_support_subset _ (h_supp_sub (fun i ↦ mem_orderIdeal_one_iff.2 (hAB0 i))),
    finsum_eq_sum_of_support_subset _ (h_supp_sub hA1), ← Finset.sum_sub_distrib]
  have h_sum_lin : ∑ j : X, coeff α (C (coeff (Finsupp.single j 1) f) * B j) =
      ∑ d ∈ S, if d.degree = 1 then
        coeff d f * (coeff α (d.prod fun i k ↦ (A i + B i) ^ k) -
          coeff α (d.prod fun i k ↦ (A i) ^ k))
      else 0 := by
    by_cases hα0 : α.degree = 0
    · have hαz : α = 0 := (Finsupp.degree_eq_zero_iff α).1 hα0
      subst hαz
      have h_lhs : ∑ j : X, coeff (0 : X →₀ ℕ) (C (coeff (Finsupp.single j 1) f) * B j) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [coeff_C_mul, coeff_zero_eq_constantCoeff, hB0 j, mul_zero]
      have h_rhs : ∑ d ∈ S, (if d.degree = 1 then
          coeff d f * (coeff (0 : X →₀ ℕ) (d.prod fun i k ↦ (A i + B i) ^ k) -
            coeff (0 : X →₀ ℕ) (d.prod fun i k ↦ (A i) ^ k)) else 0) = 0 := by
        refine Finset.sum_eq_zero fun d _ ↦ ?_
        split_ifs with hd1
        · have h1 := finsuppProd_mem_orderIdeal_of_degree_ge (A := fun i ↦ A i + B i)
            (fun i ↦ mem_orderIdeal_one_iff.2 (hAB0 i)) d 0 (by simp [hd1])
          have h2 := finsuppProd_mem_orderIdeal_of_degree_ge hA1 d 0 (by simp [hd1])
          rw [h1, h2, sub_self, mul_zero]
        · rfl
      rw [h_lhs, h_rhs]
    · have hα1 : 1 ≤ α.degree := Nat.pos_of_ne_zero hα0
      have h_deg1_iff (d : X →₀ ℕ) : d.degree = 1 ↔ ∃ j : X, d = Finsupp.single j 1 := by
        constructor
        · intro hd1
          have hne : d ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hd1; exact zero_ne_one hd1
          obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hne
          refine ⟨j, ?_⟩
          ext x
          by_cases hx : x = j
          · subst hx
            have hle : d x ≤ d.degree := by
              rw [Finsupp.degree_eq_sum]
              exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)
            have hpos : 1 ≤ d x := Nat.pos_of_ne_zero hj
            have : d x = 1 := by omega
            simp [this]
          · have h2 : d j + d x ≤ d.degree := by
              rw [Finsupp.degree_eq_sum, ← Finset.sum_pair (Ne.symm hx)]
              exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
            have hpos : 1 ≤ d j := Nat.pos_of_ne_zero hj
            have : d x = 0 := by omega
            simp [hx, this]
        · rintro ⟨j, rfl⟩; simp
      have h_filt_eq : S.filter (fun d : X →₀ ℕ ↦ d.degree = 1) =
          Finset.univ.image (fun j : X ↦ Finsupp.single j 1) := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, h_deg1_iff, S,
          Set.Finite.mem_toFinset]
        constructor
        · rintro ⟨-, j, rfl⟩; exact ⟨j, rfl⟩
        · rintro ⟨j, rfl⟩
          exact ⟨by change (Finsupp.single j 1).degree ≤ α.degree; simpa using hα1, j, rfl⟩
      have h_bij : ∑ d ∈ S, (if d.degree = 1 then
          coeff d f * (coeff α (d.prod fun i k ↦ (A i + B i) ^ k) -
            coeff α (d.prod fun i k ↦ (A i) ^ k)) else 0) =
          ∑ j : X, coeff (Finsupp.single j 1) f *
            (coeff α ((Finsupp.single j 1).prod fun i k ↦ (A i + B i) ^ k) -
              coeff α ((Finsupp.single j 1).prod fun i k ↦ (A i) ^ k)) := by
        rw [← Finset.sum_filter, h_filt_eq, Finset.sum_image]
        intro j₁ _ j₂ _ h
        exact (Finsupp.single_left_inj one_ne_zero).1 h
      rw [h_bij]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
        pow_one, pow_one, map_add, add_sub_cancel_left, coeff_C_mul]
  rw [h_sum_lin, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  simp only [smul_eq_mul, Pi.add_apply, ← mul_sub]
  by_cases hd0 : d.degree = 0
  · have hdz : d = 0 := (Finsupp.degree_eq_zero_iff d).1 hd0
    subst hdz; simp
  · by_cases hd1 : d.degree = 1
    · simp [hd1]
    · rw [ite_eq_right hd1, sub_zero]
      have hd2 : 2 ≤ d.degree := by omega
      have hdiff := finsuppProd_add_sub_mem_orderIdeal hn hA1 hB d hd2 α hα
      rw [map_sub] at hdiff
      rw [hdiff, mul_zero]

/-- **Multivariate Formal Inverse Function Theorem over ANY commutative ring `R`:**
if `F : X → MvPowerSeries X R` has zero constant terms and invertible Jacobian determinant
`IsUnit (Matrix.of fun i j ↦ coeff (Finsupp.single j 1) (F i)).det`, then there exists
`G : X → MvPowerSeries X R` with zero constant terms such that `(F i).subst G = X i` and
`(G i).subst F = X i` for all `i : X`. -/
theorem exists_subst_inv_of_isUnit_det
    (F : X → MvPowerSeries X R) (hF0 : ∀ i, constantCoeff (F i) = 0)
    (hJ : IsUnit (Matrix.of fun i j : X ↦ coeff (Finsupp.single j 1) (F i)).det) :
    ∃ G : X → MvPowerSeries X R,
      (∀ i, constantCoeff (G i) = 0) ∧
      (∀ i, (F i).subst G = MvPowerSeries.X i) ∧
      (∀ i, (G i).subst F = MvPowerSeries.X i) := by
  -- First prove existence of a right inverse with invertible Jacobian determinant.
  have h_right :
      ∀ (F' : X → MvPowerSeries X R), (∀ i, constantCoeff (F' i) = 0) →
        IsUnit (Matrix.of fun i j : X ↦ coeff (Finsupp.single j 1) (F' i)).det →
        ∃ G : X → MvPowerSeries X R,
          (∀ i, constantCoeff (G i) = 0) ∧
          (∀ i, (F' i).subst G = MvPowerSeries.X i) := by
    intro F' hF'0 hJ'
    let J : Matrix X X R := Matrix.of fun i j ↦ coeff (Finsupp.single j 1) (F' i)
    let Jinv : Matrix X X R := (↑hJ'.unit⁻¹ : R) • J.adjugate
    have hJJinv : J * Jinv = 1 := by
      dsimp only [Jinv]
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
      have h1 : (↑hJ'.unit⁻¹ : R) * J.det = 1 := by
        change (↑hJ'.unit⁻¹ : R) * (↑hJ'.unit : R) = 1
        exact Units.inv_mul _
      rw [h1, one_smul]
    -- Degree-by-degree Newton iteration: `G_seq n` satisfies `F'(G_seq n) - X ∈ orderIdeal (n + 2)`.
    let G0 : X → MvPowerSeries X R := fun i ↦ ∑ j : X, C (Jinv i j) * MvPowerSeries.X j
    have hG0_const (i : X) : constantCoeff (G0 i) = 0 := by simp [G0]
    have hG0_mod (i : X) : (F' i).subst G0 - MvPowerSeries.X i ∈ orderIdeal X R 2 := by
      have h_lin := subst_add_sub_linear_mem_orderIdeal (n := 1) le_rfl (A := fun _ ↦ 0) (B := G0)
        (fun _ ↦ by simp) (fun j ↦ mem_orderIdeal_one_iff.2 (hG0_const j)) (F' i)
      have h0A : (F' i).subst (fun _ : X ↦ (0 : MvPowerSeries X R)) = 0 := by
        have h1 : (F' i).subst (fun _ : X ↦ (0 : MvPowerSeries X R)) = C (constantCoeff (F' i)) := by
          ext d
          rw [coeff_subst (hasSubst_of_constantCoeff_zero (fun _ ↦ by simp))]
          rw [finsum_eq_single _ 0]
          · simp [coeff_C, coeff_one]
          · intro α hα
            obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hα
            have hprod0 : (α.prod fun _ k ↦ (0 : MvPowerSeries X R) ^ k) = 0 := by
              rw [Finsupp.prod]
              refine Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hj) ?_
              rw [zero_pow hj]
            rw [hprod0, map_zero, smul_zero]
        rw [h1, hF'0 i, map_zero]
      have h_sum_eq : ∑ j : X, C (coeff (Finsupp.single j 1) (F' i)) * G0 j = MvPowerSeries.X i := by
        simp only [G0, Finset.mul_sum]
        rw [Finset.sum_comm]
        have h_inner (k : X) : ∑ j : X, C (coeff (Finsupp.single j 1) (F' i)) * (C (Jinv j k) * MvPowerSeries.X k) =
            C ((J * Jinv) i k) * MvPowerSeries.X k := by
          rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← mul_assoc, ← map_mul]
          rfl
        simp_rw [h_inner, hJJinv, Matrix.one_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ i) h
      have h0G : (fun _ : X ↦ (0 : MvPowerSeries X R)) + G0 = G0 := funext fun j ↦ zero_add (G0 j)
      simpa only [h0G, h0A, sub_zero, h_sum_eq] using h_lin
    -- Recursive sequence `step n`
    let step : ℕ → (X → MvPowerSeries X R) := fun n ↦
      Nat.rec G0 (fun _ G i ↦ G i + ∑ j : X, C (Jinv i j) * (MvPowerSeries.X j - (F' j).subst G)) n
    have h_step_props : ∀ n : ℕ,
        (∀ i, constantCoeff (step n i) = 0) ∧
        (∀ i, (F' i).subst (step n) - MvPowerSeries.X i ∈ orderIdeal X R (n + 2)) := by
      intro n
      induction n with
      | zero => exact ⟨hG0_const, hG0_mod⟩
      | succ n ih =>
        obtain ⟨h_c, h_m⟩ := ih
        let B : X → MvPowerSeries X R := fun i ↦
          ∑ j : X, C (Jinv i j) * (MvPowerSeries.X j - (F' j).subst (step n))
        have hB_mem (i : X) : B i ∈ orderIdeal X R (n + 2) := by
          refine Submodule.sum_mem _ fun j _ ↦ ?_
          have hneg : MvPowerSeries.X j - (F' j).subst (step n) ∈ orderIdeal X R (n + 2) := by
            have := (orderIdeal X R (n + 2)).neg_mem (h_m j)
            simpa only [neg_sub] using this
          exact Ideal.mul_mem_left _ _ hneg
        have hB0 (i : X) : constantCoeff (B i) = 0 :=
          mem_orderIdeal_one_iff.1 (orderIdeal_antitone (by omega) (hB_mem i))
        refine ⟨fun i ↦ by change constantCoeff (step n i + B i) = 0; simp [h_c i, hB0 i], fun i ↦ ?_⟩
        have h_lin := subst_add_sub_linear_mem_orderIdeal (n := n + 2) (by omega) h_c hB_mem (F' i)
        have h_sum_eq : ∑ k : X, C (coeff (Finsupp.single k 1) (F' i)) * B k =
            MvPowerSeries.X i - (F' i).subst (step n) := by
          simp only [B, Finset.mul_sum]
          rw [Finset.sum_comm]
          have h_inner (j : X) :
              ∑ k : X, C (coeff (Finsupp.single k 1) (F' i)) *
                (C (Jinv k j) * (MvPowerSeries.X j - (F' j).subst (step n))) =
              C ((J * Jinv) i j) * (MvPowerSeries.X j - (F' j).subst (step n)) := by
            rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← mul_assoc, ← map_mul]
            rfl
          simp_rw [h_inner, hJJinv, Matrix.one_apply]
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ i) h
        have h_eq : (F' i).subst (step (n + 1)) - MvPowerSeries.X i =
            (F' i).subst (step n + B) - (F' i).subst (step n) -
              ∑ k : X, C (coeff (Finsupp.single k 1) (F' i)) * B k := by
          rw [h_sum_eq]
          change (F' i).subst (step n + B) - MvPowerSeries.X i = _
          ring
        rw [h_eq]
        exact h_lin
    have h_cauchy (i : X) (n : ℕ) : step (n + 1) i - step n i ∈ orderIdeal X R n := by
      have h_eq : step (n + 1) i - step n i =
          ∑ j : X, C (Jinv i j) * (MvPowerSeries.X j - (F' j).subst (step n)) := by
        change (step n i + ∑ j : X, C (Jinv i j) * (MvPowerSeries.X j - (F' j).subst (step n))) -
          step n i = _
        ring
      rw [h_eq]
      refine Submodule.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ ?_
      have hneg : MvPowerSeries.X j - (F' j).subst (step n) ∈ orderIdeal X R (n + 2) := by
        have := (orderIdeal X R (n + 2)).neg_mem ((h_step_props n).2 j)
        simpa only [neg_sub] using this
      exact orderIdeal_antitone (by omega) hneg
    choose G hG_lim using fun i : X ↦ exists_forall_sub_mem_orderIdeal (fun n ↦ step n i) (h_cauchy i)
    have hG0 (i : X) : constantCoeff (G i) = 0 := by
      have h1 := hG_lim i 1 0 (by simp)
      rw [map_sub, coeff_zero_eq_constantCoeff, (h_step_props 1).1 i, sub_zero] at h1
      exact h1
    refine ⟨G, hG0, fun i ↦ eq_of_forall_sub_mem_orderIdeal fun n ↦ ?_⟩
    cases n with
    | zero => intro d hd; omega
    | succ n =>
      -- `F'(G) - X = (F'(G) - F'(step (n + 1))) + (F'(step (n + 1)) - X)`
      have h_diff1 : (F' i).subst G - (F' i).subst (step (n + 1)) ∈ orderIdeal X R (n + 1) := by
        have h_sub_B (j : X) : G j - step (n + 1) j ∈ orderIdeal X R (n + 1) := hG_lim j (n + 1)
        have h_lin := subst_add_sub_linear_mem_orderIdeal (n := n + 1) (by omega)
          (h_step_props (n + 1)).1 (B := fun j ↦ G j - step (n + 1) j) h_sub_B (F' i)
        have hG_eq : step (n + 1) + (fun j ↦ G j - step (n + 1) j) = G :=
          funext fun j ↦ add_sub_cancel (step (n + 1) j) (G j)
        rw [hG_eq] at h_lin
        have h_lin_mem : ∑ j : X, C (coeff (Finsupp.single j 1) (F' i)) * (G j - step (n + 1) j) ∈
            orderIdeal X R (n + 1) :=
          Submodule.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (h_sub_B j)
        have h_tot := add_mem (orderIdeal_antitone (Nat.le_succ _) h_lin) h_lin_mem
        simpa using h_tot
      have h_diff2 : (F' i).subst (step (n + 1)) - MvPowerSeries.X i ∈ orderIdeal X R (n + 1) :=
        orderIdeal_antitone (by omega) ((h_step_props (n + 1)).2 i)
      have h_sum := add_mem h_diff1 h_diff2
      simpa using h_sum
  obtain ⟨G, hG0, hFG⟩ := h_right F hF0 hJ
  -- Show `G` also has invertible Jacobian determinant (`J_F * J_G = 1`).
  have hJG : IsUnit (Matrix.of fun i j : X ↦ coeff (Finsupp.single j 1) (G i)).det := by
    let JF : Matrix X X R := Matrix.of fun i j ↦ coeff (Finsupp.single j 1) (F i)
    let JG : Matrix X X R := Matrix.of fun i j ↦ coeff (Finsupp.single j 1) (G i)
    have hmul : JF * JG = 1 := by
      ext i k
      have h_eq := congrArg (coeff (Finsupp.single k 1)) (hFG i)
      rw [coeff_X] at h_eq
      rw [Matrix.one_apply, Matrix.mul_apply]
      have h_lin := subst_add_sub_linear_mem_orderIdeal (n := 1) le_rfl (A := fun _ ↦ 0) (B := G)
        (fun _ ↦ by simp) (fun j ↦ mem_orderIdeal_one_iff.2 (hG0 j)) (F i)
      have h0A : (F i).subst (fun _ : X ↦ (0 : MvPowerSeries X R)) = 0 := by
        ext d
        rw [coeff_subst (hasSubst_of_constantCoeff_zero (fun _ ↦ by simp)), map_zero]
        rw [finsum_eq_single _ 0]
        · simp [hF0 i, coeff_one]
        · intro α hα
          obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hα
          have hprod0 : (α.prod fun _ m ↦ (0 : MvPowerSeries X R) ^ m) = 0 := by
            rw [Finsupp.prod]
            refine Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hj) ?_
            rw [zero_pow hj]
          rw [hprod0, map_zero, smul_zero]
      have h0G : (fun _ : X ↦ (0 : MvPowerSeries X R)) + G = G := funext fun j ↦ zero_add (G j)
      have h_c := h_lin (Finsupp.single k 1) (by simp)
      rw [h0G, h0A, sub_zero, map_sub, map_sum, sub_eq_zero] at h_c
      rw [h_c] at h_eq
      have h_ite : (if Finsupp.single k 1 = Finsupp.single i 1 then (1 : R) else 0) =
          if i = k then 1 else 0 := by
        simp only [Finsupp.single_left_inj one_ne_zero, eq_comm]
      rw [h_ite] at h_eq
      rw [← h_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [coeff_C_mul]
      rfl
    have hdet : JF.det * JG.det = 1 := by rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact isUnit_iff_exists_inv.2 ⟨JF.det, by rw [mul_comm]; exact hdet⟩
  obtain ⟨H, hH0, hGH⟩ := h_right G hG0 hJG
  have hHF : ∀ i, H i = F i := fun i ↦ by
    have h1 := congrArg (fun S : MvPowerSeries X R ↦ S.subst H) (hFG i)
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hG0) (hasSubst_of_constantCoeff_zero hH0),
      subst_X (hasSubst_of_constantCoeff_zero hH0)] at h1
    have h2 : (fun j : X ↦ (G j).subst H) = MvPowerSeries.X := funext hGH
    rw [h2, subst_self] at h1
    exact h1.symm
  refine ⟨G, hG0, hFG, fun i ↦ ?_⟩
  rw [← hGH i]
  congr 1
  funext j
  exact (hHF j).symm

end FormalInverse

section ODEDescent

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

private def leftVarsK {K : Type} [CommRing K] (v : Fin 2 × Y) : MvPowerSeries Y K :=
  if v.1 = 0 then MvPowerSeries.X v.2 else 0

omit [DecidableEq Y] in
private lemma hasSubst_leftVarsK {K : Type} [CommRing K] : HasSubst (leftVarsK (Y := Y) (K := K)) :=
  hasSubst_of_constantCoeff_zero fun v ↦ by simp [leftVarsK, apply_ite constantCoeff]

omit [Fintype Y] [DecidableEq X] [DecidableEq Y] in
private lemma killCompl_block {R : Type} [CommRing R] (T : Y → MvPowerSeries X R)
    (hT : ∀ y, constantCoeff (T y) = 0) (v : Fin 2 × Y) :
    killCompl (Function.Embedding.sectR (0 : Fin 2) X) (block T v) =
      if v.1 = 0 then T v.2 else 0 := by
  rw [block, restrict_pull]
  by_cases h : v.1 = 0
  · simp [h, ← Pi.one_def, rescale_one]
  · simp [h, Ne.symm h, ← Pi.zero_def, hT]

omit [Fintype Y] [DecidableEq X] [DecidableEq Y] in
private lemma killCompl_pderiv_block {R : Type} [CommRing R] (T : Y → MvPowerSeries X R)
    (v : Fin 2 × Y) (i : X) :
    killCompl (Function.Embedding.sectR (0 : Fin 2) X) (pderiv (1, i) (block T v)) =
      if v.1 = 1 then C (constantCoeff (pderiv i (T v.2))) else 0 := by
  rw [block, pderiv_pull, map_smul, restrict_pull]
  by_cases h : v.1 = 1
  · simp [h, ← Pi.zero_def]
  · simp [h, Ne.symm h]

private lemma killCompl_subst' {Z A B R : Type} [Fintype Z] [CommRing R] (e : A ↪ B)
    (a : Z → MvPowerSeries B R) (ha : HasSubst a) (hb : HasSubst fun z ↦ killCompl e (a z))
    (F : MvPowerSeries Z R) :
    killCompl e (F.subst a) = F.subst (fun z ↦ killCompl e (a z)) := by
  ext d
  rw [coeff_killCompl, coeff_subst ha, coeff_subst hb]
  refine finsum_congr fun n ↦ ?_
  simp only [← coeff_killCompl, map_finsuppProd, map_pow]

omit [DecidableEq Y] in
/-- **All-order ODE descent of a formal group exponential:**
if `L : Y → MvPowerSeries X ℂ` has zero constant terms, satisfies a formal group law
`G : Y → MvPowerSeries (Fin 2 × Y) K` over `K : IntermediateField ℚ ℂ`, and its **1st-order
derivatives** `coeff (single i 1) (L y)` lie in `K` for all `i, y`, then **every** coefficient
of every `L y` lies in `K` (`∃ L_K, (L_K y).map K.val = L y`). -/
theorem exists_descend_of_formalGroup_ode {K : IntermediateField ℚ ℂ}
    (L : Y → MvPowerSeries X ℂ) (hL0 : ∀ y, constantCoeff (L y) = 0)
    (G : Y → MvPowerSeries (Fin 2 × Y) K)
    (hadd : ∀ y, pull (fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ)) (L y) =
      ((G y).map K.val.toRingHom).subst (block L))
    (h_tan : ∀ (i : X) (y : Y), coeff (Finsupp.single i 1) (L y) ∈ K) :
    ∃ L_K : Y → MvPowerSeries X K, ∀ y, (L_K y).map K.val.toRingHom = L y := by
  -- Derive the invariant vector field ODE `pderiv i (L y) = (V i y).map K.val |_{L}`.
  have h_ode (i : X) (y : Y) :
      ∃ V : MvPowerSeries Y K, pderiv i (L y) = (V.map K.val.toRingHom).subst L := by
    let c (v : Fin 2 × Y) : K :=
      if v.1 = 1 then ⟨coeff (Finsupp.single i 1) (L v.2), h_tan i v.2⟩ else 0
    let V : MvPowerSeries Y K := ∑ v : Fin 2 × Y, ((pderiv v (G y)).subst leftVarsK) * C (c v)
    refine ⟨V, ?_⟩
    let e := Function.Embedding.sectR (0 : Fin 2) X
    have hsub : HasSubst (block L) :=
      hasSubst_of_constantCoeff_zero fun v ↦ (origin_pull _ _).trans (hL0 v.2)
    have hsub_k : HasSubst fun v : Fin 2 × Y ↦ killCompl e (block L v) :=
      hasSubst_of_constantCoeff_zero fun v ↦ by
        rw [killCompl_block L hL0]; split_ifs <;> simp [hL0]
    have hh := congrArg (fun H ↦ killCompl e (pderiv (1, i) H)) (hadd y)
    have h_each (v : Fin 2 × Y) :
        killCompl e ((pderiv v ((G y).map K.val.toRingHom)).subst (block L)) =
          (((pderiv v (G y)).subst leftVarsK).map K.val.toRingHom).subst L := by
      rw [← New.map_pderiv, killCompl_subst' e (block L) hsub hsub_k, map_subst hasSubst_leftVarsK,
        subst_comp_subst_apply (hasSubst_leftVarsK.map _) (hasSubst_of_constantCoeff_zero hL0)]
      congr 1
      funext w
      rw [killCompl_block L hL0]
      by_cases hw : w.1 = 0
      · simp [leftVarsK, hw, subst_X (hasSubst_of_constantCoeff_zero hL0)]
      · simp only [leftVarsK, ite_eq_right hw, map_zero]
        simpa only [substAlgHom_apply] using
          (map_zero (substAlgHom (R := ℂ) (hasSubst_of_constantCoeff_zero hL0))).symm
    simp only [pderiv_pull, one_smul, e, restrict_pull, ← Pi.one_def, rescale_one,
      RingHom.id_apply, New.pderiv_subst hsub, map_sum, map_mul, killCompl_pderiv_block,
      h_each] at hh
    rw [hh, map_sum, ← coe_substAlgHom (hasSubst_of_constantCoeff_zero hL0), map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [map_mul, map_C, substAlgHom_apply, subst_C]
    by_cases hv : v.1 = 1
    · simp only [hv, ite_true, c]
      congr 2
      change constantCoeff (pderiv i (L v.2)) = coeff (Finsupp.single i 1) (L v.2)
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, zero_add]
      simp only [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, zero_add, mul_one]
    · simp [hv, c]
  -- Strong induction on `n = d.degree` to prove `coeff d (L y) ∈ K`.
  have h_mem : ∀ (n : ℕ) (d : X →₀ ℕ), d.degree = n → ∀ y : Y, coeff d (L y) ∈ K := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro d hd y
      cases n with
      | zero =>
        have hdz : d = 0 := (Finsupp.degree_eq_zero_iff d).1 hd
        rw [hdz, coeff_zero_eq_constantCoeff, hL0 y]
        exact zero_mem K
      | succ n =>
        have hd_ne : d ≠ 0 := fun h0 ↦ by simp [h0] at hd
        obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hd_ne
        have hi_pos : 1 ≤ d i := Nat.pos_of_ne_zero hi
        let β : X →₀ ℕ := d - Finsupp.single i 1
        have hd_eq : d = β + Finsupp.single i 1 := by
          ext j
          by_cases hji : j = i
          · subst hji; simp [β, Nat.sub_add_cancel hi_pos]
          · simp [β, hji]
        have hβ_deg : β.degree = n := by
          have h1 := congrArg Finsupp.degree hd_eq
          rw [map_add, Finsupp.degree_single, hd] at h1
          omega
        obtain ⟨V, hV⟩ := h_ode i y
        have h_pd := congrArg (coeff β) hV
        rw [coeff_pderiv, ← hd_eq] at h_pd
        -- Show `coeff β ((V.map K.val).subst L) ∈ K` using IH for degrees `≤ n`.
        have h_rhs_mem : coeff β ((V.map K.val.toRingHom).subst L) ∈ K := by
          rw [coeff_subst (hasSubst_of_constantCoeff_zero hL0)]
          let S : Finset (Y →₀ ℕ) := (Finsupp.finite_of_degree_le β.degree).toFinset
          have h_supp : (Function.support fun α : Y →₀ ℕ ↦
              coeff α (V.map K.val.toRingHom) • coeff β (α.prod fun j k ↦ (L j) ^ k)) ⊆ S := by
            intro α hα
            rw [Function.mem_support] at hα
            rw [Finset.mem_coe, Set.Finite.mem_toFinset]
            change α.degree ≤ β.degree
            by_contra hgt
            push Not at hgt
            have h0 : coeff β (α.prod fun j k ↦ (L j) ^ k) = 0 :=
              finsuppProd_mem_orderIdeal_of_degree_ge
                (fun j ↦ mem_orderIdeal_one_iff.2 (hL0 j)) α β hgt
            exact hα (by rw [h0, smul_zero])
          rw [finsum_eq_sum_of_support_subset _ h_supp]
          refine sum_mem fun α _ ↦ ?_
          rw [smul_eq_mul, coeff_map]
          refine mul_mem (coeff α V).2 ?_
          -- Every product of `L j` has coefficients in `K` through degree `n`.
          have h_pow_mem : ∀ (j : Y) (k : ℕ) (γ : X →₀ ℕ), γ.degree ≤ n →
              coeff γ ((L j) ^ k) ∈ K := by
            intro j k
            induction k with
            | zero =>
              intro γ _
              rw [pow_zero, coeff_one]
              split_ifs
              · exact one_mem K
              · exact zero_mem K
            | succ k ihk =>
              intro γ hγ
              rw [pow_succ, coeff_mul]
              refine sum_mem fun ab hab ↦ ?_
              have hadd' : ab.1 + ab.2 = γ := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
              have h1 : ab.1.degree ≤ n := by
                have : ab.1.degree + ab.2.degree = γ.degree := by rw [← map_add, hadd']
                omega
              have h2 : ab.2.degree ≤ n := by
                have : ab.1.degree + ab.2.degree = γ.degree := by rw [← map_add, hadd']
                omega
              exact mul_mem (ihk ab.1 h1) (ih ab.2.degree (by omega) ab.2 rfl j)
          have h_prod_mem : ∀ (α' : Y →₀ ℕ) (γ : X →₀ ℕ), γ.degree ≤ n →
              coeff γ (α'.prod fun j k ↦ (L j) ^ k) ∈ K := by
            intro α'
            induction α' using Finsupp.induction with
            | zero =>
              intro γ _
              rw [Finsupp.prod_zero_index, coeff_one]
              split_ifs
              · exact one_mem K
              · exact zero_mem K
            | single_add j k δ hj hk ihα =>
              intro γ hγ
              rw [Finsupp.prod_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [pow_add]),
                Finsupp.prod_single_index (by simp), coeff_mul]
              refine sum_mem fun ab hab ↦ ?_
              have hadd' : ab.1 + ab.2 = γ := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
              have h1 : ab.1.degree ≤ n := by
                have : ab.1.degree + ab.2.degree = γ.degree := by rw [← map_add, hadd']
                omega
              have h2 : ab.2.degree ≤ n := by
                have : ab.1.degree + ab.2.degree = γ.degree := by rw [← map_add, hadd']
                omega
              exact mul_mem (h_pow_mem j k ab.1 h1) (ihα ab.2 h2)
          exact h_prod_mem α β hβ_deg.le
        have h_coeff_eq : coeff d (L y) = (((β i + 1 : ℕ) : ℂ))⁻¹ *
            coeff β ((V.map K.val.toRingHom).subst L) := by
          have hne : ((β i + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
          rw [← h_pd]
          push_cast
          field_simp [hne]
        rw [h_coeff_eq]
        exact mul_mem (inv_mem (natCast_mem K (β i + 1))) h_rhs_mem
  let L_K : Y → MvPowerSeries X K := fun y d ↦ ⟨coeff d (L y), h_mem d.degree d rfl y⟩
  refine ⟨L_K, fun y ↦ ?_⟩
  ext d
  rw [coeff_map]
  rfl

end ODEDescent

section DoublingRosatiDescent

variable {X : Type} [Fintype X] [DecidableEq X]

omit [Fintype X] in
/-- **All-order doubling descent of a rigidified cubical frame:**
if `B : MvPowerSeries X ℂ` has `constantCoeff B = 1`, satisfies `rescale 2 B = B ^ 4 * Q.map K.val`
with `Q ∈ K[[X]]` (`constantCoeff Q = 1`), and its degree-2 coefficients lie in `K`, then **every**
coefficient of `B` lies in `K`. Moreover, even WITHOUT `h_deg2`, every degree-1 coefficient lies
in `K` (`coeff_deg1_mem_K_of_doubling`). -/
lemma coeff_deg1_mem_K_of_doubling {K : IntermediateField ℚ ℂ}
    {B : MvPowerSeries X ℂ} (hB0 : constantCoeff B = 1)
    {Q : MvPowerSeries X K} (hQ0 : constantCoeff Q = 1)
    (hdbl : rescale (fun _ : X ↦ (2 : ℂ)) B = B ^ 4 * Q.map K.val.toRingHom)
    (i : X) : coeff (Finsupp.single i 1) B ∈ K := by
  have h := congrArg (coeff (Finsupp.single i 1)) hdbl
  rw [coeff_rescale] at h
  have hprod2 : (Finsupp.single i 1).prod (fun _ k ↦ (2 : ℂ) ^ k) = 2 := by
    rw [Finsupp.prod_single_index (by simp), pow_one]
  rw [hprod2] at h
  have h_coeff_mul_single (F G : MvPowerSeries X ℂ) :
      coeff (Finsupp.single i 1) (F * G) =
        constantCoeff F * coeff (Finsupp.single i 1) G +
        coeff (Finsupp.single i 1) F * constantCoeff G := by
    rw [coeff_mul]
    have h_anti : Finset.HasAntidiagonal.antidiagonal (Finsupp.single i 1) =
        {(0, Finsupp.single i 1), (Finsupp.single i 1, 0)} := by
      ext ⟨a, b⟩
      simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · intro hab
        have hdeg : a.degree + b.degree = 1 := by rw [← map_add, hab]; simp
        by_cases ha0 : a.degree = 0
        · left
          have haz : a = 0 := (Finsupp.degree_eq_zero_iff a).1 ha0
          rw [haz, zero_add] at hab
          exact ⟨haz, hab⟩
        · right
          have hb0 : b.degree = 0 := by omega
          have hbz : b = 0 := (Finsupp.degree_eq_zero_iff b).1 hb0
          rw [hbz, add_zero] at hab
          exact ⟨hab, hbz⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
    rw [h_anti, Finset.sum_pair (by simp)]
    simp only [coeff_zero_eq_constantCoeff]
  have hB4_1 : coeff (Finsupp.single i 1) (B ^ 4) = 4 * coeff (Finsupp.single i 1) B := by
    rw [show B ^ 4 = B * (B * (B * B)) by ring, h_coeff_mul_single, h_coeff_mul_single,
      h_coeff_mul_single]
    simp only [map_mul, hB0, one_mul, mul_one]
    ring
  rw [h_coeff_mul_single, map_pow, hB0, one_pow, one_mul, hB4_1, constantCoeff_map, hQ0,
    map_one, mul_one, coeff_map] at h
  have h_eq : coeff (Finsupp.single i 1) B = (-2 : ℂ)⁻¹ * K.val (coeff (Finsupp.single i 1) Q) := by
    linear_combination (-(1 / 2 : ℂ)) * h
  rw [h_eq]
  exact mul_mem (inv_mem (neg_mem (ofNat_mem K 2))) (coeff (Finsupp.single i 1) Q).2

omit [Fintype X] in
/-- **All-order doubling descent from degree-2 Hessian:**
under `rescale 2 B = B ^ 4 * Q.map K.val` (`B 0 = 1`, `Q 0 = 1`), if all degree-2 coefficients of
`B` lie in `K`, then `B` descends to `B_K : MvPowerSeries X K`. -/
theorem exists_descend_of_doubling_and_hessian {K : IntermediateField ℚ ℂ}
    {B : MvPowerSeries X ℂ} (hB0 : constantCoeff B = 1)
    {Q : MvPowerSeries X K} (hQ0 : constantCoeff Q = 1)
    (hdbl : rescale (fun _ : X ↦ (2 : ℂ)) B = B ^ 4 * Q.map K.val.toRingHom)
    (h_deg2 : ∀ d : X →₀ ℕ, d.degree = 2 → coeff d B ∈ K) :
    ∃ B_K : MvPowerSeries X K, B_K.map K.val.toRingHom = B := by
  have h_mem : ∀ (n : ℕ) (d : X →₀ ℕ), d.degree = n → coeff d B ∈ K := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro d hd
      by_cases hn0 : n = 0
      · have hdz : d = 0 := (Finsupp.degree_eq_zero_iff d).1 (hd.trans hn0)
        rw [hdz, coeff_zero_eq_constantCoeff, hB0]
        exact one_mem K
      · by_cases hn2 : n = 2
        · exact h_deg2 d (hd.trans hn2)
        · -- Compare `coeff d` in `rescale 2 B = B ^ 4 * Q.map K.val`.
          have h := congrArg (coeff d) hdbl
          rw [coeff_rescale] at h
          have hprod2 : (d.prod fun _ k ↦ (2 : ℂ) ^ k) = (2 : ℂ) ^ n := by
            rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]
            have hsum_deg : ∑ x ∈ d.support, d x = n := hd
            rw [hsum_deg]
          rw [hprod2] at h
          -- Helper: for any `m ≥ 1`, `coeff d (B ^ m) - m * coeff d B ∈ K`.
          have h_pow_sub : ∀ (m : ℕ), 1 ≤ m → coeff d (B ^ m) - (m : ℂ) * coeff d B ∈ K := by
            intro m hm
            induction m with
            | zero => omega
            | succ m ihm =>
              cases m with
              | zero => simp [zero_mem K]
              | succ m' =>
                rw [pow_succ, coeff_mul]
                have h_split :
                    (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal d, coeff ab.1 (B ^ (m' + 1)) * coeff ab.2 B) =
                    coeff d (B ^ (m' + 1)) * constantCoeff B +
                    constantCoeff (B ^ (m' + 1)) * coeff d B +
                    ∑ ab ∈ (Finset.HasAntidiagonal.antidiagonal d).filter (fun ab ↦ ab.1 ≠ d ∧ ab.2 ≠ d),
                      coeff ab.1 (B ^ (m' + 1)) * coeff ab.2 B := by
                  have h_d0 : (d, 0) ∈ Finset.HasAntidiagonal.antidiagonal d :=
                    Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero d)
                  have h_0d : (0, d) ∈ Finset.HasAntidiagonal.antidiagonal d :=
                    Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add d)
                  have h_ne_pair : (d, 0) ≠ (0, d) := fun heq ↦ hn0 (by
                    have hdz : d = 0 := (Prod.mk.inj heq).1
                    rw [← hd, hdz, map_zero])
                  rw [← Finset.add_sum_erase _ _ h_d0,
                    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨h_ne_pair.symm, h_0d⟩)]
                  simp only [coeff_zero_eq_constantCoeff]
                  have h_filt : ((Finset.HasAntidiagonal.antidiagonal d).erase (d, 0)).erase (0, d) =
                      (Finset.HasAntidiagonal.antidiagonal d).filter (fun ab ↦ ab.1 ≠ d ∧ ab.2 ≠ d) := by
                    ext ⟨a, b⟩
                    simp only [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal,
                      Finset.mem_filter, Prod.mk.injEq, ne_eq]
                    constructor
                    · rintro ⟨h1, h2, hab⟩
                      refine ⟨hab, ?_, ?_⟩
                      · intro ha; subst ha
                        have hb0 : b = 0 := add_left_cancel (hab.trans (add_zero a).symm)
                        exact h2 ⟨rfl, hb0⟩
                      · intro hb; subst hb
                        have ha0 : a = 0 := add_right_cancel (hab.trans (zero_add b).symm)
                        exact h1 ⟨ha0, rfl⟩
                    · rintro ⟨hab, ha, hb⟩
                      exact ⟨fun h ↦ hb h.2, fun h ↦ ha h.1, hab⟩
                  rw [h_filt, add_assoc]
                rw [h_split, map_pow (constantCoeff (σ := X) (R := ℂ)), hB0, one_pow, mul_one, one_mul]
                have h_mid_mem : ∑ ab ∈ (Finset.HasAntidiagonal.antidiagonal d).filter (fun ab ↦ ab.1 ≠ d ∧ ab.2 ≠ d),
                    coeff ab.1 (B ^ (m' + 1)) * coeff ab.2 B ∈ K := by
                  have h_pow_lt : ∀ (k : ℕ) (γ : X →₀ ℕ), γ.degree < n → coeff γ (B ^ k) ∈ K := by
                    intro k
                    induction k with
                    | zero =>
                      intro γ _; rw [pow_zero, coeff_one]; split_ifs <;> [exact one_mem K; exact zero_mem K]
                    | succ k ihk =>
                      intro γ hγ
                      rw [pow_succ, coeff_mul]
                      refine sum_mem fun xy hxy ↦ ?_
                      have hadd' : xy.1 + xy.2 = γ := Finset.HasAntidiagonal.mem_antidiagonal.1 hxy
                      have h1 : xy.1.degree < n := by
                        have : xy.1.degree + xy.2.degree = γ.degree := by rw [← map_add, hadd']
                        omega
                      have h2 : xy.2.degree < n := by
                        have : xy.1.degree + xy.2.degree = γ.degree := by rw [← map_add, hadd']
                        omega
                      exact mul_mem (ihk xy.1 h1) (ih xy.2.degree h2 xy.2 rfl)
                  refine sum_mem fun ab hab ↦ ?_
                  obtain ⟨hadd', hne1, hne2⟩ := Finset.mem_filter.1 hab
                  have hadd'' : ab.1 + ab.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.1 hadd'
                  have hdeg_sum : ab.1.degree + ab.2.degree = n := by rw [← map_add, hadd'', hd]
                  have h1_lt : ab.1.degree < n := by
                    by_contra hge
                    have h2_0 : ab.2.degree = 0 := by omega
                    have h2z : ab.2 = 0 := (Finsupp.degree_eq_zero_iff ab.2).1 h2_0
                    rw [h2z, add_zero] at hadd''
                    exact hne1 hadd''
                  have h2_lt : ab.2.degree < n := by
                    by_contra hge
                    have h1_0 : ab.1.degree = 0 := by omega
                    have h1z : ab.1 = 0 := (Finsupp.degree_eq_zero_iff ab.1).1 h1_0
                    rw [h1z, zero_add] at hadd''
                    exact hne2 hadd''
                  exact mul_mem (h_pow_lt (m' + 1) ab.1 h1_lt) (ih ab.2.degree h2_lt ab.2 rfl)
                have h_prev := ihm (Nat.succ_pos m')
                have h_alg : coeff d (B ^ (m' + 1)) + coeff d B +
                    (∑ ab ∈ (Finset.HasAntidiagonal.antidiagonal d).filter (fun ab ↦ ab.1 ≠ d ∧ ab.2 ≠ d),
                      coeff ab.1 (B ^ (m' + 1)) * coeff ab.2 B) - ((m' + 2 : ℕ) : ℂ) * coeff d B =
                    (coeff d (B ^ (m' + 1)) - ((m' + 1 : ℕ) : ℂ) * coeff d B) +
                    ∑ ab ∈ (Finset.HasAntidiagonal.antidiagonal d).filter (fun ab ↦ ab.1 ≠ d ∧ ab.2 ≠ d),
                      coeff ab.1 (B ^ (m' + 1)) * coeff ab.2 B := by
                  push_cast; ring
                rw [h_alg]
                exact add_mem h_prev h_mid_mem
          -- Now expand `coeff d (B ^ 4 * Q.map K.val)` separating `(d, 0)`.
          rw [coeff_mul] at h
          have h_d0 : (d, 0) ∈ Finset.HasAntidiagonal.antidiagonal d :=
            Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero d)
          rw [← Finset.add_sum_erase _ _ h_d0] at h
          rw [coeff_zero_eq_constantCoeff, constantCoeff_map, hQ0, map_one, mul_one] at h
          have h_rest_mem : ∑ ab ∈ (Finset.HasAntidiagonal.antidiagonal d).erase (d, 0),
              coeff ab.1 (B ^ 4) * coeff ab.2 (Q.map K.val.toRingHom) ∈ K := by
            have h_pow_lt : ∀ (k : ℕ) (γ : X →₀ ℕ), γ.degree < n → coeff γ (B ^ k) ∈ K := by
              intro k
              induction k with
              | zero =>
                intro γ _; rw [pow_zero, coeff_one]; split_ifs <;> [exact one_mem K; exact zero_mem K]
              | succ k ihk =>
                intro γ hγ
                rw [pow_succ, coeff_mul]
                refine sum_mem fun xy hxy ↦ ?_
                have hadd' : xy.1 + xy.2 = γ := Finset.HasAntidiagonal.mem_antidiagonal.1 hxy
                have h1 : xy.1.degree < n := by
                  have : xy.1.degree + xy.2.degree = γ.degree := by rw [← map_add, hadd']
                  omega
                have h2 : xy.2.degree < n := by
                  have : xy.1.degree + xy.2.degree = γ.degree := by rw [← map_add, hadd']
                  omega
                exact mul_mem (ihk xy.1 h1) (ih xy.2.degree h2 xy.2 rfl)
            refine sum_mem fun ab hab ↦ ?_
            obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 hab
            have hadd' : ab.1 + ab.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.1 hmem
            have hdeg_sum : ab.1.degree + ab.2.degree = n := by rw [← map_add, hadd', hd]
            have h1_lt : ab.1.degree < n := by
              by_contra hge
              have h2_0 : ab.2.degree = 0 := by omega
              have h2z : ab.2 = 0 := (Finsupp.degree_eq_zero_iff ab.2).1 h2_0
              rw [h2z, add_zero] at hadd'
              exact hne (Prod.ext hadd' h2z)
            rw [coeff_map]
            exact mul_mem (h_pow_lt 4 ab.1 h1_lt) (coeff ab.2 Q).2
          have h_diff_mem : ((2 : ℂ) ^ n - 4) * coeff d B ∈ K := by
            have h_alg : ((2 : ℂ) ^ n - 4) * coeff d B =
                (coeff d (B ^ 4) - (4 : ℂ) * coeff d B) +
                ∑ ab ∈ (Finset.HasAntidiagonal.antidiagonal d).erase (d, 0),
                  coeff ab.1 (B ^ 4) * coeff ab.2 (Q.map K.val.toRingHom) := by
              linear_combination h
            rw [h_alg]
            exact add_mem (by simpa using h_pow_sub 4 (by norm_num)) h_rest_mem
          have h_denom_ne : ((2 : ℂ) ^ n - 4) ≠ 0 := by
            intro hz
            have hpow : (2 : ℂ) ^ n = (2 : ℂ) ^ 2 := by linear_combination hz
            have hnat : (2 : ℕ) ^ n = (2 : ℕ) ^ 2 := by exact_mod_cast hpow
            exact hn2 ((Nat.pow_right_injective (by norm_num : 1 < 2)) hnat)
          have h_denom_mem : ((2 : ℂ) ^ n - 4) ∈ K :=
            sub_mem (pow_mem (ofNat_mem K 2) n) (ofNat_mem K 4)
          have h_eq : coeff d B = ((2 : ℂ) ^ n - 4)⁻¹ * (((2 : ℂ) ^ n - 4) * coeff d B) := by
            field_simp [h_denom_ne]
          rw [h_eq]
          exact mul_mem (inv_mem h_denom_mem) h_diff_mem
  let B_K : MvPowerSeries X K := fun d ↦ ⟨coeff d B, h_mem d.degree d rfl⟩
  refine ⟨B_K, ?_⟩
  ext d
  rw [coeff_map]
  rfl

/-- **Degree-2 Hessian extraction from a single algebraic CM-Rosati comparison:**
if `B : (MvPowerSeries X ℂ)ˣ` has `B 0 = 1`, degree-1 coefficients in `K`, `a : X → ℂ` has
`a i ∈ K` and `a i + a j ≠ 0` for all `i, j`, and the Rosati quotient
`poincare B a 1 / poincare B 1 (-a)` descends to `R_K : MvPowerSeries (Fin 2 × X) K`, then EVERY
degree-2 coefficient of `B` lies in `K`! -/
theorem coeff_deg2_mem_K_of_rosati_comparison {K : IntermediateField ℚ ℂ}
    (B : (MvPowerSeries X ℂ)ˣ) (hB0 : constantCoeff (B : MvPowerSeries X ℂ) = 1)
    (h_deg1 : ∀ i : X, coeff (Finsupp.single i 1) (B : MvPowerSeries X ℂ) ∈ K)
    (a : X → ℂ) (haK : ∀ i : X, a i ∈ K) (ha_ne : ∀ i j : X, a i + a j ≠ 0)
    (R_K : MvPowerSeries (Fin 2 × X) K)
    (hR : (poincare B a 1 / poincare B 1 (-a) : (MvPowerSeries (Fin 2 × X) ℂ)ˣ) =
      R_K.map K.val.toRingHom) :
    ∀ d : X →₀ ℕ, d.degree = 2 → coeff d (B : MvPowerSeries X ℂ) ∈ K := by
  -- Step 1: Every `constantCoeff (hessian B i j)` lies in `K`.
  have h_hess_K (i j : X) : constantCoeff (hessian B i j) ∈ K := by
    have h_adj := origin_hessian_adjoint B a (-a) i j
    simp only [Pi.neg_apply, sub_neg_eq_add] at h_adj
    -- Compute `constantCoeff (hessian (poincare B a 1 / poincare B 1 (-a)) (0, i) (1, j))` from `R_K`.
    set U : (MvPowerSeries (Fin 2 × X) ℂ)ˣ := poincare B a 1 / poincare B 1 (-a)
    have hR0 : constantCoeff R_K = 1 := by
      apply K.val.injective
      change K.val.toRingHom (constantCoeff R_K) = 1
      rw [← constantCoeff_map, ← hR]
      change constantCoeff ((poincare B a 1 / poincare B 1 (-a) : (MvPowerSeries (Fin 2 × X) ℂ)ˣ) :
        MvPowerSeries (Fin 2 × X) ℂ) = 1
      have h_mul : constantCoeff (poincare B a 1 / poincare B 1 (-a) : MvPowerSeries (Fin 2 × X) ℂ) *
          constantCoeff (poincare B 1 (-a) : MvPowerSeries (Fin 2 × X) ℂ) =
          constantCoeff (poincare B a 1 : MvPowerSeries (Fin 2 × X) ℂ) := by
        rw [← map_mul]; exact congrArg (fun u : (MvPowerSeries (Fin 2 × X) ℂ)ˣ ↦ constantCoeff (u : MvPowerSeries (Fin 2 × X) ℂ))
          (div_mul_cancel (poincare B a 1) (poincare B 1 (-a)))
      have h_p (u v : X → ℂ) : constantCoeff (poincare B u v : MvPowerSeries (Fin 2 × X) ℂ) = 1 := by
        have hm := congrArg (fun w : (MvPowerSeries (Fin 2 × X) ℂ)ˣ ↦ constantCoeff (w : MvPowerSeries (Fin 2 × X) ℂ))
          (div_mul_cancel (pullUnit ![u, v] B) (pullUnit ![u, 0] B * pullUnit ![0, v] B))
        have h_pu (c : Fin 2 → X → ℂ) : constantCoeff ((pullUnit c B : (MvPowerSeries (Fin 2 × X) ℂ)ˣ) :
            MvPowerSeries (Fin 2 × X) ℂ) = 1 := by
          change constantCoeff (pull c (B : MvPowerSeries X ℂ)) = 1
          rw [origin_pull, hB0]
        rw [Units.val_mul, Units.val_mul, map_mul, map_mul, h_pu, h_pu, h_pu, mul_one, mul_one] at hm
        exact hm
      rw [h_p, h_p, mul_one] at h_mul
      exact h_mul
    have hR_unit : IsUnit R_K :=
      MvPowerSeries.isUnit_iff_constantCoeff.2 (by rw [hR0]; exact isUnit_one)
    have hU_eq : U = Units.map (MvPowerSeries.map K.val.toRingHom).toMonoidHom hR_unit.unit := by
      apply Units.ext
      exact hR
    have h_hess_U_mem : constantCoeff (hessian U (0, i) (1, j)) ∈ K := by
      have h_grad : gradient U (0, i) = (gradient hR_unit.unit (0, i)).map K.val.toRingHom := by
        simp only [gradient, hU_eq, map_mul, New.map_pderiv]
        rfl
      have h_hs : hessian U (0, i) (1, j) = (hessian hR_unit.unit (0, i) (1, j)).map K.val.toRingHom := by
        rw [hessian, hessian, h_grad, New.map_pderiv]
      rw [h_hs, constantCoeff_map]
      exact (constantCoeff (hessian hR_unit.unit (0, i) (1, j))).2
    have h_eq : constantCoeff (hessian B i j) =
        (a i + a j)⁻¹ * constantCoeff (hessian U (0, i) (1, j)) := by
      rw [h_adj]
      field_simp [ha_ne i j]
    rw [h_eq]
    exact mul_mem (inv_mem (add_mem (haK i) (haK j))) h_hess_U_mem
  -- Step 2: Express `constantCoeff (hessian B i j)` in terms of `coeff (single i 1 + single j 1) B`.
  have h_hess_formula (i j : X) :
      constantCoeff (hessian B i j) =
        (if i = j then 2 else 1) * coeff (Finsupp.single i 1 + Finsupp.single j 1) (B : MvPowerSeries X ℂ) -
        coeff (Finsupp.single i 1) (B : MvPowerSeries X ℂ) *
          coeff (Finsupp.single j 1) (B : MvPowerSeries X ℂ) := by
    have hinv0 : constantCoeff (↑B⁻¹ : MvPowerSeries X ℂ) = 1 := by
      have h1 := congrArg constantCoeff B.inv_mul
      rw [map_mul, map_one, hB0, mul_one] at h1
      exact h1
    have hinv1 (x : X) : coeff (Finsupp.single x 1) (↑B⁻¹ : MvPowerSeries X ℂ) =
        -coeff (Finsupp.single x 1) (B : MvPowerSeries X ℂ) := by
      have h1 := congrArg (coeff (Finsupp.single x 1)) B.inv_mul
      rw [coeff_one, ite_eq_right (Finsupp.single_ne_zero.2 one_ne_zero), coeff_mul] at h1
      have h_anti : Finset.HasAntidiagonal.antidiagonal (Finsupp.single x 1) =
          {(0, Finsupp.single x 1), (Finsupp.single x 1, 0)} := by
        ext ⟨u, v⟩
        simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq]
        constructor
        · intro huv
          have hdeg : u.degree + v.degree = 1 := by rw [← map_add, huv]; simp
          by_cases hu0 : u.degree = 0
          · left
            have huz : u = 0 := (Finsupp.degree_eq_zero_iff u).1 hu0
            rw [huz, zero_add] at huv; exact ⟨huz, huv⟩
          · right
            have hv0 : v.degree = 0 := by omega
            have hvz : v = 0 := (Finsupp.degree_eq_zero_iff v).1 hv0
            rw [hvz, add_zero] at huv; exact ⟨huv, hvz⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
      rw [h_anti, Finset.sum_pair (by simp)] at h1
      simp only [coeff_zero_eq_constantCoeff, hinv0, hB0, one_mul, mul_one] at h1
      linear_combination h1
    rw [hessian, gradient, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
    simp_rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]
    simp only [coeff_zero_eq_constantCoeff, hinv0, hinv1, Finsupp.coe_zero, Pi.zero_apply,
      Nat.cast_zero, zero_add, mul_one, one_mul, Finsupp.single_apply]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, Nat.cast_one]
      ring
    · simp only [hij, Ne.symm hij, ite_false, Nat.cast_zero, zero_add, mul_one, one_mul,
        add_comm (Finsupp.single j 1) (Finsupp.single i 1)]
      ring
  -- Step 3: Every `d` of degree 2 is `single i 1 + single j 1`.
  intro d hd
  have hd_ne : d ≠ 0 := fun h0 ↦ by simp [h0] at hd
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hd_ne
  have hi_pos : 1 ≤ d i := Nat.pos_of_ne_zero hi
  let d' : X →₀ ℕ := d - Finsupp.single i 1
  have hd_eq1 : d = d' + Finsupp.single i 1 := by
    ext x
    by_cases hx : x = i
    · subst hx; simp [d', Nat.sub_add_cancel hi_pos]
    · simp [d', hx]
  have hd'_deg : d'.degree = 1 := by
    have h1 := congrArg Finsupp.degree hd_eq1
    rw [map_add, Finsupp.degree_single, hd] at h1; omega
  have hd'_ne : d' ≠ 0 := fun h0 ↦ by simp [h0] at hd'_deg
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hd'_ne
  have hd'_eq : d' = Finsupp.single j 1 := by
    ext x
    by_cases hx : x = j
    · subst hx
      have hle : d' x ≤ d'.degree := by
        rw [Finsupp.degree_eq_sum]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)
      have hpos : 1 ≤ d' x := Nat.pos_of_ne_zero hj
      have : d' x = 1 := by omega
      simp [this]
    · have h2 : d' j + d' x ≤ d'.degree := by
        rw [Finsupp.degree_eq_sum, ← Finset.sum_pair (Ne.symm hx)]
        exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
      have hpos : 1 ≤ d' j := Nat.pos_of_ne_zero hj
      have : d' x = 0 := by omega
      simp [hx, this]
  have hd_pair : d = Finsupp.single i 1 + Finsupp.single j 1 := by
    rw [hd_eq1, hd'_eq, add_comm]
  rw [hd_pair]
  have hf := h_hess_formula i j
  have hsum_mem : (if i = j then (2 : ℂ) else 1) *
      coeff (Finsupp.single i 1 + Finsupp.single j 1) (B : MvPowerSeries X ℂ) ∈ K := by
    have h_eq : (if i = j then (2 : ℂ) else 1) *
        coeff (Finsupp.single i 1 + Finsupp.single j 1) (B : MvPowerSeries X ℂ) =
        constantCoeff (hessian B i j) +
        coeff (Finsupp.single i 1) (B : MvPowerSeries X ℂ) *
          coeff (Finsupp.single j 1) (B : MvPowerSeries X ℂ) := by
      linear_combination hf.symm
    rw [h_eq]
    exact add_mem (h_hess_K i j) (mul_mem (h_deg1 i) (h_deg1 j))
  by_cases hij : i = j
  · simp only [hij, ite_true] at hsum_mem
    have h_eq : coeff (Finsupp.single j 1 + Finsupp.single j 1) (B : MvPowerSeries X ℂ) =
        (2 : ℂ)⁻¹ * (2 * coeff (Finsupp.single j 1 + Finsupp.single j 1) (B : MvPowerSeries X ℂ)) := by
      ring
    rw [hij, h_eq]
    exact mul_mem (inv_mem (ofNat_mem K 2)) hsum_mem
  · simp only [hij, ite_false, one_mul] at hsum_mem
    exact hsum_mem

/-- **Combined doubling + CM-Rosati all-order descent (ZERO degree-2 hypothesis!):**
if `B : (MvPowerSeries X ℂ)ˣ` has `B 0 = 1`, satisfies `rescale 2 B = B ^ 4 * Q.map K.val`
(`Q ∈ K[[X]]`, `Q 0 = 1`) and ONE Rosati comparison `poincare B a 1 / poincare B 1 (-a) = R_K.map K.val`
(`a i ∈ K`, `a i + a j ≠ 0`), then **all** coefficients of `B` lie in `K`. -/
theorem exists_descend_of_doubling_and_rosati {K : IntermediateField ℚ ℂ}
    (B : (MvPowerSeries X ℂ)ˣ) (hB0 : constantCoeff (B : MvPowerSeries X ℂ) = 1)
    {Q : MvPowerSeries X K} (hQ0 : constantCoeff Q = 1)
    (hdbl : rescale (fun _ : X ↦ (2 : ℂ)) (B : MvPowerSeries X ℂ) =
      (B : MvPowerSeries X ℂ) ^ 4 * Q.map K.val.toRingHom)
    (a : X → ℂ) (haK : ∀ i : X, a i ∈ K) (ha_ne : ∀ i j : X, a i + a j ≠ 0)
    (R_K : MvPowerSeries (Fin 2 × X) K)
    (hR : (poincare B a 1 / poincare B 1 (-a) : (MvPowerSeries (Fin 2 × X) ℂ)ˣ) =
      R_K.map K.val.toRingHom) :
    ∃ B_K : MvPowerSeries X K, B_K.map K.val.toRingHom = (B : MvPowerSeries X ℂ) :=
  exists_descend_of_doubling_and_hessian hB0 hQ0 hdbl
    (coeff_deg2_mem_K_of_rosati_comparison B hB0
      (coeff_deg1_mem_K_of_doubling hB0 hQ0 hdbl) a haK ha_ne R_K hR)

end DoublingRosatiDescent

/-! ### Section 2: Geometric Descent on Abelian Schemes & Field 1 (`frame_one`) from 1st-Order Tangents -/

section SchemeTangentDescent

open CategoryTheory AlgebraicGeometry CommRingCat CartesianMonoidalCategory PointFn
open NumberField ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped MonoidalCategory

/-- **Additivity of the Taylor point for any holomorphic additive map into an abelian scheme**
(generalizing `EtaleMatchedPoint.taylorPoint_add` off `Uniformisation` / `ValuativeArc` so it
applies directly to `SignedCharts.expMap` and host CM abelian schemes over `Spec (𝓞 K)`). -/
theorem taylorPoint_add_of_addHom {X O : Type} [Fintype X] [CommRing O]
    {A : Over (Spec (CommRingCat.of O))} [IsAbelianScheme A]
    {b : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of O)}
    (e : (X → ℂ) →+ (Over.mk b ⟶ A))
    (he : ∀ z : X → ℂ, HolomorphicAt (fun w ↦ (e w).left) z)
    {x : Spec (CommRingCat.of (MvPowerSeries X ℂ)) ⟶ A.left}
    (hx : IsTaylorPoint (fun w ↦ (e w).left) x)
    {bC : Spec (CommRingCat.of (MvPowerSeries (Fin 2 × X) ℂ)) ⟶ Spec (CommRingCat.of O)}
    (x₁ x₂ : Over.mk bC ⟶ A)
    (h₁ : x₁.left = specMap (pull fun (k : Fin 2) (_ : X) ↦ if k = 0 then (1 : ℂ) else 0).toRingHom ≫ x)
    (h₂ : x₂.left = specMap (pull fun (k : Fin 2) (_ : X) ↦ if k = 1 then (1 : ℂ) else 0).toRingHom ≫ x) :
    specMap (pull fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ)).toRingHom ≫ x = (x₁ + x₂).left := by
  let E (k : Fin 2) (w : Fin 2 × X → ℂ) : Over.mk b ⟶ A := e fun i ↦ w (k, i)
  let Φ (w : Fin 2 × X → ℂ) : Spec (CommRingCat.of ℂ) ⟶ (A ⊗ A).left := (lift (E 0 w) (E 1 w)).left
  have hfst (w : Fin 2 × X → ℂ) : Φ w ≫ (fst A A).left = (E 0 w).left := by
    rw [← Over.comp_left, lift_fst]
  have hsnd (w : Fin 2 × X → ℂ) : Φ w ≫ (snd A A).left = (E 1 w).left := by
    rw [← Over.comp_left, lift_snd]
  have hol (k : Fin 2) : HolomorphicAt (fun w : Fin 2 × X → ℂ ↦ (e fun i ↦ w (k, i)).left) 0 :=
    (he 0).comp (g := fun w : Fin 2 × X → ℂ ↦ fun i ↦ w (k, i)) (v₀ := 0)
      (((ContinuousLinearMap.pi fun i : X ↦ ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Fin 2 × X ↦ ℂ) (k, i)).analyticAt 0).congr
        (.of_forall fun w ↦ funext fun i ↦ rfl))
  have H : IsPullback (fst A A).left (snd A A).left A.hom A.hom :=
    IsPullback.of_hasPullback A.hom A.hom
  have hΦ : HolomorphicAt Φ 0 :=
    HasGermAt.of_isPullback H
      ((funext fun w ↦ hfst w : (fun w ↦ Φ w ≫ (fst A A).left) = _) ▸ hol 0)
      ((funext fun w ↦ hsnd w : (fun w ↦ Φ w ≫ (snd A A).left) = _) ▸ hol 1)
  obtain ⟨P, hP⟩ := exists_isTaylorPoint Φ hΦ
  have h_sel (k : Fin 2) (w : Fin 2 × X → ℂ) :
      (fun i : X ↦ ∑ k' : Fin 2, (if k' = k then (1 : ℂ) else 0) * w (k', i)) =
        fun i ↦ w (k, i) := by
    funext i; simp [ite_mul]
  have hP₁ : P ≫ (fst A A).left = x₁.left := by
    rw [h₁]
    refine IsTaylorPoint.unique ?_ (hx.pull _)
    have h := hP.comp_hom (fst A A).left
    have h_eq : (fun w ↦ Φ w ≫ (fst A A).left) = fun w : Fin 2 × X → ℂ ↦
        (e fun i ↦ ∑ k' : Fin 2, (if k' = 0 then (1 : ℂ) else 0) * w (k', i)).left :=
      funext fun w ↦ by rw [hfst, h_sel]
    rwa [h_eq] at h
  have hP₂ : P ≫ (snd A A).left = x₂.left := by
    rw [h₂]
    refine IsTaylorPoint.unique ?_ (hx.pull _)
    have h := hP.comp_hom (snd A A).left
    have h_eq : (fun w ↦ Φ w ≫ (snd A A).left) = fun w : Fin 2 × X → ℂ ↦
        (e fun i ↦ ∑ k' : Fin 2, (if k' = 1 then (1 : ℂ) else 0) * w (k', i)).left :=
      funext fun w ↦ by rw [hsnd, h_sel]
    rwa [h_eq] at h
  rw [← comp_add_left_eq_add x₁ x₂ P hP₁ hP₂]
  refine IsTaylorPoint.unique (hx.pull _) ?_
  have h := hP.comp_hom (AddMonObj.add : A ⊗ A ⟶ A).left
  have h_eq : (fun w ↦ Φ w ≫ (AddMonObj.add : A ⊗ A ⟶ A).left) = fun w : Fin 2 × X → ℂ ↦
      (e fun i ↦ ∑ k' : Fin 2, (1 : ℂ) * w (k', i)).left := by
    funext w
    have h_sum : (fun i : X ↦ ∑ k' : Fin 2, (1 : ℂ) * w (k', i)) =
        (fun i ↦ w (0, i)) + (fun i ↦ w (1, i)) := by
      funext i; simp [Fin.sum_univ_two]
    rw [h_sum]
    change (lift (E 0 w) (E 1 w) ≫ AddMonObj.add).left = (e ((fun i ↦ w (0, i)) + fun i ↦ w (1, i))).left
    rw [map_add]
    rfl
  rwa [h_eq] at h

/-- **Comparison of a complex formal point and a `K`-rational formal point along étale coordinates.** -/
lemma comp_eq_comp_of_coords_K {σ τ Y O : Type} [CommRing O] (α : O →+* ℂ)
    {K : IntermediateField ℚ ℂ} {S : Scheme.{0}}
    {f : S ⟶ Spec (CommRingCat.of O)} {V : S.Opens} {z : Y → Γ(S, V)}
    (hV : IsAffineOpen V) (hz : IsEtaleChart f V z)
    {x : Spec (CommRingCat.of (MvPowerSeries σ ℂ)) ⟶ S}
    (hx_f : x ≫ f = specMap ((C (σ := σ) (R := ℂ)).comp α))
    (hx_V : LandsIn x V)
    {J : Spec (CommRingCat.of (MvPowerSeries τ K)) ⟶ S} {β : O →+* K}
    (hβ : ∀ a : O, K.val (β a) = α a)
    (hJ_f : J ≫ f = specMap ((C (σ := τ) (R := K)).comp β))
    (hJ_V : LandsIn J V)
    (h_const : specMap (constantCoeff (σ := σ) (R := ℂ)) ≫ x =
      specMap K.val.toRingHom ≫ specMap (constantCoeff (σ := τ) (R := K)) ≫ J)
    (ρ : MvPowerSeries τ K →+* MvPowerSeries σ ℂ)
    (hρ_C : ∀ c : K, ρ (C c) = C (K.val c))
    (hρ_const : ∀ F : MvPowerSeries τ K, constantCoeff (ρ F) = K.val (constantCoeff F))
    (h_coords : ∀ y, ρ (ofSection (z y) _ J) = ofSection (z y) _ x) :
    x = specMap ρ ≫ J := by
  let b : CommRingCat.of O ⟶ CommRingCat.of ℂ := CommRingCat.ofHom α
  let x₀ : Spec (CommRingCat.of ℂ) ⟶ S := specMap (constantCoeff (σ := σ) (R := ℂ)) ≫ x
  have hx₀ : x₀ ≫ f = Spec.map b := by
    change (specMap (constantCoeff (σ := σ) (R := ℂ)) ≫ x) ≫ f = _
    rw [Category.assoc, hx_f, ← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ by simp [b]))
  have h₀ : LandsIn x₀ V := hx_V.comp _
  have h_val (y : Y) : ofSection (z y) _ x₀ = constantCoeff (ofSection (z y) _ x) := by
    change ofSection (z y) _ (specMap (constantCoeff (σ := σ) (R := ℂ)) ≫ x) = _
    exact isRegularOn_ofSection (z y) (ofHom (constantCoeff (σ := σ) (R := ℂ))) x hx_V
  obtain ⟨_, -, h_unique⟩ := existsUnique_formalPoint_of_coords hV hz hx₀ h₀
    (fun y ↦ ofSection (z y) _ x) fun y ↦ (h_val y).symm
  refine (h_unique x ⟨?_, hx_V, fun _ ↦ rfl, rfl⟩).trans
    (h_unique (specMap ρ ≫ J) ⟨?_, hJ_V.comp _, fun y ↦ ?_, ?_⟩).symm
  · rw [hx_f]; rfl
  · rw [Category.assoc, hJ_f, ← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ by simp [b, hρ_C, hβ]))
  · exact (isRegularOn_ofSection (z y) (ofHom ρ) J hJ_V).trans (h_coords y)
  · change specMap (constantCoeff (σ := σ) (R := ℂ)) ≫ specMap ρ ≫ J =
      specMap (constantCoeff (σ := σ) (R := ℂ)) ≫ x
    rw [h_const, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    refine congrArg (· ≫ J) (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun F ↦ ?_)))
    simp [hρ_const]

/-- **All-order formal point & coordinate descent over `K` from 1st-order tangent derivatives alone:**
on ANY abelian scheme `A` over `Spec (𝓞 K)` (`K : IntermediateField ℚ ℂ`) with a holomorphic
additive map `e : (X → ℂ) →+ (Over.mk (complexBase K.val.toRingHom) ⟶ A)` and an affine étale
chart `(V, z)` at `x₀ = specMap (algebraMap (𝓞 K) K) ≫ 0`, assuming ONLY that the **first-order
derivatives** `deriv (fun c ↦ z y (e (c • Pi.single i 1)).left) 0` lie in `K`, constructs:
1. the Taylor point `x : Spec ℂ[[X]] ⟶ A.left` of `e`,
2. the `K`-rational coordinate series `l : Y → MvPowerSeries X K` (`(l y).map K.val = z y (x)`),
3. the `K`-rational formal point `x_K : Spec K[[X]] ⟶ A.left` satisfying
   `specMap (MvPowerSeries.map K.val.toRingHom) ≫ x_K = x`! -/
theorem exists_formalPoint_descent_of_firstOrderTangent
    {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {K : IntermediateField ℚ ℂ}
    {A : Over (Spec (CommRingCat.of (𝓞 K)))} [IsAbelianScheme A]
    (e : (X → ℂ) →+ (Over.mk (complexBase K.val.toRingHom) ⟶ A))
    (he : ∀ z : X → ℂ, HolomorphicAt (fun w ↦ (e w).left) z)
    {V : A.left.Opens} (hV : IsAffineOpen V)
    {z : Y → Γ(A.left, V)} (hz : IsEtaleChart A.hom V z)
    (h0_V : LandsIn (specMap (algebraMap (𝓞 K) K) ≫ (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K)))) ⟶ A).left) V)
    (h_tan : ∀ (i : X) (y : Y),
      deriv (fun c : ℂ ↦ ofSection (z y) (CommRingCat.of ℂ) (e (c • Pi.single i 1)).left) 0 ∈ K) :
    ∃ (x : Spec (CommRingCat.of (MvPowerSeries X ℂ)) ⟶ A.left)
      (x_K : Spec (CommRingCat.of (MvPowerSeries X K)) ⟶ A.left)
      (l : Y → MvPowerSeries X K),
      IsTaylorPoint (fun w ↦ (e w).left) x ∧
      x_K ≫ A.hom = specMap ((C (σ := X) (R := K)).comp (algebraMap (𝓞 K) K)) ∧
      LandsIn x_K V ∧
      specMap (constantCoeff (σ := X) (R := K)) ≫ x_K =
        specMap (algebraMap (𝓞 K) K) ≫ (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K)))) ⟶ A).left ∧
      specMap (MvPowerSeries.map K.val.toRingHom) ≫ x_K = x ∧
      (∀ y, (l y).map K.val.toRingHom = ofSection (z y) _ x) ∧
      (∀ (y : Y) (v : X → ℂ),
        rename (fun _ : X ↦ ()) (rescale v ((l y).map K.val.toRingHom)) =
          taylorAtZero fun c : ℂ ↦ ofSection (z y) (CommRingCat.of ℂ) (e (c • v)).left) := by
  let α_K : 𝓞 K →+* ℂ := K.val.toRingHom.comp (algebraMap (𝓞 K) K)
  let x₀ : Spec (CommRingCat.of K) ⟶ A.left :=
    specMap (algebraMap (𝓞 K) K) ≫ (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K)))) ⟶ A).left
  have hx₀_f : x₀ ≫ A.hom = specMap (algebraMap (𝓞 K) K) := by
    change (specMap (algebraMap (𝓞 K) K) ≫ (0 : 𝟙_ _ ⟶ A).left) ≫ A.hom = _
    rw [Category.assoc, show (0 : 𝟙_ _ ⟶ A).left ≫ A.hom = 𝟙 _ from Over.w (0 : 𝟙_ _ ⟶ A)]
    exact Category.comp_id _
  have he0 : (e 0).left = specMap K.val.toRingHom ≫ x₀ := by
    have h0 : (e 0).left = complexBase K.val.toRingHom ≫ (0 : 𝟙_ _ ⟶ A).left := by
      let π : Over.mk (complexBase K.val.toRingHom) ⟶ Over.mk (𝟙 _) :=
        Over.homMk (complexBase K.val.toRingHom)
      have h : π ≫ (0 : Over.mk (𝟙 _) ⟶ A) = 0 := New.comp_zero π
      change (e 0).left = (π ≫ (0 : Over.mk (𝟙 _) ⟶ A)).left
      rw [map_zero, h]
    rw [h0]
    change complexBase K.val.toRingHom ≫ (0 : 𝟙_ _ ⟶ A).left =
      specMap K.val.toRingHom ≫ specMap (algebraMap (𝓞 K) K) ≫ (0 : 𝟙_ _ ⟶ A).left
    rw [← Category.assoc, complexBase, specMap, specMap, specMap, ← Spec.map_comp]
    rfl
  have h0_V_ℂ : LandsIn (e 0).left V := he0 ▸ h0_V.comp _
  -- Step 1: Complex Taylor point `x` of `e`.
  obtain ⟨x, hx⟩ := exists_isTaylorPoint (fun w ↦ (e w).left) (he 0)
  have hx_V : LandsIn x V := (hx h0_V_ℂ).1
  have hx_f : x ≫ A.hom = specMap ((C (σ := X) (R := ℂ)).comp α_K) := by
    rw [hx.comp_eq_of_forall (f := A.hom) (b := complexBase K.val.toRingHom) fun w ↦ Over.w (e w)]
    change specMap _ ≫ specMap _ = specMap _
    rw [← Spec.map_comp]
    rfl
  have hx_const : specMap (constantCoeff (σ := X) (R := ℂ)) ≫ x = (e 0).left := hx.constantCoeff_comp
  -- Step 2: Universal formal point `I_K` over `K` along `(V, z)` and formal group law `G_K`.
  obtain ⟨I_K, ⟨hIK_f, hIK_V, hIK_coords, hIK_const⟩, -⟩ :=
    existsUnique_formalPoint (ι := Y) hV hz hx₀_f h0_V
  let cz (y : Y) : K := ofSection (z y) _ x₀
  let L (y : Y) : MvPowerSeries X ℂ := ofSection (z y) _ x - C (K.val (cz y))
  have hL0 (y : Y) : constantCoeff (L y) = 0 := by
    have hc1 : constantCoeff (ofSection (z y) _ x) = ofSection (z y) _ (e 0).left := by
      rw [← hx_const]
      exact (isRegularOn_ofSection (z y) (ofHom (constantCoeff (σ := X) (R := ℂ))) x hx_V).symm
    have hc2 : ofSection (z y) _ (e 0).left = K.val (cz y) := by
      rw [he0]
      exact isRegularOn_ofSection (z y) (ofHom K.val.toRingHom) x₀ h0_V
    dsimp only [L]
    rw [map_sub, constantCoeff_C, hc1, hc2, sub_self]
  -- Two copies of `x` and `I_K`, and the formal group law `G_K` over `K`.
  let aC (k : Fin 2) : Fin 2 → X → ℂ := fun k' _ ↦ if k' = k then 1 else 0
  let aK (k : Fin 2) : Fin 2 → Y → K := fun k' _ ↦ if k' = k then 1 else 0
  let bC : Spec (CommRingCat.of (MvPowerSeries (Fin 2 × X) ℂ)) ⟶ Spec (CommRingCat.of (𝓞 K)) :=
    specMap ((C (σ := Fin 2 × X) (R := ℂ)).comp α_K)
  let bK : Spec (CommRingCat.of (MvPowerSeries (Fin 2 × Y) K)) ⟶ Spec (CommRingCat.of (𝓞 K)) :=
    specMap ((C (σ := Fin 2 × Y) (R := K)).comp (algebraMap (𝓞 K) K))
  have hxk (k : Fin 2) : (specMap (pull (aC k)).toRingHom ≫ x) ≫ A.hom = bC := by
    rw [Category.assoc, hx_f, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ pull_C _ _))
  let x' (k : Fin 2) : Over.mk bC ⟶ A := Over.homMk (specMap (pull (aC k)).toRingHom ≫ x) (hxk k)
  have hIKk (k : Fin 2) : (specMap (pull (aK k)).toRingHom ≫ I_K) ≫ A.hom = bK := by
    rw [Category.assoc, hIK_f, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ pull_C _ _))
  let IK' (k : Fin 2) : Over.mk bK ⟶ A := Over.homMk (specMap (pull (aK k)).toRingHom ≫ I_K) (hIKk k)
  let sumIK : Spec (CommRingCat.of (MvPowerSeries (Fin 2 × Y) K)) ⟶ A.left := (IK' 0 + IK' 1).left
  let G_K (y : Y) : MvPowerSeries (Fin 2 × Y) K := ofSection (z y) _ sumIK - C (cz y)
  have hblock (v : Fin 2 × Y) : constantCoeff (block L v) = 0 :=
    (origin_pull _ _).trans (hL0 v.2)
  let ρ₂ : MvPowerSeries (Fin 2 × Y) K →+* MvPowerSeries (Fin 2 × X) ℂ :=
    (substAlgHom (hasSubst_of_constantCoeff_zero hblock)).toRingHom.comp
      (MvPowerSeries.map K.val.toRingHom)
  have hρ₂_apply (F : MvPowerSeries (Fin 2 × Y) K) :
      ρ₂ F = (F.map K.val.toRingHom).subst (block L) :=
    substAlgHom_apply (hasSubst_of_constantCoeff_zero hblock) (F.map K.val.toRingHom)
  have hρ₂_C (c : K) : ρ₂ (C c) = C (K.val c) := by simp [ρ₂, map_C, subst_C]
  have hρ₂_const (F : MvPowerSeries (Fin 2 × Y) K) :
      constantCoeff (ρ₂ F) = K.val (constantCoeff F) := by
    rw [hρ₂_apply, constantCoeff_subst_centered hblock, constantCoeff_map]
    rfl
  have h_i (k : Fin 2) : (x' k).left = specMap (ρ₂.comp (pull (aK k)).toRingHom) ≫ I_K := by
    refine comp_eq_comp_of_coords_K α_K hV hz (Over.w (x' k)) (hx_V.comp _) (fun _ ↦ rfl) hIK_f hIK_V
      ?_ _ (fun c ↦ by change ρ₂ (pull (aK k) (C c)) = _; rw [pull_C, hρ₂_C])
      (fun F ↦ by change constantCoeff (ρ₂ (pull (aK k) F)) = _; rw [hρ₂_const, origin_pull])
      fun y ↦ ?_
    · have h1 : specMap (constantCoeff (σ := Fin 2 × X) (R := ℂ)) ≫ (x' k).left =
          specMap (constantCoeff (σ := X) (R := ℂ)) ≫ x := by
        change specMap _ ≫ specMap _ ≫ x = _
        rw [← Category.assoc, ← Spec.map_comp]
        exact congrArg (· ≫ x) (congrArg Spec.map
          (CommRingCat.hom_ext (RingHom.ext fun F ↦ origin_pull _ F)))
      rw [h1, hx_const, he0, hIK_const]
    · change ρ₂ (pull (aK k) (ofSection (z y) _ I_K)) =
        ofSection (z y) _ (specMap (pull (aC k)).toRingHom ≫ x)
      rw [hIK_coords, map_add, pull_C, pull_X_single, map_add, hρ₂_C,
        isRegularOn_ofSection (z y) (ofHom (pull (aC k)).toRingHom) x hx_V]
      have hρ₂_X : ρ₂ (MvPowerSeries.X (k, y)) = block L (k, y) := by
        rw [hρ₂_apply, map_X, subst_X (hasSubst_of_constantCoeff_zero hblock)]
      rw [hρ₂_X]
      change C (K.val (cz y)) + pull (aC k) (ofSection (z y) _ x - C (K.val (cz y))) =
        pull (aC k) (ofSection (z y) _ x)
      rw [map_sub, pull_C]
      ring
  let H_K : Over.mk bC ⟶ Over.mk bK :=
    Over.homMk (specMap ρ₂) (by
      change specMap ρ₂ ≫ specMap _ = specMap _
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ hρ₂_C _)))
  have h_ii (k : Fin 2) : x' k = H_K ≫ IK' k := by
    ext
    change (x' k).left = specMap ρ₂ ≫ specMap (pull (aK k)).toRingHom ≫ I_K
    rw [h_i k, ← Category.assoc, ← Spec.map_comp]
    rfl
  have h_add_x : specMap (pull fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ)).toRingHom ≫ x =
      (x' 0 + x' 1).left := taylorPoint_add_of_addHom e he hx (x' 0) (x' 1) rfl rfl
  have h_star : specMap (pull fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ)).toRingHom ≫ x =
      specMap ρ₂ ≫ sumIK := by
    rw [h_add_x, h_ii 0, h_ii 1, ← comp_add]
    rfl
  have hsum_V : LandsIn sumIK V := by
    refine landsIn_of_constantCoeff ?_
    let C0 : Over.mk (specMap (algebraMap (𝓞 K) K)) ⟶ Over.mk bK :=
      Over.homMk (specMap (constantCoeff (σ := Fin 2 × Y) (R := K))) (by
        change specMap _ ≫ specMap _ = specMap _
        rw [← Spec.map_comp]
        exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ by simp)))
    have h0left : (0 : Over.mk (specMap (algebraMap (𝓞 K) K)) ⟶ A).left = x₀ := by
      have h := congrArg (fun k ↦ k.left) (comp_zero (toUnit (Over.mk (specMap (algebraMap (𝓞 K) K)))) :
        toUnit _ ≫ (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K)))) ⟶ A) = 0)
      exact h.symm
    have hC0 (k : Fin 2) : C0 ≫ IK' k = 0 := by
      ext
      change specMap _ ≫ specMap (pull (aK k)).toRingHom ≫ I_K =
        (0 : Over.mk (specMap (algebraMap (𝓞 K) K)) ⟶ A).left
      rw [← Category.assoc, ← Spec.map_comp, h0left, ← hIK_const]
      exact congrArg (· ≫ I_K) (congrArg Spec.map
        (CommRingCat.hom_ext (RingHom.ext fun F ↦ origin_pull _ F)))
    change LandsIn (C0 ≫ (IK' 0 + IK' 1)).left V
    rw [comp_add, hC0, hC0, add_zero, h0left]
    exact h0_V
  have h_addition (y : Y) : pull (fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ)) (L y) =
      ((G_K y).map K.val.toRingHom).subst (block L) := by
    have e1 : ((G_K y).map K.val.toRingHom).subst (block L) = ρ₂ (G_K y) := (hρ₂_apply _).symm
    have e2 : ρ₂ (ofSection (z y) _ sumIK) =
        pull (fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ)) (ofSection (z y) _ x) := by
      calc ρ₂ (ofSection (z y) _ sumIK)
          = ofSection (z y) _ (specMap ρ₂ ≫ sumIK) :=
              (isRegularOn_ofSection (z y) (ofHom ρ₂) sumIK hsum_V).symm
        _ = ofSection (z y) _ (specMap (pull fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ)).toRingHom ≫ x) :=
              congrArg (ofSection (z y) _) h_star.symm
        _ = pull (fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ)) (ofSection (z y) _ x) :=
              isRegularOn_ofSection (z y) (ofHom (pull fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ)).toRingHom) x hx_V
    rw [e1]
    change pull (fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ)) (ofSection (z y) _ x - C (K.val (cz y))) =
      ρ₂ (ofSection (z y) _ sumIK - C (cz y))
    rw [map_sub, map_sub, pull_C, hρ₂_C, e2]
  -- Step 3: Check 1st-order tangent condition `coeff (single i 1) (L y) ∈ K`.
  have h_tan_L (i : X) (y : Y) : coeff (Finsupp.single i 1) (L y) ∈ K := by
    have h_line := (hx h0_V_ℂ).2 (ofSection (z y)) (isRegularOn_ofSection (z y)) (Pi.single i (1 : ℂ))
    have h_c1 := congrArg (PowerSeries.coeff 1) h_line
    rw [coeff_taylorAtZero, Nat.factorial_one, Nat.cast_one, div_one, iteratedDeriv_one] at h_c1
    have h_lhs : PowerSeries.coeff 1 (alongLine (Pi.single i (1 : ℂ)) (ofSection (z y) _ x)) =
        coeff (Finsupp.single i 1) (L y) := by
      have h_sub : coeff (Finsupp.single i 1) (L y) = coeff (Finsupp.single i 1) (ofSection (z y) _ x) := by
        simp [L, coeff_C, Finsupp.single_ne_zero.2 one_ne_zero]
      rw [h_sub]
      change coeff (Finsupp.single () 1) (rename (fun _ : X ↦ ()) (rescale (Pi.single i (1 : ℂ))
          (ofSection (z y) _ x))) = _
      rw [show Finsupp.single () 1 = Finsupp.mapDomain (fun _ : X ↦ ()) (Finsupp.single i 1) by simp,
        coeff_rename]
      rw [Finset.sum_eq_single (Finsupp.single i 1)]
      · rw [coeff_rescale, Finsupp.prod_single_index (by simp), pow_one, Pi.single_eq_same, one_mul]
      · intro d hd hne
        have hdom : Finsupp.mapDomain (fun _ : X ↦ ()) d = Finsupp.single () 1 := by
          simpa using hd
        have hdeg : d.degree = 1 := by
          have h1 : (Finsupp.mapDomain (fun _ : X ↦ ()) d).degree = d.degree := by
            change (Finsupp.mapDomain (fun _ : X ↦ ()) d).sum (fun _ m ↦ m) = d.sum (fun _ m ↦ m)
            exact Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
          rw [← h1, hdom]; simp
        have hne0 : d ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hdeg; exact zero_ne_one hdeg
        obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hne0
        have hji : j ≠ i := by
          intro heq; subst heq; apply hne
          ext u
          by_cases hu : u = j
          · subst hu
            have hle : d u ≤ d.degree := by
              rw [Finsupp.degree_eq_sum]
              exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
            have hpos : 1 ≤ d u := Nat.pos_of_ne_zero hj
            have : d u = 1 := by omega
            simp [this]
          · have h2 : d j + d u ≤ d.degree := by
              rw [Finsupp.degree_eq_sum, ← Finset.sum_pair (Ne.symm hu)]
              exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
            have hpos : 1 ≤ d j := Nat.pos_of_ne_zero hj
            have : d u = 0 := by omega
            simp [hu, this]
        rw [coeff_rescale]
        have hprod0 : d.prod (fun s m ↦ (Pi.single (M := fun _ : X ↦ ℂ) i (1 : ℂ) s) ^ m) = 0 := by
          rw [Finsupp.prod]
          refine Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hj) ?_
          rw [Pi.single_eq_of_ne hji, zero_pow hj]
        rw [hprod0, zero_mul]
      · intro hnot; exfalso; apply hnot; simp
    rw [← h_lhs, h_c1]
    exact h_tan i y
  -- Step 4: Apply ODE descent `exists_descend_of_formalGroup_ode` to get `L_K` and `l`.
  obtain ⟨L_K, hLK⟩ := exists_descend_of_formalGroup_ode L hL0 G_K h_addition h_tan_L
  let l (y : Y) : MvPowerSeries X K := L_K y + C (cz y)
  have hl_map (y : Y) : (l y).map K.val.toRingHom = ofSection (z y) _ x := by
    simp only [l, map_add, map_C, hLK, L]
    change (ofSection (z y) _ x - C (K.val (cz y))) + C (K.val (cz y)) = _
    ring
  have hl_const (y : Y) : constantCoeff (l y) = cz y := by
    apply K.val.injective
    change K.val.toRingHom (constantCoeff (l y)) = K.val (cz y)
    rw [← constantCoeff_map, hl_map y]
    have hc1 : constantCoeff (ofSection (z y) _ x) = ofSection (z y) _ (e 0).left := by
      rw [← hx_const]
      exact (isRegularOn_ofSection (z y) (ofHom (constantCoeff (σ := X) (R := ℂ))) x hx_V).symm
    rw [hc1, he0]
    exact isRegularOn_ofSection (z y) (ofHom K.val.toRingHom) x₀ h0_V
  -- Step 5: Build `x_K` from `l` via `existsUnique_formalPoint_of_coords` and verify `specMap (map K.val) ≫ x_K = x`.
  obtain ⟨x_K, ⟨hxK_f, hxK_V, hxK_coords, hxK_const⟩, -⟩ :=
    existsUnique_formalPoint_of_coords hV hz hx₀_f h0_V l hl_const
  have hx_eq : specMap (MvPowerSeries.map K.val.toRingHom) ≫ x_K = x := by
    refine (comp_eq_comp_of_coords_K α_K hV hz hx_f hx_V (fun _ ↦ rfl) hxK_f hxK_V
      (by rw [hx_const, he0, hxK_const]) (MvPowerSeries.map K.val.toRingHom)
      (fun c ↦ map_C _ c) (fun F ↦ constantCoeff_map _ F)
      (fun y ↦ by rw [hxK_coords y, hl_map y])).symm
  refine ⟨x, x_K, l, hx, hxK_f, hxK_V, hxK_const, hx_eq, hl_map, fun y v ↦ ?_⟩
  rw [hl_map y]
  exact (hx h0_V_ℂ).2 (ofSection (z y)) (isRegularOn_ofSection (z y)) v

end SchemeTangentDescent

end New.MarkedFrame

/-! ### Section 2B: Field 1 (`frame_one`) Upgrade for `carbon-24`'s `GeneralThetaModel.lean` -/

namespace ERH.VacuumDescent.CubicalFibreModel

open CategoryTheory AlgebraicGeometry NumberField MvPowerSeries New New.Space New.MarkedFrame
open Filter CommRingCat
open scoped Topology MonoidalCategory

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}

/-- Shared helper: given a `K`-rational formal point `x_K` descending the Taylor point `x` of the
rescaled `chart.expMap`, constructs the `K`-rational doubling quotient `Q_K` (`Q_K 0 = 1`)
satisfying `rescale 2 B_norm = B_norm ^ 4 * Q_K.map K.val`. -/
private lemma exists_doubling_quotient_over_K {s : ℕ} {K : IntermediateField ℚ ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    (chart : SignedCharts K.val.toRingHom M (P.E s))
    (s_upper : P.Φ s → ℂ)
    (i : M.chart)
    (h0_i_K : LandsIn (specMap (algebraMap (𝓞 K) K) ≫ M.origin) (M.line.opens i))
    {x : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶ M.X}
    {x_K : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) K)) ⟶ M.X}
    (hx : IsTaylorPoint (fun w : P.Φ s → ℂ ↦ chart.point (fun y ↦ s_upper y.1 * w y.1)) x)
    (hxK_const : specMap (constantCoeff (σ := P.Φ s) (R := K)) ≫ x_K =
      specMap (algebraMap (𝓞 K) K) ≫ M.origin)
    (hx_eq : specMap (MvPowerSeries.map K.val.toRingHom) ≫ x_K = x)
    (B_norm : MvPowerSeries (P.Φ s) ℂ)
    (hB_norm : ∀ v : P.Φ s → ℂ, alongLine v B_norm =
      taylorAtZero fun c : ℂ ↦
        chart.basis (fun y ↦ s_upper y.1 * (c * v y.1)) i / chart.basis 0 i) :
    ∃ Q_K : MvPowerSeries (P.Φ s) K,
      constantCoeff Q_K = 1 ∧
      rescale (fun _ : P.Φ s ↦ (2 : ℂ)) B_norm = B_norm ^ 4 * Q_K.map K.val.toRingHom := by
  have hpt0 : chart.point 0 = specMap K.val.toRingHom ≫ (specMap (algebraMap (𝓞 K) K) ≫ M.origin) := by
    let π : Over.mk (complexBase K.val.toRingHom) ⟶ Over.mk (𝟙 _) :=
      Over.homMk (complexBase K.val.toRingHom)
    have h : π ≫ (0 : Over.mk (𝟙 _) ⟶ M.group) = 0 := New.comp_zero π
    have h1 : chart.point 0 = complexBase K.val.toRingHom ≫ M.origin := by
      change (chart.expMap 0).left = (π ≫ (0 : Over.mk (𝟙 _) ⟶ M.group)).left
      rw [map_zero, h]
    rw [h1]
    change complexBase K.val.toRingHom ≫ M.origin = _
    rw [← Category.assoc, complexBase, specMap, specMap, specMap, ← Spec.map_comp]
    rfl
  have hi : LandsIn (chart.point 0) (M.line.opens i) := hpt0 ▸ h0_i_K.comp _
  let scaleMap : (P.Φ s → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) :=
    ContinuousLinearMap.pi fun y : P.Φ s × Unit ↦ s_upper y.1 • ContinuousLinearMap.proj y.1
  let W2 : PointFn M.X := M.frame 2 (fun _ ↦ i, i)
  have h0_dbl_K : LandsIn (specMap (algebraMap (𝓞 K) K) ≫ M.origin)
      (((M.line.pow (2 ^ 2)).mul (M.line.pull (M.multiple 2)).inv).opens (fun _ ↦ i, i)) := by
    refine landsIn_inf.2 ⟨(landsIn_iInf _).2 fun _ ↦ h0_i_K, landsIn_preimage.2 ?_⟩
    have hmul0 : (specMap (algebraMap (𝓞 K) K) ≫ M.origin) ≫ M.multiple 2 =
        specMap (algebraMap (𝓞 K) K) ≫ M.origin := by
      have h0 : M.origin ≫ M.multiple 2 = M.origin := by
        change ((0 : 𝟙_ _ ⟶ M.group) ≫ (2 • 𝟙 M.group)).left = (0 : 𝟙_ _ ⟶ M.group).left
        rw [comp_nsmul, Category.comp_id, nsmul_zero]
      rw [Category.assoc, h0]
    rwa [hmul0]
  have hxK_dbl : LandsIn x_K
      (((M.line.pow (2 ^ 2)).mul (M.line.pull (M.multiple 2)).inv).opens (fun _ ↦ i, i)) :=
    landsIn_of_constantCoeff (hxK_const.symm ▸ h0_dbl_K)
  let w2_0 : K := W2 _ (specMap (algebraMap (𝓞 K) K) ≫ M.origin)
  let Q_K : MvPowerSeries (P.Φ s) K := C w2_0⁻¹ * W2 _ x_K
  have hw2_0_ne : w2_0 ≠ 0 := ((M.cubical 2).2 (fun _ ↦ i, i) _ _ h0_dbl_K).ne_zero
  have hQ0 : constantCoeff Q_K = 1 := by
    simp only [Q_K, map_mul, constantCoeff_C]
    have h1 : constantCoeff (W2 _ x_K) = w2_0 := by
      change constantCoeff (W2 _ x_K) = W2 _ (specMap (algebraMap (𝓞 K) K) ≫ M.origin)
      rw [← hxK_const]
      exact ((M.cubical 2).1.1 (fun _ ↦ i, i) (ofHom (constantCoeff (σ := P.Φ s) (R := K))) x_K hxK_dbl).symm
    rw [h1, inv_mul_cancel₀ hw2_0_ne]
  refine ⟨Q_K, hQ0, eq_of_forall_alongLine fun v ↦ ?_⟩
  have h_lhs : alongLine v (rescale (fun _ : P.Φ s ↦ (2 : ℂ)) B_norm) =
      chart.basisTaylor i (fun c ↦ 2 • scaleMap (c • v)) := by
    have h1 : alongLine v (rescale (fun _ : P.Φ s ↦ (2 : ℂ)) B_norm) = alongLine ((2 : ℂ) • v) B_norm := by
      simp only [alongLine, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        rescale_rescale]
      congr 2
    rw [h1, hB_norm ((2 : ℂ) • v), SignedCharts.basisTaylor]
    congr 1; funext c
    have h_arg : (fun y : P.Φ s × Unit ↦ s_upper y.1 * (c * ((2 : ℂ) • v) y.1)) =
        2 • scaleMap (c • v) := by
      ext y; simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, scaleMap,
        ContinuousLinearMap.pi_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply]
      ring
    rw [h_arg]
  have h_arc : IsTaylorArc (fun c : ℂ ↦ chart.point (scaleMap (c • v)))
      (specMap (alongLine v) ≫ x) := by
    intro U f hf hU
    have hU' : LandsIn (chart.point (fun y ↦ s_upper y.1 * (0 : P.Φ s → ℂ) y.1)) U := by
      have h0 : (fun y : P.Φ s × Unit ↦ s_upper y.1 * (0 : P.Φ s → ℂ) y.1) = 0 := by ext y; simp
      have h0' : scaleMap ((0 : ℂ) • v) = 0 := by simp
      rwa [h0, ← h0']
    refine ⟨(hx hU').1.comp _, ?_⟩
    rw [hf (ofHom (alongLine v)) x (hx hU').1]
    exact (hx hU').2 f hf v
  have h_w_an : AnalyticAt ℂ (fun c : ℂ ↦ scaleMap (c • v)) 0 := by
    have : (fun c : ℂ ↦ scaleMap (c • v)) = fun c ↦ c • scaleMap v :=
      funext fun c ↦ map_smul scaleMap c v
    rw [this]; fun_prop
  have h_dbl_line := chart.basisTaylor_double i hi h_w_an (by simp) h_arc
  have h_rhs : alongLine v (B_norm ^ 4 * Q_K.map K.val.toRingHom) =
      chart.basisTaylor i (fun c ↦ scaleMap (c • v)) ^ 4 *
        (PowerSeries.C (W2 _ (chart.point 0))⁻¹ * W2 _ (specMap (alongLine v) ≫ x)) := by
    rw [map_mul, map_pow, hB_norm v]
    congr 1
    have hQ_map : Q_K.map K.val.toRingHom = C (W2 _ (chart.point 0))⁻¹ * W2 _ x := by
      simp only [Q_K, map_mul, map_C, map_inv₀]
      have hW_x : (W2 _ x_K).map K.val.toRingHom = W2 _ x := by
        rw [← hx_eq]
        exact ((M.cubical 2).1.1 (fun _ ↦ i, i) (ofHom (MvPowerSeries.map K.val.toRingHom)) x_K hxK_dbl).symm
      have hW_0 : K.val.toRingHom w2_0 = W2 _ (chart.point 0) := by
        rw [hpt0]
        exact ((M.cubical 2).1.1 (fun _ ↦ i, i) (ofHom K.val.toRingHom) _ h0_dbl_K).symm
      rw [hW_x, hW_0]
    rw [hQ_map, map_mul, alongLine_C]
    congr 1
    exact ((M.cubical 2).1.1 (fun _ ↦ i, i) (ofHom (alongLine v)) x
      (hx_eq ▸ hxK_dbl.comp _)).symm
  rw [h_lhs, h_rhs]
  exact h_dbl_line

/-- **General-`k` Field 1(i) (`frame_one`) from 1st-order marked tangent derivatives + degree-2
Hessian (ELIMINATES ALL-ORDER `(l, hl)` AND `(B_K, hB_K)` from `GeneralThetaModel.lean:1883`!):**
given `M : CubicalFibreModel (Spec (𝓞 K))`, `S`, `chart : SignedCharts K.val M (P.E s)` with
`chart.sectionFunction S = a • entireTheta vacElem`, and an affine étale chart `(V, z)` at `0`
(`V ≤ M.line.opens i`) whose **1st-order directional derivatives** along `s_upper τ • e_τ` lie in
`K`, together with the degree-2 Taylor coefficients of `chart.basis (s_upper · w) i / chart.basis 0 i`
lying in `K`, proves `∃ F₁ : MvPowerSeries (P.Φ s × Unit) K, F₁.map K.val = a • V₁.jetSeriesPi s_upper vacElem`. -/
theorem exists_frame_one_of_signedCharts_firstOrderTangent {s : ℕ} {K : IntermediateField ℚ ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (chart : SignedCharts K.val.toRingHom M (P.E s))
    {a : ℂ} (hF : chart.sectionFunction S =
      a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem)
    (s_upper : P.Φ s → ℂ)
    (i : M.chart) (V : M.X.Opens) (hV : IsAffineOpen V) (hV_le : V ≤ M.line.opens i)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (z : ι → Γ(M.X, V)) (hz : IsEtaleChart M.group.hom V z)
    (h0_V : LandsIn (specMap (algebraMap (𝓞 K) K) ≫ M.origin) V)
    (h_tan : ∀ (τ : P.Φ s) (j : ι),
      deriv (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
        (chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0 ∈ K)
    (h_hess : ∀ B_norm : MvPowerSeries (P.Φ s) ℂ,
      (∀ v : P.Φ s → ℂ, alongLine v B_norm =
        taylorAtZero (fun c : ℂ ↦
          chart.basis (fun y ↦ s_upper y.1 * (c * v y.1)) i / chart.basis 0 i)) →
      ∀ d : P.Φ s →₀ ℕ, d.degree = 2 → coeff d B_norm ∈ K) :
    ∃ F₁ : MvPowerSeries (P.Φ s × Unit) K,
      F₁.map K.val.toRingHom =
        a • (stdSpace (P.E s) Unit).jetSeriesPi s_upper (stdSpace (P.E s) Unit).vacElem := by
  let scaleMap : (P.Φ s → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) :=
    ContinuousLinearMap.pi fun y : P.Φ s × Unit ↦ s_upper y.1 • ContinuousLinearMap.proj y.1
  let e_s : (P.Φ s → ℂ) →+ (Over.mk (complexBase K.val.toRingHom) ⟶ M.group) :=
    chart.expMap.comp scaleMap.toLinearMap.toAddMonoidHom
  have he_s_hol (w : P.Φ s → ℂ) : HolomorphicAt (fun u ↦ (e_s u).left) w :=
    (chart.holomorphic (scaleMap w)).comp (g := scaleMap) (v₀ := w) (scaleMap.analyticAt w)
  have h_tan' (τ : P.Φ s) (j : ι) :
      deriv (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
        (e_s (c • Pi.single τ (1 : ℂ))).left) 0 ∈ K := h_tan τ j
  obtain ⟨x, x_K, l, hx, hxK_f, hxK_V, hxK_const, hx_eq, hl_map, hl_read⟩ :=
    exists_formalPoint_descent_of_firstOrderTangent e_s he_s_hol hV hz h0_V h_tan'
  have hpt0 : chart.point 0 = specMap K.val.toRingHom ≫ (specMap (algebraMap (𝓞 K) K) ≫ M.origin) := by
    let π : Over.mk (complexBase K.val.toRingHom) ⟶ Over.mk (𝟙 _) :=
      Over.homMk (complexBase K.val.toRingHom)
    have h : π ≫ (0 : Over.mk (𝟙 _) ⟶ M.group) = 0 := New.comp_zero π
    have h1 : chart.point 0 = complexBase K.val.toRingHom ≫ M.origin := by
      change (chart.expMap 0).left = (π ≫ (0 : Over.mk (𝟙 _) ⟶ M.group)).left
      rw [map_zero, h]
    rw [h1]
    change complexBase K.val.toRingHom ≫ M.origin = _
    rw [← Category.assoc, complexBase, specMap, specMap, specMap, ← Spec.map_comp]
    rfl
  have hi : LandsIn (chart.point 0) (M.line.opens i) := hpt0 ▸ (h0_V.mono hV_le).comp _
  have hB_an : AnalyticAt ℂ (fun w : P.Φ s → ℂ ↦ chart.basis (scaleMap w) i / chart.basis 0 i) 0 :=
    ((chart.analytic 0 i hi).comp_of_eq (scaleMap.analyticAt 0) (map_zero scaleMap)).div_const
  obtain ⟨B_norm, hB_norm⟩ := exists_lineTaylor hB_an
  have hB0 : constantCoeff B_norm = 1 := by
    have h1 := congrArg PowerSeries.constantCoeff (hB_norm 0)
    rw [constantCoeff_alongLine, constantCoeff_taylorAtZero] at h1
    simp only [smul_zero, map_zero, div_self (chart.nonzero 0 i hi)] at h1
    exact h1
  obtain ⟨Q_K, hQ0, h_dbl⟩ :=
    exists_doubling_quotient_over_K chart s_upper i (h0_V.mono hV_le) hx hxK_const hx_eq B_norm hB_norm
  obtain ⟨B_norm_K, hB_norm_K⟩ := exists_descend_of_doubling_and_hessian hB0 hQ0 h_dbl
    (h_hess B_norm fun v ↦ hB_norm v)
  have hB0_mem_K : chart.basis 0 i ∈ K := by
    have h0_pull : LandsIn (specMap (algebraMap (𝓞 K) K)) ((M.line.pull M.origin).opens i) :=
      landsIn_preimage.2 (h0_V.mono hV_le)
    have hcb : complexBase K.val.toRingHom = specMap K.val.toRingHom ≫ specMap (algebraMap (𝓞 K) K) := by
      rw [complexBase, specMap, specMap, specMap, ← Spec.map_comp]; rfl
    have hrig := chart.rigidified i (hcb ▸ h0_pull.comp _)
    have hrig_val : M.rigidification i _ (complexBase K.val.toRingHom) =
        K.val (M.rigidification i _ (specMap (algebraMap (𝓞 K) K))) := by
      rw [hcb]
      exact M.rigidified.1.1 i (ofHom K.val.toRingHom) _ h0_pull
    have h_eq : chart.basis 0 i = (M.rigidification i _ (complexBase K.val.toRingHom))⁻¹ :=
      eq_inv_of_mul_eq_one_left hrig
    rw [h_eq, hrig_val]
    exact inv_mem (M.rigidification i _ (specMap (algebraMap (𝓞 K) K))).2
  let B_K : MvPowerSeries (P.Φ s) K := C ⟨chart.basis 0 i, hB0_mem_K⟩ * B_norm_K
  refine exists_frame_one_of_signedCharts_etaleChart hS chart hF s_upper i V hV hV_le z hz h0_V
    l hl_read B_K fun v ↦ ?_
  have hBK_map : B_K.map K.val.toRingHom = C (chart.basis 0 i) * B_norm := by
    dsimp only [B_K]
    rw [map_mul, map_C, hB_norm_K]
    rfl
  rw [hBK_map]
  change alongLine v (C (chart.basis 0 i) * B_norm) = _
  rw [map_mul, alongLine_C, hB_norm v, ← taylorAtZero_const]
  have h1 : AnalyticAt ℂ (fun c : ℂ ↦ chart.basis (scaleMap (c • v)) i / chart.basis 0 i) 0 := by
    have hline : AnalyticAt ℂ (fun c : ℂ ↦ c • v) 0 := by fun_prop
    exact hB_an.comp_of_eq hline (zero_smul ℂ v)
  rw [← taylorAtZero_mul analyticAt_const h1]
  congr 1; funext c
  have hne : chart.basis 0 i ≠ 0 := chart.nonzero 0 i hi
  change chart.basis 0 i * (chart.basis (fun y ↦ s_upper y.1 * (c * v y.1)) i / chart.basis 0 i) = _
  exact mul_div_cancel₀ _ hne

/-- **General-`k` Field 1(i) (`frame_one`) from 1st-order marked tangent derivatives + ONE algebraic
CM-Rosati comparison (ZERO all-order `l`, ZERO all-order `B_K`, ZERO degree-2 Hessian!):**
takes ONLY the 1st-order tangent derivatives `h_tan` + ONE Rosati comparison at
`a τ = P.hostEmb (P.placeRow s τ) P.rF` (automatically satisfying `a τ + a τ' ≠ 0`
for EVERY pair `τ, τ' : P.Φ s` because `Im(hostEmb ρ P.rF) = √(ρ δ) > 0`!). -/
theorem exists_frame_one_of_signedCharts_firstOrderTangent_rosati {s : ℕ} {K : IntermediateField ℚ ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (chart : SignedCharts K.val.toRingHom M (P.E s))
    {a : ℂ} (hF : chart.sectionFunction S =
      a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem)
    (s_upper : P.Φ s → ℂ)
    (i : M.chart) (V : M.X.Opens) (hV : IsAffineOpen V) (hV_le : V ≤ M.line.opens i)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (z : ι → Γ(M.X, V)) (hz : IsEtaleChart M.group.hom V z)
    (h0_V : LandsIn (specMap (algebraMap (𝓞 K) K) ≫ M.origin) V)
    (h_tan : ∀ (τ : P.Φ s) (j : ι),
      deriv (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
        (chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0 ∈ K)
    (h_rF_K : ∀ ρ : InfinitePlace k, P.hostEmb ρ P.rF ∈ K)
    (h_rosati : ∀ B_norm : (MvPowerSeries (P.Φ s) ℂ)ˣ,
      (∀ v : P.Φ s → ℂ, alongLine v (B_norm : MvPowerSeries (P.Φ s) ℂ) =
        taylorAtZero (fun c : ℂ ↦
          chart.basis (fun y ↦ s_upper y.1 * (c * v y.1)) i / chart.basis 0 i)) →
      ∃ R_K : MvPowerSeries (Fin 2 × P.Φ s) K,
        (poincare B_norm (fun τ ↦ P.hostEmb (P.placeRow s τ) P.rF) 1 /
          poincare B_norm 1 (-(fun τ ↦ P.hostEmb (P.placeRow s τ) P.rF)) :
          (MvPowerSeries (Fin 2 × P.Φ s) ℂ)ˣ) = R_K.map K.val.toRingHom) :
    ∃ F₁ : MvPowerSeries (P.Φ s × Unit) K,
      F₁.map K.val.toRingHom =
        a • (stdSpace (P.E s) Unit).jetSeriesPi s_upper (stdSpace (P.E s) Unit).vacElem := by
  let scaleMap : (P.Φ s → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) :=
    ContinuousLinearMap.pi fun y : P.Φ s × Unit ↦ s_upper y.1 • ContinuousLinearMap.proj y.1
  let e_s : (P.Φ s → ℂ) →+ (Over.mk (complexBase K.val.toRingHom) ⟶ M.group) :=
    chart.expMap.comp scaleMap.toLinearMap.toAddMonoidHom
  have he_s_hol (w : P.Φ s → ℂ) : HolomorphicAt (fun u ↦ (e_s u).left) w :=
    (chart.holomorphic (scaleMap w)).comp (g := scaleMap) (v₀ := w) (scaleMap.analyticAt w)
  have h_tan' (τ : P.Φ s) (j : ι) :
      deriv (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
        (e_s (c • Pi.single τ (1 : ℂ))).left) 0 ∈ K := h_tan τ j
  obtain ⟨x, x_K, l, hx, hxK_f, hxK_V, hxK_const, hx_eq, hl_map, hl_read⟩ :=
    exists_formalPoint_descent_of_firstOrderTangent e_s he_s_hol hV hz h0_V h_tan'
  refine exists_frame_one_of_signedCharts_firstOrderTangent hS chart hF s_upper i V hV hV_le z hz
    h0_V h_tan fun B_norm hB_norm ↦ ?_
  have hpt0 : chart.point 0 = specMap K.val.toRingHom ≫ (specMap (algebraMap (𝓞 K) K) ≫ M.origin) := by
    let π : Over.mk (complexBase K.val.toRingHom) ⟶ Over.mk (𝟙 _) :=
      Over.homMk (complexBase K.val.toRingHom)
    have h : π ≫ (0 : Over.mk (𝟙 _) ⟶ M.group) = 0 := New.comp_zero π
    have h1 : chart.point 0 = complexBase K.val.toRingHom ≫ M.origin := by
      change (chart.expMap 0).left = (π ≫ (0 : Over.mk (𝟙 _) ⟶ M.group)).left
      rw [map_zero, h]
    rw [h1]
    change complexBase K.val.toRingHom ≫ M.origin = _
    rw [← Category.assoc, complexBase, specMap, specMap, specMap, ← Spec.map_comp]
    rfl
  have hi : LandsIn (chart.point 0) (M.line.opens i) := hpt0 ▸ (h0_V.mono hV_le).comp _
  have hB0 : constantCoeff B_norm = 1 := by
    have h1 := congrArg PowerSeries.constantCoeff (hB_norm 0)
    rw [constantCoeff_alongLine, constantCoeff_taylorAtZero] at h1
    have hz : (fun y : P.Φ s × Unit ↦ s_upper y.1 * (0 * (0 : P.Φ s → ℂ) y.1)) = 0 := by ext y; simp
    rw [hz, div_self (chart.nonzero 0 i hi)] at h1
    exact h1
  have hB_unit : IsUnit B_norm := MvPowerSeries.isUnit_iff_constantCoeff.2 (by rw [hB0]; exact isUnit_one)
  obtain ⟨Q_K, hQ0, h_dbl⟩ :=
    exists_doubling_quotient_over_K chart s_upper i (h0_V.mono hV_le) hx hxK_const hx_eq B_norm hB_norm
  obtain ⟨R_K, hR_K⟩ := h_rosati hB_unit.unit (fun v ↦ hB_norm v)
  have ha_ne (τ₁ τ₂ : P.Φ s) :
      P.hostEmb (P.placeRow s τ₁) P.rF + P.hostEmb (P.placeRow s τ₂) P.rF ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    rw [Complex.add_im, Complex.zero_im, P.hostEmb_rF, P.hostEmb_rF] at him
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add] at him
    have hpos1 : 0 < Real.sqrt (((P.placeRow s τ₁).embedding (P.δ : k)).re) :=
      Real.sqrt_pos.2 (P.δ_totPos (P.placeRow s τ₁).embedding)
    have hpos2 : 0 < Real.sqrt (((P.placeRow s τ₂).embedding (P.δ : k)).re) :=
      Real.sqrt_pos.2 (P.δ_totPos (P.placeRow s τ₂).embedding)
    linarith
  exact coeff_deg2_mem_K_of_rosati_comparison hB_unit.unit hB0
    (coeff_deg1_mem_K_of_doubling hB0 hQ0 h_dbl)
    (fun τ ↦ P.hostEmb (P.placeRow s τ) P.rF) (fun τ ↦ h_rF_K _) ha_ne R_K hR_K

end ERH.VacuumDescent.CubicalFibreModel

/-! ### Section 3: General-`k` `ERH.HostTheta`, `IsIntegralAt.{unit,frame,add,smul}`, & `HasSplitUnitAt` on the Host CM Model -/

section HostThetaGeneralCM

open CategoryTheory AlgebraicGeometry CommRingCat CartesianMonoidalCategory NumberField
open MvPowerSeries New New.PointFn New.MarkedFrame ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped CategoryTheory.MonoidalCategory

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-! #### 3A. Field 4 (`HasSplitUnitAt`) from `IsIntegralAt.{unit, frame, add}` + 1st-order tangent unit det -/

/-- Shared vector-field extraction from `T.IsIntegralAt.add` and 1st-order tangent integrality. -/
private lemma exists_vectorFields_of_hostAdd
    {P : Parameters k} (T : ERH.HostTheta P) (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (h_add : ∀ ρ : InfinitePlace k,
      ∃ G : MvPowerSeries (Fin 2 × InfinitePlace k) (valRingCp p),
        ((T.Y ρ).map ιₚ).subst (fun ρ' : InfinitePlace k ↦
          (MvPowerSeries.X (0, ρ') + MvPowerSeries.X (1, ρ') :
            MvPowerSeries (Fin 2 × InfinitePlace k) ℂ_[p])) =
          (seriesToCp G).subst fun x : Fin 2 × InfinitePlace k ↦
            MvPowerSeries.rename (fun ρ' : InfinitePlace k ↦ (x.1, ρ')) ((T.Y x.2).map ιₚ))
    (h_tan_int : ∀ ρ ρ' : InfinitePlace k, ‖ιₚ (coeff (Finsupp.single ρ' 1) (T.Y ρ))‖ ≤ 1) :
    ∃ V : InfinitePlace k → InfinitePlace k → MvPowerSeries (InfinitePlace k) (valRingCp p),
      ∀ ρ' ρ : InfinitePlace k,
        pderiv ρ' ((T.Y ρ).map ιₚ) = (seriesToCp (V ρ' ρ)).subst fun τ ↦ (T.Y τ).map ιₚ := by
  classical
  let Ty (ρ : InfinitePlace k) : MvPowerSeries (InfinitePlace k) ℂ_[p] := (T.Y ρ).map ιₚ
  have hTy0 (ρ : InfinitePlace k) : constantCoeff (Ty ρ) = 0 := by
    rw [constantCoeff_map, T.constantCoeff_Y, map_zero]
  choose G_fin hG_fin using h_add
  let eSum : Fin 2 × InfinitePlace k ≃ InfinitePlace k ⊕ InfinitePlace k :=
    { toFun := fun x ↦ if x.1 = 0 then Sum.inl x.2 else Sum.inr x.2
      invFun := Sum.elim (fun ρ ↦ (0, ρ)) (fun ρ ↦ (1, ρ))
      left_inv := fun ⟨a, ρ⟩ ↦ by fin_cases a <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }
  let eProd : Fin 2 × InfinitePlace k ≃ InfinitePlace k × Fin 2 := Equiv.prodComm _ _
  let G_sum (ρ : InfinitePlace k) : MvPowerSeries (InfinitePlace k ⊕ InfinitePlace k) (valRingCp p) :=
    MvPowerSeries.rename eSum (G_fin ρ)
  have h_add_ord (ρ : InfinitePlace k) :
      copySubst (1 : Fin 2 → ℂ_[p]) (Ty ρ) =
        (seriesToCp (G_sum ρ)).subst (ordinaryCoordinatePair Ty) := by
    have h1 := congrArg (MvPowerSeries.rename eProd) (hG_fin ρ)
    have h_lhs_arg : HasSubst (fun ρ' : InfinitePlace k ↦
        (MvPowerSeries.X (0, ρ') + MvPowerSeries.X (1, ρ') :
          MvPowerSeries (Fin 2 × InfinitePlace k) ℂ_[p])) :=
      hasSubst_of_constantCoeff_zero fun _ ↦ by simp
    have h_rhs_arg : HasSubst (fun x : Fin 2 × InfinitePlace k ↦
        MvPowerSeries.rename (fun ρ' : InfinitePlace k ↦ (x.1, ρ')) (Ty x.2)) :=
      hasSubst_of_constantCoeff_zero fun x ↦ by rw [constantCoeff_rename, hTy0]
    have h_lhs_eq : MvPowerSeries.rename eProd
        ((Ty ρ).subst fun ρ' ↦ MvPowerSeries.X (0, ρ') + MvPowerSeries.X (1, ρ')) =
        copySubst (1 : Fin 2 → ℂ_[p]) (Ty ρ) := by
      rw [rename_eq_subst, subst_comp_subst_apply h_lhs_arg (.X_comp _), copySubst_apply]
      congr 1; funext ρ'
      rw [← coe_substAlgHom (.X_comp _), map_add, substAlgHom_X, substAlgHom_X]
      simp only [Function.comp_apply, eProd, Equiv.prodComm_apply, Prod.swap_prod_mk,
        Fin.sum_univ_two, Pi.one_apply, one_smul]
    have h_rhs_eq : MvPowerSeries.rename eProd
        ((seriesToCp (G_fin ρ)).subst fun x : Fin 2 × InfinitePlace k ↦
          MvPowerSeries.rename (fun ρ' : InfinitePlace k ↦ (x.1, ρ')) (Ty x.2)) =
        (seriesToCp (G_sum ρ)).subst (ordinaryCoordinatePair Ty) := by
      have h_ord_sub : HasSubst (ordinaryCoordinatePair Ty) :=
        hasSubst_of_constantCoeff_zero fun v ↦ by
          cases v <;> simp only [ordinaryCoordinatePair, Sum.elim_inl, Sum.elim_inr, copySubst_apply]
          all_goals exact (constantCoeff_subst_at_origin (fun _ ↦ by simp) _).trans (hTy0 _)
      have h_ser : seriesToCp (G_sum ρ) = MvPowerSeries.rename eSum (seriesToCp (G_fin ρ)) := by
        ext d; simp [G_sum, seriesToCp, coeff_rename]
      rw [rename_eq_subst, subst_comp_subst_apply h_rhs_arg (.X_comp _), h_ser, rename_eq_subst,
        subst_comp_subst_apply (.X_comp _) h_ord_sub]
      congr 1; funext x
      rw [Function.comp_apply, subst_X h_ord_sub, rename_eq_subst,
        subst_comp_subst_apply (.X_comp _) (.X_comp _)]
      rcases x with ⟨a, ρ'⟩
      fin_cases a
      · simp only [Fin.zero_eta, eSum, Equiv.coe_fn_mk, ite_true, ordinaryCoordinatePair,
          Sum.elim_inl, copySubst_apply]
        congr 1; funext τ
        rw [Function.comp_apply, subst_X (.X_comp _)]
        simp [eProd, Pi.single_apply]
      · simp only [Fin.mk_one, eSum, Equiv.coe_fn_mk, one_ne_zero, ite_false,
          ordinaryCoordinatePair, Sum.elim_inr, copySubst_apply]
        congr 1; funext τ
        rw [Function.comp_apply, subst_X (.X_comp _)]
        simp [eProd, Pi.single_apply]
    rw [← h_lhs_eq, ← h_rhs_eq]
    exact h1
  let J : InfinitePlace k → InfinitePlace k → valRingCp p :=
    fun ρ' ρ ↦ ⟨ιₚ (coeff (Finsupp.single ρ' 1) (T.Y ρ)), h_tan_int ρ ρ'⟩
  have hJ (ρ' ρ : InfinitePlace k) : constantCoeff (pderiv ρ' (Ty ρ)) = (J ρ' ρ : ℂ_[p]) := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, zero_add]
    simp only [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, zero_add, mul_one, Ty, coeff_map, J]
  exact exists_vectorFields_of_integral_addition Ty hTy0 G_sum h_add_ord J hJ

/-- **General-`k` `ERH.HostTheta.HasSplitUnitAt` from integral formal group law + integral frame +
1st-order tangent unit determinant (ZERO per-prime `OrdinaryFrameChart` required!):**
for ANY `T : ERH.HostTheta P` and ANY prime `p`, derives ALL FOUR clauses of `T.HasSplitUnitAt p`
(and hence stage-`s` `ERH.SplitUnitAt` via `GeneralThetaModel.splitUnit_tower`) directly from:
1. `‖ιₚ (constantCoeff T.U)‖ = 1` (`T.IsIntegralAt.unit`),
2. `T.IsIntegralAt.add` (integral formal group law for `T.Y`),
3. `T.U` is an integral series in `T.Y`,
4. 1st-order marked tangent integrality & `p`-adic unit Jacobian determinant. -/
theorem ERH.HostTheta.hasSplitUnitAt_of_integral_addition_and_frame
    {P : Parameters k} (T : ERH.HostTheta P) (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (h_unit : ‖ιₚ (constantCoeff T.U)‖ = 1)
    (h_add : ∀ ρ : InfinitePlace k,
      ∃ G : MvPowerSeries (Fin 2 × InfinitePlace k) (valRingCp p),
        ((T.Y ρ).map ιₚ).subst (fun ρ' : InfinitePlace k ↦
          (MvPowerSeries.X (0, ρ') + MvPowerSeries.X (1, ρ') :
            MvPowerSeries (Fin 2 × InfinitePlace k) ℂ_[p])) =
          (seriesToCp G).subst fun x : Fin 2 × InfinitePlace k ↦
            MvPowerSeries.rename (fun ρ' : InfinitePlace k ↦ (x.1, ρ')) ((T.Y x.2).map ιₚ))
    (h_frame : ∃ F : MvPowerSeries (InfinitePlace k) (valRingCp p),
      T.U.map ιₚ = (seriesToCp F).subst fun ρ : InfinitePlace k ↦ (T.Y ρ).map ιₚ)
    (h_tan_int : ∀ ρ ρ' : InfinitePlace k, ‖ιₚ (coeff (Finsupp.single ρ' 1) (T.Y ρ))‖ ≤ 1)
    (h_tan_det : ‖ιₚ (Matrix.of fun ρ ρ' : InfinitePlace k ↦
      coeff (Finsupp.single ρ' 1) (T.Y ρ)).det‖ = 1) :
    T.HasSplitUnitAt p := by
  let Ty (ρ : InfinitePlace k) : MvPowerSeries (InfinitePlace k) ℂ_[p] := (T.Y ρ).map ιₚ
  have hTy0 (ρ : InfinitePlace k) : constantCoeff (Ty ρ) = 0 := by
    rw [constantCoeff_map, T.constantCoeff_Y, map_zero]
  obtain ⟨V, hV⟩ := exists_vectorFields_of_hostAdd T p h_add h_tan_int
  obtain ⟨F, hF⟩ := h_frame
  refine ⟨h_unit, fun α hα ↦ ?_, fun ρ α hα ↦ ?_, h_tan_det⟩
  · rw [← coeff_map, hF]
    exact norm_coeff_subst_le_one_of_integral_vectorFields Ty hTy0 V hV F α hα
  · have h1 := norm_coeff_subst_le_one_of_integral_vectorFields Ty hTy0 V hV (MvPowerSeries.X ρ) α hα
    simpa only [seriesToCp, map_X, subst_X (hasSubst_of_constantCoeff_zero hTy0), Ty, coeff_map] using h1

/-- Primitive root modulo an odd prime `p`: gives `K : ℕ` with `2 ≤ K`, `p.Coprime K`, and
`‖(K : ℂ_[p]) ^ n - (K : ℂ_[p]) ^ 2‖ = 1` for every `0 < n < p` with `n ≠ 2`. -/
private lemma exists_primitiveRoot_nat_norm_pow_sub_sq (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ K : ℕ, 2 ≤ K ∧ p.Coprime K ∧
      ∀ n : ℕ, 0 < n → n < p → n ≠ 2 → ‖(K : ℂ_[p]) ^ n - (K : ℂ_[p]) ^ 2‖ = 1 := by
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  have hg_ne1 : g ≠ 1 := by
    intro h1; rw [h1, orderOf_one] at hord; omega
  let K : ℕ := (g : ZMod p).val
  have hK_cast : (K : ZMod p) = (g : ZMod p) := ZMod.natCast_zmod_val _
  have hK_lt : K < p := ZMod.val_lt _
  have hK_ne0 : K ≠ 0 := by
    intro h0; have : (g : ZMod p) = 0 := by rw [← hK_cast, h0, Nat.cast_zero]
    exact Units.ne_zero g this
  have hK_ne1 : K ≠ 1 := by
    intro h1; apply hg_ne1; apply Units.ext
    rw [← hK_cast, h1, Nat.cast_one, Units.val_one]
  have hK_ge2 : 2 ≤ K := by omega
  have hK_cop : p.Coprime K :=
    hp.out.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt (by omega) hK_lt)
  have hK_norm : ‖(K : ℂ_[p])‖ = 1 := by
    simpa using hK_cop.norm_natCast_eq_one (F := ℂ_[p])
  refine ⟨K, hK_ge2, hK_cop, fun n hn0 hnp hn2 ↦ ?_⟩
  by_cases hn1 : n = 1
  · subst hn1
    have hKsub_cop : p.Coprime (K - 1) :=
      hp.out.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have hKsub_norm : ‖((K - 1 : ℕ) : ℂ_[p])‖ = 1 := by
      simpa using hKsub_cop.norm_natCast_eq_one (F := ℂ_[p])
    have h_alg : (K : ℂ_[p]) ^ 1 - (K : ℂ_[p]) ^ 2 = -((K : ℂ_[p]) * ((K - 1 : ℕ) : ℂ_[p])) := by
      rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]; ring
    rw [h_alg, norm_neg, norm_mul, hK_norm, hKsub_norm, one_mul]
  · have hm_pos : 0 < n - 2 := by omega
    have hm_lt : n - 2 < orderOf g := by rw [hord]; omega
    have hgm_ne1 : g ^ (n - 2) ≠ 1 := fun h1 ↦ by
      have hle := orderOf_le_of_pow_eq_one hm_pos h1
      omega
    have hKm_ne1 : ((K ^ (n - 2) : ℕ) : ZMod p) ≠ 1 := by
      intro h1; apply hgm_ne1; apply Units.ext
      rw [Units.val_pow_eq_pow_val, ← hK_cast, ← Nat.cast_pow, h1, Units.val_one]
    have hKm_ge1 : 1 ≤ K ^ (n - 2) := Nat.one_le_pow _ _ (by omega)
    have hKm_sub_ne0 : ((K ^ (n - 2) - 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Nat.cast_sub hKm_ge1, Nat.cast_one]
      exact sub_ne_zero.2 hKm_ne1
    have hKm_cop : p.Coprime (K ^ (n - 2) - 1) :=
      hp.out.coprime_iff_not_dvd.2 ((ZMod.natCast_eq_zero_iff _ p).not.1 hKm_sub_ne0)
    have hKm_norm : ‖((K ^ (n - 2) - 1 : ℕ) : ℂ_[p])‖ = 1 := by
      simpa using hKm_cop.norm_natCast_eq_one (F := ℂ_[p])
    have h_alg : (K : ℂ_[p]) ^ n - (K : ℂ_[p]) ^ 2 =
        (K : ℂ_[p]) ^ 2 * ((K ^ (n - 2) - 1 : ℕ) : ℂ_[p]) := by
      rw [Nat.cast_sub hKm_ge1, Nat.cast_pow, Nat.cast_one, mul_sub, mul_one, ← pow_add,
        show 2 + (n - 2) = n by omega]
    rw [h_alg, norm_mul, norm_pow, hK_norm, one_pow, one_mul, hKm_norm]

/-- **Primitive-root `HasSplitUnitAt` for odd primes (ZERO `hF` / ZERO `OrdinaryFrameChart`!):**
at ANY odd prime `p ≠ 2`, derives ALL FOUR clauses of `T.HasSplitUnitAt p` directly from
`T.IsIntegralAt.{unit, frame, add}`, 1st-order tangent integrality + unit determinant, and ONLY
degree-2 `p`-integrality of `T.U` (`∀ d, d.degree = 2 → ‖ιₚ (coeff d T.U)‖ ≤ 1`).
Uses a primitive root `K` mod `p` in `T.IsIntegralAt.frame K` so `(K : ℂ_[p])^n - K^2` is a
`p`-adic unit for every `0 < n < p` with `n ≠ 2`. -/
theorem ERH.HostTheta.hasSplitUnitAt_of_integral_cubical_and_deg2
    {P : Parameters k} (T : ERH.HostTheta P) (p : ℕ) [hp : Fact p.Prime] [PadicPlace p]
    (hp2 : p ≠ 2)
    (h_unit : ‖ιₚ (constantCoeff T.U)‖ = 1)
    (h_cubical : ∀ K : ℕ, p.Coprime K →
      ∃ H : MvPowerSeries (InfinitePlace k) (valRingCp p),
        rescale (fun _ : InfinitePlace k ↦ (K : ℂ_[p])) (T.U.map ιₚ) =
          (T.U.map ιₚ) ^ (K * K) * (seriesToCp H).subst fun ρ ↦ (T.Y ρ).map ιₚ)
    (h_add : ∀ ρ : InfinitePlace k,
      ∃ G : MvPowerSeries (Fin 2 × InfinitePlace k) (valRingCp p),
        ((T.Y ρ).map ιₚ).subst (fun ρ' : InfinitePlace k ↦
          (MvPowerSeries.X (0, ρ') + MvPowerSeries.X (1, ρ') :
            MvPowerSeries (Fin 2 × InfinitePlace k) ℂ_[p])) =
          (seriesToCp G).subst fun x : Fin 2 × InfinitePlace k ↦
            MvPowerSeries.rename (fun ρ' : InfinitePlace k ↦ (x.1, ρ')) ((T.Y x.2).map ιₚ))
    (h_tan_int : ∀ ρ ρ' : InfinitePlace k, ‖ιₚ (coeff (Finsupp.single ρ' 1) (T.Y ρ))‖ ≤ 1)
    (h_tan_det : ‖ιₚ (Matrix.of fun ρ ρ' : InfinitePlace k ↦
      coeff (Finsupp.single ρ' 1) (T.Y ρ)).det‖ = 1)
    (h_deg2 : ∀ d : InfinitePlace k →₀ ℕ, d.degree = 2 → ‖ιₚ (coeff d T.U)‖ ≤ 1) :
    T.HasSplitUnitAt p := by
  classical
  let Ty (ρ : InfinitePlace k) : MvPowerSeries (InfinitePlace k) ℂ_[p] := (T.Y ρ).map ιₚ
  have hTy0 (ρ : InfinitePlace k) : constantCoeff (Ty ρ) = 0 := by
    rw [constantCoeff_map, T.constantCoeff_Y, map_zero]
  obtain ⟨Vec, hVec⟩ := exists_vectorFields_of_hostAdd T p h_add h_tan_int
  have hY_le (ρ : InfinitePlace k) (α : InfinitePlace k →₀ ℕ) (hα : α.degree < p) :
      ‖ιₚ (coeff α (T.Y ρ))‖ ≤ 1 := by
    have h1 := norm_coeff_subst_le_one_of_integral_vectorFields Ty hTy0 Vec hVec
      (MvPowerSeries.X ρ) α hα
    simpa only [seriesToCp, map_X, subst_X (hasSubst_of_constantCoeff_zero hTy0), Ty, coeff_map]
      using h1
  -- Pick a primitive root `K` mod `p` and extract its integral cubical factor `H`.
  obtain ⟨K, hK_ge2, hK_cop, hK_diff⟩ := exists_primitiveRoot_nat_norm_pow_sub_sq p hp2
  obtain ⟨H, hH⟩ := h_cubical K hK_cop
  -- Normalize `U_p` by its unit constant term `u₀ = ιₚ (constantCoeff T.U)`.
  let u₀ : ℂ_[p] := ιₚ (constantCoeff T.U)
  have hu₀_norm : ‖u₀‖ = 1 := h_unit
  have hu₀_ne : u₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hu₀_norm]; exact one_ne_zero)
  let V : MvPowerSeries (InfinitePlace k) ℂ_[p] := C u₀⁻¹ * T.U.map ιₚ
  have hV0 : constantCoeff V = 1 := by
    simp only [V, map_mul, constantCoeff_C, constantCoeff_map]
    exact inv_mul_cancel₀ hu₀_ne
  have hV_norm (d : InfinitePlace k →₀ ℕ) : ‖coeff d V‖ = ‖ιₚ (coeff d T.U)‖ := by
    simp only [V, coeff_C_mul, coeff_map, norm_mul, norm_inv, hu₀_norm, inv_one, one_mul]
  let m : ℕ := K * K
  have hm_pos : 1 ≤ m := by dsimp [m]; nlinarith
  let Q : MvPowerSeries (InfinitePlace k) ℂ_[p] :=
    C (u₀ ^ (m - 1)) * (seriesToCp H).subst Ty
  have hV_cub : rescale (fun _ : InfinitePlace k ↦ (K : ℂ_[p])) V = V ^ m * Q := by
    have h_lhs : rescale (fun _ : InfinitePlace k ↦ (K : ℂ_[p])) V =
        C u₀⁻¹ * rescale (fun _ : InfinitePlace k ↦ (K : ℂ_[p])) (T.U.map ιₚ) := by
      ext d; rw [coeff_C_mul, coeff_rescale, coeff_rescale, coeff_C_mul]; ring
    have h_pow : V ^ m = C ((u₀⁻¹) ^ m) * (T.U.map ιₚ) ^ m := by
      rw [show V = C u₀⁻¹ * T.U.map ιₚ from rfl, mul_pow, ← map_pow]
    have h_scal : (u₀⁻¹) ^ m * u₀ ^ (m - 1) = u₀⁻¹ := by
      rw [inv_pow]
      have h1 : u₀ ^ m = u₀ * u₀ ^ (m - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hm_pos]
      rw [h1]
      have h2 : u₀ ^ (m - 1) ≠ 0 := pow_ne_zero _ hu₀_ne
      field_simp [hu₀_ne, h2]
    rw [h_lhs, hH, h_pow]
    dsimp only [Q, m]
    calc C u₀⁻¹ * ((T.U.map ιₚ) ^ (K * K) * (seriesToCp H).subst Ty)
        = (C ((u₀⁻¹) ^ (K * K)) * C (u₀ ^ (K * K - 1))) *
            ((T.U.map ιₚ) ^ (K * K) * (seriesToCp H).subst Ty) := by
          rw [← map_mul, h_scal]
      _ = C ((u₀⁻¹) ^ (K * K)) * (T.U.map ιₚ) ^ (K * K) *
            (C (u₀ ^ (K * K - 1)) * (seriesToCp H).subst Ty) := by ring
  have hQ0 : constantCoeff Q = 1 := by
    have h1 := congrArg constantCoeff hV_cub
    have h_res0 : constantCoeff (rescale (fun _ : InfinitePlace k ↦ (K : ℂ_[p])) V) =
        constantCoeff V := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, Finsupp.prod_zero_index, one_mul,
        coeff_zero_eq_constantCoeff_apply]
    rw [h_res0, map_mul (constantCoeff (σ := InfinitePlace k) (R := ℂ_[p])) (V ^ m) Q,
      map_pow, hV0, one_pow, one_mul] at h1
    exact h1.symm
  have hQ_le (α : InfinitePlace k →₀ ℕ) (hα : α.degree < p) : ‖coeff α Q‖ ≤ 1 := by
    simp only [Q, coeff_C_mul, norm_mul, norm_pow, hu₀_norm, one_pow, one_mul]
    exact norm_coeff_subst_le_one_of_integral_vectorFields Ty hTy0 Vec hVec H α hα
  -- Strong induction on `n = d.degree < p` proving `‖coeff d V‖ ≤ 1`.
  have hV_le : ∀ (n : ℕ), n < p → ∀ d : InfinitePlace k →₀ ℕ, d.degree = n → ‖coeff d V‖ ≤ 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hnp d hd
      by_cases hn0 : n = 0
      · have hdz : d = 0 := (Finsupp.degree_eq_zero_iff d).1 (hd.trans hn0)
        subst hdz; rw [coeff_zero_eq_constantCoeff, hV0, norm_one]
      · by_cases hn2 : n = 2
        · rw [hV_norm]; exact h_deg2 d (hd.trans hn2)
        · -- Every lower-degree coefficient of `V ^ k` has norm `≤ 1`.
          have h_pow_lt : ∀ (r : ℕ) (γ : InfinitePlace k →₀ ℕ), γ.degree < n →
              ‖coeff γ (V ^ r)‖ ≤ 1 := by
            intro r
            induction r with
            | zero =>
              intro γ _; rw [pow_zero, coeff_one]; split_ifs <;> simp
            | succ r ihr =>
              intro γ hγ
              rw [pow_succ, coeff_mul]
              refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun xy hxy ↦ ?_
              have hadd' : xy.1 + xy.2 = γ := Finset.HasAntidiagonal.mem_antidiagonal.1 hxy
              have hdeg' : xy.1.degree + xy.2.degree = γ.degree := by rw [← map_add, hadd']
              exact Parameters.norm_mul_le_one_of_le_one (ihr xy.1 (by omega))
                (ih xy.2.degree (by omega) (by omega) xy.2 rfl)
          -- `coeff d (V ^ r) - r * coeff d V` has norm `≤ 1` for every `r ≥ 1`.
          have h_pow_sub : ∀ r : ℕ, 1 ≤ r →
              ‖coeff d (V ^ r) - (r : ℂ_[p]) * coeff d V‖ ≤ 1 := by
            intro r hr
            induction r with
            | zero => omega
            | succ r ihr =>
              cases r with
              | zero => simp
              | succ r' =>
                rw [pow_succ, coeff_mul]
                have h_d0 : (d, 0) ∈ Finset.HasAntidiagonal.antidiagonal d :=
                  Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero d)
                have h_0d : (0, d) ∈ Finset.HasAntidiagonal.antidiagonal d :=
                  Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add d)
                have h_ne_pair : (d, 0) ≠ (0, d) := fun heq ↦ hn0 (by
                  have hdz : d = 0 := (Prod.mk.inj heq).1
                  rw [← hd, hdz, map_zero])
                have h_split :
                    ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal d,
                      coeff ab.1 (V ^ (r' + 1)) * coeff ab.2 V =
                    coeff d (V ^ (r' + 1)) * constantCoeff V +
                    constantCoeff (V ^ (r' + 1)) * coeff d V +
                    ∑ ab ∈ (Finset.HasAntidiagonal.antidiagonal d).filter
                        (fun ab ↦ ab.1 ≠ d ∧ ab.2 ≠ d),
                      coeff ab.1 (V ^ (r' + 1)) * coeff ab.2 V := by
                  rw [← Finset.add_sum_erase _ _ h_d0,
                    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨h_ne_pair.symm, h_0d⟩)]
                  simp only [coeff_zero_eq_constantCoeff]
                  have h_filt : ((Finset.HasAntidiagonal.antidiagonal d).erase (d, 0)).erase (0, d) =
                      (Finset.HasAntidiagonal.antidiagonal d).filter
                        (fun ab ↦ ab.1 ≠ d ∧ ab.2 ≠ d) := by
                    ext ⟨a, b⟩
                    simp only [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal,
                      Finset.mem_filter, Prod.mk.injEq, ne_eq]
                    constructor
                    · rintro ⟨h1, h2, hab⟩
                      refine ⟨hab, ?_, ?_⟩
                      · intro ha; subst ha
                        exact h2 ⟨rfl, add_left_cancel (hab.trans (add_zero a).symm)⟩
                      · intro hb; subst hb
                        exact h1 ⟨add_right_cancel (hab.trans (zero_add b).symm), rfl⟩
                    · rintro ⟨hab, ha, hb⟩
                      exact ⟨fun h ↦ hb h.2, fun h ↦ ha h.1, hab⟩
                  rw [h_filt, add_assoc]
                rw [h_split, map_pow (constantCoeff (σ := InfinitePlace k) (R := ℂ_[p])), hV0,
                  one_pow, mul_one, one_mul]
                have h_mid :
                    ‖∑ ab ∈ (Finset.HasAntidiagonal.antidiagonal d).filter
                        (fun ab ↦ ab.1 ≠ d ∧ ab.2 ≠ d),
                      coeff ab.1 (V ^ (r' + 1)) * coeff ab.2 V‖ ≤ 1 := by
                  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
                    fun ab hab ↦ ?_
                  obtain ⟨hmem, h1ne, h2ne⟩ := Finset.mem_filter.1 hab
                  have hadd' : ab.1 + ab.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.1 hmem
                  have hdeg' : ab.1.degree + ab.2.degree = n := by rw [← map_add, hadd', hd]
                  have h1_lt : ab.1.degree < n := by
                    by_contra hge
                    have h2z : ab.2 = 0 := (Finsupp.degree_eq_zero_iff ab.2).1 (by omega)
                    rw [h2z, add_zero] at hadd'; exact h1ne hadd'
                  have h2_lt : ab.2.degree < n := by
                    by_contra hge
                    have h1z : ab.1 = 0 := (Finsupp.degree_eq_zero_iff ab.1).1 (by omega)
                    rw [h1z, zero_add] at hadd'; exact h2ne hadd'
                  exact Parameters.norm_mul_le_one_of_le_one (h_pow_lt (r' + 1) ab.1 h1_lt)
                    (ih ab.2.degree h2_lt (by omega) ab.2 rfl)
                have h_eq :
                    (coeff d (V ^ (r' + 1)) + coeff d V +
                      ∑ ab ∈ (Finset.HasAntidiagonal.antidiagonal d).filter
                          (fun ab ↦ ab.1 ≠ d ∧ ab.2 ≠ d),
                        coeff ab.1 (V ^ (r' + 1)) * coeff ab.2 V) -
                      ((r' + 1 + 1 : ℕ) : ℂ_[p]) * coeff d V =
                    (coeff d (V ^ (r' + 1)) - ((r' + 1 : ℕ) : ℂ_[p]) * coeff d V) +
                      ∑ ab ∈ (Finset.HasAntidiagonal.antidiagonal d).filter
                          (fun ab ↦ ab.1 ≠ d ∧ ab.2 ≠ d),
                        coeff ab.1 (V ^ (r' + 1)) * coeff ab.2 V := by
                  push_cast; ring
                rw [h_eq]
                exact (IsUltrametricDist.norm_add_le_max _ _).trans
                  (max_le (ihr (by omega)) h_mid)
          -- Extract `coeff d` from `rescale K V = V ^ m * Q`.
          have hcoeff := congrArg (coeff d) hV_cub
          rw [coeff_rescale] at hcoeff
          have hprodK : d.prod (fun _ r ↦ (K : ℂ_[p]) ^ r) = (K : ℂ_[p]) ^ n := by
            rw [← hd, Finsupp.degree_apply, Finsupp.prod, Finset.prod_pow_eq_pow_sum]
          rw [hprodK, coeff_mul d (V ^ m) Q] at hcoeff
          have h_d0 : (d, 0) ∈ Finset.HasAntidiagonal.antidiagonal d :=
            Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero d)
          rw [← Finset.add_sum_erase _ _ h_d0, coeff_zero_eq_constantCoeff_apply, hQ0, mul_one] at hcoeff
          have h_rest :
              ‖∑ ab ∈ (Finset.HasAntidiagonal.antidiagonal d).erase (d, 0),
                coeff ab.1 (V ^ m) * coeff ab.2 Q‖ ≤ 1 := by
            refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun ab hab ↦ ?_
            obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 hab
            have hadd' : ab.1 + ab.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.1 hmem
            have hdeg' : ab.1.degree + ab.2.degree = n := by rw [← map_add, hadd', hd]
            have h1_lt : ab.1.degree < n := by
              by_contra hge
              have h2z : ab.2 = 0 := (Finsupp.degree_eq_zero_iff ab.2).1 (by omega)
              rw [h2z, add_zero] at hadd'
              exact hne (Prod.ext hadd' h2z)
            exact Parameters.norm_mul_le_one_of_le_one (h_pow_lt m ab.1 h1_lt)
              (hQ_le ab.2 (by omega))
          have h_diff_eq : ((K : ℂ_[p]) ^ n - (K : ℂ_[p]) ^ 2) * coeff d V =
              (coeff d (V ^ m) - (m : ℂ_[p]) * coeff d V) +
                ∑ ab ∈ (Finset.HasAntidiagonal.antidiagonal d).erase (d, 0),
                  coeff ab.1 (V ^ m) * coeff ab.2 Q := by
            have hm_cast : (m : ℂ_[p]) = (K : ℂ_[p]) ^ 2 := by
              dsimp only [m]; push_cast; ring
            rw [hm_cast]
            linear_combination hcoeff
          have h_diff_le : ‖((K : ℂ_[p]) ^ n - (K : ℂ_[p]) ^ 2) * coeff d V‖ ≤ 1 := by
            rw [h_diff_eq]
            exact (IsUltrametricDist.norm_add_le_max _ _).trans
              (max_le (h_pow_sub m hm_pos) h_rest)
          rw [norm_mul, hK_diff n (by omega) hnp hn2, one_mul] at h_diff_le
          exact h_diff_le
  refine ⟨h_unit, fun α hα ↦ ?_, hY_le, h_tan_det⟩
  rw [← hV_norm α]
  exact hV_le α.degree hα α rfl

/-- **Ordinary Poincaré + doubling `HasSplitUnitAt` for odd primes (ZERO `hF` AND ZERO `h_deg2`!):**
at ANY odd prime `p ≠ 2`, if `T.U.map ιₚ` satisfies both the `K = 2` cubical doubling identity and
an integral Poincaré biextension `U(u + v) = U(u) U(v) P_int(Y(u), Y(v))`, then `V ^ 2` is an
integral unit series in `T.Y`, its unique square root `F_int ∈ (valRingCp p)[[InfinitePlace k]]`
(via `LevelPrimeJetImage.exists_sqrt_unit_of_constantCoeff_one`) expresses `T.U.map ιₚ` as an
integral series in `T.Y` in ALL degrees, and `T.HasSplitUnitAt p` holds unconditionally from
`T.IsIntegralAt.add` + 1st-order tangent integrality/unit-det alone. -/
theorem ERH.HostTheta.hasSplitUnitAt_of_integral_cubical_and_poincare
    {P : Parameters k} (T : ERH.HostTheta P) (p : ℕ) [hp : Fact p.Prime] [PadicPlace p]
    (hp2 : p ≠ 2)
    (h_unit : ‖ιₚ (constantCoeff T.U)‖ = 1)
    (h_dbl : ∃ H₂ : MvPowerSeries (InfinitePlace k) (valRingCp p),
      rescale (fun _ : InfinitePlace k ↦ (2 : ℂ_[p])) (T.U.map ιₚ) =
        (T.U.map ιₚ) ^ 4 * (seriesToCp H₂).subst fun ρ ↦ (T.Y ρ).map ιₚ)
    (h_poincare : ∃ P_int : MvPowerSeries (Fin 2 × InfinitePlace k) (valRingCp p),
      ((T.U.map ιₚ).subst fun ρ : InfinitePlace k ↦
        (MvPowerSeries.X (0, ρ) + MvPowerSeries.X (1, ρ) :
          MvPowerSeries (Fin 2 × InfinitePlace k) ℂ_[p])) =
        MvPowerSeries.rename (fun ρ : InfinitePlace k ↦ (0, ρ)) (T.U.map ιₚ) *
        MvPowerSeries.rename (fun ρ : InfinitePlace k ↦ (1, ρ)) (T.U.map ιₚ) *
        (seriesToCp P_int).subst fun x : Fin 2 × InfinitePlace k ↦
          MvPowerSeries.rename (fun ρ : InfinitePlace k ↦ (x.1, ρ)) ((T.Y x.2).map ιₚ))
    (h_add : ∀ ρ : InfinitePlace k,
      ∃ G : MvPowerSeries (Fin 2 × InfinitePlace k) (valRingCp p),
        ((T.Y ρ).map ιₚ).subst (fun ρ' : InfinitePlace k ↦
          (MvPowerSeries.X (0, ρ') + MvPowerSeries.X (1, ρ') :
            MvPowerSeries (Fin 2 × InfinitePlace k) ℂ_[p])) =
          (seriesToCp G).subst fun x : Fin 2 × InfinitePlace k ↦
            MvPowerSeries.rename (fun ρ' : InfinitePlace k ↦ (x.1, ρ')) ((T.Y x.2).map ιₚ))
    (h_tan_int : ∀ ρ ρ' : InfinitePlace k, ‖ιₚ (coeff (Finsupp.single ρ' 1) (T.Y ρ))‖ ≤ 1)
    (h_tan_det : ‖ιₚ (Matrix.of fun ρ ρ' : InfinitePlace k ↦
      coeff (Finsupp.single ρ' 1) (T.Y ρ)).det‖ = 1) :
    T.HasSplitUnitAt p := by
  let Ty (ρ : InfinitePlace k) : MvPowerSeries (InfinitePlace k) ℂ_[p] := (T.Y ρ).map ιₚ
  have hTy0 (ρ : InfinitePlace k) : constantCoeff (Ty ρ) = 0 := by
    rw [constantCoeff_map, T.constantCoeff_Y, map_zero]
  have hTy : HasSubst Ty := hasSubst_of_constantCoeff_zero hTy0
  obtain ⟨H₂, hH₂⟩ := h_dbl
  obtain ⟨P_int, hP_int⟩ := h_poincare
  -- Evaluate Poincaré along the diagonal `(a, ρ) ↦ X ρ` to obtain `rescale 2 U_p = U_p ^ 2 * P_diag(Ty)`.
  let diagR : Fin 2 × InfinitePlace k → MvPowerSeries (InfinitePlace k) (valRingCp p) :=
    fun x ↦ MvPowerSeries.X x.2
  let diagC : Fin 2 × InfinitePlace k → MvPowerSeries (InfinitePlace k) ℂ_[p] :=
    fun x ↦ MvPowerSeries.X x.2
  have hdiagR : HasSubst diagR := hasSubst_of_constantCoeff_zero fun _ ↦ by simp [diagR]
  have hdiagC : HasSubst diagC := hasSubst_of_constantCoeff_zero fun _ ↦ by simp [diagC]
  let P_diag : MvPowerSeries (InfinitePlace k) (valRingCp p) := P_int.subst diagR
  have h_poin_diag : rescale (fun _ : InfinitePlace k ↦ (2 : ℂ_[p])) (T.U.map ιₚ) =
      (T.U.map ιₚ) ^ 2 * (seriesToCp P_diag).subst Ty := by
    have h1 := congrArg (MvPowerSeries.substAlgHom hdiagC) hP_int
    rw [map_mul, map_mul] at h1
    simp only [coe_substAlgHom] at h1
    have hsum : HasSubst (fun ρ : InfinitePlace k ↦
        (MvPowerSeries.X (0, ρ) + MvPowerSeries.X (1, ρ) :
          MvPowerSeries (Fin 2 × InfinitePlace k) ℂ_[p])) :=
      hasSubst_of_constantCoeff_zero fun _ ↦ by simp
    have h_lhs : ((T.U.map ιₚ).subst fun ρ : InfinitePlace k ↦
        (MvPowerSeries.X (0, ρ) + MvPowerSeries.X (1, ρ) :
          MvPowerSeries (Fin 2 × InfinitePlace k) ℂ_[p])).subst diagC =
        rescale (fun _ : InfinitePlace k ↦ (2 : ℂ_[p])) (T.U.map ιₚ) := by
      rw [subst_comp_subst_apply hsum hdiagC, rescale_eq_subst]
      congr 1; funext ρ
      rw [← coe_substAlgHom hdiagC, map_add, substAlgHom_X, substAlgHom_X]
      dsimp only [diagC]
      exact (two_smul ℂ_[p] (MvPowerSeries.X ρ)).symm
    have h_ren (a : Fin 2) : (MvPowerSeries.rename (fun ρ : InfinitePlace k ↦ (a, ρ))
        (T.U.map ιₚ)).subst diagC = T.U.map ιₚ := by
      rw [rename_eq_subst, subst_comp_subst_apply (.X_comp _) hdiagC]
      have hc : (fun ρ : InfinitePlace k ↦
          ((MvPowerSeries.X (R := ℂ_[p]) ∘ fun ρ' : InfinitePlace k ↦ (a, ρ')) ρ).subst diagC) =
          MvPowerSeries.X := by
        funext ρ; rw [Function.comp_apply, subst_X hdiagC]
      rw [hc]; exact congrFun subst_self _
    have h_P : ((seriesToCp P_int).subst fun x : Fin 2 × InfinitePlace k ↦
        MvPowerSeries.rename (fun ρ : InfinitePlace k ↦ (x.1, ρ)) (Ty x.2)).subst diagC =
        (seriesToCp P_diag).subst Ty := by
      have hrenTy : HasSubst fun x : Fin 2 × InfinitePlace k ↦
          MvPowerSeries.rename (fun ρ : InfinitePlace k ↦ (x.1, ρ)) (Ty x.2) :=
        hasSubst_of_constantCoeff_zero fun x ↦ by rw [constantCoeff_rename, hTy0]
      rw [subst_comp_subst_apply hrenTy hdiagC]
      have h_inner : (fun x : Fin 2 × InfinitePlace k ↦
          (MvPowerSeries.rename (fun ρ : InfinitePlace k ↦ (x.1, ρ)) (Ty x.2)).subst diagC) =
          fun x ↦ Ty x.2 := by
        funext x
        rw [rename_eq_subst, subst_comp_subst_apply (.X_comp _) hdiagC]
        have hc : (fun ρ : InfinitePlace k ↦
            ((MvPowerSeries.X (R := ℂ_[p]) ∘ fun ρ' : InfinitePlace k ↦ (x.1, ρ')) ρ).subst diagC) =
            MvPowerSeries.X := by
          funext ρ; rw [Function.comp_apply, subst_X hdiagC]
        rw [hc]; exact congrFun subst_self _
      rw [h_inner]
      dsimp only [P_diag, seriesToCp]
      rw [map_subst hdiagR, subst_comp_subst_apply (hdiagR.map _) hTy]
      congr 1; funext x
      simp [diagR, subst_X hTy]
    rw [h_lhs, h_ren 0, h_ren 1, h_P, ← sq] at h1
    exact h1
  -- Normalize `U_p` by its unit constant term `u₀`, deduce `V^2 = G_int(Ty)`, and take the square root.
  let u₀ : valRingCp p := ⟨ιₚ (constantCoeff T.U), h_unit.le⟩
  have hu₀_unit : IsUnit u₀ := isUnit_integer_iff_norm_eq_one.2 h_unit
  let u₀_inv : valRingCp p := ↑hu₀_unit.unit⁻¹
  have hu₀_mul : (u₀_inv : ℂ_[p]) * (u₀ : ℂ_[p]) = 1 := by
    exact_mod_cast Units.inv_mul hu₀_unit.unit
  let V : MvPowerSeries (InfinitePlace k) ℂ_[p] := C (u₀_inv : ℂ_[p]) * T.U.map ιₚ
  have hV0 : constantCoeff V = 1 := by
    simp only [V, map_mul, constantCoeff_C, constantCoeff_map]
    exact hu₀_mul
  have hV_unit : IsUnit V := isUnit_iff_constantCoeff.2 (by rw [hV0]; exact isUnit_one)
  let P_norm : MvPowerSeries (InfinitePlace k) (valRingCp p) := C u₀ * P_diag
  let Q_norm : MvPowerSeries (InfinitePlace k) (valRingCp p) := C (u₀ ^ 3) * H₂
  have hV_poin : rescale (fun _ : InfinitePlace k ↦ (2 : ℂ_[p])) V =
      V ^ 2 * (seriesToCp P_norm).subst Ty := by
    have h_lhs : rescale (fun _ : InfinitePlace k ↦ (2 : ℂ_[p])) V =
        C (u₀_inv : ℂ_[p]) * rescale (fun _ : InfinitePlace k ↦ (2 : ℂ_[p])) (T.U.map ιₚ) := by
      ext d; rw [coeff_C_mul, coeff_rescale, coeff_rescale, coeff_C_mul]; ring
    have h_ser : (seriesToCp P_norm).subst Ty = C (u₀ : ℂ_[p]) * (seriesToCp P_diag).subst Ty := by
      rw [show seriesToCp P_norm = C (u₀ : ℂ_[p]) * seriesToCp P_diag by
            simp [P_norm, seriesToCp, map_mul, map_C],
          ← coe_substAlgHom hTy, map_mul, coe_substAlgHom, subst_C]
    rw [h_lhs, h_poin_diag, h_ser]
    dsimp only [V]
    have hsc : (u₀_inv : ℂ_[p]) ^ 2 * (u₀ : ℂ_[p]) = (u₀_inv : ℂ_[p]) := by
      rw [sq, mul_assoc, hu₀_mul, mul_one]
    calc C (u₀_inv : ℂ_[p]) * ((T.U.map ιₚ) ^ 2 * (seriesToCp P_diag).subst Ty)
        = (C ((u₀_inv : ℂ_[p]) ^ 2) * C (u₀ : ℂ_[p])) *
            ((T.U.map ιₚ) ^ 2 * (seriesToCp P_diag).subst Ty) := by rw [← map_mul, hsc]
      _ = (C (u₀_inv : ℂ_[p]) * T.U.map ιₚ) ^ 2 * (C (u₀ : ℂ_[p]) * (seriesToCp P_diag).subst Ty) := by
          rw [mul_pow, map_pow]; ring
  have hV_dbl : rescale (fun _ : InfinitePlace k ↦ (2 : ℂ_[p])) V =
      V ^ 4 * (seriesToCp Q_norm).subst Ty := by
    have h_lhs : rescale (fun _ : InfinitePlace k ↦ (2 : ℂ_[p])) V =
        C (u₀_inv : ℂ_[p]) * rescale (fun _ : InfinitePlace k ↦ (2 : ℂ_[p])) (T.U.map ιₚ) := by
      ext d; rw [coeff_C_mul, coeff_rescale, coeff_rescale, coeff_C_mul]; ring
    have h_ser : (seriesToCp Q_norm).subst Ty = C ((u₀ : ℂ_[p]) ^ 3) * (seriesToCp H₂).subst Ty := by
      rw [show seriesToCp Q_norm = C ((u₀ : ℂ_[p]) ^ 3) * seriesToCp H₂ by
            simp [Q_norm, seriesToCp, map_mul, map_C, map_pow],
          ← coe_substAlgHom hTy, map_mul, coe_substAlgHom, subst_C]
    rw [h_lhs, hH₂, h_ser]
    dsimp only [V]
    have hsc : (u₀_inv : ℂ_[p]) ^ 4 * (u₀ : ℂ_[p]) ^ 3 = (u₀_inv : ℂ_[p]) := by
      calc (u₀_inv : ℂ_[p]) ^ 4 * (u₀ : ℂ_[p]) ^ 3
          = (u₀_inv : ℂ_[p]) * ((u₀_inv : ℂ_[p]) * (u₀ : ℂ_[p])) ^ 3 := by ring
        _ = (u₀_inv : ℂ_[p]) := by rw [hu₀_mul, one_pow, mul_one]
    calc C (u₀_inv : ℂ_[p]) * ((T.U.map ιₚ) ^ 4 * (seriesToCp H₂).subst Ty)
        = (C ((u₀_inv : ℂ_[p]) ^ 4) * C ((u₀ : ℂ_[p]) ^ 3)) *
            ((T.U.map ιₚ) ^ 4 * (seriesToCp H₂).subst Ty) := by rw [← map_mul, hsc]
      _ = (C (u₀_inv : ℂ_[p]) * T.U.map ιₚ) ^ 4 *
            (C ((u₀ : ℂ_[p]) ^ 3) * (seriesToCp H₂).subst Ty) := by
          rw [mul_pow, map_pow]; ring
  have hP0 : constantCoeff P_norm = 1 := by
    have h1 := congrArg constantCoeff hV_poin
    have h_res0 : constantCoeff (rescale (fun _ : InfinitePlace k ↦ (2 : ℂ_[p])) V) =
        constantCoeff V := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, Finsupp.prod_zero_index, one_mul,
        coeff_zero_eq_constantCoeff_apply]
    rw [h_res0, map_mul (constantCoeff (σ := InfinitePlace k) (R := ℂ_[p])) (V ^ 2),
      map_pow, hV0, one_pow, one_mul,
      constantCoeff_subst_at_origin hTy0, seriesToCp, constantCoeff_map] at h1
    exact Subtype.ext h1.symm
  have hQ0 : constantCoeff Q_norm = 1 := by
    have h1 := congrArg constantCoeff hV_dbl
    have h_res0 : constantCoeff (rescale (fun _ : InfinitePlace k ↦ (2 : ℂ_[p])) V) =
        constantCoeff V := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, Finsupp.prod_zero_index, one_mul,
        coeff_zero_eq_constantCoeff_apply]
    rw [h_res0, map_mul (constantCoeff (σ := InfinitePlace k) (R := ℂ_[p])) (V ^ 4),
      map_pow, hV0, one_pow, one_mul,
      constantCoeff_subst_at_origin hTy0, seriesToCp, constantCoeff_map] at h1
    exact Subtype.ext h1.symm
  have hQ_unit : IsUnit Q_norm := isUnit_iff_constantCoeff.2 (by rw [hQ0]; exact isUnit_one)
  obtain ⟨Q_inv, hQ_mul⟩ := hQ_unit.exists_right_inv
  have hQinv0 : constantCoeff Q_inv = 1 := by
    have h1 := congrArg constantCoeff hQ_mul
    rw [map_mul, map_one, hQ0, one_mul] at h1; exact h1
  let G_int : MvPowerSeries (InfinitePlace k) (valRingCp p) := P_norm * Q_inv
  have hG0 : constantCoeff G_int = 1 := by simp [G_int, hP0, hQinv0]
  have hV_sq : V ^ 2 = (seriesToCp G_int).subst Ty := by
    have h4 : V ^ 2 * (V ^ 2 * (seriesToCp Q_norm).subst Ty) =
        V ^ 2 * (seriesToCp P_norm).subst Ty := by
      rw [← mul_assoc, ← pow_add, show 2 + 2 = 4 by rfl, ← hV_dbl, hV_poin]
    have hcancel : V ^ 2 * (seriesToCp Q_norm).subst Ty = (seriesToCp P_norm).subst Ty :=
      (hV_unit.pow 2).mul_left_cancel h4
    have hmul := congrArg (· * (seriesToCp Q_inv).subst Ty) hcancel
    have hmul_sub (A B : MvPowerSeries (InfinitePlace k) (valRingCp p)) :
        (seriesToCp A).subst Ty * (seriesToCp B).subst Ty = (seriesToCp (A * B)).subst Ty := by
      rw [← coe_substAlgHom hTy, ← map_mul]
      exact congrArg (MvPowerSeries.substAlgHom hTy)
        (map_mul (MvPowerSeries.map (valRingCp p).subtype) A B).symm
    rw [mul_assoc, hmul_sub, hmul_sub, hQ_mul, show seriesToCp (1 : MvPowerSeries _ (valRingCp p)) = 1
      from map_one _, ← coe_substAlgHom hTy, map_one, mul_one, coe_substAlgHom] at hmul
    exact hmul
  have h2_unit : IsUnit (2 : valRingCp p) := isUnit_integer_iff_norm_eq_one.2 <| by
    change ‖(2 : ℂ_[p])‖ = 1
    simpa using (hp.out.coprime_iff_not_dvd.2 (fun h ↦ hp2
      ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h))).norm_natCast_eq_one ℂ_[p]
  -- Extract the unique normalized square root `F_int` of `G_int` via `exists_subst_inv_of_isUnit_det`.
  let sqF : Unit → MvPowerSeries Unit (valRingCp p) :=
    fun _ ↦ C (2 : valRingCp p) * MvPowerSeries.X () + (MvPowerSeries.X ()) ^ 2
  have hsqF0 : ∀ i : Unit, constantCoeff (sqF i) = 0 := fun _ ↦ by simp [sqF]
  have hsqF_det : IsUnit (Matrix.of fun i j : Unit ↦ coeff (Finsupp.single j 1) (sqF i)).det := by
    have h1 : coeff (Finsupp.single () 1) (sqF ()) = 2 := by
      have hsq0 : coeff (Finsupp.single () 1)
          ((MvPowerSeries.X () : MvPowerSeries Unit (valRingCp p)) ^ 2) = 0 := by
        rw [sq, show (MvPowerSeries.X () : MvPowerSeries Unit (valRingCp p)) =
            monomial (Finsupp.single () 1) 1 from rfl,
          monomial_mul_monomial, coeff_monomial]
        simp [← Finsupp.single_add]
      rw [show sqF () = C (2 : valRingCp p) * MvPowerSeries.X () + (MvPowerSeries.X ()) ^ 2 from rfl,
        map_add, coeff_C_mul, coeff_X]
      simp [hsq0]
    simpa [Matrix.det_unique, h1] using h2_unit
  obtain ⟨sqInv, hsqInv0, hsqInv_left, -⟩ := exists_subst_inv_of_isUnit_det sqF hsqF0 hsqF_det
  have hGsub0 : ∀ _ : Unit, constantCoeff (G_int - 1) = 0 := fun _ ↦ by simp [hG0]
  have hGsub : HasSubst (fun _ : Unit ↦ G_int - 1) := hasSubst_of_constantCoeff_zero hGsub0
  let F_int : MvPowerSeries (InfinitePlace k) (valRingCp p) :=
    1 + (sqInv ()).subst (fun _ : Unit ↦ G_int - 1)
  have hF0 : constantCoeff F_int = 1 := by
    simp [F_int, constantCoeff_subst_at_origin hGsub0, hsqInv0]
  have hF_sq : F_int ^ 2 = G_int := by
    have h_id : (1 + sqInv ()) ^ 2 = 1 + MvPowerSeries.X () := by
      have h1 := hsqInv_left ()
      have h_alg : sqF () = (1 + MvPowerSeries.X ()) ^ 2 - 1 := by
        dsimp only [sqF]; rw [add_sq, one_pow, mul_one, ← map_ofNat C 2]; ring
      rw [h_alg, ← coe_substAlgHom (hasSubst_of_constantCoeff_zero hsqInv0), map_sub, map_pow,
        map_add, map_one, coe_substAlgHom, subst_X (hasSubst_of_constantCoeff_zero hsqInv0)] at h1
      linear_combination h1
    have h_ev := congrArg (MvPowerSeries.substAlgHom hGsub) h_id
    rw [map_pow, map_add, map_one, map_add, map_one, coe_substAlgHom, subst_X hGsub] at h_ev
    simpa [F_int] using h_ev
  have hV_eq : V = (seriesToCp F_int).subst Ty := by
    let F_c : MvPowerSeries (InfinitePlace k) ℂ_[p] := (seriesToCp F_int).subst Ty
    have hFc0 : constantCoeff F_c = 1 := by
      dsimp only [F_c]
      rw [constantCoeff_subst_at_origin hTy0, seriesToCp, constantCoeff_map, hF0, map_one]
    have hFc_sq : F_c ^ 2 = V ^ 2 := by
      dsimp only [F_c]
      rw [hV_sq, ← coe_substAlgHom hTy, ← map_pow, ← map_pow, hF_sq]
    have h_prod0 : (V + F_c) * (V - F_c) = 0 := by linear_combination -hFc_sq
    have h_sum_unit : IsUnit (V + F_c) := isUnit_iff_constantCoeff.2 <| by
      rw [map_add, hV0, hFc0, show (1 : ℂ_[p]) + 1 = 2 by norm_num]
      simp
    have h_sub0 : V - F_c = 0 := h_sum_unit.mul_left_cancel (by rw [h_prod0, mul_zero])
    exact sub_eq_zero.1 h_sub0
  have hU_frame : T.U.map ιₚ = (seriesToCp (C u₀ * F_int)).subst Ty := by
    have h1 := congrArg (C (u₀ : ℂ_[p]) * ·) hV_eq
    have h_lhs : C (u₀ : ℂ_[p]) * V = T.U.map ιₚ := by
      dsimp only [V]
      rw [← mul_assoc, ← map_mul, mul_comm (u₀ : ℂ_[p]), hu₀_mul, map_one, one_mul]
    rw [h_lhs] at h1
    rw [h1, show seriesToCp (C u₀ * F_int) = C (u₀ : ℂ_[p]) * seriesToCp F_int by
          simp [seriesToCp, map_mul, map_C],
        ← coe_substAlgHom hTy, map_mul, coe_substAlgHom, subst_C]
  exact T.hasSplitUnitAt_of_integral_addition_and_frame p h_unit h_add ⟨C u₀ * F_int, hU_frame⟩
    h_tan_int h_tan_det

/-! #### 3B. Integral `valRingCp p` Formal Group Law, Endomorphisms, & Prime-to-`p` Division on Any Abelian Scheme over `Spec (𝓞 K₀)` -/

/-- The canonical ring homomorphism `𝓞 K₀ →+* valRingCp p` for `K₀ : IntermediateField ℚ ℂ`. -/
def ringOfIntegersToValRingCp {K₀ : IntermediateField ℚ ℂ} (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    𝓞 K₀ →+* valRingCp p where
  toFun a := ⟨ιₚ (K₀.val (a : K₀)),
    New.norm_iota_le_one_of_isIntegral (a.2.map K₀.val.toRingHom.toIntAlgHom) p⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

/-- Comparison of a complex formal point and a `valRingCp p`-integral formal point along étale
coordinates over `Spec (𝓞 K₀)` (explicit ring hom `α : O →+* ℂ`, avoiding algebra diamonds). -/
lemma comp_eq_comp_of_coords_p {σ τ Y O : Type} [CommRing O] (α : O →+* ℂ)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {S : Scheme.{0}}
    {f : S ⟶ Spec (CommRingCat.of O)} {V : S.Opens} {z : Y → Γ(S, V)}
    (hV : IsAffineOpen V) (hz : IsEtaleChart f V z)
    {x : Spec (CommRingCat.of (MvPowerSeries σ ℂ)) ⟶ S}
    (hx_f : x ≫ f = specMap ((C (σ := σ) (R := ℂ)).comp α))
    (hx_V : LandsIn x V)
    {J : Spec (CommRingCat.of (MvPowerSeries τ (valRingCp p))) ⟶ S} {β : O →+* valRingCp p}
    (hβ : ∀ a : O, (β a : ℂ_[p]) = ιₚ (α a))
    (hJ_f : J ≫ f = specMap ((C (σ := τ) (R := valRingCp p)).comp β))
    (hJ_V : LandsIn J V)
    (h_const : specMap (ιₚ (p := p)) ≫ specMap (constantCoeff (σ := σ) (R := ℂ)) ≫ x =
      specMap (valRingCp p).subtype ≫ specMap (constantCoeff (σ := τ) (R := valRingCp p)) ≫ J)
    (ρ : MvPowerSeries τ (valRingCp p) →+* MvPowerSeries σ ℂ_[p])
    (hρ_C : ∀ c : valRingCp p, ρ (C c) = C (c : ℂ_[p]))
    (hρ_const : ∀ F : MvPowerSeries τ (valRingCp p),
      constantCoeff (ρ F) = ((constantCoeff F : valRingCp p) : ℂ_[p]))
    (h_coords : ∀ y, ρ (ofSection (z y) _ J) = MvPowerSeries.map ιₚ (ofSection (z y) _ x)) :
    specMap (MvPowerSeries.map (σ := σ) (ιₚ (p := p))) ≫ x = specMap ρ ≫ J := by
  let b : CommRingCat.of O ⟶ CommRingCat.of ℂ_[p] := CommRingCat.ofHom ((ιₚ (p := p)).comp α)
  let x₀ : Spec (CommRingCat.of ℂ_[p]) ⟶ S :=
    specMap (ιₚ (p := p)) ≫ specMap (constantCoeff (σ := σ) (R := ℂ)) ≫ x
  have hx₀ : x₀ ≫ f = Spec.map b := by
    change (specMap (ιₚ (p := p)) ≫ specMap (constantCoeff (σ := σ) (R := ℂ)) ≫ x) ≫ f = _
    rw [Category.assoc, Category.assoc, hx_f, ← Spec.map_comp, ← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ by simp [b]))
  have h₀ : LandsIn x₀ V := (hx_V.comp _).comp _
  have h_val (y : Y) : ofSection (z y) _ x₀ = ιₚ (constantCoeff (ofSection (z y) _ x)) := by
    change ofSection (z y) _ (specMap (ιₚ (p := p)) ≫
      specMap (constantCoeff (σ := σ) (R := ℂ)) ≫ x) = _
    rw [isRegularOn_ofSection (z y) (ofHom (ιₚ (p := p))) _ (hx_V.comp _),
      isRegularOn_ofSection (z y) (ofHom (constantCoeff (σ := σ) (R := ℂ))) _ hx_V]
    rfl
  obtain ⟨_, -, h_unique⟩ := existsUnique_formalPoint_of_coords hV hz hx₀ h₀
    (fun y ↦ MvPowerSeries.map ιₚ (ofSection (z y) _ x)) fun y ↦ by rw [h_val, constantCoeff_map]
  refine (h_unique _ ⟨?_, hx_V.comp _, fun y ↦ ?_, ?_⟩).trans
    (h_unique _ ⟨?_, hJ_V.comp _, fun y ↦ ?_, ?_⟩).symm
  · rw [Category.assoc, hx_f, ← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ by simp [b]))
  · exact isRegularOn_ofSection (z y) (ofHom (MvPowerSeries.map (σ := σ) (ιₚ (p := p)))) x hx_V
  · change _ = specMap (ιₚ (p := p)) ≫ specMap (constantCoeff (σ := σ) (R := ℂ)) ≫ x
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    refine congrArg (· ≫ x) (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun F ↦ by simp)))
  · rw [Category.assoc, hJ_f, ← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ by simp [b, hρ_C, hβ]))
  · exact (isRegularOn_ofSection (z y) (ofHom ρ) J hJ_V).trans (h_coords y)
  · change _ = specMap (ιₚ (p := p)) ≫ specMap (constantCoeff (σ := σ) (R := ℂ)) ≫ x
    rw [h_const, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    refine congrArg (· ≫ J) (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun F ↦ by
      simp [hρ_const])))

/-- **Integral `valRingCp p` formal group law, integral endomorphisms, AND prime-to-`p` division
(`IsIntegralAt.add` + `IsIntegralAt.smul`) on ANY abelian scheme `A` over `Spec (𝓞 K₀)`:**
given an abelian scheme `A` over `Spec (𝓞 K₀)` with a holomorphic additive map
`e : (X → ℂ) →+ (Over.mk (complexBase K₀.val.toRingHom) ⟶ A)` and an affine étale chart `(V, z)`
containing the integral zero section `0 : 𝟙_ _ ⟶ A`, constructs for EVERY prime `p`:
1. the universal integral formal point `I_p : Spec (valRingCp p)[[Y]] ⟶ A.left` matching the
   Taylor point `x` of `e` via `specMap (map ιₚ) ≫ x = specMap (coordinatePullback T hT0) ≫ I_p`;
2. the integral formal group law `G_add : Y → MvPowerSeries (Fin 2 × Y) (valRingCp p)` satisfying
   `((T y).subst (fun i ↦ X (0, i) + X (1, i))) = (seriesToCp (G_add y)).subst (fun v ↦ rename (fun i ↦ (v.1, i)) (T v.2))`;
3. for EVERY endomorphism `φ : A ⟶ A` (`0 ≫ φ = 0`) intertwining a diagonal `a : X → ℂ` on `e`
   and EVERY `N : ℕ` with `p.Coprime N`, an integral series `G_{φ/N} : Y → MvPowerSeries Y (valRingCp p)`
   such that `(T y).subst (fun i ↦ C (ιₚ (a i) / (N : ℂ_[p])) * X i) = (seriesToCp (G_{φ/N} y)).subst T`
   (using our Multivariate Formal Inverse Function Theorem `exists_subst_inv_of_isUnit_det` on `[N]_{G_add}`!). -/
theorem exists_integral_formalGroup_and_divEnd_over_ringOfIntegers
    {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {K₀ : IntermediateField ℚ ℂ} {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {A : Over (Spec (CommRingCat.of (𝓞 K₀)))} [IsAbelianScheme A]
    (e : (X → ℂ) →+ (Over.mk (complexBase K₀.val.toRingHom) ⟶ A))
    (he : ∀ z : X → ℂ, HolomorphicAt (fun w ↦ (e w).left) z)
    {V : A.left.Opens} (hV : IsAffineOpen V)
    {z : Y → Γ(A.left, V)} (hz : IsEtaleChart A.hom V z)
    (h0 : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K₀)))) ⟶ A).left V)
    {x : Spec (CommRingCat.of (MvPowerSeries X ℂ)) ⟶ A.left}
    (hx : IsTaylorPoint (fun w ↦ (e w).left) x) :
    let β_p := ringOfIntegersToValRingCp (K₀ := K₀) p
    let T (y : Y) : MvPowerSeries X ℂ_[p] :=
      (ofSection (z y) _ x).map ιₚ - C (ιₚ (ofSection (z y) _ (e 0).left))
    ∃ (hT0 : ∀ y, constantCoeff (T y) = 0)
      (I_p : Spec (CommRingCat.of (MvPowerSeries Y (valRingCp p))) ⟶ A.left),
      I_p ≫ A.hom = specMap ((C (σ := Y) (R := valRingCp p)).comp β_p) ∧
      LandsIn I_p V ∧
      specMap (constantCoeff (σ := Y) (R := valRingCp p)) ≫ I_p =
        specMap β_p ≫ (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K₀)))) ⟶ A).left ∧
      specMap (MvPowerSeries.map (σ := X) (ιₚ (p := p))) ≫ x =
        specMap (coordinatePullback T hT0) ≫ I_p ∧
      (∀ y : Y, ∃ G : MvPowerSeries (Fin 2 × Y) (valRingCp p),
        (T y).subst (fun i : X ↦ (MvPowerSeries.X (0, i) + MvPowerSeries.X (1, i) :
            MvPowerSeries (Fin 2 × X) ℂ_[p])) =
          (seriesToCp G).subst fun v : Fin 2 × Y ↦
            MvPowerSeries.rename (fun i : X ↦ (v.1, i)) (T v.2)) ∧
      (∀ (φ : A ⟶ A), (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K₀)))) ⟶ A) ≫ φ = 0 →
        ∀ (a : X → ℂ), (∀ w : X → ℂ, e (fun i ↦ a i * w i) = e w ≫ φ) →
        ∀ (N : ℕ), p.Coprime N →
        ∀ y : Y, ∃ G : MvPowerSeries Y (valRingCp p),
          (T y).subst (fun i : X ↦
            (C (ιₚ (a i) / (N : ℂ_[p])) * MvPowerSeries.X i : MvPowerSeries X ℂ_[p])) =
            (seriesToCp G).subst T) := by
  intro β_p T
  let α_K : 𝓞 K₀ →+* ℂ := K₀.val.toRingHom.comp (algebraMap (𝓞 K₀) K₀)
  have hβ : ∀ a : 𝓞 K₀, (β_p a : ℂ_[p]) = ιₚ (α_K a) := fun _ ↦ rfl
  let x₀_p : Spec (CommRingCat.of (valRingCp p)) ⟶ A.left :=
    specMap β_p ≫ (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K₀)))) ⟶ A).left
  have hx₀p_f : x₀_p ≫ A.hom = specMap β_p := by
    change (specMap β_p ≫ (0 : 𝟙_ _ ⟶ A).left) ≫ A.hom = _
    rw [Category.assoc, show (0 : 𝟙_ _ ⟶ A).left ≫ A.hom = 𝟙 _ from Over.w (0 : 𝟙_ _ ⟶ A)]
    exact Category.comp_id _
  have hx₀p_V : LandsIn x₀_p V := h0.comp _
  have he0_eq : (e 0).left = complexBase K₀.val.toRingHom ≫ (0 : 𝟙_ _ ⟶ A).left := by
    let π : Over.mk (complexBase K₀.val.toRingHom) ⟶ Over.mk (𝟙 _) :=
      Over.homMk (complexBase K₀.val.toRingHom)
    have h : π ≫ (0 : Over.mk (𝟙 _) ⟶ A) = 0 := New.comp_zero π
    change (e 0).left = (π ≫ (0 : Over.mk (𝟙 _) ⟶ A)).left
    rw [map_zero, h]
  have h_const_0 : specMap (ιₚ (p := p)) ≫ (e 0).left = specMap (valRingCp p).subtype ≫ x₀_p := by
    rw [he0_eq]
    change specMap (ιₚ (p := p)) ≫ complexBase K₀.val.toRingHom ≫ (0 : 𝟙_ _ ⟶ A).left =
      specMap (valRingCp p).subtype ≫ specMap β_p ≫ (0 : 𝟙_ _ ⟶ A).left
    rw [← Category.assoc, ← Category.assoc, complexBase, specMap, specMap, specMap, specMap,
      ← Spec.map_comp, ← Spec.map_comp]
    refine congrArg (· ≫ _) (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ rfl)))
  have h0_V_ℂ : LandsIn (e 0).left V := he0_eq ▸ h0.comp _
  have hx_V : LandsIn x V := (hx h0_V_ℂ).1
  have hx_f : x ≫ A.hom = specMap ((C (σ := X) (R := ℂ)).comp α_K) := by
    rw [hx.comp_eq_of_forall (f := A.hom) (b := complexBase K₀.val.toRingHom) fun w ↦ Over.w (e w)]
    change specMap _ ≫ specMap _ = specMap _
    rw [← Spec.map_comp]; rfl
  have hx_const : specMap (constantCoeff (σ := X) (R := ℂ)) ≫ x = (e 0).left := hx.constantCoeff_comp
  have hT0 (y : Y) : constantCoeff (T y) = 0 := by
    have hc1 : constantCoeff (ofSection (z y) _ x) = ofSection (z y) _ (e 0).left := by
      rw [← hx_const]
      exact (isRegularOn_ofSection (z y) (ofHom (constantCoeff (σ := X) (R := ℂ))) x hx_V).symm
    dsimp only [T]
    rw [map_sub, constantCoeff_map, constantCoeff_C, hc1, sub_self]
  -- Universal integral formal point `I_p` along `(V, z)`.
  obtain ⟨I_p, ⟨hIp_f, hIp_V, hIp_coords, hIp_const⟩, -⟩ :=
    existsUnique_formalPoint (ι := Y) hV hz hx₀p_f hx₀p_V
  let cz (y : Y) : valRingCp p := ofSection (z y) _ x₀_p
  have hcz_eq (y : Y) : ((cz y : valRingCp p) : ℂ_[p]) = ιₚ (ofSection (z y) _ (e 0).left) := by
    have h1 := isRegularOn_ofSection (z y) (ofHom (valRingCp p).subtype) x₀_p hx₀p_V
    have h2 := isRegularOn_ofSection (z y) (ofHom (ιₚ (p := p))) (e 0).left h0_V_ℂ
    exact h1.symm.trans ((congrArg (ofSection (z y) _) h_const_0.symm).trans h2)
  have h_cmp : specMap (MvPowerSeries.map (σ := X) (ιₚ (p := p))) ≫ x =
      specMap (coordinatePullback T hT0) ≫ I_p := by
    refine comp_eq_comp_of_coords_p α_K hV hz hx_f hx_V hβ hIp_f hIp_V ?_
      (coordinatePullback T hT0) (coordinatePullback_C T hT0) (constantCoeff_coordinatePullback T hT0)
      fun y ↦ ?_
    · rw [hx_const, h_const_0, hIp_const]
    · rw [hIp_coords, map_add, coordinatePullback_C, coordinatePullback_X, hcz_eq]
      dsimp only [T]; ring
  -- Integral formal group law `G_add` on `I_p`.
  let aC (k : Fin 2) : Fin 2 → X → ℂ := fun k' _ ↦ if k' = k then 1 else 0
  let aV (k : Fin 2) : Fin 2 → Y → valRingCp p := fun k' _ ↦ if k' = k then 1 else 0
  let bC : Spec (CommRingCat.of (MvPowerSeries (Fin 2 × X) ℂ)) ⟶ Spec (CommRingCat.of (𝓞 K₀)) :=
    specMap ((C (σ := Fin 2 × X) (R := ℂ)).comp α_K)
  let bV : Spec (CommRingCat.of (MvPowerSeries (Fin 2 × Y) (valRingCp p))) ⟶ Spec (CommRingCat.of (𝓞 K₀)) :=
    specMap ((C (σ := Fin 2 × Y) (R := valRingCp p)).comp β_p)
  have hxk (k : Fin 2) : (specMap (pull (aC k)).toRingHom ≫ x) ≫ A.hom = bC := by
    rw [Category.assoc, hx_f, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ pull_C _ _))
  let x' (k : Fin 2) : Over.mk bC ⟶ A := Over.homMk (specMap (pull (aC k)).toRingHom ≫ x) (hxk k)
  have hIpk (k : Fin 2) : (specMap (pull (aV k)).toRingHom ≫ I_p) ≫ A.hom = bV := by
    rw [Category.assoc, hIp_f, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ pull_C _ _))
  let Ip' (k : Fin 2) : Over.mk bV ⟶ A := Over.homMk (specMap (pull (aV k)).toRingHom ≫ I_p) (hIpk k)
  let sumIp : Spec (CommRingCat.of (MvPowerSeries (Fin 2 × Y) (valRingCp p))) ⟶ A.left :=
    (Ip' 0 + Ip' 1).left
  let G_add (y : Y) : MvPowerSeries (Fin 2 × Y) (valRingCp p) := ofSection (z y) _ sumIp - C (cz y)
  have hblock (v : Fin 2 × Y) : constantCoeff (block T v) = 0 :=
    (origin_pull _ _).trans (hT0 v.2)
  let ρ₂ := coordinatePullback (block T) hblock
  have h_i (k : Fin 2) :
      specMap (MvPowerSeries.map (σ := Fin 2 × X) (ιₚ (p := p))) ≫ (x' k).left =
        specMap (ρ₂.comp (pull (aV k)).toRingHom) ≫ I_p := by
    refine comp_eq_comp_of_coords_p α_K hV hz (Over.w (x' k)) (hx_V.comp _) hβ hIp_f hIp_V ?_ _
      (fun c ↦ by change ρ₂ (pull (aV k) (C c)) = _; rw [pull_C]; exact coordinatePullback_C _ _ c)
      (fun F ↦ by change constantCoeff (ρ₂ (pull (aV k) F)) = _; rw [constantCoeff_coordinatePullback, origin_pull])
      fun y ↦ ?_
    · have h1 : specMap (constantCoeff (σ := Fin 2 × X) (R := ℂ)) ≫ (x' k).left =
          specMap (constantCoeff (σ := X) (R := ℂ)) ≫ x := by
        change specMap _ ≫ specMap _ ≫ x = _
        rw [← Category.assoc, ← Spec.map_comp]
        exact congrArg (· ≫ x) (congrArg Spec.map
          (CommRingCat.hom_ext (RingHom.ext fun F ↦ origin_pull _ F)))
      rw [h1, hx_const, h_const_0, hIp_const]
    · change ρ₂ (pull (aV k) (ofSection (z y) _ I_p)) =
        MvPowerSeries.map ιₚ (ofSection (z y) _ (specMap (pull (aC k)).toRingHom ≫ x))
      rw [hIp_coords, map_add, pull_C, pull_X_single, map_add, coordinatePullback_C,
        coordinatePullback_X, isRegularOn_ofSection (z y) (ofHom (pull (aC k)).toRingHom) x hx_V]
      change C ((cz y : valRingCp p) : ℂ_[p]) + block T (k, y) =
        MvPowerSeries.map ιₚ (pull (aC k) (ofSection (z y) _ x))
      rw [map_pull]
      have h_a : (fun (k' : Fin 2) (i : X) ↦ ιₚ (aC k k' i)) =
          fun (k' : Fin 2) (_ : X) ↦ if k' = k then (1 : ℂ_[p]) else 0 := by
        funext k' i; simp [aC, apply_ite]
      rw [h_a, hcz_eq]
      change C (ιₚ (ofSection (z y) _ (e 0).left)) +
          pull (fun k' _ ↦ if k' = k then (1 : ℂ_[p]) else 0)
            ((ofSection (z y) _ x).map ιₚ - C (ιₚ (ofSection (z y) _ (e 0).left))) = _
      rw [map_sub, pull_C]; ring
  let bP : Spec (CommRingCat.of (MvPowerSeries (Fin 2 × X) ℂ_[p])) ⟶ Spec (CommRingCat.of (𝓞 K₀)) :=
    specMap ((C (σ := Fin 2 × X) (R := ℂ_[p])).comp ((ιₚ (p := p)).comp α_K))
  let G_p : Over.mk bP ⟶ Over.mk bC :=
    Over.homMk (specMap (MvPowerSeries.map (σ := Fin 2 × X) (ιₚ (p := p)))) (by
      change specMap _ ≫ specMap _ = specMap _
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ by simp)))
  let H_p : Over.mk bP ⟶ Over.mk bV :=
    Over.homMk (specMap ρ₂) (by
      change specMap _ ≫ specMap _ = specMap _
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦
        (coordinatePullback_C (block T) hblock (β_p a)).trans (congrArg C (hβ a)))))
  have h_ii (k : Fin 2) : G_p ≫ x' k = H_p ≫ Ip' k := by
    ext
    change specMap _ ≫ (x' k).left = specMap ρ₂ ≫ specMap (pull (aV k)).toRingHom ≫ I_p
    rw [h_i k, ← Category.assoc, ← Spec.map_comp]; rfl
  have h_add_x : specMap (pull fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ)).toRingHom ≫ x =
      (x' 0 + x' 1).left := taylorPoint_add_of_addHom e he hx (x' 0) (x' 1) rfl rfl
  have h_star : specMap (MvPowerSeries.map (σ := Fin 2 × X) (ιₚ (p := p))) ≫
      (specMap (pull fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ)).toRingHom ≫ x) = specMap ρ₂ ≫ sumIp := by
    rw [h_add_x]
    change (G_p ≫ (x' 0 + x' 1)).left = (H_p ≫ (Ip' 0 + Ip' 1)).left
    rw [comp_add, comp_add, h_ii 0, h_ii 1]
  have hsum_V : LandsIn sumIp V := by
    refine landsIn_of_constantCoeff ?_
    let C0 : Over.mk (specMap β_p) ⟶ Over.mk bV :=
      Over.homMk (specMap (constantCoeff (σ := Fin 2 × Y) (R := valRingCp p))) (by
        change specMap _ ≫ specMap _ = specMap _
        rw [← Spec.map_comp]
        exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ by simp)))
    have h0left : (0 : Over.mk (specMap β_p) ⟶ A).left = x₀_p := by
      have h := congrArg (fun k ↦ k.left) (comp_zero (toUnit (Over.mk (specMap β_p))) :
        toUnit _ ≫ (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K₀)))) ⟶ A) = 0)
      exact h.symm
    have hC0 (k : Fin 2) : C0 ≫ Ip' k = 0 := by
      ext
      change specMap _ ≫ specMap (pull (aV k)).toRingHom ≫ I_p = (0 : Over.mk (specMap β_p) ⟶ A).left
      rw [← Category.assoc, ← Spec.map_comp, h0left, ← hIp_const]
      exact congrArg (· ≫ I_p) (congrArg Spec.map
        (CommRingCat.hom_ext (RingHom.ext fun F ↦ origin_pull _ F)))
    change LandsIn (C0 ≫ (Ip' 0 + Ip' 1)).left V
    rw [comp_add, hC0, hC0, add_zero, h0left]
    exact hx₀p_V
  have h_add_law (y : Y) :
      (T y).subst (fun i : X ↦ (MvPowerSeries.X (0, i) + MvPowerSeries.X (1, i) :
          MvPowerSeries (Fin 2 × X) ℂ_[p])) =
        (seriesToCp (G_add y)).subst fun v : Fin 2 × Y ↦
          MvPowerSeries.rename (fun i : X ↦ (v.1, i)) (T v.2) := by
    have h_lhs_eq : MarkedFrame.pull (fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ_[p])) (T y) =
        (T y).subst (fun i : X ↦ (MvPowerSeries.X (0, i) + MvPowerSeries.X (1, i) :
          MvPowerSeries (Fin 2 × X) ℂ_[p])) := by
      rw [MarkedFrame.pull, substAlgHom_apply]
      congr 1; funext i; simp [Fin.sum_univ_two]
    have h_blk_eq : block T = fun v : Fin 2 × Y ↦ MvPowerSeries.rename (fun i : X ↦ (v.1, i)) (T v.2) := by
      funext ⟨k, y'⟩
      rw [block, MarkedFrame.pull, substAlgHom_apply, rename_eq_subst]
      congr 1; funext i
      fin_cases k <;> simp
    rw [← h_lhs_eq, ← h_blk_eq]
    have e1 : (seriesToCp (G_add y)).subst (block T) = ρ₂ (G_add y) :=
      (substAlgHom_apply (hasSubst_of_constantCoeff_zero hblock) _).symm
    have e2 : ρ₂ (ofSection (z y) _ sumIp) = MvPowerSeries.map ιₚ
        (MarkedFrame.pull (fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ)) (ofSection (z y) _ x)) :=
      ((isRegularOn_ofSection (z y) (ofHom ρ₂) sumIp hsum_V).symm.trans
        (congrArg (ofSection (z y) _) h_star.symm)).trans
        ((isRegularOn_ofSection (z y)
          (ofHom (MvPowerSeries.map (σ := Fin 2 × X) (ιₚ (p := p)))) _ (hx_V.comp _)).trans
          (congrArg (MvPowerSeries.map ιₚ) (isRegularOn_ofSection (z y)
            (ofHom (MarkedFrame.pull fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ)).toRingHom) x hx_V)))
    rw [e1]
    dsimp only [T, G_add]
    rw [map_sub, map_sub, e2, map_pull, coordinatePullback_C, hcz_eq]
    have h_one : (fun (k : Fin 2) (i : X) ↦ ιₚ ((fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ)) k i)) =
        fun _ _ ↦ (1 : ℂ_[p]) := by funext k i; simp
    rw [h_one, pull_C]
  -- Helper: any integral endomorphism `φ : A ⟶ A` (`0 ≫ φ = 0`) intertwining diagonal `a` on `e`
  -- gives an integral power series tuple `G_φ : Y → MvPowerSeries Y (valRingCp p)`.
  let bIp : Spec (CommRingCat.of (MvPowerSeries Y (valRingCp p))) ⟶ Spec (CommRingCat.of (𝓞 K₀)) :=
    specMap ((C (σ := Y) (R := valRingCp p)).comp β_p)
  let I_over : Over.mk bIp ⟶ A := Over.homMk I_p hIp_f
  have h_end_series :
      ∀ (φ : A ⟶ A), (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K₀)))) ⟶ A) ≫ φ = 0 →
      ∀ (a : X → ℂ), (∀ w : X → ℂ, e (fun i ↦ a i * w i) = e w ≫ φ) →
      ∃ G_φ : Y → MvPowerSeries Y (valRingCp p),
        (∀ y, constantCoeff (G_φ y) = 0) ∧
        (∀ y, G_φ y = ofSection (z y) _ (I_p ≫ φ.left) - C (cz y)) ∧
        (∀ y, (T y).subst (fun i : X ↦ (C (ιₚ (a i)) * MvPowerSeries.X i : MvPowerSeries X ℂ_[p])) =
          (seriesToCp (G_φ y)).subst T) := by
    intro φ hφ0 a hφe
    have hIφ_V : LandsIn (I_p ≫ φ.left) V := by
      refine landsIn_of_constantCoeff ?_
      rw [← Category.assoc, hIp_const]
      change LandsIn ((specMap β_p ≫ (0 : 𝟙_ _ ⟶ A).left) ≫ φ.left) V
      rw [Category.assoc, show (0 : 𝟙_ _ ⟶ A).left ≫ φ.left = (0 : 𝟙_ _ ⟶ A).left from
        congrArg (fun k ↦ k.left) hφ0]
      exact hx₀p_V
    let G_φ (y : Y) : MvPowerSeries Y (valRingCp p) := ofSection (z y) _ (I_p ≫ φ.left) - C (cz y)
    have hGφ0 (y : Y) : constantCoeff (G_φ y) = 0 := by
      dsimp only [G_φ]
      rw [map_sub, constantCoeff_C]
      have h1 : constantCoeff (ofSection (z y) _ (I_p ≫ φ.left)) = cz y := by
        have h2 := isRegularOn_ofSection (z y) (ofHom (constantCoeff (σ := Y) (R := valRingCp p)))
          (I_p ≫ φ.left) hIφ_V
        rw [← Category.assoc, hIp_const] at h2
        have h3 : (specMap β_p ≫ (0 : 𝟙_ _ ⟶ A).left) ≫ φ.left = x₀_p := by
          rw [Category.assoc, show (0 : 𝟙_ _ ⟶ A).left ≫ φ.left = (0 : 𝟙_ _ ⟶ A).left from
            congrArg (fun k ↦ k.left) hφ0]
        rw [h3] at h2
        exact h2.symm
      rw [h1, sub_self]
    -- Compare `specMap (rescale a) ≫ x` and `x ≫ φ.left` as Taylor points of `w ↦ (e (a * w)).left`.
    have hx_φ : specMap (rescale a) ≫ x = x ≫ φ.left := by
      have h1 : IsTaylorPoint (fun w : X → ℂ ↦ (e (fun i ↦ a i * w i)).left)
          (specMap (rescale a) ≫ x) := by
        intro U hU
        have hU0 : LandsIn (e 0).left U := by
          have hz : (fun i : X ↦ a i * (0 : X → ℂ) i) = 0 := by funext i; simp
          change LandsIn (e (fun i : X ↦ a i * (0 : X → ℂ) i)).left U at hU
          rwa [hz] at hU
        refine ⟨(hx hU0).1.comp _, fun g hg v ↦ ?_⟩
        rw [hg (ofHom (rescale a)) x (hx hU0).1]
        have h_al : alongLine v (rescale a (g _ x)) = alongLine (a * v) (g _ x) := by
          simp only [alongLine, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            rescale_rescale]
        change alongLine v (rescale a (g _ x)) = _
        rw [h_al, (hx hU0).2 g hg (a * v)]
        congr 1; funext c; congr 2; funext i; simp [mul_left_comm]
      have h2 : IsTaylorPoint (fun w : X → ℂ ↦ (e (fun i ↦ a i * w i)).left) (x ≫ φ.left) := by
        have h := hx.comp_hom φ.left
        have h_eq : (fun w : X → ℂ ↦ (e w).left ≫ φ.left) = fun w ↦ (e fun i ↦ a i * w i).left :=
          funext fun w ↦ (congrArg (fun k ↦ k.left) (hφe w)).symm
        rwa [h_eq] at h
      exact h1.unique h2
    refine ⟨G_φ, hGφ0, fun _ ↦ rfl, fun y ↦ ?_⟩
    have h_lhs_resc : (T y).subst (fun i : X ↦ (C (ιₚ (a i)) * MvPowerSeries.X i : MvPowerSeries X ℂ_[p])) =
        rescale (ιₚ ∘ a) (T y) := by
      rw [rescale_eq_subst]
      congr 1; funext i; simp [smul_eq_C_mul]
    rw [h_lhs_resc]
    have e1 : (seriesToCp (G_φ y)).subst T = coordinatePullback T hT0 (G_φ y) :=
      (substAlgHom_apply (hasSubst_of_constantCoeff_zero hT0) _).symm
    have h_pull_eq : specMap (MvPowerSeries.map (σ := X) (ιₚ (p := p))) ≫ (x ≫ φ.left) =
        specMap (coordinatePullback T hT0) ≫ (I_p ≫ φ.left) := by
      rw [← Category.assoc, h_cmp, Category.assoc]
    have e2 : coordinatePullback T hT0 (ofSection (z y) _ (I_p ≫ φ.left)) =
        MvPowerSeries.map ιₚ (rescale a (ofSection (z y) _ x)) := by
      calc coordinatePullback T hT0 (ofSection (z y) _ (I_p ≫ φ.left))
          = ofSection (z y) _ (specMap (coordinatePullback T hT0) ≫ (I_p ≫ φ.left)) :=
              (isRegularOn_ofSection (z y) (ofHom (coordinatePullback T hT0)) _ hIφ_V).symm
        _ = ofSection (z y) _ (specMap (MvPowerSeries.map (σ := X) (ιₚ (p := p))) ≫ (specMap (rescale a) ≫ x)) := by
              rw [hx_φ, h_pull_eq]
        _ = MvPowerSeries.map ιₚ (ofSection (z y) _ (specMap (rescale a) ≫ x)) :=
              isRegularOn_ofSection (z y) (ofHom (MvPowerSeries.map (σ := X) (ιₚ (p := p)))) _ (hx_V.comp _)
        _ = MvPowerSeries.map ιₚ (rescale a (ofSection (z y) _ x)) :=
              congrArg (MvPowerSeries.map ιₚ) (isRegularOn_ofSection (z y) (ofHom (rescale a)) x hx_V)
    have h_map_resc (F : MvPowerSeries X ℂ) :
        MvPowerSeries.map ιₚ (rescale a F) = rescale (ιₚ ∘ a) (MvPowerSeries.map ιₚ F) := by
      ext d
      rw [coeff_map, coeff_rescale, coeff_rescale, coeff_map, map_mul, map_finsuppProd]
      congr 1
      exact Finsupp.prod_congr fun i _ ↦ map_pow ιₚ (a i) _
    rw [e1]
    dsimp only [G_φ, T]
    rw [map_sub, map_sub, e2, h_map_resc, coordinatePullback_C, hcz_eq]
    congr 1
    ext d
    rw [coeff_rescale, coeff_C]
    split_ifs with hd
    · subst hd; simp
    · simp
  -- Show linear part of `G_add` is `(X (0, y) + X (1, y))`, hence `[N]` has linear part `N • 1`,
  -- then invert `[N]` over `valRingCp p` via `exists_subst_inv_of_isUnit_det`!
  have h_Gadd_axis (side : Fin 2) (y : Y) :
      (G_add y).subst (fun v : Fin 2 × Y ↦
          if v.1 = side then (MvPowerSeries.X v.2 : MvPowerSeries Y (valRingCp p)) else 0) =
        MvPowerSeries.X y := by
    let a_side : Fin 2 × Y → MvPowerSeries Y (valRingCp p) :=
      fun v ↦ if v.1 = side then MvPowerSeries.X v.2 else 0
    let p_s : MvPowerSeries (Fin 2 × Y) (valRingCp p) →+* MvPowerSeries Y (valRingCp p) :=
      (substAlgHom (a := a_side) (hasSubst_of_constantCoeff_zero (fun v ↦ by
        dsimp only [a_side]; split_ifs <;> simp))).toRingHom
    have hps_apply (F : MvPowerSeries (Fin 2 × Y) (valRingCp p)) :
        p_s F = F.subst (fun v : Fin 2 × Y ↦
          if v.1 = side then (MvPowerSeries.X v.2 : MvPowerSeries Y (valRingCp p)) else 0) :=
      substAlgHom_apply _ F
    have hps_C (c : valRingCp p) : p_s (C c) = C c := by rw [hps_apply, subst_C]
    have hps_X (v : Fin 2 × Y) :
        p_s (MvPowerSeries.X v) = if v.1 = side then MvPowerSeries.X v.2 else 0 := by
      rw [hps_apply, subst_X (hasSubst_of_constantCoeff_zero fun w ↦ by split_ifs <;> simp)]
    let Q_s : Over.mk bIp ⟶ Over.mk bV :=
      Over.homMk (specMap p_s) (by
        change specMap p_s ≫ specMap _ = specMap _
        rw [← Spec.map_comp]
        exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ hps_C _)))
    have hQs_same : Q_s ≫ Ip' side = I_over := by
      ext
      change specMap p_s ≫ specMap (pull (aV side)).toRingHom ≫ I_p = I_p
      rw [← Category.assoc, ← Spec.map_comp]
      obtain ⟨_, -, h_uniq⟩ := existsUnique_formalPoint (ι := Y) hV hz hx₀p_f hx₀p_V
      refine (h_uniq _ ⟨?_, hIp_V.comp _, fun y' ↦ ?_, ?_⟩).trans
        (h_uniq I_p ⟨hIp_f, hIp_V, hIp_coords, hIp_const⟩).symm
      · rw [Category.assoc, hIp_f, ← Spec.map_comp]
        exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ by
          change p_s (MarkedFrame.pull (aV side) (C (β_p a))) = C (β_p a)
          rw [pull_C, hps_C]))
      · rw [isRegularOn_ofSection (z y') (ofHom (MarkedFrame.pull (aV side)).toRingHom ≫ ofHom p_s) I_p hIp_V,
          hIp_coords]
        change p_s (MarkedFrame.pull (aV side) (C (cz y') + MvPowerSeries.X y')) = C (cz y') + MvPowerSeries.X y'
        rw [map_add, pull_C, pull_X_single, map_add, hps_C, hps_X]
        simp
      · change specMap _ ≫ specMap _ ≫ I_p = x₀_p
        rw [← Category.assoc, ← Spec.map_comp, ← hIp_const]
        exact congrArg (· ≫ I_p) (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun F ↦ by
          change constantCoeff (p_s (pull (aV side) F)) = constantCoeff F
          rw [hps_apply, constantCoeff_subst_centered (fun v ↦ by split_ifs <;> simp), origin_pull])))
    have hQs_other (k : Fin 2) (hk : k ≠ side) : Q_s ≫ Ip' k = 0 := by
      let zeroIp : Over.mk bIp ⟶ A :=
        Over.homMk (specMap (C (σ := Y) (R := valRingCp p)) ≫ x₀_p) (by
          rw [Category.assoc, hx₀p_f, ← Spec.map_comp]; rfl)
      have h_z_eq : (0 : Over.mk bIp ⟶ A) = zeroIp := by
        have h : toUnit (Over.mk bIp) ≫ (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K₀)))) ⟶ A) = 0 :=
          comp_zero (toUnit (Over.mk bIp))
        ext
        change (0 : Over.mk bIp ⟶ A).left = specMap (C (σ := Y) (R := valRingCp p)) ≫ x₀_p
        rw [← h]
        change (specMap ((C (σ := Y) (R := valRingCp p)).comp β_p)) ≫ (0 : 𝟙_ _ ⟶ A).left =
          specMap (C (σ := Y) (R := valRingCp p)) ≫ specMap β_p ≫ (0 : 𝟙_ _ ⟶ A).left
        rw [← Category.assoc, specMap, specMap, specMap, ← Spec.map_comp]
        rfl
      rw [h_z_eq]
      ext
      change specMap p_s ≫ specMap (MarkedFrame.pull (aV k)).toRingHom ≫ I_p =
        specMap (C (σ := Y) (R := valRingCp p)) ≫ x₀_p
      rw [← Category.assoc, ← Spec.map_comp, ← hIp_const, ← Category.assoc, ← Spec.map_comp]
      refine congrArg (· ≫ I_p) (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun F ↦ ?_)))
      change p_s (MarkedFrame.pull (aV k) F) = C (constantCoeff F)
      rw [hps_apply, MarkedFrame.pull, substAlgHom_apply,
        subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (by simp))
          (hasSubst_of_constantCoeff_zero (fun v ↦ by split_ifs <;> simp))]
      have h0 : (fun y' : Y ↦ (∑ t : Fin 2, aV k t y' • (MvPowerSeries.X (t, y') :
            MvPowerSeries (Fin 2 × Y) (valRingCp p))).subst
            (fun v : Fin 2 × Y ↦ if v.1 = side then (MvPowerSeries.X v.2 : MvPowerSeries Y (valRingCp p)) else 0)) =
          fun _ ↦ (0 : MvPowerSeries Y (valRingCp p)) := by
        funext y'
        rw [← coe_substAlgHom (hasSubst_of_constantCoeff_zero (fun v ↦ by split_ifs <;> simp)),
          map_sum]
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        rw [map_smul, substAlgHom_apply, subst_X (hasSubst_of_constantCoeff_zero (fun v ↦ by split_ifs <;> simp))]
        by_cases htk : t = k
        · subst htk; simp [hk]
        · simp [aV, htk]
      rw [h0]
      ext d
      rw [coeff_subst (hasSubst_of_constantCoeff_zero (fun _ ↦ by simp))]
      rw [finsum_eq_single _ 0]
      · simp [coeff_C, coeff_one]
      · intro α hα
        obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hα
        have hprod0 : (α.prod fun _ m ↦ (0 : MvPowerSeries Y (valRingCp p)) ^ m) = 0 := by
          rw [Finsupp.prod]
          refine Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hj) ?_
          rw [zero_pow hj]
        rw [hprod0, map_zero, smul_zero]
    have hQs_sum : Q_s ≫ (Ip' 0 + Ip' 1) = I_over := by
      rw [comp_add]
      fin_cases side
      · rw [hQs_same, hQs_other 1 one_ne_zero, add_zero]
      · rw [hQs_other 0 zero_ne_one, hQs_same, zero_add]
    have h_ev : p_s (ofSection (z y) _ sumIp) = ofSection (z y) _ I_p := by
      have h1 := isRegularOn_ofSection (z y) (ofHom p_s) sumIp hsum_V
      have h2 : specMap p_s ≫ sumIp = I_p := congrArg (fun k ↦ k.left) hQs_sum
      rw [h2] at h1
      exact h1.symm
    rw [← hps_apply]
    dsimp only [G_add]
    rw [map_sub, h_ev, hps_C, hIp_coords]
    ring
  have hGadd0 (y : Y) : constantCoeff (G_add y) = 0 := by
    have h1 := congrArg constantCoeff (h_Gadd_axis 0 y)
    rw [constantCoeff_subst_centered (fun v ↦ by split_ifs <;> simp), constantCoeff_X] at h1
    exact h1
  have hGadd_lin (side : Fin 2) (y y' : Y) :
      coeff (Finsupp.single (side, y') 1) (G_add y) = if y = y' then 1 else 0 := by
    have h1 := congrArg (coeff (Finsupp.single y' 1)) (h_Gadd_axis side y)
    have h1_rhs : coeff (Finsupp.single y' 1) (MvPowerSeries.X y : MvPowerSeries Y (valRingCp p)) =
        if y = y' then 1 else 0 := by
      rw [coeff_X]
      by_cases h : y = y'
      · subst h; simp
      · rw [ite_eq_right h, ite_eq_right (fun heq ↦ h ((Finsupp.single_left_inj one_ne_zero).1 heq).symm)]
    rw [h1_rhs] at h1
    have h2 : coeff (Finsupp.single y' 1)
        ((G_add y).subst (fun v : Fin 2 × Y ↦ if v.1 = side then MvPowerSeries.X v.2 else 0)) =
        coeff (Finsupp.single (side, y') 1) (G_add y) := by
      rw [coeff_subst (hasSubst_of_constantCoeff_zero (fun v ↦ by split_ifs <;> simp))]
      rw [finsum_eq_single _ (Finsupp.single (side, y') 1)]
      · simp [Finsupp.prod_single_index, coeff_X]
      · intro α hα
        by_cases hdeg1 : α.degree = 1
        · have hne0 : α ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hdeg1; exact zero_ne_one hdeg1
          obtain ⟨v, hv⟩ := Finsupp.ne_iff.1 hne0
          have hα_eq : α = Finsupp.single v 1 := by
            ext u
            by_cases hu : u = v
            · subst hu
              have hle : α u ≤ α.degree := by
                rw [Finsupp.degree_eq_sum]
                exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
              have hpos : 1 ≤ α u := Nat.pos_of_ne_zero hv
              have : α u = 1 := by omega
              simp [this]
            · have h2' : α v + α u ≤ α.degree := by
                rw [Finsupp.degree_eq_sum, ← Finset.sum_pair (Ne.symm hu)]
                exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
              have hpos : 1 ≤ α v := Nat.pos_of_ne_zero hv
              have : α u = 0 := by omega
              simp [hu, this]
          rw [hα_eq, Finsupp.prod_single_index (by simp), pow_one]
          by_cases hvs : v.1 = side
          · rw [ite_eq_left hvs, coeff_X]
            have hne_y' : y' ≠ v.2 := fun heq ↦ hα (by rw [hα_eq, ← hvs, heq])
            rw [ite_eq_right (fun h ↦ hne_y' ((Finsupp.single_left_inj one_ne_zero).1 h)), smul_zero]
          · rw [ite_eq_right hvs, map_zero, smul_zero]
        · by_cases hdeg0 : α.degree = 0
          · have hα0 : α = 0 := (Finsupp.degree_eq_zero_iff α).1 hdeg0
            rw [hα0, coeff_zero_eq_constantCoeff, hGadd0, zero_smul]
          · have hdeg2 : 1 < α.degree := by omega
            have hmem := finsuppProd_mem_orderIdeal_of_degree_ge
              (A := fun v : Fin 2 × Y ↦ if v.1 = side then (MvPowerSeries.X v.2 : MvPowerSeries Y (valRingCp p)) else 0)
              (fun v ↦ mem_orderIdeal_one_iff.2 (by split_ifs <;> simp)) α (Finsupp.single y' 1)
              (by simpa using hdeg2)
            rw [hmem, smul_zero]
    rw [← h2, h1]
  -- Now prove `[N]` on `I_p` has linear part `N • 1`.
  have h_nsmul_lin : ∀ (N : ℕ),
      ∃ G_N : Y → MvPowerSeries Y (valRingCp p),
        (∀ y, constantCoeff (G_N y) = 0) ∧
        (∀ y, G_N y = ofSection (z y) _ (I_p ≫ (N • 𝟙 A).left) - C (cz y)) ∧
        (∀ y y', coeff (Finsupp.single y' 1) (G_N y) = if y = y' then (N : valRingCp p) else 0) := by
    intro N
    induction N with
    | zero =>
      refine ⟨fun _ ↦ 0, fun _ ↦ by simp, fun y ↦ ?_, fun y y' ↦ by simp⟩
      have h0_eq : I_p ≫ ((0 : ℕ) • 𝟙 A).left = specMap (C (σ := Y) (R := valRingCp p)) ≫ x₀_p := by
        have h1 : I_over ≫ ((0 : ℕ) • 𝟙 A) = 0 := by simp
        have h2 : (0 : Over.mk bIp ⟶ A).left = specMap (C (σ := Y) (R := valRingCp p)) ≫ x₀_p := by
          have hc : toUnit (Over.mk bIp) ≫ (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K₀)))) ⟶ A) = 0 :=
            comp_zero (toUnit (Over.mk bIp))
          rw [← hc]
          change (specMap ((C (σ := Y) (R := valRingCp p)).comp β_p)) ≫ (0 : 𝟙_ _ ⟶ A).left =
            specMap (C (σ := Y) (R := valRingCp p)) ≫ specMap β_p ≫ (0 : 𝟙_ _ ⟶ A).left
          rw [← Category.assoc, specMap, specMap, specMap, ← Spec.map_comp]
          rfl
        exact (congrArg (fun k ↦ k.left) h1).trans h2
      rw [h0_eq, isRegularOn_ofSection (z y) (ofHom (C (σ := Y) (R := valRingCp p))) x₀_p hx₀p_V]
      change 0 = C (cz y) - C (cz y)
      rw [sub_self]
    | succ N ih =>
      obtain ⟨G_N, hGN0, hGN_eq, hGN_lin⟩ := ih
      let G_next (y : Y) : MvPowerSeries Y (valRingCp p) :=
        (G_add y).subst (fun v : Fin 2 × Y ↦ if v.1 = 0 then G_N v.2 else MvPowerSeries.X v.2)
      let a_N : Fin 2 × Y → MvPowerSeries Y (valRingCp p) :=
        fun v ↦ if v.1 = 0 then G_N v.2 else MvPowerSeries.X v.2
      let p_N : MvPowerSeries (Fin 2 × Y) (valRingCp p) →+* MvPowerSeries Y (valRingCp p) :=
        (substAlgHom (a := a_N) (hasSubst_of_constantCoeff_zero (fun v ↦ by
          dsimp only [a_N]; split_ifs <;> simp [hGN0]))).toRingHom
      have hpN_apply (F : MvPowerSeries (Fin 2 × Y) (valRingCp p)) :
          p_N F = F.subst (fun v : Fin 2 × Y ↦ if v.1 = 0 then G_N v.2 else MvPowerSeries.X v.2) :=
        substAlgHom_apply _ F
      have hpN_C (c : valRingCp p) : p_N (C c) = C c := by rw [hpN_apply, subst_C]
      have hpN_X (v : Fin 2 × Y) :
          p_N (MvPowerSeries.X v) = if v.1 = 0 then G_N v.2 else MvPowerSeries.X v.2 := by
        rw [hpN_apply, subst_X (hasSubst_of_constantCoeff_zero fun w ↦ by split_ifs <;> simp [hGN0])]
      let Q_N : Over.mk bIp ⟶ Over.mk bV :=
        Over.homMk (specMap p_N) (by
          change specMap p_N ≫ specMap _ = specMap _
          rw [← Spec.map_comp]
          exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ hpN_C _)))
      have hIN_V : LandsIn (I_p ≫ (N • 𝟙 A).left) V := by
        refine landsIn_of_constantCoeff ?_
        rw [← Category.assoc, hIp_const]
        change LandsIn ((specMap β_p ≫ (0 : 𝟙_ _ ⟶ A).left) ≫ (N • 𝟙 A).left) V
        have h0N : (0 : 𝟙_ _ ⟶ A) ≫ (N • 𝟙 A) = 0 := by rw [comp_nsmul, Category.comp_id, nsmul_zero]
        rw [Category.assoc, show (0 : 𝟙_ _ ⟶ A).left ≫ (N • 𝟙 A).left = (0 : 𝟙_ _ ⟶ A).left from
          congrArg (fun k ↦ k.left) h0N]
        exact hx₀p_V
      have hQN_0 : Q_N ≫ Ip' 0 = I_over ≫ (N • 𝟙 A) := by
        ext
        change specMap p_N ≫ specMap (pull (aV 0)).toRingHom ≫ I_p = I_p ≫ (N • 𝟙 A).left
        rw [← Category.assoc, ← Spec.map_comp]
        obtain ⟨_, -, h_uniq⟩ := existsUnique_formalPoint_of_coords hV hz hx₀p_f hx₀p_V
          (fun y ↦ C (cz y) + G_N y) (fun y ↦ by simp [hGN0]; rfl)
        refine (h_uniq _ ⟨?_, hIp_V.comp _, fun y ↦ ?_, ?_⟩).trans (h_uniq _ ⟨?_, hIN_V, fun y ↦ ?_, ?_⟩).symm
        · rw [Category.assoc, hIp_f, ← Spec.map_comp]
          exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ by
            change p_N (MarkedFrame.pull (aV 0) (C (β_p a))) = C (β_p a)
            rw [pull_C, hpN_C]))
        · rw [isRegularOn_ofSection (z y) (ofHom (MarkedFrame.pull (aV 0)).toRingHom ≫ ofHom p_N) I_p hIp_V,
            hIp_coords]
          change p_N (MarkedFrame.pull (aV 0) (C (cz y) + MvPowerSeries.X y)) = _
          rw [map_add, pull_C, pull_X_single, map_add, hpN_C, hpN_X]; simp
        · change specMap _ ≫ specMap _ ≫ I_p = x₀_p
          rw [← Category.assoc, ← Spec.map_comp, ← hIp_const]
          exact congrArg (· ≫ I_p) (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun F ↦ by
            change constantCoeff (p_N (MarkedFrame.pull (aV 0) F)) = constantCoeff F
            rw [hpN_apply, constantCoeff_subst_centered (fun v ↦ by split_ifs <;> simp [hGN0]), origin_pull])))
        · rw [Category.assoc, Over.w, hIp_f]
        · rw [hGN_eq y]; ring
        · rw [← Category.assoc, hIp_const]
          change (specMap β_p ≫ (0 : 𝟙_ _ ⟶ A).left) ≫ (N • 𝟙 A).left = x₀_p
          have h0N : (0 : 𝟙_ _ ⟶ A) ≫ (N • 𝟙 A) = 0 := by rw [comp_nsmul, Category.comp_id, nsmul_zero]
          rw [Category.assoc, show (0 : 𝟙_ _ ⟶ A).left ≫ (N • 𝟙 A).left = (0 : 𝟙_ _ ⟶ A).left from
            congrArg (fun k ↦ k.left) h0N]
      have hQN_1 : Q_N ≫ Ip' 1 = I_over := by
        ext
        change specMap p_N ≫ specMap (MarkedFrame.pull (aV 1)).toRingHom ≫ I_p = I_p
        rw [← Category.assoc, ← Spec.map_comp]
        obtain ⟨_, -, h_uniq⟩ := existsUnique_formalPoint (ι := Y) hV hz hx₀p_f hx₀p_V
        refine (h_uniq _ ⟨?_, hIp_V.comp _, fun y ↦ ?_, ?_⟩).trans
          (h_uniq I_p ⟨hIp_f, hIp_V, hIp_coords, hIp_const⟩).symm
        · rw [Category.assoc, hIp_f, ← Spec.map_comp]
          exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ by
            change p_N (MarkedFrame.pull (aV 1) (C (β_p a))) = C (β_p a)
            rw [pull_C, hpN_C]))
        · rw [isRegularOn_ofSection (z y) (ofHom (MarkedFrame.pull (aV 1)).toRingHom ≫ ofHom p_N) I_p hIp_V,
            hIp_coords]
          change p_N (MarkedFrame.pull (aV 1) (C (cz y) + MvPowerSeries.X y)) = C (cz y) + MvPowerSeries.X y
          rw [map_add, pull_C, pull_X_single, map_add, hpN_C, hpN_X]; simp
        · change specMap _ ≫ specMap _ ≫ I_p = x₀_p
          rw [← Category.assoc, ← Spec.map_comp, ← hIp_const]
          exact congrArg (· ≫ I_p) (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun F ↦ by
            change constantCoeff (p_N (MarkedFrame.pull (aV 1) F)) = constantCoeff F
            rw [hpN_apply, constantCoeff_subst_centered (fun v ↦ by split_ifs <;> simp [hGN0]), origin_pull])))
      have hQN_sum : Q_N ≫ (Ip' 0 + Ip' 1) = I_over ≫ ((N + 1) • 𝟙 A) := by
        rw [comp_add, hQN_0, hQN_1, succ_nsmul, comp_add, Category.comp_id]
      refine ⟨G_next, fun y ↦ by
          dsimp only [G_next]
          rw [constantCoeff_subst_centered (fun v ↦ by split_ifs <;> simp [hGN0]), hGadd0],
        fun y ↦ ?_, fun y y' ↦ ?_⟩
      · have h_ev := isRegularOn_ofSection (z y) (ofHom p_N) sumIp hsum_V
        have h_eq_m : specMap p_N ≫ sumIp = I_p ≫ ((N + 1) • 𝟙 A).left := congrArg (fun k ↦ k.left) hQN_sum
        rw [h_eq_m] at h_ev
        dsimp only [G_next]
        rw [← hpN_apply]
        dsimp only [G_add]
        rw [map_sub, hpN_C, h_ev]
        rfl
      · dsimp only [G_next]
        rw [coeff_subst (hasSubst_of_constantCoeff_zero (fun v ↦ by split_ifs <;> simp [hGN0]))]
        have h_supp : (Function.support fun α : Fin 2 × Y →₀ ℕ ↦
            coeff α (G_add y) • coeff (Finsupp.single y' 1)
              (α.prod fun v m ↦ (if v.1 = 0 then G_N v.2 else MvPowerSeries.X v.2) ^ m)) ⊆
            Finset.univ.image (fun v : Fin 2 × Y ↦ Finsupp.single v 1) := by
          intro α hα
          rw [Function.mem_support] at hα
          rw [Finset.mem_coe, Finset.mem_image]
          by_cases hdeg0 : α.degree = 0
          · have hα0 : α = 0 := (Finsupp.degree_eq_zero_iff α).1 hdeg0
            exact absurd (by rw [hα0, coeff_zero_eq_constantCoeff, hGadd0, zero_smul]) hα
          · by_cases hdeg1 : α.degree = 1
            · have hne0 : α ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hdeg1; exact zero_ne_one hdeg1
              obtain ⟨v, hv⟩ := Finsupp.ne_iff.1 hne0
              refine ⟨v, Finset.mem_univ v, ?_⟩
              ext u
              by_cases hu : u = v
              · subst hu
                have hle : α u ≤ α.degree := by
                  rw [Finsupp.degree_eq_sum]
                  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
                have hpos : 1 ≤ α u := Nat.pos_of_ne_zero hv
                have : α u = 1 := by omega
                simp [this]
              · have h2' : α v + α u ≤ α.degree := by
                  rw [Finsupp.degree_eq_sum, ← Finset.sum_pair (Ne.symm hu)]
                  exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
                have hpos : 1 ≤ α v := Nat.pos_of_ne_zero hv
                have : α u = 0 := by omega
                simp [hu, this]
            · have hdeg2 : 1 < α.degree := by omega
              have hmem := finsuppProd_mem_orderIdeal_of_degree_ge
                (A := fun v : Fin 2 × Y ↦ if v.1 = 0 then G_N v.2 else (MvPowerSeries.X v.2 : MvPowerSeries Y (valRingCp p)))
                (fun v ↦ mem_orderIdeal_one_iff.2 (by split_ifs <;> simp [hGN0])) α (Finsupp.single y' 1)
                (by simpa using hdeg2)
              exact absurd (by rw [hmem, smul_zero]) hα
        rw [finsum_eq_sum_of_support_subset _ h_supp,
          Finset.sum_image (fun v₁ _ v₂ _ h ↦ (Finsupp.single_left_inj one_ne_zero).1 h),
          Fintype.sum_prod_type, Fin.sum_univ_two]
        have h_term0 : ∑ w : Y, coeff (Finsupp.single ((0 : Fin 2), w) 1) (G_add y) •
            coeff (Finsupp.single y' 1) ((Finsupp.single ((0 : Fin 2), w) 1).prod fun v m ↦
              (if v.1 = 0 then G_N v.2 else MvPowerSeries.X v.2) ^ m) =
            if y = y' then (N : valRingCp p) else 0 := by
          rw [Finset.sum_eq_single y]
          · simp [Finsupp.prod_single_index, hGadd_lin 0 y y, hGN_lin y y']
          · intro w _ hne; simp [hGadd_lin 0 y w, Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ y) h
        have h_term1 : ∑ w : Y, coeff (Finsupp.single ((1 : Fin 2), w) 1) (G_add y) •
            coeff (Finsupp.single y' 1) ((Finsupp.single ((1 : Fin 2), w) 1).prod fun v m ↦
              (if v.1 = 0 then G_N v.2 else MvPowerSeries.X v.2) ^ m) =
            if y = y' then 1 else 0 := by
          rw [Finset.sum_eq_single y]
          · simp [Finsupp.prod_single_index, hGadd_lin 1 y y, coeff_X, Finsupp.single_left_inj one_ne_zero, eq_comm]
          · intro w _ hne; simp [hGadd_lin 1 y w, Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ y) h
        have h_both := congrArg₂ HAdd.hAdd h_term0 h_term1
        refine h_both.trans ?_
        split_ifs <;> simp
  refine ⟨hT0, I_p, hIp_f, hIp_V, hIp_const, h_cmp, fun y ↦ ⟨G_add y, h_add_law y⟩,
    fun φ hφ0 a hφe N hN ↦ ?_⟩
  obtain ⟨G_φ, hGφ0, -, hGφ_eq⟩ := h_end_series φ hφ0 a hφe
  have hN_zero : (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K₀)))) ⟶ A) ≫ (N • 𝟙 A) = 0 := by
    rw [comp_nsmul, Category.comp_id, nsmul_zero]
  have hN_e (w : X → ℂ) : e (fun i ↦ (N : ℂ) * w i) = e w ≫ (N • 𝟙 A) := by
    have h1 : (fun i : X ↦ (N : ℂ) * w i) = N • w := by funext i; simp [nsmul_eq_mul]
    rw [h1, map_nsmul, comp_nsmul, Category.comp_id]
  obtain ⟨G_N, hGN0, hGN_eq, hGN_sub⟩ := h_end_series (N • 𝟙 A) hN_zero (fun _ ↦ (N : ℂ)) hN_e
  obtain ⟨G_N', -, hGN'_eq, hGN'_lin⟩ := h_nsmul_lin N
  have hGN_eq_GN' : G_N = G_N' := funext fun y ↦ (hGN_eq y).trans (hGN'_eq y).symm
  have hGN_det : IsUnit (Matrix.of fun y y' : Y ↦ coeff (Finsupp.single y' 1) (G_N y)).det := by
    have hmat : Matrix.of (fun y y' : Y ↦ coeff (Finsupp.single y' 1) (G_N y)) =
        Matrix.diagonal fun _ : Y ↦ (N : valRingCp p) := by
      ext y y'
      rw [hGN_eq_GN', Matrix.of_apply, hGN'_lin, Matrix.diagonal_apply]
    rw [hmat, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ]
    have hN_unit : IsUnit (N : valRingCp p) :=
      isUnit_integer_iff_norm_eq_one.2 (by simpa using hN.norm_natCast_eq_one ℂ_[p])
    exact hN_unit.pow _
  obtain ⟨G_N_inv, hGNinv0, -, hGNinv_left⟩ := exists_subst_inv_of_isUnit_det G_N hGN0 hGN_det
  have hN_ne : (N : ℂ_[p]) ≠ 0 := by
    have hnorm : ‖(N : ℂ_[p])‖ = 1 := hN.norm_natCast_eq_one ℂ_[p]
    exact norm_ne_zero_iff.1 (by simp [hnorm])
  have h_inv_T (y : Y) :
      (T y).subst (fun i : X ↦ (C ((N : ℂ_[p])⁻¹) * MvPowerSeries.X i : MvPowerSeries X ℂ_[p])) =
        (seriesToCp (G_N_inv y)).subst T := by
    let sInv : X → MvPowerSeries X ℂ_[p] := fun i ↦ C ((N : ℂ_[p])⁻¹) * MvPowerSeries.X i
    have hsInv : HasSubst sInv := hasSubst_of_constantCoeff_zero fun i ↦ by simp [sInv]
    let T_inv : Y → MvPowerSeries X ℂ_[p] := fun y' ↦ (T y').subst sInv
    have hTinv0 (y' : Y) : constantCoeff (T_inv y') = 0 :=
      (constantCoeff_subst_centered (fun i ↦ by simp [sInv]) _).trans (hT0 y')
    have h_step (y' : Y) : T y' = (seriesToCp (G_N y')).subst T_inv := by
      have h1 := congrArg (fun S : MvPowerSeries X ℂ_[p] ↦ S.subst sInv) (hGN_sub y')
      have h_lhs_s : ((T y').subst fun i ↦ C (ιₚ (N : ℂ)) * MvPowerSeries.X i).subst sInv = T y' := by
        rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun _ ↦ by simp) hsInv]
        have h_id : (fun i : X ↦ (C (ιₚ (N : ℂ)) * MvPowerSeries.X i).subst sInv) = MvPowerSeries.X := by
          funext i
          rw [← coe_substAlgHom hsInv, map_mul, substAlgHom_apply, subst_C, substAlgHom_X]
          simp only [sInv, map_natCast, ← mul_assoc]
          rw [show (N : MvPowerSeries X ℂ_[p]) = C (N : ℂ_[p]) from (map_natCast C N).symm,
            ← map_mul, mul_inv_cancel₀ hN_ne, map_one, one_mul]
        rw [h_id, subst_self]
        rfl
      rw [h_lhs_s, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hT0) hsInv] at h1
      exact h1
    have h_T_eq : T = fun y' ↦ (seriesToCp (G_N y')).subst T_inv := funext h_step
    change T_inv y = (seriesToCp (G_N_inv y)).subst T
    have h_comp : (seriesToCp (G_N_inv y)).subst (fun y' ↦ seriesToCp (G_N y')) = MvPowerSeries.X y := by
      have hmap := congrArg seriesToCp (hGNinv_left y)
      rw [seriesToCp, map_subst (hasSubst_of_constantCoeff_zero hGN0), map_X] at hmap
      exact hmap
    have h_sub_GN : HasSubst fun y' : Y ↦ seriesToCp (G_N y') :=
      hasSubst_of_constantCoeff_zero fun y' ↦ by rw [seriesToCp, constantCoeff_map, hGN0 y', map_zero]
    rw [h_T_eq, ← subst_comp_subst_apply h_sub_GN (hasSubst_of_constantCoeff_zero hTinv0), h_comp,
      subst_X (hasSubst_of_constantCoeff_zero hTinv0)]
  intro y
  refine ⟨(G_φ y).subst G_N_inv, ?_⟩
  have h_sub_mul : (fun i : X ↦ (C (ιₚ (a i) / (N : ℂ_[p])) * MvPowerSeries.X i : MvPowerSeries X ℂ_[p])) =
      fun i : X ↦ (C (ιₚ (a i)) * MvPowerSeries.X i).subst
        (fun j : X ↦ C ((N : ℂ_[p])⁻¹) * MvPowerSeries.X j) := by
    funext i
    rw [← coe_substAlgHom (hasSubst_of_constantCoeff_zero fun _ ↦ by simp),
      map_mul, substAlgHom_apply, subst_C, substAlgHom_X, ← mul_assoc, ← map_mul, div_eq_mul_inv]
  rw [h_sub_mul, ← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun _ ↦ by simp)
    (hasSubst_of_constantCoeff_zero fun _ ↦ by simp), hGφ_eq y,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hT0)
      (hasSubst_of_constantCoeff_zero fun _ ↦ by simp)]
  have h_inv_fn : (fun j : Y ↦ (T j).subst fun i ↦ C ((N : ℂ_[p])⁻¹) * MvPowerSeries.X i) =
      fun j : Y ↦ (seriesToCp (G_N_inv j)).subst T := funext h_inv_T
  rw [h_inv_fn, ← subst_comp_subst_apply
    (hasSubst_of_constantCoeff_zero fun j ↦ by rw [seriesToCp, constantCoeff_map, hGNinv0 j, map_zero])
    (hasSubst_of_constantCoeff_zero hT0)]
  congr 1
  rw [seriesToCp, map_subst (hasSubst_of_constantCoeff_zero hGNinv0)]

/-! #### 3C. General-`k` `HasShiftAt` from Integral Base-Changed Sections on `M_F`, & `ERH.HostTheta` + `(U₀, Y₀)` + `IsIntegralAt` + `HasSplitUnitAt` -/

private lemma complexBase_eq_comp_ringOfIntegersIncl {K₀ L : IntermediateField ℚ ℂ} (hKL : K₀ ≤ L) :
    complexBase K₀.val.toRingHom =
      complexBase L.val.toRingHom ≫ specMap (ringOfIntegersIncl hKL) := by
  simp only [complexBase, specMap, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl))

open Filter Limits in
open scoped Topology in
/-- Lifting a holomorphic family `e` on `A / Spec (𝓞 K₀)` to the base change
`pullback A.hom (specMap (ringOfIntegersIncl hKL))` along `K₀ ≤ L` preserves holomorphy at `0`. -/
private lemma holomorphicAt_pullback_ringOfIntegers
    {X : Type} [Fintype X] {K₀ L : IntermediateField ℚ ℂ} (hKL : K₀ ≤ L)
    {A : Over (Spec (CommRingCat.of (𝓞 K₀)))}
    (e : (X → ℂ) → (Over.mk (complexBase K₀.val.toRingHom) ⟶ A))
    (he : HolomorphicAt (fun w ↦ (e w).left) 0)
    {V : A.left.Opens} (hV : IsAffineOpen V) (h0 : LandsIn (e 0).left V) :
    HolomorphicAt
      (fun w : X → ℂ ↦
        pullback.lift (e w).left (complexBase L.val.toRingHom)
          ((Over.w (e w)).trans (complexBase_eq_comp_ringOfIntegersIncl hKL))) 0 := by
  let g := specMap (ringOfIntegersIncl hKL)
  let p := pullback.fst A.hom g
  let q := pullback.snd A.hom g
  let W : (Spec (CommRingCat.of (𝓞 L))).Opens := ⊤
  let T : (Spec (CommRingCat.of (𝓞 K₀))).Opens := ⊤
  let D := p ⁻¹ᵁ V ⊓ q ⁻¹ᵁ W
  let pt (w : X → ℂ) := pullback.lift (e w).left (complexBase L.val.toRingHom)
    ((Over.w (e w)).trans (complexBase_eq_comp_ringOfIntegersIncl hKL))
  have hpx (w) : pt w ≫ p = (e w).left := pullback.lift_fst _ _ _
  have hqy (w) : pt w ≫ q = complexBase L.val.toRingHom := pullback.lift_snd _ _ _
  have hnear : ∀ᶠ w in 𝓝 (0 : X → ℂ), LandsIn (pt w) D := by
    filter_upwards [(he (isRegularOn_ofSection (0 : Γ(A.left, V))) h0).1] with w hw
    exact landsIn_inf.2 ⟨landsIn_preimage.2 ((hpx w).symm ▸ hw), landsIn_preimage.2 fun _ _ ↦ trivial⟩
  have hsq : IsPullback p q A.hom g := IsPullback.of_hasPullback A.hom g
  have hV_le : V ≤ A.hom ⁻¹ᵁ T := by simp [T]
  have hW_le : W ≤ g ⁻¹ᵁ T := by simp [T]
  have hT : IsAffineOpen T := isAffineOpen_top _
  have hW : IsAffineOpen W := isAffineOpen_top _
  have : IsAffine V := hV
  have : IsAffine W := hW
  have : IsAffine T := hT
  have haff : IsAffineOpen D :=
    .of_isIso (Scheme.Hom.isPullback_resLE hsq hW_le hV_le (show D = _ from rfl)).isoPullback.hom
  have hiso := isIso_pushoutSection_of_isAffineOpen hsq hW_le hV_le (show D = _ from rfl) hT hW hV
  have hgen := CommRingCat.closure_range_union_range_eq_top_of_isPushout
    ((isIso_pushoutSection_iff hsq hW_le hV_le (show D = _ from rfl)).1 hiso)
  let eval (s : Γ(pullback A.hom g, D)) (w : X → ℂ) := ofSection s (CommRingCat.of ℂ) (pt w)
  let B : Subring Γ(pullback A.hom g, D) :=
    { carrier := {s | AnalyticAt ℂ (eval s) 0}
      one_mem' := (analyticAt_const (v := (1 : ℂ))).congr (hnear.mono fun w h ↦ by simp [eval, ofSection_eq h])
      zero_mem' := (analyticAt_const (v := (0 : ℂ))).congr (hnear.mono fun w h ↦ by simp [eval, ofSection_eq h])
      add_mem' := fun {s t} hs ht ↦ (hs.add ht).congr (hnear.mono fun w h ↦ by simp [eval, ofSection_eq h])
      mul_mem' := fun {s t} hs ht ↦ (hs.mul ht).congr (hnear.mono fun w h ↦ by simp [eval, ofSection_eq h])
      neg_mem' := fun {s} hs ↦ hs.neg.congr (hnear.mono fun w h ↦ by simp [eval, ofSection_eq h]) }
  have htop : B = ⊤ := by
    apply top_unique
    rw [← hgen, Subring.closure_le]
    rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · exact (he (isRegularOn_ofSection s) h0).2.congr (hnear.mono fun w h ↦ by
        simp only [eval, ofSection_appLE p _ _ h, hpx])
    · exact (analyticAt_const (v := ofSection s (CommRingCat.of ℂ) (complexBase L.val.toRingHom))).congr
        (hnear.mono fun w h ↦ by simp only [eval, ofSection_appLE q _ _ h, hqy])
  exact HasGermAt.of_affine haff hnear fun s ↦ show s ∈ B from htop ▸ Subring.mem_top s

open Filter Limits in
open scoped Topology in
/-- **General-`k` `ERH.HostTheta.HasShiftAt p S` from integral sections on base changes of `M_F`:**
on an integral CM host `CubicalFibreModel` `M_F / Spec (𝓞 K₀)` with étale chart `(V_F, z_F)` around
`M_F.origin`, if for every isogeny `δ : 𝓞 P.F` (`δ * star δ = N`, `p.Coprime N`) and `δ`-torsion
point `y : P.F` (`δ * y ∈ 𝓞 P.F`) the twisted-isogeny translate `thetaShift (hostImage y) S.Θ (star δ · w)`
matches `B_F w ^ N * s_L (exp_F_L w)` near `0` for a regular function `s_L` on the base change of
`V_F` to `Spec (𝓞 L)` (`K₀ ≤ L`), then `T.HasShiftAt p S` holds automatically via the universal
`valRingCp p`-integral formal point `I_p` of `M_F`. -/
theorem ERH.HostTheta.hasShiftAt_of_integral_hostSections
    {P : Parameters k} (K₀ : IntermediateField ℚ ℂ)
    (M_F : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K₀))))
    (exp_F : (InfinitePlace k → ℂ) →+ (Over.mk (complexBase K₀.val.toRingHom) ⟶ M_F.group))
    (hexp_hol : ∀ z : InfinitePlace k → ℂ, HolomorphicAt (fun w ↦ (exp_F w).left) z)
    (σ : InfinitePlace k → ℂ)
    (V_F : M_F.X.Opens) (hV_F : IsAffineOpen V_F)
    (z_F : InfinitePlace k → Γ(M_F.X, V_F)) (hz_F : IsEtaleChart M_F.group.hom V_F z_F)
    (h0_V : LandsIn M_F.origin V_F)
    (B_F : (InfinitePlace k → ℂ) → ℂ) (hB_an : AnalyticAt ℂ B_F 0)
    (T : ERH.HostTheta P) (hTσ : T.σ = σ)
    (hT_U : ∀ v : InfinitePlace k → ℂ, alongLine v T.U =
      taylorAtZero fun c : ℂ ↦ B_F fun ρ ↦ σ ρ * (c * v ρ))
    (x : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace k) ℂ)) ⟶ M_F.X)
    (hx : IsTaylorPoint (fun w : InfinitePlace k → ℂ ↦ (exp_F fun ρ ↦ σ ρ * w ρ).left) x)
    (hT_Y : ∀ ρ : InfinitePlace k, T.Y ρ =
      ofSection (z_F ρ) _ x - C (ofSection (z_F ρ) _ (exp_F 0).left))
    (p : ℕ) [Fact p.Prime] [PadicPlace p] {b₀ : ℕ} (S : ERH.HostSection P b₀)
    (h_sec : ∀ (δ : 𝓞 P.F) (N : ℕ), δ * star δ = (N : 𝓞 P.F) → p.Coprime N →
      ∀ y : P.F, (∃ c : 𝓞 P.F, (c : P.F) = (δ : P.F) * y) →
      ∃ (L : IntermediateField ℚ ℂ) (hKL : K₀ ≤ L)
        (s_L : PointFn (pullback M_F.group.hom (specMap (ringOfIntegersIncl hKL)))),
        s_L.IsRegularOn (pullback.fst M_F.group.hom (specMap (ringOfIntegersIncl hKL)) ⁻¹ᵁ V_F) ∧
        ∀ᶠ w : InfinitePlace k → ℂ in 𝓝 0,
          (fockForm (InfinitePlace k)).thetaShift (P.hostImage y) S.Θ
              (fun ρ ↦ P.hostEmb ρ ((star δ : 𝓞 P.F) : P.F) * w ρ) =
            B_F w ^ N * s_L (CommRingCat.of ℂ)
              (pullback.lift (exp_F w).left (complexBase L.val.toRingHom)
                ((Over.w (exp_F w)).trans (complexBase_eq_comp_ringOfIntegersIncl hKL)))) :
    T.HasShiftAt p S := by
  let scaleF : (InfinitePlace k → ℂ) →L[ℂ] (InfinitePlace k → ℂ) :=
    ContinuousLinearMap.pi fun ρ : InfinitePlace k ↦ σ ρ • ContinuousLinearMap.proj ρ
  let e_σ : (InfinitePlace k → ℂ) →+ (Over.mk (complexBase K₀.val.toRingHom) ⟶ M_F.group) :=
    exp_F.comp scaleF.toLinearMap.toAddMonoidHom
  have he_σ_hol (w : InfinitePlace k → ℂ) : HolomorphicAt (fun u ↦ (e_σ u).left) w :=
    (hexp_hol (scaleF w)).comp (g := scaleF) (v₀ := w) (scaleF.analyticAt w)
  have h0_V_ℂ : LandsIn (e_σ 0).left V_F := by
    have h1 : (e_σ 0).left = complexBase K₀.val.toRingHom ≫ M_F.origin := by
      let π : Over.mk (complexBase K₀.val.toRingHom) ⟶ Over.mk (𝟙 _) :=
        Over.homMk (complexBase K₀.val.toRingHom)
      have h : π ≫ (0 : Over.mk (𝟙 _) ⟶ M_F.group) = 0 := New.comp_zero π
      change (e_σ 0).left = (π ≫ (0 : Over.mk (𝟙 _) ⟶ M_F.group)).left
      rw [map_zero, h]
    rw [h1]; exact h0_V.comp _
  -- Universal `valRingCp p`-integral formal point `I_p` of `M_F` matching `x`.
  obtain ⟨hTp0, I_p, hIp_f, hIp_V, -, hIp_match, -, -⟩ :=
    exists_integral_formalGroup_and_divEnd_over_ringOfIntegers e_σ he_σ_hol hV_F hz_F h0_V hx
  have hTp_eq (ρ : InfinitePlace k) :
      (ofSection (z_F ρ) _ x).map ιₚ - C (ιₚ (ofSection (z_F ρ) _ (e_σ 0).left)) =
        (T.Y ρ).map ιₚ := by
    rw [hT_Y ρ, map_sub, map_C]
    have h0eq : (e_σ 0).left = (exp_F 0).left := by
      change (exp_F (scaleF 0)).left = (exp_F 0).left; rw [map_zero]
    rw [h0eq]
  have hTp_fn : (fun ρ : InfinitePlace k ↦
      (ofSection (z_F ρ) _ x).map ιₚ - C (ιₚ (ofSection (z_F ρ) _ (e_σ 0).left))) =
      fun ρ ↦ (T.Y ρ).map ιₚ := funext hTp_eq
  -- Check `x ≫ M_F.group.hom = specMap (C ∘ (𝓞 K₀ → ℂ))`.
  have hx_f : x ≫ M_F.group.hom =
      specMap ((C (σ := InfinitePlace k) (R := ℂ)).comp
        (K₀.val.toRingHom.comp (algebraMap (𝓞 K₀) K₀))) := by
    have h1 : IsTaylorPoint (fun _ : InfinitePlace k → ℂ ↦ complexBase K₀.val.toRingHom)
        (x ≫ M_F.group.hom) := by
      intro U hU
      have hU' : LandsIn (e_σ 0).left (M_F.group.hom ⁻¹ᵁ U) :=
        landsIn_preimage.2 (by rw [Over.w (e_σ 0)]; exact hU)
      refine ⟨landsIn_preimage.1 (hx hU').1, fun g hg v ↦ ?_⟩
      have hpull := (hx hU').2 (g.pull M_F.group.hom) (hg.pull M_F.group.hom) v
      refine hpull.trans (congrArg taylorAtZero (funext fun c ↦ ?_))
      change g _ ((e_σ (c • v)).left ≫ M_F.group.hom) = _
      rw [Over.w (e_σ (c • v))]; rfl
    have h2 : IsTaylorPoint (fun _ : InfinitePlace k → ℂ ↦ complexBase K₀.val.toRingHom)
        (specMap ((C (σ := InfinitePlace k) (R := ℂ)).comp
          (K₀.val.toRingHom.comp (algebraMap (𝓞 K₀) K₀)))) := by
      intro U hU
      have hconst_fac : specMap ((C (σ := InfinitePlace k) (R := ℂ)).comp
          (K₀.val.toRingHom.comp (algebraMap (𝓞 K₀) K₀))) =
          specMap (C (σ := InfinitePlace k) (R := ℂ)) ≫ complexBase K₀.val.toRingHom := by
        simp only [complexBase, specMap, ← Spec.map_comp]; rfl
      refine ⟨hconst_fac ▸ hU.comp _, fun g hg v ↦ ?_⟩
      rw [hconst_fac, hg (ofHom (C (σ := InfinitePlace k) (R := ℂ))) _ hU]
      change alongLine v (C _) = _
      rw [alongLine_C, taylorAtZero_const]
    exact h1.unique h2
  -- Now prove `HasShiftAt p S` for each `(δ, N, y)`.
  intro δ N hδN hpN y hy
  obtain ⟨L, hKL, s_L, hs_reg, h_germ⟩ := h_sec δ N hδN hpN y hy
  let g_inc := specMap (ringOfIntegersIncl hKL)
  let pt_L (w : InfinitePlace k → ℂ) :
      Spec (CommRingCat.of ℂ) ⟶ pullback M_F.group.hom g_inc :=
    pullback.lift (e_σ w).left (complexBase L.val.toRingHom)
      ((Over.w (e_σ w)).trans (complexBase_eq_comp_ringOfIntegersIncl hKL))
  have hptL_hol : HolomorphicAt pt_L 0 :=
    holomorphicAt_pullback_ringOfIntegers hKL e_σ (he_σ_hol 0) hV_F h0_V_ℂ
  let x_L : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace k) ℂ)) ⟶
      pullback M_F.group.hom g_inc :=
    pullback.lift x
      (specMap ((C (σ := InfinitePlace k) (R := ℂ)).comp
        (L.val.toRingHom.comp (algebraMap (𝓞 L) L))))
      (hx_f.trans (by
        simp only [g_inc, specMap, ← Spec.map_comp]
        exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl))))
  -- Show `IsTaylorPoint pt_L x_L` by uniqueness of Taylor points on both projections.
  obtain ⟨x_L', hx_L'⟩ := exists_isTaylorPoint pt_L hptL_hol
  have hxL_eq : x_L' = x_L := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      have h_fst : IsTaylorPoint (fun w : InfinitePlace k → ℂ ↦ (e_σ w).left)
          (x_L' ≫ pullback.fst M_F.group.hom g_inc) := by
        intro U hU
        have hU' : LandsIn (pt_L 0) (pullback.fst M_F.group.hom g_inc ⁻¹ᵁ U) :=
          landsIn_preimage.2 (by rw [pullback.lift_fst]; exact hU)
        refine ⟨landsIn_preimage.1 (hx_L' hU').1, fun g hg v ↦ ?_⟩
        refine ((hx_L' hU').2 (g.pull _) (hg.pull _) v).trans (congrArg taylorAtZero (funext fun c ↦ ?_))
        change g _ (pt_L (c • v) ≫ pullback.fst M_F.group.hom g_inc) = _
        rw [pullback.lift_fst]
      exact h_fst.unique hx
    · rw [pullback.lift_snd]
      have h_snd : IsTaylorPoint (fun _ : InfinitePlace k → ℂ ↦ complexBase L.val.toRingHom)
          (x_L' ≫ pullback.snd M_F.group.hom g_inc) := by
        intro U hU
        have hU' : LandsIn (pt_L 0) (pullback.snd M_F.group.hom g_inc ⁻¹ᵁ U) :=
          landsIn_preimage.2 (by rw [pullback.lift_snd]; exact hU)
        refine ⟨landsIn_preimage.1 (hx_L' hU').1, fun g hg v ↦ ?_⟩
        refine ((hx_L' hU').2 (g.pull _) (hg.pull _) v).trans (congrArg taylorAtZero (funext fun c ↦ ?_))
        change g _ (pt_L (c • v) ≫ pullback.snd M_F.group.hom g_inc) = _
        rw [pullback.lift_snd]
      have h_const : IsTaylorPoint (fun _ : InfinitePlace k → ℂ ↦ complexBase L.val.toRingHom)
          (specMap ((C (σ := InfinitePlace k) (R := ℂ)).comp
            (L.val.toRingHom.comp (algebraMap (𝓞 L) L)))) := by
        intro U hU
        have hcf : specMap ((C (σ := InfinitePlace k) (R := ℂ)).comp
            (L.val.toRingHom.comp (algebraMap (𝓞 L) L))) =
            specMap (C (σ := InfinitePlace k) (R := ℂ)) ≫ complexBase L.val.toRingHom := by
          simp only [complexBase, specMap, ← Spec.map_comp]; rfl
        refine ⟨hcf ▸ hU.comp _, fun g hg v ↦ ?_⟩
        rw [hcf, hg (ofHom (C (σ := InfinitePlace k) (R := ℂ))) _ hU]
        change alongLine v (C _) = _
        rw [alongLine_C, taylorAtZero_const]
      exact h_snd.unique h_const
  have hx_L : IsTaylorPoint pt_L x_L := hxL_eq ▸ hx_L'
  have h0_VL : LandsIn (pt_L 0) (pullback.fst M_F.group.hom g_inc ⁻¹ᵁ V_F) :=
    landsIn_preimage.2 (by rw [pullback.lift_fst]; exact h0_V_ℂ)
  -- Lift `I_p` to `I_p_L` over `Spec (𝓞 L)` matching `x_L`.
  let β_L := ringOfIntegersToValRingCp (K₀ := L) p
  let I_p_L : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace k) (valRingCp p))) ⟶
      pullback M_F.group.hom g_inc :=
    pullback.lift I_p (specMap ((C (σ := InfinitePlace k) (R := valRingCp p)).comp β_L))
      (hIp_f.trans (by
        simp only [g_inc, specMap, ← Spec.map_comp]
        exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl))))
  have hIpL_V : LandsIn I_p_L (pullback.fst M_F.group.hom g_inc ⁻¹ᵁ V_F) :=
    landsIn_preimage.2 (by rw [pullback.lift_fst]; exact hIp_V)
  have hIpL_match : specMap (MvPowerSeries.map (σ := InfinitePlace k) (ιₚ (p := p))) ≫ x_L =
      specMap (coordinatePullback _ hTp0) ≫ I_p_L := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst]; exact hIp_match
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd]
      simp only [specMap, ← Spec.map_comp]
      refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ ?_))
      change MvPowerSeries.map ιₚ (C (L.val (a : L))) =
        coordinatePullback _ hTp0 (C (β_L a))
      rw [map_C, coordinatePullback_C]; rfl
  -- Assemble `S' = T.U ^ N * s_L _ x_L` and `H = s_L _ I_p_L`.
  let S' : MvPowerSeries (InfinitePlace k) ℂ := T.U ^ N * s_L _ x_L
  let H : MvPowerSeries (InfinitePlace k) (valRingCp p) := s_L _ I_p_L
  refine ⟨S', ?_, H, ?_⟩
  · -- Prove `IsLineTaylor (thetaShift ... S.Θ ∘ star δ ∘ σ) S'`.
    intro v
    rw [← line_eq_subst]
    symm
    change alongLine v (T.U ^ N * s_L _ x_L) = _
    rw [map_mul, map_pow, hT_U v, (hx_L h0_VL).2 s_L hs_reg v]
    have hline : AnalyticAt ℂ (fun c : ℂ ↦ c • v) 0 := by fun_prop
    have hBσ : AnalyticAt ℂ (fun w : InfinitePlace k → ℂ ↦ B_F (scaleF w)) 0 :=
      hB_an.comp_of_eq (scaleF.analyticAt 0) (map_zero scaleF)
    have hB_c : AnalyticAt ℂ (fun c : ℂ ↦ B_F (scaleF (c • v))) 0 :=
      hBσ.comp_of_eq hline (zero_smul ℂ v)
    have hs_c : AnalyticAt ℂ (fun c : ℂ ↦ s_L (CommRingCat.of ℂ) (pt_L (c • v))) 0 :=
      (hptL_hol hs_reg h0_VL).2.comp_of_eq hline (zero_smul ℂ v)
    have h_arg_B : (fun c : ℂ ↦ B_F fun ρ ↦ σ ρ * (c * v ρ)) = fun c ↦ B_F (scaleF (c • v)) := rfl
    rw [h_arg_B, ← taylorAtZero_pow hB_c,
      ← taylorAtZero_mul (show AnalyticAt ℂ (fun c ↦ B_F (scaleF (c • v)) ^ N) 0 from hB_c.pow N) hs_c]
    apply taylorAtZero_eq_of_germ
    have h_tend : Tendsto (fun c : ℂ ↦ scaleF (c • v)) (𝓝 0) (𝓝 0) := by
      have h1 : (fun c : ℂ ↦ scaleF (c • v)) = fun c ↦ c • scaleF v :=
        funext fun c ↦ map_smul scaleF c v
      rw [h1]
      exact (continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℂ _)
    filter_upwards [h_tend.eventually h_germ] with c hc
    rw [hTσ]
    exact hc.symm
  · -- Prove `S'.map ιₚ = (T.U.map ιₚ) ^ N * (seriesToCp H).subst (T.Y.map ιₚ)`.
    dsimp only [S', H]
    rw [map_mul, map_pow]
    congr 1
    have h_pull : coordinatePullback _ hTp0 (s_L _ I_p_L) = (s_L _ x_L).map ιₚ := by
      calc coordinatePullback _ hTp0 (s_L _ I_p_L)
          = s_L _ (specMap (coordinatePullback _ hTp0) ≫ I_p_L) :=
              (hs_reg (ofHom (coordinatePullback _ hTp0)) I_p_L hIpL_V).symm
        _ = s_L _ (specMap (MvPowerSeries.map (σ := InfinitePlace k) (ιₚ (p := p))) ≫ x_L) :=
              congrArg (s_L _) hIpL_match.symm
        _ = (s_L _ x_L).map ιₚ :=
              hs_reg (ofHom (MvPowerSeries.map (σ := InfinitePlace k) (ιₚ (p := p)))) x_L (hx_L h0_VL).1
    rw [← h_pull]
    have h_cp : (seriesToCp (s_L _ I_p_L)).subst (fun ρ ↦ (T.Y ρ).map ιₚ) =
        coordinatePullback _ hTp0 (s_L _ I_p_L) := by
      rw [← hTp_fn]
      exact (substAlgHom_apply (hasSubst_of_constantCoeff_zero hTp0) (seriesToCp (s_L _ I_p_L))).symm
    exact h_cp.symm

open Filter in
open scoped Topology in
/-- **General-`k` construction of `ERH.HostTheta P`, `K₀`-rational descent `(U₀, Y₀)`, ALL FOUR
geometric clauses of `T.IsIntegralAt p` (`unit`, `frame`, `add`, `smul`) at EVERY prime `p`, and
`T.HasSplitUnitAt p` from an integral CM host `CubicalFibreModel` over `Spec (𝓞 K₀)`:**
generalizes `RelativeThetaUpperRat.lean` (`P.ratHostTheta`, `P.ratHostTheta_isIntegralAt`,
`hasSplitUnitAt_ratHostTheta`) from `k = ℚ` to **EVERY totally real number field `k`**, directly
supplying the host frame inputs of `carbon-24`'s `GeneralThetaModel.exists_thetaModel_of_hostTheta_and_geometricSection`. -/
theorem ERH.HostTheta.exists_ofIntegralCMModel
    (P : Parameters k) (K₀ : IntermediateField ℚ ℂ)
    (M_F : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K₀))))
    [ModuleObj (𝓞 P.F) M_F.group]
    (exp_F : (InfinitePlace k → ℂ) →+ (Over.mk (complexBase K₀.val.toRingHom) ⟶ M_F.group))
    (hexp_hol : ∀ z : InfinitePlace k → ℂ, HolomorphicAt (fun w ↦ (exp_F w).left) z)
    (hexp_cm : ∀ (c : 𝓞 P.F) (w : InfinitePlace k → ℂ),
      exp_F (fun ρ ↦ P.hostEmb ρ (c : P.F) * w ρ) = c • exp_F w)
    (σ : InfinitePlace k → ℂ) (hσ_ne : ∀ ρ : InfinitePlace k, σ ρ ≠ 0)
    (i₀ : M_F.chart) (V_F : M_F.X.Opens) (hV_F : IsAffineOpen V_F)
    (hV_le : V_F ≤ M_F.line.opens i₀)
    (z_F : InfinitePlace k → Γ(M_F.X, V_F)) (hz_F : IsEtaleChart M_F.group.hom V_F z_F)
    (h0_V : LandsIn M_F.origin V_F)
    (B_F : (InfinitePlace k → ℂ) → ℂ) (hB_an : AnalyticAt ℂ B_F 0) (hB_zero : B_F 0 = 1)
    (hB_cubical : ∀ K : ℕ, ∀ᶠ w : InfinitePlace k → ℂ in 𝓝 0,
      B_F (K • w) = B_F w ^ (K ^ 2) *
        ((M_F.frame K (fun _ ↦ i₀, i₀) (CommRingCat.of ℂ) (exp_F 0).left)⁻¹ *
          M_F.frame K (fun _ ↦ i₀, i₀) (CommRingCat.of ℂ) (exp_F w).left))
    (h_tan_K₀ : ∀ ρ ρ' : InfinitePlace k,
      deriv (fun c : ℂ ↦ PointFn.ofSection (z_F ρ) (CommRingCat.of ℂ)
        (exp_F (c • Pi.single ρ' (σ ρ'))).left) 0 ∈ K₀)
    (h_hess_K₀ : ∀ U : MvPowerSeries (InfinitePlace k) ℂ,
      (∀ v : InfinitePlace k → ℂ, alongLine v U =
        taylorAtZero fun c : ℂ ↦ B_F fun ρ ↦ σ ρ * (c * v ρ)) →
      ∀ d : InfinitePlace k →₀ ℕ, d.degree = 2 → coeff d U ∈ K₀) :
    ∃ (T : ERH.HostTheta P)
      (U₀ : MvPowerSeries (InfinitePlace k) K₀)
      (Y₀ : InfinitePlace k → MvPowerSeries (InfinitePlace k) K₀),
      T.σ = σ ∧
      U₀.map K₀.val.toRingHom = T.U ∧
      (∀ ρ : InfinitePlace k, (Y₀ ρ).map K₀.val.toRingHom = T.Y ρ) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        ‖ιₚ (constantCoeff T.U)‖ = 1 ∧
        (∀ K : ℕ, ∃ H : MvPowerSeries (InfinitePlace k) (valRingCp p),
          rescale (fun _ : InfinitePlace k ↦ (K : ℂ_[p])) (T.U.map ιₚ) =
            (T.U.map ιₚ) ^ (K * K) * (seriesToCp H).subst fun ρ ↦ (T.Y ρ).map ιₚ) ∧
        (∀ ρ : InfinitePlace k, ∃ G : MvPowerSeries (Fin 2 × InfinitePlace k) (valRingCp p),
          ((T.Y ρ).map ιₚ).subst (fun ρ' : InfinitePlace k ↦
            (MvPowerSeries.X (0, ρ') + MvPowerSeries.X (1, ρ') :
              MvPowerSeries (Fin 2 × InfinitePlace k) ℂ_[p])) =
            (seriesToCp G).subst fun x : Fin 2 × InfinitePlace k ↦
              MvPowerSeries.rename (fun ρ' : InfinitePlace k ↦ (x.1, ρ')) ((T.Y x.2).map ιₚ)) ∧
        (∀ (c : 𝓞 P.F) (N : ℕ), p.Coprime N → ∀ ρ : InfinitePlace k,
          ∃ G : MvPowerSeries (InfinitePlace k) (valRingCp p),
            ((T.Y ρ).map ιₚ).subst (fun ρ' : InfinitePlace k ↦
              (C (ιₚ (P.hostEmb ρ' (c : P.F)) / (N : ℂ_[p])) * MvPowerSeries.X ρ' :
                MvPowerSeries (InfinitePlace k) ℂ_[p])) =
              (seriesToCp G).subst fun ρ' ↦ (T.Y ρ').map ιₚ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (b₀ : ℕ) (S : ERH.HostSection P b₀),
        p.Coprime b₀ → T.HasShiftAt p S → T.IsIntegralAt p) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (b₀ : ℕ) (S : ERH.HostSection P b₀),
        p.Coprime b₀ →
        (∀ (δ : 𝓞 P.F) (N : ℕ), δ * star δ = (N : 𝓞 P.F) → p.Coprime N →
          ∀ y : P.F, (∃ c : 𝓞 P.F, (c : P.F) = (δ : P.F) * y) →
          ∃ (L : IntermediateField ℚ ℂ) (hKL : K₀ ≤ L)
            (s_L : PointFn (Limits.pullback M_F.group.hom (specMap (ringOfIntegersIncl hKL)))),
            s_L.IsRegularOn
              (Limits.pullback.fst M_F.group.hom (specMap (ringOfIntegersIncl hKL)) ⁻¹ᵁ V_F) ∧
            ∀ᶠ w : InfinitePlace k → ℂ in 𝓝 0,
              (fockForm (InfinitePlace k)).thetaShift (P.hostImage y) S.Θ
                  (fun ρ ↦ P.hostEmb ρ ((star δ : 𝓞 P.F) : P.F) * w ρ) =
                B_F w ^ N * s_L (CommRingCat.of ℂ)
                  (Limits.pullback.lift (exp_F w).left (complexBase L.val.toRingHom)
                    ((Over.w (exp_F w)).trans (complexBase_eq_comp_ringOfIntegersIncl hKL)))) →
        T.IsIntegralAt p) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], p ≠ 2 →
        (∀ d : InfinitePlace k →₀ ℕ, d.degree = 2 → ‖ιₚ (coeff d T.U)‖ ≤ 1) →
        (∀ ρ ρ' : InfinitePlace k, ‖ιₚ (coeff (Finsupp.single ρ' 1) (T.Y ρ))‖ ≤ 1) →
        ‖ιₚ (Matrix.of fun ρ ρ' : InfinitePlace k ↦
          coeff (Finsupp.single ρ' 1) (T.Y ρ)).det‖ = 1 →
        T.HasSplitUnitAt p) := by
  -- Rescaled host exponential `e_σ(w) = exp_F (σ * w)`.
  let scaleF : (InfinitePlace k → ℂ) →L[ℂ] (InfinitePlace k → ℂ) :=
    ContinuousLinearMap.pi fun ρ : InfinitePlace k ↦ σ ρ • ContinuousLinearMap.proj ρ
  have hscaleF (w : InfinitePlace k → ℂ) (ρ : InfinitePlace k) : scaleF w ρ = σ ρ * w ρ := rfl
  let e_σ : (InfinitePlace k → ℂ) →+ (Over.mk (complexBase K₀.val.toRingHom) ⟶ M_F.group) :=
    exp_F.comp scaleF.toLinearMap.toAddMonoidHom
  have he_σ_hol (w : InfinitePlace k → ℂ) : HolomorphicAt (fun u ↦ (e_σ u).left) w :=
    (hexp_hol (scaleF w)).comp (g := scaleF) (v₀ := w) (scaleF.analyticAt w)
  have h0_V_K : LandsIn (specMap (algebraMap (𝓞 K₀) K₀) ≫ M_F.origin) V_F := h0_V.comp _
  have h_tan' (ρ' ρ : InfinitePlace k) :
      deriv (fun c : ℂ ↦ ofSection (z_F ρ) (CommRingCat.of ℂ) (e_σ (c • Pi.single ρ' 1)).left) 0 ∈ K₀ := by
    have h_arg (c : ℂ) : scaleF (c • Pi.single ρ' (1 : ℂ)) = c • Pi.single ρ' (σ ρ') := by
      ext τ; rw [hscaleF]; by_cases h : τ = ρ'
      · subst h; simp [mul_comm]
      · simp [h]
    have h_fn : (fun c : ℂ ↦ ofSection (z_F ρ) (CommRingCat.of ℂ) (e_σ (c • Pi.single ρ' 1)).left) =
        fun c : ℂ ↦ ofSection (z_F ρ) (CommRingCat.of ℂ) (exp_F (c • Pi.single ρ' (σ ρ'))).left :=
      funext fun c ↦ by
        change ofSection (z_F ρ) (CommRingCat.of ℂ) (exp_F (scaleF (c • Pi.single ρ' 1))).left = _
        rw [h_arg]
    rw [h_fn]
    exact h_tan_K₀ ρ ρ'
  -- Step 1: Descend coordinates `Y₀` and formal point `x_K` over `K₀` via Section 2.
  obtain ⟨x, x_K, l, hx, hxK_f, hxK_V, hxK_const, hx_eq, hl_map, -⟩ :=
    exists_formalPoint_descent_of_firstOrderTangent e_σ he_σ_hol hV_F hz_F h0_V_K h_tan'
  have h0_eq : (e_σ 0).left = (exp_F 0).left := by
    change (exp_F (scaleF 0)).left = (exp_F 0).left
    rw [map_zero]
  have he0_K : (exp_F 0).left = specMap K₀.val.toRingHom ≫ (specMap (algebraMap (𝓞 K₀) K₀) ≫ M_F.origin) := by
    let π : Over.mk (complexBase K₀.val.toRingHom) ⟶ Over.mk (𝟙 _) :=
      Over.homMk (complexBase K₀.val.toRingHom)
    have h : π ≫ (0 : Over.mk (𝟙 _) ⟶ M_F.group) = 0 := New.comp_zero π
    have h1 : (exp_F 0).left = complexBase K₀.val.toRingHom ≫ M_F.origin := by
      change (exp_F 0).left = (π ≫ (0 : Over.mk (𝟙 _) ⟶ M_F.group)).left
      rw [map_zero, h]
    rw [h1]
    change complexBase K₀.val.toRingHom ≫ M_F.origin = _
    rw [← Category.assoc, complexBase, specMap, specMap, specMap, ← Spec.map_comp]; rfl
  let cz_K (ρ : InfinitePlace k) : K₀ := ofSection (z_F ρ) _ (specMap (algebraMap (𝓞 K₀) K₀) ≫ M_F.origin)
  have hcz_K_eq (ρ : InfinitePlace k) : K₀.val (cz_K ρ) = ofSection (z_F ρ) _ (e_σ 0).left := by
    rw [h0_eq, he0_K]
    exact (isRegularOn_ofSection (z_F ρ) (ofHom K₀.val.toRingHom) _ h0_V_K).symm
  let Y₀ (ρ : InfinitePlace k) : MvPowerSeries (InfinitePlace k) K₀ := l ρ - C (cz_K ρ)
  let Y_ℂ (ρ : InfinitePlace k) : MvPowerSeries (InfinitePlace k) ℂ :=
    ofSection (z_F ρ) _ x - C (ofSection (z_F ρ) _ (e_σ 0).left)
  have hY₀_map (ρ : InfinitePlace k) : (Y₀ ρ).map K₀.val.toRingHom = Y_ℂ ρ := by
    dsimp only [Y₀, Y_ℂ]
    rw [map_sub, map_C, hl_map ρ]
    exact congrArg (ofSection (z_F ρ) _ x - C ·) (hcz_K_eq ρ)
  have hY_zero (ρ : InfinitePlace k) : constantCoeff (Y_ℂ ρ) = 0 := by
    have h0_V_ℂ : LandsIn (e_σ 0).left V_F := h0_eq ▸ he0_K ▸ h0_V_K.comp _
    have hc : constantCoeff (ofSection (z_F ρ) _ x) = ofSection (z_F ρ) _ (e_σ 0).left := by
      rw [← hx.constantCoeff_comp]
      exact (isRegularOn_ofSection (z_F ρ) (ofHom (constantCoeff (σ := InfinitePlace k) (R := ℂ)))
        x (hx h0_V_ℂ).1).symm
    dsimp only [Y_ℂ]
    rw [map_sub, constantCoeff_C, hc, sub_self]
  -- Step 2: Build `U` (Taylor series of `B_F ∘ scaleF`) and prove its cubical law for every `K : ℕ`.
  have hBσ_an : AnalyticAt ℂ (fun w : InfinitePlace k → ℂ ↦ B_F (scaleF w)) 0 :=
    hB_an.comp_of_eq (scaleF.analyticAt 0) (map_zero scaleF)
  obtain ⟨U, hU_line⟩ := exists_lineTaylor hBσ_an
  have hU0 : constantCoeff U = 1 := by
    have h1 := congrArg PowerSeries.constantCoeff (hU_line 0)
    rw [constantCoeff_alongLine, constantCoeff_taylorAtZero] at h1
    simp only [smul_zero, map_zero, hB_zero] at h1
    exact h1
  have h0_cub (K : ℕ) : LandsIn M_F.origin
      (((M_F.line.pow (K ^ 2)).mul (M_F.line.pull (M_F.multiple K)).inv).opens (fun _ ↦ i₀, i₀)) := by
    refine landsIn_inf.2 ⟨(landsIn_iInf _).2 fun _ ↦ h0_V.mono hV_le, landsIn_preimage.2 ?_⟩
    have h0 : M_F.origin ≫ M_F.multiple K = M_F.origin := by
      change ((0 : 𝟙_ _ ⟶ M_F.group) ≫ (K • 𝟙 M_F.group)).left = (0 : 𝟙_ _ ⟶ M_F.group).left
      rw [comp_nsmul, Category.comp_id, nsmul_zero]
    rw [h0]
    exact h0_V.mono hV_le
  have h0_cub_ℂ (K : ℕ) : LandsIn (e_σ 0).left
      (((M_F.line.pow (K ^ 2)).mul (M_F.line.pull (M_F.multiple K)).inv).opens (fun _ ↦ i₀, i₀)) := by
    rw [h0_eq, he0_K]
    exact ((h0_cub K).comp _).comp _
  have hU_cubical (K : ℕ) :
      rescale (fun _ : InfinitePlace k ↦ (K : ℂ)) U =
        U ^ (K ^ 2) *
          (C (M_F.frame K (fun _ ↦ i₀, i₀) (CommRingCat.of ℂ) (exp_F 0).left)⁻¹ *
            M_F.frame K (fun _ ↦ i₀, i₀) _ x) := by
    apply eq_of_forall_alongLine
    intro v
    have h_lhs : alongLine v (rescale (fun _ : InfinitePlace k ↦ (K : ℂ)) U) =
        taylorAtZero fun c : ℂ ↦ B_F (K • scaleF (c • v)) := by
      have h1 : alongLine v (rescale (fun _ : InfinitePlace k ↦ (K : ℂ)) U) = alongLine ((K : ℂ) • v) U := by
        simp only [alongLine, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          rescale_rescale]
        congr 2
      rw [h1, hU_line ((K : ℂ) • v)]
      congr 1; funext c; congr 1; ext ρ
      simp [hscaleF, nsmul_eq_mul]; ring
    have h_rhs : alongLine v (U ^ (K ^ 2) *
          (C (M_F.frame K (fun _ ↦ i₀, i₀) (CommRingCat.of ℂ) (exp_F 0).left)⁻¹ *
            M_F.frame K (fun _ ↦ i₀, i₀) _ x)) =
        taylorAtZero fun c : ℂ ↦ B_F (scaleF (c • v)) ^ (K ^ 2) *
          ((M_F.frame K (fun _ ↦ i₀, i₀) (CommRingCat.of ℂ) (exp_F 0).left)⁻¹ *
            M_F.frame K (fun _ ↦ i₀, i₀) (CommRingCat.of ℂ) (exp_F (scaleF (c • v))).left) := by
      rw [map_mul, map_pow, map_mul, alongLine_C, hU_line v,
        (hx (h0_cub_ℂ K)).2 _ ((M_F.cubical K).1.1 (fun _ ↦ i₀, i₀)) v]
      have hline : AnalyticAt ℂ (fun c : ℂ ↦ c • v) 0 := by fun_prop
      have hB_c : AnalyticAt ℂ (fun c : ℂ ↦ B_F (scaleF (c • v))) 0 :=
        hBσ_an.comp_of_eq hline (zero_smul ℂ v)
      have hW_c : AnalyticAt ℂ (fun c : ℂ ↦ M_F.frame K (fun _ ↦ i₀, i₀) (CommRingCat.of ℂ) (e_σ (c • v)).left) 0 :=
        ((he_σ_hol 0 ((M_F.cubical K).1.1 (fun _ ↦ i₀, i₀)) (h0_cub_ℂ K)).2).comp_of_eq hline (zero_smul ℂ v)
      rw [← taylorAtZero_const, ← taylorAtZero_mul analyticAt_const hW_c, ← taylorAtZero_pow hB_c]
      exact (taylorAtZero_mul (hB_c.pow (K ^ 2)) (analyticAt_const.mul hW_c)).symm
    rw [h_lhs, h_rhs]
    apply taylorAtZero_eq_of_germ
    have h_tend : Tendsto (fun c : ℂ ↦ scaleF (c • v)) (𝓝 0) (𝓝 0) := by
      have h1 : (fun c : ℂ ↦ scaleF (c • v)) = fun c ↦ c • scaleF v :=
        funext fun c ↦ map_smul scaleF c v
      rw [h1]
      exact (continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℂ _)
    exact h_tend.eventually (hB_cubical K)
  -- Step 3: Descend `U` to `U₀ ∈ K₀[[InfinitePlace k]]` via doubling (`K = 2`) + `h_hess_K₀`.
  have hxK_cub (K : ℕ) : LandsIn x_K
      (((M_F.line.pow (K ^ 2)).mul (M_F.line.pull (M_F.multiple K)).inv).opens (fun _ ↦ i₀, i₀)) :=
    landsIn_of_constantCoeff (hxK_const.symm ▸ (h0_cub K).comp _)
  let w2_0 : K₀ := M_F.frame 2 (fun _ ↦ i₀, i₀) _ (specMap (algebraMap (𝓞 K₀) K₀) ≫ M_F.origin)
  let Q₂_K : MvPowerSeries (InfinitePlace k) K₀ := C w2_0⁻¹ * M_F.frame 2 (fun _ ↦ i₀, i₀) _ x_K
  have hw2_0_ne : w2_0 ≠ 0 := ((M_F.cubical 2).2 (fun _ ↦ i₀, i₀) _ _ ((h0_cub 2).comp _)).ne_zero
  have hQ₂0 : constantCoeff Q₂_K = 1 := by
    simp only [Q₂_K, map_mul, constantCoeff_C]
    have h1 : constantCoeff (M_F.frame 2 (fun _ ↦ i₀, i₀) _ x_K) = w2_0 := by
      change constantCoeff (M_F.frame 2 (fun _ ↦ i₀, i₀) _ x_K) =
        M_F.frame 2 (fun _ ↦ i₀, i₀) _ (specMap (algebraMap (𝓞 K₀) K₀) ≫ M_F.origin)
      rw [← hxK_const]
      exact ((M_F.cubical 2).1.1 (fun _ ↦ i₀, i₀)
        (ofHom (constantCoeff (σ := InfinitePlace k) (R := K₀))) x_K (hxK_cub 2)).symm
    rw [h1, inv_mul_cancel₀ hw2_0_ne]
  have hQ₂_map : Q₂_K.map K₀.val.toRingHom =
      C (M_F.frame 2 (fun _ ↦ i₀, i₀) (CommRingCat.of ℂ) (exp_F 0).left)⁻¹ *
        M_F.frame 2 (fun _ ↦ i₀, i₀) _ x := by
    simp only [Q₂_K, map_mul, map_C, map_inv₀]
    have hW_x : (M_F.frame 2 (fun _ ↦ i₀, i₀) _ x_K).map K₀.val.toRingHom =
        M_F.frame 2 (fun _ ↦ i₀, i₀) _ x := by
      rw [← hx_eq]
      exact ((M_F.cubical 2).1.1 (fun _ ↦ i₀, i₀) (ofHom (MvPowerSeries.map K₀.val.toRingHom))
        x_K (hxK_cub 2)).symm
    have hW_0 : K₀.val.toRingHom w2_0 = M_F.frame 2 (fun _ ↦ i₀, i₀) (CommRingCat.of ℂ) (exp_F 0).left := by
      rw [he0_K]
      exact ((M_F.cubical 2).1.1 (fun _ ↦ i₀, i₀) (ofHom K₀.val.toRingHom) _ ((h0_cub 2).comp _)).symm
    rw [hW_x, hW_0]
  have h_dbl : rescale (fun _ : InfinitePlace k ↦ (2 : ℂ)) U = U ^ 4 * Q₂_K.map K₀.val.toRingHom := by
    rw [hQ₂_map]; simpa using hU_cubical 2
  obtain ⟨U₀, hU₀_map⟩ := exists_descend_of_doubling_and_hessian hU0 hQ₂0 h_dbl
    (h_hess_K₀ U fun v ↦ hU_line v)
  -- Assemble `T : ERH.HostTheta P`.
  let T : ERH.HostTheta P :=
    { σ := σ
      σ_ne := hσ_ne
      U := U
      constantCoeff_U := by rw [hU0]; exact one_ne_zero
      Y := Y_ℂ
      constantCoeff_Y := hY_zero }
  -- Step 4: Prove all four geometric clauses of `T.IsIntegralAt p` at every prime `p`.
  have h_geom (p : ℕ) [Fact p.Prime] [PadicPlace p] :
      ‖ιₚ (constantCoeff T.U)‖ = 1 ∧
      (∀ K : ℕ, ∃ H : MvPowerSeries (InfinitePlace k) (valRingCp p),
        rescale (fun _ : InfinitePlace k ↦ (K : ℂ_[p])) (T.U.map ιₚ) =
          (T.U.map ιₚ) ^ (K * K) * (seriesToCp H).subst fun ρ ↦ (T.Y ρ).map ιₚ) ∧
      (∀ ρ : InfinitePlace k, ∃ G : MvPowerSeries (Fin 2 × InfinitePlace k) (valRingCp p),
        ((T.Y ρ).map ιₚ).subst (fun ρ' : InfinitePlace k ↦
          (MvPowerSeries.X (0, ρ') + MvPowerSeries.X (1, ρ') :
            MvPowerSeries (Fin 2 × InfinitePlace k) ℂ_[p])) =
          (seriesToCp G).subst fun x : Fin 2 × InfinitePlace k ↦
            MvPowerSeries.rename (fun ρ' : InfinitePlace k ↦ (x.1, ρ')) ((T.Y x.2).map ιₚ)) ∧
      (∀ (c : 𝓞 P.F) (N : ℕ), p.Coprime N → ∀ ρ : InfinitePlace k,
        ∃ G : MvPowerSeries (InfinitePlace k) (valRingCp p),
          ((T.Y ρ).map ιₚ).subst (fun ρ' : InfinitePlace k ↦
            (C (ιₚ (P.hostEmb ρ' (c : P.F)) / (N : ℂ_[p])) * MvPowerSeries.X ρ' :
              MvPowerSeries (InfinitePlace k) ℂ_[p])) =
            (seriesToCp G).subst fun ρ' ↦ (T.Y ρ').map ιₚ) := by
    obtain ⟨hTp0, I_p, hIp_f, hIp_V, hIp_const, h_cmp, h_add_p, h_div_p⟩ :=
      exists_integral_formalGroup_and_divEnd_over_ringOfIntegers (p := p) e_σ he_σ_hol hV_F hz_F h0_V hx
    have hT_eq_Y (ρ : InfinitePlace k) :
        (ofSection (z_F ρ) _ x).map ιₚ - C (ιₚ (ofSection (z_F ρ) _ (e_σ 0).left)) =
          (T.Y ρ).map ιₚ := by
      change _ = (ofSection (z_F ρ) _ x - C (ofSection (z_F ρ) _ (e_σ 0).left)).map ιₚ
      rw [map_sub, map_C]
    have hT_fn : (fun ρ : InfinitePlace k ↦
        (ofSection (z_F ρ) _ x).map ιₚ - C (ιₚ (ofSection (z_F ρ) _ (e_σ 0).left))) =
        fun ρ ↦ (T.Y ρ).map ιₚ := funext hT_eq_Y
    refine ⟨by change ‖ιₚ (constantCoeff U)‖ = 1; rw [hU0, map_one, norm_one], fun K ↦ ?_,
      fun ρ ↦ ?_, fun c N hN ρ ↦ ?_⟩
    · -- Clause `frame` for every `K : ℕ` from `M_F.frame K` evaluated at `I_p` via `h_cmp`.
      let β_p := ringOfIntegersToValRingCp (K₀ := K₀) p
      have hIp_cub : LandsIn I_p
          (((M_F.line.pow (K ^ 2)).mul (M_F.line.pull (M_F.multiple K)).inv).opens (fun _ ↦ i₀, i₀)) :=
        landsIn_of_constantCoeff (hIp_const.symm ▸ (h0_cub K).comp _)
      have h0p_cub : LandsIn (specMap β_p ≫ M_F.origin)
          (((M_F.line.pow (K ^ 2)).mul (M_F.line.pull (M_F.multiple K)).inv).opens (fun _ ↦ i₀, i₀)) :=
        (h0_cub K).comp _
      let wK_0 : valRingCp p := M_F.frame K (fun _ ↦ i₀, i₀) _ (specMap β_p ≫ M_F.origin)
      have hwK_unit : IsUnit wK_0 := (M_F.cubical K).2 (fun _ ↦ i₀, i₀) _ _ h0p_cub
      let H_K : MvPowerSeries (InfinitePlace k) (valRingCp p) :=
        C (↑hwK_unit.unit⁻¹ : valRingCp p) * M_F.frame K (fun _ ↦ i₀, i₀) _ I_p
      refine ⟨H_K, ?_⟩
      have h_map_cub := congrArg (MvPowerSeries.map (ιₚ : ℂ →+* ℂ_[p])) (hU_cubical K)
      have h_map_resc : MvPowerSeries.map (ιₚ : ℂ →+* ℂ_[p]) (rescale (fun _ : InfinitePlace k ↦ (K : ℂ)) U) =
          rescale (fun _ : InfinitePlace k ↦ (K : ℂ_[p])) (U.map ιₚ) := by
        ext d
        rw [coeff_map, coeff_rescale, coeff_rescale, coeff_map, map_mul, map_finsuppProd]
        congr 1; exact Finsupp.prod_congr fun ρ _ ↦ by rw [map_pow, map_natCast]
      rw [h_map_resc, map_mul, map_pow] at h_map_cub
      change rescale (fun _ : InfinitePlace k ↦ (K : ℂ_[p])) (U.map ιₚ) =
        (U.map ιₚ) ^ (K * K) * (seriesToCp H_K).subst fun ρ ↦ (T.Y ρ).map ιₚ
      rw [show K * K = K ^ 2 from (sq K).symm, h_map_cub]
      congr 1
      have h_pull_W : coordinatePullback _ hTp0 (M_F.frame K (fun _ ↦ i₀, i₀) _ I_p) =
          (M_F.frame K (fun _ ↦ i₀, i₀) _ x).map ιₚ := by
        calc coordinatePullback _ hTp0 (M_F.frame K (fun _ ↦ i₀, i₀) _ I_p)
            = M_F.frame K (fun _ ↦ i₀, i₀) _ (specMap (coordinatePullback _ hTp0) ≫ I_p) :=
                ((M_F.cubical K).1.1 (fun _ ↦ i₀, i₀) (ofHom (coordinatePullback _ hTp0)) I_p hIp_cub).symm
          _ = M_F.frame K (fun _ ↦ i₀, i₀) _ (specMap (MvPowerSeries.map (σ := InfinitePlace k) (ιₚ (p := p))) ≫ x) :=
                congrArg (M_F.frame K (fun _ ↦ i₀, i₀) _) h_cmp.symm
          _ = (M_F.frame K (fun _ ↦ i₀, i₀) _ x).map ιₚ :=
                (M_F.cubical K).1.1 (fun _ ↦ i₀, i₀)
                  (ofHom (MvPowerSeries.map (σ := InfinitePlace k) (ιₚ (p := p)))) x (hx (h0_cub_ℂ K)).1
      have h_wK_map : ((wK_0 : valRingCp p) : ℂ_[p]) =
          ιₚ (M_F.frame K (fun _ ↦ i₀, i₀) (CommRingCat.of ℂ) (exp_F 0).left) := by
        have h_c0 : specMap (ιₚ (p := p)) ≫ (exp_F 0).left =
            specMap (valRingCp p).subtype ≫ (specMap β_p ≫ M_F.origin) := by
          rw [he0_K]
          change specMap (ιₚ (p := p)) ≫ specMap K₀.val.toRingHom ≫ specMap (algebraMap (𝓞 K₀) K₀) ≫ M_F.origin = _
          rw [← Category.assoc, ← Category.assoc, ← Category.assoc, specMap, specMap, specMap, specMap,
            specMap, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
          exact congrArg (· ≫ M_F.origin) (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ rfl)))
        have h1 := (M_F.cubical K).1.1 (fun _ ↦ i₀, i₀) (ofHom (valRingCp p).subtype) _ h0p_cub
        have h2 := (M_F.cubical K).1.1 (fun _ ↦ i₀, i₀) (ofHom (ιₚ (p := p))) (exp_F 0).left (h0_eq ▸ h0_cub_ℂ K)
        exact h1.symm.trans ((congrArg (M_F.frame K (fun _ ↦ i₀, i₀) _) h_c0.symm).trans h2)
      have h_inv_map : (((↑hwK_unit.unit⁻¹ : valRingCp p) : ℂ_[p])) =
          (ιₚ (M_F.frame K (fun _ ↦ i₀, i₀) (CommRingCat.of ℂ) (exp_F 0).left))⁻¹ := by
        have hmul : (((↑hwK_unit.unit⁻¹ : valRingCp p) : ℂ_[p])) * ((wK_0 : valRingCp p) : ℂ_[p]) = 1 := by
          rw [← Subring.coe_mul]
          change (((↑hwK_unit.unit⁻¹ * ↑hwK_unit.unit : valRingCp p) : valRingCp p) : ℂ_[p]) = 1
          rw [Units.inv_mul, OneMemClass.coe_one]
        rw [h_wK_map] at hmul
        exact eq_inv_of_mul_eq_one_left hmul
      have h_cp : (seriesToCp H_K).subst (fun ρ ↦ (T.Y ρ).map ιₚ) = coordinatePullback _ hTp0 H_K := by
        rw [← hT_fn]
        exact (substAlgHom_apply (hasSubst_of_constantCoeff_zero hTp0) (seriesToCp H_K)).symm
      rw [h_cp]
      dsimp only [H_K]
      rw [map_mul, map_mul, coordinatePullback_C, h_inv_map, h_pull_W, map_C, map_inv₀]
    · -- Clause `add`
      obtain ⟨G, hG⟩ := h_add_p ρ
      exact ⟨G, by simpa only [hT_eq_Y] using hG⟩
    · -- Clause `smul` for `c : 𝓞 P.F` and `p.Coprime N`!
      have hc0 : (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K₀)))) ⟶ M_F.group) ≫ (c • 𝟙 M_F.group) = 0 := by
        rw [ModuleObj.comp_smul, Category.comp_id, smul_zero]
      have hce (w : InfinitePlace k → ℂ) :
          e_σ (fun ρ' ↦ P.hostEmb ρ' (c : P.F) * w ρ') = e_σ w ≫ (c • 𝟙 M_F.group) := by
        have h1 : scaleF (fun ρ' ↦ P.hostEmb ρ' (c : P.F) * w ρ') =
            fun ρ' ↦ P.hostEmb ρ' (c : P.F) * scaleF w ρ' := by
          ext ρ'; simp [hscaleF]; ring
        change exp_F (scaleF (fun ρ' ↦ P.hostEmb ρ' (c : P.F) * w ρ')) =
          exp_F (scaleF w) ≫ (c • 𝟙 M_F.group)
        rw [h1, hexp_cm c (scaleF w), ModuleObj.comp_smul, Category.comp_id]
      obtain ⟨G, hG⟩ := h_div_p (c • 𝟙 M_F.group) hc0 (fun ρ' ↦ P.hostEmb ρ' (c : P.F)) hce N hN ρ
      exact ⟨G, by simpa only [hT_eq_Y, hT_fn] using hG⟩
  refine ⟨T, U₀, Y₀, rfl, hU₀_map, hY₀_map, h_geom,
    fun p _ _ b₀ S hb₀ hshift ↦ ?_,
    fun p _ _ b₀ S hb₀ hsec ↦ ?_,
    fun p _ _ hp2 h_deg2 h_ti h_td ↦ ?_⟩
  · obtain ⟨h_u, h_fr, h_ad, h_sm⟩ := h_geom p
    exact { unit := h_u
            frame := fun K _ ↦ h_fr K
            add := h_ad
            smul := h_sm
            exists_section := ⟨b₀, S, hb₀, hshift⟩ }
  · obtain ⟨h_u, h_fr, h_ad, h_sm⟩ := h_geom p
    have hshift : T.HasShiftAt p S :=
      ERH.HostTheta.hasShiftAt_of_integral_hostSections K₀ M_F exp_F hexp_hol σ V_F hV_F z_F hz_F
        h0_V B_F hB_an T rfl (fun v ↦ hU_line v) x hx
        (fun ρ ↦ congrArg (ofSection (z_F ρ) _ x - C ·) (congrArg (ofSection (z_F ρ) _) h0_eq))
        p S hsec
    exact { unit := h_u
            frame := fun K _ ↦ h_fr K
            add := h_ad
            smul := h_sm
            exists_section := ⟨b₀, S, hb₀, hshift⟩ }
  · obtain ⟨h_u, h_fr, h_ad, -⟩ := h_geom p
    exact T.hasSplitUnitAt_of_integral_cubical_and_deg2 p hp2 h_u (fun K _ ↦ h_fr K)
      h_ad h_ti h_td h_deg2

open Filter in
open scoped Topology in
/-- **Zero-Hessian general-`k` `ERH.HostTheta` constructor from an integral host CM model + ONE
CM-Rosati comparison at `P.rF` (eliminating `h_hess_K₀` completely!):**
discharges `h_hess_K₀` inside `ERH.HostTheta.exists_ofIntegralCMModel` via
`coeff_deg2_mem_K_of_rosati_comparison` using `a ρ = P.hostEmb ρ P.rF` (which automatically
satisfies `a ρ₁ + a ρ₂ ≠ 0` since `Im(hostEmb ρ P.rF) = √(ρ δ) > 0`). -/
theorem ERH.HostTheta.exists_ofIntegralCMModel_rosati
    (P : Parameters k) (K₀ : IntermediateField ℚ ℂ)
    (M_F : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K₀))))
    [ModuleObj (𝓞 P.F) M_F.group]
    (exp_F : (InfinitePlace k → ℂ) →+ (Over.mk (complexBase K₀.val.toRingHom) ⟶ M_F.group))
    (hexp_hol : ∀ z : InfinitePlace k → ℂ, HolomorphicAt (fun w ↦ (exp_F w).left) z)
    (hexp_cm : ∀ (c : 𝓞 P.F) (w : InfinitePlace k → ℂ),
      exp_F (fun ρ ↦ P.hostEmb ρ (c : P.F) * w ρ) = c • exp_F w)
    (σ : InfinitePlace k → ℂ) (hσ_ne : ∀ ρ : InfinitePlace k, σ ρ ≠ 0)
    (i₀ : M_F.chart) (V_F : M_F.X.Opens) (hV_F : IsAffineOpen V_F)
    (hV_le : V_F ≤ M_F.line.opens i₀)
    (z_F : InfinitePlace k → Γ(M_F.X, V_F)) (hz_F : IsEtaleChart M_F.group.hom V_F z_F)
    (h0_V : LandsIn M_F.origin V_F)
    (B_F : (InfinitePlace k → ℂ) → ℂ) (hB_an : AnalyticAt ℂ B_F 0) (hB_zero : B_F 0 = 1)
    (hB_cubical : ∀ K : ℕ, ∀ᶠ w : InfinitePlace k → ℂ in 𝓝 0,
      B_F (K • w) = B_F w ^ (K ^ 2) *
        ((M_F.frame K (fun _ ↦ i₀, i₀) (CommRingCat.of ℂ) (exp_F 0).left)⁻¹ *
          M_F.frame K (fun _ ↦ i₀, i₀) (CommRingCat.of ℂ) (exp_F w).left))
    (h_tan_K₀ : ∀ ρ ρ' : InfinitePlace k,
      deriv (fun c : ℂ ↦ PointFn.ofSection (z_F ρ) (CommRingCat.of ℂ)
        (exp_F (c • Pi.single ρ' (σ ρ'))).left) 0 ∈ K₀)
    (h_rF_K₀ : ∀ ρ : InfinitePlace k, P.hostEmb ρ P.rF ∈ K₀)
    (h_rosati : ∀ U : (MvPowerSeries (InfinitePlace k) ℂ)ˣ,
      (∀ v : InfinitePlace k → ℂ, alongLine v (U : MvPowerSeries (InfinitePlace k) ℂ) =
        taylorAtZero fun c : ℂ ↦ B_F fun ρ ↦ σ ρ * (c * v ρ)) →
      ∃ R_K : MvPowerSeries (Fin 2 × InfinitePlace k) K₀,
        (poincare U (fun ρ ↦ P.hostEmb ρ P.rF) 1 /
          poincare U 1 (-(fun ρ ↦ P.hostEmb ρ P.rF)) :
          (MvPowerSeries (Fin 2 × InfinitePlace k) ℂ)ˣ) = R_K.map K₀.val.toRingHom) :
    ∃ (T : ERH.HostTheta P)
      (U₀ : MvPowerSeries (InfinitePlace k) K₀)
      (Y₀ : InfinitePlace k → MvPowerSeries (InfinitePlace k) K₀),
      T.σ = σ ∧
      U₀.map K₀.val.toRingHom = T.U ∧
      (∀ ρ : InfinitePlace k, (Y₀ ρ).map K₀.val.toRingHom = T.Y ρ) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        ‖ιₚ (constantCoeff T.U)‖ = 1 ∧
        (∀ K : ℕ, ∃ H : MvPowerSeries (InfinitePlace k) (valRingCp p),
          rescale (fun _ : InfinitePlace k ↦ (K : ℂ_[p])) (T.U.map ιₚ) =
            (T.U.map ιₚ) ^ (K * K) * (seriesToCp H).subst fun ρ ↦ (T.Y ρ).map ιₚ) ∧
        (∀ ρ : InfinitePlace k, ∃ G : MvPowerSeries (Fin 2 × InfinitePlace k) (valRingCp p),
          ((T.Y ρ).map ιₚ).subst (fun ρ' : InfinitePlace k ↦
            (MvPowerSeries.X (0, ρ') + MvPowerSeries.X (1, ρ') :
              MvPowerSeries (Fin 2 × InfinitePlace k) ℂ_[p])) =
            (seriesToCp G).subst fun x : Fin 2 × InfinitePlace k ↦
              MvPowerSeries.rename (fun ρ' : InfinitePlace k ↦ (x.1, ρ')) ((T.Y x.2).map ιₚ)) ∧
        (∀ (c : 𝓞 P.F) (N : ℕ), p.Coprime N → ∀ ρ : InfinitePlace k,
          ∃ G : MvPowerSeries (InfinitePlace k) (valRingCp p),
            ((T.Y ρ).map ιₚ).subst (fun ρ' : InfinitePlace k ↦
              (C (ιₚ (P.hostEmb ρ' (c : P.F)) / (N : ℂ_[p])) * MvPowerSeries.X ρ' :
                MvPowerSeries (InfinitePlace k) ℂ_[p])) =
              (seriesToCp G).subst fun ρ' ↦ (T.Y ρ').map ιₚ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (b₀ : ℕ) (S : ERH.HostSection P b₀),
        p.Coprime b₀ → T.HasShiftAt p S → T.IsIntegralAt p) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (b₀ : ℕ) (S : ERH.HostSection P b₀),
        p.Coprime b₀ →
        (∀ (δ : 𝓞 P.F) (N : ℕ), δ * star δ = (N : 𝓞 P.F) → p.Coprime N →
          ∀ y : P.F, (∃ c : 𝓞 P.F, (c : P.F) = (δ : P.F) * y) →
          ∃ (L : IntermediateField ℚ ℂ) (hKL : K₀ ≤ L)
            (s_L : PointFn (Limits.pullback M_F.group.hom (specMap (ringOfIntegersIncl hKL)))),
            s_L.IsRegularOn
              (Limits.pullback.fst M_F.group.hom (specMap (ringOfIntegersIncl hKL)) ⁻¹ᵁ V_F) ∧
            ∀ᶠ w : InfinitePlace k → ℂ in 𝓝 0,
              (fockForm (InfinitePlace k)).thetaShift (P.hostImage y) S.Θ
                  (fun ρ ↦ P.hostEmb ρ ((star δ : 𝓞 P.F) : P.F) * w ρ) =
                B_F w ^ N * s_L (CommRingCat.of ℂ)
                  (Limits.pullback.lift (exp_F w).left (complexBase L.val.toRingHom)
                    ((Over.w (exp_F w)).trans (complexBase_eq_comp_ringOfIntegersIncl hKL)))) →
        T.IsIntegralAt p) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], p ≠ 2 →
        (∀ d : InfinitePlace k →₀ ℕ, d.degree = 2 → ‖ιₚ (coeff d T.U)‖ ≤ 1) →
        (∀ ρ ρ' : InfinitePlace k, ‖ιₚ (coeff (Finsupp.single ρ' 1) (T.Y ρ))‖ ≤ 1) →
        ‖ιₚ (Matrix.of fun ρ ρ' : InfinitePlace k ↦
          coeff (Finsupp.single ρ' 1) (T.Y ρ)).det‖ = 1 →
        T.HasSplitUnitAt p) := by
  -- Discharge `h_hess_K₀` from doubling (`K = 2`) + `h_rosati`.
  let scaleF : (InfinitePlace k → ℂ) →L[ℂ] (InfinitePlace k → ℂ) :=
    ContinuousLinearMap.pi fun ρ : InfinitePlace k ↦ σ ρ • ContinuousLinearMap.proj ρ
  let e_σ : (InfinitePlace k → ℂ) →+ (Over.mk (complexBase K₀.val.toRingHom) ⟶ M_F.group) :=
    exp_F.comp scaleF.toLinearMap.toAddMonoidHom
  have he_σ_hol (w : InfinitePlace k → ℂ) : HolomorphicAt (fun u ↦ (e_σ u).left) w :=
    (hexp_hol (scaleF w)).comp (g := scaleF) (v₀ := w) (scaleF.analyticAt w)
  have h0_V_K : LandsIn (specMap (algebraMap (𝓞 K₀) K₀) ≫ M_F.origin) V_F := h0_V.comp _
  have h_tan' (ρ' ρ : InfinitePlace k) :
      deriv (fun c : ℂ ↦ ofSection (z_F ρ) (CommRingCat.of ℂ) (e_σ (c • Pi.single ρ' 1)).left) 0 ∈ K₀ := by
    have h_arg (c : ℂ) : scaleF (c • Pi.single ρ' (1 : ℂ)) = c • Pi.single ρ' (σ ρ') := by
      ext τ; change σ τ * (c * (Pi.single ρ' (1 : ℂ) : InfinitePlace k → ℂ) τ) = _
      by_cases h : τ = ρ'
      · subst h; simp [mul_comm]
      · simp [h]
    have h_fn : (fun c : ℂ ↦ ofSection (z_F ρ) (CommRingCat.of ℂ) (e_σ (c • Pi.single ρ' 1)).left) =
        fun c : ℂ ↦ ofSection (z_F ρ) (CommRingCat.of ℂ) (exp_F (c • Pi.single ρ' (σ ρ'))).left :=
      funext fun c ↦ by
        change ofSection (z_F ρ) (CommRingCat.of ℂ) (exp_F (scaleF (c • Pi.single ρ' 1))).left = _
        rw [h_arg]
    rw [h_fn]; exact h_tan_K₀ ρ ρ'
  obtain ⟨x, x_K, _, hx, _, _, hxK_const, hx_eq, -, -⟩ :=
    exists_formalPoint_descent_of_firstOrderTangent e_σ he_σ_hol hV_F hz_F h0_V_K h_tan'
  refine ERH.HostTheta.exists_ofIntegralCMModel P K₀ M_F exp_F hexp_hol hexp_cm σ hσ_ne i₀ V_F
    hV_F hV_le z_F hz_F h0_V B_F hB_an hB_zero hB_cubical h_tan_K₀ fun U hU_line ↦ ?_
  have hU0 : constantCoeff U = 1 := by
    have h1 := congrArg PowerSeries.constantCoeff (hU_line 0)
    rw [constantCoeff_alongLine, constantCoeff_taylorAtZero] at h1
    have hz : (fun ρ : InfinitePlace k ↦ σ ρ * (0 * (0 : InfinitePlace k → ℂ) ρ)) = 0 := by ext; simp
    rw [hz, hB_zero] at h1
    exact h1
  have hU_unit : IsUnit U := MvPowerSeries.isUnit_iff_constantCoeff.2 (by rw [hU0]; exact isUnit_one)
  have h0_eq : (e_σ 0).left = (exp_F 0).left := by
    change (exp_F (scaleF 0)).left = (exp_F 0).left; rw [map_zero]
  have he0_K : (exp_F 0).left = specMap K₀.val.toRingHom ≫ (specMap (algebraMap (𝓞 K₀) K₀) ≫ M_F.origin) := by
    let π : Over.mk (complexBase K₀.val.toRingHom) ⟶ Over.mk (𝟙 _) :=
      Over.homMk (complexBase K₀.val.toRingHom)
    have h : π ≫ (0 : Over.mk (𝟙 _) ⟶ M_F.group) = 0 := New.comp_zero π
    have h1 : (exp_F 0).left = complexBase K₀.val.toRingHom ≫ M_F.origin := by
      change (exp_F 0).left = (π ≫ (0 : Over.mk (𝟙 _) ⟶ M_F.group)).left; rw [map_zero, h]
    rw [h1]
    change complexBase K₀.val.toRingHom ≫ M_F.origin = _
    rw [← Category.assoc, complexBase, specMap, specMap, specMap, ← Spec.map_comp]; rfl
  have h0_cub2 : LandsIn M_F.origin
      (((M_F.line.pow (2 ^ 2)).mul (M_F.line.pull (M_F.multiple 2)).inv).opens (fun _ ↦ i₀, i₀)) := by
    refine landsIn_inf.2 ⟨(landsIn_iInf _).2 fun _ ↦ h0_V.mono hV_le, landsIn_preimage.2 ?_⟩
    have h0 : M_F.origin ≫ M_F.multiple 2 = M_F.origin := by
      change ((0 : 𝟙_ _ ⟶ M_F.group) ≫ (2 • 𝟙 M_F.group)).left = (0 : 𝟙_ _ ⟶ M_F.group).left
      rw [comp_nsmul, Category.comp_id, nsmul_zero]
    rw [h0]; exact h0_V.mono hV_le
  have h0_cub2_ℂ : LandsIn (e_σ 0).left
      (((M_F.line.pow (2 ^ 2)).mul (M_F.line.pull (M_F.multiple 2)).inv).opens (fun _ ↦ i₀, i₀)) := by
    rw [h0_eq, he0_K]; exact (h0_cub2.comp _).comp _
  have hxK_cub2 : LandsIn x_K
      (((M_F.line.pow (2 ^ 2)).mul (M_F.line.pull (M_F.multiple 2)).inv).opens (fun _ ↦ i₀, i₀)) :=
    landsIn_of_constantCoeff (hxK_const.symm ▸ h0_cub2.comp _)
  let w2_0 : K₀ := M_F.frame 2 (fun _ ↦ i₀, i₀) _ (specMap (algebraMap (𝓞 K₀) K₀) ≫ M_F.origin)
  let Q₂_K : MvPowerSeries (InfinitePlace k) K₀ := C w2_0⁻¹ * M_F.frame 2 (fun _ ↦ i₀, i₀) _ x_K
  have hw2_0_ne : w2_0 ≠ 0 := ((M_F.cubical 2).2 (fun _ ↦ i₀, i₀) _ _ (h0_cub2.comp _)).ne_zero
  have hQ₂0 : constantCoeff Q₂_K = 1 := by
    simp only [Q₂_K, map_mul, constantCoeff_C]
    have h1 : constantCoeff (M_F.frame 2 (fun _ ↦ i₀, i₀) _ x_K) = w2_0 := by
      change constantCoeff (M_F.frame 2 (fun _ ↦ i₀, i₀) _ x_K) =
        M_F.frame 2 (fun _ ↦ i₀, i₀) _ (specMap (algebraMap (𝓞 K₀) K₀) ≫ M_F.origin)
      rw [← hxK_const]
      exact ((M_F.cubical 2).1.1 (fun _ ↦ i₀, i₀)
        (ofHom (constantCoeff (σ := InfinitePlace k) (R := K₀))) x_K hxK_cub2).symm
    rw [h1, inv_mul_cancel₀ hw2_0_ne]
  have h_dbl : rescale (fun _ : InfinitePlace k ↦ (2 : ℂ)) U = U ^ 4 * Q₂_K.map K₀.val.toRingHom := by
    apply eq_of_forall_alongLine
    intro v
    have h_lhs : alongLine v (rescale (fun _ : InfinitePlace k ↦ (2 : ℂ)) U) =
        taylorAtZero fun c : ℂ ↦ B_F (2 • scaleF (c • v)) := by
      have h1 : alongLine v (rescale (fun _ : InfinitePlace k ↦ (2 : ℂ)) U) = alongLine ((2 : ℂ) • v) U := by
        simp only [alongLine, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          rescale_rescale]; congr 2
      rw [h1, hU_line ((2 : ℂ) • v)]
      congr 1; funext c; congr 1; ext ρ
      simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, scaleF,
        ContinuousLinearMap.pi_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply]
      ring
    have hQ₂_map : Q₂_K.map K₀.val.toRingHom =
        C (M_F.frame 2 (fun _ ↦ i₀, i₀) (CommRingCat.of ℂ) (exp_F 0).left)⁻¹ *
          M_F.frame 2 (fun _ ↦ i₀, i₀) _ x := by
      simp only [Q₂_K, map_mul, map_C, map_inv₀]
      have hW_x : (M_F.frame 2 (fun _ ↦ i₀, i₀) _ x_K).map K₀.val.toRingHom =
          M_F.frame 2 (fun _ ↦ i₀, i₀) _ x := by
        rw [← hx_eq]
        exact ((M_F.cubical 2).1.1 (fun _ ↦ i₀, i₀) (ofHom (MvPowerSeries.map K₀.val.toRingHom))
          x_K hxK_cub2).symm
      have hW_0 : K₀.val.toRingHom w2_0 = M_F.frame 2 (fun _ ↦ i₀, i₀) (CommRingCat.of ℂ) (exp_F 0).left := by
        rw [he0_K]
        exact ((M_F.cubical 2).1.1 (fun _ ↦ i₀, i₀) (ofHom K₀.val.toRingHom) _ (h0_cub2.comp _)).symm
      rw [hW_x, hW_0]
    have h_rhs : alongLine v (U ^ 4 * Q₂_K.map K₀.val.toRingHom) =
        taylorAtZero fun c : ℂ ↦ B_F (scaleF (c • v)) ^ 4 *
          ((M_F.frame 2 (fun _ ↦ i₀, i₀) (CommRingCat.of ℂ) (exp_F 0).left)⁻¹ *
            M_F.frame 2 (fun _ ↦ i₀, i₀) (CommRingCat.of ℂ) (exp_F (scaleF (c • v))).left) := by
      rw [hQ₂_map, map_mul, map_pow, map_mul, alongLine_C, hU_line v,
        (hx h0_cub2_ℂ).2 _ ((M_F.cubical 2).1.1 (fun _ ↦ i₀, i₀)) v]
      have hline : AnalyticAt ℂ (fun c : ℂ ↦ c • v) 0 := by fun_prop
      have hBσ_an : AnalyticAt ℂ (fun w : InfinitePlace k → ℂ ↦ B_F (scaleF w)) 0 :=
        hB_an.comp_of_eq (scaleF.analyticAt 0) (map_zero scaleF)
      have hB_c : AnalyticAt ℂ (fun c : ℂ ↦ B_F (scaleF (c • v))) 0 :=
        hBσ_an.comp_of_eq hline (zero_smul ℂ v)
      have hW_c : AnalyticAt ℂ (fun c : ℂ ↦ M_F.frame 2 (fun _ ↦ i₀, i₀) (CommRingCat.of ℂ) (e_σ (c • v)).left) 0 :=
        ((he_σ_hol 0 ((M_F.cubical 2).1.1 (fun _ ↦ i₀, i₀)) h0_cub2_ℂ).2).comp_of_eq hline (zero_smul ℂ v)
      have h_arg_B : (fun c : ℂ ↦ B_F fun ρ ↦ σ ρ * (c * v ρ)) = fun c ↦ B_F (scaleF (c • v)) := rfl
      rw [h_arg_B, ← taylorAtZero_const, ← taylorAtZero_mul analyticAt_const hW_c, ← taylorAtZero_pow hB_c]
      exact (taylorAtZero_mul (hB_c.pow 4) (analyticAt_const.mul hW_c)).symm
    rw [h_lhs, h_rhs]
    apply taylorAtZero_eq_of_germ
    have h_tend : Tendsto (fun c : ℂ ↦ scaleF (c • v)) (𝓝 0) (𝓝 0) := by
      have h1 : (fun c : ℂ ↦ scaleF (c • v)) = fun c ↦ c • scaleF v :=
        funext fun c ↦ map_smul scaleF c v
      rw [h1]
      exact (continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℂ _)
    exact h_tend.eventually (hB_cubical 2)
  obtain ⟨R_K, hR_K⟩ := h_rosati hU_unit.unit hU_line
  have ha_ne (ρ₁ ρ₂ : InfinitePlace k) : P.hostEmb ρ₁ P.rF + P.hostEmb ρ₂ P.rF ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    rw [Complex.add_im, Complex.zero_im, P.hostEmb_rF, P.hostEmb_rF] at him
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add] at him
    have hpos1 : 0 < Real.sqrt ((ρ₁.embedding (P.δ : k)).re) := Real.sqrt_pos.2 (P.δ_totPos ρ₁.embedding)
    have hpos2 : 0 < Real.sqrt ((ρ₂.embedding (P.δ : k)).re) := Real.sqrt_pos.2 (P.δ_totPos ρ₂.embedding)
    linarith
  exact coeff_deg2_mem_K_of_rosati_comparison hU_unit.unit hU0
    (coeff_deg1_mem_K_of_doubling hU0 hQ₂0 h_dbl)
    (fun ρ ↦ P.hostEmb ρ P.rF) h_rF_K₀ ha_ne R_K hR_K

/-! ### Section 4: `ReducedThetaStructure`-Free Vacuum Scalar & Unified `ERH.ThetaModel` Bridges
(Connecting Integral CM Host Models, First-Order Tangent/Hessian Descent, & `GlobalCMModelToTheta`) -/

section ReducedThetaFreeBridges

open ComplexConjugate

/-- Nonvanishing of `chart.sectionFunction S` directly from a marked complex uniformisation and
nonzero special-fibre reduction at `2`, via `SignedCharts.exists_unit_ratShift_of_markedUniformisation`
(**ZERO `ReducedThetaStructure` / ZERO `hpair` required**). -/
theorem ERH.VacuumDescent.CubicalFibreModel.sectionFunction_ne_zero_of_markedUniformisation
    {P : Parameters k} {s : ℕ} {L : Type} [Field L] {σ : L →+* ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))}
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (chart : SignedCharts σ M (P.E s))
    (par : M.line.picClass.ParallelogramLaw)
    {A : Over (Spec (CommRingCat.of ℂ))} [AddObj A] [ModuleObj ℤ A]
    {π : (Over.map (complexBase σ)).obj A ⟶ M.group}
    (H : IsGroupBaseChange (R := ℤ) (complexBase σ) π)
    (u : Uniformisation A (InfinitePlace (P.E s) × Unit → ℂ))
    (hu : chart.expMap = (complexPointEquiv H).toAddMonoidHom.comp u.expMap)
    (prim₂ : ∀ [Fact (Nat.Prime 2)] [PadicPlace 2],
      reducedPowerSection (σ := σ) (M := M) (p := 2) (N := 1) hS ≠ 0) :
    chart.sectionFunction S ≠ 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : PadicPlace 2 := ⟨complexToCp (New.exists_ringEquiv_extend mk_complex_eq_mk_padicAlgCl
    (algebraMap ℚ ℂ) (algebraMap ℚ (PadicAlgCl 2)) (algebraMap ℚ ℂ).injective
    (algebraMap ℚ (PadicAlgCl 2)).injective).choose⟩
  obtain ⟨γ, -, hnorm⟩ :=
    chart.exists_unit_ratShift_of_markedUniformisation (p := 2) hS par H u hu prim₂
  intro h0
  rw [h0] at hnorm
  have hrz : ratShift γ (0 : (InfinitePlace (P.E s) × Unit → ℂ) → ℂ) 0 = 0 := by
    simp [map_zero]
  rw [hrz, map_zero, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Canonical nonzero vacuum scalar extracted from a stage cubical section `S`, `SignedCharts`,
`ParallelogramLaw`, and marked uniformisation (**ZERO `ReducedThetaStructure` / ZERO `hpair`**). -/
noncomputable def ERH.VacuumDescent.CubicalFibreModel.sectionScalarOfMarkedUniformisation
    {P : Parameters k} {s : ℕ} {L : Type} [Field L] {σ : L →+* ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))}
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (chart : SignedCharts σ M (P.E s))
    (par : M.line.picClass.ParallelogramLaw)
    {A : Over (Spec (CommRingCat.of ℂ))} [AddObj A] [ModuleObj ℤ A]
    {π : (Over.map (complexBase σ)).obj A ⟶ M.group}
    (H : IsGroupBaseChange (R := ℤ) (complexBase σ) π)
    (u : Uniformisation A (InfinitePlace (P.E s) × Unit → ℂ))
    (hu : chart.expMap = (complexPointEquiv H).toAddMonoidHom.comp u.expMap)
    (prim₂ : ∀ [Fact (Nat.Prime 2)] [PadicPlace 2],
      reducedPowerSection (σ := σ) (M := M) (p := 2) (N := 1) hS ≠ 0) : ℂ :=
  (existsUnique_vacuumScalar_of_isThetaFunction
    (sectionFunction_ne_zero_of_markedUniformisation (P := P) hS chart par H u hu prim₂)
    (chart.isThetaFunction hS)).choose

/-- `sectionScalarOfMarkedUniformisation` is nonzero and satisfies
`chart.sectionFunction S = a • entireTheta vacElem`. -/
theorem ERH.VacuumDescent.CubicalFibreModel.sectionScalarOfMarkedUniformisation_spec
    {P : Parameters k} {s : ℕ} {L : Type} [Field L] {σ : L →+* ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))}
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (chart : SignedCharts σ M (P.E s))
    (par : M.line.picClass.ParallelogramLaw)
    {A : Over (Spec (CommRingCat.of ℂ))} [AddObj A] [ModuleObj ℤ A]
    {π : (Over.map (complexBase σ)).obj A ⟶ M.group}
    (H : IsGroupBaseChange (R := ℤ) (complexBase σ) π)
    (u : Uniformisation A (InfinitePlace (P.E s) × Unit → ℂ))
    (hu : chart.expMap = (complexPointEquiv H).toAddMonoidHom.comp u.expMap)
    (prim₂ : ∀ [Fact (Nat.Prime 2)] [PadicPlace 2],
      reducedPowerSection (σ := σ) (M := M) (p := 2) (N := 1) hS ≠ 0) :
    let a := sectionScalarOfMarkedUniformisation (P := P) hS chart par H u hu prim₂
    a ≠ 0 ∧
    chart.sectionFunction S =
      a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem := by
  have hspec := (existsUnique_vacuumScalar_of_isThetaFunction
    (sectionFunction_ne_zero_of_markedUniformisation (P := P) hS chart par H u hu prim₂)
    (chart.isThetaFunction hS)).choose_spec.1
  exact ⟨hspec.1, hspec.2.symm⟩

/-- **Field 5 (`torsion_readings`) and primitivity with ZERO `ReducedThetaStructure`:**
for EVERY totally real field `k` and stage `s`, `sectionScalarOfMarkedUniformisation` is nonzero,
has `p`-integral rational torsion readings and finite readings at every prime `p`, and attains a
`p`-adic unit reading at every prime `p` (via `SignedCharts.exists_unit_ratShift_of_markedUniformisation`). -/
theorem ERH.VacuumDescent.CubicalFibreModel.sectionScalarOfMarkedUniformisation_primitive_and_torsion_readings
    {P : Parameters k} {s : ℕ} {L : Type} [Field L] {σ : L →+* ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))}
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (chart : SignedCharts σ M (P.E s))
    (par : M.line.picClass.ParallelogramLaw)
    {A : Over (Spec (CommRingCat.of ℂ))} [AddObj A] [ModuleObj ℤ A]
    {π : (Over.map (complexBase σ)).obj A ⟶ M.group}
    (H : IsGroupBaseChange (R := ℤ) (complexBase σ) π)
    (u : Uniformisation A (InfinitePlace (P.E s) × Unit → ℂ))
    (hu : chart.expMap = (complexPointEquiv H).toAddMonoidHom.comp u.expMap)
    (prim : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
      reducedPowerSection (σ := σ) (M := M) (p := q) (N := 1) hS ≠ 0) :
    let a := sectionScalarOfMarkedUniformisation (P := P) hS chart par H u hu (fun {_} {_} ↦ prim 2)
    a ≠ 0 ∧
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (γ : Unit → P.E s),
      ‖ιₚ (ratShift γ (a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤ 1) ∧
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
      ‖ιₚ (a * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1) ∧
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s,
        ‖ιₚ (ratShift γ (a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ = 1) := by
  let a := sectionScalarOfMarkedUniformisation (P := P) hS chart par H u hu (fun {_} {_} ↦ prim 2)
  obtain ⟨ha_ne, hF⟩ := sectionScalarOfMarkedUniformisation_spec (P := P) hS chart par H u hu (fun {_} {_} ↦ prim 2)
  have h_tor := torsion_readings P s a hS (chart.torsionCharts hS) hF
  have h_unit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s,
        ‖ιₚ (ratShift γ (a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ = 1 := by
    intro p _ _
    obtain ⟨γ, -, hnorm⟩ :=
      chart.exists_unit_ratShift_of_markedUniformisation (p := p) hS par H u hu (prim p)
    exact ⟨γ, hF ▸ hnorm⟩
  have h_rng :
      Set.range (fun x : Unit → 𝔸f (P.E s) ↦ a * (stdSpace (P.E s) Unit).vacElem (finVec x)) =
        Set.range (fun γ : Unit → P.E s ↦
          ratShift γ (a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem) 0) := by
    let V := stdSpace (P.E s) Unit
    have he : Space.entireTheta (a • V.vacElem) = a • V.entireTheta V.vacElem := by
      ext z; simp [Space.entireTheta, mul_div_assoc]
    simpa only [he, Space.smul_apply, smul_eq_mul] using
      V.range_apply_finVec_eq_range_ratShift_entireTheta
        (SMulMemClass.smul_mem a V.vacElem_mem_finitePart)
  refine ⟨ha_ne, h_tor, fun p _ _ x ↦ ?_, h_unit⟩
  obtain ⟨γ, hγ⟩ := h_rng.subset ⟨x, rfl⟩
  dsimp only at hγ
  rw [← hγ]
  exact h_tor p γ

/-- **Unified general-`k` `ERH.ThetaModel` constructor with ZERO `ReducedThetaStructure`
(upgrading `GeneralThetaModel.exists_ofHostThetaAndSection` via `SignedDivisionCommutator`):**
constructs `ERH.ThetaModel P s` with `v = 1`, ZERO `ReducedThetaStructure`, ZERO `frame_two`,
ZERO `hζ`, ZERO `htK`, ZERO `hJ₀`, ZERO per-stage `OrdinaryFrameChart`, ZERO higher-rank `frame(i)`,
and ZERO `frame(iii)`. -/
theorem ERH.ThetaModel.exists_ofHostThetaAndMarkedUniformisation
    {P : Parameters k} {s : ℕ}
    (T : ERH.HostTheta P) (t : P.Φ s → ℂ)
    (ht_ne : ∀ τ : P.Φ s, t τ ≠ 0) (ht_alg : ∀ τ : P.Φ s, IsAlgebraic ℚ (t τ))
    (K₀ : IntermediateField ℚ ℂ) [NumberField K₀]
    (U₀ : MvPowerSeries (InfinitePlace k) K₀) (hU₀ : U₀.map K₀.val.toRingHom = T.U)
    (Y₀ : InfinitePlace k → MvPowerSeries (InfinitePlace k) K₀)
    (hY₀ : ∀ ρ : InfinitePlace k, (Y₀ ρ).map K₀.val.toRingHom = T.Y ρ)
    (ht_unit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      SplitsCompletely (P.E s) p → ∀ τ : P.Φ s, ‖ιₚ (t τ)‖ = 1)
    (hT_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ¬ p ∣ P.q₁ s → p ≠ P.d → ¬ (p : ℤ) ∣ NumberField.discr k → T.IsIntegralAt p)
    (hT_split : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      SplitsCompletely (P.E s) p → T.HasSplitUnitAt p)
    {L : Type} [Field L] {σ_L : L →+* ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))}
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (chart : SignedCharts σ_L M (P.E s))
    (par : M.line.picClass.ParallelogramLaw)
    {A : Over (Spec (CommRingCat.of ℂ))} [AddObj A] [ModuleObj ℤ A]
    {π : (Over.map (complexBase σ_L)).obj A ⟶ M.group}
    (H : IsGroupBaseChange (R := ℤ) (complexBase σ_L) π)
    (u : Uniformisation A (InfinitePlace (P.E s) × Unit → ℂ))
    (hu : chart.expMap = (complexPointEquiv H).toAddMonoidHom.comp u.expMap)
    (prim : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
      reducedPowerSection (σ := σ_L) (M := M) (p := q) (N := 1) hS ≠ 0)
    (frame_one :
      ∃ F₁ : MvPowerSeries (P.Φ s × Unit) K₀, F₁.map K₀.val.toRingHom =
        sectionScalarOfMarkedUniformisation (P := P) hS chart par H u hu (fun {_} {_} ↦ prim 2) •
          (stdSpace (P.E s) Unit).jetSeriesPi (fun τ ↦ t τ * T.σ (P.placeRow s τ))
            (stdSpace (P.E s) Unit).vacElem)
    (h_oneCopy_level :
      ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
        {β : 𝓞 P.F} {p₀ p₁ : ℕ}, p₀.Prime → p₁.Prime → p₀ ≠ p₁ → (p = p₀ ∨ p = p₁) →
        SplitsCompletely (P.E s) p₀ → SplitsCompletely (P.E s) p₁ →
        β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F) →
        Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤ →
        ∀ 𝔪 : Modulus (P.E s),
          𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))) →
        ∀ d : ℕ, 3 * d + 2 ≤ min p₀ p₁ →
        ∀ c_v : ℂ_[p], ‖c_v‖ = 1 →
          let a := sectionScalarOfMarkedUniformisation (P := P) hS chart par H u hu (fun {_} {_} ↦ prim 2)
          let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
          let marks : P.Φ s → ℂ :=
            fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * (t τ * T.σ (P.placeRow s τ))
          let W₁ := (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)
          (∀ (y₁ : Matrix Unit Unit 𝔪.ResidueRing) (α : P.Φ s →₀ ℕ), α.degree ≤ d →
            ∃ r : valRingCp p,
              coeff α (rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                ((a • W₁.jetSeriesPi marks
                    (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
                      (Pi.single y₁ 1) Fock.vacVector)).map ιₚ)) = (c_v / ιₚ D_β) * (r : ℂ_[p])) ∧
          (∀ α : JetModuleCriterion.JetIdx (P.Φ s) d,
            (c_v / ιₚ D_β) • JetModuleCriterion.jetTrunc d (monomial α.1 (1 : ℂ_[p])) ∈
              Submodule.span (valRingCp p) (Set.range fun y₁ : Matrix Unit Unit 𝔪.ResidueRing ↦
                JetModuleCriterion.jetTrunc d (rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                  ((a • W₁.jetSeriesPi marks
                      (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
                        (Pi.single y₁ 1) Fock.vacVector)).map ιₚ))))) :
    ∃ TM : ERH.ThetaModel P s,
      TM.a = sectionScalarOfMarkedUniformisation (P := P) hS chart par H u hu (fun {_} {_} ↦ prim 2) ∧
      TM.s_upper = (fun τ ↦ t τ * T.σ (P.placeRow s τ)) ∧
      TM.v = 1 ∧
      K₀ ≤ TM.K ∧
      TM.U.map TM.K.val.toRingHom = T.towerUnit s t ∧
      (∀ τ : P.Φ s, (TM.X τ).map TM.K.val.toRingHom = T.towerCoord s t τ) := by
  classical
  let a : ℂ := sectionScalarOfMarkedUniformisation (P := P) hS chart par H u hu (fun {_} {_} ↦ prim 2)
  obtain ⟨ha_ne, h_tor, h_fin_int, -⟩ :=
    sectionScalarOfMarkedUniformisation_primitive_and_torsion_readings (P := P) hS chart par H u hu prim
  let S_tζ : Finset ℂ :=
    (Finset.univ.image t) ∪ (Finset.univ.image fun τ : P.Φ s ↦ conj (Φ τ (P.ζ s)))
  have hS_tζ : ∀ z ∈ S_tζ, IsAlgebraic ℚ z := by
    intro z hz
    rcases Finset.mem_union.1 hz with hz1 | hz2
    · obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 hz1
      exact ht_alg τ
    · obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 hz2
      have hpow : (conj (Φ τ (P.ζ s))) ^ P.q₁ s = 1 := by
        rw [← map_pow, ← map_pow, P.isPrimitiveRoot_zeta.pow_eq_one, map_one, map_one]
      exact ⟨Polynomial.X ^ P.q₁ s - 1,
        (Polynomial.monic_X_pow_sub_C 1 (NeZero.ne (P.q₁ s))).ne_zero, by
          simp [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, hpow]⟩
  let K₁ : IntermediateField ℚ ℂ := K₀ ⊔ IntermediateField.adjoin ℚ (S_tζ : Set ℂ)
  have hK₁_nf : NumberField K₁ := numberField_sup_adjoin_finset S_tζ hS_tζ
  have hK₀_le_K₁ : K₀ ≤ K₁ := le_sup_left
  let j₁ : K₀ →+* K₁ := (IntermediateField.inclusion hK₀_le_K₁).toRingHom
  have htK₁ (τ : P.Φ s) : t τ ∈ K₁ :=
    (le_sup_right : IntermediateField.adjoin ℚ (S_tζ : Set ℂ) ≤ K₁)
      (IntermediateField.subset_adjoin ℚ _
        (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image.2 ⟨τ, Finset.mem_univ τ, rfl⟩))))
  have hζK₁ (τ : P.Φ s) (j : ℕ) : conj (Φ τ (P.ζ s ^ j)) ∈ K₁ := by
    have h1 : conj (Φ τ (P.ζ s)) ∈ K₁ :=
      (le_sup_right : IntermediateField.adjoin ℚ (S_tζ : Set ℂ) ≤ K₁)
        (IntermediateField.subset_adjoin ℚ _
          (Finset.mem_coe.2 (Finset.mem_union_right _
            (Finset.mem_image.2 ⟨τ, Finset.mem_univ τ, rfl⟩))))
    rw [map_pow, map_pow]
    exact pow_mem h1 j
  let U₁ : MvPowerSeries (P.Φ s) K₁ := T.towerUnitOver s K₁ (U₀.map j₁) htK₁ hζK₁
  let X₁ : P.Φ s → MvPowerSeries (P.Φ s) K₁ :=
    T.towerCoordOver s K₁ (fun ρ ↦ (Y₀ ρ).map j₁) htK₁ hζK₁
  have hU₀_K₁ : (U₀.map j₁).map K₁.val.toRingHom = T.U := by rw [map_map]; exact hU₀
  have hY₀_K₁ (ρ : InfinitePlace k) : ((Y₀ ρ).map j₁).map K₁.val.toRingHom = T.Y ρ := by
    rw [map_map]; exact hY₀ ρ
  have hU₁ : U₁.map K₁.val.toRingHom = T.towerUnit s t := T.map_towerUnitOver K₁ hU₀_K₁ htK₁ hζK₁
  have hX₁ (τ : P.Φ s) : (X₁ τ).map K₁.val.toRingHom = T.towerCoord s t τ :=
    T.map_towerCoordOver K₁ hY₀_K₁ htK₁ hζK₁ τ
  have hU₁_ne0 : constantCoeff U₁ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg constantCoeff hU₁
    rw [constantCoeff_map, h0, map_zero] at h1
    exact T.constantCoeff_towerUnit_ne s t h1.symm
  have hX₁_zero (τ : P.Φ s) : constantCoeff (X₁ τ) = 0 := by
    have h1 := congrArg constantCoeff (hX₁ τ)
    rw [constantCoeff_map, T.constantCoeff_towerCoord] at h1
    exact (map_eq_zero_iff K₁.val.toRingHom K₁.val.toRingHom.injective).1 h1
  have hJ₀ : (Matrix.of fun ρ ρ' : InfinitePlace k ↦
      coeff (Finsupp.single ρ' 1) (T.Y ρ)).det ≠ 0 := by
    obtain ⟨p₀, -, hp₀, hspl₀⟩ := P.exists_gt_prime_splitsCompletely_E s 2
    have : Fact p₀.Prime := ⟨hp₀⟩
    let : PadicPlace p₀ := ⟨complexToCp (New.exists_ringEquiv_extend mk_complex_eq_mk_padicAlgCl
      (algebraMap ℚ ℂ) (algebraMap ℚ (PadicAlgCl p₀)) (algebraMap ℚ ℂ).injective
      (algebraMap ℚ (PadicAlgCl p₀)).injective).choose⟩
    intro h0
    have h1 := (hT_split p₀ hspl₀).2.2.2
    rw [h0, map_zero, norm_zero] at h1
    exact zero_ne_one h1
  have hX₁_lin : IsUnit (Matrix.of fun i j : P.Φ s ↦ coeff (Finsupp.single j 1) (X₁ i)).det :=
    New.Parameters.isUnit_det_linearPart_of_towerCoord T t ht_ne hJ₀ K₁ X₁ hX₁
  have h_frame₁ : ∃ F₁ : MvPowerSeries (P.Φ s × Unit) K₁, F₁.map K₁.val.toRingHom =
      a • (stdSpace (P.E s) Unit).jetSeriesPi (fun τ ↦ t τ * T.σ (P.placeRow s τ))
        (stdSpace (P.E s) Unit).vacElem := by
    obtain ⟨F₁, hF₁⟩ := frame_one
    exact ⟨F₁.map j₁, by rw [map_map]; exact hF₁⟩
  have h_split₁ : ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
      ERH.SplitUnitAt (ιₚ.comp K₁.val.toRingHom) U₁ X₁ := fun {p} _ _ hspl ↦
    T.splitUnit_tower t K₁ U₁ hU₁ X₁ hX₁ hspl (hT_split p hspl) (ht_unit p hspl)
  obtain ⟨TM, hMa, hMs, hMv, hK₁_le, hU_tm, hX_tm⟩ :=
    ERH.ThetaModel.exists_of_torsion_readings P s K₁ a ha_ne
      (fun τ ↦ t τ * T.σ (P.placeRow s τ)) (fun τ ↦ mul_ne_zero (ht_ne τ) (T.σ_ne _))
      U₁ hU₁_ne0 X₁ hX₁_zero hX₁_lin h_frame₁
      (T.thetaModel_upper t K₁ h_fin_int U₁ hU₁ X₁ hX₁ hT_int)
      (fun {p} _ _ {β p₀ p₁} hp₀ hp₁ hne hl hs₀ hs₁ hnorm hcop 𝔪 h𝔪 D hD c_v hc_v ↦ by
        have hs : SplitsCompletely (P.E s) p := hl.elim (fun h ↦ h ▸ hs₀) (fun h ↦ h ▸ hs₁)
        have hD_lt : D < p := by
          obtain ⟨h₀, h₁⟩ := le_min_iff.1 hD
          rcases hl with rfl | rfl <;> omega
        obtain ⟨h_up, h_lo⟩ := h_oneCopy_level hp₀ hp₁ hne hl hs₀ hs₁ hnorm hcop 𝔪 h𝔪 D hD c_v hc_v
        exact ERH.SplitUnitAt.span_jetTrunc_modDatum_eq_of_oneCopy 𝔪 12 (p₀ * p₁) D hD_lt a
          (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * (t τ * T.σ (P.placeRow s τ)))
          (c_v / ιₚ (∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))))
          hX₁_zero (h_split₁ hs) h_up h_lo)
      (fun {p} _ _ hspl ↦ h_split₁ hspl)
      (P.exists_gt_prime_splitsCompletely_E s)
      h_tor
  exact ⟨TM, hMa, hMs, hMv, hK₀_le_K₁.trans hK₁_le, hU_tm.trans hU₁, fun τ ↦ (hX_tm τ).trans (hX₁ τ)⟩

open Filter in
open scoped Topology in
/-- **End-to-end consumer bridge from an integral CM host model + geometric stage section
(ZERO `ERH.HostTheta`, ZERO `hF`, ZERO `OrdinaryFrameChart`, ZERO `ReducedThetaStructure`,
ZERO all-order `(l, hl)`, ZERO all-order `(B_K, hB_K)`!):**
wires `ERH.HostTheta.exists_ofIntegralCMModel` (using primitive-root `HasSplitUnitAt` from degree-2
`p`-integrality alone — NO `hF`!), `exists_frame_one_of_signedCharts_firstOrderTangent` (Field 1(i)
from 1st-order tangents + degree-2 Hessian), `PrincipalThetaMarking.exists_marked_principalModel_of_geometric_section`,
and `ERH.ThetaModel.exists_ofHostThetaAndMarkedUniformisation` (ZERO `ReducedThetaStructure`!)
to produce `ERH.ThetaModel P s` for EVERY totally real field `k`. -/
theorem ERH.ThetaModel.exists_ofIntegralCMHostModel_and_geometricSection
    {P : Parameters k} {s : ℕ}
    (K₀ : IntermediateField ℚ ℂ) [NumberField K₀]
    -- Integral CM host model `M_F` over `Spec (𝓞 K₀)` (replacing `ERH.HostTheta`, `U₀`, `Y₀`, `IsIntegralAt`, `HasSplitUnitAt`)
    (M_F : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K₀))))
    [ModuleObj (𝓞 P.F) M_F.group]
    (exp_F : (InfinitePlace k → ℂ) →+ (Over.mk (complexBase K₀.val.toRingHom) ⟶ M_F.group))
    (hexp_hol : ∀ z : InfinitePlace k → ℂ, HolomorphicAt (fun w ↦ (exp_F w).left) z)
    (hexp_cm : ∀ (c : 𝓞 P.F) (w : InfinitePlace k → ℂ),
      exp_F (fun ρ ↦ P.hostEmb ρ (c : P.F) * w ρ) = c • exp_F w)
    (σ : InfinitePlace k → ℂ) (hσ_ne : ∀ ρ : InfinitePlace k, σ ρ ≠ 0)
    (i₀ : M_F.chart) (V_F : M_F.X.Opens) (hV_F : IsAffineOpen V_F)
    (hV_le : V_F ≤ M_F.line.opens i₀)
    (z_F : InfinitePlace k → Γ(M_F.X, V_F)) (hz_F : IsEtaleChart M_F.group.hom V_F z_F)
    (h0_V_F : LandsIn M_F.origin V_F)
    (B_F : (InfinitePlace k → ℂ) → ℂ) (hB_an : AnalyticAt ℂ B_F 0) (hB_zero : B_F 0 = 1)
    (hB_cubical : ∀ K : ℕ, ∀ᶠ w : InfinitePlace k → ℂ in 𝓝 0,
      B_F (K • w) = B_F w ^ (K ^ 2) *
        ((M_F.frame K (fun _ ↦ i₀, i₀) (CommRingCat.of ℂ) (exp_F 0).left)⁻¹ *
          M_F.frame K (fun _ ↦ i₀, i₀) (CommRingCat.of ℂ) (exp_F w).left))
    (h_tan_F : ∀ ρ ρ' : InfinitePlace k,
      deriv (fun c : ℂ ↦ PointFn.ofSection (z_F ρ) (CommRingCat.of ℂ)
        (exp_F (c • Pi.single ρ' (σ ρ'))).left) 0 ∈ K₀)
    (h_hess_F : ∀ U : MvPowerSeries (InfinitePlace k) ℂ,
      (∀ v : InfinitePlace k → ℂ, alongLine v U =
        taylorAtZero fun c : ℂ ↦ B_F fun ρ ↦ σ ρ * (c * v ρ)) →
      ∀ d : InfinitePlace k →₀ ℕ, d.degree = 2 → coeff d U ∈ K₀)
    -- Host section shifts at good primes & degree-2 `p`-integrality + 1st-order tangent unit det at split primes (NO `hF`!)
    (h_host_shift : ∀ (T : ERH.HostTheta P), T.σ = σ →
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        ¬ p ∣ P.q₁ s → p ≠ P.d → ¬ (p : ℤ) ∣ NumberField.discr k →
        ∃ (b₀ : ℕ) (S : ERH.HostSection P b₀), p.Coprime b₀ ∧ T.HasShiftAt p S) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
        (∀ d : InfinitePlace k →₀ ℕ, d.degree = 2 → ‖ιₚ (coeff d T.U)‖ ≤ 1) ∧
        (∀ ρ ρ' : InfinitePlace k, ‖ιₚ (coeff (Finsupp.single ρ' 1) (T.Y ρ))‖ ≤ 1) ∧
        ‖ιₚ (Matrix.of fun ρ ρ' : InfinitePlace k ↦
          coeff (Finsupp.single ρ' 1) (T.Y ρ)).det‖ = 1))
    -- Stage profile `t` & stage cubical model `M` over `Spec (𝓞 K₀)`
    (t : P.Φ s → ℂ) (ht_ne : ∀ τ : P.Φ s, t τ ≠ 0) (ht_alg : ∀ τ : P.Φ s, IsAlgebraic ℚ (t τ))
    (ht_unit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      SplitsCompletely (P.E s) p → ∀ τ : P.Φ s, ‖ιₚ (t τ)‖ = 1)
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K₀)))}
    (u : Uniformisation ((Over.pullback (complexBase K₀.val.toRingHom)).obj M.group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (C : SignedCharts K₀.val.toRingHom M (P.E s)) (marked : C.expMap = markedExpMap u)
    (s_geom : (ThetaPushforward.lineOver (S := ℂ) M.group M.line).H0 ℂ) (hs_geom : s_geom ≠ 0)
    (par : M.line.picClass.ParallelogramLaw)
    (symm : (M.line.pull (-𝟙 M.group).left).IsIsomorphic M.line)
    -- Principalized stage model: ONLY 1st-order tangent + degree-2 Hessian & 1-copy level (ZERO `ReducedThetaStructure`, ZERO all-order `F₁`!)
    (h_on_principal :
      ∀ (L : IntermediateField ℚ ℂ) [NumberField L] (hKL : K₀ ≤ L)
        (b : Module.Basis Unit (𝓞 L) ((PrincipalThetaModel.lineOver M.group M.line hKL).H0 (𝓞 L)))
        (par' : (PrincipalThetaModel.ofBaseChange M.group M.line hKL M.rigidification M.rigidified
          symm b).line.picClass.ParallelogramLaw)
        (u' : Uniformisation ((Over.pullback (complexBase L.val.toRingHom)).obj
          (PrincipalThetaModel.ofBaseChange M.group M.line hKL M.rigidification M.rigidified
            symm b).group) (InfinitePlace (P.E s) × Unit → ℂ))
        (lat' : u'.lattice = realLattice (P.E s) Unit)
        (div' : HasSignedThetaDivisor (P := P) (n := s)
          (M := (PrincipalThetaModel.ofBaseChange M.group M.line hKL M.rigidification M.rigidified
            symm b).model par') (markedExpMap u')
          (PrincipalThetaModel.ofBaseChange M.group M.line hKL M.rigidification M.rigidified
            symm b).section),
        let D := PrincipalThetaModel.ofBaseChange M.group M.line hKL M.rigidification M.rigidified
          symm b
        let chart' := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := L.val.toRingHom)
          (M := D.model par') u' lat' D.isSection div'
        let a := sectionScalarOfMarkedUniformisation (P := P) D.isSection chart' par'
          (Variety.isGroupBaseChange_counit (complexBase L.val.toRingHom) (A := (D.model par').group))
          u' rfl (fun {_} {_} ↦ D.reduced_ne_zero L.val.toRingHom par' 2)
        (∃ (i_st : (D.model par').chart) (V_st : (D.model par').X.Opens) (_ : IsAffineOpen V_st)
            (_ : V_st ≤ (D.model par').line.opens i_st) (ι_st : Type) (_ : Fintype ι_st) (_ : DecidableEq ι_st)
            (z_st : ι_st → Γ((D.model par').X, V_st)) (_ : IsEtaleChart (D.model par').group.hom V_st z_st)
            (_ : LandsIn (specMap (algebraMap (𝓞 L) L) ≫ (D.model par').origin) V_st),
          (∀ (τ : P.Φ s) (j : ι_st),
            deriv (fun c : ℂ ↦ PointFn.ofSection (z_st j) (CommRingCat.of ℂ)
              (chart'.point (fun y ↦ (t y.1 * σ (P.placeRow s y.1)) *
                (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0 ∈ L) ∧
          (∀ B_norm : MvPowerSeries (P.Φ s) ℂ,
            (∀ v : P.Φ s → ℂ, alongLine v B_norm =
              taylorAtZero (fun c : ℂ ↦
                chart'.basis (fun y ↦ (t y.1 * σ (P.placeRow s y.1)) * (c * v y.1)) i_st /
                  chart'.basis 0 i_st)) →
            ∀ d : P.Φ s →₀ ℕ, d.degree = 2 → coeff d B_norm ∈ L)) ∧
        (∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
            {β : 𝓞 P.F} {p₀ p₁ : ℕ}, p₀.Prime → p₁.Prime → p₀ ≠ p₁ → (p = p₀ ∨ p = p₁) →
            SplitsCompletely (P.E s) p₀ → SplitsCompletely (P.E s) p₁ →
            β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F) →
            Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤ →
            ∀ 𝔪 : Modulus (P.E s),
              𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))) →
            ∀ d : ℕ, 3 * d + 2 ≤ min p₀ p₁ →
            ∀ c_v : ℂ_[p], ‖c_v‖ = 1 →
              let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
              let marks : P.Φ s → ℂ :=
                fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * (t τ * σ (P.placeRow s τ))
              let W₁ := (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)
              (∀ (y₁ : Matrix Unit Unit 𝔪.ResidueRing) (α : P.Φ s →₀ ℕ), α.degree ≤ d →
                ∃ r : valRingCp p,
                  coeff α (rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                    ((a • W₁.jetSeriesPi marks
                        (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
                          (Pi.single y₁ 1) Fock.vacVector)).map ιₚ)) = (c_v / ιₚ D_β) * (r : ℂ_[p])) ∧
              (∀ α : JetModuleCriterion.JetIdx (P.Φ s) d,
                (c_v / ιₚ D_β) • JetModuleCriterion.jetTrunc d (monomial α.1 (1 : ℂ_[p])) ∈
                  Submodule.span (valRingCp p) (Set.range fun y₁ : Matrix Unit Unit 𝔪.ResidueRing ↦
                    JetModuleCriterion.jetTrunc d (rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                      ((a • W₁.jetSeriesPi marks
                          (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
                            (Pi.single y₁ 1) Fock.vacVector)).map ιₚ)))))) :
    ∃ (T : ERH.HostTheta P) (TM : ERH.ThetaModel P s),
      T.σ = σ ∧
      TM.s_upper = (fun τ ↦ t τ * σ (P.placeRow s τ)) ∧
      TM.v = 1 ∧
      K₀ ≤ TM.K ∧
      TM.U.map TM.K.val.toRingHom = T.towerUnit s t ∧
      (∀ τ : P.Φ s, (TM.X τ).map TM.K.val.toRingHom = T.towerCoord s t τ) := by
  obtain ⟨T, U₀, Y₀, hTσ, hU₀, hY₀, -, hT_int_mk, -, hT_split_mk⟩ :=
    ERH.HostTheta.exists_ofIntegralCMModel P K₀ M_F exp_F hexp_hol hexp_cm σ hσ_ne i₀ V_F
      hV_F hV_le z_F hz_F h0_V_F B_F hB_an hB_zero hB_cubical h_tan_F h_hess_F
  obtain ⟨h_sh, h_sp⟩ := h_host_shift T hTσ
  obtain ⟨L, hL_nf, hKL, hprin⟩ :=
    exists_marked_principalModel_of_geometric_section (P := P) (n := s) u lat C marked s_geom hs_geom par symm
  obtain ⟨b, par', u', lat', -, div', -⟩ := hprin L le_rfl
  let D := PrincipalThetaModel.ofBaseChange M.group M.line hKL M.rigidification M.rigidified symm b
  let chart' := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := L.val.toRingHom)
    (M := D.model par') u' lat' D.isSection div'
  obtain ⟨⟨i_st, V_st, hV_st, hV_st_le, ι_st, _, _, z_st, hz_st, h0_st, h_tan_st, h_hess_st⟩, h_lvl⟩ :=
    h_on_principal L hKL b par' u' lat' div'
  have hsec := (sectionScalarOfMarkedUniformisation_spec (P := P) D.isSection chart' par'
    (Variety.isGroupBaseChange_counit (complexBase L.val.toRingHom) (A := (D.model par').group))
    u' rfl (fun {_} {_} ↦ D.reduced_ne_zero L.val.toRingHom par' 2)).2
  have hframe₁ : ∃ F₁ : MvPowerSeries (P.Φ s × Unit) L, F₁.map L.val.toRingHom =
      sectionScalarOfMarkedUniformisation (P := P) D.isSection chart' par'
          (Variety.isGroupBaseChange_counit (complexBase L.val.toRingHom) (A := (D.model par').group))
          u' rfl (fun {_} {_} ↦ D.reduced_ne_zero L.val.toRingHom par' 2) •
        (stdSpace (P.E s) Unit).jetSeriesPi (fun τ ↦ t τ * T.σ (P.placeRow s τ))
          (stdSpace (P.E s) Unit).vacElem := by
    rw [hTσ]
    exact exists_frame_one_of_signedCharts_firstOrderTangent D.isSection chart' hsec
      (fun τ ↦ t τ * σ (P.placeRow s τ)) i_st V_st hV_st hV_st_le z_st hz_st h0_st
      h_tan_st h_hess_st
  let jL : K₀ →+* L := (IntermediateField.inclusion hKL).toRingHom
  have hU₀_L : (U₀.map jL).map L.val.toRingHom = T.U := by rw [MvPowerSeries.map_map]; exact hU₀
  have hY₀_L (ρ : InfinitePlace k) : ((Y₀ ρ).map jL).map L.val.toRingHom = T.Y ρ := by
    rw [MvPowerSeries.map_map]; exact hY₀ ρ
  obtain ⟨TM, -, hMs, hMv, hL_le, hTM_U, hTM_X⟩ :=
    ERH.ThetaModel.exists_ofHostThetaAndMarkedUniformisation T t ht_ne ht_alg L
      (U₀.map jL) hU₀_L (fun ρ ↦ (Y₀ ρ).map jL) hY₀_L ht_unit
      (fun p _ _ hq₁ hd hdisc ↦ by
        obtain ⟨b₀, S_h, hb₀, hshift⟩ := h_sh p hq₁ hd hdisc
        exact hT_int_mk p b₀ S_h hb₀ hshift)
      (fun p _ _ hspl ↦ by
        obtain ⟨hdeg2, hti, htd⟩ := h_sp p hspl
        exact hT_split_mk p (ne_two_of_splitsCompletely P s hspl) hdeg2 hti htd)
      D.isSection chart' par'
      (Variety.isGroupBaseChange_counit (complexBase L.val.toRingHom) (A := (D.model par').group))
      u' rfl (fun q _ _ ↦ D.reduced_ne_zero L.val.toRingHom par' q)
      hframe₁ (by rw [hTσ]; exact h_lvl)
  exact ⟨T, TM, hTσ, by rw [hMs, hTσ], hMv, hKL.trans hL_le, hTM_U, hTM_X⟩

open Filter in
open scoped Topology in
/-- **Unified end-to-end bridge connecting our integral CM host model `M_F` + first-order
tangent/Hessian descent + `ReducedThetaStructure`-free vacuum scalar directly into `carbon-27`'s
`GlobalCMModelToTheta.exists_markedPrincipalCMStage_of_completed_models`:**
produces `ERH.ThetaModel P s` for EVERY totally real field `k` directly from:
* an integral CM host model `M_F` over `Spec (𝓞 K₀)` (with 1st-order tangents, degree-2 Hessian,
  host shifts at good primes, and degree-2 `p`-integrality + 1st-order tangent unit det at split primes),
* a number-field fibre `X / K` of `P.cmVariety s` with completed good local models at all finite places
  and a generic-fibre translated reference line `N_K` (via `GlobalCMModelToTheta`),
* and on the resulting `MarkedPrincipalCMStage`: ONLY 1st-order tangents + degree-2 Hessian + 1-copy level!
Eliminates ALL of: `ERH.HostTheta`, `(U₀, Y₀)`, `IsIntegralAt.{unit,frame,add,smul}`, `hF`,
`OrdinaryFrameChart`, `ReducedThetaStructure`, `PrincipalThetaModel`, `HasSignedThetaDivisor`,
`SignedCharts`, `s_geom`, all-order `F₁`, `frame_two`, `frame_three`, higher-rank `frame_one`,
`hζ`, `htK`, `hJ₀`. -/
theorem ERH.ThetaModel.exists_ofIntegralCMHostModel_and_completed_models
    {P : Parameters k} {s : ℕ}
    (K₀ : IntermediateField ℚ ℂ) [NumberField K₀]
    -- Integral CM host model `M_F` over `Spec (𝓞 K₀)`
    (M_F : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K₀))))
    [ModuleObj (𝓞 P.F) M_F.group]
    (exp_F : (InfinitePlace k → ℂ) →+ (Over.mk (complexBase K₀.val.toRingHom) ⟶ M_F.group))
    (hexp_hol : ∀ z : InfinitePlace k → ℂ, HolomorphicAt (fun w ↦ (exp_F w).left) z)
    (hexp_cm : ∀ (c : 𝓞 P.F) (w : InfinitePlace k → ℂ),
      exp_F (fun ρ ↦ P.hostEmb ρ (c : P.F) * w ρ) = c • exp_F w)
    (σ : InfinitePlace k → ℂ) (hσ_ne : ∀ ρ : InfinitePlace k, σ ρ ≠ 0)
    (i₀ : M_F.chart) (V_F : M_F.X.Opens) (hV_F : IsAffineOpen V_F)
    (hV_le : V_F ≤ M_F.line.opens i₀)
    (z_F : InfinitePlace k → Γ(M_F.X, V_F)) (hz_F : IsEtaleChart M_F.group.hom V_F z_F)
    (h0_V_F : LandsIn M_F.origin V_F)
    (B_F : (InfinitePlace k → ℂ) → ℂ) (hB_an : AnalyticAt ℂ B_F 0) (hB_zero : B_F 0 = 1)
    (hB_cubical : ∀ K : ℕ, ∀ᶠ w : InfinitePlace k → ℂ in 𝓝 0,
      B_F (K • w) = B_F w ^ (K ^ 2) *
        ((M_F.frame K (fun _ ↦ i₀, i₀) (CommRingCat.of ℂ) (exp_F 0).left)⁻¹ *
          M_F.frame K (fun _ ↦ i₀, i₀) (CommRingCat.of ℂ) (exp_F w).left))
    (h_tan_F : ∀ ρ ρ' : InfinitePlace k,
      deriv (fun c : ℂ ↦ PointFn.ofSection (z_F ρ) (CommRingCat.of ℂ)
        (exp_F (c • Pi.single ρ' (σ ρ'))).left) 0 ∈ K₀)
    (h_hess_F : ∀ U : MvPowerSeries (InfinitePlace k) ℂ,
      (∀ v : InfinitePlace k → ℂ, alongLine v U =
        taylorAtZero fun c : ℂ ↦ B_F fun ρ ↦ σ ρ * (c * v ρ)) →
      ∀ d : InfinitePlace k →₀ ℕ, d.degree = 2 → coeff d U ∈ K₀)
    -- Host shifts at good primes & degree-2 `p`-integrality + 1st-order tangent unit det at split primes (NO `hF`!)
    (h_host_shift : ∀ (T : ERH.HostTheta P), T.σ = σ →
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        ¬ p ∣ P.q₁ s → p ≠ P.d → ¬ (p : ℤ) ∣ NumberField.discr k →
        ∃ (b₀ : ℕ) (S : ERH.HostSection P b₀), p.Coprime b₀ ∧ T.HasShiftAt p S) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
        (∀ d : InfinitePlace k →₀ ℕ, d.degree = 2 → ‖ιₚ (coeff d T.U)‖ ≤ 1) ∧
        (∀ ρ ρ' : InfinitePlace k, ‖ιₚ (coeff (Finsupp.single ρ' 1) (T.Y ρ))‖ ≤ 1) ∧
        ‖ιₚ (Matrix.of fun ρ ρ' : InfinitePlace k ↦
          coeff (Finsupp.single ρ' 1) (T.Y ρ)).det‖ = 1))
    -- Stage profile `t`
    (t : P.Φ s → ℂ) (ht_ne : ∀ τ : P.Φ s, t τ ≠ 0) (ht_alg : ∀ τ : P.Φ s, IsAlgebraic ℚ (t τ))
    (ht_unit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      SplitsCompletely (P.E s) p → ∀ τ : P.Φ s, ‖ιₚ (t τ)‖ = 1)
    -- Number-field fibre `X / K` of `P.cmVariety s` with completed good models & generic translated reference line
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (X : Over (Spec (CommRingCat.of K))) [IsAbelianScheme X] [ModuleObj (𝓞 (P.E s)) X]
    {p_bc : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X}
    (hp_bc : IsGroupBaseChange (R := 𝓞 (P.E s)) _ p_bc)
    (good : ∀ v, ModelDescent.HasCompleteGoodModelAt X v)
    (h_ref : ∀ {I : Type} [Fintype I] (L_cm : LineBundle (P.cmVariety s).left I),
      HasPolarizedProjectivePower (E := P.E s) L_cm
        (atGeneric (O := ℂ) (P.cmVarietyUniformisation s).expMap) 2 →
      (L_cm.pull (-𝟙 (P.cmVariety s)).left).IsIsomorphic L_cm →
      ∃ (J₀ : Type) (N_K : LineBundle X.left J₀) (x : ComplexPoint (P.cmVariety s)),
        Pic.CubeLaw (A := P.cmVariety s) (N_K.pull p_bc.left).picClass ∧
        L_cm.picClass = ((N_K.pull p_bc.left).pull (translation x).left).picClass)
    -- Residual stagewise conditions on the glued `MarkedPrincipalCMStage`: ONLY 1st-order tangents + degree-2 Hessian + 1-copy level!
    (h_on_stage : ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (_ : K₀ ≤ F)
      (G : MarkedPrincipalCMStage P s F),
      let D := G.principal
      let par := G.parallelogram
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := F.val.toRingHom)
        (M := D.model par) G.uniformisation G.lattice D.isSection G.divisor
      let a := sectionScalarOfMarkedUniformisation (P := P) D.isSection chart par
        (Variety.isGroupBaseChange_counit (complexBase F.val.toRingHom) (A := (D.model par).group))
        G.uniformisation rfl (fun {_} {_} ↦ D.reduced_ne_zero F.val.toRingHom par 2)
      (∃ (i_st : (D.model par).chart) (V_st : (D.model par).X.Opens) (_ : IsAffineOpen V_st)
          (_ : V_st ≤ (D.model par).line.opens i_st) (ι_st : Type) (_ : Fintype ι_st) (_ : DecidableEq ι_st)
          (z_st : ι_st → Γ((D.model par).X, V_st)) (_ : IsEtaleChart (D.model par).group.hom V_st z_st)
          (_ : LandsIn (specMap (algebraMap (𝓞 F) F) ≫ (D.model par).origin) V_st),
        (∀ (τ : P.Φ s) (j : ι_st),
          deriv (fun c : ℂ ↦ PointFn.ofSection (z_st j) (CommRingCat.of ℂ)
            (chart.point (fun y ↦ (t y.1 * σ (P.placeRow s y.1)) *
              (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0 ∈ F) ∧
        (∀ B_norm : MvPowerSeries (P.Φ s) ℂ,
          (∀ v : P.Φ s → ℂ, alongLine v B_norm =
            taylorAtZero (fun c : ℂ ↦
              chart.basis (fun y ↦ (t y.1 * σ (P.placeRow s y.1)) * (c * v y.1)) i_st /
                chart.basis 0 i_st)) →
          ∀ d : P.Φ s →₀ ℕ, d.degree = 2 → coeff d B_norm ∈ F)) ∧
      (∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
          {β : 𝓞 P.F} {p₀ p₁ : ℕ}, p₀.Prime → p₁.Prime → p₀ ≠ p₁ → (p = p₀ ∨ p = p₁) →
          SplitsCompletely (P.E s) p₀ → SplitsCompletely (P.E s) p₁ →
          β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F) →
          Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤ →
          ∀ 𝔪 : Modulus (P.E s),
            𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))) →
          ∀ d : ℕ, 3 * d + 2 ≤ min p₀ p₁ →
          ∀ c_v : ℂ_[p], ‖c_v‖ = 1 →
            let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
            let marks : P.Φ s → ℂ :=
              fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * (t τ * σ (P.placeRow s τ))
            let W₁ := (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)
            (∀ (y₁ : Matrix Unit Unit 𝔪.ResidueRing) (α : P.Φ s →₀ ℕ), α.degree ≤ d →
              ∃ r : valRingCp p,
                coeff α (rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                  ((a • W₁.jetSeriesPi marks
                      (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
                        (Pi.single y₁ 1) Fock.vacVector)).map ιₚ)) = (c_v / ιₚ D_β) * (r : ℂ_[p])) ∧
            (∀ α : JetModuleCriterion.JetIdx (P.Φ s) d,
              (c_v / ιₚ D_β) • JetModuleCriterion.jetTrunc d (monomial α.1 (1 : ℂ_[p])) ∈
                Submodule.span (valRingCp p) (Set.range fun y₁ : Matrix Unit Unit 𝔪.ResidueRing ↦
                  JetModuleCriterion.jetTrunc d (rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                    ((a • W₁.jetSeriesPi marks
                        (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
                          (Pi.single y₁ 1) Fock.vacVector)).map ιₚ)))))) :
    ∃ (T : ERH.HostTheta P) (TM : ERH.ThetaModel P s),
      T.σ = σ ∧
      TM.s_upper = (fun τ ↦ t τ * σ (P.placeRow s τ)) ∧
      TM.v = 1 ∧
      K₀ ≤ TM.K ∧
      TM.U.map TM.K.val.toRingHom = T.towerUnit s t ∧
      (∀ τ : P.Φ s, (TM.X τ).map TM.K.val.toRingHom = T.towerCoord s t τ) := by
  obtain ⟨T, U₀, Y₀, hTσ, hU₀, hY₀, -, hT_int_mk, -, hT_split_mk⟩ :=
    ERH.HostTheta.exists_ofIntegralCMModel P K₀ M_F exp_F hexp_hol hexp_cm σ hσ_ne i₀ V_F
      hV_F hV_le z_F hz_F h0_V_F B_F hB_an hB_zero hB_cubical h_tan_F h_hess_F
  obtain ⟨h_sh, h_sp⟩ := h_host_shift T hTσ
  obtain ⟨F, _, -, hK₀F, hstage⟩ :=
    exists_markedPrincipalCMStage_of_completed_models P s X hp_bc good h_ref K₀
  obtain ⟨G⟩ := hstage F le_rfl
  let D := G.principal
  let par := G.parallelogram
  let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := F.val.toRingHom)
    (M := D.model par) G.uniformisation G.lattice D.isSection G.divisor
  obtain ⟨⟨i_st, V_st, hV_st, hV_st_le, ι_st, _, _, z_st, hz_st, h0_st, h_tan_st, h_hess_st⟩, h_lvl⟩ :=
    h_on_stage F hK₀F G
  have hsec := (sectionScalarOfMarkedUniformisation_spec (P := P) D.isSection chart par
    (Variety.isGroupBaseChange_counit (complexBase F.val.toRingHom) (A := (D.model par).group))
    G.uniformisation rfl (fun {_} {_} ↦ D.reduced_ne_zero F.val.toRingHom par 2)).2
  have hframe₁ : ∃ F₁ : MvPowerSeries (P.Φ s × Unit) F, F₁.map F.val.toRingHom =
      sectionScalarOfMarkedUniformisation (P := P) D.isSection chart par
          (Variety.isGroupBaseChange_counit (complexBase F.val.toRingHom) (A := (D.model par).group))
          G.uniformisation rfl (fun {_} {_} ↦ D.reduced_ne_zero F.val.toRingHom par 2) •
        (stdSpace (P.E s) Unit).jetSeriesPi (fun τ ↦ t τ * T.σ (P.placeRow s τ))
          (stdSpace (P.E s) Unit).vacElem := by
    rw [hTσ]
    exact exists_frame_one_of_signedCharts_firstOrderTangent D.isSection chart hsec
      (fun τ ↦ t τ * σ (P.placeRow s τ)) i_st V_st hV_st hV_st_le z_st hz_st h0_st
      h_tan_st h_hess_st
  let jF : K₀ →+* F := (IntermediateField.inclusion hK₀F).toRingHom
  have hU₀_F : (U₀.map jF).map F.val.toRingHom = T.U := by rw [MvPowerSeries.map_map]; exact hU₀
  have hY₀_F (ρ : InfinitePlace k) : ((Y₀ ρ).map jF).map F.val.toRingHom = T.Y ρ := by
    rw [MvPowerSeries.map_map]; exact hY₀ ρ
  obtain ⟨TM, -, hMs, hMv, hF_le, hTM_U, hTM_X⟩ :=
    ERH.ThetaModel.exists_ofHostThetaAndMarkedUniformisation T t ht_ne ht_alg F
      (U₀.map jF) hU₀_F (fun ρ ↦ (Y₀ ρ).map jF) hY₀_F ht_unit
      (fun p _ _ hq₁ hd hdisc ↦ by
        obtain ⟨b₀, S_h, hb₀, hshift⟩ := h_sh p hq₁ hd hdisc
        exact hT_int_mk p b₀ S_h hb₀ hshift)
      (fun p _ _ hspl ↦ by
        obtain ⟨hdeg2, hti, htd⟩ := h_sp p hspl
        exact hT_split_mk p (ne_two_of_splitsCompletely P s hspl) hdeg2 hti htd)
      D.isSection chart par
      (Variety.isGroupBaseChange_counit (complexBase F.val.toRingHom) (A := (D.model par).group))
      G.uniformisation rfl (fun q _ _ ↦ D.reduced_ne_zero F.val.toRingHom par q)
      hframe₁ (by rw [hTσ]; exact h_lvl)
  exact ⟨T, TM, hTσ, by rw [hMs, hTσ], hMv, hK₀F.trans hF_le, hTM_U, hTM_X⟩

open Filter Limits in
open scoped Topology in
/-- **Zero-`HasShiftAt`, zero-`ERH.HostTheta`, zero-`hF`, zero-`ReducedThetaStructure` end-to-end
bridge from integral CM host model + integral base-changed host sections + completed local stage
models:**
replaces `T.HasShiftAt p S` in `exists_ofIntegralCMHostModel_and_completed_models` directly with
integral base-changed sections `s_L` on `M_F` over `Spec (𝓞 L)` (`K₀ ≤ L`), discharging BOTH
`T.HasShiftAt p S` and all four geometric clauses of `T.IsIntegralAt p` internally on `M_F`. -/
theorem ERH.ThetaModel.exists_ofIntegralCMHostModel_sections_and_completed_models
    {P : Parameters k} {s : ℕ}
    (K₀ : IntermediateField ℚ ℂ) [NumberField K₀]
    (M_F : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K₀))))
    [ModuleObj (𝓞 P.F) M_F.group]
    (exp_F : (InfinitePlace k → ℂ) →+ (Over.mk (complexBase K₀.val.toRingHom) ⟶ M_F.group))
    (hexp_hol : ∀ z : InfinitePlace k → ℂ, HolomorphicAt (fun w ↦ (exp_F w).left) z)
    (hexp_cm : ∀ (c : 𝓞 P.F) (w : InfinitePlace k → ℂ),
      exp_F (fun ρ ↦ P.hostEmb ρ (c : P.F) * w ρ) = c • exp_F w)
    (σ : InfinitePlace k → ℂ) (hσ_ne : ∀ ρ : InfinitePlace k, σ ρ ≠ 0)
    (i₀ : M_F.chart) (V_F : M_F.X.Opens) (hV_F : IsAffineOpen V_F)
    (hV_le : V_F ≤ M_F.line.opens i₀)
    (z_F : InfinitePlace k → Γ(M_F.X, V_F)) (hz_F : IsEtaleChart M_F.group.hom V_F z_F)
    (h0_V_F : LandsIn M_F.origin V_F)
    (B_F : (InfinitePlace k → ℂ) → ℂ) (hB_an : AnalyticAt ℂ B_F 0) (hB_zero : B_F 0 = 1)
    (hB_cubical : ∀ K : ℕ, ∀ᶠ w : InfinitePlace k → ℂ in 𝓝 0,
      B_F (K • w) = B_F w ^ (K ^ 2) *
        ((M_F.frame K (fun _ ↦ i₀, i₀) (CommRingCat.of ℂ) (exp_F 0).left)⁻¹ *
          M_F.frame K (fun _ ↦ i₀, i₀) (CommRingCat.of ℂ) (exp_F w).left))
    (h_tan_F : ∀ ρ ρ' : InfinitePlace k,
      deriv (fun c : ℂ ↦ PointFn.ofSection (z_F ρ) (CommRingCat.of ℂ)
        (exp_F (c • Pi.single ρ' (σ ρ'))).left) 0 ∈ K₀)
    (h_hess_F : ∀ U : MvPowerSeries (InfinitePlace k) ℂ,
      (∀ v : InfinitePlace k → ℂ, alongLine v U =
        taylorAtZero fun c : ℂ ↦ B_F fun ρ ↦ σ ρ * (c * v ρ)) →
      ∀ d : InfinitePlace k →₀ ℕ, d.degree = 2 → coeff d U ∈ K₀)
    -- Integral base-changed host sections on `M_F` at good primes (NO `HasShiftAt`!)
    (h_host_sec : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ¬ p ∣ P.q₁ s → p ≠ P.d → ¬ (p : ℤ) ∣ NumberField.discr k →
      ∃ (b₀ : ℕ) (S : ERH.HostSection P b₀), p.Coprime b₀ ∧
        ∀ (δ : 𝓞 P.F) (N : ℕ), δ * star δ = (N : 𝓞 P.F) → p.Coprime N →
          ∀ y : P.F, (∃ c : 𝓞 P.F, (c : P.F) = (δ : P.F) * y) →
          ∃ (L : IntermediateField ℚ ℂ) (hKL : K₀ ≤ L)
            (s_L : PointFn (pullback M_F.group.hom (specMap (ringOfIntegersIncl hKL)))),
            s_L.IsRegularOn
              (pullback.fst M_F.group.hom (specMap (ringOfIntegersIncl hKL)) ⁻¹ᵁ V_F) ∧
            ∀ᶠ w : InfinitePlace k → ℂ in 𝓝 0,
              (fockForm (InfinitePlace k)).thetaShift (P.hostImage y) S.Θ
                  (fun ρ ↦ P.hostEmb ρ ((star δ : 𝓞 P.F) : P.F) * w ρ) =
                B_F w ^ N * s_L (CommRingCat.of ℂ)
                  (pullback.lift (exp_F w).left (complexBase L.val.toRingHom)
                    ((Over.w (exp_F w)).trans (complexBase_eq_comp_ringOfIntegersIncl hKL))))
    -- Degree-2 `p`-integrality + 1st-order tangent unit det at split primes (NO `hF`!)
    (h_host_split : ∀ (T : ERH.HostTheta P), T.σ = σ →
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
        (∀ d : InfinitePlace k →₀ ℕ, d.degree = 2 → ‖ιₚ (coeff d T.U)‖ ≤ 1) ∧
        (∀ ρ ρ' : InfinitePlace k, ‖ιₚ (coeff (Finsupp.single ρ' 1) (T.Y ρ))‖ ≤ 1) ∧
        ‖ιₚ (Matrix.of fun ρ ρ' : InfinitePlace k ↦
          coeff (Finsupp.single ρ' 1) (T.Y ρ)).det‖ = 1)
    -- Stage profile `t`
    (t : P.Φ s → ℂ) (ht_ne : ∀ τ : P.Φ s, t τ ≠ 0) (ht_alg : ∀ τ : P.Φ s, IsAlgebraic ℚ (t τ))
    (ht_unit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      SplitsCompletely (P.E s) p → ∀ τ : P.Φ s, ‖ιₚ (t τ)‖ = 1)
    -- Number-field fibre `X / K` of `P.cmVariety s` with completed good models & generic translated reference line
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (X : Over (Spec (CommRingCat.of K))) [IsAbelianScheme X] [ModuleObj (𝓞 (P.E s)) X]
    {p_bc : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X}
    (hp_bc : IsGroupBaseChange (R := 𝓞 (P.E s)) _ p_bc)
    (good : ∀ v, ModelDescent.HasCompleteGoodModelAt X v)
    (h_ref : ∀ {I : Type} [Fintype I] (L_cm : LineBundle (P.cmVariety s).left I),
      HasPolarizedProjectivePower (E := P.E s) L_cm
        (atGeneric (O := ℂ) (P.cmVarietyUniformisation s).expMap) 2 →
      (L_cm.pull (-𝟙 (P.cmVariety s)).left).IsIsomorphic L_cm →
      ∃ (J₀ : Type) (N_K : LineBundle X.left J₀) (x : ComplexPoint (P.cmVariety s)),
        Pic.CubeLaw (A := P.cmVariety s) (N_K.pull p_bc.left).picClass ∧
        L_cm.picClass = ((N_K.pull p_bc.left).pull (translation x).left).picClass)
    -- Residual stagewise conditions on the glued `MarkedPrincipalCMStage`: ONLY 1st-order tangents + degree-2 Hessian + 1-copy level!
    (h_on_stage : ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (_ : K₀ ≤ F)
      (G : MarkedPrincipalCMStage P s F),
      let D := G.principal
      let par := G.parallelogram
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := F.val.toRingHom)
        (M := D.model par) G.uniformisation G.lattice D.isSection G.divisor
      let a := sectionScalarOfMarkedUniformisation (P := P) D.isSection chart par
        (Variety.isGroupBaseChange_counit (complexBase F.val.toRingHom) (A := (D.model par).group))
        G.uniformisation rfl (fun {_} {_} ↦ D.reduced_ne_zero F.val.toRingHom par 2)
      (∃ (i_st : (D.model par).chart) (V_st : (D.model par).X.Opens) (_ : IsAffineOpen V_st)
          (_ : V_st ≤ (D.model par).line.opens i_st) (ι_st : Type) (_ : Fintype ι_st) (_ : DecidableEq ι_st)
          (z_st : ι_st → Γ((D.model par).X, V_st)) (_ : IsEtaleChart (D.model par).group.hom V_st z_st)
          (_ : LandsIn (specMap (algebraMap (𝓞 F) F) ≫ (D.model par).origin) V_st),
        (∀ (τ : P.Φ s) (j : ι_st),
          deriv (fun c : ℂ ↦ PointFn.ofSection (z_st j) (CommRingCat.of ℂ)
            (chart.point (fun y ↦ (t y.1 * σ (P.placeRow s y.1)) *
              (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0 ∈ F) ∧
        (∀ B_norm : MvPowerSeries (P.Φ s) ℂ,
          (∀ v : P.Φ s → ℂ, alongLine v B_norm =
            taylorAtZero (fun c : ℂ ↦
              chart.basis (fun y ↦ (t y.1 * σ (P.placeRow s y.1)) * (c * v y.1)) i_st /
                chart.basis 0 i_st)) →
          ∀ d : P.Φ s →₀ ℕ, d.degree = 2 → coeff d B_norm ∈ F)) ∧
      (∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
          {β : 𝓞 P.F} {p₀ p₁ : ℕ}, p₀.Prime → p₁.Prime → p₀ ≠ p₁ → (p = p₀ ∨ p = p₁) →
          SplitsCompletely (P.E s) p₀ → SplitsCompletely (P.E s) p₁ →
          β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F) →
          Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤ →
          ∀ 𝔪 : Modulus (P.E s),
            𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))) →
          ∀ d : ℕ, 3 * d + 2 ≤ min p₀ p₁ →
          ∀ c_v : ℂ_[p], ‖c_v‖ = 1 →
            let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
            let marks : P.Φ s → ℂ :=
              fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * (t τ * σ (P.placeRow s τ))
            let W₁ := (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)
            (∀ (y₁ : Matrix Unit Unit 𝔪.ResidueRing) (α : P.Φ s →₀ ℕ), α.degree ≤ d →
              ∃ r : valRingCp p,
                coeff α (rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                  ((a • W₁.jetSeriesPi marks
                      (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
                        (Pi.single y₁ 1) Fock.vacVector)).map ιₚ)) = (c_v / ιₚ D_β) * (r : ℂ_[p])) ∧
            (∀ α : JetModuleCriterion.JetIdx (P.Φ s) d,
              (c_v / ιₚ D_β) • JetModuleCriterion.jetTrunc d (monomial α.1 (1 : ℂ_[p])) ∈
                Submodule.span (valRingCp p) (Set.range fun y₁ : Matrix Unit Unit 𝔪.ResidueRing ↦
                  JetModuleCriterion.jetTrunc d (rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                    ((a • W₁.jetSeriesPi marks
                        (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
                          (Pi.single y₁ 1) Fock.vacVector)).map ιₚ)))))) :
    ∃ (T : ERH.HostTheta P) (TM : ERH.ThetaModel P s),
      T.σ = σ ∧
      TM.s_upper = (fun τ ↦ t τ * σ (P.placeRow s τ)) ∧
      TM.v = 1 ∧
      K₀ ≤ TM.K ∧
      TM.U.map TM.K.val.toRingHom = T.towerUnit s t ∧
      (∀ τ : P.Φ s, (TM.X τ).map TM.K.val.toRingHom = T.towerCoord s t τ) := by
  obtain ⟨T, U₀, Y₀, hTσ, hU₀, hY₀, -, -, hT_int_sec, hT_split_mk⟩ :=
    ERH.HostTheta.exists_ofIntegralCMModel P K₀ M_F exp_F hexp_hol hexp_cm σ hσ_ne i₀ V_F
      hV_F hV_le z_F hz_F h0_V_F B_F hB_an hB_zero hB_cubical h_tan_F h_hess_F
  have h_sp := h_host_split T hTσ
  obtain ⟨F, _, -, hK₀F, hstage⟩ :=
    exists_markedPrincipalCMStage_of_completed_models P s X hp_bc good h_ref K₀
  obtain ⟨G⟩ := hstage F le_rfl
  let D := G.principal
  let par := G.parallelogram
  let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := F.val.toRingHom)
    (M := D.model par) G.uniformisation G.lattice D.isSection G.divisor
  obtain ⟨⟨i_st, V_st, hV_st, hV_st_le, ι_st, _, _, z_st, hz_st, h0_st, h_tan_st, h_hess_st⟩, h_lvl⟩ :=
    h_on_stage F hK₀F G
  have hsec := (sectionScalarOfMarkedUniformisation_spec (P := P) D.isSection chart par
    (Variety.isGroupBaseChange_counit (complexBase F.val.toRingHom) (A := (D.model par).group))
    G.uniformisation rfl (fun {_} {_} ↦ D.reduced_ne_zero F.val.toRingHom par 2)).2
  have hframe₁ : ∃ F₁ : MvPowerSeries (P.Φ s × Unit) F, F₁.map F.val.toRingHom =
      sectionScalarOfMarkedUniformisation (P := P) D.isSection chart par
          (Variety.isGroupBaseChange_counit (complexBase F.val.toRingHom) (A := (D.model par).group))
          G.uniformisation rfl (fun {_} {_} ↦ D.reduced_ne_zero F.val.toRingHom par 2) •
        (stdSpace (P.E s) Unit).jetSeriesPi (fun τ ↦ t τ * T.σ (P.placeRow s τ))
          (stdSpace (P.E s) Unit).vacElem := by
    rw [hTσ]
    exact exists_frame_one_of_signedCharts_firstOrderTangent D.isSection chart hsec
      (fun τ ↦ t τ * σ (P.placeRow s τ)) i_st V_st hV_st hV_st_le z_st hz_st h0_st
      h_tan_st h_hess_st
  let jF : K₀ →+* F := (IntermediateField.inclusion hK₀F).toRingHom
  have hU₀_F : (U₀.map jF).map F.val.toRingHom = T.U := by rw [MvPowerSeries.map_map]; exact hU₀
  have hY₀_F (ρ : InfinitePlace k) : ((Y₀ ρ).map jF).map F.val.toRingHom = T.Y ρ := by
    rw [MvPowerSeries.map_map]; exact hY₀ ρ
  obtain ⟨TM, -, hMs, hMv, hF_le, hTM_U, hTM_X⟩ :=
    ERH.ThetaModel.exists_ofHostThetaAndMarkedUniformisation T t ht_ne ht_alg F
      (U₀.map jF) hU₀_F (fun ρ ↦ (Y₀ ρ).map jF) hY₀_F ht_unit
      (fun p _ _ hq₁ hd hdisc ↦ by
        obtain ⟨b₀, S_h, hb₀, hsec_p⟩ := h_host_sec p hq₁ hd hdisc
        exact hT_int_sec p b₀ S_h hb₀ hsec_p)
      (fun p _ _ hspl ↦ by
        obtain ⟨hdeg2, hti, htd⟩ := h_sp p hspl
        exact hT_split_mk p (ne_two_of_splitsCompletely P s hspl) hdeg2 hti htd)
      D.isSection chart par
      (Variety.isGroupBaseChange_counit (complexBase F.val.toRingHom) (A := (D.model par).group))
      G.uniformisation rfl (fun q _ _ ↦ D.reduced_ne_zero F.val.toRingHom par q)
      hframe₁ (by rw [hTσ]; exact h_lvl)
  exact ⟨T, TM, hTσ, by rw [hMs, hTσ], hMv, hK₀F.trans hF_le, hTM_U, hTM_X⟩

end ReducedThetaFreeBridges

end HostThetaGeneralCM


