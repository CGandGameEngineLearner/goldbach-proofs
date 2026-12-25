import Mathlib
import Conjectures.CenterManuscripts.NodeFixedSectionProjection.Conductor

noncomputable section

namespace Conjectures.CenterManuscripts.NodeAlg

open MvPolynomial IntermediateField Module Curve WithZero

private lemma aeval_rat_to_K (r : MvPolynomial (Fin 2) ℤ) (x y : ℚ) :
    algebraMap ℚ K (aeval ![x, y] r) = aeval ![algebraMap ℚ K x, algebraMap ℚ K y] r := by
  induction r using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp]; fin_cases i <;> simp

private lemma eval_map_rat_eq_map (r : MvPolynomial (Fin 2) ℚ) (x y : ℚ) :
    eval ![algebraMap ℚ K x, algebraMap ℚ K y] (MvPolynomial.map (algebraMap ℚ K) r) =
      algebraMap ℚ K (aeval ![x, y] r) := by
  induction r using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    rw [map_add, eval_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, eval_mul, map_mul, map_mul, map_X, eval_X, aeval_X, hp]; fin_cases i <;> simp

private lemma eval_polyK_eq_ev (l : Input) (u : K × K) :
    eval ![u.1, u.2] (polyK l) = ev l u := by
  change aeval ![u.1, u.2] (polyK l) = aeval ![u.1, u.2] (poly l)
  rw [polyK, aeval_def, eval₂_map, aeval_def]; congr 1

private lemma ev_rat_eq_eval_polyK (l : Input) (u : ℚ × ℚ) :
    algebraMap ℚ K (aeval ![u.1, u.2] (poly l)) = eval ![algebraMap ℚ K u.1, algebraMap ℚ K u.2] (polyK l) := by
  rw [eval_polyK_eq_ev l (algebraMap ℚ K u.1, algebraMap ℚ K u.2)]; exact aeval_rat_to_K (poly l) u.1 u.2

private lemma pair_mem_fibre {K E_K : Type} [Field K] [Field E_K] [Algebra K E_K]
    [IsFunctionField K E_K] {P : Place K E_K} {a b : E_K} {u v : K}
    (ha : P ∈ fibre K a u) (hb : P ∈ fibre K b v) :
    ∀ i : Fin 2, P ∈ fibre K (![a, b] i) (![u, v] i) := by
  intro i; fin_cases i
  · exact ha
  · exact hb

private lemma pderiv_map_int (i : Fin 2) (p : MvPolynomial (Fin 2) ℤ) :
    pderiv i (MvPolynomial.map (Int.castRingHom K) p) =
      MvPolynomial.map (Int.castRingHom K) (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hp, pderiv_X, map_X]
    by_cases hki : k = i <;> simp [hki, pderiv_X]

private lemma pderiv_zero_ne_zero_of_deg {l : Input} (habs : absq l)
    (hd : 2 ≤ (poly l).totalDegree) : pderiv 0 (polyK l) ≠ 0 := by
  have hd0 := degreeOf_zero_ne_zero_of_absq_deg habs hd
  obtain ⟨m, hm, hm0⟩ : ∃ m ∈ (polyK l).support, m 0 ≠ 0 := by
    by_contra! hh
    exact hd0 (Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_eq_sup 0 (polyK l)).le.trans
      (Finset.sup_le fun m hm => by simp [hh m hm])))
  intro h0
  let m' : Fin 2 →₀ ℕ := m - Finsupp.single (0 : Fin 2) 1
  have hc := congrArg (fun p : MvPolynomial (Fin 2) K => p.coeff m') h0
  have hzero : ((0 : MvPolynomial (Fin 2) K).coeff m') = 0 := by simp
  rw [coeff_pderiv, hzero] at hc
  have hadd : m' + Finsupp.single (0 : Fin 2) 1 = m := by
    ext i; fin_cases i
    · simp [m']; omega
    · simp [m']
  rw [hadd] at hc
  have hne_c : m' 0 + 1 ≠ 0 := by omega
  have hne_k : ((m' 0 : K) + 1) ≠ 0 := by exact_mod_cast hne_c
  exact (mul_eq_zero.mp hc).elim (MvPolynomial.mem_support_iff.mp hm) hne_k

private lemma singSet_finite_and_places {l : Input} (habs : absq l)
    (hd : 2 ≤ (poly l).totalDegree)
    {E_K : Type} [Field E_K] [Algebra K E_K] [IsFunctionField K E_K]
    {x₀ x₁ : E_K} (hm : IsPlaneModel (polyK l) x₀ x₁) :
    ∃ S : Finset (Place K E_K),
      (∀ u ∈ singSet l, ∃ P ∈ S, P ∈ fibre K x₀ u.1 ∧ P ∈ fibre K x₁ u.2) ∧
      (∀ P ∈ S, P.1 x₀ ≤ 1 ∧ P.1 x₁ ≤ 1 ∧ (P.value x₀, P.value x₁) ∈ singSet l) := by
  classical
  have hpd_ne : pderiv 0 (polyK l) ≠ 0 := pderiv_zero_ne_zero_of_deg habs hd
  have hndvd : ¬ polyK l ∣ pderiv 0 (polyK l) := by
    intro ⟨q, hq⟩
    have hq0 : q ≠ 0 := fun hz => hpd_ne (by rw [hq, hz, mul_zero])
    have hd0 : (polyK l).degreeOf 0 ≠ 0 := degreeOf_zero_ne_zero_of_absq_deg habs hd
    have hle : (pderiv 0 (polyK l)).degreeOf 0 < (polyK l).degreeOf 0 := by
      have hsup : (pderiv 0 (polyK l)).degreeOf 0 ≤ (polyK l).degreeOf 0 - 1 := by
        rw [MvPolynomial.degreeOf_eq_sup]
        refine Finset.sup_le fun m hm' => ?_
        have hcm : (polyK l).coeff (m + Finsupp.single 0 1) ≠ 0 := fun hz => by
          have := MvPolynomial.mem_support_iff.mp hm'
          rw [coeff_pderiv, hz, zero_mul] at this; exact this rfl
        have hle' := le_degreeOf_of_mem_support 0 (MvPolynomial.mem_support_iff.mpr hcm)
        simp at hle'; omega
      omega
    have heq := congrArg (MvPolynomial.degreeOf 0) hq
    rw [degreeOf_mul_eq habs.ne_zero hq0] at heq; omega
  let z : E_K := aeval ![x₀, x₁] (pderiv 0 (polyK l))
  have hz_ne : z ≠ 0 := fun hz =>
    hndvd ((hm.toIsIrreducibleEquation.aeval_eq_zero_iff_dvd _).mp hz)
  refine ⟨(poles K z⁻¹).support.filter (fun P =>
    P.1 x₀ ≤ 1 ∧ P.1 x₁ ≤ 1 ∧ (P.value x₀, P.value x₁) ∈ singSet l), ?_, ?_⟩
  · intro u hu
    have hu0 : eval ![u.1, u.2] (polyK l) = 0 := by
      change aeval ![u.1, u.2] (polyK l) = 0
      rw [aeval_polyK_eq_aeval_poly]; exact hu.1
    obtain ⟨P, hP⟩ := hm.toIsIrreducibleEquation.exists_mem_fibre hu0
    have hP0 : P ∈ fibre K x₀ u.1 := by simpa using hP 0
    have hP1 : P ∈ fibre K x₁ u.2 := by simpa using hP 1
    have hzu : eval ![u.1, u.2] (pderiv 0 (polyK l)) = 0 := by
      dsimp only [polyK]
      rw [pderiv_map_int, eval_map]; exact hu.2 0
    have hzP : P.1 z < 1 := (P.valuation_lt_one_iff_of_mem_fibre (P.aeval_mem_fibre hP _)).mpr hzu
    have hinv_neg : P.ord z⁻¹ < 0 := by
      have hzP' : P.1 z < WithZero.exp 0 := hzP
      rw [← WithZero.exp_log ((map_ne_zero P.1).mpr hz_ne), exp_lt_exp] at hzP'
      change P.1.ord z⁻¹ < 0; rw [P.1.ord_inv]; change -(-(P.1 z).log) < 0; omega
    exact ⟨P, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by rw [poles_apply]; omega),
      fibre.valuation_le_one hP0, fibre.valuation_le_one hP1,
      by rwa [fibre.value_eq hP0, fibre.value_eq hP1]⟩, hP0, hP1⟩
  · intro P hP; exact (Finset.mem_filter.mp hP).2

private lemma represent_triple_rat (p₀ p₁ p₂ : MvPolynomial (Fin 2) ℚ) :
    ∃ (p : RatMap) (c : ℚ), c ≠ 0 ∧
      p₀ = C c * polyQ p.1 ∧ p₁ = C c * polyQ p.2.1 ∧ p₂ = C c * polyQ p.2.2 := by
  let S := p₀.support ∪ p₁.support ∪ p₂.support
  let D : ℕ := ∏ m ∈ S, (p₀.coeff m).den * (p₁.coeff m).den * (p₂.coeff m).den
  have hDpos : 0 < D := Finset.prod_pos fun m _ =>
    Nat.mul_pos (Nat.mul_pos (p₀.coeff m).pos (p₁.coeff m).pos) (p₂.coeff m).pos
  have hDne : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
  have hclear (f : MvPolynomial (Fin 2) ℚ) (hf : f.support ⊆ S)
      (hd : ∀ m ∈ S, (f.coeff m).den ∣ D) : ∃ l : Input, f = C (D : ℚ)⁻¹ * polyQ l := by
    let q : MvPolynomial (Fin 2) ℤ := ∑ m ∈ f.support, monomial m (((D : ℚ) * f.coeff m).num)
    have hq : MvPolynomial.map (Int.castRingHom ℚ) q = C (D : ℚ) * f := by
      apply MvPolynomial.ext; intro m
      rw [coeff_map, coeff_C_mul]; simp only [q, coeff_sum, coeff_monomial]
      by_cases hm : m ∈ f.support
      · rw [Finset.sum_eq_single m (fun b _ hbm => ite_eq_right hbm) (fun h => (h hm).elim),
          ite_eq_left rfl]
        obtain ⟨k, hk⟩ := hd m (hf hm)
        have hrat : (D : ℚ) * f.coeff m = ((k : ℤ) * (f.coeff m).num : ℤ) := by
          rw [hk, Nat.cast_mul, mul_assoc, mul_comm (k : ℚ), ← mul_assoc,
            mul_comm ((f.coeff m).den : ℚ), Rat.mul_den_eq_num]; push_cast; ring
        rw [hrat, Rat.num_intCast]; simp
      · rw [Finset.sum_eq_zero (fun b hb => ite_eq_right (fun h => hm (by rw [← h]; exact hb))),
          notMem_support_iff.mp hm, mul_zero, map_zero]
    obtain ⟨l, hl⟩ := represent_poly_int q
    exact ⟨l, by rw [polyQ, hl, hq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hDne, map_one, one_mul]⟩
  obtain ⟨l₀, hl₀⟩ := hclear p₀ (Finset.subset_union_left.trans Finset.subset_union_left)
    fun m hm => dvd_trans (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) (Finset.dvd_prod_of_mem _ hm)
  obtain ⟨l₁, hl₁⟩ := hclear p₁ (Finset.subset_union_right.trans Finset.subset_union_left)
    fun m hm => dvd_trans (dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _)) (Finset.dvd_prod_of_mem _ hm)
  obtain ⟨l₂, hl₂⟩ := hclear p₂ Finset.subset_union_right
    fun m hm => dvd_trans (dvd_mul_left _ _) (Finset.dvd_prod_of_mem _ hm)
  exact ⟨(l₀, l₁, l₂), (D : ℚ)⁻¹, inv_ne_zero hDne, hl₀, hl₁, hl₂⟩

/-- Given a birational equivalence between plane curves `l` and `w` defined over `ℚ`
whose poles on `l` are exactly `H_∞(l) + D_B` (with simple poles on `B`) and whose inverse
is regular on the affine part of `w`, construct explicit rational maps `p, q : RatMap`
witnessing `iso l w p q`, and `balanced l w p q B` whenever neither curve has a rational node. -/
lemma conductor_iso_balanced {l w : Input} {B : List (ℚ × ℚ)}
    (hl_abs : absq l) (hw_abs : absq w)
    (hl_d : 2 ≤ (poly l).totalDegree) (hw_d : 2 ≤ (poly w).totalDegree)
    (hB_mem : ∀ u ∈ B, u ∈ Z l)
    {F₀ : Type} [Field F₀] [Algebra ℚ F₀] [IsFunctionField ℚ F₀] [IsIntegrallyClosedIn ℚ F₀]
    {x₀ x₁ s₁ s₂ : F₀}
    (hm₀_l : IsPlaneModel (polyQ l) x₀ x₁)
    (hm₀_w : IsPlaneModel (polyQ w) s₁ s₂)
    {E_K : Type} [Field E_K] [Algebra K E_K] [Algebra F₀ E_K] [IsFunctionField K E_K]
    (hExtK : IsConstantExtension ℚ F₀ K E_K)
    (hmK_l : IsPlaneModel (polyK l) (algebraMap F₀ E_K x₀) (algebraMap F₀ E_K x₁))
    (hmK_w : IsPlaneModel (polyK w) (algebraMap F₀ E_K s₁) (algebraMap F₀ E_K s₂))
    (hpoles_iff : ∀ P : Place K E_K,
      P.1 (algebraMap F₀ E_K x₀) ≤ 1 → P.1 (algebraMap F₀ E_K x₁) ≤ 1 →
      ((P.1 (algebraMap F₀ E_K s₁) ≤ 1 ∧ P.1 (algebraMap F₀ E_K s₂) ≤ 1) ↔
        ¬ ∃ u ∈ B, P ∈ fibre K (algebraMap F₀ E_K x₀) (algebraMap ℚ K u.1) ∧
          P ∈ fibre K (algebraMap F₀ E_K x₁) (algebraMap ℚ K u.2)))
    (hpoles_B : ∀ u ∈ B, ∀ P : Place K E_K,
      P ∈ fibre K (algebraMap F₀ E_K x₀) (algebraMap ℚ K u.1) ∧
      P ∈ fibre K (algebraMap F₀ E_K x₁) (algebraMap ℚ K u.2) →
      ¬ (P.1 (algebraMap F₀ E_K s₁) ≤ 1 ∧ P.1 (algebraMap F₀ E_K s₂) ≤ 1) ∧
      -1 ≤ P.ord (algebraMap F₀ E_K s₁) ∧ -1 ≤ P.ord (algebraMap F₀ E_K s₂))
    (hpoles_inv : ∀ P : Place K E_K,
      P.1 (algebraMap F₀ E_K s₁) ≤ 1 → P.1 (algebraMap F₀ E_K s₂) ≤ 1 →
      P.1 (algebraMap F₀ E_K x₀) ≤ 1 ∧ P.1 (algebraMap F₀ E_K x₁) ≤ 1) :
    ∃ p q : RatMap, iso l w p q ∧
      ((∀ u, ¬ bad l u) → (∀ u, ¬ bad w u) → balanced l w p q B) := by
  classical
  let j := algebraMap F₀ E_K
  let jx₀ := j x₀; let jx₁ := j x₁; let js₁ := j s₁; let js₂ := j s₂
  letI : Algebra ℚ E_K := ((algebraMap K E_K).comp (algebraMap ℚ K)).toAlgebra
  haveI : IsScalarTower ℚ F₀ E_K :=
    IsScalarTower.of_algebraMap_eq fun q => (hExtK.commutes q).symm
  obtain ⟨Sl, hSl_cov, hSl_mem⟩ := singSet_finite_and_places hl_abs hl_d hmK_l
  obtain ⟨Sw, hSw_cov, hSw_mem⟩ := singSet_finite_and_places hw_abs hw_d hmK_w
  let B_K : Finset (K × K) :=
    (B.map fun u => (algebraMap ℚ K u.1, algebraMap ℚ K u.2)).toFinset
  let E_l : Finset (K × K) :=
    B_K ∪ (Sl.filter fun P => P.1 jx₀ ≤ 1 ∧ P.1 jx₁ ≤ 1).image (fun P => (P.value jx₀, P.value jx₁)) ∪
      (Sw.filter fun P => P.1 jx₀ ≤ 1 ∧ P.1 jx₁ ≤ 1).image (fun P => (P.value jx₀, P.value jx₁))
  let E_w : Finset (K × K) :=
    (Sw.filter fun P => P.1 js₁ ≤ 1 ∧ P.1 js₂ ≤ 1).image (fun P => (P.value js₁, P.value js₂)) ∪
      (Sl.filter fun P => P.1 js₁ ≤ 1 ∧ P.1 js₂ ≤ 1).image (fun P => (P.value js₁, P.value js₂))
  have hSl_sub : ∀ v ∈ singSet l, v ∈ E_l := by
    intro v hv; obtain ⟨P, hP, hP0, hP1⟩ := hSl_cov v hv
    refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
    exact Finset.mem_image.mpr ⟨P, Finset.mem_filter.mpr ⟨hP, fibre.valuation_le_one hP0,
      fibre.valuation_le_one hP1⟩, Prod.ext (fibre.value_eq hP0) (fibre.value_eq hP1)⟩
  have hSw_sub : ∀ v ∈ singSet w, v ∈ E_w := by
    intro v hv; obtain ⟨P, hP, hP0, hP1⟩ := hSw_cov v hv
    refine Finset.mem_union_left _ ?_
    exact Finset.mem_image.mpr ⟨P, Finset.mem_filter.mpr ⟨hP, fibre.valuation_le_one hP0,
      fibre.valuation_le_one hP1⟩, Prod.ext (fibre.value_eq hP0) (fibre.value_eq hP1)⟩
  obtain ⟨a, ha_van, ha_rat, ha_ndvd⟩ := sum_of_squares_avoiding hl_abs hl_d E_l
  obtain ⟨bw, hbw_van, hbw_rat, hbw_ndvd⟩ := sum_of_squares_avoiding hw_abs hw_d E_w
  obtain ⟨k₁, hk₁⟩ := conductor_mul_integral_closure hl_abs hl_d hm₀_l hExtK hmK_l
    (fun v hv => ha_van v (hSl_sub v hv)) ha_ndvd
  obtain ⟨k₂', hk₂'⟩ := conductor_mul_integral_closure hw_abs hw_d hm₀_w hExtK hmK_w
    (fun v hv => hbw_van v (hSw_sub v hv)) hbw_ndvd
  let k₂ : ℕ := k₂' + 1
  have hk₂ : ∀ z : F₀, (∀ P : Place K E_K,
      P.1 (algebraMap F₀ E_K s₁) ≤ 1 → P.1 (algebraMap F₀ E_K s₂) ≤ 1 →
      P.1 (algebraMap F₀ E_K z) ≤ 1) →
      (aeval ![s₁, s₂] bw) ^ k₂ * z ∈ Algebra.adjoin ℚ (Set.range ![s₁, s₂]) := fun z hz => by
    rw [show (aeval ![s₁, s₂] bw) ^ k₂ * z = aeval ![s₁, s₂] bw * ((aeval ![s₁, s₂] bw) ^ k₂' * z) by
      dsimp only [k₂]; rw [pow_succ]; ring]
    refine mul_mem ?_ (hk₂' z hz)
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨bw, rfl⟩
  let k : ℕ := bw.totalDegree + 1
  have ha_ev_j (r : MvPolynomial (Fin 2) ℚ) (u₀ u₁ : F₀) :
      j (aeval ![u₀, u₁] r) = aeval ![j u₀, j u₁] (MvPolynomial.map (algebraMap ℚ K) r) := by
    rw [aeval_map_algebraMap]
    have : (aeval ![j u₀, j u₁] : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] E_K) =
        (IsScalarTower.toAlgHom ℚ F₀ E_K).comp (aeval ![u₀, u₁]) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [j]
    exact (DFunLike.congr_fun this r).symm
  let aF : F₀ := aeval ![x₀, x₁] a
  let bwF : F₀ := aeval ![s₁, s₂] bw
  have hbw_pole_bound : ∀ P : Place K E_K, -1 ≤ P.ord js₁ → -1 ≤ P.ord js₂ →
      -(bw.totalDegree : ℤ) ≤ P.ord (j bwF) := by
    intro P h1 h2
    have hterm : ∀ m ∈ (MvPolynomial.map (algebraMap ℚ K) bw).support,
        P.1 (aeval ![js₁, js₂] (monomial m ((MvPolynomial.map (algebraMap ℚ K) bw).coeff m))) ≤
          exp (bw.totalDegree : ℤ) := by
      intro m hm
      have hdeg := (le_totalDegree hm).trans (totalDegree_map_eq_of_injective (algebraMap ℚ K).injective bw).le
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hdeg
      rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
        map_mul, map_mul, map_pow, map_pow, P.2.2 _ (MvPolynomial.mem_support_iff.mp hm), one_mul]
      have b1 : P.1 js₁ ≤ exp 1 := by
        by_cases h0 : js₁ = 0
        · simp [h0]
        · exact (P.valuation_le_exp_iff h0).mpr h1
      have b2 : P.1 js₂ ≤ exp 1 := by
        by_cases h0 : js₂ = 0
        · simp [h0]
        · exact (P.valuation_le_exp_iff h0).mpr h2
      calc P.1 js₁ ^ m 0 * P.1 js₂ ^ m 1
          ≤ exp 1 ^ m 0 * exp 1 ^ m 1 := mul_le_mul' (pow_le_pow_left' b1 _) (pow_le_pow_left' b2 _)
        _ = exp ((m 0 + m 1 : ℕ) : ℤ) := by
            rw [← exp_nsmul, ← exp_nsmul, ← exp_add]; simp [nsmul_eq_mul]
        _ ≤ exp (bw.totalDegree : ℤ) := exp_le_exp.mpr (by exact_mod_cast hdeg)
    have hval_le : P.1 (j bwF) ≤ exp (bw.totalDegree : ℤ) := by
      rw [ha_ev_j, MvPolynomial.as_sum (MvPolynomial.map (algebraMap ℚ K) bw), map_sum]
      exact P.1.map_sum_le hterm
    by_cases hz : j bwF = 0
    · rw [hz]; change -(bw.totalDegree : ℤ) ≤ P.1.ord 0; rw [P.1.ord_zero]; omega
    · exact (P.valuation_le_exp_iff hz).mp hval_le
  have hp_ord_B : ∀ u ∈ B, ∀ P : Place K E_K,
      P ∈ fibre K jx₀ (algebraMap ℚ K u.1) ∧ P ∈ fibre K jx₁ (algebraMap ℚ K u.2) →
      1 ≤ P.ord (j (aF ^ k * bwF)) := by
    intro u hu P ⟨hP0, hP1⟩
    have ha_lt : P.1 (j aF) < 1 := by
      rw [ha_ev_j]
      have hmem_a := P.aeval_mem_fibre (pair_mem_fibre hP0 hP1) (MvPolynomial.map (algebraMap ℚ K) a)
      have hvan_a : eval ![algebraMap ℚ K u.1, algebraMap ℚ K u.2] (MvPolynomial.map (algebraMap ℚ K) a) = 0 :=
        ha_van (algebraMap ℚ K u.1, algebraMap ℚ K u.2) (Finset.mem_union_left _ (Finset.mem_union_left _
          (List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩))))
      exact (P.valuation_lt_one_iff_of_mem_fibre hmem_a).mpr hvan_a
    have ha_ne : j aF ≠ 0 := fun h0 =>
      ha_ndvd ((hmK_l.toIsIrreducibleEquation.aeval_eq_zero_iff_dvd (MvPolynomial.map (algebraMap ℚ K) a)).mp
        (by rwa [ha_ev_j] at h0))
    have hbw_ne : j bwF ≠ 0 := fun h0 =>
      hbw_ndvd ((hmK_w.toIsIrreducibleEquation.aeval_eq_zero_iff_dvd (MvPolynomial.map (algebraMap ℚ K) bw)).mp
        (by rwa [ha_ev_j] at h0))
    have ha_pos : 1 ≤ P.ord (j aF) := (P.valuation_lt_one_iff ha_ne).mp ha_lt
    have ⟨_, hs1, hs2⟩ := hpoles_B u hu P ⟨hP0, hP1⟩
    have hbw_ge := hbw_pole_bound P hs1 hs2
    rw [map_mul, map_pow]
    have hmul : P.ord (j aF ^ k * j bwF) = (k : ℤ) * P.ord (j aF) + P.ord (j bwF) := by
      change P.1.ord (j aF ^ k * j bwF) = _
      rw [P.1.ord_mul (pow_ne_zero _ ha_ne) hbw_ne, P.1.ord_pow]
    rw [hmul]
    nlinarith [show (k : ℤ) = bw.totalDegree + 1 by simp [k]]
  have hmem_Ol : ∀ z ∈ ({aF ^ k * bwF, aF ^ k * bwF * s₁, aF ^ k * bwF * s₂} : Set F₀),
      ∀ P : Place K E_K, P.1 jx₀ ≤ 1 → P.1 jx₁ ≤ 1 → P.1 (j z) ≤ 1 := by
    intro z hz P hP0 hP1
    by_cases hB : ∃ u ∈ B, P ∈ fibre K jx₀ (algebraMap ℚ K u.1) ∧ P ∈ fibre K jx₁ (algebraMap ℚ K u.2)
    · obtain ⟨u, hu, hu0, hu1⟩ := hB
      have hp1 := hp_ord_B u hu P ⟨hu0, hu1⟩
      have ⟨_, hs1, hs2⟩ := hpoles_B u hu P ⟨hu0, hu1⟩
      rcases hz with rfl | rfl | rfl
      · exact P.valuation_le_one_iff.mpr (by omega)
      · rw [map_mul]; by_cases hp0 : j (aF ^ k * bwF) = 0
        · simp [hp0]
        · by_cases hs0 : j s₁ = 0
          · simp [hs0]
          · apply P.valuation_le_one_iff.mpr
            change 0 ≤ P.1.ord (j (aF ^ k * bwF) * j s₁)
            have hp1' : 1 ≤ P.1.ord (j (aF ^ k * bwF)) := hp1
            have hs1' : -1 ≤ P.1.ord (j s₁) := hs1
            rw [P.1.ord_mul hp0 hs0]; omega
      · rw [map_mul]; by_cases hp0 : j (aF ^ k * bwF) = 0
        · simp [hp0]
        · by_cases hs0 : j s₂ = 0
          · simp [hs0]
          · apply P.valuation_le_one_iff.mpr
            change 0 ≤ P.1.ord (j (aF ^ k * bwF) * j s₂)
            have hp1' : 1 ≤ P.1.ord (j (aF ^ k * bwF)) := hp1
            have hs2' : -1 ≤ P.1.ord (j s₂) := hs2
            rw [P.1.ord_mul hp0 hs0]; omega
    · have ⟨hS1, hS2⟩ := (hpoles_iff P hP0 hP1).mpr hB
      have ha_le : P.1 (j aF) ≤ 1 := by
        rw [ha_ev_j]
        have hf0 : ∀ i : Fin 2, P ∈ fibre K (![j x₀, j x₁] i) (![P.value jx₀, P.value jx₁] i) := by
          intro i; fin_cases i
          · exact P.mem_fibre_value P.deg_eq_one hP0
          · exact P.mem_fibre_value P.deg_eq_one hP1
        exact fibre.valuation_le_one (P.aeval_mem_fibre hf0 _)
      have hbw_le : P.1 (j bwF) ≤ 1 := by
        rw [ha_ev_j]
        have hf0 : ∀ i : Fin 2, P ∈ fibre K (![j x₀, j x₁] i |> fun _ => ![j s₁, j s₂] i)
            (![P.value js₁, P.value js₂] i) := by
          intro i; fin_cases i
          · exact P.mem_fibre_value P.deg_eq_one hS1
          · exact P.mem_fibre_value P.deg_eq_one hS2
        exact fibre.valuation_le_one (P.aeval_mem_fibre hf0 _)
      have hprod_le : P.1 (j (aF ^ k * bwF)) ≤ 1 := by
        rw [map_mul, map_pow, map_mul, map_pow]
        exact (mul_le_mul' (pow_le_one' ha_le _) hbw_le).trans_eq (mul_one 1)
      rcases hz with rfl | rfl | rfl
      · exact hprod_le
      · rw [map_mul, map_mul]; exact (mul_le_mul' hprod_le hS1).trans_eq (mul_one 1)
      · rw [map_mul, map_mul]; exact (mul_le_mul' hprod_le hS2).trans_eq (mul_one 1)
  have hmem_Ow : ∀ z ∈ ({aF, aF * x₀, aF * x₁} : Set F₀),
      ∀ P : Place K E_K, P.1 js₁ ≤ 1 → P.1 js₂ ≤ 1 → P.1 (j z) ≤ 1 := by
    intro z hz P hS1 hS2
    have ⟨hP0, hP1⟩ := hpoles_inv P hS1 hS2
    have ha_le : P.1 (j aF) ≤ 1 := by
      rw [ha_ev_j]
      have hf0 : ∀ i : Fin 2, P ∈ fibre K (![j x₀, j x₁] i) (![P.value jx₀, P.value jx₁] i) := by
        intro i; fin_cases i
        · exact P.mem_fibre_value P.deg_eq_one hP0
        · exact P.mem_fibre_value P.deg_eq_one hP1
      exact fibre.valuation_le_one (P.aeval_mem_fibre hf0 _)
    rcases hz with rfl | rfl | rfl
    · exact ha_le
    · rw [map_mul, map_mul]; exact (mul_le_mul' ha_le hP0).trans_eq (mul_one 1)
    · rw [map_mul, map_mul]; exact (mul_le_mul' ha_le hP1).trans_eq (mul_one 1)
  have hAl_eq : Algebra.adjoin ℚ (Set.range ![x₀, x₁]) = (aeval ![x₀, x₁] : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] F₀).range :=
    Algebra.adjoin_range_eq_range_aeval ℚ ![x₀, x₁]
  have hAw_eq : Algebra.adjoin ℚ (Set.range ![s₁, s₂]) = (aeval ![s₁, s₂] : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] F₀).range :=
    Algebra.adjoin_range_eq_range_aeval ℚ ![s₁, s₂]
  obtain ⟨p₀, hp₀⟩ : ∃ r : MvPolynomial (Fin 2) ℚ, aeval ![x₀, x₁] r = aF ^ (k₁ + k) * bwF := by
    have := hk₁ _ (hmem_Ol _ (Or.inl rfl))
    rw [hAl_eq] at this; rwa [show aF ^ k₁ * (aF ^ k * bwF) = aF ^ (k₁ + k) * bwF by rw [pow_add]; ring] at this
  obtain ⟨p₁, hp₁⟩ : ∃ r : MvPolynomial (Fin 2) ℚ, aeval ![x₀, x₁] r = aF ^ (k₁ + k) * bwF * s₁ := by
    have := hk₁ _ (hmem_Ol _ (Or.inr (Or.inl rfl)))
    rw [hAl_eq] at this; rwa [show aF ^ k₁ * (aF ^ k * bwF * s₁) = aF ^ (k₁ + k) * bwF * s₁ by rw [pow_add]; ring] at this
  obtain ⟨p₂, hp₂⟩ : ∃ r : MvPolynomial (Fin 2) ℚ, aeval ![x₀, x₁] r = aF ^ (k₁ + k) * bwF * s₂ := by
    have := hk₁ _ (hmem_Ol _ (Or.inr (Or.inr rfl)))
    rw [hAl_eq] at this; rwa [show aF ^ k₁ * (aF ^ k * bwF * s₂) = aF ^ (k₁ + k) * bwF * s₂ by rw [pow_add]; ring] at this
  obtain ⟨q₀, hq₀⟩ : ∃ r : MvPolynomial (Fin 2) ℚ, aeval ![s₁, s₂] r = bwF ^ k₂ * aF := by
    have := hk₂ _ (hmem_Ow _ (Or.inl rfl)); rwa [hAw_eq] at this
  obtain ⟨q₁, hq₁⟩ : ∃ r : MvPolynomial (Fin 2) ℚ, aeval ![s₁, s₂] r = bwF ^ k₂ * aF * x₀ := by
    have := hk₂ _ (hmem_Ow _ (Or.inr (Or.inl rfl)))
    rw [hAw_eq] at this; rwa [← mul_assoc] at this
  obtain ⟨q₂, hq₂⟩ : ∃ r : MvPolynomial (Fin 2) ℚ, aeval ![s₁, s₂] r = bwF ^ k₂ * aF * x₁ := by
    have := hk₂ _ (hmem_Ow _ (Or.inr (Or.inr rfl)))
    rw [hAw_eq] at this; rwa [← mul_assoc] at this
  obtain ⟨p, cp, hcp_ne, hpe0, hpe1, hpe2⟩ := represent_triple_rat p₀ p₁ p₂
  obtain ⟨q, cq, hcq_ne, hqe0, hqe1, hqe2⟩ := represent_triple_rat q₀ q₁ q₂
  have hcpK : algebraMap ℚ K cp ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr hcp_ne
  have hcqK : algebraMap ℚ K cq ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr hcq_ne
  have hev_rat (r : MvPolynomial (Fin 2) ℚ) (u : K × K) :
      aeval ![u.1, u.2] (MvPolynomial.map (algebraMap ℚ K) r) =
        MvPolynomial.eval ![u.1, u.2] (MvPolynomial.map (algebraMap ℚ K) r) := rfl
  have hev_p (u : K × K) (i : Fin 3) :
      eval ![u.1, u.2] (MvPolynomial.map (algebraMap ℚ K) (match i with | 0 => p₀ | 1 => p₁ | 2 => p₂)) =
        algebraMap ℚ K cp * ev (match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2) u := by
    fin_cases i
    · change eval ![u.1, u.2] (MvPolynomial.map (algebraMap ℚ K) p₀) = algebraMap ℚ K cp * ev p.1 u
      rw [hpe0, map_mul, map_C, eval_mul, eval_C]; congr 1
      change aeval ![u.1, u.2] (MvPolynomial.map (algebraMap ℚ K) (polyQ p.1)) = _
      rw [← polyK_eq_map_polyQ, aeval_polyK_eq_aeval_poly]; rfl
    · change eval ![u.1, u.2] (MvPolynomial.map (algebraMap ℚ K) p₁) = algebraMap ℚ K cp * ev p.2.1 u
      rw [hpe1, map_mul, map_C, eval_mul, eval_C]; congr 1
      change aeval ![u.1, u.2] (MvPolynomial.map (algebraMap ℚ K) (polyQ p.2.1)) = _
      rw [← polyK_eq_map_polyQ, aeval_polyK_eq_aeval_poly]; rfl
    · change eval ![u.1, u.2] (MvPolynomial.map (algebraMap ℚ K) p₂) = algebraMap ℚ K cp * ev p.2.2 u
      rw [hpe2, map_mul, map_C, eval_mul, eval_C]; congr 1
      change aeval ![u.1, u.2] (MvPolynomial.map (algebraMap ℚ K) (polyQ p.2.2)) = _
      rw [← polyK_eq_map_polyQ, aeval_polyK_eq_aeval_poly]; rfl
  have hev_q (u : K × K) (i : Fin 3) :
      eval ![u.1, u.2] (MvPolynomial.map (algebraMap ℚ K) (match i with | 0 => q₀ | 1 => q₁ | 2 => q₂)) =
        algebraMap ℚ K cq * ev (match i with | 0 => q.1 | 1 => q.2.1 | 2 => q.2.2) u := by
    fin_cases i
    · change eval ![u.1, u.2] (MvPolynomial.map (algebraMap ℚ K) q₀) = algebraMap ℚ K cq * ev q.1 u
      rw [hqe0, map_mul, map_C, eval_mul, eval_C]; congr 1
      change aeval ![u.1, u.2] (MvPolynomial.map (algebraMap ℚ K) (polyQ q.1)) = _
      rw [← polyK_eq_map_polyQ, aeval_polyK_eq_aeval_poly]; rfl
    · change eval ![u.1, u.2] (MvPolynomial.map (algebraMap ℚ K) q₁) = algebraMap ℚ K cq * ev q.2.1 u
      rw [hqe1, map_mul, map_C, eval_mul, eval_C]; congr 1
      change aeval ![u.1, u.2] (MvPolynomial.map (algebraMap ℚ K) (polyQ q.2.1)) = _
      rw [← polyK_eq_map_polyQ, aeval_polyK_eq_aeval_poly]; rfl
    · change eval ![u.1, u.2] (MvPolynomial.map (algebraMap ℚ K) q₂) = algebraMap ℚ K cq * ev q.2.2 u
      rw [hqe2, map_mul, map_C, eval_mul, eval_C]; congr 1
      change aeval ![u.1, u.2] (MvPolynomial.map (algebraMap ℚ K) (polyQ q.2.2)) = _
      rw [← polyK_eq_map_polyQ, aeval_polyK_eq_aeval_poly]; rfl
  have hp0_ne : j (aeval ![x₀, x₁] p₀) ≠ 0 := by
    rw [hp₀, map_mul, map_pow]
    exact mul_ne_zero (pow_ne_zero _ fun h0 =>
      ha_ndvd ((hmK_l.toIsIrreducibleEquation.aeval_eq_zero_iff_dvd _).mp (by rwa [ha_ev_j] at h0)))
      (fun h0 => hbw_ndvd ((hmK_w.toIsIrreducibleEquation.aeval_eq_zero_iff_dvd _).mp (by rwa [ha_ev_j] at h0)))
  have hq0_ne : j (aeval ![s₁, s₂] q₀) ≠ 0 := by
    rw [hq₀, map_mul, map_pow]
    exact mul_ne_zero (pow_ne_zero _ fun h0 =>
      hbw_ndvd ((hmK_w.toIsIrreducibleEquation.aeval_eq_zero_iff_dvd _).mp (by rwa [ha_ev_j] at h0)))
      (fun h0 => ha_ndvd ((hmK_l.toIsIrreducibleEquation.aeval_eq_zero_iff_dvd _).mp (by rwa [ha_ev_j] at h0)))
  -- Helper: from a regular place P with p₀(u) ≠ 0, deduce v = act p u ∈ U w q and act q v = u!
  have hfwd_of_place : ∀ (u : K × K) (P : Place K E_K),
      P ∈ fibre K jx₀ u.1 → P ∈ fibre K jx₁ u.2 → u ∈ U l p →
      act p u ∈ U w q ∧ act q (act p u) = u := by
    intro u P hP0 hP1 ⟨_, hp_ne⟩
    have hP0_le := fibre.valuation_le_one hP0
    have hP1_le := fibre.valuation_le_one hP1
    have hP_pair := pair_mem_fibre hP0 hP1
    have hp0_val : P.value (j (aeval ![x₀, x₁] p₀)) = algebraMap ℚ K cp * ev p.1 u := by
      rw [ha_ev_j, fibre.value_eq (P.aeval_mem_fibre hP_pair _), hev_p u 0]
    have hp1_val : P.value (j (aeval ![x₀, x₁] p₁)) = algebraMap ℚ K cp * ev p.2.1 u := by
      rw [ha_ev_j, fibre.value_eq (P.aeval_mem_fibre hP_pair _), hev_p u 1]
    have hp2_val : P.value (j (aeval ![x₀, x₁] p₂)) = algebraMap ℚ K cp * ev p.2.2 u := by
      rw [ha_ev_j, fibre.value_eq (P.aeval_mem_fibre hP_pair _), hev_p u 2]
    have hp0_nz : P.value (j (aeval ![x₀, x₁] p₀)) ≠ 0 := by rw [hp0_val]; exact mul_ne_zero hcpK hp_ne
    have hnotB : ¬ ∃ u' ∈ B, P ∈ fibre K jx₀ (algebraMap ℚ K u'.1) ∧ P ∈ fibre K jx₁ (algebraMap ℚ K u'.2) := by
      rintro ⟨u', hu', h0', h1'⟩
      have hge1 := hp_ord_B u' hu' P ⟨h0', h1'⟩
      have hlt : P.1 (j (aF ^ k * bwF)) < 1 :=
        P.valuation_lt_one_of_ord_pos (by omega)
      have ha_le : P.1 (j aF) ≤ 1 := by
        rw [ha_ev_j]; exact fibre.valuation_le_one (P.aeval_mem_fibre hP_pair _)
      have hp0_lt : P.1 (j (aeval ![x₀, x₁] p₀)) < 1 := by
        rw [hp₀, show aF ^ (k₁ + k) * bwF = aF ^ k₁ * (aF ^ k * bwF) by rw [pow_add]; ring,
          map_mul, map_pow, map_mul, map_pow]
        calc P.1 (j aF) ^ k₁ * P.1 (j (aF ^ k * bwF))
            ≤ 1 * P.1 (j (aF ^ k * bwF)) := mul_le_mul' (pow_le_one' ha_le _) le_rfl
          _ < 1 := by simpa using hlt
      exact hp0_nz (P.value_eq_zero hp0_lt)
    have ⟨hS1, hS2⟩ := (hpoles_iff P hP0_le hP1_le).mpr hnotB
    have hP_s1 := P.mem_fibre_value P.deg_eq_one hS1
    have hP_s2 := P.mem_fibre_value P.deg_eq_one hS2
    have hv_eq : act p u = (P.value js₁, P.value js₂) := by
      have hp0_le : P.1 (j (aeval ![x₀, x₁] p₀)) ≤ 1 := by
        rw [ha_ev_j]; exact fibre.valuation_le_one (P.aeval_mem_fibre hP_pair _)
      have h1 : P.value (j (aeval ![x₀, x₁] p₁)) = P.value (j (aeval ![x₀, x₁] p₀)) * P.value js₁ := by
        rw [hp₁, ← hp₀, map_mul]; exact P.value_mul P.deg_eq_one hp0_le hS1
      have h2 : P.value (j (aeval ![x₀, x₁] p₂)) = P.value (j (aeval ![x₀, x₁] p₀)) * P.value js₂ := by
        rw [hp₂, ← hp₀, map_mul]; exact P.value_mul P.deg_eq_one hp0_le hS2
      apply Prod.ext
      · change ev p.2.1 u / ev p.1 u = P.value js₁
        rw [show ev p.2.1 u / ev p.1 u = (algebraMap ℚ K cp * ev p.2.1 u) / (algebraMap ℚ K cp * ev p.1 u) by
          field_simp [hcpK, hp_ne], ← hp1_val, ← hp0_val, h1, mul_div_cancel_left₀ _ hp0_nz]
      · change ev p.2.2 u / ev p.1 u = P.value js₂
        rw [show ev p.2.2 u / ev p.1 u = (algebraMap ℚ K cp * ev p.2.2 u) / (algebraMap ℚ K cp * ev p.1 u) by
          field_simp [hcpK, hp_ne], ← hp2_val, ← hp0_val, h2, mul_div_cancel_left₀ _ hp0_nz]
    let v := act p u
    have hv_s : P ∈ fibre K js₁ v.1 ∧ P ∈ fibre K js₂ v.2 := by
      rw [show v = (P.value js₁, P.value js₂) from hv_eq]; exact ⟨hP_s1, hP_s2⟩
    have hv_Z : ev w v = 0 := by
      have hv0 := fibre.value_eq (P.aeval_mem_fibre (pair_mem_fibre hv_s.1 hv_s.2) (polyK w))
      rw [hmK_w.aeval_eq_zero, map_zero] at hv0
      rw [← eval_polyK_eq_ev w v]; exact hv0.symm
    have hbw_le : P.1 (j bwF) ≤ 1 := by
      rw [ha_ev_j]; exact fibre.valuation_le_one (P.aeval_mem_fibre (pair_mem_fibre hv_s.1 hv_s.2) _)
    have ha_le : P.1 (j aF) ≤ 1 := by
      rw [ha_ev_j]; exact fibre.valuation_le_one (P.aeval_mem_fibre hP_pair _)
    have ha_pow_le : P.1 (j aF ^ (k₁ + k)) ≤ 1 := by rw [map_pow]; exact pow_le_one' ha_le _
    have hbw_pow_le : P.1 (j bwF ^ k₂) ≤ 1 := by rw [map_pow]; exact pow_le_one' hbw_le _
    have hbw_nz : P.value (j bwF) ≠ 0 := fun hz => by
      apply hp0_nz; rw [hp₀, map_mul, map_pow, P.value_mul P.deg_eq_one ha_pow_le hbw_le,
        hz, mul_zero]
    have ha_nz : P.value (j aF) ≠ 0 := fun hz => by
      apply hp0_nz; rw [hp₀, map_mul, map_pow, P.value_mul P.deg_eq_one ha_pow_le hbw_le,
        P.value_pow P.deg_eq_one ha_le, hz, zero_pow (by omega : k₁ + k ≠ 0), zero_mul]
    have hq0_val : P.value (j (aeval ![s₁, s₂] q₀)) = algebraMap ℚ K cq * ev q.1 v := by
      rw [ha_ev_j, fibre.value_eq (P.aeval_mem_fibre (pair_mem_fibre hv_s.1 hv_s.2) _), hev_q v 0]
    have hq1_val : P.value (j (aeval ![s₁, s₂] q₁)) = algebraMap ℚ K cq * ev q.2.1 v := by
      rw [ha_ev_j, fibre.value_eq (P.aeval_mem_fibre (pair_mem_fibre hv_s.1 hv_s.2) _), hev_q v 1]
    have hq2_val : P.value (j (aeval ![s₁, s₂] q₂)) = algebraMap ℚ K cq * ev q.2.2 v := by
      rw [ha_ev_j, fibre.value_eq (P.aeval_mem_fibre (pair_mem_fibre hv_s.1 hv_s.2) _), hev_q v 2]
    have hq0_nz : P.value (j (aeval ![s₁, s₂] q₀)) ≠ 0 := by
      rw [hq₀, map_mul, map_pow, P.value_mul P.deg_eq_one hbw_pow_le ha_le,
        P.value_pow P.deg_eq_one hbw_le]
      exact mul_ne_zero (pow_ne_zero _ hbw_nz) ha_nz
    have hqv_ne : ev q.1 v ≠ 0 := fun hz => hq0_nz (by rw [hq0_val, hz, mul_zero])
    refine ⟨⟨hv_Z, hqv_ne⟩, ?_⟩
    have hq0_le : P.1 (j (aeval ![s₁, s₂] q₀)) ≤ 1 := by
      rw [ha_ev_j]; exact fibre.valuation_le_one (P.aeval_mem_fibre (pair_mem_fibre hv_s.1 hv_s.2) _)
    have h1 : P.value (j (aeval ![s₁, s₂] q₁)) = P.value (j (aeval ![s₁, s₂] q₀)) * P.value jx₀ := by
      rw [hq₁, ← hq₀, map_mul]; exact P.value_mul P.deg_eq_one hq0_le hP0_le
    have h2 : P.value (j (aeval ![s₁, s₂] q₂)) = P.value (j (aeval ![s₁, s₂] q₀)) * P.value jx₁ := by
      rw [hq₂, ← hq₀, map_mul]; exact P.value_mul P.deg_eq_one hq0_le hP1_le
    apply Prod.ext
    · change ev q.2.1 v / ev q.1 v = u.1
      rw [show ev q.2.1 v / ev q.1 v = (algebraMap ℚ K cq * ev q.2.1 v) / (algebraMap ℚ K cq * ev q.1 v) by
        field_simp [hcqK, hqv_ne], ← hq1_val, ← hq0_val, h1, mul_div_cancel_left₀ _ hq0_nz,
        fibre.value_eq hP0]
    · change ev q.2.2 v / ev q.1 v = u.2
      rw [show ev q.2.2 v / ev q.1 v = (algebraMap ℚ K cq * ev q.2.2 v) / (algebraMap ℚ K cq * ev q.1 v) by
        field_simp [hcqK, hqv_ne], ← hq2_val, ← hq0_val, h2, mul_div_cancel_left₀ _ hq0_nz,
        fibre.value_eq hP1]
  have hrev_of_place : ∀ (v : K × K) (P : Place K E_K),
      P ∈ fibre K js₁ v.1 → P ∈ fibre K js₂ v.2 → v ∈ U w q →
      act q v ∈ U l p ∧ act p (act q v) = v := by
    intro v P hS1 hS2 ⟨_, hq_ne⟩
    have hS1_le := fibre.valuation_le_one hS1
    have hS2_le := fibre.valuation_le_one hS2
    have ⟨hP0_le, hP1_le⟩ := hpoles_inv P hS1_le hS2_le
    have hP_s := pair_mem_fibre hS1 hS2
    have hq0_val : P.value (j (aeval ![s₁, s₂] q₀)) = algebraMap ℚ K cq * ev q.1 v := by
      rw [ha_ev_j, fibre.value_eq (P.aeval_mem_fibre hP_s _), hev_q v 0]
    have hq1_val : P.value (j (aeval ![s₁, s₂] q₁)) = algebraMap ℚ K cq * ev q.2.1 v := by
      rw [ha_ev_j, fibre.value_eq (P.aeval_mem_fibre hP_s _), hev_q v 1]
    have hq2_val : P.value (j (aeval ![s₁, s₂] q₂)) = algebraMap ℚ K cq * ev q.2.2 v := by
      rw [ha_ev_j, fibre.value_eq (P.aeval_mem_fibre hP_s _), hev_q v 2]
    have hq0_nz : P.value (j (aeval ![s₁, s₂] q₀)) ≠ 0 := by rw [hq0_val]; exact mul_ne_zero hcqK hq_ne
    have hP_x0 := P.mem_fibre_value P.deg_eq_one hP0_le
    have hP_x1 := P.mem_fibre_value P.deg_eq_one hP1_le
    have hu_eq : act q v = (P.value jx₀, P.value jx₁) := by
      have hq0_le : P.1 (j (aeval ![s₁, s₂] q₀)) ≤ 1 := by
        rw [ha_ev_j]; exact fibre.valuation_le_one (P.aeval_mem_fibre hP_s _)
      have h1 : P.value (j (aeval ![s₁, s₂] q₁)) = P.value (j (aeval ![s₁, s₂] q₀)) * P.value jx₀ := by
        rw [hq₁, ← hq₀, map_mul]; exact P.value_mul P.deg_eq_one hq0_le hP0_le
      have h2 : P.value (j (aeval ![s₁, s₂] q₂)) = P.value (j (aeval ![s₁, s₂] q₀)) * P.value jx₁ := by
        rw [hq₂, ← hq₀, map_mul]; exact P.value_mul P.deg_eq_one hq0_le hP1_le
      apply Prod.ext
      · change ev q.2.1 v / ev q.1 v = P.value jx₀
        rw [show ev q.2.1 v / ev q.1 v = (algebraMap ℚ K cq * ev q.2.1 v) / (algebraMap ℚ K cq * ev q.1 v) by
          field_simp [hcqK, hq_ne], ← hq1_val, ← hq0_val, h1, mul_div_cancel_left₀ _ hq0_nz]
      · change ev q.2.2 v / ev q.1 v = P.value jx₁
        rw [show ev q.2.2 v / ev q.1 v = (algebraMap ℚ K cq * ev q.2.2 v) / (algebraMap ℚ K cq * ev q.1 v) by
          field_simp [hcqK, hq_ne], ← hq2_val, ← hq0_val, h2, mul_div_cancel_left₀ _ hq0_nz]
    let u := act q v
    have hu_x : P ∈ fibre K jx₀ u.1 ∧ P ∈ fibre K jx₁ u.2 := by
      rw [show u = (P.value jx₀, P.value jx₁) from hu_eq]; exact ⟨hP_x0, hP_x1⟩
    have hu_Z : ev l u = 0 := by
      have hv0 := fibre.value_eq (P.aeval_mem_fibre (pair_mem_fibre hu_x.1 hu_x.2) (polyK l))
      rw [hmK_l.aeval_eq_zero, map_zero] at hv0
      rw [← eval_polyK_eq_ev l u]; exact hv0.symm
    have hbw_le : P.1 (j bwF) ≤ 1 := by
      rw [ha_ev_j]; exact fibre.valuation_le_one (P.aeval_mem_fibre hP_s _)
    have ha_le : P.1 (j aF) ≤ 1 := by
      rw [ha_ev_j]; exact fibre.valuation_le_one (P.aeval_mem_fibre (pair_mem_fibre hu_x.1 hu_x.2) _)
    have hbw_pow_le : P.1 (j bwF ^ k₂) ≤ 1 := by rw [map_pow]; exact pow_le_one' hbw_le _
    have ha_pow_le : P.1 (j aF ^ (k₁ + k)) ≤ 1 := by rw [map_pow]; exact pow_le_one' ha_le _
    have hbw_nz : P.value (j bwF) ≠ 0 := fun hz => by
      apply hq0_nz; rw [hq₀, map_mul, map_pow, P.value_mul P.deg_eq_one hbw_pow_le ha_le,
        P.value_pow P.deg_eq_one hbw_le, hz, zero_pow (Nat.succ_ne_zero k₂'), zero_mul]
    have ha_nz : P.value (j aF) ≠ 0 := fun hz => by
      apply hq0_nz; rw [hq₀, map_mul, map_pow, P.value_mul P.deg_eq_one hbw_pow_le ha_le,
        hz, mul_zero]
    have hp0_val : P.value (j (aeval ![x₀, x₁] p₀)) = algebraMap ℚ K cp * ev p.1 u := by
      rw [ha_ev_j, fibre.value_eq (P.aeval_mem_fibre (pair_mem_fibre hu_x.1 hu_x.2) _), hev_p u 0]
    have hp1_val : P.value (j (aeval ![x₀, x₁] p₁)) = algebraMap ℚ K cp * ev p.2.1 u := by
      rw [ha_ev_j, fibre.value_eq (P.aeval_mem_fibre (pair_mem_fibre hu_x.1 hu_x.2) _), hev_p u 1]
    have hp2_val : P.value (j (aeval ![x₀, x₁] p₂)) = algebraMap ℚ K cp * ev p.2.2 u := by
      rw [ha_ev_j, fibre.value_eq (P.aeval_mem_fibre (pair_mem_fibre hu_x.1 hu_x.2) _), hev_p u 2]
    have hp0_nz : P.value (j (aeval ![x₀, x₁] p₀)) ≠ 0 := by
      rw [hp₀, map_mul, map_pow, P.value_mul P.deg_eq_one ha_pow_le hbw_le,
        P.value_pow P.deg_eq_one ha_le]
      exact mul_ne_zero (pow_ne_zero _ ha_nz) hbw_nz
    have hpu_ne : ev p.1 u ≠ 0 := fun hz => hp0_nz (by rw [hp0_val, hz, mul_zero])
    refine ⟨⟨hu_Z, hpu_ne⟩, ?_⟩
    have hp0_le : P.1 (j (aeval ![x₀, x₁] p₀)) ≤ 1 := by
      rw [ha_ev_j]; exact fibre.valuation_le_one (P.aeval_mem_fibre (pair_mem_fibre hu_x.1 hu_x.2) _)
    have h1 : P.value (j (aeval ![x₀, x₁] p₁)) = P.value (j (aeval ![x₀, x₁] p₀)) * P.value js₁ := by
      rw [hp₁, ← hp₀, map_mul]; exact P.value_mul P.deg_eq_one hp0_le hS1_le
    have h2 : P.value (j (aeval ![x₀, x₁] p₂)) = P.value (j (aeval ![x₀, x₁] p₀)) * P.value js₂ := by
      rw [hp₂, ← hp₀, map_mul]; exact P.value_mul P.deg_eq_one hp0_le hS2_le
    apply Prod.ext
    · change ev p.2.1 u / ev p.1 u = v.1
      rw [show ev p.2.1 u / ev p.1 u = (algebraMap ℚ K cp * ev p.2.1 u) / (algebraMap ℚ K cp * ev p.1 u) by
        field_simp [hcpK, hpu_ne], ← hp1_val, ← hp0_val, h1, mul_div_cancel_left₀ _ hp0_nz,
        fibre.value_eq hS1]
    · change ev p.2.2 u / ev p.1 u = v.2
      rw [show ev p.2.2 u / ev p.1 u = (algebraMap ℚ K cp * ev p.2.2 u) / (algebraMap ℚ K cp * ev p.1 u) by
        field_simp [hcpK, hpu_ne], ← hp2_val, ← hp0_val, h2, mul_div_cancel_left₀ _ hp0_nz,
        fibre.value_eq hS2]
  -- Nonemptiness of U l p and U w q from infinite Place K E_K.
  have hU_l_ne : (U l p).Nonempty := by
    let badP : Finset (Place K E_K) :=
      (poles K jx₀).support ∪ (poles K jx₁).support ∪ (poles K (j (aeval ![x₀, x₁] p₀))⁻¹).support
    obtain ⟨P, hP⟩ := Infinite.exists_notMem_finset badP
    have h0 : P.1 jx₀ ≤ 1 := P.valuation_le_one_iff.mpr (by
      by_contra hl; apply hP; refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      rw [Finsupp.mem_support_iff, poles_apply]; omega)
    have h1 : P.1 jx₁ ≤ 1 := P.valuation_le_one_iff.mpr (by
      by_contra hl; apply hP; refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      rw [Finsupp.mem_support_iff, poles_apply]; omega)
    have hp0_ge : P.1 (j (aeval ![x₀, x₁] p₀)) = 1 := by
      have hle : P.1 (j (aeval ![x₀, x₁] p₀)) ≤ 1 := by
        rw [ha_ev_j]; exact fibre.valuation_le_one
          (P.aeval_mem_fibre (pair_mem_fibre (P.mem_fibre_value P.deg_eq_one h0)
            (P.mem_fibre_value P.deg_eq_one h1)) _)
      have hge : 0 ≤ P.ord (j (aeval ![x₀, x₁] p₀))⁻¹ := by
        by_contra hl; apply hP; refine Finset.mem_union_right _ ?_
        rw [Finsupp.mem_support_iff, poles_apply]; omega
      rw [show P.ord _ = P.1.ord _ from rfl, P.1.ord_inv] at hge
      have hle0 : P.ord (j (aeval ![x₀, x₁] p₀)) ≤ 0 := by change P.1.ord _ ≤ 0; omega
      exact le_antisymm hle (by
        rw [P.valuation_eq_exp_neg_ord hp0_ne, ← exp_zero, exp_le_exp]; omega)
    let u := (P.value jx₀, P.value jx₁)
    refine ⟨u, ?_, ?_⟩
    · have hv := fibre.value_eq (P.aeval_mem_fibre (pair_mem_fibre
        (P.mem_fibre_value P.deg_eq_one h0) (P.mem_fibre_value P.deg_eq_one h1)) (polyK l))
      rw [hmK_l.aeval_eq_zero, map_zero] at hv
      rw [← eval_polyK_eq_ev l u]; exact hv.symm
    · intro hz
      have := P.value_ne_zero P.deg_eq_one hp0_ge
      rw [ha_ev_j, fibre.value_eq (P.aeval_mem_fibre (pair_mem_fibre
        (P.mem_fibre_value P.deg_eq_one h0) (P.mem_fibre_value P.deg_eq_one h1)) _),
        hev_p u 0, hz, mul_zero] at this
      exact this rfl
  have hU_w_ne : (U w q).Nonempty := by
    let badP : Finset (Place K E_K) :=
      (poles K js₁).support ∪ (poles K js₂).support ∪ (poles K (j (aeval ![s₁, s₂] q₀))⁻¹).support
    obtain ⟨P, hP⟩ := Infinite.exists_notMem_finset badP
    have h0 : P.1 js₁ ≤ 1 := P.valuation_le_one_iff.mpr (by
      by_contra hl; apply hP; refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_); rw [Finsupp.mem_support_iff, poles_apply]; omega)
    have h1 : P.1 js₂ ≤ 1 := P.valuation_le_one_iff.mpr (by
      by_contra hl; apply hP; refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_); rw [Finsupp.mem_support_iff, poles_apply]; omega)
    have hq0_ge : P.1 (j (aeval ![s₁, s₂] q₀)) = 1 := by
      have hle : P.1 (j (aeval ![s₁, s₂] q₀)) ≤ 1 := by
        rw [ha_ev_j]; exact fibre.valuation_le_one
          (P.aeval_mem_fibre (pair_mem_fibre (P.mem_fibre_value P.deg_eq_one h0) (P.mem_fibre_value P.deg_eq_one h1)) _)
      have hge : 0 ≤ P.ord (j (aeval ![s₁, s₂] q₀))⁻¹ := by
        by_contra hl; apply hP; refine Finset.mem_union_right _ ?_; rw [Finsupp.mem_support_iff, poles_apply]; omega
      rw [show P.ord _ = P.1.ord _ from rfl, P.1.ord_inv] at hge
      have hle0 : P.ord (j (aeval ![s₁, s₂] q₀)) ≤ 0 := by change P.1.ord _ ≤ 0; omega
      exact le_antisymm hle (by
        rw [P.valuation_eq_exp_neg_ord hq0_ne, ← exp_zero, exp_le_exp]; omega)
    let v := (P.value js₁, P.value js₂)
    refine ⟨v, ?_, ?_⟩
    · have hv := fibre.value_eq (P.aeval_mem_fibre (pair_mem_fibre (P.mem_fibre_value P.deg_eq_one h0) (P.mem_fibre_value P.deg_eq_one h1)) (polyK w))
      rw [hmK_w.aeval_eq_zero, map_zero] at hv
      rw [← eval_polyK_eq_ev w v]; exact hv.symm
    · intro hz
      have := P.value_ne_zero P.deg_eq_one hq0_ge
      rw [ha_ev_j, fibre.value_eq (P.aeval_mem_fibre (pair_mem_fibre (P.mem_fibre_value P.deg_eq_one h0) (P.mem_fibre_value P.deg_eq_one h1)) _),
        hev_q v 0, hz, mul_zero] at this
      exact this rfl
  refine ⟨p, q, ⟨hU_l_ne, hU_w_ne, ?_, ?_⟩, ?_⟩
  · intro u hu
    have hu0 : eval ![u.1, u.2] (polyK l) = 0 := by
      change aeval ![u.1, u.2] (polyK l) = 0; rw [aeval_polyK_eq_aeval_poly]; exact hu.1
    obtain ⟨P, hP⟩ := hmK_l.toIsIrreducibleEquation.exists_mem_fibre hu0
    exact hfwd_of_place u P (by simpa using hP 0) (by simpa using hP 1) hu
  · intro v hv
    have hv0 : eval ![v.1, v.2] (polyK w) = 0 := by
      change aeval ![v.1, v.2] (polyK w) = 0; rw [aeval_polyK_eq_aeval_poly]; exact hv.1
    obtain ⟨P, hP⟩ := hmK_w.toIsIrreducibleEquation.exists_mem_fibre hv0
    exact hrev_of_place v P (by simpa using hP 0) (by simpa using hP 1) hv
  · intro hnb_l hnb_w
    -- Show E_l ∩ ℚ² = B and E_w ∩ ℚ² = ∅ using Galois invariance of unique smooth places!
    have hgal_val : ∀ (σ : K ≃ₐ[ℚ] K), ∀ (P : Place K E_K),
        ∃ P' : Place K E_K,
          (∀ z : F₀, P'.ord (j z) = P.ord (j z)) ∧
          (∀ z : F₀, P.1 (j z) ≤ 1 → P'.1 (j z) ≤ 1 ∧ P'.value (j z) = σ (P.value (j z))) := by
      intro σ P
      obtain ⟨τ, hτ_comm, hτ_j⟩ := hExtK.exists_ringEquiv_extends σ
      let v' : Valuation E_K ℤᵐ⁰ := P.1.comap τ.symm.toRingHom
      have hv'_surj : Function.Surjective v' := fun γ => by
        obtain ⟨z, hz⟩ := P.2.1 γ
        exact ⟨τ z, by change P.1 (τ.symm (τ z)) = γ; simpa using hz⟩
      have hv'_const : ∀ c : K, c ≠ 0 → v' (algebraMap K E_K c) = 1 := fun c hc => by
        change P.1 (τ.symm (algebraMap K E_K c)) = 1
        have hsym : τ.symm (algebraMap K E_K c) = algebraMap K E_K (σ.symm c) := by
          apply τ.injective; simp [hτ_comm]
        rw [hsym]; exact P.2.2 _ ((map_ne_zero_iff _ σ.symm.injective).mpr hc)
      refine ⟨⟨v', hv'_surj, hv'_const⟩, ?_, ?_⟩
      · intro z; change -(P.1 (τ.symm (j z))).log = -(P.1 (j z)).log
        have : τ.symm (j z) = j z := τ.injective (by rw [τ.apply_symm_apply]; exact (hτ_j z).symm)
        rw [this]
      · intro z hz
        have hjz : τ.symm (j z) = j z := τ.injective (by rw [τ.apply_symm_apply]; exact (hτ_j z).symm)
        refine ⟨by change P.1 (τ.symm (j z)) ≤ 1; rwa [hjz], ?_⟩
        refine fibre.value_eq ?_
        change P.1 (τ.symm (j z - algebraMap K E_K (σ (P.value (j z))))) < 1
        rw [map_sub, hjz, show τ.symm (algebraMap K E_K (σ (P.value (j z)))) =
          algebraMap K E_K (P.value (j z)) by apply τ.injective; simp [hτ_comm]]
        exact P.mem_fibre_value P.deg_eq_one hz
    have hE_l_rat : ∀ u : ℚ × ℚ, (algebraMap ℚ K u.1, algebraMap ℚ K u.2) ∈ E_l → u ∈ B := by
      intro u hu
      have hbad_l : ∀ v ∈ singSet l, v ≠ (algebraMap ℚ K u.1, algebraMap ℚ K u.2) := by
        intro v hv heq; apply hnb_l u
        refine ⟨?_, fun i => ?_⟩
        · change aeval ![u.1, u.2] (poly l) = 0; apply (algebraMap ℚ K).injective
          rw [map_zero, aeval_rat_to_K]; simpa [ev, heq] using hv.1
        · apply (algebraMap ℚ K).injective
          rw [map_zero, aeval_rat_to_K]; simpa [heq] using hv.2 i
      have hbad_w : ∀ v ∈ singSet w, ∀ P : Place K E_K,
          P ∈ fibre K js₁ v.1 → P ∈ fibre K js₂ v.2 →
          P.1 jx₀ ≤ 1 → P.1 jx₁ ≤ 1 →
          (P.value jx₀, P.value jx₁) ≠ (algebraMap ℚ K u.1, algebraMap ℚ K u.2) := by
        intro v hv P hS1 hS2 hP0 hP1 heq
        have huZ : u ∈ Z l := by
          have hv0 := fibre.value_eq (P.aeval_mem_fibre (pair_mem_fibre (P.mem_fibre_value P.deg_eq_one hP0) (P.mem_fibre_value P.deg_eq_one hP1)) (polyK l))
          rw [hmK_l.aeval_eq_zero, map_zero] at hv0
          apply (algebraMap ℚ K).injective
          rw [map_zero, ev_rat_eq_eval_polyK l u,
            show algebraMap ℚ K u.1 = P.value jx₀ from (congrArg Prod.fst heq).symm,
            show algebraMap ℚ K u.2 = P.value jx₁ from (congrArg Prod.snd heq).symm]
          exact hv0.symm
        have hu0 : eval ![algebraMap ℚ K u.1, algebraMap ℚ K u.2] (polyK l) = 0 := by
          rw [← ev_rat_eq_eval_polyK l u, show aeval ![u.1, u.2] (poly l) = 0 from huZ, map_zero]
        have hsm : ∃ i : Fin 2, eval ![algebraMap ℚ K u.1, algebraMap ℚ K u.2] (pderiv i (polyK l)) ≠ 0 := by
          by_contra! hh; apply hnb_l u
          refine ⟨huZ, fun i => (algebraMap ℚ K).injective ?_⟩
          have h1 := hh i; dsimp only [polyK] at h1; rw [pderiv_map_int, eval_map] at h1
          rw [map_zero, aeval_rat_to_K]; exact h1
        obtain ⟨P₀, _, huniq, _⟩ := smooth_point_unique_place hmK_l
          (degreeOf_zero_ne_zero_of_absq_deg hl_abs hl_d) _ hu0 hsm
        have hPP₀ : P = P₀ := huniq P ⟨
          (P.mem_fibre_iff).mpr ⟨hP0, congrArg Prod.fst heq⟩,
          (P.mem_fibre_iff).mpr ⟨hP1, congrArg Prod.snd heq⟩⟩
        have hfix : ∀ σ : K ≃ₐ[ℚ] K, σ v.1 = v.1 ∧ σ v.2 = v.2 := by
          intro σ
          obtain ⟨P', _, hP'_val⟩ := hgal_val σ P
          have h0' := hP'_val x₀ hP0
          have h1' := hP'_val x₁ hP1
          have hP'eq : P' = P := (huniq P' ⟨
            (P'.mem_fibre_iff).mpr ⟨h0'.1, by
              have hfst : P.value (j x₀) = algebraMap ℚ K u.1 := congrArg Prod.fst heq
              rw [h0'.2, hfst, σ.commutes]; rfl⟩,
            (P'.mem_fibre_iff).mpr ⟨h1'.1, by
              have hsnd : P.value (j x₁) = algebraMap ℚ K u.2 := congrArg Prod.snd heq
              rw [h1'.2, hsnd, σ.commutes]; rfl⟩⟩).trans hPP₀.symm
          exact ⟨by rw [← fibre.value_eq hS1, ← (hP'_val s₁ (fibre.valuation_le_one hS1)).2, hP'eq],
            by rw [← fibre.value_eq hS2, ← (hP'_val s₂ (fibre.valuation_le_one hS2)).2, hP'eq]⟩
        obtain ⟨v1, hv1⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr (fun σ => (hfix σ).1)
        obtain ⟨v2, hv2⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr (fun σ => (hfix σ).2)
        apply hnb_w (v1, v2)
        refine ⟨(algebraMap ℚ K).injective ?_, fun i => (algebraMap ℚ K).injective ?_⟩
        · change algebraMap ℚ K (aeval ![v1, v2] (poly w)) = algebraMap ℚ K 0
          rw [map_zero, aeval_rat_to_K, hv1, hv2]; exact hv.1
        · change algebraMap ℚ K (aeval ![v1, v2] (pderiv i (poly w))) = algebraMap ℚ K 0
          rw [map_zero, aeval_rat_to_K, hv1, hv2]; exact hv.2 i
      rcases Finset.mem_union.mp hu with h1 | h2
      · rcases Finset.mem_union.mp h1 with hB | hS
        · obtain ⟨u', hu', heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hB)
          exact (Prod.ext ((algebraMap ℚ K).injective (congrArg Prod.fst heq))
            ((algebraMap ℚ K).injective (congrArg Prod.snd heq)) : u' = u) ▸ hu'
        · obtain ⟨P, hPf, hPeq⟩ := Finset.mem_image.mp hS
          exact (hbad_l _ (hSl_mem P (Finset.mem_filter.mp hPf).1).2.2 hPeq).elim
      · obtain ⟨P, hPf, hPeq⟩ := Finset.mem_image.mp h2
        obtain ⟨hPS, hP0, hP1⟩ := Finset.mem_filter.mp hPf
        obtain ⟨hS1, hS2, hsing⟩ := hSw_mem P hPS
        exact (hbad_w _ hsing P (P.mem_fibre_value P.deg_eq_one hS1)
          (P.mem_fibre_value P.deg_eq_one hS2) hP0 hP1 hPeq).elim
    have hE_w_rat : ∀ v : ℚ × ℚ, (algebraMap ℚ K v.1, algebraMap ℚ K v.2) ∈ E_w → False := by
      intro v hv
      rcases Finset.mem_union.mp hv with h1 | h2
      · obtain ⟨P, hPf, hPeq⟩ := Finset.mem_image.mp h1
        have hsing := (hSw_mem P (Finset.mem_filter.mp hPf).1).2.2
        have hp1e : P.value js₁ = algebraMap ℚ K v.1 := congrArg Prod.fst hPeq
        have hp2e : P.value js₂ = algebraMap ℚ K v.2 := congrArg Prod.snd hPeq
        apply hnb_w v
        refine ⟨(algebraMap ℚ K).injective ?_, fun i => (algebraMap ℚ K).injective ?_⟩
        · change algebraMap ℚ K (aeval ![v.1, v.2] (poly w)) = algebraMap ℚ K 0
          rw [map_zero, aeval_rat_to_K, ← hp1e, ← hp2e]; exact hsing.1
        · change algebraMap ℚ K (aeval ![v.1, v.2] (pderiv i (poly w))) = algebraMap ℚ K 0
          rw [map_zero, aeval_rat_to_K, ← hp1e, ← hp2e]; exact hsing.2 i
      · obtain ⟨P, hPf, hPeq⟩ := Finset.mem_image.mp h2
        obtain ⟨hPS, hS1, hS2⟩ := Finset.mem_filter.mp hPf
        obtain ⟨hP0, hP1, hsing⟩ := hSl_mem P hPS
        have hvZ : v ∈ Z w := by
          have hv0 := fibre.value_eq (P.aeval_mem_fibre (pair_mem_fibre (P.mem_fibre_value P.deg_eq_one hS1) (P.mem_fibre_value P.deg_eq_one hS2)) (polyK w))
          rw [hmK_w.aeval_eq_zero, map_zero] at hv0
          apply (algebraMap ℚ K).injective
          rw [map_zero, ev_rat_eq_eval_polyK w v,
            show algebraMap ℚ K v.1 = P.value js₁ from (congrArg Prod.fst hPeq).symm,
            show algebraMap ℚ K v.2 = P.value js₂ from (congrArg Prod.snd hPeq).symm]
          exact hv0.symm
        have hv0 : eval ![algebraMap ℚ K v.1, algebraMap ℚ K v.2] (polyK w) = 0 := by
          rw [← ev_rat_eq_eval_polyK w v, show aeval ![v.1, v.2] (poly w) = 0 from hvZ, map_zero]
        have hsm : ∃ i : Fin 2, eval ![algebraMap ℚ K v.1, algebraMap ℚ K v.2] (pderiv i (polyK w)) ≠ 0 := by
          by_contra! hh; apply hnb_w v
          refine ⟨hvZ, fun i => (algebraMap ℚ K).injective ?_⟩
          have h1 := hh i; dsimp only [polyK] at h1; rw [pderiv_map_int, eval_map] at h1
          rw [map_zero, aeval_rat_to_K]; exact h1
        obtain ⟨P₀, _, huniq, _⟩ := smooth_point_unique_place hmK_w
          (degreeOf_zero_ne_zero_of_absq_deg hw_abs hw_d) _ hv0 hsm
        have hPP₀ : P = P₀ := huniq P ⟨
          (P.mem_fibre_iff).mpr ⟨hS1, congrArg Prod.fst hPeq⟩,
          (P.mem_fibre_iff).mpr ⟨hS2, congrArg Prod.snd hPeq⟩⟩
        have hfix : ∀ σ : K ≃ₐ[ℚ] K, σ (P.value jx₀) = P.value jx₀ ∧ σ (P.value jx₁) = P.value jx₁ := by
          intro σ
          obtain ⟨P', _, hP'_val⟩ := hgal_val σ P
          have h0' := hP'_val s₁ hS1
          have h1' := hP'_val s₂ hS2
          have hP'eq : P' = P := (huniq P' ⟨
            (P'.mem_fibre_iff).mpr ⟨h0'.1, by
              have hfst : P.value (j s₁) = algebraMap ℚ K v.1 := congrArg Prod.fst hPeq
              rw [h0'.2, hfst, σ.commutes]; rfl⟩,
            (P'.mem_fibre_iff).mpr ⟨h1'.1, by
              have hsnd : P.value (j s₂) = algebraMap ℚ K v.2 := congrArg Prod.snd hPeq
              rw [h1'.2, hsnd, σ.commutes]; rfl⟩⟩).trans hPP₀.symm
          exact ⟨by rw [← (hP'_val x₀ hP0).2, hP'eq], by rw [← (hP'_val x₁ hP1).2, hP'eq]⟩
        obtain ⟨u1, hu1⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr (fun σ => (hfix σ).1)
        obtain ⟨u2, hu2⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr (fun σ => (hfix σ).2)
        apply hnb_l (u1, u2)
        refine ⟨(algebraMap ℚ K).injective ?_, fun i => (algebraMap ℚ K).injective ?_⟩
        · change algebraMap ℚ K (aeval ![u1, u2] (poly l)) = algebraMap ℚ K 0
          rw [map_zero, aeval_rat_to_K, hu1, hu2]; exact hsing.1
        · change algebraMap ℚ K (aeval ![u1, u2] (pderiv i (poly l))) = algebraMap ℚ K 0
          rw [map_zero, aeval_rat_to_K, hu1, hu2]; exact hsing.2 i
    refine ⟨?_, ?_⟩
    · intro u hu
      refine ⟨hB_mem u hu, ?_⟩
      change aeval ![u.1, u.2] (poly p.1) = 0
      apply (algebraMap ℚ K).injective; rw [map_zero]
      have hu0 : eval ![algebraMap ℚ K u.1, algebraMap ℚ K u.2] (polyK l) = 0 := by
        rw [← ev_rat_eq_eval_polyK l u, show aeval ![u.1, u.2] (poly l) = 0 from hB_mem u hu, map_zero]
      obtain ⟨P, hP⟩ := hmK_l.toIsIrreducibleEquation.exists_mem_fibre hu0
      have hP0 : P ∈ fibre K jx₀ (algebraMap ℚ K u.1) := by simpa using hP 0
      have hP1 : P ∈ fibre K jx₁ (algebraMap ℚ K u.2) := by simpa using hP 1
      have hp1 := hp_ord_B u hu P ⟨hP0, hP1⟩
      have ha_le : P.1 (j aF) ≤ 1 := by
        rw [ha_ev_j]; exact fibre.valuation_le_one (P.aeval_mem_fibre (pair_mem_fibre (hP0) (hP1)) _)
      have hp0_lt : P.1 (j (aeval ![x₀, x₁] p₀)) < 1 := by
        rw [hp₀, show aF ^ (k₁ + k) * bwF = aF ^ k₁ * (aF ^ k * bwF) by rw [pow_add]; ring,
          map_mul, map_pow, map_mul, map_pow]
        calc P.1 (j aF) ^ k₁ * P.1 (j (aF ^ k * bwF))
            ≤ 1 * P.1 (j (aF ^ k * bwF)) := mul_le_mul' (pow_le_one' ha_le _) le_rfl
          _ < 1 := by simpa using P.valuation_lt_one_of_ord_pos (lt_of_lt_of_le zero_lt_one hp1)
      have hv0 := P.value_eq_zero hp0_lt
      rw [ha_ev_j, fibre.value_eq (P.aeval_mem_fibre (pair_mem_fibre (hP0) (hP1)) _)] at hv0
      have hp0_ev := hev_p (algebraMap ℚ K u.1, algebraMap ℚ K u.2) 0
      change eval ![algebraMap ℚ K u.1, algebraMap ℚ K u.2] (MvPolynomial.map (algebraMap ℚ K) p₀) =
        algebraMap ℚ K cp * ev p.1 (algebraMap ℚ K u.1, algebraMap ℚ K u.2) at hp0_ev
      rw [hp0_ev] at hv0
      have : ev p.1 (algebraMap ℚ K u.1, algebraMap ℚ K u.2) = 0 := (mul_eq_zero.mp hv0).resolve_left hcpK
      rw [aeval_rat_to_K]; exact this
    · have hX_l : {u : ℚ × ℚ | u ∈ excSet l p ∧ u ∉ B} = ∅ := by
        ext u; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
        rintro ⟨huZ, hup0⟩
        by_contra huB
        have ha_ne : aeval ![u.1, u.2] a ≠ 0 := fun hz => huB (hE_l_rat u ((ha_rat u).mp hz))
        have hu0 : eval ![algebraMap ℚ K u.1, algebraMap ℚ K u.2] (polyK l) = 0 := by
          rw [← ev_rat_eq_eval_polyK l u, show aeval ![u.1, u.2] (poly l) = 0 from huZ, map_zero]
        obtain ⟨P, hP⟩ := hmK_l.toIsIrreducibleEquation.exists_mem_fibre hu0
        have hP0 : P ∈ fibre K jx₀ (algebraMap ℚ K u.1) := by simpa using hP 0
        have hP1 : P ∈ fibre K jx₁ (algebraMap ℚ K u.2) := by simpa using hP 1
        have hnotB : ¬ ∃ u' ∈ B, P ∈ fibre K jx₀ (algebraMap ℚ K u'.1) ∧ P ∈ fibre K jx₁ (algebraMap ℚ K u'.2) := by
          rintro ⟨u', hu', h0', h1'⟩
          have e0 := (algebraMap ℚ K).injective (fibre.unique h0' hP0)
          have e1 := (algebraMap ℚ K).injective (fibre.unique h1' hP1)
          exact huB (Prod.ext e0 e1 ▸ hu')
        have ⟨hS1, hS2⟩ := (hpoles_iff P (fibre.valuation_le_one hP0) (fibre.valuation_le_one hP1)).mpr hnotB
        have hv_rat : ∃ v : ℚ × ℚ, P.value js₁ = algebraMap ℚ K v.1 ∧ P.value js₂ = algebraMap ℚ K v.2 := by
          have hsm : ∃ i : Fin 2, eval ![algebraMap ℚ K u.1, algebraMap ℚ K u.2] (pderiv i (polyK l)) ≠ 0 := by
            by_contra! hh; apply hnb_l u
            refine ⟨huZ, fun i => (algebraMap ℚ K).injective ?_⟩
            have h1 := hh i; dsimp only [polyK] at h1; rw [pderiv_map_int, eval_map] at h1
            rw [map_zero, aeval_rat_to_K]; exact h1
          obtain ⟨P₀, _, huniq, _⟩ := smooth_point_unique_place hmK_l
            (degreeOf_zero_ne_zero_of_absq_deg hl_abs hl_d) _ hu0 hsm
          have hPP₀ : P = P₀ := huniq P ⟨hP0, hP1⟩
          have hfix : ∀ (σ : K ≃ₐ[ℚ] K), σ (P.value js₁) = P.value js₁ ∧ σ (P.value js₂) = P.value js₂ := by
            intro σ
            obtain ⟨P', _, hP'_val⟩ := hgal_val σ P
            have h0' := (hP'_val x₀ (fibre.valuation_le_one hP0))
            have h1' := (hP'_val x₁ (fibre.valuation_le_one hP1))
            have hP'eq : P' = P := (huniq P' ⟨
              (P'.mem_fibre_iff).mpr ⟨h0'.1, by
                rw [h0'.2, fibre.value_eq hP0, σ.commutes]; rfl⟩,
              (P'.mem_fibre_iff).mpr ⟨h1'.1, by
                rw [h1'.2, fibre.value_eq hP1, σ.commutes]; rfl⟩⟩).trans hPP₀.symm
            exact ⟨by rw [← (hP'_val s₁ hS1).2, hP'eq], by rw [← (hP'_val s₂ hS2).2, hP'eq]⟩
          obtain ⟨v1, hv1⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr (fun σ => (hfix σ).1)
          obtain ⟨v2, hv2⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr (fun σ => (hfix σ).2)
          exact ⟨(v1, v2), hv1.symm, hv2.symm⟩
        obtain ⟨v, hv1, hv2⟩ := hv_rat
        have hbw_ne : aeval ![v.1, v.2] bw ≠ 0 := fun hz => hE_w_rat v ((hbw_rat v).mp hz)
        have hv0 := fibre.value_eq (P.aeval_mem_fibre (pair_mem_fibre (hP0) (hP1))
          (MvPolynomial.map (algebraMap ℚ K) p₀))
        have hp0_ev := hev_p (algebraMap ℚ K u.1, algebraMap ℚ K u.2) 0
        change eval ![algebraMap ℚ K u.1, algebraMap ℚ K u.2] (MvPolynomial.map (algebraMap ℚ K) p₀) =
          algebraMap ℚ K cp * ev p.1 (algebraMap ℚ K u.1, algebraMap ℚ K u.2) at hp0_ev
        rw [hp0_ev, show ev p.1 (algebraMap ℚ K u.1, algebraMap ℚ K u.2) = 0 by
          change aeval _ (poly p.1) = 0; rw [← aeval_rat_to_K]; exact (congrArg (algebraMap ℚ K) hup0).trans (map_zero _),
          mul_zero] at hv0
        have ha_le1 : P.1 (j aF) ≤ 1 := by
          rw [ha_ev_j]
          exact fibre.valuation_le_one (P.aeval_mem_fibre (pair_mem_fibre (hP0) (hP1)) _)
        have ha_pow_le : P.1 (j aF ^ (k₁ + k)) ≤ 1 := by rw [map_pow]; exact pow_le_one' ha_le1 _
        have hbw_le1 : P.1 (j bwF) ≤ 1 := by
          rw [ha_ev_j]
          exact fibre.valuation_le_one (P.aeval_mem_fibre (pair_mem_fibre (P.mem_fibre_value P.deg_eq_one hS1) (P.mem_fibre_value P.deg_eq_one hS2)) _)
        rw [← ha_ev_j, hp₀, map_mul, map_pow,
          P.value_mul P.deg_eq_one ha_pow_le hbw_le1,
          P.value_pow P.deg_eq_one ha_le1] at hv0
        have ha0 : P.value (j aF) ≠ 0 := by
          rw [ha_ev_j, fibre.value_eq (P.aeval_mem_fibre (pair_mem_fibre (hP0) (hP1)) _)]
          intro hz; apply ha_ne; apply (algebraMap ℚ K).injective
          rw [map_zero, ← eval_map_rat_eq_map]; exact hz
        have hbw0 : P.value (j bwF) ≠ 0 := by
          rw [ha_ev_j, fibre.value_eq (P.aeval_mem_fibre (pair_mem_fibre (P.mem_fibre_value P.deg_eq_one hS1) (P.mem_fibre_value P.deg_eq_one hS2)) _), hv1, hv2]
          intro hz; apply hbw_ne; apply (algebraMap ℚ K).injective
          rw [map_zero, ← eval_map_rat_eq_map]; exact hz
        exact mul_ne_zero (pow_ne_zero _ ha0) hbw0 hv0
      have hX_w : excSet w q = ∅ := by
        ext v; simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨hvZ, hvq0⟩
        have hbw_ne : aeval ![v.1, v.2] bw ≠ 0 := fun hz => hE_w_rat v ((hbw_rat v).mp hz)
        have hv0 : eval ![algebraMap ℚ K v.1, algebraMap ℚ K v.2] (polyK w) = 0 := by
          rw [← ev_rat_eq_eval_polyK w v, show aeval ![v.1, v.2] (poly w) = 0 from hvZ, map_zero]
        obtain ⟨P, hP⟩ := hmK_w.toIsIrreducibleEquation.exists_mem_fibre hv0
        have hS1 : P ∈ fibre K js₁ (algebraMap ℚ K v.1) := by simpa using hP 0
        have hS2 : P ∈ fibre K js₂ (algebraMap ℚ K v.2) := by simpa using hP 1
        have ⟨hP0_le, hP1_le⟩ := hpoles_inv P (fibre.valuation_le_one hS1) (fibre.valuation_le_one hS2)
        have hu_rat : ∃ u : ℚ × ℚ, P.value jx₀ = algebraMap ℚ K u.1 ∧ P.value jx₁ = algebraMap ℚ K u.2 := by
          have hsm : ∃ i : Fin 2, eval ![algebraMap ℚ K v.1, algebraMap ℚ K v.2] (pderiv i (polyK w)) ≠ 0 := by
            by_contra! hh; apply hnb_w v
            refine ⟨hvZ, fun i => (algebraMap ℚ K).injective ?_⟩
            have h1 := hh i; dsimp only [polyK] at h1; rw [pderiv_map_int, eval_map] at h1
            rw [map_zero, aeval_rat_to_K]; exact h1
          obtain ⟨P₀, _, huniq, _⟩ := smooth_point_unique_place hmK_w
            (degreeOf_zero_ne_zero_of_absq_deg hw_abs hw_d) _ hv0 hsm
          have hPP₀ : P = P₀ := huniq P ⟨hS1, hS2⟩
          have hfix : ∀ (σ : K ≃ₐ[ℚ] K), σ (P.value jx₀) = P.value jx₀ ∧ σ (P.value jx₁) = P.value jx₁ := by
            intro σ
            obtain ⟨P', _, hP'_val⟩ := hgal_val σ P
            have h0' := hP'_val s₁ (fibre.valuation_le_one hS1)
            have h1' := hP'_val s₂ (fibre.valuation_le_one hS2)
            have hP'eq : P' = P := (huniq P' ⟨
              (P'.mem_fibre_iff).mpr ⟨h0'.1, by
                rw [h0'.2, fibre.value_eq hS1, σ.commutes]; rfl⟩,
              (P'.mem_fibre_iff).mpr ⟨h1'.1, by
                rw [h1'.2, fibre.value_eq hS2, σ.commutes]; rfl⟩⟩).trans hPP₀.symm
            exact ⟨by rw [← (hP'_val x₀ hP0_le).2, hP'eq], by rw [← (hP'_val x₁ hP1_le).2, hP'eq]⟩
          obtain ⟨u1, hu1⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr (fun σ => (hfix σ).1)
          obtain ⟨u2, hu2⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr (fun σ => (hfix σ).2)
          exact ⟨(u1, u2), hu1.symm, hu2.symm⟩
        obtain ⟨u, hu1, hu2⟩ := hu_rat
        have hu_notB : u ∉ B := fun hB => by
          have ⟨hns, _, _⟩ := hpoles_B u hB P ⟨
            (P.mem_fibre_iff).mpr ⟨hP0_le, hu1⟩, (P.mem_fibre_iff).mpr ⟨hP1_le, hu2⟩⟩
          exact hns ⟨fibre.valuation_le_one hS1, fibre.valuation_le_one hS2⟩
        have ha_ne : aeval ![u.1, u.2] a ≠ 0 := fun hz => hu_notB (hE_l_rat u ((ha_rat u).mp hz))
        have hq0v := fibre.value_eq (P.aeval_mem_fibre (pair_mem_fibre (hS1) (hS2))
          (MvPolynomial.map (algebraMap ℚ K) q₀))
        have hq0_ev := hev_q (algebraMap ℚ K v.1, algebraMap ℚ K v.2) 0
        change eval ![algebraMap ℚ K v.1, algebraMap ℚ K v.2] (MvPolynomial.map (algebraMap ℚ K) q₀) =
          algebraMap ℚ K cq * ev q.1 (algebraMap ℚ K v.1, algebraMap ℚ K v.2) at hq0_ev
        rw [hq0_ev, show ev q.1 (algebraMap ℚ K v.1, algebraMap ℚ K v.2) = 0 by
          change aeval _ (poly q.1) = 0; rw [← aeval_rat_to_K]; exact (congrArg (algebraMap ℚ K) hvq0).trans (map_zero _),
          mul_zero] at hq0v
        have hbw_le1 : P.1 (j bwF) ≤ 1 := by
          rw [ha_ev_j]
          exact fibre.valuation_le_one (P.aeval_mem_fibre (pair_mem_fibre (hS1) (hS2)) _)
        have hbw_pow_le : P.1 (j bwF ^ k₂) ≤ 1 := by rw [map_pow]; exact pow_le_one' hbw_le1 _
        have ha_le1 : P.1 (j aF) ≤ 1 := by
          rw [ha_ev_j]
          exact fibre.valuation_le_one (P.aeval_mem_fibre (pair_mem_fibre (P.mem_fibre_value P.deg_eq_one hP0_le) (P.mem_fibre_value P.deg_eq_one hP1_le)) _)
        rw [← ha_ev_j, hq₀, map_mul, map_pow,
          P.value_mul P.deg_eq_one hbw_pow_le ha_le1,
          P.value_pow P.deg_eq_one hbw_le1] at hq0v
        have hbw0 : P.value (j bwF) ≠ 0 := by
          rw [ha_ev_j, fibre.value_eq (P.aeval_mem_fibre (pair_mem_fibre (hS1) (hS2)) _)]
          intro hz; apply hbw_ne; apply (algebraMap ℚ K).injective
          rw [map_zero, ← eval_map_rat_eq_map]; exact hz
        have ha0 : P.value (j aF) ≠ 0 := by
          rw [ha_ev_j, fibre.value_eq (P.aeval_mem_fibre (pair_mem_fibre (P.mem_fibre_value P.deg_eq_one hP0_le) (P.mem_fibre_value P.deg_eq_one hP1_le)) _), hu1, hu2]
          intro hz; apply ha_ne; apply (algebraMap ℚ K).injective
          rw [map_zero, ← eval_map_rat_eq_map]; exact hz
        exact mul_ne_zero (pow_ne_zero _ hbw0) ha0 hq0v
      rw [hX_l, hX_w]

end Conjectures.CenterManuscripts.NodeAlg