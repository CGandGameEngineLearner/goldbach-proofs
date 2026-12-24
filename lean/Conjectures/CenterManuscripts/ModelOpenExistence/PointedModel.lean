import Mathlib
import Conjectures.CenterManuscripts.ModelOpenExistence.RatPlace
import Conjectures.CenterManuscripts.ModelPaddedExistence.ToWeierstrass
import Conjectures.CenterManuscripts.PointedBirationalGenus
import Conjectures.CenterManuscripts.FieldPolePrincipalParts
import Conjectures.CenterManuscripts.FieldPoleAlternatives
import Conjectures.CenterManuscripts.FieldPoleCubicGenerators
import Conjectures.CenterManuscripts.PointedBirationalSimple
import Conjectures.CenterManuscripts.PointedBirationalCubic
import Conjectures.CenterManuscripts.PointedBirationalTransport
import Conjectures.CenterManuscripts.PointedChartEncode

noncomputable section

namespace Conjectures.CenterManuscripts.ModelOpenExistencePointed

open Conjectures.CenterManuscripts.ModelPaddedExistenceCore
open Conjectures.CenterManuscripts.ModelPaddedExistenceToWeierstrass
open MvPolynomial

private lemma algHom_aeval_pm {k S₁ S₂ : Type*} [CommSemiring k] [CommSemiring S₁] [CommSemiring S₂]
    [Algebra k S₁] [Algebra k S₂] {σ : Type*} (f : S₁ →ₐ[k] S₂) (g : σ → S₁)
    (p : MvPolynomial σ k) : f (aeval g p) = aeval (f ∘ g) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]
private lemma exists_rat_avoiding (bad_vals : Finset ℚ) : ∃ c : ℚ, c ∉ bad_vals := by
  by_contra h
  push_neg at h
  exact Set.infinite_univ (bad_vals.finite_toSet.subset (fun x _ => h x))

private lemma pole_count_le_finrank {F : Type} [Field F] [Algebra ℚ F]
    {t : F} (ht_tr : Transcendental ℚ t)
    {d : ℕ} (hfin : Module.finrank (IntermediateField.adjoin ℚ ({t} : Set F)) F ≤ d)
    (hfd : FiniteDimensional (IntermediateField.adjoin ℚ ({t} : Set F)) F)
    {r : ℕ} (P : Fin r → RatPlace F)
    (ht_pole : ∀ i : Fin r, t ∉ (P i).v)
    (f : Fin r → F)
    (hf_mem : ∀ i j : Fin r, f i ∈ (P j).v)
    (hf_delta : ∀ i j : Fin r, (P j).res ⟨f i, hf_mem i j⟩ = if i = j then 1 else 0) :
    r ≤ d := by
  classical
  let L_t := IntermediateField.adjoin ℚ ({t} : Set F)
  have hli : LinearIndependent L_t f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push_neg at hne
    -- Represent each c i ∈ ℚ(t) as aeval t (num i) / aeval t (den i) with den i ≠ 0.
    have hrep : ∀ i : Fin r, ∃ p q : Polynomial ℚ,
        q ≠ 0 ∧ (c i : F) = Polynomial.aeval t p / Polynomial.aeval t q := by
      intro i
      have hmem : (c i : F) ∈ IntermediateField.adjoin ℚ (Set.range (fun _ : Unit => t)) := by
        simp [Set.range_const]
      obtain ⟨pM, qM, hdiv⟩ :=
        (IntermediateField.mem_adjoin_range_iff ℚ (fun _ : Unit => t) (c i : F)).mp hmem
      by_cases hqM : MvPolynomial.aeval (fun _ : Unit => t) qM = 0
      · refine ⟨0, 1, one_ne_zero, ?_⟩
        rw [hdiv, hqM, div_zero, map_zero, zero_div]
      · let eU : MvPolynomial Unit ℚ →ₐ[ℚ] Polynomial ℚ :=
          MvPolynomial.aeval (fun _ : Unit => (Polynomial.X : Polynomial ℚ))
        let p := eU pM
        let q := eU qM
        have haev : ∀ g : MvPolynomial Unit ℚ,
            MvPolynomial.aeval (fun _ : Unit => t) g = Polynomial.aeval t (eU g) := by
          intro g
          induction g using MvPolynomial.induction_on with
          | C a => simp [eU]
          | add g1 g2 h1 h2 => simp [map_add, h1, h2]
          | mul_X g1 u h1 =>
            cases u
            simp [eU, map_mul, h1]
        have hq_ne : q ≠ 0 := by
          intro hq0
          apply hqM
          rw [haev]
          change Polynomial.aeval t q = 0
          rw [hq0, map_zero]
        refine ⟨p, q, hq_ne, ?_⟩
        rw [← haev pM, ← haev qM]
        exact hdiv
    choose num den hden_ne hcreps using hrep
    let Q : Polynomial ℚ := ∏ j : Fin r, den j
    have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hden_ne j
    have haev_ne : ∀ q : Polynomial ℚ, q ≠ 0 → Polynomial.aeval t q ≠ 0 :=
      fun q hq h0 => ht_tr ⟨q, hq, h0⟩
    let p : Fin r → Polynomial ℚ := fun i => num i * ∏ j ∈ Finset.univ.erase i, den j
    have hp_sum : ∑ i : Fin r, Polynomial.aeval t (p i) * f i = 0 := by
      have hmul : Polynomial.aeval t Q * (∑ i : Fin r, (c i : F) * f i) = 0 := by
        rw [show (∑ i : Fin r, (c i : F) * f i) = 0 from hc, mul_zero]
      rw [Finset.mul_sum] at hmul
      rw [← hmul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcreps i]
      have hQ_eq : Q = den i * ∏ j ∈ Finset.univ.erase i, den j :=
        (Finset.mul_prod_erase Finset.univ den (Finset.mem_univ i)).symm
      have hden_ev : Polynomial.aeval t (den i) ≠ 0 := haev_ne (den i) (hden_ne i)
      dsimp only [p]
      rw [hQ_eq, map_mul, map_mul]
      field_simp [hden_ev]
    have hp_nz : ∃ i : Fin r, p i ≠ 0 := by
      obtain ⟨i, hi⟩ := hne
      refine ⟨i, mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ => hden_ne j)⟩
      intro hnum0
      apply hi
      apply Subtype.ext
      rw [hcreps i, hnum0, map_zero, zero_div]
      rfl
    let M : ℕ := Finset.univ.sup (fun i => (p i).natDegree)
    obtain ⟨i0, hi0_ne, hi0_deg⟩ : ∃ i0 : Fin r, p i0 ≠ 0 ∧ (p i0).natDegree = M := by
      have hne_set : (Finset.univ.filter (fun i : Fin r => p i ≠ 0)).Nonempty := by
        obtain ⟨i, hi⟩ := hp_nz
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      obtain ⟨i0, hi0_mem, hi0_max⟩ :=
        Finset.exists_max_image _ (fun i => (p i).natDegree) hne_set
      have hi0_ne : p i0 ≠ 0 := (Finset.mem_filter.mp hi0_mem).2
      refine ⟨i0, hi0_ne, le_antisymm (Finset.le_sup (f := fun i => (p i).natDegree) (Finset.mem_univ i0)) ?_⟩
      apply Finset.sup_le
      intro j _
      by_cases hj : p j = 0
      · simp [hj]
      · exact hi0_max j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    have ht_ne : t ≠ 0 := fun h0 => ht_tr (h0 ▸ isAlgebraic_zero)
    have hti_mem : t⁻¹ ∈ (P i0).v := (P i0).inv_mem_of_not_mem (ht_pole i0)
    have hti_zero : (P i0).res ⟨t⁻¹, hti_mem⟩ = 0 := (P i0).res_inv_zero_of_not_mem (ht_pole i0)
    -- Express aeval t (p i) * (t⁻¹)^M as a polynomial in t⁻¹ of degree ≤ M.
    have hscaled_mem : ∀ i : Fin r,
        Polynomial.aeval t (p i) * (t⁻¹) ^ M ∈ (P i0).v ∧
        (P i0).res ⟨Polynomial.aeval t (p i) * (t⁻¹) ^ M, by
          have hdeg_le : (p i).natDegree ≤ M :=
            Finset.le_sup (f := fun j => (p j).natDegree) (Finset.mem_univ i)
          have hexp : Polynomial.aeval t (p i) * (t⁻¹) ^ M =
              ∑ k ∈ Finset.range (M + 1), algebraMap ℚ F ((p i).coeff k) * (t⁻¹) ^ (M - k) := by
            rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg_le), Finset.sum_mul]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk_le : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [Algebra.smul_def, mul_assoc]
            congr 1
            have hM : M = k + (M - k) := (Nat.add_sub_of_le hk_le).symm
            conv_lhs => rw [hM, pow_add]
            rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht_ne, one_pow, one_mul]
          rw [hexp]
          exact Subalgebra.sum_mem _ fun k _ =>
            (P i0).v.mul_mem ((P i0).v.algebraMap_mem _) ((P i0).v.pow_mem hti_mem _)⟩ =
        (p i).coeff M := by
      intro i
      have hdeg_le : (p i).natDegree ≤ M :=
        Finset.le_sup (f := fun j => (p j).natDegree) (Finset.mem_univ i)
      have hexp : Polynomial.aeval t (p i) * (t⁻¹) ^ M =
          ∑ k ∈ Finset.range (M + 1), algebraMap ℚ F ((p i).coeff k) * (t⁻¹) ^ (M - k) := by
        rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg_le), Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk_le : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [Algebra.smul_def, mul_assoc]
        congr 1
        have hM : M = k + (M - k) := (Nat.add_sub_of_le hk_le).symm
        conv_lhs => rw [hM, pow_add]
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht_ne, one_pow, one_mul]
      have hmem_i : Polynomial.aeval t (p i) * (t⁻¹) ^ M ∈ (P i0).v := by
        rw [hexp]
        exact Subalgebra.sum_mem _ fun k _ =>
          (P i0).v.mul_mem ((P i0).v.algebraMap_mem _) ((P i0).v.pow_mem hti_mem _)
      refine ⟨hmem_i, ?_⟩
      have hsub_eq : (⟨Polynomial.aeval t (p i) * (t⁻¹) ^ M, hmem_i⟩ : (P i0).v) =
          ∑ k ∈ Finset.range (M + 1),
            algebraMap ℚ (P i0).v ((p i).coeff k) * (⟨t⁻¹, hti_mem⟩ : (P i0).v) ^ (M - k) := by
        apply Subtype.ext
        change Polynomial.aeval t (p i) * (t⁻¹) ^ M = ((P i0).v).val
          (∑ k ∈ Finset.range (M + 1),
            algebraMap ℚ (P i0).v ((p i).coeff k) * (⟨t⁻¹, hti_mem⟩ : (P i0).v) ^ (M - k))
        rw [map_sum]
        simpa using hexp
      rw [hsub_eq, map_sum]
      rw [Finset.sum_eq_single M]
      · simp [AlgHom.commutes]
      · intro k hk hneM
        have hk_lt : k < M := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hneM
        have hpos : M - k ≠ 0 := by omega
        rw [map_mul, map_pow, hti_zero, zero_pow hpos, mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self M)) h
    have htotal : (∑ i : Fin r,
        (⟨Polynomial.aeval t (p i) * (t⁻¹) ^ M, (hscaled_mem i).1⟩ : (P i0).v) *
          ⟨f i, hf_mem i i0⟩) = 0 := by
      apply Subtype.ext
      change ((P i0).v).val (∑ i : Fin r,
          (⟨Polynomial.aeval t (p i) * (t⁻¹) ^ M, (hscaled_mem i).1⟩ : (P i0).v) *
            ⟨f i, hf_mem i i0⟩) = 0
      rw [map_sum]
      simp only [Subalgebra.coe_val, Subalgebra.coe_mul]
      calc
        ∑ i : Fin r, (Polynomial.aeval t (p i) * (t⁻¹) ^ M) * f i
            = (t⁻¹) ^ M * ∑ i : Fin r, Polynomial.aeval t (p i) * f i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [hp_sum, mul_zero]
    have hres := congrArg (P i0).res htotal
    rw [map_sum, map_zero] at hres
    have hres' : (p i0).coeff M = 0 := by
      rw [Finset.sum_eq_single i0] at hres
      · rw [map_mul, (hscaled_mem i0).2, hf_delta i0 i0] at hres
        simpa using hres
      · intro i _ hne_i
        rw [map_mul, hf_delta i i0, if_neg hne_i, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i0) h
    rw [← hi0_deg] at hres'
    exact (Polynomial.leadingCoeff_ne_zero.mpr hi0_ne) hres'
  have hcard : Fintype.card (Fin r) ≤ Module.finrank L_t F := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  exact hcard.trans hfin

private lemma finrank_le_of_biv_rel {F : Type} [Field F] [Algebra ℚ F]
    {x y : F} {f : QP} (hf_ne : f ≠ 0) (hf_xy : aeval ![x, y] f = 0)
    (hgen : IntermediateField.adjoin ℚ ({x, y} : Set F) = ⊤)
    {c : ℚ} (ht_tr : Transcendental ℚ (x + algebraMap ℚ F c * y)) :
    let t : F := x + algebraMap ℚ F c * y
    let L_t := IntermediateField.adjoin ℚ ({t} : Set F)
    FiniteDimensional L_t F ∧ Module.finrank L_t F ≤ f.totalDegree := by
  classical
  intro t L_t
  -- Shear f to g(T, Y) = f(T - c Y, Y): g(t, y) = f(x, y) = 0 and g.totalDegree ≤ f.totalDegree.
  let g : QP := aeval ![X 0 - C c * X 1, X 1] f
  have hg_ne : g ≠ 0 := by
    intro hg0
    apply hf_ne
    have hback : aeval ![X 0 + C c * X 1, X 1] g = f := by
      dsimp only [g]
      rw [algHom_aeval_pm]
      have hev : (aeval ![X 0 + C c * X 1, X 1] : QP →ₐ[ℚ] QP) ∘ ![X 0 - C c * X 1, X 1] = MvPolynomial.X := by
        funext i; fin_cases i <;> simp
      rw [hev, aeval_X_left]; rfl
    rw [← hback, hg0, map_zero]
  have hg_deg : g.totalDegree ≤ f.totalDegree := by
    have h1 : (X 0 - C c * X 1 : QP).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans (by simp)))
    have h2 : (X 1 : QP).totalDegree ≤ 1 := by simp
    dsimp only [g]
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
    have hsum_deg : ∀ (s : Finset (Fin 2 →₀ ℕ)) (h : (Fin 2 →₀ ℕ) → QP),
        (∑ m ∈ s, h m).totalDegree ≤ s.sup (fun m => (h m).totalDegree) := by
      intro s h
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sup_insert]
        exact (totalDegree_add _ _).trans (max_le_max_left _ ih)
    refine (hsum_deg _ _).trans (Finset.sup_le fun m hm => ?_)
    rw [monomial_eq, map_mul, aeval_C, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
      map_mul, map_pow, map_pow, aeval_X, aeval_X]
    have hdm : m 0 + m 1 ≤ f.totalDegree := by simpa [fin2_finsupp_sum] using le_totalDegree hm
    have hd0 : ((X 0 - C c * X 1 : QP) ^ m 0).totalDegree ≤ m 0 :=
      (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m 0) h1)
    have hd1 : ((X 1 : QP) ^ m 1).totalDegree ≤ m 1 :=
      (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m 1) h2)
    have hmul1 : (C (f.coeff m) * ((X 0 - C c * X 1 : QP) ^ m 0 * (X 1 : QP) ^ m 1)).totalDegree ≤
        (C (f.coeff m) : QP).totalDegree + ((X 0 - C c * X 1 : QP) ^ m 0 * (X 1 : QP) ^ m 1).totalDegree :=
      totalDegree_mul _ _
    have hmul2 : ((X 0 - C c * X 1 : QP) ^ m 0 * (X 1 : QP) ^ m 1).totalDegree ≤
        ((X 0 - C c * X 1 : QP) ^ m 0).totalDegree + ((X 1 : QP) ^ m 1).totalDegree :=
      totalDegree_mul _ _
    rw [totalDegree_C] at hmul1
    change (C (f.coeff m) * ((X 0 - C c * X 1 : QP) ^ m 0 * (X 1 : QP) ^ m 1)).totalDegree ≤ f.totalDegree
    omega
  have hg_ty : aeval ![t, y] g = 0 := by
    dsimp only [g]
    rw [algHom_aeval_pm]
    have heq : (aeval ![t, y] : QP →ₐ[ℚ] F) ∘ ![X 0 - C c * X 1, X 1] = ![x, y] := by
      funext i; fin_cases i
      · simp [t]
      · simp
    simpa only [heq] using hf_xy
  -- Convert g to a polynomial P ∈ L_t[Y] of degree ≤ g.totalDegree with aeval y P = 0 and P ≠ 0.
  let toPoly : QP ≃ₐ[ℚ] Polynomial (Polynomial ℚ) :=
    (Polynomial.Bivariate.equivMvPolynomial (R := ℚ)).symm
  have htoPoly_X0 : toPoly (X 0) = Polynomial.C Polynomial.X := by
    apply toPoly.symm.injective
    simp [toPoly, Polynomial.Bivariate.equivMvPolynomial_C_X]
  have htoPoly_X1 : toPoly (X 1) = Polynomial.X := by
    apply toPoly.symm.injective
    simp [toPoly, Polynomial.Bivariate.equivMvPolynomial_X]
  have htoPoly_C : ∀ a : ℚ, toPoly (C a) = Polynomial.C (Polynomial.C a) := fun a => by
    apply toPoly.symm.injective
    simp [toPoly, Polynomial.Bivariate.equivMvPolynomial_C_C]
  let P0 : Polynomial (Polynomial ℚ) := toPoly g
  have hP0_ne : P0 ≠ 0 := by
    intro h0; exact hg_ne (toPoly.injective (h0.trans (map_zero toPoly).symm))
  have hP0_deg : P0.natDegree ≤ g.totalDegree := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have hsum : g = ∑ m ∈ g.support, C (g.coeff m) * X 0 ^ (m 0) * X 1 ^ (m 1) := by
      conv_lhs => rw [g.as_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, mul_assoc]
    change (Polynomial.lcoeff (Polynomial ℚ) k) (toPoly g) = 0
    rw [hsum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hle : m 1 ≤ g.totalDegree := by
      have h1 := le_totalDegree hm
      rw [fin2_finsupp_sum] at h1
      omega
    have hmap : toPoly (C (g.coeff m) * X 0 ^ (m 0) * X 1 ^ (m 1)) =
        Polynomial.C (Polynomial.C (g.coeff m) * Polynomial.X ^ (m 0)) * Polynomial.X ^ (m 1) := by
      simp only [map_mul, map_pow, htoPoly_C, htoPoly_X0, htoPoly_X1]
    change (toPoly (C (g.coeff m) * X 0 ^ m 0 * X 1 ^ m 1)).coeff k = 0
    rw [hmap, Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
  let tL : L_t := ⟨t, IntermediateField.subset_adjoin _ _ (Set.mem_singleton t)⟩
  let φ_t : Polynomial ℚ →+* L_t := (Polynomial.aeval tL).toRingHom
  have hφ_inj : Function.Injective φ_t := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro p hp
    by_contra hpne
    apply ht_tr
    refine ⟨p, hpne, ?_⟩
    have hval : (Polynomial.aeval tL p : F) = 0 := congrArg Subtype.val hp
    have hcoe : ∀ q : Polynomial ℚ, (Polynomial.aeval tL q : F) = Polynomial.aeval t q := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q1 q2 h1 h2 => simp [map_add, h1, h2]
      | monomial n a => simp [tL]
    rw [← hcoe p]
    exact hval
  let P : Polynomial L_t := P0.map φ_t
  have hP_ne : P ≠ 0 := by
    intro h0
    apply hP0_ne
    exact Polynomial.map_injective φ_t hφ_inj (h0.trans (Polynomial.map_zero φ_t).symm)
  have hP_deg : P.natDegree ≤ g.totalDegree :=
    Polynomial.natDegree_map_le.trans hP0_deg
  have hP_eval : Polynomial.aeval y P = 0 := by
    have hrel : ∀ q : QP, Polynomial.aeval y ((toPoly q).map φ_t) = aeval ![t, y] q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C a =>
        rw [htoPoly_C, Polynomial.map_C, Polynomial.aeval_C]
        change (algebraMap L_t F) (Polynomial.aeval tL (Polynomial.C a)) = aeval ![t, y] (C a)
        simp
      | add q1 q2 h1 h2 =>
        simp [map_add, Polynomial.map_add, h1, h2]
      | mul_X q1 i h1 =>
        fin_cases i
        · rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, map_mul, htoPoly_X0,
            Polynomial.map_mul, Polynomial.map_C, map_mul, h1, Polynomial.aeval_C, map_mul]
          dsimp only [φ_t, tL]
          simp
        · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, map_mul, htoPoly_X1,
            Polynomial.map_mul, Polynomial.map_X, map_mul, h1, Polynomial.aeval_X]
          simp
    exact (hrel g).trans hg_ty
  have hy_int : IsIntegral L_t y := isAlgebraic_iff_isIntegral.mp ⟨P, hP_ne, hP_eval⟩
  have hF_eq : IntermediateField.adjoin L_t ({y} : Set F) = ⊤ := by
    apply top_unique
    intro z _
    have hz : z ∈ IntermediateField.adjoin ℚ ({x, y} : Set F) := by rw [hgen]; trivial
    have hle : IntermediateField.adjoin ℚ ({x, y} : Set F) ≤
        (IntermediateField.adjoin L_t ({y} : Set F)).restrictScalars ℚ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro w (hw | hw)
      · rw [hw]
        have hx_eq : x = (tL : F) - algebraMap ℚ F c * y := by dsimp only [tL, t]; ring
        change x ∈ IntermediateField.adjoin L_t ({y} : Set F)
        rw [hx_eq]
        refine IntermediateField.sub_mem _ ?_ ?_
        · exact (IntermediateField.adjoin L_t ({y} : Set F)).algebraMap_mem tL
        · rw [IsScalarTower.algebraMap_apply ℚ L_t F c]
          exact IntermediateField.mul_mem _
            ((IntermediateField.adjoin L_t ({y} : Set F)).algebraMap_mem (algebraMap ℚ L_t c))
            (IntermediateField.subset_adjoin _ _ (Set.mem_singleton y))
      · rw [hw]
        exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton y)
    exact hle hz
  have hfd_adj : FiniteDimensional L_t (IntermediateField.adjoin L_t ({y} : Set F)) :=
    IntermediateField.adjoin.finiteDimensional hy_int
  have hfin_adj : Module.finrank L_t (IntermediateField.adjoin L_t ({y} : Set F)) =
      (minpoly L_t y).natDegree :=
    IntermediateField.adjoin.finrank hy_int
  let eTop : (IntermediateField.adjoin L_t ({y} : Set F)) ≃ₗ[L_t] F :=
    ((IntermediateField.equivOfEq hF_eq).trans IntermediateField.topEquiv).toLinearEquiv
  refine ⟨eTop.finiteDimensional, ?_⟩
  rw [← eTop.finrank_eq, hfin_adj]
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd L_t y hP_eval) hP_ne).trans (hP_deg.trans hg_deg)

private lemma mkMap_of_Chart (C : PT25.Chart ℚ) :
    ∃ (N : ℚ) (p : M), 0 < N ∧
      rat p.1 = MvPolynomial.C N * C.den ∧
      rat p.2.1 = MvPolynomial.C N * C.num 0 ∧
      rat p.2.2 = MvPolynomial.C N * C.num 1 :=
  mkMap_of_QP C.den (C.num 0) (C.num 1)

set_option maxHeartbeats 2000000 in
theorem pointed_to_short_weierstrass {l : L} (hl_one : one l)
    (hl_nbad : ∀ u, ¬ bad l u) {u0 : ℚ × ℚ} (hu0 : u0 ∈ Z l) :
    ∃ (E : L) (ce a b : ℚ) (p q : M),
      0 < ce ∧
      rat E = MvPolynomial.C ce *
        (MvPolynomial.X 1 ^ 2 - (MvPolynomial.X 0 ^ 3 + MvPolynomial.C a * MvPolynomial.X 0 +
          MvPolynomial.C b)) ∧
      one E ∧ (poly E).totalDegree = 3 ∧ 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 ∧
      iso l E p q ∧
      (X l p).ncard ≤ (X E q).ncard + 1 ∧
      (X E q).ncard + 1 ≤ (X l p).ncard + (poly l).totalDegree := by
  classical
  -- Step 1: Encode l over ℚ (a_K = 0, minpoly = [0, 1]) and invoke the PointedBirational pipeline.
  let p_enc : List (List ℚ × ℕ × ℕ) := l.map (fun t => ([((t.1 : ℚ))], t.2.1, t.2.2))
  have hval0 : minpoly ℚ (0 : ℚ) =
      (([0, 1] : List ℚ).zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X ^ t.2)).sum ∧
      Algebra.adjoin ℚ ({(0 : ℚ)} : Set ℚ) = ⊤ := by
    constructor
    · rw [minpoly.eq_X_sub_C' (0 : ℚ)]
      simp [List.zipIdx]
    · apply top_unique; intro q _; exact Subalgebra.algebraMap_mem _ q
  have hH_eq : ((p_enc.map (fun t =>
      MvPolynomial.C (Polynomial.aeval (0 : ℚ)
        ((t.1.zipIdx.map (fun s => Polynomial.C s.1 * Polynomial.X ^ s.2)).sum)) *
      MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum : QP) = rat l := by
    unfold rat poly p_enc
    rw [map_list_sum, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    simp [List.zipIdx, map_mul, map_pow]
  have hAbs : Irreducible (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ))
      ((p_enc.map (fun t =>
        MvPolynomial.C (Polynomial.aeval (0 : ℚ)
          ((t.1.zipIdx.map (fun s => Polynomial.C s.1 * Polynomial.X ^ s.2)).sum)) *
        MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum : QP)) := by
    rw [hH_eq]
    have hcomp : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K := Subsingleton.elim _ _
    have : MvPolynomial.map (algebraMap ℚ K) (rat l) = extK l := by
      unfold rat extK; rw [MvPolynomial.map_map, hcomp]
    rw [this]; exact hl_one.1
  have hZ_eq : ∀ u : ℚ × ℚ,
      ((p_enc.map (fun t => Polynomial.aeval (0 : ℚ)
        ((t.1.zipIdx.map (fun s => Polynomial.C s.1 * Polynomial.X ^ s.2)).sum) *
        u.1 ^ t.2.1 * u.2 ^ t.2.2)).sum = 0) ↔ u ∈ Z l := by
    intro u
    have hsum : ((p_enc.map (fun t => Polynomial.aeval (0 : ℚ)
        ((t.1.zipIdx.map (fun s => Polynomial.C s.1 * Polynomial.X ^ s.2)).sum) *
        u.1 ^ t.2.1 * u.2 ^ t.2.2)).sum) = MvPolynomial.aeval ![u.1, u.2] (rat l) := by
      rw [← hH_eq, map_list_sum, List.map_map]
      congr 1
      dsimp only [p_enc]
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun t _ => ?_
      simp [map_mul, map_pow, aeval_C, aeval_X]
    rw [hsum, rat_eval]
    rfl
  have hSm : ∀ u : ℚ × ℚ,
      ((p_enc.map (fun t => Polynomial.aeval (0 : ℚ)
        ((t.1.zipIdx.map (fun s => Polynomial.C s.1 * Polynomial.X ^ s.2)).sum) *
        u.1 ^ t.2.1 * u.2 ^ t.2.2)).sum = 0) →
      ∃ i : Fin 2, MvPolynomial.aeval ![u.1, u.2]
        (MvPolynomial.pderiv i ((p_enc.map (fun t =>
          MvPolynomial.C (Polynomial.aeval (0 : ℚ)
            ((t.1.zipIdx.map (fun s => Polynomial.C s.1 * Polynomial.X ^ s.2)).sum)) *
          MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum : QP)) ≠ 0 := by
    intro u hu
    rw [hH_eq]
    have huZ : u ∈ Z l := (hZ_eq u).mp hu
    have hnb := hl_nbad u
    unfold bad at hnb
    push_neg at hnb
    obtain ⟨i, hi⟩ := hnb huZ
    refine ⟨i, ?_⟩
    have hpderiv : MvPolynomial.pderiv i (rat l) =
        MvPolynomial.map (Int.castRingHom ℚ) (MvPolynomial.pderiv i (poly l)) := by
      unfold rat; exact MvPolynomial.pderiv_map (φ := Int.castRingHom ℚ) (f := poly l)
    rw [hpderiv]
    change MvPolynomial.aeval ![u.1, u.2] (MvPolynomial.map (algebraMap ℤ ℚ) (MvPolynomial.pderiv i (poly l))) ≠ 0
    rw [aeval_map_algebraMap]
    exact hi
  have hNotHi : ¬ (∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [E.IsElliptic],
        ∀ x y : E.toAffine.FunctionField,
          MvPolynomial.aeval ![x, y] (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ))
            ((p_enc.map (fun t =>
              MvPolynomial.C (Polynomial.aeval (0 : ℚ)
                ((t.1.zipIdx.map (fun s => Polynomial.C s.1 * Polynomial.X ^ s.2)).sum)) *
              MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum : QP)) = 0 →
          IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y) := by
    rw [hH_eq]
    have hcomp : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K := Subsingleton.elim _ _
    have hmap : MvPolynomial.map (algebraMap ℚ K) (rat l) = extK l := by
      unfold rat extK; rw [MvPolynomial.map_map, hcomp]
    rw [hmap]
    intro hall
    apply hl_one.2.1
    refine ⟨hl_one.1, fun E hE x y hxy => hall E x y ?_⟩
    have haev : MvPolynomial.aeval ![x, y] (extK l) = MvPolynomial.aeval ![x, y] (poly l) := by
      simp only [extK, aeval_def, eval₂_map]
      congr 1
    rwa [haev]
  have hNotPar : ¬ (∃ x y : RatFunc (AlgebraicClosure ℚ),
      MvPolynomial.aeval ![x, y] (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ))
        ((p_enc.map (fun t =>
          MvPolynomial.C (Polynomial.aeval (0 : ℚ)
            ((t.1.zipIdx.map (fun s => Polynomial.C s.1 * Polynomial.X ^ s.2)).sum)) *
          MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum : QP)) = 0 ∧
      ¬ (IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y)) := by
    rw [hH_eq]
    have hcomp : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K := Subsingleton.elim _ _
    have hmap : MvPolynomial.map (algebraMap ℚ K) (rat l) = extK l := by
      unfold rat extK; rw [MvPolynomial.map_map, hcomp]
    rw [hmap]
    rintro ⟨x, y, hxy, htr⟩
    apply hl_one.2.2
    refine ⟨x, y, ?_, htr⟩
    have haev : MvPolynomial.aeval ![x, y] (extK l) = MvPolynomial.aeval ![x, y] (poly l) := by
      simp only [extK, aeval_def, eval₂_map]
      congr 1
    rwa [← haev]
  obtain ⟨F, hF, hK, hR, hT, hD, hGen, v0, hv0⟩ :=
    Conjectures.CenterManuscripts.PointedBirationalGeneric ℚ (0 : ℚ) [0, 1] hval0 p_enc
      hAbs hSm ⟨u0, (hZ_eq u0).mpr hu0⟩
  letI : Field F := hF
  letI : Algebra ℚ F := hK
  letI : Algebra (RatFunc ℚ) F := hR
  letI : IsScalarTower ℚ (RatFunc ℚ) F := hT
  letI : FiniteDimensional (RatFunc ℚ) F := hD
  have hgen1 :=
    Conjectures.CenterManuscripts.PointedBirationalGenus ℚ (0 : ℚ) [0, 1] hval0 p_enc
      hAbs hNotHi F hGen ⟨v0, hv0⟩
  obtain ⟨t_loc, hloc, halt⟩ :=
    Conjectures.CenterManuscripts.FieldPoleAlternatives
      Conjectures.CenterManuscripts.FieldPolePrincipalParts ℚ F v0 hv0 hgen1
  have hbir_or_par :=
    Conjectures.CenterManuscripts.PointedBirationalTransport ℚ (0 : ℚ) [0, 1] hval0 p_enc
      hAbs F hGen (by
        by_cases h1 : ∃ x0 : F,
            (∀ w : {v : Subalgebra ℚ F // v ≠ ⊤ ∧ ∀ z : F, z ∈ v ∨ z⁻¹ ∈ v}, w ≠ v0 → x0 ∈ w.1) ∧
            x0 / t_loc ^ 1 ∈ v0.1 ∧ (x0 = t_loc ^ 1 ∨ (x0 / t_loc ^ 1 - 1)⁻¹ ∉ v0.1)
        · exact Or.inl (Conjectures.CenterManuscripts.PointedBirationalSimple ℚ F v0 hv0 t_loc hloc h1)
        · rcases halt with h1' | ⟨x0, y0, hx0, hy0⟩
          · exact absurd h1' h1
          · exact Conjectures.CenterManuscripts.PointedBirationalCubic ℚ F x0 y0
              (Conjectures.CenterManuscripts.FieldPoleCubicGenerators ℚ F v0 hv0 t_loc hloc h1
                x0 y0 hx0 hy0))
  rcases hbir_or_par with hpar | ⟨Eg, hEll, hBir⟩
  · exact absurd hpar hNotPar
  -- Step 2: Obtain short Weierstrass generators (x_s, y_s) in FE = Eg.toAffine.FunctionField.
  let FE := Eg.toAffine.FunctionField
  obtain ⟨xl, yl, hfl_raw, htr_l, hgen_l⟩ := hBir
  have hfl : aeval ![xl, yl] (rat l) = 0 := by
    dsimp only at hfl_raw
    rw [hH_eq] at hfl_raw
    exact hfl_raw
  let REg := Eg.toAffine.CoordinateRing
  let pEg := Eg.toAffine.polynomial
  let g_Eg : QP := X 1 ^ 2 + (C Eg.a₁ * X 0 + C Eg.a₃) * X 1 -
    (X 0 ^ 3 + C Eg.a₂ * X 0 ^ 2 + C Eg.a₄ * X 0 + C Eg.a₆)
  let plQ : QP ≃ₐ[ℚ] Polynomial (Polynomial ℚ) := (Polynomial.Bivariate.equivMvPolynomial (R := ℚ)).symm
  have hplX0 : plQ (X 0) = Polynomial.C Polynomial.X := by
    apply plQ.symm.injective; simp [plQ, Polynomial.Bivariate.equivMvPolynomial_C_X]
  have hplX1 : plQ (X 1) = Polynomial.X := by
    apply plQ.symm.injective; simp [plQ, Polynomial.Bivariate.equivMvPolynomial_X]
  have hplC : ∀ c : ℚ, plQ (C c) = Polynomial.C (Polynomial.C c) := fun c => by
    apply plQ.symm.injective; simp [plQ, Polynomial.Bivariate.equivMvPolynomial_C_C]
  have hg_Eg_plane : plQ g_Eg = pEg := by
    dsimp only [g_Eg, pEg, WeierstrassCurve.Affine.polynomial]
    simp only [map_sub, map_add, map_mul, map_pow, hplX0, hplX1, hplC]
  let φEg : QP →ₐ[ℚ] REg := ((AdjoinRoot.mkₐ pEg).restrictScalars ℚ).comp plQ.toAlgHom
  let ψEg : QP →ₐ[ℚ] FE := (IsScalarTower.toAlgHom ℚ REg FE).comp φEg
  let y_Eg : Fin 2 → FE := fun i => ψEg (X i)
  have hy_Eg_aeval : aeval y_Eg = ψEg := by ext i; exact aeval_X y_Eg i
  have hgen_Eg : IntermediateField.adjoin ℚ (Set.range y_Eg) = ⊤ := by
    have hm (a : REg) : algebraMap REg FE a ∈ IntermediateField.adjoin ℚ (Set.range y_Eg) := by
      obtain ⟨q, hq⟩ := AdjoinRoot.mk_surjective (g := pEg) a
      obtain ⟨r, rfl⟩ := plQ.surjective q
      have hev : aeval y_Eg r = algebraMap REg FE (AdjoinRoot.mk pEg (plQ r)) := by
        rw [hy_Eg_aeval]; rfl
      rw [← hq, ← hev]
      clear hq hev
      induction r using MvPolynomial.induction_on with
      | C c => simpa using (IntermediateField.adjoin ℚ (Set.range y_Eg)).algebraMap_mem c
      | add p1 p2 h1 h2 => rw [map_add]; exact IntermediateField.add_mem _ h1 h2
      | mul_X p1 i h1 =>
        rw [map_mul, aeval_X]
        exact IntermediateField.mul_mem _ h1 (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    apply top_unique
    intro z _
    obtain ⟨a, b, _, h⟩ := IsFractionRing.div_surjective REg z
    rw [← h]
    exact IntermediateField.div_mem _ (hm a) (hm b)
  have hg_Eg : aeval y_Eg g_Eg = 0 := by
    have hev : aeval y_Eg g_Eg = algebraMap REg FE (AdjoinRoot.mk pEg (plQ g_Eg)) := by
      rw [hy_Eg_aeval]; rfl
    rw [hev, hg_Eg_plane, AdjoinRoot.mk_self, map_zero]
  -- Short Weierstrass coordinates inside FE:
  let a : ℚ := -Eg.c₄ / 48
  let b : ℚ := -Eg.c₆ / 864
  have hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
    have hrel := Eg.c_relation
    have hΔ : Eg.Δ ≠ 0 := hEll.isUnit.ne_zero
    have heq4 : 4 * a ^ 3 + 27 * b ^ 2 = -Eg.Δ / 16 := by
      dsimp only [a, b]
      linear_combination hrel / 27648
    rw [heq4]
    exact div_ne_zero (neg_ne_zero.mpr hΔ) (by norm_num)
  let x_s : FE := y_Eg 0 + algebraMap ℚ FE (Eg.b₂ / 12)
  let y_s : FE := y_Eg 1 + algebraMap ℚ FE (Eg.a₁ / 2) * y_Eg 0 + algebraMap ℚ FE (Eg.a₃ / 2)
  have hys_eq : y_s ^ 2 = x_s ^ 3 + algebraMap ℚ FE a * x_s + algebraMap ℚ FE b := by
    have hEg0 : y_Eg 1 ^ 2 + (algebraMap ℚ FE Eg.a₁ * y_Eg 0 + algebraMap ℚ FE Eg.a₃) * y_Eg 1 -
        (y_Eg 0 ^ 3 + algebraMap ℚ FE Eg.a₂ * y_Eg 0 ^ 2 +
          algebraMap ℚ FE Eg.a₄ * y_Eg 0 + algebraMap ℚ FE Eg.a₆) = 0 := by
      simpa only [g_Eg, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C] using hg_Eg
    have h2y : (2 : FE) * y_s =
        2 * y_Eg 1 + algebraMap ℚ FE Eg.a₁ * y_Eg 0 + algebraMap ℚ FE Eg.a₃ := by
      have h1 : (2 : FE) * algebraMap ℚ FE (Eg.a₁ / 2) = algebraMap ℚ FE Eg.a₁ := by
        rw [← map_ofNat (algebraMap ℚ FE) 2, ← map_mul]; congr 1; ring
      have h2 : (2 : FE) * algebraMap ℚ FE (Eg.a₃ / 2) = algebraMap ℚ FE Eg.a₃ := by
        rw [← map_ofNat (algebraMap ℚ FE) 2, ← map_mul]; congr 1; ring
      dsimp only [y_s]; linear_combination y_Eg 0 * h1 + h2
    have h12x : (12 : FE) * x_s = 12 * y_Eg 0 + algebraMap ℚ FE Eg.b₂ := by
      have h1 : (12 : FE) * algebraMap ℚ FE (Eg.b₂ / 12) = algebraMap ℚ FE Eg.b₂ := by
        rw [← map_ofNat (algebraMap ℚ FE) 12, ← map_mul]; congr 1; ring
      dsimp only [x_s]; linear_combination h1
    have h144a : (144 : FE) * algebraMap ℚ FE a = -3 * algebraMap ℚ FE Eg.c₄ := by
      rw [← map_ofNat (algebraMap ℚ FE) 144, ← map_mul, ← map_ofNat (algebraMap ℚ FE) 3,
        ← map_neg, ← map_mul]
      congr 1; dsimp only [a]; ring
    have h1728b : (1728 : FE) * algebraMap ℚ FE b = -2 * algebraMap ℚ FE Eg.c₆ := by
      rw [← map_ofNat (algebraMap ℚ FE) 1728, ← map_mul, ← map_ofNat (algebraMap ℚ FE) 2,
        ← map_neg, ← map_mul]
      congr 1; dsimp only [b]; ring
    have h1728_ne : (1728 : FE) ≠ 0 := by
      rw [← map_ofNat (algebraMap ℚ FE) 1728]; exact (map_ne_zero _).mpr (by norm_num)
    apply mul_left_cancel₀ h1728_ne
    have hAB : 432 * (2 * y_Eg 1 + algebraMap ℚ FE Eg.a₁ * y_Eg 0 + algebraMap ℚ FE Eg.a₃) ^ 2 =
        (12 * y_Eg 0 + algebraMap ℚ FE Eg.b₂) ^ 3 -
          3 * algebraMap ℚ FE Eg.c₄ * (12 * y_Eg 0 + algebraMap ℚ FE Eg.b₂) -
          2 * algebraMap ℚ FE Eg.c₆ := by
      have hc4 : algebraMap ℚ FE Eg.c₄ =
          algebraMap ℚ FE Eg.b₂ ^ 2 - 24 * algebraMap ℚ FE Eg.b₄ := by
        rw [WeierstrassCurve.c₄]; simp only [map_sub, map_pow, map_mul, map_ofNat]
      have hc6 : algebraMap ℚ FE Eg.c₆ = -algebraMap ℚ FE Eg.b₂ ^ 3 +
          36 * algebraMap ℚ FE Eg.b₂ * algebraMap ℚ FE Eg.b₄ - 216 * algebraMap ℚ FE Eg.b₆ := by
        rw [WeierstrassCurve.c₆]; simp only [map_sub, map_add, map_neg, map_pow, map_mul, map_ofNat]
      have hb2 : algebraMap ℚ FE Eg.b₂ =
          algebraMap ℚ FE Eg.a₁ ^ 2 + 4 * algebraMap ℚ FE Eg.a₂ := by
        rw [WeierstrassCurve.b₂]; simp only [map_add, map_pow, map_mul, map_ofNat]
      have hb4 : algebraMap ℚ FE Eg.b₄ =
          2 * algebraMap ℚ FE Eg.a₄ + algebraMap ℚ FE Eg.a₁ * algebraMap ℚ FE Eg.a₃ := by
        rw [WeierstrassCurve.b₄]; simp only [map_add, map_mul, map_ofNat]
      have hb6 : algebraMap ℚ FE Eg.b₆ =
          algebraMap ℚ FE Eg.a₃ ^ 2 + 4 * algebraMap ℚ FE Eg.a₆ := by
        rw [WeierstrassCurve.b₆]; simp only [map_add, map_pow, map_mul, map_ofNat]
      rw [hc4, hc6, hb2, hb4, hb6]
      linear_combination 1728 * hEg0
    rw [show (1728 : FE) * y_s ^ 2 = 432 * (2 * y_s) ^ 2 by ring, h2y,
      show (1728 : FE) * (x_s ^ 3 + algebraMap ℚ FE a * x_s + algebraMap ℚ FE b) =
        (12 * x_s) ^ 3 + (144 * algebraMap ℚ FE a) * (12 * x_s) + 1728 * algebraMap ℚ FE b by ring,
      h12x, h144a, h1728b]
    linear_combination hAB
  have hgen_s : IntermediateField.adjoin ℚ ({x_s, y_s} : Set FE) = ⊤ := by
    apply top_unique
    have hsub : IntermediateField.adjoin ℚ (Set.range y_Eg) ≤
        IntermediateField.adjoin ℚ ({x_s, y_s} : Set FE) := by
      rw [IntermediateField.adjoin_le_iff]
      rintro z ⟨i, rfl⟩
      fin_cases i
      · have h0 : y_Eg 0 = x_s - algebraMap ℚ FE (Eg.b₂ / 12) := by dsimp only [x_s]; ring
        rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, h0]
        exact IntermediateField.sub_mem _ (IntermediateField.subset_adjoin _ _ (by simp))
          (IntermediateField.algebraMap_mem _ _)
      · have h1 : y_Eg 1 = y_s - algebraMap ℚ FE (Eg.a₁ / 2) * (x_s - algebraMap ℚ FE (Eg.b₂ / 12)) -
            algebraMap ℚ FE (Eg.a₃ / 2) := by dsimp only [y_s, x_s]; ring
        rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, h1]
        exact IntermediateField.sub_mem _ (IntermediateField.sub_mem _
          (IntermediateField.subset_adjoin _ _ (by simp))
          (IntermediateField.mul_mem _ (IntermediateField.algebraMap_mem _ _)
            (IntermediateField.sub_mem _ (IntermediateField.subset_adjoin _ _ (by simp))
              (IntermediateField.algebraMap_mem _ _))))
          (IntermediateField.algebraMap_mem _ _)
    rw [hgen_Eg] at hsub
    exact hsub
  have htr_s : ¬ (IsAlgebraic ℚ x_s ∧ IsAlgebraic ℚ y_s) := by
    rintro ⟨hx_alg, hy_alg⟩
    let AlgSub : IntermediateField ℚ FE :=
      IntermediateField.mk
        ⟨⟨⟨⟨{z : FE | IsAlgebraic ℚ z}, fun ha hb => ha.mul hb⟩, isAlgebraic_one⟩,
          fun ha hb => ha.add hb, isAlgebraic_zero⟩,
         fun q => isAlgebraic_algebraMap q⟩
        (fun _ ha => ha.inv)
    have hle : IntermediateField.adjoin ℚ ({x_s, y_s} : Set FE) ≤ AlgSub := by
      rw [IntermediateField.adjoin_le_iff]
      rintro z (rfl | rfl)
      · exact hx_alg
      · exact hy_alg
    have hall : ∀ z : FE, IsAlgebraic ℚ z := fun z => hle (by rw [hgen_s]; trivial)
    exact htr_l ⟨hall xl, hall yl⟩
  -- Build integral model E : L for y^2 - (x^3 + a x + b).
  let g_s : QP := MvPolynomial.X 1 ^ 2 -
    (MvPolynomial.X 0 ^ 3 + MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b)
  obtain ⟨E, ce, hce, hrat_E, hdeg_E_rat⟩ := integral_rep g_s
  have hE_deg : (poly E).totalDegree = 3 := by
    rw [hdeg_E_rat]
    have hle : g_s.totalDegree ≤ 3 := by
      dsimp only [g_s]
      exact (totalDegree_sub _ _).trans (max_le (by simp)
        ((totalDegree_add _ _).trans (max_le
          ((totalDegree_add _ _).trans (max_le (by simp)
            ((totalDegree_mul _ _).trans (by simp)))) (by simp))))
    have hge : 3 ≤ g_s.totalDegree := by
      have hmem : Finsupp.single 0 3 ∈ g_s.support := by
        rw [mem_support_iff]
        simp [g_s, coeff_C_mul, coeff_X, coeff_X_pow, Finsupp.ext_iff, Fin.forall_fin_two]
      have h := le_totalDegree hmem
      simpa [fin2_finsupp_sum] using h
    omega
  have hg_s_abs : Irreducible (MvPolynomial.map (algebraMap ℚ K) g_s) := by
    let fK : Polynomial K := Polynomial.C 1 * Polynomial.X ^ 3 + Polynomial.C 0 * Polynomial.X ^ 2 +
      Polynomial.C (algebraMap ℚ K a) * Polynomial.X + Polynomial.C (algebraMap ℚ K b)
    have hfK_deg : fK.natDegree = 3 := by
      apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      · exact (Polynomial.natDegree_add_le _ _).trans (max_le
          ((Polynomial.natDegree_add_le _ _).trans (max_le
            ((Polynomial.natDegree_add_le _ _).trans (max_le
              ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
              ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))))
            ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))))
          (by simp))
      · simp [fK]
    have hmap_eq : MvPolynomial.map (algebraMap ℚ K) g_s = bvK (Polynomial.X ^ 2 - Polynomial.C fK) := by
      rw [bvK_C_cubic_eq]
      simp [g_s]
    rw [hmap_eq]
    exact irreducible_Y_sq_sub (not_isSquare_of_natDegree_eq_three hfK_deg)
  have hE_absq : absq E := by
    have hcomp : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K := Subsingleton.elim _ _
    have hmap : extK E = MvPolynomial.C (algebraMap ℚ K ce) * MvPolynomial.map (algebraMap ℚ K) g_s := by
      have : extK E = MvPolynomial.map (algebraMap ℚ K) (rat E) := by
        unfold extK rat; rw [MvPolynomial.map_map, hcomp]
      rw [this, hrat_E, map_mul, MvPolynomial.map_C]
    rw [absq]
    change Irreducible (extK E)
    rw [hmap]
    exact (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr ((map_ne_zero _).mpr hce.ne')).map MvPolynomial.C)).mpr hg_s_abs
  -- Step 3: Build explicit birational charts (C, D) between ![xl, yl] and ![x_s, y_s] in FE!
  have hg_s_xs : aeval ![x_s, y_s] g_s = 0 := by
    simp only [g_s, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact sub_eq_zero.mpr hys_eq
  have hid_l := PT25.identify xl yl (rat l) (by rwa [hH_eq] at hAbs) hfl htr_l hgen_l
  have hid_s := PT25.identify x_s y_s g_s hg_s_abs hg_s_xs htr_s hgen_s
  obtain ⟨c0, hc0_good, hc0_act⟩ := PT25.Chart.realize ![xl, yl] ![x_s, y_s] hid_l.1
  obtain ⟨d0, hd0_good, hd0_act⟩ := PT25.Chart.realize ![x_s, y_s] ![xl, yl] hid_s.1
  obtain ⟨Cch, hCch⟩ := c0.shrink d0
  obtain ⟨Dch, hDch⟩ := d0.shrink c0
  have hboth_l : c0.both d0 ![xl, yl] := ⟨hc0_good, by rw [hc0_act]; exact hd0_good⟩
  have hboth_s : d0.both c0 ![x_s, y_s] := ⟨hd0_good, by rw [hd0_act]; exact hc0_good⟩
  have hCch_good_l : Cch.good ![xl, yl] := (hCch ![xl, yl]).1.mpr hboth_l
  have hCch_act_l : Cch.act ![xl, yl] = ![x_s, y_s] := ((hCch ![xl, yl]).2 hCch_good_l).trans hc0_act
  have hDch_good_s : Dch.good ![x_s, y_s] := (hDch ![x_s, y_s]).1.mpr hboth_s
  have hDch_act_s : Dch.act ![x_s, y_s] = ![xl, yl] := ((hDch ![x_s, y_s]).2 hDch_good_s).trans hd0_act
  obtain ⟨Np, p, hNp, hp0, hp1, hp2⟩ := mkMap_of_Chart Cch
  obtain ⟨Nq, q, hNq, hq0, hq1, hq2⟩ := mkMap_of_Chart Dch
  -- Verify iso l E p q from Cch and Dch (same 10-line logic as PT25.inverse)!
  have hev_l_iff : ∀ u : K × K, ev l u = 0 ↔ aeval ![u.1, u.2] (rat l) = 0 := fun u => by
    have hcomp : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K := Subsingleton.elim _ _
    rw [ev_eq_eval_extK, MvPolynomial.aeval_def, ← MvPolynomial.eval_map]
    change MvPolynomial.eval ![u.1, u.2] (extK l) = 0 ↔
      MvPolynomial.eval ![u.1, u.2] (MvPolynomial.map (algebraMap ℚ K) (rat l)) = 0
    unfold extK rat; rw [MvPolynomial.map_map, hcomp]
  have hev_E_iff : ∀ u : K × K, ev E u = 0 ↔ aeval ![u.1, u.2] g_s = 0 := fun u => by
    have hceK : algebraMap ℚ K ce ≠ 0 := (map_ne_zero _).mpr hce.ne'
    rw [ev_of_rat_mul hrat_E, mul_eq_zero, or_iff_right hceK]
  have hp_good : ∀ u : K × K, ev p.1 u ≠ 0 ↔ Cch.good ![u.1, u.2] := fun u => by
    have hNpK : algebraMap ℚ K Np ≠ 0 := (map_ne_zero _).mpr hNp.ne'
    rw [ev_of_rat_mul hp0, mul_ne_zero_iff, and_iff_right hNpK]; rfl
  have hq_good : ∀ u : K × K, ev q.1 u ≠ 0 ↔ Dch.good ![u.1, u.2] := fun u => by
    have hNqK : algebraMap ℚ K Nq ≠ 0 := (map_ne_zero _).mpr hNq.ne'
    rw [ev_of_rat_mul hq0, mul_ne_zero_iff, and_iff_right hNqK]; rfl
  have hp_act : ∀ u : K × K, act p u = (Cch.act ![u.1, u.2] 0, Cch.act ![u.1, u.2] 1) := fun u => by
    have hNpK : algebraMap ℚ K Np ≠ 0 := (map_ne_zero _).mpr hNp.ne'
    unfold act PT25.Chart.act
    rw [ev_of_rat_mul hp0, ev_of_rat_mul hp1, ev_of_rat_mul hp2]
    ext <;> dsimp only <;> exact mul_div_mul_left _ _ hNpK
  have hq_act : ∀ u : K × K, act q u = (Dch.act ![u.1, u.2] 0, Dch.act ![u.1, u.2] 1) := fun u => by
    have hNqK : algebraMap ℚ K Nq ≠ 0 := (map_ne_zero _).mpr hNq.ne'
    unfold act PT25.Chart.act
    rw [ev_of_rat_mul hq0, ev_of_rat_mul hq1, ev_of_rat_mul hq2]
    ext <;> dsimp only <;> exact mul_div_mul_left _ _ hNqK
  have hisoE : iso l E p q := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨z, hz, hzg⟩ := PT25.point (T := K) ![xl, yl] (rat l) Cch hfl hCch_good_l
      have hrec : ![(z 0, z 1).1, (z 0, z 1).2] = z := by funext i; fin_cases i <;> rfl
      exact ⟨(z 0, z 1), (hev_l_iff _).mpr (by rw [hrec]; exact hz),
        (hp_good _).mpr (by rw [hrec]; exact hzg)⟩
    · obtain ⟨z, hz, hzg⟩ := PT25.point (T := K) ![x_s, y_s] g_s Dch hg_s_xs hDch_good_s
      have hrec : ![(z 0, z 1).1, (z 0, z 1).2] = z := by funext i; fin_cases i <;> rfl
      exact ⟨(z 0, z 1), (hev_E_iff _).mpr (by rw [hrec]; exact hz),
        (hq_good _).mpr (by rw [hrec]; exact hzg)⟩
    · intro u ⟨hu0, hup⟩
      have hu0' : aeval ![u.1, u.2] (rat l) = 0 := (hev_l_iff u).mp hu0
      have hup' : Cch.good ![u.1, u.2] := (hp_good u).mp hup
      have k := (hCch ![u.1, u.2]).1.mp hup'
      have hact_eq : Cch.act ![u.1, u.2] = c0.act ![u.1, u.2] := (hCch ![u.1, u.2]).2 hup'
      obtain ⟨ha, hb⟩ := c0.transport d0 (rat l) g_s ![xl, yl] hid_l.2 hboth_l
        (by rwa [hc0_act]) (by rw [hc0_act, hd0_act]) ![u.1, u.2] hu0' k
      have hv : Dch.good (c0.act ![u.1, u.2]) := (hDch _).1.mpr ⟨k.2, by rw [hb]; exact k.1⟩
      have hrec : ![(act p u).1, (act p u).2] = Cch.act ![u.1, u.2] := by
        rw [hp_act]; exact PT25.recover _
      refine ⟨⟨(hev_E_iff _).mpr (by rw [hrec, hact_eq]; exact ha),
        (hq_good _).mpr (by rw [hrec, hact_eq]; exact hv)⟩, ?_⟩
      rw [hq_act, hrec, hact_eq, (hDch _).2 hv, hb]
      rfl
    · intro u ⟨hu0, huq⟩
      have hu0' : aeval ![u.1, u.2] g_s = 0 := (hev_E_iff u).mp hu0
      have huq' : Dch.good ![u.1, u.2] := (hq_good u).mp huq
      have k := (hDch ![u.1, u.2]).1.mp huq'
      have hact_eq : Dch.act ![u.1, u.2] = d0.act ![u.1, u.2] := (hDch ![u.1, u.2]).2 huq'
      obtain ⟨ha, hb⟩ := d0.transport c0 g_s (rat l) ![x_s, y_s] hid_s.2 hboth_s
        (by rwa [hd0_act]) (by rw [hd0_act, hc0_act]) ![u.1, u.2] hu0' k
      have hv : Cch.good (d0.act ![u.1, u.2]) := (hCch _).1.mpr ⟨k.2, by rw [hb]; exact k.1⟩
      have hrec : ![(act q u).1, (act q u).2] = Dch.act ![u.1, u.2] := by
        rw [hq_act]; exact PT25.recover _
      refine ⟨⟨(hev_l_iff _).mpr (by rw [hrec, hact_eq]; exact ha),
        (hp_good _).mpr (by rw [hrec, hact_eq]; exact hv)⟩, ?_⟩
      rw [hp_act, hrec, hact_eq, (hCch _).2 hv, hb]
      rfl
  have hE_one : one E := iso_preserves_one hl_one hE_absq hisoE
  -- Step 4: Rational-place accounting on FE to prove (X l p).ncard ≤ (X E q).ncard + 1
  -- and (X E q).ncard + 1 ≤ (X l p).ncard + (poly l).totalDegree!
  have hrat_l_irred : Irreducible (rat l) :=
    PT25.reflect_irred (rat l) (by rwa [hH_eq] at hAbs)
  have hg_s_irred : Irreducible g_s := PT25.reflect_irred g_s hg_s_abs
  -- Every u ∈ Z l has a unique RatPlace P_l(u) on FE.
  have hPl_ex : ∀ u ∈ Z l, ∃ P : RatPlace FE,
      ∃ (hx : xl ∈ P.v) (hy : yl ∈ P.v),
        P.res ⟨xl, hx⟩ = u.1 ∧ P.res ⟨yl, hy⟩ = u.2 ∧
        ∀ Q : RatPlace FE, ∀ (hxQ : xl ∈ Q.v) (hyQ : yl ∈ Q.v),
          Q.res ⟨xl, hxQ⟩ = u.1 → Q.res ⟨yl, hyQ⟩ = u.2 → Q.v = P.v := fun u hu => by
    have hsm_u : ∃ i : Fin 2, aeval ![u.1, u.2] (pderiv i (rat l)) ≠ 0 := by
      have h := hSm u ((hZ_eq u).mpr hu)
      rwa [hH_eq] at h
    exact smooth_place_exists_unique hrat_l_irred hfl htr_l hgen_l u
      ((rat_eval l u.1 u.2).trans hu) hsm_u
  -- Every v ∈ Z E has a unique RatPlace P_E(v) on FE.
  have hE_nbad : ∀ v, ¬ bad E v := not_bad_of_one_deg3 hE_one hE_deg
  have hPE_ex : ∀ v ∈ Z E, ∃ P : RatPlace FE,
      ∃ (hx : x_s ∈ P.v) (hy : y_s ∈ P.v),
        P.res ⟨x_s, hx⟩ = v.1 ∧ P.res ⟨y_s, hy⟩ = v.2 ∧
        ∀ Q : RatPlace FE, ∀ (hxQ : x_s ∈ Q.v) (hyQ : y_s ∈ Q.v),
          Q.res ⟨x_s, hxQ⟩ = v.1 → Q.res ⟨y_s, hyQ⟩ = v.2 → Q.v = P.v := fun v hv => by
    have hv_g : aeval ![v.1, v.2] g_s = 0 := by
      have h1 : aeval ![v.1, v.2] (rat E) = 0 := (rat_eval E v.1 v.2).trans hv
      rw [hrat_E, map_mul, aeval_C] at h1
      exact (mul_eq_zero.mp h1).resolve_left hce.ne'
    have hsm_v : ∃ i : Fin 2, aeval ![v.1, v.2] (pderiv i g_s) ≠ 0 := by
      have hnb := hE_nbad v
      unfold bad at hnb; push_neg at hnb
      obtain ⟨i, hi⟩ := hnb hv
      refine ⟨i, fun h0 => hi ?_⟩
      have hpderiv : pderiv i (rat E) = MvPolynomial.C ce * pderiv i g_s := by
        simp [hrat_E, Derivation.leibniz, pderiv_C]
      have h2 : aeval ![v.1, v.2] (pderiv i (rat E)) = 0 := by
        rw [hpderiv, map_mul, h0, mul_zero]
      have hpderiv' : pderiv i (rat E) =
          MvPolynomial.map (Int.castRingHom ℚ) (pderiv i (poly E)) := by
        unfold rat; exact pderiv_map (φ := Int.castRingHom ℚ) (f := poly E)
      rw [hpderiv'] at h2
      change aeval ![v.1, v.2] (MvPolynomial.map (algebraMap ℤ ℚ) (pderiv i (poly E))) = 0 at h2
      rw [aeval_map_algebraMap] at h2
      exact h2
    exact smooth_place_exists_unique hg_s_irred hg_s_xs htr_s hgen_s v hv_g hsm_v
  obtain ⟨Pinf, hx_inf, hy_inf, hPinf_uniq⟩ :=
    weierstrass_inf_place_exists_unique hdisc hys_eq htr_s hgen_s
  -- Helper: evaluating any QP polynomial on (xl, yl) at a RatPlace where xl, yl ∈ P.v.
  have haeval_res : ∀ (P : RatPlace FE) {a0 a1 : FE} (ha0 : a0 ∈ P.v) (ha1 : a1 ∈ P.v) (r : QP),
      ∃ hmem : aeval ![a0, a1] r ∈ P.v,
        P.res ⟨aeval ![a0, a1] r, hmem⟩ = aeval ![P.res ⟨a0, ha0⟩, P.res ⟨a1, ha1⟩] r := by
    intro P a0 a1 ha0 ha1 r
    have hmem : aeval ![a0, a1] r ∈ P.v := by
      induction r using MvPolynomial.induction_on with
      | C c => simpa using P.v.algebraMap_mem c
      | add r1 r2 h1 h2 => simpa using P.v.add_mem h1 h2
      | mul_X r1 i h1 =>
        rw [map_mul, aeval_X]
        refine P.v.mul_mem h1 ?_
        fin_cases i
        · exact ha0
        · exact ha1
    refine ⟨hmem, ?_⟩
    have hsub : (⟨aeval ![a0, a1] r, hmem⟩ : P.v) =
        aeval (fun i : Fin 2 => (⟨(![a0, a1] : Fin 2 → FE) i, by fin_cases i <;> assumption⟩ : P.v)) r := by
      apply Subtype.ext
      change aeval ![a0, a1] r = P.v.val (aeval _ r)
      rw [algHom_aeval_pm]
      refine congrArg (fun v => aeval v r) ?_
      funext i; fin_cases i <;> rfl
    rw [hsub, algHom_aeval_pm]
    refine congrArg (fun v => aeval v r) ?_
    funext i; fin_cases i <;> rfl
  -- Map X l p injectively into Subalgebra ℚ FE, landing in {P_E(v).v | v ∈ X E q} ∪ {Pinf.v}!
  let PlV (u : ℚ × ℚ) : Subalgebra ℚ FE :=
    if hu : u ∈ Z l then (hPl_ex u hu).choose.v else ⊥
  let PEV (v : ℚ × ℚ) : Subalgebra ℚ FE :=
    if hv : v ∈ Z E then (hPE_ex v hv).choose.v else ⊥
  have hPl_inj : Set.InjOn PlV (Z l) := by
    intro u1 hu1 u2 hu2 heq
    dsimp only [PlV] at heq
    rw [dif_pos hu1, dif_pos hu2] at heq
    set P1 := (hPl_ex u1 hu1).choose
    set P2 := (hPl_ex u2 hu2).choose
    obtain ⟨hx1, hy1, hrx1, hry1, _⟩ := (hPl_ex u1 hu1).choose_spec
    obtain ⟨hx2, hy2, hrx2, hry2, _⟩ := (hPl_ex u2 hu2).choose_spec
    have hx_eq : u1.1 = u2.1 := by
      rw [← hrx1, ← hrx2]; exact RatPlace.res_unique P1 P2 heq xl hx1
    have hy_eq : u1.2 = u2.2 := by
      rw [← hry1, ← hry2]; exact RatPlace.res_unique P1 P2 heq yl hy1
    exact Prod.ext hx_eq hy_eq
  have hPE_inj : Set.InjOn PEV (Z E) := by
    intro v1 hv1 v2 hv2 heq
    dsimp only [PEV] at heq
    rw [dif_pos hv1, dif_pos hv2] at heq
    set P1 := (hPE_ex v1 hv1).choose
    set P2 := (hPE_ex v2 hv2).choose
    obtain ⟨hx1, hy1, hrx1, hry1, _⟩ := (hPE_ex v1 hv1).choose_spec
    obtain ⟨hx2, hy2, hrx2, hry2, _⟩ := (hPE_ex v2 hv2).choose_spec
    have hx_eq : v1.1 = v2.1 := by
      rw [← hrx1, ← hrx2]; exact RatPlace.res_unique P1 P2 heq x_s hx1
    have hy_eq : v1.2 = v2.2 := by
      rw [← hry1, ← hry2]; exact RatPlace.res_unique P1 P2 heq y_s hy1
    exact Prod.ext hx_eq hy_eq
  have hPinf_ne_PE : ∀ v ∈ Z E, PEV v ≠ Pinf.v := by
    intro v hv heq
    dsimp only [PEV] at heq
    rw [dif_pos hv] at heq
    obtain ⟨hx, _, _, _, _⟩ := (hPE_ex v hv).choose_spec
    exact hx_inf (heq ▸ hx)
  -- For any u ∈ UQ l p, PlV u = PEV (actQ p u)!
  have hUQ_match : ∀ u ∈ UQ l p, actQ p u ∈ UQ E q ∧ PlV u = PEV (actQ p u) := by
    intro u ⟨hu0, hup1⟩
    have huZ : u ∈ Z l := hu0
    have hact_mem : act p (liftQ u) ∈ U E q :=
      (hisoE.2.2.1 (liftQ u) ⟨by rw [← lift_ev, hu0, map_zero],
        by rw [← lift_ev]; exact (map_ne_zero _).mpr hup1⟩).1
    have hvUQ : actQ p u ∈ UQ E q := by
      rw [← lift_act] at hact_mem
      exact ⟨(map_eq_zero (algebraMap ℚ K)).mp (by rw [lift_ev]; exact hact_mem.1),
        fun h0 => hact_mem.2 (by rw [← lift_ev, h0, map_zero])⟩
    refine ⟨hvUQ, ?_⟩
    dsimp only [PlV, PEV]
    rw [dif_pos huZ, dif_pos (show actQ p u ∈ Z E from hvUQ.1)]
    set Pu := (hPl_ex u huZ).choose
    obtain ⟨hxl, hyl, hrxl, hryl, _⟩ := (hPl_ex u huZ).choose_spec
    set Pv := (hPE_ex (actQ p u) hvUQ.1).choose
    obtain ⟨_, _, _, _, huniq_v⟩ := (hPE_ex (actQ p u) hvUQ.1).choose_spec
    have hden_ev : aeval ![u.1, u.2] Cch.den ≠ 0 := by
      intro h0; apply hup1
      have h1 : evQ p.1 u = aeval ![u.1, u.2] (rat p.1) := (rat_eval p.1 u.1 u.2).symm
      rw [h1, hp0, map_mul, aeval_C, h0, mul_zero]
    obtain ⟨hden_mem, hden_res⟩ := haeval_res Pu hxl hyl Cch.den
    obtain ⟨hnum0_mem, hnum0_res⟩ := haeval_res Pu hxl hyl (Cch.num 0)
    obtain ⟨hnum1_mem, hnum1_res⟩ := haeval_res Pu hxl hyl (Cch.num 1)
    rw [hrxl, hryl] at hden_res hnum0_res hnum1_res
    have hx_eq_F : x_s = aeval ![xl, yl] (Cch.num 0) / aeval ![xl, yl] Cch.den :=
      (congrFun hCch_act_l 0).symm
    have hy_eq_F : y_s = aeval ![xl, yl] (Cch.num 1) / aeval ![xl, yl] Cch.den :=
      (congrFun hCch_act_l 1).symm
    have hxs_mem : x_s ∈ Pu.v := by
      rw [hx_eq_F]; exact Pu.div_mem hnum0_mem hden_mem (hden_res.trans_ne hden_ev)
    have hys_mem : y_s ∈ Pu.v := by
      rw [hy_eq_F]; exact Pu.div_mem hnum1_mem hden_mem (hden_res.trans_ne hden_ev)
    have hxs_res : Pu.res ⟨x_s, hxs_mem⟩ = (actQ p u).1 := by
      have hsub : (⟨x_s, hxs_mem⟩ : Pu.v) =
          ⟨aeval ![xl, yl] (Cch.num 0) / aeval ![xl, yl] Cch.den,
            Pu.div_mem hnum0_mem hden_mem (hden_res.trans_ne hden_ev)⟩ := Subtype.ext hx_eq_F
      rw [hsub, Pu.res_div hnum0_mem hden_mem (hden_res.trans_ne hden_ev), hnum0_res, hden_res]
      unfold actQ
      have h1 : evQ p.1 u = Np * aeval ![u.1, u.2] Cch.den := evQ_of_rat_mul hp0 u.1 u.2
      have h2 : evQ p.2.1 u = Np * aeval ![u.1, u.2] (Cch.num 0) := evQ_of_rat_mul hp1 u.1 u.2
      rw [h1, h2, mul_div_mul_left _ _ hNp.ne']
    have hys_res : Pu.res ⟨y_s, hys_mem⟩ = (actQ p u).2 := by
      have hsub : (⟨y_s, hys_mem⟩ : Pu.v) =
          ⟨aeval ![xl, yl] (Cch.num 1) / aeval ![xl, yl] Cch.den,
            Pu.div_mem hnum1_mem hden_mem (hden_res.trans_ne hden_ev)⟩ := Subtype.ext hy_eq_F
      rw [hsub, Pu.res_div hnum1_mem hden_mem (hden_res.trans_ne hden_ev), hnum1_res, hden_res]
      unfold actQ
      have h1 : evQ p.1 u = Np * aeval ![u.1, u.2] Cch.den := evQ_of_rat_mul hp0 u.1 u.2
      have h2 : evQ p.2.2 u = Np * aeval ![u.1, u.2] (Cch.num 1) := evQ_of_rat_mul hp2 u.1 u.2
      rw [h1, h2, mul_div_mul_left _ _ hNp.ne']
    exact huniq_v Pu hxs_mem hys_mem hxs_res hys_res
  -- Symmetrically, for any v ∈ UQ E q, actQ q v ∈ UQ l p and PEV v = PlV (actQ q v)!
  have hUQ_match_back : ∀ v ∈ UQ E q, actQ q v ∈ UQ l p ∧ PEV v = PlV (actQ q v) := by
    intro v ⟨hv0, hvq1⟩
    have hv_act := hisoE.2.2.2 (liftQ v) ⟨by rw [← lift_ev, hv0, map_zero],
      by rw [← lift_ev]; exact (map_ne_zero _).mpr hvq1⟩
    rw [← lift_act] at hv_act
    have huUQ : actQ q v ∈ UQ l p :=
      ⟨(map_eq_zero (algebraMap ℚ K)).mp (by rw [lift_ev]; exact hv_act.1.1),
       fun h0 => hv_act.1.2 (by rw [← lift_ev, h0, map_zero])⟩
    have hback : actQ p (actQ q v) = v := by
      apply lift_inj
      rw [lift_act]
      exact hv_act.2
    refine ⟨huUQ, ?_⟩
    have h := (hUQ_match (actQ q v) huUQ).2
    rw [hback] at h
    exact h.symm
  -- Every RatPlace Q on FE is either PEV v (for some v ∈ Z E) or Pinf!
  have hRatPlace_dichotomy : ∀ Q : RatPlace FE,
      (∃ v ∈ Z E, Q.v = PEV v) ∨ Q.v = Pinf.v := by
    intro Q
    by_cases hxy : x_s ∈ Q.v ∧ y_s ∈ Q.v
    · left
      let v : ℚ × ℚ := (Q.res ⟨x_s, hxy.1⟩, Q.res ⟨y_s, hxy.2⟩)
      have hvE : v ∈ Z E := by
        obtain ⟨hmem, hres⟩ := haeval_res Q hxy.1 hxy.2 g_s
        have hg0 : aeval ![v.1, v.2] g_s = 0 := by
          rw [← hres]
          have : (⟨aeval ![x_s, y_s] g_s, hmem⟩ : Q.v) = 0 := Subtype.ext hg_s_xs
          rw [this, map_zero]
        change evQ E v = 0
        have h1 : evQ E v = aeval ![v.1, v.2] (rat E) := (rat_eval E v.1 v.2).symm
        rw [h1, hrat_E, map_mul, aeval_C, hg0, mul_zero]
      refine ⟨v, hvE, ?_⟩
      dsimp only [PEV]; rw [dif_pos hvE]
      obtain ⟨_, _, _, _, huniq⟩ := (hPE_ex v hvE).choose_spec
      exact huniq Q hxy.1 hxy.2 rfl rfl
    · right
      rw [not_and_or] at hxy
      exact hPinf_uniq Q hxy
  -- Define finite sets of places:
  -- S_E = {PEV v | v ∈ X E q} ∪ {Pinf.v}, and S_l = {PlV u | u ∈ X l p}.
  have hfin_Xl : (X l p).Finite := exc_fin hl_one.1 hisoE.1
  have hfin_XE : (X E q).Finite := exc_fin hE_one.1 hisoE.2.1
  let SE : Set (Subalgebra ℚ FE) := insert Pinf.v (PEV '' X E q)
  let Sl : Set (Subalgebra ℚ FE) := PlV '' X l p
  have hSl_sub_SE : Sl ⊆ SE := by
    rintro W ⟨u, huX, rfl⟩
    have huZ : u ∈ Z l := huX.1
    dsimp only [PlV]; rw [dif_pos huZ]
    set Pu := (hPl_ex u huZ).choose
    rcases hRatPlace_dichotomy Pu with ⟨v, hvE, hPu_eq⟩ | hPu_inf
    · right
      refine ⟨v, ⟨hvE, ?_⟩, hPu_eq.symm⟩
      -- If v ∉ X E q, then v ∈ UQ E q, so Pu.v = PEV v = PlV (actQ q v) with actQ q v ∈ UQ l p,
      -- contradicting u ∈ X l p by injectivity of PlV!
      by_contra hv_not_X
      have hvUQ : v ∈ UQ E q := ⟨hvE, fun h0 => hv_not_X h0⟩
      obtain ⟨hu'UQ, heq'⟩ := hUQ_match_back v hvUQ
      have hu_eq : u = actQ q v := hPl_inj huZ hu'UQ.1 (by
        dsimp only [PlV]; rw [dif_pos huZ]; exact hPu_eq.trans heq')
      rw [hu_eq] at huX
      exact hu'UQ.2 huX.2
    · left; exact hPu_inf
  have hSE_fin : SE.Finite := (hfin_XE.image PEV).insert Pinf.v
  have hSl_fin : Sl.Finite := hfin_Xl.image PlV
  have hSl_card : Sl.ncard = (X l p).ncard :=
    (hPl_inj.mono (show X l p ⊆ Z l from fun _ hu => hu.1)).ncard_image
  have hSE_card : SE.ncard = (X E q).ncard + 1 := by
    have hnotmem : Pinf.v ∉ PEV '' X E q := by
      rintro ⟨v, hv, hveq⟩
      exact hPinf_ne_PE v hv.1 hveq
    rw [Set.ncard_insert_of_notMem hnotmem (hfin_XE.image PEV),
      (hPE_inj.mono (show X E q ⊆ Z E from fun _ hv => hv.1)).ncard_image]
  -- INEQUALITY 1: (X l p).ncard ≤ (X E q).ncard + 1!
  have hineq1 : (X l p).ncard ≤ (X E q).ncard + 1 := by
    rw [← hSl_card, ← hSE_card]
    exact Set.ncard_le_ncard hSl_sub_SE hSE_fin
  -- INEQUALITY 2: (SE \ Sl).ncard ≤ (poly l).totalDegree!
  let Sdiff : Set (Subalgebra ℚ FE) := SE \ Sl
  have hSdiff_fin : Sdiff.Finite := hSE_fin.diff
  have hSdiff_card : Sdiff.ncard + (X l p).ncard = (X E q).ncard + 1 := by
    rw [← hSl_card, ← hSE_card]
    exact Set.ncard_diff_add_ncard_of_subset hSl_sub_SE hSE_fin
  -- Every W ∈ Sdiff comes from a RatPlace Q on FE with ¬ (xl ∈ Q.v ∧ yl ∈ Q.v)!
  have hSdiff_places : ∀ W ∈ Sdiff, ∃ Q : RatPlace FE,
      Q.v = W ∧ (xl ∉ Q.v ∨ yl ∉ Q.v) ∧
      ((∃ v ∈ X E q, W = PEV v ∧ ∃ hx : x_s ∈ Q.v, ∃ hy : y_s ∈ Q.v,
          Q.res ⟨x_s, hx⟩ = v.1 ∧ Q.res ⟨y_s, hy⟩ = v.2) ∨ W = Pinf.v) := by
    intro W ⟨hW_SE, hW_not_Sl⟩
    have hQ_ex : ∃ Q : RatPlace FE, Q.v = W ∧
        ((∃ v ∈ X E q, W = PEV v ∧ ∃ hx : x_s ∈ Q.v, ∃ hy : y_s ∈ Q.v,
            Q.res ⟨x_s, hx⟩ = v.1 ∧ Q.res ⟨y_s, hy⟩ = v.2) ∨ W = Pinf.v) := by
      rcases hW_SE with rfl | ⟨v, hvX, rfl⟩
      · exact ⟨Pinf, rfl, Or.inr rfl⟩
      · refine ⟨(hPE_ex v hvX.1).choose, by dsimp only [PEV]; rw [dif_pos hvX.1], Or.inl ?_⟩
        obtain ⟨hx, hy, hrx, hry, _⟩ := (hPE_ex v hvX.1).choose_spec
        exact ⟨v, hvX, rfl, hx, hy, hrx, hry⟩
    obtain ⟨Q, hQv, hQ_info⟩ := hQ_ex
    refine ⟨Q, hQv, ?_, hQ_info⟩
    by_contra hmem
    push_neg at hmem
    rcases hmem with ⟨hxl, hyl⟩
    let u : ℚ × ℚ := (Q.res ⟨xl, hxl⟩, Q.res ⟨yl, hyl⟩)
    have huZ : u ∈ Z l := by
      obtain ⟨hm, hr⟩ := haeval_res Q hxl hyl (rat l)
      have h0 : aeval ![u.1, u.2] (rat l) = 0 := by
        rw [← hr]
        have : (⟨aeval ![xl, yl] (rat l), hm⟩ : Q.v) = 0 := Subtype.ext hfl
        rw [this, map_zero]
      change evQ l u = 0
      have h1 : evQ l u = aeval ![u.1, u.2] (rat l) := (rat_eval l u.1 u.2).symm
      rw [h1, h0]
    have hQ_Pl : Q.v = PlV u := by
      dsimp only [PlV]; rw [dif_pos huZ]
      obtain ⟨_, _, _, _, huniq⟩ := (hPl_ex u huZ).choose_spec
      exact huniq Q hxl hyl rfl rfl
    by_cases huX : u ∈ X l p
    · exact hW_not_Sl ⟨u, huX, (hQv.symm.trans hQ_Pl).symm⟩
    · have huUQ : u ∈ UQ l p := ⟨huZ, fun h0 => huX ⟨huZ, h0⟩⟩
      obtain ⟨hvUQ, hmatch⟩ := hUQ_match u huUQ
      have hW_eq : W = PEV (actQ p u) := hQv.symm.trans (hQ_Pl.trans hmatch)
      rcases hW_SE with hW_inf | ⟨v, hvX, hW_v⟩
      · exact hPinf_ne_PE (actQ p u) hvUQ.1 (hW_eq.symm.trans hW_inf)
      · have hv_eq : v = actQ p u := hPE_inj hvX.1 hvUQ.1 (hW_v.trans hW_eq)
        rw [hv_eq] at hvX
        exact hvUQ.2 hvX.2
  -- Enumerate Sdiff as Fin r → RatPlace FE.
  let Sfin : Finset (Subalgebra ℚ FE) := hSdiff_fin.toFinset
  let r : ℕ := Sfin.card
  have hr_eq : r = Sdiff.ncard := by
    dsimp only [r]
    rw [← Set.ncard_coe_finset Sfin]
    congr 1; ext W; simp [Sfin]
  have hr_le_deg : r ≤ (poly l).totalDegree := by
    by_cases hr0 : r = 0
    · omega
    let eS : Fin r ≃ Sfin := Sfin.equivFin.symm
    let Q : Fin r → RatPlace FE := fun i =>
      (hSdiff_places (eS i).1 (hSdiff_fin.mem_toFinset.mp (eS i).2)).choose
    have hQv : ∀ i : Fin r, (Q i).v = (eS i).1 := fun i =>
      (hSdiff_places (eS i).1 (hSdiff_fin.mem_toFinset.mp (eS i).2)).choose_spec.1
    have hQ_pole : ∀ i : Fin r, xl ∉ (Q i).v ∨ yl ∉ (Q i).v := fun i =>
      (hSdiff_places (eS i).1 (hSdiff_fin.mem_toFinset.mp (eS i).2)).choose_spec.2.1
    have hQ_info : ∀ i : Fin r,
        (∃ v ∈ X E q, (eS i).1 = PEV v ∧ ∃ hx : x_s ∈ (Q i).v, ∃ hy : y_s ∈ (Q i).v,
          (Q i).res ⟨x_s, hx⟩ = v.1 ∧ (Q i).res ⟨y_s, hy⟩ = v.2) ∨ (eS i).1 = Pinf.v := fun i =>
      (hSdiff_places (eS i).1 (hSdiff_fin.mem_toFinset.mp (eS i).2)).choose_spec.2.2
    have hQ_inj : Function.Injective (fun i : Fin r => (Q i).v) := by
      intro i j hij
      apply eS.injective
      apply Subtype.ext
      exact (hQv i).symm.trans (hij.trans (hQv j))
    -- Choose c ∈ ℚ avoiding:
    -- (1) at most one c making xl + c * yl algebraic over ℚ;
    -- (2) for each i : Fin r, at most one c making xl + c * yl ∈ (Q i).v!
    have hbad_c_pole' : ∀ i : Fin r, ∃ S_i : Finset ℚ, ∀ c : ℚ, c ∉ S_i →
        xl + algebraMap ℚ FE c * yl ∉ (Q i).v := by
      intro i
      by_cases hx_mem : xl ∈ (Q i).v
      · have hy_not : yl ∉ (Q i).v := (hQ_pole i).resolve_left (not_not.mpr hx_mem)
        refine ⟨{0}, fun c hc hmem => hy_not ?_⟩
        have hc0 : c ≠ 0 := fun h => hc (Finset.mem_singleton.mpr h)
        have : yl = algebraMap ℚ FE c⁻¹ * ((xl + algebraMap ℚ FE c * yl) - xl) := by
          rw [map_inv₀, add_sub_cancel_left, ← mul_assoc,
            inv_mul_cancel₀ ((map_ne_zero (algebraMap ℚ FE)).mpr hc0), one_mul]
        rw [this]
        exact (Q i).v.mul_mem ((Q i).v.algebraMap_mem c⁻¹) ((Q i).v.sub_mem hmem hx_mem)
      · by_cases hy_mem : yl ∈ (Q i).v
        · refine ⟨∅, fun c _ hmem => hx_mem ?_⟩
          have : xl = (xl + algebraMap ℚ FE c * yl) - algebraMap ℚ FE c * yl := by ring
          rw [this]
          exact (Q i).v.sub_mem hmem ((Q i).v.mul_mem ((Q i).v.algebraMap_mem c) hy_mem)
        · have hyl_ne : yl ≠ 0 := fun h0 => hy_mem (h0 ▸ (Q i).v.zero_mem)
          by_cases hrat_mem : xl / yl ∈ (Q i).v
          · refine ⟨{-(Q i).res ⟨xl / yl, hrat_mem⟩}, fun c hc hmem => hy_mem ?_⟩
            have hne : (Q i).res ⟨xl / yl, hrat_mem⟩ + c ≠ 0 := by
              intro h0; apply hc; rw [Finset.mem_singleton]; linarith
            have hsum_mem : xl / yl + algebraMap ℚ FE c ∈ (Q i).v :=
              (Q i).v.add_mem hrat_mem ((Q i).v.algebraMap_mem c)
            have hsum_res : (Q i).res ⟨xl / yl + algebraMap ℚ FE c, hsum_mem⟩ ≠ 0 := by
              have : (⟨xl / yl + algebraMap ℚ FE c, hsum_mem⟩ : (Q i).v) =
                  ⟨xl / yl, hrat_mem⟩ + algebraMap ℚ (Q i).v c := rfl
              rw [this, map_add, AlgHom.commutes]; exact hne
            have hinv : (xl / yl + algebraMap ℚ FE c)⁻¹ ∈ (Q i).v :=
              (Q i).inv_mem_of_res_ne_zero hsum_mem hsum_res
            have hne_F : xl / yl + algebraMap ℚ FE c ≠ 0 := fun h0 =>
              hsum_res (by
                have : (⟨xl / yl + algebraMap ℚ FE c, hsum_mem⟩ : (Q i).v) = 0 := Subtype.ext h0
                rw [this, map_zero])
            have : yl = (xl + algebraMap ℚ FE c * yl) * (xl / yl + algebraMap ℚ FE c)⁻¹ :=
              (eq_mul_inv_iff_mul_eq₀ hne_F).mpr (by field_simp [hyl_ne])
            rw [this]; exact (Q i).v.mul_mem hmem hinv
          · have hxl_ne : xl ≠ 0 := fun h0 => hx_mem (h0 ▸ (Q i).v.zero_mem)
            have hinv_mem : yl / xl ∈ (Q i).v := by
              have : yl / xl = (xl / yl)⁻¹ := by field_simp [hxl_ne, hyl_ne]
              rw [this]; exact (Q i).inv_mem_of_not_mem hrat_mem
            have hinv_zero : (Q i).res ⟨yl / xl, hinv_mem⟩ = 0 := by
              have hsub : (⟨yl / xl, hinv_mem⟩ : (Q i).v) =
                  ⟨(xl / yl)⁻¹, (Q i).inv_mem_of_not_mem hrat_mem⟩ :=
                Subtype.ext (by field_simp [hxl_ne, hyl_ne])
              rw [hsub]; exact (Q i).res_inv_zero_of_not_mem hrat_mem
            refine ⟨∅, fun c _ hmem => hx_mem ?_⟩
            have hu_mem : 1 + algebraMap ℚ FE c * (yl / xl) ∈ (Q i).v :=
              (Q i).v.add_mem (Q i).v.one_mem ((Q i).v.mul_mem ((Q i).v.algebraMap_mem c) hinv_mem)
            have hu_res : (Q i).res ⟨1 + algebraMap ℚ FE c * (yl / xl), hu_mem⟩ = 1 := by
              have : (⟨1 + algebraMap ℚ FE c * (yl / xl), hu_mem⟩ : (Q i).v) =
                  1 + algebraMap ℚ (Q i).v c * ⟨yl / xl, hinv_mem⟩ := rfl
              rw [this, map_add, map_one, map_mul, hinv_zero, mul_zero, add_zero]
            have hu_inv : (1 + algebraMap ℚ FE c * (yl / xl))⁻¹ ∈ (Q i).v :=
              (Q i).inv_mem_of_res_ne_zero hu_mem (hu_res.trans_ne one_ne_zero)
            have hu_ne : 1 + algebraMap ℚ FE c * (yl / xl) ≠ 0 := fun h0 =>
              one_ne_zero (hu_res.symm.trans (by
                have : (⟨1 + algebraMap ℚ FE c * (yl / xl), hu_mem⟩ : (Q i).v) = 0 := Subtype.ext h0
                rw [this, map_zero]))
            have : xl = (xl + algebraMap ℚ FE c * yl) * (1 + algebraMap ℚ FE c * (yl / xl))⁻¹ :=
              (eq_mul_inv_iff_mul_eq₀ hu_ne).mpr (by field_simp [hxl_ne])
            rw [this]; exact (Q i).v.mul_mem hmem hu_inv
    choose Sbad hSbad using hbad_c_pole'
    have hbad_tr : ∃ S_tr : Finset ℚ, ∀ c : ℚ, c ∉ S_tr →
        Transcendental ℚ (xl + algebraMap ℚ FE c * yl) := by
      by_cases hex : ∃ c0 : ℚ, IsAlgebraic ℚ (xl + algebraMap ℚ FE c0 * yl)
      · obtain ⟨c0, hc0⟩ := hex
        refine ⟨{c0}, fun c hc halg => ?_⟩
        have hne : c - c0 ≠ 0 := sub_ne_zero.mpr (fun h => hc (Finset.mem_singleton.mpr h))
        have hy_alg : IsAlgebraic ℚ yl := by
          have hsub_ne : algebraMap ℚ FE c - algebraMap ℚ FE c0 ≠ 0 := by
            rw [← map_sub]; exact (map_ne_zero _).mpr hne
          have hy_eq : yl = ((xl + algebraMap ℚ FE c * yl) - (xl + algebraMap ℚ FE c0 * yl)) *
              (algebraMap ℚ FE c - algebraMap ℚ FE c0)⁻¹ := by
            field_simp [hsub_ne]; ring
          rw [hy_eq]
          exact (halg.sub hc0).mul ((isAlgebraic_algebraMap c).sub (isAlgebraic_algebraMap c0)).inv
        have hx_alg : IsAlgebraic ℚ xl := by
          have hx_eq : xl = (xl + algebraMap ℚ FE c * yl) - algebraMap ℚ FE c * yl := by ring
          rw [hx_eq]
          exact halg.sub ((isAlgebraic_algebraMap c).mul hy_alg)
        exact htr_l ⟨hx_alg, hy_alg⟩
      · push_neg at hex
        exact ⟨∅, fun c _ => hex c⟩
    obtain ⟨S_tr, hS_tr⟩ := hbad_tr
    obtain ⟨c, hc⟩ := exists_rat_avoiding (S_tr ∪ Finset.univ.biUnion Sbad)
    have hc_tr : Transcendental ℚ (xl + algebraMap ℚ FE c * yl) :=
      hS_tr c (fun h => hc (Finset.mem_union_left _ h))
    have hc_pole : ∀ i : Fin r, xl + algebraMap ℚ FE c * yl ∉ (Q i).v := fun i =>
      hSbad i c (fun h => hc (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩)))
    obtain ⟨hfd_t, hfin_t⟩ := finrank_le_of_biv_rel hrat_l_irred.ne_zero hfl hgen_l hc_tr
    -- Construct separating element α = 1 / (x_s + c0 * y_s - lam) on Q 0, ..., Q (r-1)!
    -- First pick c0 ≠ 0 separating the affine points in Sdiff.
    let aff_pts : Finset (ℚ × ℚ) := hfin_XE.toFinset
    let bad_c0 : Finset ℚ := insert 0 (aff_pts.biUnion fun u =>
      aff_pts.biUnion fun v => if u.2 = v.2 then ∅ else {-(u.1 - v.1) / (u.2 - v.2)})
    obtain ⟨c0, hc0⟩ := exists_rat_avoiding bad_c0
    have hc0_ne : c0 ≠ 0 := fun h => hc0 (h ▸ Finset.mem_insert_self 0 _)
    let proj_c0 : ℚ × ℚ → ℚ := fun v => v.1 + c0 * v.2
    have hproj_inj : Set.InjOn proj_c0 (X E q) := by
      intro u hu v hv heq
      by_cases hy : u.2 = v.2
      · have hx : u.1 = v.1 := by dsimp only [proj_c0] at heq; rw [hy] at heq; linarith
        exact Prod.ext hx hy
      · exfalso
        apply hc0
        refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨u, hfin_XE.mem_toFinset.mpr hu, Finset.mem_biUnion.mpr
            ⟨v, hfin_XE.mem_toFinset.mpr hv, ?_⟩⟩)
        rw [if_neg hy, Finset.mem_singleton]
        have hsub : u.2 - v.2 ≠ 0 := sub_ne_zero.mpr hy
        dsimp only [proj_c0] at heq
        field_simp [hsub]
        linarith
    obtain ⟨lam, hlam⟩ := exists_rat_avoiding (aff_pts.image proj_c0)
    let α : FE := (x_s + algebraMap ℚ FE c0 * y_s - algebraMap ℚ FE lam)⁻¹
    have hα_mem : ∀ i : Fin r, α ∈ (Q i).v := by
      intro i
      rcases hQ_info i with ⟨v, hvX, _, hxi, hyi, hrxi, hryi⟩ | hinf
      · have hden_mem : x_s + algebraMap ℚ FE c0 * y_s - algebraMap ℚ FE lam ∈ (Q i).v :=
          (Q i).v.sub_mem ((Q i).v.add_mem hxi ((Q i).v.mul_mem ((Q i).v.algebraMap_mem c0) hyi))
            ((Q i).v.algebraMap_mem lam)
        have hden_res : (Q i).res ⟨_, hden_mem⟩ = proj_c0 v - lam := by
          have : (⟨x_s + algebraMap ℚ FE c0 * y_s - algebraMap ℚ FE lam, hden_mem⟩ : (Q i).v) =
              ⟨x_s, hxi⟩ + algebraMap ℚ (Q i).v c0 * ⟨y_s, hyi⟩ - algebraMap ℚ (Q i).v lam := rfl
          rw [this, map_sub, map_add, map_mul, AlgHom.commutes, AlgHom.commutes, hrxi, hryi]
          simp [proj_c0]
        have hden_ne : proj_c0 v - lam ≠ 0 := sub_ne_zero.mpr fun h0 =>
          hlam (Finset.mem_image.mpr ⟨v, hfin_XE.mem_toFinset.mpr hvX, h0⟩)
        exact (Q i).inv_mem_of_res_ne_zero hden_mem (hden_res.trans_ne hden_ne)
      · -- At Pinf: x_s = z/w, y_s = -1/w where z, w ∈ Pinf.v, res z = 0, res w = 0.
        -- So x_s + c0 y_s - lam = (z - c0 - lam w) / w, hence α = w / (z - c0 - lam w) ∈ Pinf.v with res 0!
        have hQ_inf : (Q i).v = Pinf.v := (hQv i).trans hinf
        have hy_ne : y_s ≠ 0 := fun h0 => hy_inf (h0 ▸ Pinf.v.zero_mem)
        have hwi : (-1 / y_s) ∈ (Q i).v := by
          rw [hQ_inf]
          have : (-1 / y_s : FE) = -(y_s⁻¹) := by ring
          rw [this]; exact Pinf.v.neg_mem (Pinf.inv_mem_of_not_mem hy_inf)
        have hwi0 : (Q i).res ⟨-1 / y_s, hwi⟩ = 0 := by
          have : (-1 / y_s : FE) = -(y_s⁻¹) := by ring
          have hsub : (⟨-1 / y_s, hwi⟩ : (Q i).v) = -⟨y_s⁻¹, (Q i).inv_mem_of_not_mem (hQ_inf ▸ hy_inf)⟩ :=
            Subtype.ext this
          rw [hsub, map_neg, (Q i).res_inv_zero_of_not_mem (hQ_inf ▸ hy_inf), neg_zero]
        -- Also x_s / y_s ∈ (Q i).v with res = 0 (from y_s^2 = x_s^3 + a x_s + b, (x_s/y_s)^3 = 1/y_s - ...).
        have hzi : x_s / y_s ∈ (Q i).v := by
          by_contra hnot
          have hinv : y_s / x_s ∈ (Q i).v := by
            have hx_ne : x_s ≠ 0 := fun h0 => hx_inf (h0 ▸ Pinf.v.zero_mem)
            have : y_s / x_s = (x_s / y_s)⁻¹ := by field_simp [hx_ne, hy_ne]
            rw [this]; exact (Q i).inv_mem_of_not_mem hnot
          have hinv0 : (Q i).res ⟨y_s / x_s, hinv⟩ = 0 := by
            have hx_ne : x_s ≠ 0 := fun h0 => hx_inf (h0 ▸ Pinf.v.zero_mem)
            have hsub : (⟨y_s / x_s, hinv⟩ : (Q i).v) = ⟨(x_s / y_s)⁻¹, (Q i).inv_mem_of_not_mem hnot⟩ :=
              Subtype.ext (by field_simp [hx_ne, hy_ne])
            rw [hsub]; exact (Q i).res_inv_zero_of_not_mem hnot
          have hxi_mem : x_s⁻¹ ∈ (Q i).v := (Q i).inv_mem_of_not_mem (hQ_inf ▸ hx_inf)
          have hxi0 : (Q i).res ⟨x_s⁻¹, hxi_mem⟩ = 0 := (Q i).res_inv_zero_of_not_mem (hQ_inf ▸ hx_inf)
          have hrel : (⟨y_s / x_s, hinv⟩ : (Q i).v) ^ 2 * ⟨x_s⁻¹, hxi_mem⟩ =
              1 + algebraMap ℚ (Q i).v a * ⟨x_s⁻¹, hxi_mem⟩ ^ 2 +
              algebraMap ℚ (Q i).v b * ⟨x_s⁻¹, hxi_mem⟩ ^ 3 := by
            have hx_ne : x_s ≠ 0 := fun h0 => hx_inf (h0 ▸ Pinf.v.zero_mem)
            apply Subtype.ext
            change (y_s / x_s) ^ 2 * x_s⁻¹ = 1 + algebraMap ℚ FE a * x_s⁻¹ ^ 2 + algebraMap ℚ FE b * x_s⁻¹ ^ 3
            field_simp [hx_ne]
            linear_combination hys_eq
          have hr := congrArg (Q i).res hrel
          simp only [map_add, map_mul, map_pow, map_one, AlgHom.commutes, hinv0, hxi0,
            zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero] at hr
          exact zero_ne_one hr
        have hzi0 : (Q i).res ⟨x_s / y_s, hzi⟩ = 0 := by
          have hyi_mem : y_s⁻¹ ∈ (Q i).v := (Q i).inv_mem_of_not_mem (hQ_inf ▸ hy_inf)
          have hyi0 : (Q i).res ⟨y_s⁻¹, hyi_mem⟩ = 0 := (Q i).res_inv_zero_of_not_mem (hQ_inf ▸ hy_inf)
          have hrel : (⟨x_s / y_s, hzi⟩ : (Q i).v) ^ 3 = ⟨y_s⁻¹, hyi_mem⟩ -
              algebraMap ℚ (Q i).v a * ⟨x_s / y_s, hzi⟩ * ⟨y_s⁻¹, hyi_mem⟩ ^ 2 -
              algebraMap ℚ (Q i).v b * ⟨y_s⁻¹, hyi_mem⟩ ^ 3 := by
            apply Subtype.ext
            change (x_s / y_s) ^ 3 = y_s⁻¹ - algebraMap ℚ FE a * (x_s / y_s) * y_s⁻¹ ^ 2 -
              algebraMap ℚ FE b * y_s⁻¹ ^ 3
            field_simp [hy_ne]
            linear_combination -hys_eq
          have hr := congrArg (Q i).res hrel
          simp only [map_sub, map_mul, map_pow, AlgHom.commutes, hyi0,
            zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), mul_zero, sub_zero] at hr
          exact eq_zero_of_pow_eq_zero hr
        have hden_mem : x_s / y_s + algebraMap ℚ FE c0 - algebraMap ℚ FE lam * y_s⁻¹ ∈ (Q i).v :=
          (Q i).v.sub_mem ((Q i).v.add_mem hzi ((Q i).v.algebraMap_mem c0))
            ((Q i).v.mul_mem ((Q i).v.algebraMap_mem lam) ((Q i).inv_mem_of_not_mem (hQ_inf ▸ hy_inf)))
        have hden_res : (Q i).res ⟨_, hden_mem⟩ = c0 := by
          have : (⟨x_s / y_s + algebraMap ℚ FE c0 - algebraMap ℚ FE lam * y_s⁻¹, hden_mem⟩ : (Q i).v) =
              ⟨x_s / y_s, hzi⟩ + algebraMap ℚ (Q i).v c0 -
              algebraMap ℚ (Q i).v lam * ⟨y_s⁻¹, (Q i).inv_mem_of_not_mem (hQ_inf ▸ hy_inf)⟩ := rfl
          rw [this, map_sub, map_add, map_mul, AlgHom.commutes, AlgHom.commutes, hzi0,
            (Q i).res_inv_zero_of_not_mem (hQ_inf ▸ hy_inf), zero_add, mul_zero, sub_zero]
          rfl
        have hα_eq : α = y_s⁻¹ / (x_s / y_s + algebraMap ℚ FE c0 - algebraMap ℚ FE lam * y_s⁻¹) := by
          dsimp only [α]
          have hne_d : x_s / y_s + algebraMap ℚ FE c0 - algebraMap ℚ FE lam * y_s⁻¹ ≠ 0 := fun h0 =>
            hc0_ne (hden_res.symm.trans (by
              have : (⟨_, hden_mem⟩ : (Q i).v) = 0 := Subtype.ext h0; rw [this, map_zero]))
          have hne_d2 : x_s + algebraMap ℚ FE c0 * y_s - algebraMap ℚ FE lam ≠ 0 := by
            intro h0; apply hne_d
            have : x_s / y_s + algebraMap ℚ FE c0 - algebraMap ℚ FE lam * y_s⁻¹ =
                (x_s + algebraMap ℚ FE c0 * y_s - algebraMap ℚ FE lam) / y_s := by field_simp [hy_ne]
            rw [this, h0, zero_div]
          rw [eq_div_iff hne_d]
          field_simp [hy_ne, hne_d2]
        rw [hα_eq]
        exact (Q i).div_mem ((Q i).inv_mem_of_not_mem (hQ_inf ▸ hy_inf)) hden_mem (hden_res.trans_ne hc0_ne)
    let valα : Fin r → ℚ := fun i => (Q i).res ⟨α, hα_mem i⟩
    have hvalα_inj : Function.Injective valα := by
      have hvalα_eq : ∀ i : Fin r,
          (∃ v ∈ X E q, (eS i).1 = PEV v ∧ valα i = (proj_c0 v - lam)⁻¹) ∨
          ((eS i).1 = Pinf.v ∧ valα i = 0) := by
        intro i
        rcases hQ_info i with ⟨v, hvX, hev, hxi, hyi, hrxi, hryi⟩ | hinf
        · left
          refine ⟨v, hvX, hev, ?_⟩
          have hden_mem : x_s + algebraMap ℚ FE c0 * y_s - algebraMap ℚ FE lam ∈ (Q i).v :=
            (Q i).v.sub_mem ((Q i).v.add_mem hxi ((Q i).v.mul_mem ((Q i).v.algebraMap_mem c0) hyi))
              ((Q i).v.algebraMap_mem lam)
          have hden_res : (Q i).res ⟨_, hden_mem⟩ = proj_c0 v - lam := by
            have : (⟨x_s + algebraMap ℚ FE c0 * y_s - algebraMap ℚ FE lam, hden_mem⟩ : (Q i).v) =
                ⟨x_s, hxi⟩ + algebraMap ℚ (Q i).v c0 * ⟨y_s, hyi⟩ - algebraMap ℚ (Q i).v lam := rfl
            rw [this, map_sub, map_add, map_mul, AlgHom.commutes, AlgHom.commutes, hrxi, hryi]
            simp [proj_c0]
          have hden_ne : proj_c0 v - lam ≠ 0 := sub_ne_zero.mpr fun h0 =>
            hlam (Finset.mem_image.mpr ⟨v, hfin_XE.mem_toFinset.mpr hvX, h0⟩)
          have h1 : (⟨α, hα_mem i⟩ : (Q i).v) * ⟨_, hden_mem⟩ = 1 := by
            apply Subtype.ext
            have hneF : x_s + algebraMap ℚ FE c0 * y_s - algebraMap ℚ FE lam ≠ 0 := fun h0 =>
              hden_ne (hden_res.symm.trans (by
                have : (⟨_, hden_mem⟩ : (Q i).v) = 0 := Subtype.ext h0; rw [this, map_zero]))
            exact inv_mul_cancel₀ hneF
          have hr := congrArg (Q i).res h1
          rw [map_mul, hden_res, map_one] at hr
          exact eq_inv_of_mul_eq_one_left hr
        · right
          refine ⟨hinf, ?_⟩
          have hQ_inf : (Q i).v = Pinf.v := (hQv i).trans hinf
          -- Since α⁻¹ = x_s + c0 y_s - lam ∉ Pinf.v, res(α) = 0!
          refine (Q i).res_zero_of_inv_not_mem (hα_mem i) ?_
          rw [inv_inv]
          intro hmem_d
          have hy_ne : y_s ≠ 0 := fun h0 => hy_inf (h0 ▸ Pinf.v.zero_mem)
          -- Multiply by y_s⁻¹: x_s/y_s + c0 - lam y_s⁻¹ = (x_s + c0 y_s - lam) * y_s⁻¹ has res = 0, contradicting c0 ≠ 0!
          have hyi_mem : y_s⁻¹ ∈ (Q i).v := (Q i).inv_mem_of_not_mem (hQ_inf ▸ hy_inf)
          have hyi0 : (Q i).res ⟨y_s⁻¹, hyi_mem⟩ = 0 := (Q i).res_inv_zero_of_not_mem (hQ_inf ▸ hy_inf)
          have hzi : x_s / y_s ∈ (Q i).v := by
            have : x_s / y_s = (x_s + algebraMap ℚ FE c0 * y_s - algebraMap ℚ FE lam) * y_s⁻¹ -
                algebraMap ℚ FE c0 + algebraMap ℚ FE lam * y_s⁻¹ := by field_simp [hy_ne]; ring
            rw [this]
            exact (Q i).v.add_mem ((Q i).v.sub_mem ((Q i).v.mul_mem hmem_d hyi_mem)
              ((Q i).v.algebraMap_mem c0)) ((Q i).v.mul_mem ((Q i).v.algebraMap_mem lam) hyi_mem)
          have hzi0 : (Q i).res ⟨x_s / y_s, hzi⟩ = 0 := by
            have hrel : (⟨x_s / y_s, hzi⟩ : (Q i).v) ^ 3 = ⟨y_s⁻¹, hyi_mem⟩ -
                algebraMap ℚ (Q i).v a * ⟨x_s / y_s, hzi⟩ * ⟨y_s⁻¹, hyi_mem⟩ ^ 2 -
                algebraMap ℚ (Q i).v b * ⟨y_s⁻¹, hyi_mem⟩ ^ 3 := by
              apply Subtype.ext
              change (x_s / y_s) ^ 3 = y_s⁻¹ - algebraMap ℚ FE a * (x_s / y_s) * y_s⁻¹ ^ 2 -
                algebraMap ℚ FE b * y_s⁻¹ ^ 3
              field_simp [hy_ne]; linear_combination -hys_eq
            have hr := congrArg (Q i).res hrel
            simp only [map_sub, map_mul, map_pow, AlgHom.commutes, hyi0,
              zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), mul_zero, sub_zero] at hr
            exact eq_zero_of_pow_eq_zero hr
          have hprod : (⟨x_s + algebraMap ℚ FE c0 * y_s - algebraMap ℚ FE lam, hmem_d⟩ : (Q i).v) *
              ⟨y_s⁻¹, hyi_mem⟩ = ⟨x_s / y_s, hzi⟩ + algebraMap ℚ (Q i).v c0 -
              algebraMap ℚ (Q i).v lam * ⟨y_s⁻¹, hyi_mem⟩ := by
            apply Subtype.ext
            change (x_s + algebraMap ℚ FE c0 * y_s - algebraMap ℚ FE lam) * y_s⁻¹ =
              x_s / y_s + algebraMap ℚ FE c0 - algebraMap ℚ FE lam * y_s⁻¹
            field_simp [hy_ne]
          have hr := congrArg (Q i).res hprod
          simp only [map_mul, map_sub, map_add, AlgHom.commutes, hyi0, hzi0,
            mul_zero, zero_add, sub_zero, Algebra.algebraMap_self, RingHom.id_apply] at hr
          exact hc0_ne hr.symm
      intro i j hij
      rcases hvalα_eq i with ⟨vi, hvi, hei, hval_i⟩ | ⟨hei, hval_i⟩ <;>
        rcases hvalα_eq j with ⟨vj, hvj, hej, hval_j⟩ | ⟨hej, hval_j⟩
      · have hp_eq : proj_c0 vi = proj_c0 vj := by
          have : (proj_c0 vi - lam)⁻¹ = (proj_c0 vj - lam)⁻¹ := hval_i.symm.trans (hij.trans hval_j)
          have h1 := inv_injective this
          linarith
        have hv_eq : vi = vj := hproj_inj hvi hvj hp_eq
        exact hQ_inj ((hQv i).trans (hei.trans (by rw [hv_eq]; exact hej.symm.trans (hQv j).symm)))
      · exfalso
        have h0 : (proj_c0 vi - lam)⁻¹ = 0 := hval_i.symm.trans (hij.trans hval_j)
        have hne : proj_c0 vi - lam ≠ 0 := sub_ne_zero.mpr fun h =>
          hlam (Finset.mem_image.mpr ⟨vi, hfin_XE.mem_toFinset.mpr hvi, h⟩)
        exact (inv_ne_zero hne) h0
      · exfalso
        have h0 : (proj_c0 vj - lam)⁻¹ = 0 := hval_j.symm.trans (hij.symm.trans hval_i)
        have hne : proj_c0 vj - lam ≠ 0 := sub_ne_zero.mpr fun h =>
          hlam (Finset.mem_image.mpr ⟨vj, hfin_XE.mem_toFinset.mpr hvj, h⟩)
        exact (inv_ne_zero hne) h0
      · exact hQ_inj ((hQv i).trans (hei.trans (hej.symm.trans (hQv j).symm)))
    -- Build Lagrange basis functions f i = L_i(α) ∈ FE!
    let f : Fin r → FE := fun i =>
      ∏ k ∈ Finset.univ.erase i, (α - algebraMap ℚ FE (valα k)) *
        algebraMap ℚ FE (valα i - valα k)⁻¹
    have hf_mem : ∀ i j : Fin r, f i ∈ (Q j).v := fun i j =>
      Subalgebra.prod_mem _ fun k _ =>
        (Q j).v.mul_mem ((Q j).v.sub_mem (hα_mem j) ((Q j).v.algebraMap_mem _))
          ((Q j).v.algebraMap_mem _)
    have hf_delta : ∀ i j : Fin r, (Q j).res ⟨f i, hf_mem i j⟩ = if i = j then 1 else 0 := by
      intro i j
      have hsub : (⟨f i, hf_mem i j⟩ : (Q j).v) =
          ∏ k ∈ Finset.univ.erase i,
            (⟨α, hα_mem j⟩ - algebraMap ℚ (Q j).v (valα k)) *
              algebraMap ℚ (Q j).v (valα i - valα k)⁻¹ := by
        apply Subtype.ext; simp [f]
      rw [hsub, map_prod]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl]
        refine Finset.prod_eq_one fun k hk => ?_
        have hne : valα i - valα k ≠ 0 :=
          sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hk).1 (hvalα_inj h).symm
        simp only [map_mul, map_sub, AlgHom.commutes]
        exact mul_inv_cancel₀ hne
      · rw [if_neg hij]
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) ?_
        simp only [map_mul, map_sub, AlgHom.commutes]
        change (valα j - valα j) * (valα i - valα j)⁻¹ = 0
        rw [sub_self, zero_mul]
    have hle := pole_count_le_finrank hc_tr hfin_t hfd_t Q hc_pole f hf_mem hf_delta
    rwa [rat_totalDegree] at hle
  have hineq2 : (X E q).ncard + 1 ≤ (X l p).ncard + (poly l).totalDegree := by
    omega
  exact ⟨E, ce, a, b, p, q, hce, hrat_E, hE_one, hE_deg, hdisc, hisoE, hineq1, hineq2⟩

end Conjectures.CenterManuscripts.ModelOpenExistencePointed

