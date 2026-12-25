import Mathlib
import Conjectures.CenterManuscripts.NodeFixedSectionProjection.GenericPolyCount

noncomputable section

namespace Conjectures.CenterManuscripts.NodeAlg

open MvPolynomial IntermediateField Module Curve

private lemma ker_aeval_eq_span {L' : Type} [Field L'] (w : L' × L') :
    RingHom.ker (aeval ![w.1, w.2] : MvPolynomial (Fin 2) L' →ₐ[L'] L').toRingHom =
      Ideal.span {X 0 - C w.1, X 1 - C w.2} := by
  apply le_antisymm
  · intro p hp
    have hp0 : aeval ![w.1, w.2] p = 0 := hp
    let sh : MvPolynomial (Fin 2) L' →ₐ[L'] MvPolynomial (Fin 2) L' :=
      aeval ![X 0 + C w.1, X 1 + C w.2]
    let unsh : MvPolynomial (Fin 2) L' →ₐ[L'] MvPolynomial (Fin 2) L' :=
      aeval ![X 0 - C w.1, X 1 - C w.2]
    have hcomp : unsh.comp sh = AlgHom.id L' _ := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [sh, unsh]
    have hc0 : (sh p).coeff 0 = 0 := by
      have h1 : aeval ![(0 : L'), 0] (sh p) = (sh p).coeff 0 := by
        rw [MvPolynomial.as_sum (sh p), map_sum, Finset.sum_eq_single 0
          (fun m _ hne => by
            rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
            by_cases h0 : m 0 = 0
            · have h1 : m 1 ≠ 0 := fun h1 => hne (Finsupp.ext fun i => by fin_cases i <;> assumption)
              simp [h1]
            · simp [h0])
          (fun hn => by simp [notMem_support_iff.mp hn])]
        simp
      rw [← h1]
      have h2 : (aeval ![(0 : L'), 0]).comp sh = aeval ![w.1, w.2] := by
        apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [sh]
      exact (DFunLike.congr_fun h2 p).trans hp0
    have hsh_mem : sh p ∈ Ideal.span {X 0, X 1} := by
      rw [MvPolynomial.as_sum (sh p)]
      refine Ideal.sum_mem _ fun m _ => ?_
      by_cases hm0 : m = 0
      · rw [hm0, hc0]; simp
      · rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
        by_cases h0 : m 0 = 0
        · have h1 : 1 ≤ m 1 := by
            have : m 1 ≠ 0 := fun h1 => hm0 (Finsupp.ext fun i => by fin_cases i <;> assumption); omega
          rw [show m 1 = (m 1 - 1) + 1 by omega, pow_succ]
          exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _
            (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))))
        · rw [show m 0 = (m 0 - 1) + 1 by omega, pow_succ]
          exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
            (Ideal.subset_span (Set.mem_insert _ _))))
    have : p = unsh (sh p) := (DFunLike.congr_fun hcomp p).symm
    rw [this]
    refine Submodule.span_induction (p := fun q _ => unsh q ∈ Ideal.span {X 0 - C w.1, X 1 - C w.2})
      (fun q hq => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl
        · simpa [unsh] using Ideal.subset_span (by simp)
        · simpa [unsh] using Ideal.subset_span (by simp))
      (by simp) (fun a b _ _ ha hb => by rw [map_add]; exact Ideal.add_mem _ ha hb)
      (fun r a _ ha => by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ha) hsh_mem
  · refine Ideal.span_le.mpr fun q hq => ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl <;> change aeval ![w.1, w.2] _ = 0 <;> simp

private lemma taylor1_mem_sq {L' : Type} [Field L'] (w : L' × L') (p : MvPolynomial (Fin 2) L') :
    p - C (aeval ![w.1, w.2] p) -
      C (aeval ![w.1, w.2] (pderiv 0 p)) * (X 0 - C w.1) -
      C (aeval ![w.1, w.2] (pderiv 1 p)) * (X 1 - C w.2) ∈
      (RingHom.ker (aeval ![w.1, w.2] : MvPolynomial (Fin 2) L' →ₐ[L'] L').toRingHom) ^ 2 := by
  let u₀ : MvPolynomial (Fin 2) L' := X 0 - C w.1
  let u₁ : MvPolynomial (Fin 2) L' := X 1 - C w.2
  let mw : Ideal (MvPolynomial (Fin 2) L') := RingHom.ker (aeval ![w.1, w.2] : MvPolynomial (Fin 2) L' →ₐ[L'] L').toRingHom
  have hu0 : u₀ ∈ mw := by change aeval ![w.1, w.2] u₀ = 0; simp [u₀]
  have hu1 : u₁ ∈ mw := by change aeval ![w.1, w.2] u₁ = 0; simp [u₁]
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add f₁ f₂ hf1 hf2 =>
    have : f₁ + f₂ - C (aeval ![w.1, w.2] (f₁ + f₂)) -
          C (aeval ![w.1, w.2] (pderiv 0 (f₁ + f₂))) * u₀ -
          C (aeval ![w.1, w.2] (pderiv 1 (f₁ + f₂))) * u₁ =
        (f₁ - C (aeval ![w.1, w.2] f₁) - C (aeval ![w.1, w.2] (pderiv 0 f₁)) * u₀ -
          C (aeval ![w.1, w.2] (pderiv 1 f₁)) * u₁) +
        (f₂ - C (aeval ![w.1, w.2] f₂) - C (aeval ![w.1, w.2] (pderiv 0 f₂)) * u₀ -
          C (aeval ![w.1, w.2] (pderiv 1 f₂)) * u₁) := by
      simp only [map_add]; ring
    rw [this]; exact Ideal.add_mem _ hf1 hf2
  | mul_X f k hf =>
    let r := f - C (aeval ![w.1, w.2] f) -
      C (aeval ![w.1, w.2] (pderiv 0 f)) * u₀ - C (aeval ![w.1, w.2] (pderiv 1 f)) * u₁
    have hfm : f - C (aeval ![w.1, w.2] f) ∈ mw := by change aeval ![w.1, w.2] _ = 0; simp
    fin_cases k
    · rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl]
      have hid : f * X 0 - C (aeval ![w.1, w.2] (f * X 0)) -
            C (aeval ![w.1, w.2] (pderiv 0 (f * X 0))) * u₀ -
            C (aeval ![w.1, w.2] (pderiv 1 (f * X 0))) * u₁ =
          r * C w.1 + (f - C (aeval ![w.1, w.2] f)) * u₀ := by
        simp only [r, u₀, u₁, map_mul, Derivation.leibniz, pderiv_X_self,
          pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul, mul_one, mul_zero, add_zero,
          map_add, map_zero, aeval_X, Matrix.cons_val_zero, C_mul, C_add, C_0]; ring
      rw [hid]; exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hf)
        (by rw [pow_two]; exact Ideal.mul_mem_mul hfm hu0)
    · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl]
      have hid : f * X 1 - C (aeval ![w.1, w.2] (f * X 1)) -
            C (aeval ![w.1, w.2] (pderiv 0 (f * X 1))) * u₀ -
            C (aeval ![w.1, w.2] (pderiv 1 (f * X 1))) * u₁ =
          r * C w.2 + (f - C (aeval ![w.1, w.2] f)) * u₁ := by
        simp only [r, u₀, u₁, map_mul, Derivation.leibniz, pderiv_X_self,
          pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_one, mul_zero, add_zero,
          map_add, map_zero, aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one, C_mul, C_add, C_0]; ring
      rw [hid]; exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hf)
        (by rw [pow_two]; exact Ideal.mul_mem_mul hfm hu1)

private lemma comm_pderiv_01 {L' : Type} [CommRing L'] (f : MvPolynomial (Fin 2) L') :
    pderiv 1 (pderiv 0 f) = pderiv 0 (pderiv 1 f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | mul_X a k ha =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, ha]
    fin_cases k
    · simp only [pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        mul_one, mul_zero, add_zero, zero_add, pderiv_C, Derivation.leibniz, smul_eq_mul]
      rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl]
      simp only [pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, ha, Derivation.map_one_eq_zero, map_zero]; ring
    · simp only [pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        mul_one, mul_zero, add_zero, zero_add, pderiv_C, Derivation.leibniz, smul_eq_mul]
      rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl]
      simp only [pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, ha, Derivation.map_one_eq_zero, map_zero]; ring

private lemma crt_finrank_of_iInf {L' : Type} [Field L']
    (Wf : Finset (L' × L'))
    (J_L : Ideal (MvPolynomial (Fin 2) L'))
    (hJL_eq : J_L = ⨅ w ∈ Wf,
      RingHom.ker (aeval ![w.1, w.2] : MvPolynomial (Fin 2) L' →ₐ[L'] L').toRingHom) :
    FiniteDimensional L' (MvPolynomial (Fin 2) L' ⧸ J_L) ∧
    Module.finrank L' (MvPolynomial (Fin 2) L' ⧸ J_L) = Wf.card := by
  classical
  let ev : MvPolynomial (Fin 2) L' →ₐ[L'] (Wf → L') :=
    { toFun := fun p w => aeval ![w.val.1, w.val.2] p
      map_one' := funext fun _ => map_one _
      map_mul' := fun p q => funext fun _ => map_mul _ _ _
      map_zero' := funext fun _ => map_zero _
      map_add' := fun p q => funext fun _ => map_add _ _ _
      commutes' := fun c => funext fun _ => aeval_C _ c }
  have hker : RingHom.ker ev.toRingHom = J_L := by
    rw [hJL_eq]; ext p
    simp only [RingHom.mem_ker, Ideal.mem_iInf]
    constructor
    · intro hp w hw; exact congrFun hp ⟨w, hw⟩
    · intro hp; funext ⟨w, hw⟩; exact hp w hw
  have hsurj : Function.Surjective ev := by
    intro g
    let lag (w : L' × L') : MvPolynomial (Fin 2) L' :=
      ∏ u ∈ Wf.erase w,
        if u.1 ≠ w.1 then C (w.1 - u.1)⁻¹ * (X 0 - C u.1)
        else C (w.2 - u.2)⁻¹ * (X 1 - C u.2)
    refine ⟨∑ w : Wf, C (g w) * lag w.val, funext fun ⟨v, hv⟩ => ?_⟩
    change aeval ![v.1, v.2] (∑ w : Wf, C (g w) * lag w.val) = g ⟨v, hv⟩
    rw [map_sum]
    have hdiag (w : L' × L') (hw : w ∈ Wf) :
        aeval ![v.1, v.2] (lag w) = if w = v then 1 else 0 := by
      dsimp only [lag]; rw [map_prod]
      by_cases hwv : w = v
      · subst hwv; rw [if_pos rfl]
        refine Finset.prod_eq_one fun u hu => ?_
        have hne : u ≠ w := (Finset.mem_erase.mp hu).1
        by_cases h1 : u.1 ≠ w.1
        · rw [if_pos h1]; simp [inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm h1))]
        · rw [if_neg h1]; push Not at h1
          have h2 : u.2 ≠ w.2 := fun he => hne (Prod.ext h1 he)
          simp [inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm h2))]
      · rw [if_neg hwv]
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hwv, hv⟩) ?_
        by_cases h1 : v.1 ≠ w.1 <;> simp [h1]
    rw [Finset.sum_eq_single ⟨v, hv⟩
      (fun w _ hne => by
        rw [map_mul, aeval_C, hdiag w.val w.property, if_neg (fun he => hne (Subtype.ext he)), mul_zero])
      (fun hn => (hn (Finset.mem_univ _)).elim)]
    rw [map_mul, aeval_C, hdiag v hv, if_pos rfl, mul_one]; rfl
  rw [← hker]
  let e_all : (MvPolynomial (Fin 2) L' ⧸ RingHom.ker ev.toRingHom) ≃ₐ[L'] (Wf → L') :=
    Ideal.quotientKerAlgEquivOfSurjective hsurj
  exact ⟨e_all.symm.toLinearEquiv.finiteDimensional, by
    rw [e_all.toLinearEquiv.finrank_eq, Module.finrank_pi, Fintype.card_coe]⟩

/-- For a polynomial `g ∈ L'[X₀, X₁]` over an algebraically closed field `L'`, let
`J_L = ⟨g, ∂₀g, ∂₁g⟩` and `W' = {w ∈ L' × L' | g(w) = ∂₀g(w) = ∂₁g(w) = 0}`.
If `W'` is finite and the Hessian `g_XX(w) g_YY(w) - g_XY(w)^2 ≠ 0` at every `w ∈ W'`,
then `J_L = ⋂_{w ∈ W'} 𝔪_w` and `finrank L' (L'[X₀, X₁] ⧸ J_L) = W'.ncard`. -/
lemma node_ideal_eq_iInf_and_finrank {L' : Type} [Field L'] [IsAlgClosed L'] [CharZero L']
    (g : MvPolynomial (Fin 2) L')
    {W' : Set (L' × L')}
    (hW_def : W' = {w | aeval ![w.1, w.2] g = 0 ∧
      aeval ![w.1, w.2] (pderiv 0 g) = 0 ∧ aeval ![w.1, w.2] (pderiv 1 g) = 0})
    (hW_fin : W'.Finite)
    (hHess : ∀ w ∈ W',
      aeval ![w.1, w.2] (pderiv 0 (pderiv 0 g)) * aeval ![w.1, w.2] (pderiv 1 (pderiv 1 g)) -
        (aeval ![w.1, w.2] (pderiv 0 (pderiv 1 g))) ^ 2 ≠ 0) :
    let J_L : Ideal (MvPolynomial (Fin 2) L') := Ideal.span {g, pderiv 0 g, pderiv 1 g}
    let 𝔪 : L' × L' → Ideal (MvPolynomial (Fin 2) L') := fun w =>
      RingHom.ker (aeval ![w.1, w.2] : MvPolynomial (Fin 2) L' →ₐ[L'] L').toRingHom
    J_L = ⨅ w ∈ hW_fin.toFinset, 𝔪 w ∧
    FiniteDimensional L' (MvPolynomial (Fin 2) L' ⧸ J_L) ∧
    Module.finrank L' (MvPolynomial (Fin 2) L' ⧸ J_L) = W'.ncard := by
  classical
  intro J_L 𝔪
  let Wf := hW_fin.toFinset
  have h𝔪_eq_span (w : L' × L') : 𝔪 w = Ideal.span {X 0 - C w.1, X 1 - C w.2} := ker_aeval_eq_span w
  have hJL_le : J_L ≤ ⨅ w ∈ Wf, 𝔪 w := by
    refine le_iInf fun w => le_iInf fun hw => Ideal.span_le.mpr fun q hq => ?_
    have hw' : w ∈ W' := hW_fin.mem_toFinset.mp hw
    rw [hW_def] at hw'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl
    · exact hw'.1
    · exact hw'.2.1
    · exact hw'.2.2
  have htaylor1 := taylor1_mem_sq (L' := L')
  have hcomm_pd := comm_pderiv_01 (L' := L')
  -- Step 1: J_L = ⨅ w ∈ Wf, 𝔪 w via local Nakayama at every maximal ideal!
  have hJL_eq : J_L = ⨅ w ∈ Wf, 𝔪 w := by
    apply le_antisymm hJL_le
    intro h hh
    let I_h : Ideal (MvPolynomial (Fin 2) L') :=
      { carrier := {r | r * h ∈ J_L}, add_mem' := fun {a b} ha hb => by change (a + b) * h ∈ J_L; rw [add_mul]; exact J_L.add_mem ha hb
        zero_mem' := by change 0 * h ∈ J_L; simp
        smul_mem' := fun r {a} ha => by change (r * a) * h ∈ J_L; rw [mul_assoc]; exact J_L.mul_mem_left r ha }
    have htop : I_h = ⊤ := by
      by_contra hnt
      obtain ⟨M, hM_max, hIM⟩ := Ideal.exists_le_maximal I_h hnt
      by_cases hJM : J_L ≤ M
      · obtain ⟨w, hw_eq⟩ := (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.mp hM_max)
        let wp : L' × L' := (w 0, w 1)
        have hM_eq : M = 𝔪 wp := by
          ext q; rw [hw_eq, MvPolynomial.mem_vanishingIdeal_singleton_iff]
          change aeval w q = 0 ↔ aeval ![w 0, w 1] q = 0
          conv_lhs => rw [show w = ![w 0, w 1] by ext i; fin_cases i <;> rfl]
        have hwp_mem : wp ∈ W' := by
          rw [hW_def]; refine ⟨?_, ?_, ?_⟩
          · change g ∈ 𝔪 wp; rw [← hM_eq]; exact hJM (Ideal.subset_span (by simp))
          · change pderiv 0 g ∈ 𝔪 wp; rw [← hM_eq]; exact hJM (Ideal.subset_span (by simp))
          · change pderiv 1 g ∈ 𝔪 wp; rw [← hM_eq]; exact hJM (Ideal.subset_span (by simp))
        have hh_m : h ∈ 𝔪 wp := (Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hh wp)) (hW_fin.mem_toFinset.mpr hwp_mem)
        have hM_prime : (𝔪 wp).IsPrime := RingHom.ker_isPrime _
        letI : (𝔪 wp).IsPrime := hM_prime
        let O := Localization.AtPrime (𝔪 wp)
        let ι : MvPolynomial (Fin 2) L' →+* O := algebraMap _ O
        let Jw : Ideal O := J_L.map ι
        let Mw : Ideal O := (𝔪 wp).map ι
        have hMw_le : Mw ≤ Jw ⊔ Mw ^ 2 := by
          conv_lhs => rw [show Mw = Ideal.span {ι (X 0 - C wp.1), ι (X 1 - C wp.2)} by
            simp [Mw, h𝔪_eq_span, Ideal.map_span]]
          refine Ideal.span_le.mpr fun q hq => ?_
          let u₀ : MvPolynomial (Fin 2) L' := X 0 - C wp.1
          let u₁ : MvPolynomial (Fin 2) L' := X 1 - C wp.2
          let a := aeval ![wp.1, wp.2] (pderiv 0 (pderiv 0 g))
          let b := aeval ![wp.1, wp.2] (pderiv 0 (pderiv 1 g))
          let c := aeval ![wp.1, wp.2] (pderiv 1 (pderiv 1 g))
          have hdet : a * c - b ^ 2 ≠ 0 := hHess wp hwp_mem
          have ht0 : pderiv 0 g - C a * u₀ - C b * u₁ ∈ (𝔪 wp) ^ 2 := by
            have := htaylor1 wp (pderiv 0 g)
            have h0 : aeval ![wp.1, wp.2] (pderiv 0 g) = 0 := (hW_def ▸ hwp_mem).2.1
            have hb' : pderiv 1 (pderiv 0 g) = pderiv 0 (pderiv 1 g) := hcomm_pd g
            rw [h0, map_zero, sub_zero, hb'] at this; exact this
          have ht1 : pderiv 1 g - C b * u₀ - C c * u₁ ∈ (𝔪 wp) ^ 2 := by
            have := htaylor1 wp (pderiv 1 g)
            have h1 : aeval ![wp.1, wp.2] (pderiv 1 g) = 0 := (hW_def ▸ hwp_mem).2.2
            rw [h1, map_zero, sub_zero] at this; exact this
          have hu0_mem : u₀ ∈ J_L ⊔ (𝔪 wp) ^ 2 := by
            have hlin : C (a * c - b ^ 2) * u₀ =
                (C c * pderiv 0 g - C b * pderiv 1 g) -
                (C c * (pderiv 0 g - C a * u₀ - C b * u₁) -
                 C b * (pderiv 1 g - C b * u₀ - C c * u₁)) := by
              simp only [map_sub, map_mul, map_pow]; ring
            have hmem1 : C c * pderiv 0 g - C b * pderiv 1 g ∈ J_L :=
              J_L.sub_mem (J_L.mul_mem_left _ (Ideal.subset_span (by simp)))
                (J_L.mul_mem_left _ (Ideal.subset_span (by simp)))
            have hmem2 : C c * (pderiv 0 g - C a * u₀ - C b * u₁) -
                C b * (pderiv 1 g - C b * u₀ - C c * u₁) ∈ (𝔪 wp) ^ 2 :=
              Ideal.sub_mem _ (Ideal.mul_mem_left _ _ ht0) (Ideal.mul_mem_left _ _ ht1)
            have hprod : C (a * c - b ^ 2) * u₀ ∈ J_L ⊔ (𝔪 wp) ^ 2 := by
              rw [hlin]; exact Ideal.sub_mem _ (Ideal.mem_sup_left hmem1) (Ideal.mem_sup_right hmem2)
            have := Ideal.mul_mem_left (J_L ⊔ (𝔪 wp) ^ 2) (C (a * c - b ^ 2)⁻¹) hprod
            rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hdet, map_one, one_mul] at this
          have hu1_mem : u₁ ∈ J_L ⊔ (𝔪 wp) ^ 2 := by
            have hlin : C (a * c - b ^ 2) * u₁ =
                (C a * pderiv 1 g - C b * pderiv 0 g) -
                (C a * (pderiv 1 g - C b * u₀ - C c * u₁) -
                 C b * (pderiv 0 g - C a * u₀ - C b * u₁)) := by
              simp only [map_sub, map_mul, map_pow]; ring
            have hmem1 : C a * pderiv 1 g - C b * pderiv 0 g ∈ J_L :=
              J_L.sub_mem (J_L.mul_mem_left _ (Ideal.subset_span (by simp)))
                (J_L.mul_mem_left _ (Ideal.subset_span (by simp)))
            have hmem2 : C a * (pderiv 1 g - C b * u₀ - C c * u₁) -
                C b * (pderiv 0 g - C a * u₀ - C b * u₁) ∈ (𝔪 wp) ^ 2 :=
              Ideal.sub_mem _ (Ideal.mul_mem_left _ _ ht1) (Ideal.mul_mem_left _ _ ht0)
            have hprod : C (a * c - b ^ 2) * u₁ ∈ J_L ⊔ (𝔪 wp) ^ 2 := by
              rw [hlin]; exact Ideal.sub_mem _ (Ideal.mem_sup_left hmem1) (Ideal.mem_sup_right hmem2)
            have := Ideal.mul_mem_left (J_L ⊔ (𝔪 wp) ^ 2) (C (a * c - b ^ 2)⁻¹) hprod
            rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hdet, map_one, one_mul] at this
          have hmap_le : (J_L ⊔ (𝔪 wp) ^ 2).map ι ≤ Jw ⊔ Mw ^ 2 := by
            rw [Ideal.map_sup, Ideal.map_pow]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
          rcases hq with rfl | rfl
          · have hm : ι u₀ ∈ (J_L ⊔ (𝔪 wp) ^ 2).map ι := Ideal.mem_map_of_mem ι hu0_mem
            exact hmap_le hm
          · have hm : ι u₁ ∈ (J_L ⊔ (𝔪 wp) ^ 2).map ι := Ideal.mem_map_of_mem ι hu1_mem
            exact hmap_le hm
        -- Nakayama in O = Localization.AtPrime (𝔪 wp): Mw ≤ Jw!
        have hMw_le_Jw : Mw ≤ Jw := by
          let N : Submodule O (O ⧸ Jw) := Submodule.map (Submodule.mkQ Jw) Mw
          have hN_fg : N.FG := (IsNoetherian.noetherian Mw).map (Submodule.mkQ Jw)
          have hN_le : N ≤ Mw • N := by
            rintro _ ⟨x, hx, rfl⟩
            have h1 := hMw_le hx
            obtain ⟨j, hj, y, hy, rfl⟩ := Submodule.mem_sup.mp h1
            have hj0 : Submodule.mkQ Jw j = 0 := (Submodule.Quotient.mk_eq_zero Jw).mpr hj
            rw [map_add, hj0, zero_add]
            rw [pow_two] at hy
            refine Submodule.smul_induction_on hy (fun m hm n hn => by
              rw [map_smul]; exact Submodule.smul_mem_smul hm ⟨n, hn, rfl⟩)
              (fun a b ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
          have hjac : Mw ≤ Ideal.jacobson ⊥ := by
            have hloc : Mw = IsLocalRing.maximalIdeal O :=
              Localization.AtPrime.map_eq_maximalIdeal
            rw [hloc, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
          have hN_bot : N = ⊥ :=
            Submodule.eq_bot_of_le_smul_of_le_jacobson_bot Mw N hN_fg hN_le hjac
          intro x hx
          have : Submodule.mkQ Jw x ∈ N := ⟨x, hx, rfl⟩
          rw [hN_bot] at this
          exact (Submodule.Quotient.mk_eq_zero Jw).mp this
        have hh_Jw : ι h ∈ Jw := hMw_le_Jw (Ideal.mem_map_of_mem ι hh_m)
        obtain ⟨⟨x, s⟩, hxs⟩ := (IsLocalization.mem_map_algebraMap_iff (𝔪 wp).primeCompl O).mp hh_Jw
        have hrel : ∃ u : (𝔪 wp).primeCompl, u.val * (s.val * h) ∈ J_L := by
          have h1 : ι (s.val * h - x.val) = 0 := by
            rw [map_sub, map_mul, sub_eq_zero, mul_comm]
            exact hxs
          obtain ⟨u, hu⟩ := (IsLocalization.map_eq_zero_iff (𝔪 wp).primeCompl O _).mp h1
          refine ⟨u, ?_⟩
          have : u.val * (s.val * h) = u.val * x.val := by
            linear_combination hu
          rw [this]; exact J_L.mul_mem_left u.val x.property
        obtain ⟨u, hu⟩ := hrel
        have hmem_Ih : u.val * s.val ∈ I_h := by change (u.val * s.val) * h ∈ J_L; rwa [mul_assoc]
        have hmem_m : u.val * s.val ∈ 𝔪 wp := (SetLike.ext_iff.mp hM_eq (u.val * s.val)).mp (hIM hmem_Ih)
        exact (𝔪 wp).primeCompl.mul_mem u.property s.property hmem_m
      · obtain ⟨r, hrJ, hrM⟩ := SetLike.not_le_iff_exists.mp hJM
        have hrI : r ∈ I_h := by change r * h ∈ J_L; exact J_L.mul_mem_right h hrJ
        exact hrM (hIM hrI)
    have h1 : (1 : MvPolynomial (Fin 2) L') ∈ I_h := by rw [htop]; trivial
    simpa [I_h] using h1
  refine ⟨hJL_eq, ?_⟩
  have hcrt := crt_finrank_of_iInf Wf J_L hJL_eq
  exact ⟨hcrt.1, hcrt.2.trans (Set.ncard_eq_toFinset_card W' hW_fin).symm⟩

/-- Faithfully flat descent of ideal membership and quotient dimension over a field extension
`ι : F →+* L'`, plus primality and point count over `AlgebraicClosure F` from `Aut(L' / F)` transitivity. -/
lemma descent_node_ideal {F L' : Type} [Field F] [Field L'] [IsAlgClosed L']
    (ι : F →+* L')
    (J : Ideal (MvPolynomial (Fin 2) F))
    {W' : Set (L' × L')}
    (hW_fin : W'.Finite) (hW_ne : W'.Nonempty)
    {N : ℕ} (hW_card : W'.ncard = N)
    (hJL_eq :
      let 𝔪 : L' × L' → Ideal (MvPolynomial (Fin 2) L') := fun w =>
        RingHom.ker (aeval ![w.1, w.2] : MvPolynomial (Fin 2) L' →ₐ[L'] L').toRingHom
      J.map (MvPolynomial.map ι) = ⨅ w ∈ hW_fin.toFinset, 𝔪 w)
    (hJL_fin : Module.finrank L' (MvPolynomial (Fin 2) L' ⧸ J.map (MvPolynomial.map ι)) = N)
    (hJL_fd : FiniteDimensional L' (MvPolynomial (Fin 2) L' ⧸ J.map (MvPolynomial.map ι)))
    (htrans : ∀ w₁ ∈ W', ∀ w₂ ∈ W',
      ∃ τ : L' ≃+* L', (∀ c : F, τ (ι c) = ι c) ∧ τ w₁.1 = w₂.1 ∧ τ w₁.2 = w₂.2)
    {T : Finset (MvPolynomial (Fin 2) F)} (hJ_span : J = Ideal.span (T : Set (MvPolynomial (Fin 2) F))) :
    let L := AlgebraicClosure F
    let W : Set (L × L) := {u | ∀ f ∈ T, aeval ![u.1, u.2] f = 0}
    J.IsPrime ∧
    IsDomain (MvPolynomial (Fin 2) F ⧸ J) ∧
    FiniteDimensional F (MvPolynomial (Fin 2) F ⧸ J) ∧
    Module.finrank F (MvPolynomial (Fin 2) F ⧸ J) = N ∧
    W.Finite ∧ W.Nonempty ∧ W.ncard = N := by
  classical
  letI : Algebra F L' := ι.toAlgebra
  let J_L : Ideal (MvPolynomial (Fin 2) L') := J.map (MvPolynomial.map ι)
  have hJL_eq' : J_L = ⨅ w ∈ hW_fin.toFinset,
      RingHom.ker (aeval ![w.1, w.2] : MvPolynomial (Fin 2) L' →ₐ[L'] L').toRingHom := hJL_eq
  -- Helper: given a ≠ 0 in L', extend (a ↦ 1) to an F-linear functional ℓ : L' →ₗ[F] F!
  have exists_func_one : ∀ a : L', a ≠ 0 → ∃ ℓ : L' →ₗ[F] F, ℓ a = 1 := fun a ha => by
    let l0 : Submodule F L' := Submodule.span F {a}
    let f0 : l0 →ₗ[F] F :=
      { toFun := fun x => (Submodule.mem_span_singleton.mp x.property).choose
        map_add' := fun x y => smul_left_injective F ha (by
          have hx := (Submodule.mem_span_singleton.mp x.property).choose_spec
          have hy := (Submodule.mem_span_singleton.mp y.property).choose_spec
          have hxy := (Submodule.mem_span_singleton.mp (x + y).property).choose_spec
          change _ • a = (_ + _) • a
          rw [hxy, Submodule.coe_add, add_smul, hx, hy])
        map_smul' := fun c x => smul_left_injective F ha (by
          have hx := (Submodule.mem_span_singleton.mp x.property).choose_spec
          have hcx := (Submodule.mem_span_singleton.mp (c • x).property).choose_spec
          change _ • a = (c * _) • a
          rw [hcx, Submodule.coe_smul, ← smul_smul]; exact congrArg (c • ·) hx.symm) }
    obtain ⟨ℓ, hℓ⟩ := f0.exists_extend
    refine ⟨ℓ, ?_⟩
    have h1 : a ∈ l0 := Submodule.subset_span rfl
    have h2 := LinearMap.congr_fun hℓ ⟨a, h1⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h2
    rw [h2]
    exact smul_left_injective F ha ((Submodule.mem_span_singleton.mp h1).choose_spec.trans (one_smul F a).symm)
  -- Helper: coefficient-wise retraction induced by any ℓ : L' →ₗ[F] F!
  let mkRetr (ℓ : L' →ₗ[F] F) : MvPolynomial (Fin 2) L' →ₗ[F] MvPolynomial (Fin 2) F :=
    { toFun := fun p => ∑ m ∈ p.support, monomial m (ℓ (p.coeff m))
      map_add' := fun p q => by
        have hsub (r : MvPolynomial (Fin 2) L') (s : Finset (Fin 2 →₀ ℕ)) (hs : r.support ⊆ s) :
            ∑ m ∈ r.support, monomial m (ℓ (r.coeff m)) = ∑ m ∈ s, monomial m (ℓ (r.coeff m)) :=
          Finset.sum_subset hs fun m _ hm => by simp [notMem_support_iff.mp hm]
        rw [hsub (p + q) (p.support ∪ q.support) support_add,
          hsub p (p.support ∪ q.support) Finset.subset_union_left,
          hsub q (p.support ∪ q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ => by simp [MvPolynomial.coeff_add, map_add]
      map_smul' := fun c p => by
        have hsub : (c • p).support ⊆ p.support := fun m hm => by
          rw [MvPolynomial.mem_support_iff] at hm ⊢; intro h0; apply hm; simp [coeff_smul, h0]
        simp only [RingHom.id_apply, Finset.smul_sum]
        rw [Finset.sum_subset hsub fun m _ hm => by
          by_cases hc : c = 0
          · simp [hc]
          · have hz : c • p.coeff m = 0 := not_not.mp (by simpa [MvPolynomial.mem_support_iff, coeff_smul] using hm)
            simp [(smul_eq_zero.mp hz).resolve_left hc]]
        exact Finset.sum_congr rfl fun m _ => by rw [coeff_smul, map_smul, smul_monomial] }
  have hmkRetr_mul (ℓ : L' →ₗ[F] F) (p : MvPolynomial (Fin 2) L') (f : MvPolynomial (Fin 2) F) :
      mkRetr ℓ (p * MvPolynomial.map ι f) = mkRetr ℓ p * f := by
    conv_lhs => rw [MvPolynomial.as_sum p, Finset.sum_mul, map_sum]
    conv_rhs => rw [MvPolynomial.as_sum p, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    conv_lhs => rw [MvPolynomial.as_sum f, map_sum, Finset.mul_sum, map_sum]
    conv_rhs => rw [MvPolynomial.as_sum f, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_monomial, monomial_mul_monomial]
    have h1 : mkRetr ℓ (monomial (m + k) (p.coeff m * ι (f.coeff k))) =
        monomial (m + k) (ℓ (p.coeff m * ι (f.coeff k))) := by
      by_cases h0 : p.coeff m * ι (f.coeff k) = 0
      · simp [h0, mkRetr]
      · simp [mkRetr, support_monomial, h0]
    have h2 : mkRetr ℓ (monomial m (p.coeff m)) = monomial m (ℓ (p.coeff m)) := by
      by_cases h0 : p.coeff m = 0
      · simp [h0, mkRetr]
      · simp [mkRetr, support_monomial, h0]
    rw [h1, h2, monomial_mul_monomial, show p.coeff m * ι (f.coeff k) = f.coeff k • p.coeff m by
      change p.coeff m * algebraMap F L' (f.coeff k) = _; rw [Algebra.smul_def, mul_comm],
      map_smul, smul_eq_mul, mul_comm]
  have hmkRetr_J (ℓ : L' →ₗ[F] F) : ∀ q ∈ J_L, mkRetr ℓ q ∈ J := fun q hq => by
    change q ∈ Ideal.span ((MvPolynomial.map ι) '' (J : Set (MvPolynomial (Fin 2) F))) at hq
    rw [Ideal.mem_span] at hq
    exact hq {
      carrier := {x | ∀ p : MvPolynomial (Fin 2) L', mkRetr ℓ (p * x) ∈ J}, add_mem' := fun {a b} ha hb p => by rw [mul_add, map_add]; exact J.add_mem (ha p) (hb p)
      zero_mem' := fun p => by simp
      smul_mem' := fun r {a} ha p => by rw [smul_eq_mul, ← mul_assoc]; exact ha (p * r) }
      (fun x hx p => by
        obtain ⟨h, hh, rfl⟩ := hx; change mkRetr ℓ (p * MvPolynomial.map ι h) ∈ J
        rw [hmkRetr_mul]; exact J.mul_mem_left _ hh) 1 |> fun h1 => by simpa using h1
  obtain ⟨retr, hretr1⟩ := exists_func_one 1 one_ne_zero
  let polyRetr := mkRetr retr
  have hretr_map (f : MvPolynomial (Fin 2) F) : polyRetr (MvPolynomial.map ι f) = f := by
    conv_rhs => rw [MvPolynomial.as_sum f]
    dsimp only [polyRetr, mkRetr, LinearMap.coe_mk, AddHom.coe_mk]
    have hsupp : (MvPolynomial.map ι f).support = f.support := by
      ext m; simp [MvPolynomial.mem_support_iff, coeff_map, map_eq_zero_iff ι ι.injective]
    rw [hsupp]; refine Finset.sum_congr rfl fun m _ => ?_
    rw [coeff_map, show ι (f.coeff m) = f.coeff m • (1 : L') by
      change algebraMap F L' (f.coeff m) = _; simp [Algebra.smul_def],
      map_smul, hretr1, smul_eq_mul, mul_one]
  -- Clean faithfully flat contraction: map ι f ∈ J_L → f ∈ J!
  have hJL_contract (f : MvPolynomial (Fin 2) F) (hf : MvPolynomial.map ι f ∈ J_L) : f ∈ J := by
    rw [← hretr_map f]; exact hmkRetr_J retr _ hf
  -- Step 1: J.IsPrime from transitivity!
  have hJ_prime : J.IsPrime := by
    refine ⟨fun htop => ?_, fun {f₁ f₂} hprod => ?_⟩
    · have h1 : (1 : MvPolynomial (Fin 2) L') ∈ J_L := by
        have := Ideal.mem_map_of_mem (MvPolynomial.map ι) (show (1 : MvPolynomial (Fin 2) F) ∈ J by rw [htop]; trivial)
        simpa using this
      obtain ⟨w₀, hw₀⟩ := hW_ne
      rw [hJL_eq'] at h1
      have h0 : (1 : L') = 0 := by
        have h1' : (1 : MvPolynomial (Fin 2) L') ∈ RingHom.ker (aeval ![w₀.1, w₀.2] : MvPolynomial (Fin 2) L' →ₐ[L'] L').toRingHom :=
          Ideal.mem_iInf.mp (Ideal.mem_iInf.mp h1 w₀) (hW_fin.mem_toFinset.mpr hw₀)
        simpa using h1'
      exact one_ne_zero h0
    · obtain ⟨w₀, hw₀⟩ := hW_ne
      have hprod_L : MvPolynomial.map ι (f₁ * f₂) ∈ J_L := Ideal.mem_map_of_mem (MvPolynomial.map ι) hprod
      rw [hJL_eq'] at hprod_L
      have hev0 : aeval ![w₀.1, w₀.2] (MvPolynomial.map ι f₁) * aeval ![w₀.1, w₀.2] (MvPolynomial.map ι f₂) = 0 := by
        have := (Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hprod_L w₀)) (hW_fin.mem_toFinset.mpr hw₀)
        simpa [map_mul] using this
      have hev_τ (τ : L' ≃+* L') (hτ : ∀ c : F, τ (ι c) = ι c) (f : MvPolynomial (Fin 2) F) :
          aeval ![τ w₀.1, τ w₀.2] (MvPolynomial.map ι f) = τ (aeval ![w₀.1, w₀.2] (MvPolynomial.map ι f)) := by
        change aeval ![τ w₀.1, τ w₀.2] (MvPolynomial.map (algebraMap F L') f) =
          τ (aeval ![w₀.1, w₀.2] (MvPolynomial.map (algebraMap F L') f))
        rw [aeval_map_algebraMap, aeval_map_algebraMap, MvPolynomial.as_sum f, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, Fin.prod_univ_two,
          map_mul, map_mul, map_pow, map_pow, show algebraMap F L' (f.coeff m) = ι (f.coeff m) from rfl, hτ]
        simp
      rcases mul_eq_zero.mp hev0 with h1 | h2
      · left; apply hJL_contract; rw [hJL_eq']
        refine Ideal.mem_iInf.mpr fun w => Ideal.mem_iInf.mpr fun hw => ?_
        obtain ⟨τ, hτ, hw1, hw2⟩ := htrans w₀ hw₀ w (hW_fin.mem_toFinset.mp hw)
        change aeval ![w.1, w.2] (MvPolynomial.map ι f₁) = 0
        rw [← hw1, ← hw2, hev_τ τ hτ f₁, h1, map_zero]
      · right; apply hJL_contract; rw [hJL_eq']
        refine Ideal.mem_iInf.mpr fun w => Ideal.mem_iInf.mpr fun hw => ?_
        obtain ⟨τ, hτ, hw1, hw2⟩ := htrans w₀ hw₀ w (hW_fin.mem_toFinset.mp hw)
        change aeval ![w.1, w.2] (MvPolynomial.map ι f₂) = 0
        rw [← hw1, ← hw2, hev_τ τ hτ f₂, h2, map_zero]
  haveI : J.IsPrime := hJ_prime
  have hdom : IsDomain (MvPolynomial (Fin 2) F ⧸ J) := Ideal.Quotient.isDomain J
  -- Step 2: FiniteDimensional F (F[X₀, X₁] ⧸ J) and finrank = N!
  let jQ : (MvPolynomial (Fin 2) F ⧸ J) →ₐ[F] (MvPolynomial (Fin 2) L' ⧸ J_L) :=
    Ideal.Quotient.liftₐ J ((Ideal.Quotient.mkₐ L' J_L).restrictScalars F |>.comp (MvPolynomial.mapAlgHom (Algebra.ofId F L')))
      fun f hf => (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_map_of_mem (MvPolynomial.map ι) hf)
  have hjQ_inj : Function.Injective jQ := by
    rw [injective_iff_map_eq_zero]
    intro x hx; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hJL_contract f ((Ideal.Quotient.eq_zero_iff_mem).mp hx))
  have hlin_ind_map : ∀ {k : ℕ} (v : Fin k → MvPolynomial (Fin 2) F ⧸ J),
      LinearIndependent F v → LinearIndependent L' (jQ ∘ v) := by
    intro k v hv
    rw [Fintype.linearIndependent_iff]
    intro c hc
    choose f hf using fun i => Ideal.Quotient.mk_surjective (v i)
    have hmem : ∑ i : Fin k, C (c i) * MvPolynomial.map ι (f i) ∈ J_L := by
      have : Ideal.Quotient.mk J_L (∑ i : Fin k, C (c i) * MvPolynomial.map ι (f i)) = 0 := by
        rw [map_sum]
        have heq : (∑ i : Fin k, Ideal.Quotient.mk J_L (C (c i) * MvPolynomial.map ι (f i))) =
            ∑ i : Fin k, c i • (jQ ∘ v) i :=
          Finset.sum_congr rfl fun i _ => by
            rw [Function.comp_apply, ← hf i, map_mul,
              show Ideal.Quotient.mk J_L (C (c i)) = algebraMap L' _ (c i) from rfl,
              ← Algebra.smul_def]; rfl
        rw [heq]; exact hc
      exact (Ideal.Quotient.eq_zero_iff_mem).mp this
    intro i₀; by_contra hci
    obtain ⟨ℓ, hℓ⟩ := exists_func_one (c i₀) hci
    have hsumJ : ∑ i : Fin k, C (ℓ (c i)) * f i ∈ J := by
      have h1 := hmkRetr_J ℓ _ hmem
      rw [map_sum] at h1
      have hrew : ∀ i : Fin k, mkRetr ℓ (C (c i) * MvPolynomial.map ι (f i)) = C (ℓ (c i)) * f i := fun i => by
        rw [hmkRetr_mul]; congr 1
        by_cases h0 : c i = 0
        · simp [h0, mkRetr]
        · rw [show (C (c i) : MvPolynomial (Fin 2) L') = monomial 0 (c i) from rfl]
          dsimp only [mkRetr, LinearMap.coe_mk, AddHom.coe_mk]
          rw [support_monomial, if_neg h0, Finset.sum_singleton, coeff_monomial, if_pos rfl]; rfl
      exact (Finset.sum_congr rfl fun i _ => hrew i) ▸ h1
    have hlin0 : ∑ i : Fin k, ℓ (c i) • v i = 0 := by
      have : Ideal.Quotient.mk J (∑ i : Fin k, C (ℓ (c i)) * f i) = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr hsumJ
      rw [map_sum] at this
      have heq : (∑ i : Fin k, Ideal.Quotient.mk J (C (ℓ (c i)) * f i)) =
          ∑ i : Fin k, ℓ (c i) • v i :=
        Finset.sum_congr rfl fun i _ => by
          rw [← hf i, map_mul, show Ideal.Quotient.mk J (C (ℓ (c i))) = algebraMap F _ (ℓ (c i)) from rfl,
            ← Algebra.smul_def]
      rw [← heq]; exact this
    exact one_ne_zero (hℓ.symm.trans (Fintype.linearIndependent_iff.mp hv (fun i => ℓ (c i)) hlin0 i₀))
  have hfd_F : FiniteDimensional F (MvPolynomial (Fin 2) F ⧸ J) := by
    by_contra hnf
    have hnot_fg : ¬ (⊤ : Submodule F (MvPolynomial (Fin 2) F ⧸ J)).FG := fun hfg =>
      hnf (Module.finite_def.mpr hfg)
    have hfin_gt : ∃ v : Fin (N + 1) → MvPolynomial (Fin 2) F ⧸ J, LinearIndependent F v := by
      classical
      have hbuild : ∀ m : ℕ, ∃ v : Fin m → MvPolynomial (Fin 2) F ⧸ J, LinearIndependent F v := by
        intro m; induction m with
        | zero => exact ⟨Fin.elim0, linearIndependent_empty_type⟩
        | succ m ih =>
          obtain ⟨v, hv⟩ := ih
          have hne_top : Submodule.span F (Set.range v) ≠ ⊤ := fun ht =>
            hnot_fg (ht ▸ Submodule.fg_span (Set.finite_range v))
          obtain ⟨x, hx⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hne_top)
          refine ⟨Fin.cons x v, ?_⟩
          rw [Fintype.linearIndependent_iff]; intro c hc
          rw [Fin.sum_univ_succ] at hc
          have h0 : c 0 = 0 := by
            by_contra hne; apply hx.2
            have heq : c 0 • x = -(∑ i : Fin m, c i.succ • v i) := eq_neg_of_add_eq_zero_left hc
            have hxe : x = (c 0)⁻¹ • (-(∑ i : Fin m, c i.succ • v i)) := by
              rw [← heq, inv_smul_smul₀ hne]
            rw [hxe]
            exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
          rw [h0, zero_smul, zero_add] at hc
          intro i; refine Fin.cases h0 (fun j => Fintype.linearIndependent_iff.mp hv (fun k => c k.succ) hc j) i
      exact hbuild (N + 1)
    obtain ⟨v, hv⟩ := hfin_gt
    haveI : FiniteDimensional L' (MvPolynomial (Fin 2) L' ⧸ J_L) := hJL_fd
    have hle := (hlin_ind_map v hv).fintype_card_le_finrank
    rw [Fintype.card_fin, hJL_fin] at hle
    omega
  have hfin_le : Module.finrank F (MvPolynomial (Fin 2) F ⧸ J) ≤ N := by
    haveI : FiniteDimensional F (MvPolynomial (Fin 2) F ⧸ J) := hfd_F
    haveI : FiniteDimensional L' (MvPolynomial (Fin 2) L' ⧸ J_L) := hJL_fd
    let b := Module.finBasis F (MvPolynomial (Fin 2) F ⧸ J)
    have hle := (hlin_ind_map b b.linearIndependent).fintype_card_le_finrank
    rw [Fintype.card_fin] at hle
    exact hle.trans_eq hJL_fin
  have hfin_ge : N ≤ Module.finrank F (MvPolynomial (Fin 2) F ⧸ J) := by
    haveI : FiniteDimensional F (MvPolynomial (Fin 2) F ⧸ J) := hfd_F
    haveI : FiniteDimensional L' (MvPolynomial (Fin 2) L' ⧸ J_L) := hJL_fd
    let b := Module.finBasis F (MvPolynomial (Fin 2) F ⧸ J)
    have hspan : Submodule.span L' (Set.range (jQ ∘ b)) = ⊤ := by
      rw [eq_top_iff]; intro y _
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [MvPolynomial.as_sum p, map_sum]
      refine Submodule.sum_mem _ fun m _ => ?_
      rw [monomial_eq, show (Ideal.Quotient.mk J_L) (C (p.coeff m) * m.prod fun i e => X i ^ e) =
        p.coeff m • jQ (Ideal.Quotient.mk J (m.prod fun i e => X i ^ e)) by
          rw [map_mul, show Ideal.Quotient.mk J_L (C (p.coeff m)) = algebraMap L' _ (p.coeff m) from rfl,
            ← Algebra.smul_def]; congr 1
          change Ideal.Quotient.mk J_L (m.prod fun i e => X i ^ e) =
            Ideal.Quotient.mk J_L (MvPolynomial.map ι (m.prod fun i e => X i ^ e))
          congr 1; simp [Finsupp.prod_fintype, Fin.prod_univ_two]]
      refine Submodule.smul_mem _ _ ?_
      have hx := b.sum_repr (Ideal.Quotient.mk J (m.prod fun i e => X i ^ e))
      rw [← hx, map_sum]
      exact Submodule.sum_mem _ fun i _ => by
        rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    let imgS : Finset (MvPolynomial (Fin 2) L' ⧸ J_L) := Finset.univ.image (jQ ∘ b)
    have hsp_img : Submodule.span L' (imgS : Set (MvPolynomial (Fin 2) L' ⧸ J_L)) = ⊤ := by
      rwa [show (imgS : Set (MvPolynomial (Fin 2) L' ⧸ J_L)) = Set.range (jQ ∘ b) by simp [imgS]; rfl]
    calc N = Module.finrank L' (⊤ : Submodule L' (MvPolynomial (Fin 2) L' ⧸ J_L)) := by rw [finrank_top, hJL_fin]
      _ = Module.finrank L' (Submodule.span L' (imgS : Set (MvPolynomial (Fin 2) L' ⧸ J_L))) := by rw [hsp_img]
      _ ≤ imgS.card := finrank_span_finset_le_card imgS
      _ ≤ (Finset.univ : Finset (Fin (Module.finrank F (MvPolynomial (Fin 2) F ⧸ J)))).card := Finset.card_image_le
      _ = Module.finrank F (MvPolynomial (Fin 2) F ⧸ J) := Fintype.card_fin _
  have hfin_eq : Module.finrank F (MvPolynomial (Fin 2) F ⧸ J) = N := le_antisymm hfin_le hfin_ge
  -- Step 3: Bijection W ≃ W' via ψ : AlgebraicClosure F →ₐ[F] L'!
  let L := AlgebraicClosure F
  let ψ : L →ₐ[F] L' := IsAlgClosed.lift
  let W : Set (L × L) := {u | ∀ f ∈ T, aeval ![u.1, u.2] f = 0}
  have halg_coords : ∀ w ∈ W', ∃ u : L × L, ψ u.1 = w.1 ∧ ψ u.2 = w.2 := by
    haveI : FiniteDimensional F (MvPolynomial (Fin 2) F ⧸ J) := hfd_F
    have hcoord (k : Fin 2) : ∃ p : Polynomial F, p ≠ 0 ∧ Polynomial.aeval (X k : MvPolynomial (Fin 2) F) p ∈ J := by
      haveI : Algebra.IsIntegral F (MvPolynomial (Fin 2) F ⧸ J) := Algebra.IsIntegral.of_finite F _
      let p : Polynomial F := minpoly F (Ideal.Quotient.mk J (X k))
      refine ⟨p, minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), ?_⟩
      have h0 : Polynomial.aeval (Ideal.Quotient.mk J (X k)) p = 0 := minpoly.aeval F _
      exact (Ideal.Quotient.eq_zero_iff_mem).mp (by
        have : Ideal.Quotient.mkₐ F J (Polynomial.aeval (X k) p) = Polynomial.aeval (Ideal.Quotient.mk J (X k)) p :=
          (Polynomial.aeval_algHom_apply _ _ _).symm
        exact this.trans h0)
    obtain ⟨p0, hp0_ne, hp0_J⟩ := hcoord 0
    obtain ⟨p1, hp1_ne, hp1_J⟩ := hcoord 1
    intro w hw
    have hp0_w : Polynomial.aeval w.1 p0 = 0 := by
      have hmem : MvPolynomial.map ι (Polynomial.aeval (X 0) p0) ∈ J_L :=
        Ideal.mem_map_of_mem (MvPolynomial.map ι) hp0_J
      rw [hJL_eq'] at hmem
      have := (Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hmem w)) (hW_fin.mem_toFinset.mpr hw)
      have heq : aeval ![w.1, w.2] (MvPolynomial.map ι (Polynomial.aeval (X 0) p0)) = Polynomial.aeval w.1 p0 := by
        change aeval ![w.1, w.2] (MvPolynomial.map (algebraMap F L') (Polynomial.aeval (X 0) p0)) = _
        rw [aeval_map_algebraMap, ← Polynomial.aeval_algHom_apply]; simp
      exact heq.symm.trans this
    have hp1_w : Polynomial.aeval w.2 p1 = 0 := by
      have hmem : MvPolynomial.map ι (Polynomial.aeval (X 1) p1) ∈ J_L :=
        Ideal.mem_map_of_mem (MvPolynomial.map ι) hp1_J
      rw [hJL_eq'] at hmem
      have := (Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hmem w)) (hW_fin.mem_toFinset.mpr hw)
      have heq : aeval ![w.1, w.2] (MvPolynomial.map ι (Polynomial.aeval (X 1) p1)) = Polynomial.aeval w.2 p1 := by
        change aeval ![w.1, w.2] (MvPolynomial.map (algebraMap F L') (Polynomial.aeval (X 1) p1)) = _
        rw [aeval_map_algebraMap, ← Polynomial.aeval_algHom_apply]; simp
      exact heq.symm.trans this
    have halg_in_range (z : L') (p : Polynomial F) (hp : p ≠ 0) (hz : Polynomial.aeval z p = 0) :
        ∃ a : L, ψ a = z := by
      have hdeg_pos : 0 < (p.map (algebraMap F L)).natDegree := by
        rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F L).injective]
        by_contra h0; push Not at h0
        have hc : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
        have hne : p.coeff 0 ≠ 0 := fun h => hp (by rw [hc, h, map_zero])
        rw [hc, Polynomial.aeval_C] at hz; exact hne (ι.injective (by simpa using hz))
      have hsplit : (p.map (algebraMap F L)).Splits := IsAlgClosed.splits _
      have hmap_ψ : (p.map (algebraMap F L)).map ψ.toRingHom = p.map ι := by
        rw [Polynomial.map_map]; congr 1; ext c; exact ψ.commutes c
      have hroots_eq : p.map ι = Polynomial.C (ι p.leadingCoeff) *
          ((p.map (algebraMap F L)).roots.map fun a => Polynomial.X - Polynomial.C (ψ a)).prod := by
        rw [← hmap_ψ]
        conv_lhs => rw [hsplit.eq_prod_roots]
        rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map]
        congr 1
        · congr 1; rw [Polynomial.leadingCoeff_map_of_injective (algebraMap F L).injective]; exact ψ.commutes _
        · exact congrArg Multiset.prod (Multiset.map_congr rfl fun a _ => by simp)
      have hz_r : (p.map ι).eval z = 0 := by rw [Polynomial.eval_map]; exact hz
      rw [hroots_eq, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_multiset_prod, Multiset.map_map] at hz_r
      have hc_ne : ι p.leadingCoeff ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)
      have hprod0 := (mul_eq_zero.mp hz_r).resolve_left hc_ne
      obtain ⟨a, _, ht0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod0)
      exact ⟨a, (sub_eq_zero.mp (by simpa using ht0)).symm⟩
    obtain ⟨u1, hu1⟩ := halg_in_range w.1 p0 hp0_ne hp0_w
    obtain ⟨u2, hu2⟩ := halg_in_range w.2 p1 hp1_ne hp1_w
    exact ⟨(u1, u2), hu1, hu2⟩
  let fψ : L × L → L' × L' := fun u => (ψ u.1, ψ u.2)
  have hfψ_inj : Function.Injective fψ := fun u v h =>
    Prod.ext (ψ.injective (congrArg Prod.fst h)) (ψ.injective (congrArg Prod.snd h))
  have hfψ_img : fψ '' W = W' := by
    ext w; constructor
    · rintro ⟨u, hu, rfl⟩
      have hmem_J : ∀ f ∈ J, aeval ![ψ u.1, ψ u.2] (MvPolynomial.map ι f) = 0 := by
        let K0 : Ideal (MvPolynomial (Fin 2) F) :=
          RingHom.ker ((aeval ![ψ u.1, ψ u.2] : MvPolynomial (Fin 2) L' →ₐ[L'] L').toRingHom.comp (MvPolynomial.map ι))
        have hle0 : J ≤ K0 := by
          rw [hJ_span]; refine Ideal.span_le.mpr fun q hq => ?_
          change aeval ![ψ u.1, ψ u.2] (MvPolynomial.map (algebraMap F L') q) = 0
          rw [aeval_map_algebraMap]
          have hcomp : ψ.comp (aeval ![u.1, u.2]) = aeval ![ψ u.1, ψ u.2] := by
            apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp
          rw [← DFunLike.congr_fun hcomp q]
          change ψ (aeval ![u.1, u.2] q) = 0
          rw [hu q hq, map_zero]
        exact fun f hf => hle0 hf
      have : fψ u ∈ W' := by
        by_contra hnw
        -- Use J_L = ⨅ w ∈ Wf, 𝔪 w: pick polynomial vanishing on Wf but not at w!
        have hnot : ∃ f ∈ J_L, aeval ![ψ u.1, ψ u.2] f ≠ 0 := by
          by_contra hall; push Not at hall
          have hle : J_L ≤ RingHom.ker (aeval ![ψ u.1, ψ u.2] : MvPolynomial (Fin 2) L' →ₐ[L'] L').toRingHom := hall
          rw [hJL_eq'] at hle
          have hex_p : ∃ q ∈ ⨅ v ∈ hW_fin.toFinset, RingHom.ker (aeval ![v.1, v.2] : MvPolynomial (Fin 2) L' →ₐ[L'] L').toRingHom,
              aeval ![ψ u.1, ψ u.2] q ≠ 0 := by
            let q : MvPolynomial (Fin 2) L' := ∏ v ∈ hW_fin.toFinset,
              (if v.1 ≠ ψ u.1 then X 0 - C v.1 else X 1 - C v.2)
            refine ⟨q, Ideal.mem_iInf.mpr fun v => Ideal.mem_iInf.mpr fun hv => ?_, ?_⟩
            · change aeval ![v.1, v.2] q = 0
              rw [map_prod]
              refine Finset.prod_eq_zero hv ?_
              split_ifs <;> simp
            · rw [map_prod]
              refine Finset.prod_ne_zero_iff.mpr fun v hv => ?_
              have hv' : v ∈ W' := hW_fin.mem_toFinset.mp hv
              have hne : v ≠ (ψ u.1, ψ u.2) := fun he => hnw (by change (ψ u.1, ψ u.2) ∈ W'; rwa [← he])
              by_cases h1 : v.1 ≠ ψ u.1
              · rw [if_pos h1]; simp [sub_ne_zero.mpr (Ne.symm h1)]
              · rw [if_neg h1]; push Not at h1
                have h2 : v.2 ≠ ψ u.2 := fun he => hne (Prod.ext h1 he)
                simp [sub_ne_zero.mpr (Ne.symm h2)]
          obtain ⟨q, hq1, hq2⟩ := hex_p; exact hq2 (hle hq1)
        obtain ⟨f, hfJ, hfne⟩ := hnot
        have hzero : aeval ![ψ u.1, ψ u.2] f = 0 := by
          let K1 : Ideal (MvPolynomial (Fin 2) L') :=
            RingHom.ker (aeval ![ψ u.1, ψ u.2] : MvPolynomial (Fin 2) L' →ₐ[L'] L').toRingHom
          have hle1 : J_L ≤ K1 := Ideal.span_le.mpr fun q hq => by
            obtain ⟨g, hg, rfl⟩ := hq; exact hmem_J g hg
          exact hle1 hfJ
        exact hfne hzero
      exact this
    · intro hw
      obtain ⟨u, hu1, hu2⟩ := halg_coords w hw
      refine ⟨u, fun f hf => ?_, Prod.ext hu1 hu2⟩
      apply ψ.injective
      have hcomp : ψ.comp (aeval ![u.1, u.2]) = aeval ![ψ u.1, ψ u.2] := by
        apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp
      have h := DFunLike.congr_fun hcomp f
      change ψ.toRingHom (aeval ![u.1, u.2] f) = aeval ![ψ u.1, ψ u.2] f at h
      rw [map_zero, h, hu1, hu2]
      have hmem : MvPolynomial.map ι f ∈ J_L :=
        Ideal.mem_map_of_mem (MvPolynomial.map ι) (hJ_span ▸ Ideal.subset_span hf)
      rw [hJL_eq'] at hmem
      have := (Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hmem w)) (hW_fin.mem_toFinset.mpr hw)
      change aeval ![w.1, w.2] (MvPolynomial.map (algebraMap F L') f) = 0 at this
      simpa [aeval_map_algebraMap] using this
  have hW_fin_L : W.Finite := Set.Finite.of_finite_image (hfψ_img.symm ▸ hW_fin) (hfψ_inj.injOn)
  have hW_ne_L : W.Nonempty := by
    obtain ⟨w, hw⟩ := hW_ne; rw [← hfψ_img] at hw; obtain ⟨u, hu, _⟩ := hw; exact ⟨u, hu⟩
  have hW_card_L : W.ncard = N := by
    rw [← Set.ncard_image_of_injective W hfψ_inj, hfψ_img, hW_card]
  exact ⟨hJ_prime, hdom, hfd_F, hfin_eq, hW_fin_L, hW_ne_L, hW_card_L⟩

end Conjectures.CenterManuscripts.NodeAlg
