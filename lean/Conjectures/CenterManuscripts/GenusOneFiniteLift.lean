import Mathlib
import Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent

noncomputable section

namespace Conjectures.CenterManuscripts.GenusOneFiniteLiftProof

open Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField
open Conjectures.CenterManuscripts.PlaneHighAux
open scoped Polynomial.Bivariate nonZeroDivisors

private abbrev Smooth (l : Code) := {u : ℚ × ℚ | u ∈ Z l ∧ ¬ bad l u}

private def lifts (u : ℚ × ℚ) : Fin 2 → K :=
  ![algebraMap ℚ K u.1, algebraMap ℚ K u.2]

-- Strengthen JacobianDescent_Birat.smooth_point_valuation by retaining the
-- evaluation criterion for units in the resulting valuation ring.
set_option maxHeartbeats 800000 in
private lemma markedValuation {l : Code} (h1 : one l) (data : JacobianData l)
    {u₀ : ℚ × ℚ} (hu₀ : u₀ ∈ Z l) (hnbad : ¬ bad l u₀) :
    let _ : Field data.M := data.instField
    let _ : Algebra K data.M := data.instAlgK
    let _ : Algebra ℚ data.M := data.instAlgQ
    ∃ V₀ : ValuationSubring data.M,
      (∀ c : K, algebraMap K data.M c ∈ V₀) ∧
      V₀ ≠ ⊤ ∧
      (∀ σ : GalGroup data.v, ∀ z : data.M, z ∈ V₀ ↔ σ z ∈ V₀) ∧
      ∀ f : MvPolynomial (Fin 2) K, MvPolynomial.aeval (lifts u₀) f ≠ 0 ↔
        ∃ z ∈ V₀, MvPolynomial.aeval data.v f * z = 1 := by
  classical
  let _ : Field data.M := data.instField
  let _ : Algebra K data.M := data.instAlgK
  let _ : Algebra ℚ data.M := data.instAlgQ
  have hpd_some : ∃ i : Fin 2, MvPolynomial.aeval ![u₀.1, u₀.2] (MvPolynomial.pderiv i (poly l)) ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hnbad ⟨hu₀, h0⟩
  obtain ⟨i, hi⟩ := hpd_some
  obtain ⟨j₀, hji, hcov⟩ : ∃ j₀ : Fin 2, j₀ ≠ i ∧ ∀ k, k = i ∨ k = j₀ := by
    fin_cases i
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
  have hql_ev : MvPolynomial.eval ![u₀.1, u₀.2] (q l) = 0 := by
    rw [← MvPolynomial.aeval_eq_eval, aeval_q_eq]
    exact hu₀
  have hpd_ev : MvPolynomial.eval ![u₀.1, u₀.2] (MvPolynomial.pderiv i (q l)) ≠ 0 := by
    unfold q
    rw [MvPolynomial.pderiv_map, MvPolynomial.eval_map]
    exact hi
  obtain ⟨s, t, hs, ht, hloc⟩ := PlaneG0.local_data (q l) ![u₀.1, u₀.2] hql_ev i j₀ hji hcov hpd_ev
  let pK : MvPolynomial (Fin 2) K := MvPolynomial.map (Int.castRingHom K) (poly l)
  let R_K : Subalgebra K data.M := Algebra.adjoin K (Set.range data.v)
  let φ_R : MvPolynomial (Fin 2) K →ₐ[K] R_K :=
    (MvPolynomial.aeval (R := K) data.v).codRestrict R_K (fun f => by
      induction f using MvPolynomial.induction_on with
      | C c => rw [MvPolynomial.aeval_C]; exact R_K.algebraMap_mem c
      | add f₁ f₂ h₁ h₂ => rw [map_add]; exact R_K.add_mem h₁ h₂
      | mul_X f k h =>
        rw [map_mul, MvPolynomial.aeval_X]
        exact R_K.mul_mem h (Algebra.subset_adjoin ⟨k, rfl⟩))
  have hφ_surj : Function.Surjective φ_R := by
    rintro ⟨x, hx⟩
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      exact ⟨MvPolynomial.X k, Subtype.ext (MvPolynomial.aeval_X data.v k)⟩
    | algebraMap c => exact ⟨MvPolynomial.C c, Subtype.ext (MvPolynomial.aeval_C data.v c)⟩
    | add y₁ y₂ _ _ h₁ h₂ =>
      obtain ⟨f₁, hf₁⟩ := h₁
      obtain ⟨f₂, hf₂⟩ := h₂
      exact ⟨f₁ + f₂, Subtype.ext (by
        have h1' : MvPolynomial.aeval data.v f₁ = y₁ := congrArg Subtype.val hf₁
        have h2' : MvPolynomial.aeval data.v f₂ = y₂ := congrArg Subtype.val hf₂
        change MvPolynomial.aeval data.v (f₁ + f₂) = y₁ + y₂
        rw [map_add, h1', h2'])⟩
    | mul y₁ y₂ _ _ h₁ h₂ =>
      obtain ⟨f₁, hf₁⟩ := h₁
      obtain ⟨f₂, hf₂⟩ := h₂
      exact ⟨f₁ * f₂, Subtype.ext (by
        have h1' : MvPolynomial.aeval data.v f₁ = y₁ := congrArg Subtype.val hf₁
        have h2' : MvPolynomial.aeval data.v f₂ = y₂ := congrArg Subtype.val hf₂
        change MvPolynomial.aeval data.v (f₁ * f₂) = y₁ * y₂
        rw [map_mul, h1', h2'])⟩
  have hR_noeth : IsNoetherianRing R_K :=
    isNoetherianRing_of_surjective (MvPolynomial (Fin 2) K) R_K φ_R.toRingHom hφ_surj
  let uK : Fin 2 → K := ![algebraMap ℚ K u₀.1, algebraMap ℚ K u₀.2]
  let liftQ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) K := MvPolynomial.mapAlgHom (Algebra.ofId ℚ K)
  have hliftQ_ev (g : MvPolynomial (Fin 2) ℚ) :
      MvPolynomial.aeval uK (liftQ g) = algebraMap ℚ K (MvPolynomial.eval ![u₀.1, u₀.2] g) := by
    induction g using MvPolynomial.induction_on with
    | C c => simp [liftQ]
    | add g₁ g₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | mul_X g k ih =>
      rw [map_mul, map_mul, map_mul, map_mul, ih]
      congr 1
      fin_cases k <;> simp [liftQ, uK]
  have hliftQ_q : liftQ (q l) = pK := by
    unfold liftQ q pK
    rw [MvPolynomial.mapAlgHom_apply, MvPolynomial.map_map]
    congr 1
  have hpK_ev : MvPolynomial.aeval uK pK = 0 := by
    rw [← hliftQ_q, hliftQ_ev, hql_ev, map_zero]
  have hpK_zero : MvPolynomial.aeval data.v pK = 0 := (aeval_map_int_eq data.v l).trans data.aeval_zero
  have hker_ev : ∀ f : MvPolynomial (Fin 2) K, φ_R f = 0 → MvPolynomial.aeval uK f = 0 := by
    intro f hf
    have hf0 : MvPolynomial.aeval data.v f = 0 := congrArg Subtype.val hf
    obtain ⟨w, hw⟩ := PlaneG0.plane_kernel pK data.v h1.1 hpK_zero data.exists_trans f hf0
    rw [hw, map_mul, hpK_ev, zero_mul]
  let ev : R_K →ₐ[K] K :=
    { toFun := fun x => MvPolynomial.aeval uK (hφ_surj x).choose
      map_one' := by
        have h1' : φ_R ((hφ_surj 1).choose - 1) = 0 := by
          rw [map_sub, map_one, (hφ_surj 1).choose_spec, sub_self]
        have h2' := hker_ev _ h1'
        rwa [map_sub, map_one, sub_eq_zero] at h2'
      map_mul' := fun x y => by
        have h1' : φ_R ((hφ_surj (x * y)).choose - (hφ_surj x).choose * (hφ_surj y).choose) = 0 := by
          rw [map_sub, map_mul, (hφ_surj _).choose_spec, (hφ_surj _).choose_spec,
            (hφ_surj _).choose_spec, sub_self]
        have h2' := hker_ev _ h1'
        rwa [map_sub, map_mul, sub_eq_zero] at h2'
      map_zero' := by
        have h1' : φ_R (hφ_surj 0).choose = 0 := (hφ_surj 0).choose_spec
        exact hker_ev _ h1'
      map_add' := fun x y => by
        have h1' : φ_R ((hφ_surj (x + y)).choose - ((hφ_surj x).choose + (hφ_surj y).choose)) = 0 := by
          rw [map_sub, map_add, (hφ_surj _).choose_spec, (hφ_surj _).choose_spec,
            (hφ_surj _).choose_spec, sub_self]
        have h2' := hker_ev _ h1'
        rwa [map_sub, map_add, sub_eq_zero] at h2'
      commutes' := fun c => by
        have h1' : φ_R ((hφ_surj (algebraMap K R_K c)).choose - MvPolynomial.C c) = 0 := by
          rw [map_sub, (hφ_surj _).choose_spec]
          have hC : φ_R (MvPolynomial.C c) = algebraMap K R_K c := Subtype.ext (MvPolynomial.aeval_C _ _)
          rw [hC, sub_self]
        have h2' := hker_ev _ h1'
        simpa only [map_sub, MvPolynomial.aeval_C, sub_eq_zero] using h2' }
  have hev_φ (f : MvPolynomial (Fin 2) K) : ev (φ_R f) = MvPolynomial.aeval uK f := by
    have h1' : φ_R ((hφ_surj (φ_R f)).choose - f) = 0 := by
      rw [map_sub, (hφ_surj _).choose_spec, sub_self]
    have h2' := hker_ev _ h1'
    change MvPolynomial.aeval uK (hφ_surj (φ_R f)).choose = MvPolynomial.aeval uK f
    exact sub_eq_zero.mp (by simpa only [map_sub] using h2')
  have hev_surj : Function.Surjective ev := fun c => ⟨algebraMap K R_K c, ev.commutes c⟩
  let m : Ideal R_K := RingHom.ker ev.toRingHom
  have hm_max : m.IsMaximal := RingHom.ker_isMaximal_of_surjective ev.toRingHom hev_surj
  have hm_prime : m.IsPrime := hm_max.isPrime
  let s_R : R_K := φ_R (liftQ s)
  let t_R : R_K := φ_R (liftQ t)
  have hs_ev : ev s_R ≠ 0 := by
    rw [hev_φ, hliftQ_ev]
    exact (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr hs
  have ht_ev : ev t_R = 0 := by
    rw [hev_φ, hliftQ_ev, ht, map_zero]
  have hs_mem : s_R ∈ m.primeCompl := hs_ev
  have ht_mem : t_R ∈ m := ht_ev
  have hlin_div (k : Fin 2) : ∃ u_R : R_K,
      s_R * (φ_R (MvPolynomial.X k - MvPolynomial.C (uK k))) = t_R * u_R := by
    have h0 : MvPolynomial.eval ![u₀.1, u₀.2] (MvPolynomial.X k - MvPolynomial.C (![u₀.1, u₀.2] k)) = 0 := by
      simp
    obtain ⟨u, w, hw⟩ := hloc _ h0
    refine ⟨φ_R (liftQ u), ?_⟩
    have hmap := congrArg (fun g => φ_R (liftQ g)) hw
    rw [map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, hliftQ_q] at hmap
    have hp0 : φ_R pK = 0 := Subtype.ext hpK_zero
    rw [hp0, zero_mul, sub_eq_zero] at hmap
    have hXeq : liftQ (MvPolynomial.X k - MvPolynomial.C (![u₀.1, u₀.2] k)) =
        MvPolynomial.X k - MvPolynomial.C (uK k) := by
      simp only [liftQ, map_sub, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_X,
        MvPolynomial.map_C]
      fin_cases k <;> rfl
    rw [← hXeq]
    exact hmap
  have ht_ne : t_R ≠ 0 := by
    intro ht0
    obtain ⟨u_R, hu⟩ := hlin_div i
    rw [ht0, zero_mul] at hu
    rcases mul_eq_zero.mp hu with hs0 | hlin0
    · exact hs_ev (by rw [hs0, map_zero])
    · have hlin_val : MvPolynomial.aeval data.v (MvPolynomial.X i - MvPolynomial.C (uK i)) = 0 :=
        congrArg Subtype.val hlin0
      have hvi : data.v i = algebraMap K data.M (uK i) := by
        simpa only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_eq_zero] using hlin_val
      have hgen : K⟮data.v j₀⟯ = ⊤ := by
        apply top_unique
        rw [← data.full_v]
        apply IntermediateField.adjoin_le_iff.mpr
        rintro _ ⟨k, rfl⟩
        rcases hcov k with hk | hk
        · rw [hk, hvi]; exact IntermediateField.algebraMap_mem _ _
        · rw [hk]; exact mem_adjoin_simple_self K (data.v j₀)
      have htrj : Transcendental K (data.v j₀) := by
        obtain ⟨k, hk⟩ := data.exists_trans
        rcases hcov k with hkeq | hkeq
        · exfalso; exact hk (hkeq ▸ hvi ▸ isAlgebraic_algebraMap _)
        · exact hkeq ▸ hk
      let e : RatFunc K ≃ₐ[K] data.M :=
        (RatFunc.algEquivOfTranscendental (data.v j₀) htrj).trans
          ((IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv)
      apply h1.2.2
      refine ⟨e.symm (data.v 0), e.symm (data.v 1), ?_, ?_⟩
      · apply e.injective
        rw [map_zero, ← aeval_map_int_eq]
        have hvec : (fun k : Fin 2 => e (![e.symm (data.v 0), e.symm (data.v 1)] k)) = data.v := by
          funext k; fin_cases k <;> simp
        have hcomp : MvPolynomial.aeval (R := K)
            (fun k : Fin 2 => e (![e.symm (data.v 0), e.symm (data.v 1)] k)) =
            e.toAlgHom.comp (MvPolynomial.aeval ![e.symm (data.v 0), e.symm (data.v 1)]) := by
          ext k; simp
        change e.toAlgHom (MvPolynomial.aeval ![e.symm (data.v 0), e.symm (data.v 1)] pK) = 0
        rw [← AlgHom.comp_apply, ← hcomp, hvec]
        exact hpK_zero
      · rintro ⟨h0', h1''⟩
        have htr : Transcendental K (e.symm (data.v j₀)) := fun ha =>
          htrj ((isAlgebraic_algHom_iff e.symm.toAlgHom e.symm.injective).mp ha)
        fin_cases j₀
        · exact htr h0'
        · exact htr h1''
  let R_loc := Localization.AtPrime m
  have hloc_noeth : IsNoetherianRing R_loc := IsLocalization.isNoetherianRing m.primeCompl R_loc hR_noeth
  have hloc_dom : IsDomain R_loc :=
    IsLocalization.isDomain_of_le_nonZeroDivisors R_loc m.primeCompl_le_nonZeroDivisors
  have hunit_compl : ∀ y : m.primeCompl, IsUnit (R_K.val y.1) := by
    rintro ⟨b, hb⟩
    apply isUnit_iff_ne_zero.mpr
    intro hb0
    exact hb (by change ev b = 0; rw [show b = 0 from Subtype.ext hb0, map_zero])
  let emb : R_loc →ₐ[K] data.M := IsLocalization.liftAlgHom (M := m.primeCompl) (f := R_K.val) hunit_compl
  have hmk_val (a : R_K) (b : m.primeCompl) :
      emb (IsLocalization.mk' R_loc a b) = (a : data.M) / (b.1 : data.M) := by
    have hb_ne : (b.1 : data.M) ≠ 0 := by
      intro hb0; exact b.2 (by change ev b.1 = 0; rw [show b.1 = 0 from Subtype.ext hb0, map_zero])
    have hspec := congrArg emb (IsLocalization.mk'_spec' R_loc a b)
    rw [map_mul, show emb (algebraMap R_K R_loc b.1) = (b.1 : data.M) from IsLocalization.lift_eq _ b.1,
      show emb (algebraMap R_K R_loc a) = (a : data.M) from IsLocalization.lift_eq _ a] at hspec
    rw [eq_div_iff hb_ne, mul_comm]
    exact hspec
  have hemb_inj : Function.Injective emb := by
    apply (injective_iff_map_eq_zero emb).mpr
    intro z hz
    obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective m.primeCompl z
    change emb (IsLocalization.mk' R_loc a b) = 0 at hz
    rw [hmk_val, div_eq_zero_iff] at hz
    have hb_ne : (b.1 : data.M) ≠ 0 := by
      intro hb0; exact b.2 (by change ev b.1 = 0; rw [show b.1 = 0 from Subtype.ext hb0, map_zero])
    have ha0 : a = 0 := Subtype.ext (hz.resolve_right hb_ne)
    change IsLocalization.mk' R_loc a b = 0
    rw [ha0, IsLocalization.mk'_zero]
  let t_loc : R_loc := algebraMap R_K R_loc t_R
  have ht_loc_ne : t_loc ≠ 0 := by
    intro h0
    have h1' : emb t_loc = 0 := by rw [h0, map_zero]
    have h2' : emb t_loc = (t_R : data.M) := IsLocalization.lift_eq _ t_R
    exact ht_ne (Subtype.ext (h2'.symm.trans h1'))
  have hmax_eq : IsLocalRing.maximalIdeal R_loc = Ideal.span {t_loc} := by
    apply le_antisymm
    · intro z hz
      obtain ⟨⟨x, b⟩, rfl⟩ := IsLocalization.mk'_surjective m.primeCompl z
      change IsLocalization.mk' R_loc x b ∈ Ideal.span {t_loc}
      have hxm : x ∈ m := by
        by_contra hxn
        have hunit : IsUnit (IsLocalization.mk' R_loc x b) := by
          let xm : m.primeCompl := ⟨x, hxn⟩
          refine isUnit_iff_exists_inv.mpr ⟨IsLocalization.mk' R_loc b.1 xm, ?_⟩
          apply hemb_inj
          rw [map_mul, map_one, hmk_val, hmk_val]
          have hx_ne : (x : data.M) ≠ 0 := fun h0 =>
            hxn (by change ev x = 0; rw [show x = 0 from Subtype.ext h0, map_zero])
          have hb_ne : (b.1 : data.M) ≠ 0 := fun h0 =>
            b.2 (by change ev b.1 = 0; rw [show b.1 = 0 from Subtype.ext h0, map_zero])
          dsimp only [xm]
          field_simp [hx_ne, hb_ne]
        exact (IsLocalRing.mem_maximalIdeal _).mp hz hunit
      obtain ⟨f, hf⟩ := hφ_surj x
      have hfev : MvPolynomial.eval uK f = 0 := by
        rw [← MvPolynomial.aeval_eq_eval, ← hev_φ, hf]
        exact hxm
      obtain ⟨a₀, a₁, hlin⟩ := mvpoly_sub_eval_mem_linear uK f
      rw [hfev, map_zero, sub_zero] at hlin
      obtain ⟨u₀_R, hu₀_R⟩ := hlin_div 0
      obtain ⟨u₁_R, hu₁_R⟩ := hlin_div 1
      have hsx : s_R * x = t_R * (φ_R a₀ * u₀_R + φ_R a₁ * u₁_R) := by
        rw [← hf, hlin, map_add, map_mul, map_mul, mul_add]
        have h0' : s_R * (φ_R a₀ * φ_R (MvPolynomial.X 0 - MvPolynomial.C (uK 0))) =
            t_R * (φ_R a₀ * u₀_R) := by
          calc s_R * (φ_R a₀ * φ_R (MvPolynomial.X 0 - MvPolynomial.C (uK 0)))
              = φ_R a₀ * (s_R * φ_R (MvPolynomial.X 0 - MvPolynomial.C (uK 0))) := by ring
            _ = φ_R a₀ * (t_R * u₀_R) := by rw [hu₀_R]
            _ = t_R * (φ_R a₀ * u₀_R) := by ring
        have h1' : s_R * (φ_R a₁ * φ_R (MvPolynomial.X 1 - MvPolynomial.C (uK 1))) =
            t_R * (φ_R a₁ * u₁_R) := by
          calc s_R * (φ_R a₁ * φ_R (MvPolynomial.X 1 - MvPolynomial.C (uK 1)))
              = φ_R a₁ * (s_R * φ_R (MvPolynomial.X 1 - MvPolynomial.C (uK 1))) := by ring
            _ = φ_R a₁ * (t_R * u₁_R) := by rw [hu₁_R]
            _ = t_R * (φ_R a₁ * u₁_R) := by ring
        rw [h0', h1', mul_add]
      rw [Ideal.mem_span_singleton]
      refine ⟨IsLocalization.mk' R_loc (φ_R a₀ * u₀_R + φ_R a₁ * u₁_R)
          ⟨s_R * b.1, m.primeCompl.mul_mem hs_mem b.2⟩, ?_⟩
      apply hemb_inj
      rw [map_mul, hmk_val, hmk_val, show emb t_loc = (t_R : data.M) from IsLocalization.lift_eq _ t_R]
      have hs_ne : (s_R : data.M) ≠ 0 := by
        intro h0; exact hs_ev (by rw [show s_R = 0 from Subtype.ext h0, map_zero])
      have hb_ne : (b.1 : data.M) ≠ 0 := by
        intro h0; exact b.2 (by change ev b.1 = 0; rw [show b.1 = 0 from Subtype.ext h0, map_zero])
      have hsx' : (s_R : data.M) * (x : data.M) =
          (t_R : data.M) * ((φ_R a₀ * u₀_R + φ_R a₁ * u₁_R : R_K) : data.M) :=
        congrArg Subtype.val hsx
      change (x : data.M) / (b.1 : data.M) =
        (t_R : data.M) * (((φ_R a₀ * u₀_R + φ_R a₁ * u₁_R : R_K) : data.M) /
          ((s_R : data.M) * (b.1 : data.M)))
      field_simp [hs_ne, hb_ne]
      linear_combination hsx'
    · rw [Ideal.span_singleton_le_iff_mem, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨w, hw⟩ := hu.exists_right_inv
      obtain ⟨⟨a, b⟩, hwb⟩ := IsLocalization.mk'_surjective m.primeCompl w
      have h1' := congrArg emb hw
      rw [map_mul, map_one, ← hwb, hmk_val,
        show emb t_loc = (t_R : data.M) from IsLocalization.lift_eq _ t_R] at h1'
      have hb_ne : (b.1 : data.M) ≠ 0 := by
        intro h0; exact b.2 (by change ev b.1 = 0; rw [show b.1 = 0 from Subtype.ext h0, map_zero])
      have hmul : (t_R : data.M) * (a : data.M) = (b.1 : data.M) := by
        field_simp [hb_ne] at h1'
        exact h1'
      have hmulR : t_R * a = b.1 := Subtype.ext hmul
      exact b.2 (by change ev b.1 = 0; rw [← hmulR, map_mul, ht_ev, zero_mul])
  have hiInf : ⨅ n : ℕ, (Ideal.span ({t_loc} : Set R_loc)) ^ n = ⊥ := by
    rw [← hmax_eq]
    exact Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal R_loc)
      (Ideal.IsMaximal.ne_top inferInstance)
  have hfactor : ∀ a : R_loc, a ≠ 0 → ∃ (n : ℕ) (u : R_loc), IsUnit u ∧ a = t_loc ^ n * u := by
    intro a ha
    have hex : ∃ n : ℕ, a ∉ (Ideal.span ({t_loc} : Set R_loc)) ^ (n + 1) := by
      by_contra hall
      push Not at hall
      have hmem : a ∈ ⨅ n : ℕ, (Ideal.span ({t_loc} : Set R_loc)) ^ n := by
        rw [Ideal.mem_iInf]
        intro n
        cases n with
        | zero => simp
        | succ k => exact hall k
      rw [hiInf] at hmem
      exact ha (Ideal.mem_bot.mp hmem)
    have hnot : a ∉ (Ideal.span ({t_loc} : Set R_loc)) ^ (Nat.find hex + 1) := Nat.find_spec hex
    have hmem : a ∈ (Ideal.span ({t_loc} : Set R_loc)) ^ (Nat.find hex) := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with hn0 | hnpos
      · rw [hn0]; simp
      · by_contra hkn
        have hlt := Nat.find_min hex (Nat.sub_lt hnpos Nat.one_pos)
        rw [Nat.sub_add_cancel hnpos] at hlt
        exact hlt hkn
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
    obtain ⟨u, hau⟩ := hmem
    refine ⟨Nat.find hex, u, ?_, hau⟩
    rw [← IsLocalRing.notMem_maximalIdeal, hmax_eq, Ideal.mem_span_singleton]
    rintro ⟨v, rfl⟩
    apply hnot
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact ⟨v, hau.trans (by ring)⟩
  have hfrac : ∀ z : data.M, ∃ a b : R_K, b ≠ 0 ∧ z = (a : data.M) / (b : data.M) := by
    intro z
    have hz : z ∈ IntermediateField.adjoin K (Set.range data.v) := by rw [data.full_v]; trivial
    obtain ⟨r, s', heq⟩ := (IntermediateField.mem_adjoin_range_iff K data.v z).mp hz
    by_cases hs0 : MvPolynomial.aeval data.v s' = 0
    · rw [hs0, div_zero] at heq
      exact ⟨0, 1, one_ne_zero, by simp [heq]⟩
    · exact ⟨φ_R r, φ_R s', fun h => hs0 (congrArg Subtype.val h), heq⟩
  have hmem_or_inv : ∀ z : data.M, z ∈ emb.toRingHom.range ∨ z⁻¹ ∈ emb.toRingHom.range := by
    intro z
    obtain ⟨a, b, hb0, rfl⟩ := hfrac z
    by_cases ha0 : a = 0
    · left
      rw [show (a : data.M) = 0 from congrArg Subtype.val ha0, zero_div]
      exact ⟨0, map_zero _⟩
    have ha_loc : algebraMap R_K R_loc a ≠ 0 := fun h =>
      ha0 (Subtype.ext (by
        have h1' : emb (algebraMap R_K R_loc a) = 0 := by rw [h, map_zero]
        have h2' : emb (algebraMap R_K R_loc a) = (a : data.M) := IsLocalization.lift_eq _ a
        exact h2'.symm.trans h1'))
    have hb_loc : algebraMap R_K R_loc b ≠ 0 := fun h =>
      hb0 (Subtype.ext (by
        have h1' : emb (algebraMap R_K R_loc b) = 0 := by rw [h, map_zero]
        have h2' : emb (algebraMap R_K R_loc b) = (b : data.M) := IsLocalization.lift_eq _ b
        exact h2'.symm.trans h1'))
    obtain ⟨n₁, u₁, hu₁, heq₁⟩ := hfactor _ ha_loc
    obtain ⟨n₂, u₂, hu₂, heq₂⟩ := hfactor _ hb_loc
    have hA : (a : data.M) = emb t_loc ^ n₁ * emb u₁ := by
      have h1' : emb (algebraMap R_K R_loc a) = (a : data.M) := IsLocalization.lift_eq _ a
      rw [← h1', heq₁, map_mul, map_pow]
    have hB : (b : data.M) = emb t_loc ^ n₂ * emb u₂ := by
      have h1' : emb (algebraMap R_K R_loc b) = (b : data.M) := IsLocalization.lift_eq _ b
      rw [← h1', heq₂, map_mul, map_pow]
    have htM : emb t_loc ≠ 0 := fun h => ht_loc_ne (hemb_inj (h.trans (map_zero _).symm))
    have hu₁M : emb u₁ ≠ 0 := fun h => hu₁.ne_zero (hemb_inj (h.trans (map_zero _).symm))
    have hu₂M : emb u₂ ≠ 0 := fun h => hu₂.ne_zero (hemb_inj (h.trans (map_zero _).symm))
    rcases le_total n₂ n₁ with hle | hle
    · left
      let u₂inv : R_loc := ((hu₂.unit⁻¹ : R_locˣ) : R_loc)
      refine ⟨t_loc ^ (n₁ - n₂) * u₁ * u₂inv, ?_⟩
      change emb (t_loc ^ (n₁ - n₂) * u₁ * u₂inv) = (a : data.M) / (b : data.M)
      rw [hA, hB, map_mul, map_mul, map_pow]
      have hinv : emb u₂inv = (emb u₂)⁻¹ := by
        apply mul_left_cancel₀ hu₂M
        rw [← map_mul, show u₂ * u₂inv = 1 from hu₂.unit.mul_inv, map_one,
          mul_inv_cancel₀ hu₂M]
      rw [hinv, show emb t_loc ^ n₁ = emb t_loc ^ (n₁ - n₂) * emb t_loc ^ n₂ by
        rw [← pow_add, Nat.sub_add_cancel hle]]
      field_simp [htM, hu₂M]
    · right
      let u₁inv : R_loc := ((hu₁.unit⁻¹ : R_locˣ) : R_loc)
      refine ⟨t_loc ^ (n₂ - n₁) * u₂ * u₁inv, ?_⟩
      change emb (t_loc ^ (n₂ - n₁) * u₂ * u₁inv) = ((a : data.M) / (b : data.M))⁻¹
      rw [inv_div, hA, hB, map_mul, map_mul, map_pow]
      have hinv : emb u₁inv = (emb u₁)⁻¹ := by
        apply mul_left_cancel₀ hu₁M
        rw [← map_mul, show u₁ * u₁inv = 1 from hu₁.unit.mul_inv, map_one,
          mul_inv_cancel₀ hu₁M]
      rw [hinv, show emb t_loc ^ n₂ = emb t_loc ^ (n₂ - n₁) * emb t_loc ^ n₁ by
        rw [← pow_add, Nat.sub_add_cancel hle]]
      field_simp [htM, hu₁M]
  let V₀ : ValuationSubring data.M :=
    { emb.toRingHom.range with
      mem_or_inv_mem' := hmem_or_inv }
  have hV₀_iff (z : data.M) : z ∈ V₀ ↔ ∃ a b : R_K, ev b ≠ 0 ∧ z = (a : data.M) / (b : data.M) := by
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective m.primeCompl w
      exact ⟨a, b.1, b.2, hmk_val a b⟩
    · rintro ⟨a, b, hb, rfl⟩
      have hb' : b ∈ m.primeCompl := hb
      exact ⟨IsLocalization.mk' R_loc a ⟨b, hb'⟩, hmk_val a ⟨b, hb'⟩⟩
  refine ⟨V₀, ?_, ?_, ?_, ?_⟩
  · intro c
    exact ⟨algebraMap K R_loc c, emb.commutes c⟩
  · intro htop
    have hinv_mem : (t_R : data.M)⁻¹ ∈ V₀ := by rw [htop]; trivial
    obtain ⟨a, b, hb, heq⟩ := (hV₀_iff _).mp hinv_mem
    have htM : (t_R : data.M) ≠ 0 := fun h => ht_ne (Subtype.ext h)
    have hbM : (b : data.M) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h, map_zero])
    have hmul : (b : data.M) = (t_R : data.M) * (a : data.M) := by
      field_simp [htM, hbM] at heq
      exact heq
    have hmulR : b = t_R * a := Subtype.ext hmul
    exact hb (by rw [hmulR, map_mul, ht_ev, zero_mul])
  · have hgal_mem (σ : GalGroup data.v) (z : data.M) (hz : z ∈ V₀) : σ z ∈ V₀ := by
      obtain ⟨a, b, hb, rfl⟩ := (hV₀_iff z).mp hz
      obtain ⟨fa, hfa⟩ := hφ_surj a
      obtain ⟨fb, hfb⟩ := hφ_surj b
      let mapσ : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K := MvPolynomial.map (galK σ).toRingEquiv.toRingHom
      have hσ_aeval (f : MvPolynomial (Fin 2) K) :
          σ (MvPolynomial.aeval data.v f) = MvPolynomial.aeval data.v (mapσ f) := by
        induction f using MvPolynomial.induction_on with
        | C c =>
          simp only [mapσ, MvPolynomial.aeval_C, MvPolynomial.map_C, galK_spec]
          rfl
        | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | mul_X f k h =>
          simp only [mapσ, map_mul, MvPolynomial.aeval_X, MvPolynomial.map_X, h]
          rw [(fixed_iff_general data.full_v (data.v k)).mp
            (IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩) σ]
      have hσ_ev (f : MvPolynomial (Fin 2) K) :
          MvPolynomial.aeval uK (mapσ f) = galK σ (MvPolynomial.aeval uK f) := by
        induction f using MvPolynomial.induction_on with
        | C c =>
          simp only [mapσ, MvPolynomial.aeval_C, MvPolynomial.map_C]
          rfl
        | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | mul_X f k h =>
          simp only [mapσ, map_mul, MvPolynomial.aeval_X, MvPolynomial.map_X, h]
          congr 1
          fin_cases k <;> simp [uK]
      rw [hV₀_iff]
      refine ⟨φ_R (mapσ fa), φ_R (mapσ fb), ?_, ?_⟩
      · rw [hev_φ, hσ_ev, ← hev_φ, hfb]
        exact (map_ne_zero (galK σ)).mpr hb
      · rw [map_div₀]
        have ha' : (a : data.M) = MvPolynomial.aeval data.v fa := (congrArg Subtype.val hfa).symm
        have hb' : (b : data.M) = MvPolynomial.aeval data.v fb := (congrArg Subtype.val hfb).symm
        rw [ha', hb', hσ_aeval, hσ_aeval]
        rfl
    intro σ z
    exact ⟨hgal_mem σ z, fun h => by
      have h' := hgal_mem σ.symm (σ z) h
      rwa [σ.symm_apply_apply] at h'⟩

  · intro f
    change MvPolynomial.aeval uK f ≠ 0 ↔ ∃ z ∈ V₀, (φ_R f : data.M) * z = 1
    rw [← hev_φ]
    constructor
    · intro h
      have hn : (φ_R f : data.M) ≠ 0 := fun hz =>
        h (by rw [show φ_R f = 0 from Subtype.ext hz, map_zero])
      refine ⟨(φ_R f : data.M)⁻¹, (hV₀_iff _).mpr ?_, mul_inv_cancel₀ hn⟩
      exact ⟨1,φ_R f,h,by simp⟩
    · rintro ⟨z,hz,hz'⟩ h
      obtain ⟨a,b,hb,rfl⟩ := (hV₀_iff _).mp hz
      have hn : (b : data.M) ≠ 0 := fun hh =>
        hb (by rw [show b = 0 from Subtype.ext hh,map_zero])
      rw [← mul_div_assoc, div_eq_iff hn, one_mul] at hz'
      have he : φ_R f * a = b := Subtype.ext hz'
      exact hb (by rw [← he,map_mul,h,zero_mul])

-- The translated center transforms by the same cocycle for every smooth point.
set_option maxHeartbeats 800000 in
private lemma liftPoints {l : Code} (h1 : one l) (data : JacobianData l)
    (base : Smooth l) :
    Nonempty (↥(Smooth l) ↪ (shortCurve data.A data.B).toAffine.Point) := by
  classical
  let _ : Field data.M := data.instField
  let _ : Algebra K data.M := data.instAlgK
  let _ : Algebra ℚ data.M := data.instAlgQ
  have hE_ell : (shortCurve data.A data.B).IsElliptic := data.isElliptic
  let AK := algebraMap ℚ K data.A
  let BK := algebraMap ℚ K data.B
  have hEK_ell : (shortCurve AK BK).IsElliptic := isElliptic_map_shortCurve (algebraMap ℚ K)
  let EK := (shortCurve AK BK).toAffine
  let MK := EK.FunctionField
  let val (u : Smooth l) := (markedValuation h1 data u.property.1 u.property.2).choose
  have spec (u : Smooth l) := (markedValuation h1 data u.property.1 u.property.2).choose_spec
  let W (u : Smooth l) : ValuationSubring MK := (val u).comap data.iso.symm.toRingEquiv.toRingHom
  have centers (u : Smooth l) : ∃ P : EK.Point,
      (cubicModel EK).overInfinity ( (W u).comap (translateAut AK BK P).toRingHom) ∧
      ∀ σ : GalGroup data.v, data.cocycle σ + pointMapAlg (galK σ).toAlgHom data.A data.B P = P := by
    let V₀ := val u
    have hV₀_K := (spec u).1
    have hV₀_nt : V₀ ≠ ⊤ := (spec u).2.1
    have hV₀_gal := (spec u).2.2.1
    let W₀ : ValuationSubring MK := V₀.comap data.iso.symm.toRingEquiv.toRingHom
    have hW₀_K : ∀ c : K, algebraMap K MK c ∈ W₀ := fun c => by
      change data.iso.symm (algebraMap K MK c) ∈ V₀
      rw [AlgEquiv.commutes]
      exact hV₀_K c
    have hW₀_ex : ∃ z : MK, z ∉ W₀ := by
      by_contra hall
      push Not at hall
      apply hV₀_nt
      apply top_unique
      intro z _
      have h1' : data.iso z ∈ W₀ := hall (data.iso z)
      change data.iso.symm (data.iso z) ∈ V₀ at h1'
      rwa [data.iso.symm_apply_apply] at h1'
    obtain ⟨P₀, hP₀_inf, hP₀_uniq⟩ := val_center_point W₀ hW₀_K hW₀_ex
    let τ₀ : MK ≃ₐ[K] MK := translateAut AK BK (-P₀)
    refine ⟨-P₀,hP₀_inf,?_⟩
    · intro σ
      let σK : MK ≃+* MK := data.iso.symm.toRingEquiv.trans (σ.toRingEquiv.trans data.iso.toRingEquiv)
      let gK : K ≃ₐ[ℚ] K := galK σ
      have hσK_const (c : K) : σK (algebraMap K MK c) = algebraMap K MK (gK c) := by
        change data.iso (σ (data.iso.symm (algebraMap K MK c))) = algebraMap K MK (galK σ c)
        rw [AlgEquiv.commutes, galK_spec, AlgEquiv.commutes]
      have hfixA : σK.toRingHom (algebraMap K MK AK) = algebraMap K MK AK := by
        change σK (algebraMap K MK (algebraMap ℚ K data.A)) = algebraMap K MK (algebraMap ℚ K data.A)
        rw [hσK_const, AlgEquiv.commutes]
      have hfixB : σK.toRingHom (algebraMap K MK BK) = algebraMap K MK BK := by
        change σK (algebraMap K MK (algebraMap ℚ K data.B)) = algebraMap K MK (algebraMap ℚ K data.B)
        rw [hσK_const, AlgEquiv.commutes]
      let t₁ : EK.Point := data.cocycle σ + pointMapAlg gK.toAlgHom data.A data.B (-P₀)
      have hσK_τ₀ : σK (τ₀ (U EK)) = translateAut AK BK t₁ (U EK) ∧
          σK (τ₀ (V EK)) = translateAut AK BK t₁ (V EK) := by
        have : CharZero MK := charZero_of_injective_algebraMap (algebraMap K MK).injective
        have : (shortCurve (algebraMap K MK AK) (algebraMap K MK BK)).IsElliptic :=
          isElliptic_map_shortCurve (algebraMap K MK)
        have h1' : pointMapFix σK.toRingHom hfixA hfixB
            (pointMapAlg τ₀.toAlgHom AK BK (genPoint AK BK)) =
            pointMapAlg (translateAut AK BK t₁).toAlgHom AK BK (genPoint AK BK) := by
          have hg_gen : pointMapFix σK.toRingHom hfixA hfixB (genPoint AK BK) =
              genPoint AK BK + constPoint AK BK (data.cocycle σ) := by
            rw [← translateAut_gen AK BK (data.cocycle σ)]
            unfold genPoint
            rw [pointMapFix_some, pointMapAlg_some]
            exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨data.gal_U σ, data.gal_V σ⟩
          have hg_const : pointMapFix σK.toRingHom hfixA hfixB (constPoint AK BK (-P₀)) =
              constPoint AK BK (pointMapAlg gK.toAlgHom data.A data.B (-P₀)) := by
            cases hP : -P₀ with
            | zero => rfl
            | some x y h =>
              dsimp only [constPoint]
              rw [pointMap_some, pointMapFix_some, pointMapAlg_some, pointMap_some]
              exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨hσK_const x, hσK_const y⟩
          rw [translateAut_gen, map_add, hg_gen, hg_const, translateAut_gen, add_assoc, ← map_add]
        unfold genPoint at h1'
        rw [pointMapAlg_some, pointMapFix_some, pointMapAlg_some,
          WeierstrassCurve.Affine.Point.some.injEq] at h1'
        exact h1'
      have hW₀_gal (z : MK) : z ∈ W₀ ↔ σK z ∈ W₀ := by
        change data.iso.symm z ∈ V₀ ↔ data.iso.symm (data.iso (σ (data.iso.symm z))) ∈ V₀
        rw [data.iso.symm_apply_apply]
        exact hV₀_gal σ (data.iso.symm z)
      have ht₁_inf : (cubicModel EK).overInfinity
          (W₀.comap (translateAut AK BK (-(-t₁))).toRingEquiv.toRingHom) := by
        rw [neg_neg]
        refine ⟨fun c => ?_, ?_⟩
        · change translateAut AK BK t₁ (algebraMap K MK c) ∈ W₀
          rw [AlgEquiv.commutes]
          exact hW₀_K c
        · change translateAut AK BK t₁ (U EK) ∉ W₀
          rw [← hσK_τ₀.1, ← hW₀_gal]
          exact hP₀_inf.2
      have ht₁_eq : -t₁ = P₀ := hP₀_uniq (-t₁) ht₁_inf
      have ht₁_eq' : t₁ = -P₀ := neg_eq_iff_eq_neg.mp ht₁_eq
      exact ht₁_eq'
  choose P hP using centers
  have inj : Function.Injective P := by
    intro u v huv
    have hw : W u = W v := by
      have hu := (hP u).1
      rw [huv] at hu
      have he := overInfinity_eq (cubicModel EK) hu (hP v).1
      ext z
      obtain ⟨w,rfl⟩ := (translateAut AK BK (P v)).surjective z
      exact SetLike.ext_iff.mp he w
    have hv : val u = val v := by
      ext z
      obtain ⟨w,rfl⟩ := data.iso.symm.surjective z
      exact SetLike.ext_iff.mp hw w
    have coord (i : Fin 2) : lifts u.val i = lifts v.val i := by
      let f : MvPolynomial (Fin 2) K := MvPolynomial.X i - MvPolynomial.C (lifts v.val i)
      by_contra hh
      have hn : MvPolynomial.aeval (lifts u.val) f ≠ 0 := by
        simp [f]
        exact sub_ne_zero.mpr hh
      obtain ⟨z,hz,eq⟩ := ((spec u).2.2.2 f).mp hn
      have hz' : z ∈ val v := by rw [← hv]; exact hz
      exact ((spec v).2.2.2 f).mpr ⟨z,hz',eq⟩ (by simp [f])
    exact Subtype.ext (Prod.ext ((algebraMap ℚ K).injective (coord 0))
      ((algebraMap ℚ K).injective (coord 1)))
  let j := pointMap (algebraMap ℚ K) data.A data.B
  have desc (u : Smooth l) : ∃ Q, j Q = P u - P base := by
    have fixed (σ : GalGroup data.v) :
        pointMapAlg (galK σ).toAlgHom data.A data.B (P u - P base) = P u - P base := by
      rw [map_sub]
      have hu := (hP u).2 σ
      have hb := (hP base).2 σ
      have eq := congrArg₂ (fun a b : EK.Point => a - b) hu hb
      simp only [add_sub_add_left_eq_sub] at eq
      exact eq
    have rational (x : K) (hx : ∀ σ : GalGroup data.v, galK σ x = x) :
        ∃ a : ℚ, algebraMap ℚ K a = x := by
      apply data.constants
      apply (fixed_iff_general data.full_v _).mpr
      intro σ
      rw [galK_spec,hx]
    generalize P u - P base = R at fixed ⊢
    cases R with
    | zero => exact ⟨0,map_zero j⟩
    | some x y h =>
      have xy (σ : GalGroup data.v) : galK σ x = x ∧ galK σ y = y := by
        have hh := fixed σ
        rw [pointMapAlg_some,WeierstrassCurve.Affine.Point.some.injEq] at hh
        exact hh
      obtain ⟨a,rfl⟩ := rational x (fun σ => (xy σ).1)
      obtain ⟨b,rfl⟩ := rational y (fun σ => (xy σ).2)
      have hab : (shortCurve data.A data.B).toAffine.Nonsingular a b := by
        apply (shortCurve_nonsingular_iff a b).mpr
        apply (algebraMap ℚ K).injective
        rw [map_pow,map_add,map_add,map_pow,map_mul]
        exact (shortCurve_nonsingular_iff _ _).mp h
      refine ⟨.some a b hab,?_⟩
      unfold j
      rw [pointMap_some]
  choose Q hQ using desc
  refine ⟨⟨Q,?_⟩⟩
  intro u v h
  apply inj
  have e := congrArg j h
  rw [hQ,hQ] at e
  simpa only [sub_add_cancel] using congrArg (fun z => z + P base) e

end Conjectures.CenterManuscripts.GenusOneFiniteLiftProof

open Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent
open Conjectures.CenterManuscripts.GenusOneFiniteLiftProof

theorem Conjectures.CenterManuscripts.GenusOneFiniteLift : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let S := fun l => {u : ℚ × ℚ | u ∈ Z l ∧ ¬ bad l u}; ∀ l, one l → (Z l).Finite → (S l).Nonempty → ∃ (E : WeierstrassCurve ℚ) (_h : E.IsElliptic), Finite E.toAffine.Point ∧ Nonempty (↥(S l) ↪ E.toAffine.Point)) := by
  intro poly Z absq high K par one bad S l h1 hf hs
  obtain ⟨u,hu⟩ := hs
  obtain ⟨data⟩ := exists_jacobian_data h1
  have hE : (shortCurve data.A data.B).IsElliptic := data.isElliptic
  obtain ⟨r,d,s,e,hd,he,hn,hw⟩ := exists_rational_map_of_jacobian_data h1 data
  exact ⟨shortCurve data.A data.B,hE,
    finite_elliptic_of_finite_zeros h1 data.A data.B r d s e hd he hn hw hf ⟨u,hu⟩,
    liftPoints h1 data ⟨u,hu⟩⟩
