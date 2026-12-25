import Mathlib
import Conjectures.CenterManuscripts.NodeFixedSectionProjection.GenericPos
import Conjectures.CenterManuscripts.NodeFixedSectionProjection.Specialize

noncomputable section

namespace Conjectures.CenterManuscripts.NodeAlg

open MvPolynomial IntermediateField Module Curve WithZero

private lemma ringHom_preserves_rat {A B : Type} [Field A] [Field B]
    [Algebra ℚ A] [Algebra ℚ B] (f : A →+* B) (q : ℚ) :
    f (algebraMap ℚ A q) = algebraMap ℚ B q := by
  have h : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  rw [h, map_div₀, map_div₀, map_div₀, map_intCast, map_intCast, map_intCast,
    map_natCast, map_natCast, map_natCast]

/-- The `2 * n` coordinate indeterminates are algebraically independent over `K` inside `L' = AlgebraicClosure (FractionRing (K[a, b]))`. -/
lemma algIndep_X_in_algClosure (m : ℕ) :
    let R_K := MvPolynomial (Fin m) K
    let F_K := FractionRing R_K
    let L' := AlgebraicClosure F_K
    AlgebraicIndependent K (fun i : Fin m => algebraMap R_K L' (X i)) := by
  intro R_K F_K L'
  have hinj : Function.Injective (algebraMap R_K L') :=
    (algebraMap F_K L').injective.comp (IsFractionRing.injective R_K F_K)
  rw [algebraicIndependent_iff]
  intro p hp
  have h1 : ∀ q : MvPolynomial (Fin m) K,
      aeval (fun i : Fin m => algebraMap R_K L' (X i)) q = algebraMap R_K L' q := fun q => by
    induction q using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C, IsScalarTower.algebraMap_apply K R_K L']
      rfl
    | add f g hf hg => rw [map_add, map_add, hf, hg]
    | mul_X f i hf => rw [map_mul, map_mul, aeval_X, hf]
  rw [h1 p] at hp
  exact hinj (hp.trans (map_zero _).symm)

/-- If `K ⊆ E_K` is a constant extension of `ℚ ⊆ F₀` and `L' ⊆ E_L` is a constant extension of
`K ⊆ E_K`, then `L' ⊗[ℚ] F₀ → E_L` is injective. -/
lemma injective_liftEquiv_comp {F₀ E_K E_L L' : Type} [Field F₀] [Algebra ℚ F₀]
    [Field E_K] [Algebra K E_K] [Algebra F₀ E_K]
    [Field L'] [Algebra K L'] [Algebra ℚ L'] [IsScalarTower ℚ K L']
    [Field E_L] [Algebra L' E_L] [Algebra E_K E_L] [Algebra ℚ E_L] [IsScalarTower ℚ L' E_L]
    (hExtK : IsConstantExtension ℚ F₀ K E_K) (hExtL : IsConstantExtension K E_K L' E_L) :
    letI : Algebra F₀ E_L := ((algebraMap E_K E_L).comp (algebraMap F₀ E_K)).toAlgebra
    letI : IsScalarTower ℚ F₀ E_L :=
      IsScalarTower.of_algebraMap_eq fun q => by
        change algebraMap ℚ E_L q = algebraMap E_K E_L (algebraMap F₀ E_K (algebraMap ℚ F₀ q))
        rw [hExtK.commutes q, hExtL.commutes,
          IsScalarTower.algebraMap_apply ℚ L' E_L, IsScalarTower.algebraMap_apply ℚ K L']
    Function.Injective (AlgHom.liftEquiv ℚ L' F₀ E_L (IsScalarTower.toAlgHom ℚ F₀ E_L)) := by
  letI : Algebra F₀ E_L := ((algebraMap E_K E_L).comp (algebraMap F₀ E_K)).toAlgebra
  letI : Algebra ℚ E_K := ((algebraMap K E_K).comp (algebraMap ℚ K)).toAlgebra
  haveI : IsScalarTower ℚ K E_K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower ℚ F₀ E_K :=
    IsScalarTower.of_algebraMap_eq fun q => by
      change algebraMap ℚ E_K q = algebraMap F₀ E_K (algebraMap ℚ F₀ q)
      rw [hExtK.commutes q]; rfl
  letI : Algebra K E_L := ((algebraMap L' E_L).comp (algebraMap K L')).toAlgebra
  haveI : IsScalarTower K L' E_L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower K E_K E_L :=
    IsScalarTower.of_algebraMap_eq fun c => (hExtL.commutes c).symm
  haveI : IsScalarTower ℚ F₀ E_L :=
    IsScalarTower.of_algebraMap_eq fun q => by
      change algebraMap ℚ E_L q = algebraMap E_K E_L (algebraMap F₀ E_K (algebraMap ℚ F₀ q))
      rw [hExtK.commutes q, hExtL.commutes,
        IsScalarTower.algebraMap_apply ℚ L' E_L, IsScalarTower.algebraMap_apply ℚ K L']
  let μK := AlgHom.liftEquiv ℚ K F₀ E_K (IsScalarTower.toAlgHom ℚ F₀ E_K)
  have hμK_inj : Function.Injective μK :=
    (RingHom.injective_iff_ker_eq_bot μK).mpr (hExtK.ker_liftEquiv K (j := AlgHom.id ℚ F₀) fun _ _ => id)
  let μL := AlgHom.liftEquiv K L' E_K E_L (IsScalarTower.toAlgHom K E_K E_L)
  have hμL_inj : Function.Injective μL :=
    (RingHom.injective_iff_ker_eq_bot μL).mpr (hExtL.ker_liftEquiv L' (j := AlgHom.id K E_K) fun _ _ => id)
  let e1 : TensorProduct ℚ L' F₀ ≃ₗ[ℚ] TensorProduct K L' (TensorProduct ℚ K F₀) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ K K L' F₀).symm.restrictScalars ℚ
  have hinj_lT : Function.Injective (μK.toLinearMap.lTensor L') :=
    Module.Flat.lTensor_preserves_injective_linearMap μK.toLinearMap hμK_inj
  have hfactor : ∀ z : TensorProduct ℚ L' F₀,
      AlgHom.liftEquiv ℚ L' F₀ E_L (IsScalarTower.toAlgHom ℚ F₀ E_L) z =
        μL (μK.toLinearMap.lTensor L' (e1 z)) := by
    intro z; induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul c u =>
      have he1 : e1 (c ⊗ₜ[ℚ] u) = c ⊗ₜ[K] ((1 : K) ⊗ₜ[ℚ] u) := rfl
      rw [he1, LinearMap.lTensor_tmul]
      simp [μK, μL, Algebra.smul_def]; left; rfl
    | add x y hx hy => simp [map_add, hx, hy]
  intro x y hxy
  exact e1.injective (hinj_lT (hμL_inj (by rw [← hfactor x, ← hfactor y]; exact hxy)))

/-- If `z ∈ L'⟮s⟯` is regular at all finite places of `L'⟮s⟯` (where `s` is transcendental over `L'`),
then `z ∈ L'[s]`. Moreover if `z / s^k` is regular at `∞`, then the polynomial has `natDegree ≤ k`. -/
lemma mem_polynomial_and_deg_of_valuation_le {L' E_L : Type} [Field L'] [Field E_L]
    [Algebra L' E_L] [IsFunctionField L' E_L] {s : E_L} (hs_tr : Transcendental L' s)
    {z : E_L} (hz : z ∈ L'⟮s⟯)
    (hfin : ∀ P : Place L' E_L, P.1 s ≤ 1 → P.1 z ≤ 1)
    {k : ℕ} (hinf : ∀ P : Place L' E_L, 1 < P.1 s → P.1 (z / s ^ k) ≤ 1) :
    ∃ p : Polynomial L', Polynomial.aeval s p = z ∧ p.natDegree ≤ k := by
  classical
  obtain ⟨a, b, hab⟩ := (IntermediateField.mem_adjoin_simple_iff L' z).mp hz
  by_cases hz0 : z = 0
  · exact ⟨0, by simp [hz0], by simp⟩
  have hbz_ne : Polynomial.aeval s b ≠ 0 := fun h0 => hz0 (by rw [hab, h0, div_zero])
  have hb_nz : b ≠ 0 := fun h0 => hbz_ne (by simp [h0])
  -- Reduce a / b to coprime a' / b'.
  let g := EuclideanDomain.gcd a b
  have hg_ne : g ≠ 0 := fun h0 => hb_nz ((EuclideanDomain.gcd_eq_zero_iff.mp h0).2)
  let a' := a / g
  let b' := b / g
  have ha_eq : a = g * a' := (EuclideanDomain.mul_div_cancel' hg_ne (EuclideanDomain.gcd_dvd_left a b)).symm
  have hb_eq : b = g * b' := (EuclideanDomain.mul_div_cancel' hg_ne (EuclideanDomain.gcd_dvd_right a b)).symm
  have hcop : IsCoprime a' b' := by
    let u0 := EuclideanDomain.gcdA a b
    let v0 := EuclideanDomain.gcdB a b
    refine ⟨u0, v0, ?_⟩
    have hbez : g = a * u0 + b * v0 := EuclideanDomain.gcd_eq_gcd_ab a b
    rw [ha_eq, hb_eq] at hbez
    exact mul_left_cancel₀ hg_ne (by
      calc g * (u0 * a' + v0 * b')
          = g * a' * u0 + g * b' * v0 := by ring
        _ = g := hbez.symm
        _ = g * 1 := (mul_one g).symm)
  have hab' : z = Polynomial.aeval s a' / Polynomial.aeval s b' := by
    have hgz_ne : Polynomial.aeval s g ≠ 0 := fun h0 =>
      hg_ne (transcendental_iff_injective.mp hs_tr (by simpa using h0))
    rw [hab, ha_eq, hb_eq, map_mul, map_mul, mul_div_mul_left _ _ hgz_ne]
  have hb'_ne : b' ≠ 0 := fun h0 => hb_nz (by rw [hb_eq, h0, mul_zero])
  -- Show b' is a unit (degree 0) — else it has a root r in AlgebraicClosure L', giving a finite place where b'(s) = 0, a'(s) ≠ 0!
  have hb'_deg0 : b'.natDegree = 0 := by
    by_contra hpos
    let Ω := AlgebraicClosure L'
    have hbΩ : (b'.map (algebraMap L' Ω)).natDegree = b'.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (algebraMap L' Ω).injective b'
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (b'.map (algebraMap L' Ω)) fun hd =>
      hpos (hbΩ.symm.trans (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hd.le))
    let m : Polynomial L' := minpoly L' r
    have hm_irr : Irreducible m := minpoly.irreducible (IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic r))
    have hm_dvd : m ∣ b' := minpoly.dvd L' r (by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hr)
    have htr_ms : Polynomial.aeval s m ≠ 0 := fun h0 =>
      hm_irr.ne_zero (transcendental_iff_injective.mp hs_tr (by simpa using h0))
    -- Construct a place P of E_L where P.1 (aeval s m) < 1 and P.1 s ≤ 1!
    let ι : Polynomial L' →ₐ[L'] E_L := Polynomial.aeval s
    let A0 : Subring E_L := ι.range.toSubring
    let Im : Ideal A0 := Ideal.span {⟨ι m, ⟨m, rfl⟩⟩}
    have hIm_ne : Im ≠ ⊤ := fun htop => by
      have h1 : (⟨1, ⟨1, map_one ι⟩⟩ : A0) ∈ Im := htop ▸ trivial
      rw [Ideal.mem_span_singleton] at h1
      obtain ⟨⟨_, q, rfl⟩, hq⟩ := h1
      have hm_eq : m * q = 1 := transcendental_iff_injective.mp hs_tr (by
        have := congrArg Subtype.val hq; simpa [map_mul, map_one] using this.symm)
      exact hm_irr.not_isUnit ⟨⟨m, q, hm_eq, mul_comm m q ▸ hm_eq⟩, rfl⟩
    obtain ⟨V, hA0V, hImV⟩ := Ideal.image_subset_nonunits_valuationSubring Im hIm_ne
    have hV_over : V.IsOver L' := fun c => hA0V ⟨Polynomial.C c, Polynomial.aeval_C s c⟩
    have hV_ne_top : V ≠ ⊤ := fun ht => by
      have hnu : ι m ∈ (⊤ : ValuationSubring E_L).nonunits := ht ▸ hImV ⟨⟨ι m, ⟨m, rfl⟩⟩, Ideal.subset_span rfl, rfl⟩
      rw [ValuationSubring.mem_nonunits_iff] at hnu
      have hge : 1 ≤ (⊤ : ValuationSubring E_L).valuation (ι m) :=
        calc (1 : _) = (⊤ : ValuationSubring E_L).valuation (ι m * (ι m)⁻¹) := by
              rw [mul_inv_cancel₀ htr_ms, map_one]
          _ = (⊤ : ValuationSubring E_L).valuation (ι m) *
              (⊤ : ValuationSubring E_L).valuation (ι m)⁻¹ := map_mul _ _ _
          _ ≤ (⊤ : ValuationSubring E_L).valuation (ι m) * 1 :=
              mul_le_mul' le_rfl ((⊤ : ValuationSubring E_L).valuation_le_one ⟨_, ValuationSubring.mem_top _⟩)
          _ = (⊤ : ValuationSubring E_L).valuation (ι m) := mul_one _
      exact not_le_of_gt hnu hge
    obtain ⟨P, hPring⟩ := (Curve.eq_top_or_exists_ring_eq V hV_over).resolve_left hV_ne_top
    have hs_reg : P.1 s ≤ 1 := by
      change s ∈ P.ring; rw [hPring]; exact hA0V ⟨Polynomial.X, Polynomial.aeval_X s⟩
    have hm_lt : P.1 (ι m) < 1 := by
      have hnu : ι m ∈ P.ring.nonunits := hPring ▸ hImV ⟨⟨ι m, ⟨m, rfl⟩⟩, Ideal.subset_span rfl, rfl⟩
      rw [ValuationSubring.mem_nonunits_iff] at hnu
      exact P.valuation_ring_lt_one_iff.mp hnu
    obtain ⟨u, v, hbez⟩ := hcop
    have h1_eq : ι (u * a' + v * b') = 1 := by rw [hbez, map_one]
    have hb'_lt : P.1 (ι b') < 1 := by
      obtain ⟨q, hq⟩ := hm_dvd
      rw [hq, map_mul, map_mul]
      have hq_le : P.1 (ι q) ≤ 1 := by change ι q ∈ P.ring; rw [hPring]; exact hA0V ⟨q, rfl⟩
      calc P.1 (ι m) * P.1 (ι q)
          ≤ P.1 (ι m) * 1 := mul_le_mul' le_rfl hq_le
        _ = P.1 (ι m) := mul_one _
        _ < 1 := hm_lt
    have ha'_lt : P.1 (ι a') < 1 := by
      have hz_reg : P.1 z ≤ 1 := hfin P hs_reg
      have : ι a' = z * ι b' := by
        have hb'z : ι b' ≠ 0 := fun h0 => hb'_ne (transcendental_iff_injective.mp hs_tr (by simpa using h0))
        rw [hab', div_mul_cancel₀ _ hb'z]
      rw [this, map_mul]
      calc P.1 z * P.1 (ι b')
          ≤ 1 * P.1 (ι b') := mul_le_mul' hz_reg le_rfl
        _ = P.1 (ι b') := one_mul _
        _ < 1 := hb'_lt
    have hu_le : P.1 (ι u) ≤ 1 := by change ι u ∈ P.ring; rw [hPring]; exact hA0V ⟨u, rfl⟩
    have hv_le : P.1 (ι v) ≤ 1 := by change ι v ∈ P.ring; rw [hPring]; exact hA0V ⟨v, rfl⟩
    have hlt1 : P.1 1 < 1 := by
      rw [← h1_eq, map_add, map_mul, map_mul]
      exact (P.1.map_add _ _).trans_lt (max_lt
        (by
          rw [P.1.map_mul]
          calc P.1 (ι u) * P.1 (ι a') ≤ 1 * P.1 (ι a') := mul_le_mul' hu_le le_rfl
            _ = P.1 (ι a') := one_mul _
            _ < 1 := ha'_lt)
        (by
          rw [P.1.map_mul]
          calc P.1 (ι v) * P.1 (ι b') ≤ 1 * P.1 (ι b') := mul_le_mul' hv_le le_rfl
            _ = P.1 (ι b') := one_mul _
            _ < 1 := hb'_lt))
    simp at hlt1
  have hb'_eq : b' = Polynomial.C (b'.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hb'_deg0
  have hc0_ne : b'.coeff 0 ≠ 0 := fun h0 => hb'_ne (by rw [hb'_eq, h0, map_zero])
  let p : Polynomial L' := Polynomial.C (b'.coeff 0)⁻¹ * a'
  have hp_ev : Polynomial.aeval s p = z := by
    rw [hab', hb'_eq, Polynomial.aeval_C, show p = Polynomial.C (b'.coeff 0)⁻¹ * a' from rfl,
      map_mul, Polynomial.aeval_C, div_eq_inv_mul, map_inv₀]
  refine ⟨p, hp_ev, ?_⟩
  by_contra hgt; push Not at hgt
  -- Construct a place P of E_L with 1 < P.1 s!
  let ι_inv : Polynomial L' →ₐ[L'] E_L := Polynomial.aeval s⁻¹
  have hs_ne : s ≠ 0 := fun h0 => hs_tr (h0 ▸ isAlgebraic_zero)
  have hs_inv_tr : Transcendental L' s⁻¹ := fun ha =>
    hs_tr (by rw [show s = s⁻¹⁻¹ by simp]; exact ha.inv)
  let A_inf : Subring E_L := ι_inv.range.toSubring
  let I_inf : Ideal A_inf := Ideal.span {⟨s⁻¹, ⟨Polynomial.X, Polynomial.aeval_X s⁻¹⟩⟩}
  have hI_ne : I_inf ≠ ⊤ := fun htop => by
    have h1 : (⟨1, ⟨1, map_one ι_inv⟩⟩ : A_inf) ∈ I_inf := htop ▸ trivial
    rw [Ideal.mem_span_singleton] at h1
    obtain ⟨⟨_, q, rfl⟩, hq⟩ := h1
    have hXq : Polynomial.X * q = 1 := transcendental_iff_injective.mp hs_inv_tr (by
      have := congrArg Subtype.val hq; simpa [map_mul, map_one] using this.symm)
    have := congrArg (Polynomial.eval 0) hXq; simp at this
  obtain ⟨V, hAV, hIV⟩ := Ideal.image_subset_nonunits_valuationSubring I_inf hI_ne
  have hV_over : V.IsOver L' := fun c => hAV ⟨Polynomial.C c, Polynomial.aeval_C s⁻¹ c⟩
  have hV_ne_top : V ≠ ⊤ := fun ht => by
    have hnu : s⁻¹ ∈ (⊤ : ValuationSubring E_L).nonunits := ht ▸ hIV ⟨⟨s⁻¹, ⟨Polynomial.X, Polynomial.aeval_X s⁻¹⟩⟩, Ideal.subset_span rfl, rfl⟩
    rw [ValuationSubring.mem_nonunits_iff] at hnu
    have hge : 1 ≤ (⊤ : ValuationSubring E_L).valuation s⁻¹ :=
      calc (1 : _) = (⊤ : ValuationSubring E_L).valuation (s⁻¹ * s) := by
            rw [inv_mul_cancel₀ hs_ne, map_one]
        _ = (⊤ : ValuationSubring E_L).valuation s⁻¹ *
            (⊤ : ValuationSubring E_L).valuation s := map_mul _ _ _
        _ ≤ (⊤ : ValuationSubring E_L).valuation s⁻¹ * 1 :=
            mul_le_mul' le_rfl ((⊤ : ValuationSubring E_L).valuation_le_one ⟨_, ValuationSubring.mem_top _⟩)
        _ = (⊤ : ValuationSubring E_L).valuation s⁻¹ := mul_one _
    exact not_le_of_gt hnu hge
  obtain ⟨P, hPring⟩ := (Curve.eq_top_or_exists_ring_eq V hV_over).resolve_left hV_ne_top
  have hsinv_lt : P.1 s⁻¹ < 1 := by
    have hnu : s⁻¹ ∈ P.ring.nonunits := hPring ▸ hIV ⟨⟨s⁻¹, ⟨Polynomial.X, Polynomial.aeval_X s⁻¹⟩⟩, Ideal.subset_span rfl, rfl⟩
    rw [ValuationSubring.mem_nonunits_iff] at hnu
    exact P.valuation_ring_lt_one_iff.mp hnu
  have hs_gt : 1 < P.1 s := by
    rw [map_inv₀] at hsinv_lt
    exact (inv_lt_one_iff₀).mp hsinv_lt |>.resolve_left (not_le.mpr (zero_lt_iff.mpr ((map_ne_zero P.1).mpr hs_ne)))
  have hp_ne : p ≠ 0 := fun h0 => hz0 (by rw [← hp_ev, h0, map_zero])
  have hv_p := P.valuation_aeval_of_one_lt hs_gt hp_ne
  have hdiv_le : P.1 (z / s ^ k) ≤ 1 := hinf P hs_gt
  rw [← hp_ev, map_div₀, hv_p, map_pow] at hdiv_le
  have hsk_pos : 0 < P.1 s ^ k := pow_pos (zero_lt_one.trans hs_gt) k
  have hle_pow : P.1 s ^ p.natDegree ≤ P.1 s ^ k := by
    calc P.1 s ^ p.natDegree
        = P.1 s ^ p.natDegree / P.1 s ^ k * P.1 s ^ k := (div_mul_cancel₀ _ hsk_pos.ne').symm
      _ ≤ 1 * P.1 s ^ k := mul_le_mul' hdiv_le le_rfl
      _ = P.1 s ^ k := one_mul _
  exact not_lt_of_ge hle_pow (pow_lt_pow_right₀ hs_gt hgt)

private lemma minpoly_coeff_poly_deg {L' E_L : Type} [Field L'] [Field E_L]
    [Algebra L' E_L] [IsFunctionField L' E_L] {s₁ s₂ : E_L} {n : ℕ} (hn_pos : 0 < n)
    (hs1_tr : Transcendental L' s₁) (hfinL : Module.finrank L'⟮s₁⟯ E_L = n)
    (hbir : IntermediateField.adjoin L' ({s₁, s₂} : Set E_L) = ⊤)
    (hs2_int_fin : ∀ P : Place L' E_L, P.1 s₁ ≤ 1 → P.1 s₂ ≤ 1)
    (hs2_rat_inf : ∀ P : Place L' E_L, 1 < P.1 s₁ → P.1 (s₂ / s₁) ≤ 1) :
    let m_L : Polynomial L'⟮s₁⟯ := minpoly L'⟮s₁⟯ s₂
    ∀ k : ℕ, ∃ p : Polynomial L',
      Polynomial.aeval s₁ p = (m_L.coeff k).val ∧ p.natDegree ≤ n - k := by
  classical
  haveI : FiniteDimensional L'⟮s₁⟯ E_L := Module.finite_of_finrank_pos (by omega)
  intro m_L k
  have hmL_mon : m_L.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral s₂)
  have htop_s2 : IntermediateField.adjoin L'⟮s₁⟯ ({s₂} : Set E_L) = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := L'), IntermediateField.adjoin_simple_adjoin_simple]
    exact hbir
  have hmL_deg : m_L.natDegree = n := by
    have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := L'⟮s₁⟯) s₂)
    rw [htop_s2, IntermediateField.finrank_top'] at h1; exact h1.symm.trans hfinL
  by_cases hk : n ≤ k
  · by_cases he : k = n
    · rw [he]
      exact ⟨1, by rw [show m_L.coeff n = m_L.coeff m_L.natDegree by rw [hmL_deg],
        ← Polynomial.leadingCoeff, hmL_mon.leadingCoeff]; simp, by simp⟩
    · exact ⟨0, by rw [m_L.coeff_eq_zero_of_natDegree_lt (by omega)]; simp, by simp⟩
  let ιL : Polynomial L' →ₐ[L'] L'⟮s₁⟯ :=
    { toFun := fun p => ⟨Polynomial.aeval s₁ p, by
        induction p using Polynomial.induction_on' with
        | add r1 r2 h1 h2 => simp only [map_add]; exact L'⟮s₁⟯.add_mem h1 h2
        | monomial d c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
          exact L'⟮s₁⟯.mul_mem (IntermediateField.algebraMap_mem _ _)
            (pow_mem (IntermediateField.mem_adjoin_simple_self L' s₁) d)⟩
      map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _),
      map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ => Subtype.ext (map_add _ _ _),
      commutes' := fun c => Subtype.ext (Polynomial.aeval_C s₁ c) }
  letI : Algebra (Polynomial L') L'⟮s₁⟯ := ιL.toRingHom.toAlgebra
  letI : Algebra (Polynomial L') E_L := ((algebraMap L'⟮s₁⟯ E_L).comp ιL.toRingHom).toAlgebra
  haveI : IsScalarTower (Polynomial L') L'⟮s₁⟯ E_L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L' (Polynomial L') E_L :=
    IsScalarTower.of_algebraMap_eq fun c => (Polynomial.aeval_C s₁ c).symm
  haveI : FaithfulSMul (Polynomial L') L'⟮s₁⟯ :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr fun p q hpq =>
      transcendental_iff_injective.mp hs1_tr (congrArg Subtype.val hpq)
  haveI : IsFractionRing (Polynomial L') L'⟮s₁⟯ :=
    IsFractionRing.of_field (Polynomial L') L'⟮s₁⟯ fun w => by
      obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff L' w.val).mp w.property
      exact ⟨p, q, Subtype.ext hpq⟩
  have hs2_int : IsIntegral (Polynomial L') s₂ := by
    refine (isIntegral_iff_valuation_le_one (k := L') (R := Polynomial L')).mpr fun P hP => ?_
    exact hs2_int_fin P (hP Polynomial.X |> fun h => by
      simpa [show algebraMap (Polynomial L') E_L Polynomial.X = s₁ from Polynomial.aeval_X s₁] using h)
  have hcoeff_fin : ∀ P : Place L' E_L, P.1 s₁ ≤ 1 → P.1 (m_L.coeff k).val ≤ 1 := by
    intro P hP
    have hmin := minpoly.isIntegrallyClosed_eq_field_fractions L'⟮s₁⟯ E_L hs2_int
    have hval : (m_L.coeff k).val = Polynomial.aeval s₁ ((minpoly (Polynomial L') s₂).coeff k) := by
      have := congrArg (fun p : Polynomial L'⟮s₁⟯ => p.coeff k) hmin
      rw [Polynomial.coeff_map] at this; exact congrArg Subtype.val this
    rw [hval]; exact P.valuation_aeval_le_one hP _
  have hcoeff_inf : ∀ P : Place L' E_L, 1 < P.1 s₁ → P.1 ((m_L.coeff k).val / s₁ ^ (n - k)) ≤ 1 := by
    have hs1_ne : s₁ ≠ 0 := fun h0 => hs1_tr (h0 ▸ isAlgebraic_zero)
    let s_inv : E_L := s₁⁻¹
    have hs_inv_tr : Transcendental L' s_inv := fun ha =>
      hs1_tr (by rw [show s₁ = s_inv⁻¹ by simp [s_inv]]; exact ha.inv)
    let I0 : Ideal (Polynomial L') := Ideal.span {Polynomial.X}
    haveI : I0.IsPrime := (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
    let O_inf := Localization.AtPrime I0
    let ι_inv_sub : Polynomial L' →+* L'⟮s₁⟯ :=
      { toFun := fun r => ⟨Polynomial.aeval s_inv r, by
            induction r using Polynomial.induction_on' with
            | add r1 r2 h1 h2 => simp only [map_add]; exact L'⟮s₁⟯.add_mem h1 h2
            | monomial d c =>
              rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
              exact L'⟮s₁⟯.mul_mem (IntermediateField.algebraMap_mem _ _)
                (pow_mem (L'⟮s₁⟯.inv_mem (IntermediateField.mem_adjoin_simple_self L' s₁)) d)⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
    let φ_inf : O_inf →+* L'⟮s₁⟯ :=
      IsLocalization.lift (M := I0.primeCompl) (g := ι_inv_sub)
        (fun w => isUnit_iff_ne_zero.mpr fun h0 => w.property (by
          have h0' : Polynomial.aeval s_inv w.val = 0 := congrArg Subtype.val h0
          have : w.val = 0 := transcendental_iff_injective.mp hs_inv_tr (h0'.trans (map_zero _).symm)
          rw [this]; exact I0.zero_mem))
    letI : Algebra O_inf L'⟮s₁⟯ := φ_inf.toAlgebra
    letI : Algebra O_inf E_L := ((algebraMap L'⟮s₁⟯ E_L).comp φ_inf).toAlgebra
    haveI : IsScalarTower O_inf L'⟮s₁⟯ E_L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    haveI : IsScalarTower L' O_inf E_L :=
      IsScalarTower.of_algebraMap_eq fun c => by
        change algebraMap L' E_L c = (φ_inf (algebraMap (Polynomial L') O_inf (Polynomial.C c))).val
        rw [IsLocalization.lift_eq]; exact (Polynomial.aeval_C s_inv c).symm
    haveI : IsDomain O_inf := IsLocalization.isDomain_localization I0.primeCompl_le_nonZeroDivisors
    haveI : IsPrincipalIdealRing O_inf := ⟨fun J => by
      obtain ⟨p, hp⟩ := (IsPrincipalIdealRing.principal (J.comap (algebraMap (Polynomial L') O_inf))).principal
      refine ⟨algebraMap (Polynomial L') O_inf p, le_antisymm ?_ ?_⟩
      · intro x hx
        obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective I0.primeCompl x
        have hr : r ∈ J.comap (algebraMap (Polynomial L') O_inf) := by
          change algebraMap (Polynomial L') O_inf r ∈ J
          rw [← IsLocalization.mk'_spec' O_inf r s]; exact J.mul_mem_left _ hx
        rw [hp, Ideal.mem_span_singleton] at hr
        obtain ⟨q, rfl⟩ := hr
        rw [Ideal.mem_span_singleton]
        refine ⟨IsLocalization.mk' O_inf q s, ?_⟩
        apply (IsLocalization.map_units O_inf s).mul_right_cancel
        dsimp only
        rw [IsLocalization.mk'_spec O_inf (p * q) s, mul_assoc,
          IsLocalization.mk'_spec O_inf q s, map_mul]
      · rw [Ideal.span_singleton_le_iff_mem]
        exact (hp.symm ▸ Ideal.subset_span rfl : p ∈ J.comap (algebraMap (Polynomial L') O_inf))⟩
    haveI : IsIntegrallyClosed O_inf := inferInstance
    haveI : FaithfulSMul O_inf L'⟮s₁⟯ :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr fun x y hxy => by
        obtain ⟨⟨rx, sx⟩, rfl⟩ := IsLocalization.mk'_surjective I0.primeCompl x
        obtain ⟨⟨ry, sy⟩, rfl⟩ := IsLocalization.mk'_surjective I0.primeCompl y
        have h1 : φ_inf (IsLocalization.mk' O_inf rx sx) = φ_inf (IsLocalization.mk' O_inf ry sy) := hxy
        have hmx := congrArg φ_inf (IsLocalization.mk'_spec' O_inf rx sx)
        have hmy := congrArg φ_inf (IsLocalization.mk'_spec' O_inf ry sy)
        rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at hmx hmy
        have heq : Polynomial.aeval s_inv (sy.val * rx) = Polynomial.aeval s_inv (sx.val * ry) := by
          have := congrArg Subtype.val (by
            calc ι_inv_sub sy.val * ι_inv_sub rx
                = ι_inv_sub sy.val * (ι_inv_sub sx.val * φ_inf (IsLocalization.mk' O_inf rx sx)) := by rw [← hmx]
              _ = ι_inv_sub sx.val * (ι_inv_sub sy.val * φ_inf (IsLocalization.mk' O_inf ry sy)) := by rw [h1]; ring
              _ = ι_inv_sub sx.val * ι_inv_sub ry := by rw [hmy])
          simpa [ι_inv_sub, map_mul] using this
        have hpoly : sy.val * rx = sx.val * ry := transcendental_iff_injective.mp hs_inv_tr heq
        exact IsLocalization.mk'_eq_of_eq hpoly.symm
    haveI : IsFractionRing O_inf L'⟮s₁⟯ :=
      IsFractionRing.of_field O_inf L'⟮s₁⟯ fun w => by
        have hw_s : w.val ∈ L'⟮s_inv⟯ := by
          have : L'⟮s₁⟯ = L'⟮s_inv⟯ := by
            apply le_antisymm
            · apply adjoin_le_iff.mpr; intro z hz; rw [Set.mem_singleton_iff.mp hz]
              rw [show s₁ = s_inv⁻¹ by simp [s_inv]]
              exact L'⟮s_inv⟯.inv_mem (IntermediateField.mem_adjoin_simple_self L' s_inv)
            · apply adjoin_le_iff.mpr; intro z hz; rw [Set.mem_singleton_iff.mp hz]
              exact L'⟮s₁⟯.inv_mem (IntermediateField.mem_adjoin_simple_self L' s₁)
          rw [← this]; exact w.property
        obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff L' w.val).mp hw_s
        by_cases hw0 : w.val = 0
        · exact ⟨0, 1, by simp [Subtype.ext_iff, hw0]⟩
        · have hq0 : q ≠ 0 := fun hz => hw0 (by rw [hpq, hz, map_zero, div_zero])
          let dp := p.natTrailingDegree; let dq := q.natTrailingDegree
          let p' := ∑ i ∈ Finset.range (p.natDegree + 1 - dp), Polynomial.C (p.coeff (i + dp)) * Polynomial.X ^ i
          let q' := ∑ i ∈ Finset.range (q.natDegree + 1 - dq), Polynomial.C (q.coeff (i + dq)) * Polynomial.X ^ i
          have hp_f : p = Polynomial.X ^ dp * p' := by
            ext j; change p.coeff j = (Polynomial.X ^ dp * p').coeff j; rw [Polynomial.coeff_X_pow_mul']
            by_cases hj : dp ≤ j
            · rw [if_pos hj]; dsimp only [p']
              change p.coeff j = Polynomial.lcoeff L' (j - dp) (∑ i ∈ Finset.range (p.natDegree + 1 - dp), Polynomial.C (p.coeff (i + dp)) * Polynomial.X ^ i)
              rw [map_sum]; simp only [Polynomial.lcoeff_apply]
              by_cases hhi : j - dp < p.natDegree + 1 - dp
              · simp [Polynomial.coeff_C_mul_X_pow, hhi, show j - dp + dp = j by omega]
              · rw [Finset.sum_eq_zero fun i hi => by
                  have := Finset.mem_range.mp hi
                  rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]]
                exact p.coeff_eq_zero_of_natDegree_lt (by omega)
            · rw [if_neg hj]; exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (not_le.mp hj)
          have hq_f : q = Polynomial.X ^ dq * q' := by
            ext j; change q.coeff j = (Polynomial.X ^ dq * q').coeff j; rw [Polynomial.coeff_X_pow_mul']
            by_cases hj : dq ≤ j
            · rw [if_pos hj]; dsimp only [q']
              change q.coeff j = Polynomial.lcoeff L' (j - dq) (∑ i ∈ Finset.range (q.natDegree + 1 - dq), Polynomial.C (q.coeff (i + dq)) * Polynomial.X ^ i)
              rw [map_sum]; simp only [Polynomial.lcoeff_apply]
              by_cases hhi : j - dq < q.natDegree + 1 - dq
              · simp [Polynomial.coeff_C_mul_X_pow, hhi, show j - dq + dq = j by omega]
              · rw [Finset.sum_eq_zero fun i hi => by
                  have := Finset.mem_range.mp hi
                  rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]]
                exact q.coeff_eq_zero_of_natDegree_lt (by omega)
            · rw [if_neg hj]; exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (not_le.mp hj)
          have hq'_nc : q' ∈ I0.primeCompl := fun hm => by
            rw [SetLike.mem_coe, Ideal.mem_span_singleton, Polynomial.X_dvd_iff] at hm
            have : q'.coeff 0 = q.coeff dq := by
              have h0 : (Polynomial.X ^ dq * q').coeff (0 + dq) = q.coeff dq := by
                rw [zero_add]; exact congrArg (fun r : Polynomial L' => r.coeff dq) hq_f.symm
              rw [Polynomial.coeff_X_pow_mul] at h0; exact h0
            rw [this] at hm; exact Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hq0 hm
          have hq'_ev_ne : Polynomial.aeval s_inv q' ≠ 0 := fun hz =>
            hq'_nc (by
              have : q' = 0 := transcendental_iff_injective.mp hs_inv_tr (by simpa using hz)
              rw [this]; exact I0.zero_mem)
          have hs_inv_ne : s_inv ≠ 0 := inv_ne_zero hs1_ne
          by_cases hge : dq ≤ dp
          · refine ⟨IsLocalization.mk' O_inf (Polynomial.X ^ (dp - dq) * p') ⟨q', hq'_nc⟩, 1, ?_⟩
            apply Subtype.ext
            rw [map_one, div_one]
            have hm := congrArg φ_inf (IsLocalization.mk'_spec' O_inf (Polynomial.X ^ (dp - dq) * p') ⟨q', hq'_nc⟩)
            rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at hm
            have hval : (φ_inf (IsLocalization.mk' O_inf (Polynomial.X ^ (dp - dq) * p') ⟨q', hq'_nc⟩)).val =
                Polynomial.aeval s_inv (Polynomial.X ^ (dp - dq) * p') / Polynomial.aeval s_inv q' := by
              refine eq_div_of_mul_eq hq'_ev_ne ?_
              have h := congrArg Subtype.val hm
              change Polynomial.aeval s_inv q' *
                (φ_inf (IsLocalization.mk' O_inf (Polynomial.X ^ (dp - dq) * p') ⟨q', hq'_nc⟩)).val =
                Polynomial.aeval s_inv (Polynomial.X ^ (dp - dq) * p') at h
              rw [mul_comm] at h; exact h
            change w.val = (φ_inf (IsLocalization.mk' O_inf (Polynomial.X ^ (dp - dq) * p') ⟨q', hq'_nc⟩)).val
            rw [hval, hpq, hp_f, hq_f, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
              Polynomial.aeval_X]
            have : s_inv ^ dp = s_inv ^ dq * s_inv ^ (dp - dq) := by rw [← pow_add, Nat.add_sub_cancel' hge]
            rw [this]; field_simp [hs_inv_ne, hq'_ev_ne]
          · push Not at hge
            refine ⟨IsLocalization.mk' O_inf p' ⟨q', hq'_nc⟩,
              algebraMap (Polynomial L') O_inf (Polynomial.X ^ (dq - dp)), ?_⟩
            apply Subtype.ext
            have hm1 := congrArg φ_inf (IsLocalization.mk'_spec' O_inf p' ⟨q', hq'_nc⟩)
            rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at hm1
            have h1 : (φ_inf (IsLocalization.mk' O_inf p' ⟨q', hq'_nc⟩)).val =
                Polynomial.aeval s_inv p' / Polynomial.aeval s_inv q' := by
              refine eq_div_of_mul_eq hq'_ev_ne ?_
              have h := congrArg Subtype.val hm1
              change Polynomial.aeval s_inv q' *
                (φ_inf (IsLocalization.mk' O_inf p' ⟨q', hq'_nc⟩)).val =
                Polynomial.aeval s_inv p' at h
              rw [mul_comm] at h; exact h
            have h2 : (φ_inf (algebraMap (Polynomial L') O_inf (Polynomial.X ^ (dq - dp)))).val = s_inv ^ (dq - dp) := by
              rw [IsLocalization.lift_eq]; change Polynomial.aeval s_inv (Polynomial.X ^ (dq - dp)) = _
              rw [map_pow, Polynomial.aeval_X]
            change w.val = (φ_inf (IsLocalization.mk' O_inf p' ⟨q', hq'_nc⟩)).val /
              (φ_inf (algebraMap (Polynomial L') O_inf (Polynomial.X ^ (dq - dp)))).val
            rw [h1, h2, hpq, hp_f, hq_f, map_mul, map_mul, map_pow, map_pow, Polynomial.aeval_X]
            have : s_inv ^ dq = s_inv ^ dp * s_inv ^ (dq - dp) := by rw [← pow_add, Nat.add_sub_cancel' hge.le]
            rw [this]; field_simp [hs_inv_ne, hq'_ev_ne]
    have hr_int : IsIntegral O_inf (s₂ / s₁) := by
      refine (isIntegral_iff_valuation_le_one (k := L') (R := O_inf)).mpr fun P hP => ?_
      have hsinv_le : P.1 s_inv ≤ 1 := by
        have := hP (algebraMap (Polynomial L') O_inf Polynomial.X)
        simpa [show algebraMap O_inf E_L (algebraMap (Polynomial L') O_inf Polynomial.X) = s_inv from by
          change (φ_inf (algebraMap (Polynomial L') O_inf Polynomial.X)).val = s_inv
          rw [IsLocalization.lift_eq]; exact Polynomial.aeval_X s_inv] using this
      by_cases hlt : P.1 s_inv < 1
      · have hs1_gt : 1 < P.1 s₁ := by
          rw [show s_inv = s₁⁻¹ from rfl, map_inv₀] at hlt
          exact inv_lt_one_iff₀.mp hlt |>.resolve_left (not_le.mpr (zero_lt_iff.mpr ((map_ne_zero P.1).mpr hs1_ne)))
        exact hs2_rat_inf P hs1_gt
      · have hs1_eq : P.1 s₁ = 1 := by
          have h1 : P.1 s_inv = 1 := le_antisymm hsinv_le (not_lt.mp hlt)
          rw [show s_inv = s₁⁻¹ from rfl, map_inv₀] at h1
          exact inv_eq_one.mp h1
        rw [map_div₀, hs1_eq, div_one]; exact hs2_int_fin P hs1_eq.le
    let m_rat : Polynomial L'⟮s₁⟯ :=
      Polynomial.X ^ n + ∑ i ∈ Finset.range n,
        Polynomial.C (m_L.coeff i * ⟨s₁, IntermediateField.mem_adjoin_simple_self L' s₁⟩⁻¹ ^ (n - i)) * Polynomial.X ^ i
    have hm_rat_mon : m_rat.Monic := by
      refine Polynomial.monic_X_pow_add ?_
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i hi => ?_
      exact (Polynomial.degree_C_mul_X_pow_le i _).trans_lt (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))
    have hm_rat_ev : Polynomial.aeval (s₂ / s₁) m_rat = 0 := by
      have hm0 : Polynomial.aeval s₂ m_L = 0 := minpoly.aeval L'⟮s₁⟯ s₂
      rw [Polynomial.aeval_eq_sum_range, hmL_deg, Finset.sum_range_succ,
        show m_L.coeff n = 1 by rw [← hmL_deg, ← Polynomial.leadingCoeff, hmL_mon.leadingCoeff],
        one_smul] at hm0
      rw [show m_rat = _ from rfl, map_add, map_pow, Polynomial.aeval_X, map_sum]
      have : (s₂ / s₁) ^ n + ∑ i ∈ Finset.range n,
          ((m_L.coeff i).val * s₁⁻¹ ^ (n - i)) * (s₂ / s₁) ^ i =
          (s₂ ^ n + ∑ i ∈ Finset.range n, (m_L.coeff i).val * s₂ ^ i) / s₁ ^ n := by
        rw [div_pow, add_div, Finset.sum_div]; congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hle : i ≤ n := (Finset.mem_range.mp hi).le
        rw [div_pow, inv_pow]; field_simp [hs1_ne]
        rw [show s₁ ^ n = s₁ ^ i * s₁ ^ (n - i) by rw [← pow_add, Nat.add_sub_cancel' hle]]; ring
      have hm0' : s₂ ^ n + ∑ i ∈ Finset.range n, (m_L.coeff i).val * s₂ ^ i = 0 := by
        rw [add_comm]; simpa [Algebra.smul_def] using hm0
      simpa [Polynomial.aeval_C, Polynomial.aeval_X, Algebra.smul_def, hmL_deg] using
        this.trans (by rw [hm0', zero_div])
    have hm_rat_eq : m_rat = minpoly L'⟮s₁⟯ (s₂ / s₁) := by
      have hdvd := minpoly.dvd L'⟮s₁⟯ (s₂ / s₁) hm_rat_ev
      have hdeg_le : (minpoly L'⟮s₁⟯ (s₂ / s₁)).natDegree = n := by
        have htop : IntermediateField.adjoin L'⟮s₁⟯ ({s₂ / s₁} : Set E_L) = ⊤ := by
          rw [← htop_s2]
          apply le_antisymm
          · apply adjoin_le_iff.mpr; intro z hz; rw [Set.mem_singleton_iff.mp hz]
            exact (IntermediateField.adjoin L'⟮s₁⟯ {s₂}).div_mem
              (IntermediateField.subset_adjoin L'⟮s₁⟯ {s₂} (Set.mem_singleton s₂))
              (IntermediateField.algebraMap_mem (IntermediateField.adjoin L'⟮s₁⟯ {s₂})
                (⟨s₁, IntermediateField.mem_adjoin_simple_self L' s₁⟩ : L'⟮s₁⟯))
          · apply adjoin_le_iff.mpr; intro z hz; rw [Set.mem_singleton_iff.mp hz]
            exact (show s₂ / s₁ * s₁ ∈ IntermediateField.adjoin L'⟮s₁⟯ {s₂ / s₁} from
              (IntermediateField.adjoin L'⟮s₁⟯ {s₂ / s₁}).mul_mem
                (IntermediateField.subset_adjoin L'⟮s₁⟯ {s₂ / s₁} (Set.mem_singleton (s₂ / s₁)))
                (IntermediateField.algebraMap_mem (IntermediateField.adjoin L'⟮s₁⟯ {s₂ / s₁})
                  (⟨s₁, IntermediateField.mem_adjoin_simple_self L' s₁⟩ : L'⟮s₁⟯))) |> fun hm => by
                rwa [div_mul_cancel₀ _ hs1_ne] at hm
        have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := L'⟮s₁⟯) (s₂ / s₁))
        rw [htop, IntermediateField.finrank_top'] at h1; exact h1.symm.trans hfinL
      have hm_rat_deg : m_rat.natDegree = n := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
        rw [Polynomial.natDegree_X_pow]
        refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
        refine (Finset.sup_lt_iff hn_pos).mpr fun i hi => ?_
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt (Finset.mem_range.mp hi)
      refine Polynomial.eq_of_monic_of_associated hm_rat_mon (minpoly.monic (Algebra.IsIntegral.isIntegral _)) ?_
      refine associated_of_dvd_dvd ?_ hdvd
      obtain ⟨q, hq⟩ := hdvd
      have hq0 : q ≠ 0 := fun h0 => hm_rat_mon.ne_zero (by rw [hq, h0, mul_zero])
      have hqd : q.natDegree = 0 := by
        have := congrArg Polynomial.natDegree hq
        rw [hm_rat_deg, Polynomial.natDegree_mul (minpoly.monic (Algebra.IsIntegral.isIntegral _)).ne_zero hq0,
          hdeg_le] at this; omega
      have hqu : IsUnit q := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hqd]
        exact (isUnit_iff_ne_zero.mpr (fun h0 => hq0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hqd, h0, map_zero]))).map _
      exact ⟨(↑hqu.unit⁻¹ : Polynomial L'⟮s₁⟯), by
        rw [hq, mul_assoc]
        have hu2 : q * (↑hqu.unit⁻¹ : Polynomial L'⟮s₁⟯) = 1 := by
          convert Units.mul_inv hqu.unit
          exact hqu.unit_spec.symm
        rw [hu2, mul_one]⟩
    have hcoeff_O : m_rat.coeff k ∈ Set.range (algebraMap O_inf L'⟮s₁⟯) := by
      have hmin := minpoly.isIntegrallyClosed_eq_field_fractions L'⟮s₁⟯ E_L hr_int
      have := congrArg (fun p : Polynomial L'⟮s₁⟯ => p.coeff k) hmin
      rw [Polynomial.coeff_map] at this
      exact ⟨(minpoly O_inf (s₂ / s₁)).coeff k, this.symm.trans (congrArg (fun p => p.coeff k) hm_rat_eq.symm)⟩
    obtain ⟨cO, hcO⟩ := hcoeff_O
    have hc_eq : (m_rat.coeff k).val = (m_L.coeff k).val / s₁ ^ (n - k) := by
      have hklt : k < n := not_le.mp hk
      dsimp only [m_rat]; rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right (by omega),
        zero_add, ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply]
      rw [Finset.sum_eq_single k
          (fun i _ hne => by rw [Polynomial.coeff_C_mul_X_pow, if_neg hne.symm])
          (fun hn => (hn (Finset.mem_range.mpr hklt)).elim),
        Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
      change (m_L.coeff k).val * s₁⁻¹ ^ (n - k) = _
      rw [inv_pow, div_eq_mul_inv]
    intro P hP
    rw [← hc_eq, ← hcO]
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective I0.primeCompl cO
    change P.1 (φ_inf (IsLocalization.mk' O_inf r s)).val ≤ 1
    have hsinv_lt : P.1 s_inv < 1 := by
      rw [show s_inv = s₁⁻¹ from rfl, map_inv₀]
      exact inv_lt_one_iff₀.mpr (Or.inr hP)
    have hs_eq1 : P.1 (Polynomial.aeval s_inv s.val) = 1 := by
      have hs0 : s.val.coeff 0 ≠ 0 := fun h0 => s.property (Ideal.mem_span_singleton.mpr (Polynomial.X_dvd_iff.mpr h0))
      rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ']
      have hsum_lt : P.1 (∑ i ∈ Finset.range s.val.natDegree, s.val.coeff (i + 1) • s_inv ^ (i + 1)) < 1 :=
        P.1.map_sum_lt one_ne_zero fun i _ => by
          rw [Algebra.smul_def, map_mul, map_pow]
          calc P.1 (algebraMap L' E_L (s.val.coeff (i + 1))) * P.1 s_inv ^ (i + 1)
              ≤ 1 * P.1 s_inv ^ (i + 1) := mul_le_mul' (P.algebraMap_mem_ring _) le_rfl
            _ = P.1 s_inv ^ (i + 1) := one_mul _
            _ < 1 := pow_lt_one₀ (WithZero.zero_le _) hsinv_lt (Nat.succ_ne_zero i)
      have h0_val : P.1 (s.val.coeff 0 • s_inv ^ 0) = 1 := by
        simp [Algebra.smul_def, P.2.2 _ hs0]
      rw [P.1.map_add_eq_of_lt_right (by rwa [h0_val]), h0_val]
    have hfrac_val : (φ_inf (IsLocalization.mk' O_inf r s)).val =
        Polynomial.aeval s_inv r / Polynomial.aeval s_inv s.val := by
      have hs_ne : Polynomial.aeval s_inv s.val ≠ 0 := fun h0 => by simp [h0] at hs_eq1
      have hm := congrArg φ_inf (IsLocalization.mk'_spec' O_inf r s)
      rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at hm
      refine eq_div_of_mul_eq hs_ne ?_
      have h := congrArg Subtype.val hm
      change Polynomial.aeval s_inv s.val * (φ_inf (IsLocalization.mk' O_inf r s)).val =
        Polynomial.aeval s_inv r at h
      rw [mul_comm] at h; exact h
    rw [hfrac_val, map_div₀, hs_eq1, div_one]
    exact P.valuation_aeval_le_one hsinv_lt.le r
  exact mem_polynomial_and_deg_of_valuation_le hs1_tr (m_L.coeff k).property hcoeff_fin hcoeff_inf

private lemma poly_sum_deg_le {A : Type} [CommSemiring A] (s : Finset ℕ) (c : ℕ → A) {m : ℕ}
    (h : ∀ d ∈ s, d ≤ m) :
    (∑ d ∈ s, Polynomial.C (c d) * Polynomial.X ^ d).natDegree ≤ m := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (ih fun d hd => h d (Finset.mem_insert_of_mem hd)))
    rw [Polynomial.C_mul_X_pow_eq_monomial]
    exact (Polynomial.natDegree_monomial_le (c a)).trans (h a (Finset.mem_insert_self a s))

private lemma poly_sum_deg_lt {A : Type} [CommSemiring A] (s : Finset ℕ) (c : ℕ → A) {m : ℕ}
    (hm : 0 < m) (h : ∀ d ∈ s, d < m) :
    (∑ d ∈ s, Polynomial.C (c d) * Polynomial.X ^ d).natDegree < m := by
  induction s using Finset.induction_on with
  | empty => simpa using hm
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ (ih fun d hd => h d (Finset.mem_insert_of_mem hd)))
    rw [Polynomial.C_mul_X_pow_eq_monomial]
    exact lt_of_le_of_lt (Polynomial.natDegree_monomial_le (c a)) (h a (Finset.mem_insert_self a s))

private lemma eval_mem_adjoin_simple {L' E_L : Type} [Field L'] [Field E_L] [Algebra L' E_L]
    (s₁ : E_L) (p : Polynomial L') : Polynomial.aeval s₁ p ∈ L'⟮s₁⟯ := by
  induction p using Polynomial.induction_on' with
  | add r1 r2 h1 h2 => simp only [map_add]; exact L'⟮s₁⟯.add_mem h1 h2
  | monomial d c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    exact L'⟮s₁⟯.mul_mem (IntermediateField.algebraMap_mem _ _)
      (pow_mem (IntermediateField.mem_adjoin_simple_self L' s₁) d)

private def evalPolySub {L' E_L : Type} [Field L'] [Field E_L] [Algebra L' E_L]
    (s₁ : E_L) (p : Polynomial L') : L'⟮s₁⟯ :=
  ⟨Polynomial.aeval s₁ p, eval_mem_adjoin_simple s₁ p⟩

private lemma evalPolySub_one {L' E_L : Type} [Field L'] [Field E_L] [Algebra L' E_L] (s₁ : E_L) :
    evalPolySub (L' := L') s₁ 1 = 1 := by
  apply Subtype.ext
  change Polynomial.aeval s₁ (1 : Polynomial L') = 1
  exact map_one (Polynomial.aeval (R := L') s₁)

private lemma descend_generic_poly {F F₀ L' E_L : Type} {n : ℕ} (hn_pos : 0 < n)
    [Field F] [Algebra ℚ F]
    [Algebra (MvPolynomial (Fin (2 * n)) ℚ) F]
    [IsFractionRing (MvPolynomial (Fin (2 * n)) ℚ) F]
    [Field F₀] [Algebra ℚ F₀]
    [Field L'] [Algebra ℚ L'] [Algebra F L'] [IsScalarTower ℚ F L']
    [Field E_L] [Algebra L' E_L] [Algebra ℚ E_L] [IsScalarTower ℚ L' E_L]
    [Algebra F₀ E_L] [IsScalarTower ℚ F₀ E_L]
    [IsFunctionField L' E_L]
    (g : Fin n → F₀) (gL : Fin n → E_L)
    (a b : Fin n → L')
    (ha_eq : ∀ i : Fin n, a i = algebraMap F L' (algebraMap (MvPolynomial (Fin (2 * n)) ℚ) F (X ⟨i.val, by omega⟩)))
    (hb_eq : ∀ i : Fin n, b i = algebraMap F L' (algebraMap (MvPolynomial (Fin (2 * n)) ℚ) F (X ⟨n + i.val, by omega⟩)))
    (hgL_eq : ∀ i : Fin n, gL i = algebraMap F₀ E_L (g i))
    {s₁ s₂ : E_L}
    (hs1_def : s₁ = ∑ i : Fin n, algebraMap L' E_L (a i) * gL i)
    (hs2_def : s₂ = ∑ i : Fin n, algebraMap L' E_L (b i) * gL i)
    (hs1_tr : Transcendental L' s₁)
    (hμ_inj : Function.Injective (AlgHom.liftEquiv ℚ L' F₀ E_L (IsScalarTower.toAlgHom ℚ F₀ E_L)))
    (pL : ℕ → Polynomial L')
    (hpL_ev : ∀ k : ℕ, Polynomial.aeval s₁ (pL k) = ((minpoly L'⟮s₁⟯ s₂).coeff k).val)
    (hpL_deg : ∀ k : ℕ, (pL k).natDegree ≤ n - k)
    (hmL_deg : (minpoly L'⟮s₁⟯ s₂).natDegree = n)
    (hmL_mon : (minpoly L'⟮s₁⟯ s₂).Monic)
    (hmL_irr : Irreducible (minpoly L'⟮s₁⟯ s₂)) :
    let R := MvPolynomial (Fin (2 * n)) ℚ
    ∃ (g_R : MvPolynomial (Fin 2) R) (d₀ : R),
      d₀ ≠ 0 ∧
      (∀ s ∈ g_R.support, s 0 + s 1 ≤ n) ∧
      g_R.coeff (Finsupp.single (1 : Fin 2) n) = d₀ ∧
      Irreducible (MvPolynomial.map ((algebraMap F L').comp (algebraMap R F)) g_R) ∧
      (∀ x : Fin (2 * n) → ℚ,
        let s₁x : F₀ := ∑ i : Fin n, algebraMap ℚ F₀ (x ⟨i.val, by omega⟩) * g i
        let s₂x : F₀ := ∑ i : Fin n, algebraMap ℚ F₀ (x ⟨n + i.val, by omega⟩) * g i
        aeval ![s₁x, s₂x] (MvPolynomial.map (MvPolynomial.eval x) g_R) = 0) ∧
      aeval ![s₁, s₂] (MvPolynomial.map ((algebraMap F L').comp (algebraMap R F)) g_R) = 0 ∧
      (MvPolynomial.map ((algebraMap F L').comp (algebraMap R F)) g_R).coeff (Finsupp.single (1 : Fin 2) n) ≠ 0 := by
  classical
  let R := MvPolynomial (Fin (2 * n)) ℚ
  let m_L : Polynomial L'⟮s₁⟯ := minpoly L'⟮s₁⟯ s₂
  let μ : TensorProduct ℚ L' F₀ →ₐ[ℚ] E_L :=
    (AlgHom.liftEquiv ℚ L' F₀ E_L (IsScalarTower.toAlgHom ℚ F₀ E_L)).restrictScalars ℚ
  have hμ_tmul (c : L') (u : F₀) : μ (c ⊗ₜ[ℚ] u) = algebraMap L' E_L c * algebraMap F₀ E_L u := by
    simp [μ, Algebra.smul_def]
  -- Build an F-linear retraction retrF : L' →ₗ[F] F with retrF 1 = 1!
  have hretrF_ex : ∃ retrF : L' →ₗ[F] F, retrF 1 = 1 := by
    let P1 : Submodule F L' := Submodule.span F {(1 : L')}
    let f1 : P1 →ₗ[F] F :=
      { toFun := fun x => Classical.choose (Submodule.mem_span_singleton.mp x.property)
        map_add' := fun x y => by
          have hx := Classical.choose_spec (Submodule.mem_span_singleton.mp x.property)
          have hy := Classical.choose_spec (Submodule.mem_span_singleton.mp y.property)
          have hxy := Classical.choose_spec (Submodule.mem_span_singleton.mp (P1.add_mem x.property y.property))
          apply (algebraMap F L').injective
          have h1 : Classical.choose (Submodule.mem_span_singleton.mp (x + y).property) • (1 : L') =
              (Classical.choose (Submodule.mem_span_singleton.mp x.property) +
               Classical.choose (Submodule.mem_span_singleton.mp y.property)) • (1 : L') := by
            rw [hxy, add_smul, hx, hy]
          simpa [Algebra.smul_def] using h1
        map_smul' := fun c x => by
          have hx := Classical.choose_spec (Submodule.mem_span_singleton.mp x.property)
          have hcx := Classical.choose_spec (Submodule.mem_span_singleton.mp (P1.smul_mem c x.property))
          apply (algebraMap F L').injective
          have h1 : Classical.choose (Submodule.mem_span_singleton.mp (c • x).property) • (1 : L') =
              (c * Classical.choose (Submodule.mem_span_singleton.mp x.property)) • (1 : L') := by
            rw [hcx, mul_smul, hx]
          simpa [Algebra.smul_def] using h1 }
    obtain ⟨g1, hg1⟩ := LinearMap.exists_extend f1
    refine ⟨g1, ?_⟩
    have h1 : g1 1 = f1 ⟨1, Submodule.subset_span (Set.mem_singleton 1)⟩ :=
      congrArg (fun h : P1 →ₗ[F] F => h ⟨1, Submodule.subset_span (Set.mem_singleton 1)⟩) hg1
    rw [h1]
    have hx := Classical.choose_spec (Submodule.mem_span_singleton.mp (Submodule.subset_span (R := F) (Set.mem_singleton (1 : L'))))
    apply (algebraMap F L').injective
    rw [Algebra.smul_def, mul_one] at hx
    exact hx.trans (map_one (algebraMap F L')).symm
  obtain ⟨retrF, hretrF_one⟩ := hretrF_ex
  let s₁R : TensorProduct ℚ R F₀ := ∑ i : Fin n, X ⟨i.val, by omega⟩ ⊗ₜ[ℚ] g i
  let s₂R : TensorProduct ℚ R F₀ := ∑ i : Fin n, X ⟨n + i.val, by omega⟩ ⊗ₜ[ℚ] g i
  let incRF : TensorProduct ℚ R F₀ →ₐ[ℚ] TensorProduct ℚ F F₀ :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom ℚ R F) (AlgHom.id ℚ F₀)
  let incFL : TensorProduct ℚ F F₀ →ₐ[ℚ] TensorProduct ℚ L' F₀ :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom ℚ F L') (AlgHom.id ℚ F₀)
  let s₁F : TensorProduct ℚ F F₀ := incRF s₁R
  let s₂F : TensorProduct ℚ F F₀ := incRF s₂R
  have hμ_s1 : μ (incFL s₁F) = s₁ := by
    rw [hs1_def]; dsimp only [s₁F, s₁R]; rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change μ (algebraMap F L' (algebraMap R F (X ⟨i.val, by omega⟩)) ⊗ₜ[ℚ] g i) = _
    rw [hμ_tmul, ← ha_eq i, ← hgL_eq i]
  have hμ_s2 : μ (incFL s₂F) = s₂ := by
    rw [hs2_def]; dsimp only [s₂F, s₂R]; rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change μ (algebraMap F L' (algebraMap R F (X ⟨n + i.val, by omega⟩)) ⊗ₜ[ℚ] g i) = _
    rw [hμ_tmul, ← hb_eq i, ← hgL_eq i]
  let retr : TensorProduct ℚ L' F₀ →ₗ[ℚ] TensorProduct ℚ F F₀ :=
    (retrF.restrictScalars ℚ).rTensor F₀
  have hretr_tmul (c : L') (u : F₀) : retr (c ⊗ₜ[ℚ] u) = retrF c ⊗ₜ[ℚ] u := rfl
  have hretr_mul (c : L') (z : TensorProduct ℚ F F₀) :
      retr ((c ⊗ₜ[ℚ] (1 : F₀)) * incFL z) = (retrF c ⊗ₜ[ℚ] (1 : F₀)) * z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul f u =>
      rw [show incFL (f ⊗ₜ[ℚ] u) = (algebraMap F L' f) ⊗ₜ[ℚ] u from rfl,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, hretr_tmul]
      congr 1
      have : c * algebraMap F L' f = f • c := by rw [Algebra.smul_def, mul_comm]
      rw [this, map_smul, smul_eq_mul, mul_comm]
    | add x y hx hy => rw [map_add, mul_add, map_add, hx, hy, mul_add]
  let pF (k : ℕ) : Polynomial F :=
    ∑ d ∈ (pL k).support, Polynomial.C (retrF ((pL k).coeff d)) * Polynomial.X ^ d
  have hpF_deg (k : ℕ) : (pF k).natDegree ≤ n - k :=
    poly_sum_deg_le (pL k).support (fun d => retrF ((pL k).coeff d))
      fun d hd => (Polynomial.le_natDegree_of_mem_supp d hd).trans (hpL_deg k)
  have hpLn : pL n = 1 := by
    have h0 : Polynomial.aeval s₁ (pL n - 1) = 0 := by
      rw [map_sub, hpL_ev n, show m_L.coeff n = m_L.coeff m_L.natDegree by rw [hmL_deg],
        ← Polynomial.leadingCoeff, hmL_mon.leadingCoeff]; simp
    exact sub_eq_zero.mp (transcendental_iff_injective.mp hs1_tr (by simpa using h0))
  have hpF_n : pF n = 1 := by
    dsimp only [pF]
    have hsupp1 : (1 : Polynomial L').support = {0} := by
      ext d; simp [Polynomial.mem_support_iff, Polynomial.coeff_one]
    rw [hpLn, hsupp1, Finset.sum_singleton, Polynomial.coeff_one_zero,
      hretrF_one, map_one, pow_zero, mul_one]
  have hμ_aeval_L' (p : Polynomial L') :
      μ (Polynomial.aeval (incFL s₁F) p) = Polynomial.aeval s₁ p := by
    induction p using Polynomial.induction_on' with
    | add r1 r2 h1 h2 => simp only [map_add]; rw [h1, h2]
    | monomial d c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
        Polynomial.aeval_X, hμ_s1, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      congr 1; rw [Polynomial.aeval_C]
      change μ (c ⊗ₜ[ℚ] (1 : F₀)) = algebraMap L' E_L c
      rw [hμ_tmul, map_one, mul_one]
  have hrel_L' : ∑ k ∈ Finset.range (n + 1),
      Polynomial.aeval (incFL s₁F) (pL k) * (incFL s₂F) ^ k = 0 := by
    apply hμ_inj; rw [map_zero, map_sum]
    change ∑ k ∈ Finset.range (n + 1), μ (Polynomial.aeval (incFL s₁F) (pL k) * (incFL s₂F) ^ k) = 0
    have h1 : ∀ k ∈ Finset.range (n + 1),
        μ (Polynomial.aeval (incFL s₁F) (pL k) * (incFL s₂F) ^ k) = (m_L.coeff k).val * s₂ ^ k := by
      intro k _
      rw [map_mul, map_pow, hμ_s2, hμ_aeval_L', hpL_ev k]
    rw [Finset.sum_congr rfl h1]
    have hm0 : Polynomial.aeval s₂ m_L = 0 := minpoly.aeval L'⟮s₁⟯ s₂
    rw [Polynomial.aeval_eq_sum_range, hmL_deg] at hm0
    simpa [Algebra.smul_def] using hm0
  have hrel_F : ∑ k ∈ Finset.range (n + 1),
      Polynomial.aeval s₁F (pF k) * s₂F ^ k = 0 := by
    have h0 := congrArg retr hrel_L'
    rw [map_zero, map_sum] at h0
    rw [← h0]; refine Finset.sum_congr rfl fun k _ => ?_
    have hsum_F : Polynomial.aeval s₁F (pF k) =
        ∑ d ∈ Finset.range (n - k + 1), (retrF ((pL k).coeff d) ⊗ₜ[ℚ] (1 : F₀)) * s₁F ^ d := by
      have hpF_eq : pF k = ∑ d ∈ Finset.range (n - k + 1), Polynomial.C (retrF ((pL k).coeff d)) * Polynomial.X ^ d := by
        dsimp only [pF]
        refine Finset.sum_subset (fun d hd => Finset.mem_range.mpr (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp d hd).trans (hpL_deg k))))
          fun d _ hnd => by
            have : (pL k).coeff d = 0 := by simpa [Polynomial.mem_support_iff] using hnd
            simp [this]
      rw [hpF_eq, map_sum]; refine Finset.sum_congr rfl fun d _ => ?_
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]; rfl
    rw [hsum_F, Finset.sum_mul]
    rw [Polynomial.aeval_eq_sum_range' (lt_of_le_of_lt (hpL_deg k) (Nat.lt_succ_self _)),
      Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have h1 : (((pL k).coeff d) • incFL s₁F ^ d) * incFL s₂F ^ k =
        (((pL k).coeff d) ⊗ₜ[ℚ] (1 : F₀)) * incFL (s₁F ^ d * s₂F ^ k) := by
      rw [Algebra.smul_def, map_mul, map_pow, map_pow, mul_assoc]; rfl
    rw [h1, hretr_mul, mul_assoc]
  have hpF_ev_eq : ∀ k : ℕ, (pF k).map (algebraMap F L') = pL k := by
    let q_poly : Polynomial L'⟮s₁⟯ := ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (evalPolySub s₁ ((pF k).map (algebraMap F L'))) * Polynomial.X ^ k
    have hq_split : q_poly = Polynomial.X ^ n + ∑ k ∈ Finset.range n,
        Polynomial.C (evalPolySub s₁ ((pF k).map (algebraMap F L'))) * Polynomial.X ^ k := by
      dsimp only [q_poly]
      rw [Finset.sum_range_succ, hpF_n, Polynomial.map_one, evalPolySub_one (L' := L'), map_one, one_mul, add_comm]
    have hq_mon : q_poly.Monic := by
      rw [hq_split]; refine Polynomial.monic_X_pow_add ?_
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      exact (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun k hk =>
        (Polynomial.degree_C_mul_X_pow_le k _).trans_lt (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hk))
    have hq_deg : q_poly.natDegree = n := by
      rw [hq_split, Polynomial.natDegree_add_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
      rw [Polynomial.natDegree_X_pow]
      exact poly_sum_deg_lt (Finset.range n) (fun k => evalPolySub s₁ ((pF k).map (algebraMap F L')))
        hn_pos fun k hk => Finset.mem_range.mp hk
    have hq_ev : Polynomial.aeval s₂ q_poly = 0 := by
      have hv := congrArg (fun z => μ (incFL z)) hrel_F
      rw [map_zero, map_zero, map_sum, map_sum] at hv
      rw [← hv]; dsimp only [q_poly]; rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, map_mul, map_pow, map_mul, map_pow, hμ_s2]
      congr 1
      change Polynomial.aeval s₁ ((pF k).map (algebraMap F L')) = μ (incFL (Polynomial.aeval s₁F (pF k)))
      induction pF k using Polynomial.induction_on' with
      | add r1 r2 h1 h2 => simp only [Polynomial.map_add, map_add]; rw [h1, h2]
      | monomial d c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
          Polynomial.map_X, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
          map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, map_mul, map_pow, map_mul, map_pow, hμ_s1]
        congr 1
        change algebraMap L' E_L (algebraMap F L' c) = μ (algebraMap F L' c ⊗ₜ[ℚ] (1 : F₀))
        rw [hμ_tmul, map_one, mul_one]
    have hq_eq : q_poly = m_L := by
      obtain ⟨r, hr⟩ := minpoly.dvd L'⟮s₁⟯ s₂ hq_ev
      have hr0 : r ≠ 0 := fun h0 => hq_mon.ne_zero (by rw [hr, h0, mul_zero])
      have hrd : r.natDegree = 0 := by
        have := congrArg Polynomial.natDegree hr
        rw [hq_deg, Polynomial.natDegree_mul hmL_mon.ne_zero hr0, hmL_deg] at this; omega
      have hrl : r = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hrd]
        have hl := congrArg Polynomial.leadingCoeff hr
        rw [hq_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hmL_mon.leadingCoeff, one_mul,
          Polynomial.eq_C_of_natDegree_eq_zero hrd, Polynomial.leadingCoeff_C] at hl
        rw [← hl, map_one]
      rw [hr, hrl, mul_one]
    intro k
    by_cases hk : k ≤ n
    · have hc := congrArg (fun p : Polynomial L'⟮s₁⟯ => (p.coeff k).val) hq_eq
      dsimp only [q_poly] at hc
      change (Polynomial.lcoeff L'⟮s₁⟯ k (∑ j ∈ Finset.range (n + 1), _)).val = (m_L.coeff k).val at hc
      rw [map_sum] at hc; simp only [Polynomial.lcoeff_apply] at hc
      rw [Finset.sum_eq_single k
        (fun j _ hne => by simp [Polynomial.coeff_C_mul_X_pow, hne.symm])
        (fun hn => (hn (Finset.mem_range.mpr (by omega))).elim),
        Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl, ← hpL_ev k] at hc
      exact transcendental_iff_injective.mp hs1_tr hc
    · have h2 : pL k = 0 := by
        have h0 : Polynomial.aeval s₁ (pL k) = 0 := by
          rw [hpL_ev k, m_L.coeff_eq_zero_of_natDegree_lt (by rw [hmL_deg]; omega)]; simp
        exact transcendental_iff_injective.mp hs1_tr (by simpa using h0)
      have h1' : pF k = 0 := by simp [pF, h2]
      rw [h1', h2, Polynomial.map_zero]
  -- Clear denominators in R = ℚ[a, b]
  have hden_F : ∀ c : F, ∃ (r d : R), d ≠ 0 ∧ c = algebraMap R F r / algebraMap R F d := fun c => by
    obtain ⟨r, d, hd, hrd⟩ := IsFractionRing.div_surjective (A := R) c
    exact ⟨r, d, nonZeroDivisors.ne_zero hd, hrd.symm⟩
  choose r_cd d_cd hd_cd hrd_cd using fun kd : Fin (n + 1) × Fin (n + 1) => hden_F ((pF kd.1.val).coeff kd.2.val)
  let d₀ : R := ∏ kd : Fin (n + 1) × Fin (n + 1), d_cd kd
  have hd₀_ne : d₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun kd _ => hd_cd kd
  let cR (k d : ℕ) : R :=
    if h : k ≤ n ∧ d ≤ n then
      let kd : Fin (n + 1) × Fin (n + 1) := (⟨k, by omega⟩, ⟨d, by omega⟩)
      r_cd kd * ∏ j ∈ Finset.univ.erase kd, d_cd j
    else 0
  have hcR_eq (k d : ℕ) (hk : k ≤ n) (hd : d ≤ n) :
      algebraMap R F (cR k d) = algebraMap R F d₀ * (pF k).coeff d := by
    let kd : Fin (n + 1) × Fin (n + 1) := (⟨k, by omega⟩, ⟨d, by omega⟩)
    simp only [cR, dif_pos (And.intro hk hd), map_mul]
    have hsplit : d₀ = d_cd kd * ∏ j ∈ Finset.univ.erase kd, d_cd j :=
      (Finset.mul_prod_erase Finset.univ d_cd (Finset.mem_univ kd)).symm
    have hdn : algebraMap R F (d_cd kd) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr (hd_cd kd)
    have hcd : (pF k).coeff d = algebraMap R F (r_cd kd) / algebraMap R F (d_cd kd) := hrd_cd kd
    calc algebraMap R F (r_cd kd) * algebraMap R F (∏ j ∈ Finset.univ.erase kd, d_cd j)
        = (algebraMap R F (d_cd kd) * (algebraMap R F (r_cd kd) / algebraMap R F (d_cd kd))) *
            algebraMap R F (∏ j ∈ Finset.univ.erase kd, d_cd j) := by rw [mul_div_cancel₀ _ hdn]
      _ = (algebraMap R F (d_cd kd) * algebraMap R F (∏ j ∈ Finset.univ.erase kd, d_cd j)) *
            (algebraMap R F (r_cd kd) / algebraMap R F (d_cd kd)) := by ring
      _ = algebraMap R F d₀ * (pF k).coeff d := by rw [← map_mul, ← hsplit, ← hcd]
  let g_R : MvPolynomial (Fin 2) R :=
    ∑ k ∈ Finset.range (n + 1), ∑ d ∈ Finset.range (n - k + 1),
      C (cR k d) * X 0 ^ d * X 1 ^ k
  have hg_tot : ∀ s ∈ g_R.support, s 0 + s 1 ≤ n := fun s hs => by
    have hne := MvPolynomial.mem_support_iff.mp hs
    by_contra hgt; apply hne
    dsimp only [g_R]; rw [MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [MvPolynomial.coeff_sum]; refine Finset.sum_eq_zero fun d hd => ?_
    have hmon : C (cR k d) * X (0 : Fin 2) ^ d * X 1 ^ k =
        monomial (Finsupp.single (0 : Fin 2) d + Finsupp.single 1 k) (cR k d) := by
      rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, mul_one, monomial_mul, mul_one]
    rw [hmon, coeff_monomial, ite_eq_right]
    intro he; have := Finset.mem_range.mp hk; have := Finset.mem_range.mp hd
    have h0 := congrArg (fun f => f 0) he; have h1 := congrArg (fun f => f 1) he
    simp at h0 h1; omega
  have hg_lead : g_R.coeff (Finsupp.single (1 : Fin 2) n) = d₀ := by
    dsimp only [g_R]; rw [MvPolynomial.coeff_sum, Finset.sum_eq_single n
      (fun k hk hne => by
        rw [MvPolynomial.coeff_sum]; refine Finset.sum_eq_zero fun d _ => ?_
        have hmon : C (cR k d) * X (0 : Fin 2) ^ d * X 1 ^ k =
            monomial (Finsupp.single (0 : Fin 2) d + Finsupp.single 1 k) (cR k d) := by
          rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, mul_one, monomial_mul, mul_one]
        rw [hmon, coeff_monomial, ite_eq_right]
        intro he; have := congrArg (fun f => f 1) he; simp at this; exact hne this)
      (fun hn => (hn (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim)]
    simp only [Nat.sub_self, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
    rw [X_pow_eq_monomial, C_mul_monomial, mul_one, coeff_monomial, ite_eq_left rfl]
    apply IsFractionRing.injective R F
    rw [hcR_eq n 0 le_rfl (Nat.zero_le n), hpF_n, Polynomial.coeff_one_zero, mul_one]
  have hg_R_zero : aeval ![s₁R, s₂R]
      (MvPolynomial.map (Algebra.TensorProduct.includeLeft : R →ₐ[ℚ] TensorProduct ℚ R F₀).toRingHom g_R) = 0 := by
    apply Module.Flat.rTensor_preserves_injective_linearMap (IsScalarTower.toAlgHom ℚ R F).toLinearMap
      (IsFractionRing.injective R F)
    change incRF _ = 0
    have hmap_inc : incRF (aeval ![s₁R, s₂R]
        (MvPolynomial.map (Algebra.TensorProduct.includeLeft : R →ₐ[ℚ] TensorProduct ℚ R F₀).toRingHom g_R)) =
        aeval ![s₁F, s₂F] (MvPolynomial.map (Algebra.TensorProduct.includeLeft : F →ₐ[ℚ] TensorProduct ℚ F F₀).toRingHom
          (MvPolynomial.map (algebraMap R F) g_R)) := by
      dsimp only [g_R]; simp [map_sum, map_mul, map_pow, aeval_X, aeval_C, incRF, s₁F, s₂F,
        Algebra.TensorProduct.map_tmul]
    rw [hmap_inc]
    have hsum_eq : aeval ![s₁F, s₂F] (MvPolynomial.map (Algebra.TensorProduct.includeLeft : F →ₐ[ℚ] TensorProduct ℚ F F₀).toRingHom
        (MvPolynomial.map (algebraMap R F) g_R)) =
        (algebraMap R F d₀ ⊗ₜ[ℚ] (1 : F₀)) * ∑ k ∈ Finset.range (n + 1), Polynomial.aeval s₁F (pF k) * s₂F ^ k := by
      rw [Finset.mul_sum]; dsimp only [g_R]
      simp only [map_sum, map_mul, map_pow, map_C, map_X, aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← Finset.sum_mul, ← mul_assoc]; congr 1
      rw [Polynomial.aeval_eq_sum_range' (lt_of_le_of_lt (hpF_deg k) (Nat.lt_succ_self _)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_le : d ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      rw [hcR_eq k d hk_le (by omega), Algebra.algebraMap_self, RingHom.id_apply, Algebra.smul_def]
      change ((algebraMap R F d₀ * (pF k).coeff d) ⊗ₜ[ℚ] (1 : F₀)) * s₁F ^ d =
        (algebraMap R F d₀ ⊗ₜ[ℚ] (1 : F₀)) * (((pF k).coeff d ⊗ₜ[ℚ] (1 : F₀)) * s₁F ^ d)
      rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [hsum_eq, hrel_F, mul_zero]
  have hg_eval : ∀ x : Fin (2 * n) → ℚ,
      let s₁x : F₀ := ∑ i : Fin n, algebraMap ℚ F₀ (x ⟨i.val, by omega⟩) * g i
      let s₂x : F₀ := ∑ i : Fin n, algebraMap ℚ F₀ (x ⟨n + i.val, by omega⟩) * g i
      aeval ![s₁x, s₂x] (MvPolynomial.map (MvPolynomial.eval x) g_R) = 0 := by
    intro x s₁x s₂x
    let evX : TensorProduct ℚ R F₀ →ₐ[ℚ] F₀ :=
      Algebra.TensorProduct.lift (MvPolynomial.aeval (fun i => algebraMap ℚ F₀ (x i))) (AlgHom.id ℚ F₀)
        (fun _ _ => mul_comm _ _)
    have hev_s1 : evX s₁R = s₁x := by
      dsimp only [s₁R, s₁x]; rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      change MvPolynomial.aeval (fun j => algebraMap ℚ F₀ (x j)) (X ⟨i.val, by omega⟩) * (AlgHom.id ℚ F₀) (g i) = _
      rw [MvPolynomial.aeval_X]; rfl
    have hev_s2 : evX s₂R = s₂x := by
      dsimp only [s₂R, s₂x]; rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      change MvPolynomial.aeval (fun j => algebraMap ℚ F₀ (x j)) (X ⟨n + i.val, by omega⟩) * (AlgHom.id ℚ F₀) (g i) = _
      rw [MvPolynomial.aeval_X]; rfl
    have hev_c : ∀ r : R,
        evX (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ) (A := R) (B := F₀) r) =
          algebraMap ℚ F₀ (MvPolynomial.eval x r) := fun r => by
      have hcomp : (MvPolynomial.aeval (fun i => algebraMap ℚ F₀ (x i)) : R →ₐ[ℚ] F₀) =
          (IsScalarTower.toAlgHom ℚ ℚ F₀).comp (MvPolynomial.aeval x : R →ₐ[ℚ] ℚ) :=
        MvPolynomial.algHom_ext fun i => by
          rw [MvPolynomial.aeval_X, AlgHom.comp_apply, MvPolynomial.aeval_X]; rfl
      change MvPolynomial.aeval (fun i => algebraMap ℚ F₀ (x i)) r * (1 : F₀) =
        algebraMap ℚ F₀ (MvPolynomial.aeval x r)
      rw [mul_one]; exact AlgHom.congr_fun hcomp r
    have h0 := congrArg evX hg_R_zero
    rw [map_zero] at h0; rw [← h0]
    dsimp only [g_R]
    simp only [map_sum, map_mul, map_pow, map_C, map_X, aeval_C, aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, hev_s1, hev_s2, Algebra.algebraMap_self, RingHom.id_apply]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun d _ => ?_
    change algebraMap ℚ F₀ (MvPolynomial.eval x (cR k d)) * s₁x ^ d * s₂x ^ k =
      evX (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ) (A := R) (B := F₀) (cR k d)) * s₁x ^ d * s₂x ^ k
    rw [hev_c (cR k d)]
  let φ_RL : R →+* L' := (algebraMap F L').comp (algebraMap R F)
  let g_L : MvPolynomial (Fin 2) L' := MvPolynomial.map φ_RL g_R
  have hd0L_ne : φ_RL d₀ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap F L').injective).mpr ((map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hd₀_ne)
  have hgL_lead : g_L.coeff (Finsupp.single (1 : Fin 2) n) ≠ 0 := by
    rw [MvPolynomial.coeff_map, hg_lead]; exact hd0L_ne
  let gL_poly : Polynomial (Polynomial L') :=
    ∑ k ∈ Finset.range (n + 1), Polynomial.C (pL k) * Polynomial.X ^ k
  have hgL_irr : Irreducible g_L := by
    let e_inv : Polynomial (Polynomial L') →+* MvPolynomial (Fin 2) L' :=
      Polynomial.eval₂RingHom (Polynomial.eval₂RingHom C (X 0)) (X 1)
    let e_fwd : MvPolynomial (Fin 2) L' →+* Polynomial (Polynomial L') :=
      MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C) ![Polynomial.C Polynomial.X, Polynomial.X]
    have hli : e_inv.comp e_fwd = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [e_inv, e_fwd]
      · intro i; fin_cases i <;> simp [e_inv, e_fwd]
    have hri : e_fwd.comp e_inv = RingHom.id _ := by
      apply Polynomial.ringHom_ext
      · have hC : (e_fwd.comp e_inv).comp Polynomial.C = Polynomial.C := by
          apply Polynomial.ringHom_ext
          · intro c; simp [e_inv, e_fwd]
          · simp [e_inv, e_fwd]
        intro a; exact RingHom.congr_fun hC a
      · simp [e_inv, e_fwd]
    let eMv : MvPolynomial (Fin 2) L' ≃+* Polynomial (Polynomial L') :=
      { toFun := e_fwd, invFun := e_inv,
        left_inv := fun p => RingHom.congr_fun hli p,
        right_inv := fun p => RingHom.congr_fun hri p,
        map_mul' := e_fwd.map_mul, map_add' := e_fwd.map_add }
    let g_mon : MvPolynomial (Fin 2) L' := C (φ_RL d₀)⁻¹ * g_L
    have hg_eq : g_L = C (φ_RL d₀) * g_mon := by
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hd0L_ne, map_one, one_mul]
    rw [hg_eq]
    have hCu : IsUnit (C (φ_RL d₀) : MvPolynomial (Fin 2) L') := (isUnit_iff_ne_zero.mpr hd0L_ne).map C
    have hassoc : Associated g_mon (C (φ_RL d₀) * g_mon) :=
      ⟨hCu.unit, by rw [mul_comm, hCu.unit_spec]⟩
    refine hassoc.irreducible_iff.mp ?_
    refine (MulEquiv.irreducible_iff eMv.toMulEquiv).mp ?_
    have heq_poly : eMv g_mon = gL_poly := by
      dsimp only [g_mon, g_L, g_R, gL_poly]
      change e_fwd _ = _
      simp only [map_mul, map_sum, map_pow, map_C, map_X, e_fwd, MvPolynomial.eval₂Hom_C,
        MvPolynomial.eval₂Hom_X', RingHom.coe_comp, Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← hpF_ev_eq k, Polynomial.as_sum_range' ((pF k).map (algebraMap F L')) (n - k + 1) (lt_of_le_of_lt (by
        rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F L').injective]; exact hpF_deg k) (Nat.lt_succ_self _))]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_le : d ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have hcoeff_eq : (φ_RL d₀)⁻¹ * φ_RL (cR k d) = algebraMap F L' ((pF k).coeff d) := by
        change (algebraMap F L' (algebraMap R F d₀))⁻¹ * algebraMap F L' (algebraMap R F (cR k d)) = _
        rw [hcR_eq k d hk_le (by omega), map_mul, ← mul_assoc,
          inv_mul_cancel₀ (show algebraMap F L' (algebraMap R F d₀) ≠ 0 from hd0L_ne), one_mul]
      rw [← mul_assoc, ← mul_assoc]; congr 1
      rw [← map_mul, ← map_mul, hcoeff_eq, ← Polynomial.coeff_map, ← map_pow, ← map_mul,
        ← Polynomial.C_mul_X_pow_eq_monomial]
    change Irreducible (eMv g_mon)
    rw [heq_poly]
    have hgL_mon : gL_poly.Monic := by
      rw [show gL_poly = Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (pL k) * Polynomial.X ^ k by
        dsimp only [gL_poly]; rw [Finset.sum_range_succ, hpLn, map_one, one_mul, add_comm]]
      refine Polynomial.monic_X_pow_add ((Polynomial.degree_sum_le _ _).trans_lt ?_)
      exact (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun k hk =>
        (Polynomial.degree_C_mul_X_pow_le k _).trans_lt (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hk))
    let ιL : Polynomial L' →ₐ[L'] L'⟮s₁⟯ :=
      { toFun := fun p => ⟨Polynomial.aeval s₁ p, by
          induction p using Polynomial.induction_on' with
          | add r1 r2 h1 h2 => simp only [map_add]; exact L'⟮s₁⟯.add_mem h1 h2
          | monomial d c =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
            exact L'⟮s₁⟯.mul_mem (IntermediateField.algebraMap_mem _ _)
              (pow_mem (IntermediateField.mem_adjoin_simple_self L' s₁) d)⟩
        map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _),
        map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ => Subtype.ext (map_add _ _ _),
        commutes' := fun c => Subtype.ext (Polynomial.aeval_C s₁ c) }
    letI : Algebra (Polynomial L') L'⟮s₁⟯ := ιL.toRingHom.toAlgebra
    haveI : FaithfulSMul (Polynomial L') L'⟮s₁⟯ :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr fun p q hpq =>
        transcendental_iff_injective.mp hs1_tr (congrArg Subtype.val hpq)
    haveI : IsFractionRing (Polynomial L') L'⟮s₁⟯ :=
      IsFractionRing.of_field (Polynomial L') L'⟮s₁⟯ fun w => by
        obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff L' w.val).mp w.property
        exact ⟨p, q, Subtype.ext hpq⟩
    have hmap_eq : gL_poly.map (algebraMap (Polynomial L') L'⟮s₁⟯) = m_L := by
      ext k; rw [Polynomial.coeff_map]
      by_cases hk : k ≤ n
      · dsimp only [gL_poly]
        change (algebraMap (Polynomial L') L'⟮s₁⟯ (Polynomial.lcoeff (Polynomial L') k
          (∑ j ∈ Finset.range (n + 1), Polynomial.C (pL j) * Polynomial.X ^ j))).val = (m_L.coeff k).val
        rw [map_sum]; simp only [Polynomial.lcoeff_apply]
        rw [Finset.sum_eq_single k
          (fun j _ hne => by simp [Polynomial.coeff_C_mul_X_pow, hne.symm])
          (fun hn => (hn (Finset.mem_range.mpr (by omega))).elim),
          Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
        exact hpL_ev k
      · dsimp only [gL_poly]
        change (algebraMap (Polynomial L') L'⟮s₁⟯ (Polynomial.lcoeff (Polynomial L') k
          (∑ j ∈ Finset.range (n + 1), Polynomial.C (pL j) * Polynomial.X ^ j))).val = (m_L.coeff k).val
        rw [map_sum]; simp only [Polynomial.lcoeff_apply]
        rw [Finset.sum_eq_zero fun j hj => by
          have := Finset.mem_range.mp hj
          rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)], map_zero, ZeroMemClass.coe_zero,
          m_L.coeff_eq_zero_of_natDegree_lt (by rw [hmL_deg]; omega)]
        rfl
    exact (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map (K := L'⟮s₁⟯) hgL_mon).mpr
      (hmap_eq ▸ hmL_irr)
  have hgL_ev : aeval ![s₁, s₂] g_L = 0 := by
    have h0 := congrArg (fun z => μ (incFL z)) hrel_F
    rw [map_zero, map_zero] at h0
    have heq : aeval ![s₁, s₂] g_L =
        algebraMap L' E_L (φ_RL d₀) *
          μ (incFL (∑ k ∈ Finset.range (n + 1), Polynomial.aeval s₁F (pF k) * s₂F ^ k)) := by
      dsimp only [g_L, g_R]; simp only [map_sum]; rw [Finset.mul_sum]
      simp only [map_sum, map_mul, map_pow, map_C, map_X, aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← Finset.sum_mul, hμ_s2, ← mul_assoc]; congr 1
      have hsub_eval : μ (incFL (Polynomial.aeval s₁F (pF k))) =
          ∑ d ∈ Finset.range (n - k + 1), algebraMap L' E_L (algebraMap F L' ((pF k).coeff d)) * s₁ ^ d := by
        rw [Polynomial.aeval_eq_sum_range' (lt_of_le_of_lt (hpF_deg k) (Nat.lt_succ_self _)), map_sum, map_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Algebra.smul_def, map_mul, map_mul, map_pow, map_pow, hμ_s1]; congr 1
        change μ (algebraMap F L' ((pF k).coeff d) ⊗ₜ[ℚ] (1 : F₀)) = algebraMap L' E_L (algebraMap F L' ((pF k).coeff d))
        rw [hμ_tmul, map_one, mul_one]
      rw [hsub_eval, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_le : d ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have hc_eq : φ_RL (cR k d) = φ_RL d₀ * algebraMap F L' ((pF k).coeff d) := by
        change algebraMap F L' (algebraMap R F (cR k d)) =
          algebraMap F L' (algebraMap R F d₀) * algebraMap F L' ((pF k).coeff d)
        rw [hcR_eq k d hk_le (by omega), map_mul]
      rw [hc_eq, map_mul, mul_assoc]
    rw [heq, h0, mul_zero]
  exact ⟨g_R, d₀, hd₀_ne, hg_tot, hg_lead, hgL_irr, hg_eval, hgL_ev, hgL_lead⟩

open Classical in
/-- Main generic polynomial construction over `R = ℚ[a, b]`: produces the constant extension `E_L`
over `L' = AlgebraicClosure (FractionRing K[a, b])` and the polynomial `g_R ∈ R[X₀, X₁]` with
leading `X₁^n` coefficient `d₀ ∈ R \ {0}`, total degree `≤ n`, absolute irreducibility over `L'`,
and universal vanishing on `(s₁(x), s₂(x))` for every `x ∈ ℚ^{2n}`. -/
lemma generic_poly_exists {l : Input} {B : List (ℚ × ℚ)} {e : Bool}
    (hl : one l) (hB_nd : B.Nodup) (hB_mem : ∀ u ∈ B, u ∈ Z l)
    (he0 : e = false → B = []) (he1 : e = true → ∀ u, ¬ bad l u)
    (hn4 : 4 ≤ (poly l).totalDegree + B.length)
    {F₀ : Type} [Field F₀] [Algebra ℚ F₀] [IsFunctionField ℚ F₀] [IsIntegrallyClosedIn ℚ F₀]
    {x₀ x₁ : F₀} (hm₀ : IsPlaneModel (polyQ l) x₀ x₁)
    {E_K : Type} [Field E_K] [Algebra K E_K] [Algebra F₀ E_K] [IsFunctionField K E_K]
    (hExtK : IsConstantExtension ℚ F₀ K E_K) (hgenK : genus K E_K = 1)
    (hmK : IsPlaneModel (polyK l) (algebraMap F₀ E_K x₀) (algebraMap F₀ E_K x₁))
    {S_B : Finset (Place K E_K)} {g : Fin ((poly l).totalDegree + B.length) → F₀}
    (hD_deg :
      let x₀K := algebraMap F₀ E_K x₀
      let x₁K := algebraMap F₀ E_K x₁
      let H_infK : Divisor K E_K :=
        ∑ᶠ P : Place K E_K, Finsupp.single P (max (0 : ℤ) (max (-P.ord x₀K) (-P.ord x₁K)))
      (H_infK + ∑ P ∈ S_B, Finsupp.single P 1).deg = ((poly l).totalDegree : ℤ) + (B.length : ℤ))
    (hD_span :
      let x₀K := algebraMap F₀ E_K x₀
      let x₁K := algebraMap F₀ E_K x₁
      let H_infK : Divisor K E_K :=
        ∑ᶠ P : Place K E_K, Finsupp.single P (max (0 : ℤ) (max (-P.ord x₀K) (-P.ord x₁K)))
      Submodule.span K (Set.range fun i => algebraMap F₀ E_K (g i)) =
        (H_infK + ∑ P ∈ S_B, Finsupp.single P 1).sections)
    (hg_li : LinearIndependent K (fun i => algebraMap F₀ E_K (g i)))
    (hg0 : g ⟨0, by omega⟩ = 1)
    (hSB_fin : ∀ Q ∈ S_B, Q.1 (algebraMap F₀ E_K x₀) ≤ 1 ∧ Q.1 (algebraMap F₀ E_K x₁) ≤ 1) :
    let n := (poly l).totalDegree + B.length
    let R := MvPolynomial (Fin (2 * n)) ℚ
    let R_K := MvPolynomial (Fin (2 * n)) K
    let F_K := FractionRing R_K
    let L' := AlgebraicClosure F_K
    ∃ (E_L : Type) (_ : Field E_L) (_ : Algebra L' E_L) (_ : Algebra E_K E_L)
      (_ : IsFunctionField L' E_L) (_ : IsConstantExtension K E_K L' E_L)
      (g_R : MvPolynomial (Fin 2) R) (d₀ : R),
      d₀ ≠ 0 ∧
      (∀ s ∈ g_R.support, s 0 + s 1 ≤ n) ∧
      g_R.coeff (Finsupp.single (1 : Fin 2) n) = d₀ ∧
      Irreducible (MvPolynomial.map (algebraMap R_K L')
        (MvPolynomial.map (MvPolynomial.map (algebraMap ℚ K)) g_R)) ∧
      (∀ x : Fin (2 * n) → ℚ,
        let s₁ : F₀ := ∑ i : Fin n, algebraMap ℚ F₀ (x ⟨i.val, by omega⟩) * g i
        let s₂ : F₀ := ∑ i : Fin n, algebraMap ℚ F₀ (x ⟨n + i.val, by omega⟩) * g i
        aeval ![s₁, s₂] (MvPolynomial.map (MvPolynomial.eval x) g_R) = 0) ∧
      (let a : Fin n → L' := fun i => algebraMap R_K L' (X ⟨i.val, by omega⟩)
       let b : Fin n → L' := fun i => algebraMap R_K L' (X ⟨n + i.val, by omega⟩)
       let jK := algebraMap F₀ E_K
       let jL := algebraMap E_K E_L
       let gL : Fin n → E_L := fun i => jL (jK (g i))
       let s₁ : E_L := ∑ i : Fin n, algebraMap L' E_L (a i) * gL i
       let s₂ : E_L := ∑ i : Fin n, algebraMap L' E_L (b i) * gL i
       let g_L : MvPolynomial (Fin 2) L' := MvPolynomial.map (algebraMap R_K L')
         (MvPolynomial.map (MvPolynomial.map (algebraMap ℚ K)) g_R)
       aeval ![s₁, s₂] g_L = 0 ∧
       g_L.coeff (Finsupp.single (1 : Fin 2) n) ≠ 0 ∧
       AlgebraicIndependent K (Sum.elim a b)) := by
  classical
  let n := (poly l).totalDegree + B.length
  let R := MvPolynomial (Fin (2 * n)) ℚ
  let F := FractionRing R
  let R_K := MvPolynomial (Fin (2 * n)) K
  let F_K := FractionRing R_K
  let L' := AlgebraicClosure F_K
  haveI : IsIntegrallyClosedIn K E_K := inferInstance
  obtain ⟨E_L, instF, instAL, instAK, instFF, hExtL⟩ :=
    Curve.exists_isConstantExtension K E_K L'
  letI := instF; letI := instAL; letI := instAK; letI := instFF
  haveI : CharZero L' := Algebra.charZero_of_charZero K L'
  let a : Fin n → L' := fun i => algebraMap R_K L' (X ⟨i.val, by omega⟩)
  let b : Fin n → L' := fun i => algebraMap R_K L' (X ⟨n + i.val, by omega⟩)
  have hab_all := algIndep_X_in_algClosure (2 * n)
  let e_sum : Fin n ⊕ Fin n → Fin (2 * n) :=
    Sum.elim (fun i => ⟨i.val, by omega⟩) (fun i => ⟨n + i.val, by omega⟩)
  have he_inj : Function.Injective e_sum := by
    rintro (i | i) (j | j) h <;> simp [e_sum, Fin.ext_iff] at h
    · exact congrArg Sum.inl (Fin.ext h)
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  have hab_ind : AlgebraicIndependent K (Sum.elim a b) := by
    have : Sum.elim a b = (fun i => algebraMap R_K L' (X i)) ∘ e_sum := by
      ext (i | i) <;> rfl
    rw [this]; exact hab_all.comp e_sum he_inj
  obtain ⟨liftPlace, hgenL, hDL_deg, hp1, hp2, _, _, _, _, _, _, hbir⟩ :=
    generic_proj_general_position_proved hl hB_nd hB_mem he0 he1 hn4 hm₀ hExtK hgenK hmK
      hD_deg hD_span hg_li hg0 hSB_fin hExtL a b hab_ind
  let jK := algebraMap F₀ E_K
  let jL := algebraMap E_K E_L
  let gL : Fin n → E_L := fun i => jL (jK (g i))
  let s₁ : E_L := ∑ i : Fin n, algebraMap L' E_L (a i) * gL i
  let s₂ : E_L := ∑ i : Fin n, algebraMap L' E_L (b i) * gL i
  let H_infL : Divisor L' E_L :=
    ∑ᶠ P : Place L' E_L, Finsupp.single P (max (0 : ℤ) (max (-P.ord (jL (jK x₀))) (-P.ord (jL (jK x₁)))))
  let D_L : Divisor L' E_L := H_infL + ∑ P ∈ S_B.image liftPlace, Finsupp.single P 1
  have hs1_tr : Transcendental L' s₁ := fun ha => by
    obtain ⟨P, hP⟩ : D_L.support.Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
      have hd : D_L.deg = ((poly l).totalDegree : ℤ) + (B.length : ℤ) := hDL_deg
      rw [Finsupp.support_eq_empty.mp he, map_zero] at hd; omega
    have hord : P.ord s₁ = 0 := P.ord_eq_zero_of_isAlgebraic ha
    have hpo : (poles L' s₁) P = D_L P := congrArg (fun D : Divisor L' E_L => D P) hp1
    rw [poles_apply] at hpo
    change max (-P.ord s₁) 0 = D_L P at hpo
    rw [hord] at hpo
    exact (Finsupp.mem_support_iff.mp hP) (by simpa using hpo.symm)
  have hfinL : Module.finrank L'⟮s₁⟯ E_L = n := by
    have h := Curve.deg_poles_eq_finrank (k := L') (t := s₁)
    rw [hp1, hDL_deg] at h; exact_mod_cast h.symm
  haveI : FiniteDimensional L'⟮s₁⟯ E_L := Module.finite_of_finrank_pos (by omega)
  let m_L : Polynomial L'⟮s₁⟯ := minpoly L'⟮s₁⟯ s₂
  have hmL_mon : m_L.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral s₂)
  have hmL_irr : Irreducible m_L := minpoly.irreducible (Algebra.IsIntegral.isIntegral s₂)
  have hmL_deg : m_L.natDegree = n := by
    have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := L'⟮s₁⟯) s₂)
    have htop : IntermediateField.adjoin L'⟮s₁⟯ ({s₂} : Set E_L) = ⊤ := by
      rw [← IntermediateField.restrictScalars_eq_top_iff (K := L'), IntermediateField.adjoin_simple_adjoin_simple]; exact hbir
    rw [htop, IntermediateField.finrank_top'] at h1; exact h1.symm.trans hfinL
  -- Every coefficient c_k of m_L lies in L'[s₁] with degree ≤ n - k!
  have hs2_int_fin (P : Place L' E_L) (hP : P.1 s₁ ≤ 1) : P.1 s₂ ≤ 1 := by
    have h1 : (poles L' s₁) P = 0 := by simp [poles_apply, P.valuation_le_one_iff.mp hP]
    rw [hp1, ← hp2] at h1; simp [poles_apply] at h1
    exact P.valuation_le_one_iff.mpr h1
  have hs2_rat_inf (P : Place L' E_L) (hP : 1 < P.1 s₁) : P.1 (s₂ / s₁) ≤ 1 := by
    have hneg : P.ord s₁ < 0 := P.one_lt_valuation_iff.mp hP
    have h1 : (poles L' s₁) P = -P.ord s₁ := by simp [poles_apply, hneg.le]
    rw [hp1, ← hp2] at h1
    have h2 : P.ord s₂ = P.ord s₁ := by
      have hp2P : (poles L' s₂) P = -P.ord s₁ := h1
      rw [poles_apply] at hp2P
      change max (-P.ord s₂) 0 = -P.ord s₁ at hp2P
      omega
    have hs1_ne : s₁ ≠ 0 := fun h0 => by simp [h0] at hneg
    rw [P.valuation_le_one_iff]; change 0 ≤ P.1.ord (s₂ / s₁)
    by_cases hs2_0 : s₂ = 0
    · simp [hs2_0]
    · rw [P.1.ord_div hs2_0 hs1_ne]; change 0 ≤ P.ord s₂ - P.ord s₁; rw [h2, sub_self]
  have hmL_poly : ∀ k : ℕ, ∃ p : Polynomial L',
      Polynomial.aeval s₁ p = (m_L.coeff k).val ∧ p.natDegree ≤ n - k :=
    minpoly_coeff_poly_deg (by omega) hs1_tr hfinL hbir hs2_int_fin hs2_rat_inf
  choose pL hpL_ev hpL_deg using hmL_poly
  -- Descend pL k from L'[X] to F[X] using F⟮s₁⟯ ⊆ L'⟮s₁⟯ and linear disjointness of L' and F₀ over ℚ!
  let ι_FL : F →+* L' :=
    IsFractionRing.lift
      (g := (algebraMap R_K L').comp (MvPolynomial.map (algebraMap ℚ K)))
      ((algebraMap F_K L').injective.comp
        ((IsFractionRing.injective R_K F_K).comp (MvPolynomial.map_injective _ (algebraMap ℚ K).injective)))
  letI : Algebra ℚ E_L := ((algebraMap L' E_L).comp (algebraMap ℚ L')).toAlgebra
  haveI : IsScalarTower ℚ L' E_L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra F L' := ι_FL.toAlgebra
  letI : Algebra F E_L := ((algebraMap L' E_L).comp ι_FL).toAlgebra
  haveI : IsScalarTower F L' E_L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hq_smul_F : ∀ (q : ℚ) (x : F), q • x = algebraMap ℚ F q * x := fun q x => by
    have hd : (q.den : F) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    apply mul_left_cancel₀ hd
    have hz_smul : ∀ (z : ℤ) (y : F), (z : ℚ) • y = z • y := fun z y => by
      have hadd : ∀ a b : ℚ, (a + b) • y = a • y + b • y := fun a b => add_smul a b y
      have hsub : ∀ a b : ℚ, (a - b) • y = a • y - b • y := fun a b => sub_smul a b y
      induction z using Int.induction_on with
      | zero => exact (zero_smul ℚ y).trans (zero_smul ℤ y).symm
      | succ k ih =>
        rw [Int.cast_add, Int.cast_one, hadd, one_smul, add_zsmul, one_zsmul]
        exact congrArg (· + y) (by simpa only [Int.cast_natCast] using ih)
      | pred k ih =>
        rw [Int.cast_sub, Int.cast_one, hsub, one_smul, sub_zsmul, one_zsmul]
        exact congrArg (· - y) (by simpa only [Int.cast_neg, Int.cast_natCast] using ih)
    have h1 : (q.den : ℕ) • (q • x) = (q.num : ℤ) • x := by
      rw [← Nat.cast_smul_eq_nsmul ℚ q.den (q • x), ← mul_smul,
        show ((q.den : ℕ) : ℚ) * q = (q.num : ℚ) by rw [mul_comm, Rat.mul_den_eq_num],
        hz_smul]
    rw [← nsmul_eq_mul, h1, zsmul_eq_mul, ← mul_assoc,
      show (q.den : F) * algebraMap ℚ F q = (q.num : F) from by
        have hq' : (q.den : ℚ) * q = (q.num : ℚ) := by rw [mul_comm]; exact Rat.mul_den_eq_num q
        calc (q.den : F) * algebraMap ℚ F q
            = algebraMap ℚ F (q.den : ℚ) * algebraMap ℚ F q := by rw [map_natCast]
          _ = algebraMap ℚ F ((q.den : ℚ) * q) := (map_mul _ _ _).symm
          _ = algebraMap ℚ F (q.num : ℚ) := congrArg (algebraMap ℚ F) hq'
          _ = (q.num : F) := map_intCast _ _]
  haveI : IsScalarTower ℚ F L' := ⟨fun q x y => by
    change ι_FL (q • x) * y = q • (ι_FL x * y)
    rw [hq_smul_F, map_mul, ringHom_preserves_rat ι_FL q, Algebra.smul_def, mul_assoc]⟩
  haveI : IsScalarTower ℚ F E_L := ⟨fun q x y => by
    change algebraMap L' E_L (ι_FL (q • x)) * y = q • (algebraMap L' E_L (ι_FL x) * y)
    rw [hq_smul_F, map_mul, map_mul, ringHom_preserves_rat ι_FL q, Algebra.smul_def, mul_assoc]; rfl⟩
  letI : Algebra F₀ E_L := ((algebraMap E_K E_L).comp (algebraMap F₀ E_K)).toAlgebra
  haveI : IsScalarTower ℚ F₀ E_L :=
    IsScalarTower.of_algebraMap_eq fun q => by
      change algebraMap ℚ E_L q = algebraMap E_K E_L (algebraMap F₀ E_K (algebraMap ℚ F₀ q))
      rw [hExtK.commutes q, hExtL.commutes,
        IsScalarTower.algebraMap_apply ℚ L' E_L, IsScalarTower.algebraMap_apply ℚ K L']
  have hμ_inj := injective_liftEquiv_comp hExtK hExtL
  have hcomp_RL : ∀ r : R,
      algebraMap R_K L' (MvPolynomial.map (algebraMap ℚ K) r) = ι_FL (algebraMap R F r) := fun r =>
    (IsFractionRing.lift_algebraMap (A := R) (K := F)
      (g := (algebraMap R_K L').comp (MvPolynomial.map (algebraMap ℚ K))) _ r).symm
  have hX_map : ∀ j : Fin (2 * n), (X j : R_K) = MvPolynomial.map (algebraMap ℚ K) (X j) :=
    fun j => (MvPolynomial.map_X (algebraMap ℚ K) j).symm
  have ha_eq : ∀ i : Fin n, a i = algebraMap F L' (algebraMap R F (X ⟨i.val, by omega⟩)) := fun i => by
    change algebraMap R_K L' (X ⟨i.val, by omega⟩) = ι_FL (algebraMap R F (X ⟨i.val, by omega⟩))
    rw [hX_map ⟨i.val, by omega⟩]; exact hcomp_RL (X ⟨i.val, by omega⟩)
  have hb_eq : ∀ i : Fin n, b i = algebraMap F L' (algebraMap R F (X ⟨n + i.val, by omega⟩)) := fun i => by
    change algebraMap R_K L' (X ⟨n + i.val, by omega⟩) = ι_FL (algebraMap R F (X ⟨n + i.val, by omega⟩))
    rw [hX_map ⟨n + i.val, by omega⟩]; exact hcomp_RL (X ⟨n + i.val, by omega⟩)
  obtain ⟨g_R, d₀, hd₀_ne, hg_tot, hg_lead, hgL_irr', hg_eval, hgL_ev', hgL_lead'⟩ :=
    descend_generic_poly (F := F) (F₀ := F₀) (L' := L') (E_L := E_L) (n := n) (by omega) g gL a b
      ha_eq hb_eq (fun _ => rfl) rfl rfl hs1_tr hμ_inj pL hpL_ev hpL_deg hmL_deg hmL_mon hmL_irr
  have hmap_eq_gL : MvPolynomial.map ((algebraMap F L').comp (algebraMap R F)) g_R =
      MvPolynomial.map (algebraMap R_K L') (MvPolynomial.map (MvPolynomial.map (algebraMap ℚ K)) g_R) := by
    rw [MvPolynomial.map_map]
    exact congrArg (fun φ : R →+* L' => MvPolynomial.map φ g_R) (RingHom.ext fun r => (hcomp_RL r).symm)
  rw [hmap_eq_gL] at hgL_irr' hgL_ev' hgL_lead'
  exact ⟨E_L, instF, instAL, instAK, instFF, hExtL, g_R, d₀, hd₀_ne, hg_tot, hg_lead, hgL_irr',
    hg_eval, hgL_ev', hgL_lead', hab_ind⟩

end Conjectures.CenterManuscripts.NodeAlg
