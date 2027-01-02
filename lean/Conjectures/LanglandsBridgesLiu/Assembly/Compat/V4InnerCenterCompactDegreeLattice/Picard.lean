-- Adapted from community proof Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.Picard.
-- Source revision 53c4652e341906435b0aae45885bd5a229d2afa3, original SHA256 1f99f0150acb1918f00bb25bded0efd688420cc0095e7257934c78816c57e946.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Mathlib
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4TorusGlobalWeilReciprocity.Degree

noncomputable section
namespace ICCDL
open LB4Liuxiv LB4Liuxiv.FunctionFieldIdeleDivisor LB4Liuxiv.FunctionFieldIdeleDegree
open LB4Liuxiv.FunctionFieldRiemannRochBounds LB4Liuxiv.FunctionFieldPrincipalDegree
open LB4Liuxiv.FunctionFieldLocalDegreeBound
open scoped IntermediateField

section GlobalConst

def constSubfield (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
  [Algebra (ZMod p) F] [Algebra (RatFunc (ZMod p)) F]
  [IsScalarTower (ZMod p) (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F] :
    IntermediateField (ZMod p) F :=
  { carrier := {x : F | IsAlgebraic (ZMod p) x}
    mul_mem' := fun ha hb => isAlgebraic_iff_isIntegral.mpr
      ((isAlgebraic_iff_isIntegral.mp ha).mul (isAlgebraic_iff_isIntegral.mp hb))
    one_mem' := isAlgebraic_one, add_mem' := fun ha hb => isAlgebraic_iff_isIntegral.mpr
      ((isAlgebraic_iff_isIntegral.mp ha).add (isAlgebraic_iff_isIntegral.mp hb))
    zero_mem' := isAlgebraic_zero
    inv_mem' := by
      intro a ha
      have hi : IsIntegral (ZMod p) a := isAlgebraic_iff_isIntegral.mp ha
      have hfin : FiniteDimensional (ZMod p) (IntermediateField.adjoin (ZMod p) {a}) :=
        IntermediateField.adjoin.finiteDimensional hi
      haveI : Algebra.IsIntegral (ZMod p) (IntermediateField.adjoin (ZMod p) {a}) :=
        Algebra.IsIntegral.of_finite _ _
      have hmem : a⁻¹ ∈ IntermediateField.adjoin (ZMod p) {a} :=
        inv_mem (IntermediateField.mem_adjoin_simple_self (ZMod p) a)
      exact isAlgebraic_iff_isIntegral.mpr
        ((Algebra.IsIntegral.isIntegral (R := ZMod p) (⟨a⁻¹, hmem⟩ : IntermediateField.adjoin (ZMod p) {a})).map
          (IntermediateField.adjoin (ZMod p) {a}).val)
    algebraMap_mem' := fun a => isAlgebraic_algebraMap a }

variable (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
  [Algebra (ZMod p) F] [Algebra (RatFunc (ZMod p)) F]
  [IsScalarTower (ZMod p) (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]

lemma constSubfield_isIntegral : Algebra.IsIntegral (ZMod p) (constSubfield p F) :=
  ⟨fun x => isAlgebraic_iff_isIntegral.mp
    ((isAlgebraic_algebraMap_iff (constSubfield p F).val.injective).mp x.property)⟩

lemma constSubfield_finite : Finite (constSubfield p F) := by
  classical
  let t : F := algebraMap (RatFunc (ZMod p)) F RatFunc.X
  let K : IntermediateField (ZMod p) F := constSubfield p F
  have ht_tr : Transcendental (ZMod p) t :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc (ZMod p)) F).injective).2
      RatFunc.transcendental_X
  have ht_trK : Transcendental K t := by
    intro h
    haveI := constSubfield_isIntegral p F
    exact ht_tr (isAlgebraic_iff_isIntegral.mpr (isIntegral_trans t (isAlgebraic_iff_isIntegral.mp h)))
  have hfin : Module.Finite (RatFunc (ZMod p)) F := inferInstance
  have hle : ∀ (s : Finset K), LinearIndependent (ZMod p) (fun x : s => x.val) →
      s.card ≤ Module.finrank (RatFunc (ZMod p)) F := by
    intro s hs
    have hli : LinearIndependent (RatFunc (ZMod p)) (fun x : s => (x.val.val : F)) := by
      rw [linearIndependent_iff']
      intro u c hsum i hi
      have hden : ∃ d : Polynomial (ZMod p), d ≠ 0 ∧
          ∀ j ∈ u, ∃ q : Polynomial (ZMod p),
            c j = algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) q /
                  algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) d := by
        refine ⟨∏ j ∈ u, (c j).denom, Finset.prod_ne_zero_iff.mpr fun j _ => (c j).denom_ne_zero, ?_⟩
        intro j hj
        refine ⟨(c j).num * ∏ l ∈ u.erase j, (c l).denom, ?_⟩
        have hmul : (c j).denom * ∏ l ∈ u.erase j, (c l).denom = ∏ l ∈ u, (c l).denom :=
          Finset.mul_prod_erase u (fun l => (c l).denom) hj
        have hdn : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (c j).denom ≠ 0 := by
          rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact (c j).denom_ne_zero
        have hpn : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))
            (∏ l ∈ u, (c l).denom) ≠ 0 := by
          rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
          exact Finset.prod_ne_zero_iff.mpr fun l _ => (c l).denom_ne_zero
        have hc := RatFunc.num_div_denom (c j)
        have hlhs : c j * algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))
            (∏ l ∈ u, (c l).denom) =
            algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))
              ((c j).num * ∏ l ∈ u.erase j, (c l).denom) := by
          calc c j * algebraMap _ _ (∏ l ∈ u, (c l).denom)
              = c j * algebraMap _ _ ((c j).denom * ∏ l ∈ u.erase j, (c l).denom) := by rw [hmul]
            _ = (c j * algebraMap _ _ (c j).denom) * algebraMap _ _ (∏ l ∈ u.erase j, (c l).denom) := by
                rw [map_mul, mul_assoc]
            _ = algebraMap _ _ (c j).num * algebraMap _ _ (∏ l ∈ u.erase j, (c l).denom) := by
                have h1 : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (c j).num =
                    c j * algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (c j).denom := by
                  have h2 := congrArg (· * algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (c j).denom) hc
                  rwa [div_mul_cancel₀ _ hdn] at h2
                rw [h1]
            _ = algebraMap _ _ ((c j).num * ∏ l ∈ u.erase j, (c l).denom) := (map_mul _ _ _).symm
        exact (eq_div_iff hpn).mpr hlhs
      obtain ⟨d, hd0, hq⟩ := hden
      choose q hq_eq using hq
      have hpoly : ∑ j ∈ u, (if h : j ∈ u then Polynomial.aeval t (q j h) else 0) * j.val.val = 0 := by
        have h1 := congrArg (fun x => algebraMap (RatFunc (ZMod p)) F
          (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) d) * x) hsum
        rw [mul_zero, Finset.mul_sum] at h1
        refine (Eq.trans ?_ h1)
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [dif_pos hj, Algebra.smul_def, ← mul_assoc, ← map_mul]
        have hdn : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) d ≠ 0 := by
          rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact hd0
        have hmul_eq : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) d * c j =
            algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (q j hj) := by
          rw [hq_eq j hj, mul_div_cancel₀ _ hdn]
        suffices ∀ r : Polynomial (ZMod p),
            Polynomial.aeval t r = algebraMap (RatFunc (ZMod p)) F
              (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) r) by
          congr 1; rw [this (q j hj), ← hmul_eq]
        intro r
        induction r using Polynomial.induction_on' with
        | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
        | monomial m a =>
          rw [Polynomial.aeval_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
            map_mul, map_pow]
          congr 1
          · change algebraMap (ZMod p) F a =
              algebraMap (RatFunc (ZMod p)) F (algebraMap (Polynomial (ZMod p)) _ (Polynomial.C a))
            rw [show algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (Polynomial.C a) =
                algebraMap (ZMod p) (RatFunc (ZMod p)) a from rfl,
              ← IsScalarTower.algebraMap_apply (ZMod p) (RatFunc (ZMod p)) F a]
      have hcoeff : ∀ m : ℕ, (q i hi).coeff m = 0 := fun m => by
        let q' : s → Polynomial (ZMod p) := fun j => if h : j ∈ u then q j h else 0
        have heq : ∑ j ∈ u, (q' j).coeff m • j.val = 0 := by
          let P : Polynomial K := ∑ j ∈ u, (q' j).map (algebraMap (ZMod p) K) * Polynomial.C j.val
          have hP0 : Polynomial.aeval t P = 0 := by
            rw [map_sum]
            refine (Eq.trans ?_ hpoly)
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [map_mul, Polynomial.aeval_C, dif_pos hj]
            congr 1
            simp only [q', dif_pos hj, Polynomial.aeval_def, Polynomial.eval₂_map]
            congr 1
          have hP : P = 0 := by
            by_contra hne
            exact ht_trK ⟨P, hne, hP0⟩
          have hm := congrArg (fun r => r.coeff m) hP
          rw [Polynomial.coeff_zero, show P.coeff m =
            ∑ j ∈ u, ((q' j).map (algebraMap (ZMod p) K) * Polynomial.C j.val).coeff m from
              map_sum (Polynomial.lcoeff K m) _ _] at hm
          convert hm using 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Polynomial.coeff_mul_C, Polynomial.coeff_map, Algebra.smul_def]
        have := linearIndependent_iff'.mp hs u (fun j => (q' j).coeff m) heq i hi
        simpa [q', dif_pos hi] using this
      have hqi0 : q i hi = 0 := Polynomial.ext fun m => by rw [hcoeff m, Polynomial.coeff_zero]
      rw [hq_eq i hi, hqi0, map_zero, zero_div]
    have hcard := hli.fintype_card_le_finrank
    simpa only [Fintype.card_coe] using hcard
  have hfd : FiniteDimensional (ZMod p) K := by
    by_contra hinf
    have hex : ∀ m : ℕ, ∃ s : Finset K, s.card = m ∧
        LinearIndependent (ZMod p) (fun x : s => x.val) := by
      intro m
      induction m with
      | zero => exact ⟨∅, rfl, linearIndependent_empty_type⟩
      | succ m ih =>
        obtain ⟨s, hsc, hsli⟩ := ih
        have hlt : Submodule.span (ZMod p) (s : Set K) < ⊤ := by
          apply lt_of_le_of_ne le_top
          intro htop
          apply hinf
          exact Module.finite_def.mpr ⟨s, htop⟩
        obtain ⟨x, _, hxn⟩ := SetLike.exists_of_lt hlt
        have hxns : x ∉ s := fun h => hxn (Submodule.subset_span h)
        refine ⟨insert x s, Finset.card_insert_of_notMem hxns ▸ congrArg Nat.succ hsc, ?_⟩
        let e : ↥(insert x s) ≃ Option ↥s :=
          { toFun := fun y => if h : y.val = x then none else
              some ⟨y.val, (Finset.mem_insert.mp y.property).resolve_left h⟩
            invFun := fun o => match o with
              | none => ⟨x, Finset.mem_insert_self x s⟩
              | some z => ⟨z.val, Finset.mem_insert_of_mem z.property⟩
            left_inv := fun y => by
              by_cases h : y.val = x
              · apply Subtype.ext; simp [h]
              · apply Subtype.ext; simp [h]
            right_inv := fun o => by
              cases o with
              | none => simp
              | some z =>
                have hz : z.val ≠ x := fun he => hxns (he ▸ z.property)
                simp [hz] }
        have hli_opt : LinearIndependent (ZMod p)
            (fun o : Option ↥s => match o with | none => x | some z => z.val) :=
          linearIndependent_option.mpr ⟨hsli, by
            change x ∉ Submodule.span (ZMod p) (Set.range fun y : ↥s => y.val)
            simpa [Subtype.range_coe] using hxn⟩
        have heq_f : (fun y : ↥(insert x s) => y.val) =
            (fun o : Option ↥s => match o with | none => x | some z => z.val) ∘ e := by
          funext y; dsimp [e]; by_cases h : y.val = x <;> simp [h]
        rw [heq_f]
        exact hli_opt.comp e e.injective
    obtain ⟨s, hsc, hsli⟩ := hex (Module.finrank (RatFunc (ZMod p)) F + 1)
    have hbd := hle s hsli
    omega
  exact Module.finite_of_finite (ZMod p)

private lemma constRatFuncHom_inj :
    Function.Injective (Polynomial.eval₂RingHom (constSubfield p F).val.toRingHom
      (algebraMap (RatFunc (ZMod p)) F RatFunc.X)) := by
  let K : IntermediateField (ZMod p) F := constSubfield p F
  let t : F := algebraMap (RatFunc (ZMod p)) F RatFunc.X
  rw [injective_iff_map_eq_zero]
  intro q hq
  by_contra hne
  have htrK : Transcendental K t := by
    intro h
    haveI := constSubfield_isIntegral p F
    exact ((transcendental_algebraMap_iff (algebraMap (RatFunc (ZMod p)) F).injective).2
      RatFunc.transcendental_X)
      (isAlgebraic_iff_isIntegral.mpr (isIntegral_trans t (isAlgebraic_iff_isIntegral.mp h)))
  exact htrK ⟨q, hne, hq⟩

def constRatFuncHom : RatFunc (constSubfield p F) →+* F :=
  IsFractionRing.lift (constRatFuncHom_inj p F)

lemma isGlobalFunctionField_constSubfield :
    letI : Algebra (RatFunc (constSubfield p F)) F := (constRatFuncHom p F).toAlgebra
    IsGlobalFunctionField (constSubfield p F) F := by
  let K : IntermediateField (ZMod p) F := constSubfield p F
  let φ : RatFunc K →+* F := constRatFuncHom p F
  letI : Algebra (RatFunc K) F := φ.toAlgebra
  have hC : ∀ a : K, φ (RatFunc.C a) = K.val a := fun a => by
    change IsFractionRing.lift (constRatFuncHom_inj p F)
      (algebraMap (Polynomial K) (RatFunc K) (Polynomial.C a)) = _
    rw [IsFractionRing.lift_algebraMap (constRatFuncHom_inj p F) (Polynomial.C a)]
    simp
  have hX : φ RatFunc.X = algebraMap (RatFunc (ZMod p)) F RatFunc.X := by
    change IsFractionRing.lift (constRatFuncHom_inj p F)
      (algebraMap (Polynomial K) (RatFunc K) Polynomial.X) = _
    rw [IsFractionRing.lift_algebraMap (constRatFuncHom_inj p F) Polynomial.X]
    simp
  have htow : IsScalarTower K (RatFunc K) F :=
    IsScalarTower.of_algebraMap_eq fun a => (hC a).symm
  let pm : Polynomial (ZMod p) →+* Polynomial K := Polynomial.mapRingHom (algebraMap (ZMod p) K)
  have hpm : nonZeroDivisors (Polynomial (ZMod p)) ≤
      Submonoid.comap pm (nonZeroDivisors (Polynomial K)) := fun q hq => by
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    rw [mem_nonZeroDivisors_iff_ne_zero] at hq
    exact (Polynomial.map_ne_zero_iff (algebraMap (ZMod p) K).injective).mpr hq
  have hmap_base : ∀ r : RatFunc (ZMod p),
      φ (RatFunc.mapRingHom pm hpm r) = algebraMap (RatFunc (ZMod p)) F r := by
    let g : RatFunc (ZMod p) →+* F := φ.comp (RatFunc.mapRingHom pm hpm)
    have heq : g = algebraMap (RatFunc (ZMod p)) F := by
      have hp : g.comp (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))) =
          (algebraMap (RatFunc (ZMod p)) F).comp (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))) := by
        apply Polynomial.ringHom_ext
        · intro a
          simp only [g, RingHom.comp_apply]
          have h1 : RatFunc.mapRingHom pm hpm (algebraMap (Polynomial (ZMod p)) _ (Polynomial.C a)) =
              RatFunc.C (algebraMap (ZMod p) K a) := by
            rw [RatFunc.coe_mapRingHom_eq_coe_map,
              show algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (Polynomial.C a) =
                algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) (Polynomial.C a) /
                algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) 1 by simp,
              RatFunc.map_apply_div]
            simp [pm, Polynomial.map_C]
          rw [h1, hC]
          change algebraMap (ZMod p) F a =
            algebraMap (RatFunc (ZMod p)) F (algebraMap (ZMod p) (RatFunc (ZMod p)) a)
          rw [← IsScalarTower.algebraMap_apply]
        · simp only [g, RingHom.comp_apply]
          have h1 : RatFunc.mapRingHom pm hpm (algebraMap (Polynomial (ZMod p)) _ Polynomial.X) =
              RatFunc.X := by
            rw [RatFunc.coe_mapRingHom_eq_coe_map,
              show algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) Polynomial.X =
                algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) Polynomial.X /
                algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) 1 by simp,
              RatFunc.map_apply_div]
            simp [pm, Polynomial.map_X]
          rw [h1, hX]; rfl
      exact IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial (ZMod p))) hp
    intro r
    exact DFunLike.congr_fun heq r
  have hfd : FiniteDimensional (RatFunc K) F := by
    have hfin : Module.Finite (RatFunc (ZMod p)) F := inferInstance
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := RatFunc (ZMod p)) (M := F)
    refine Module.finite_def.mpr ⟨s, le_antisymm le_top fun x _ => ?_⟩
    have hx : x ∈ Submodule.span (RatFunc (ZMod p)) (s : Set F) := hs.symm ▸ Submodule.mem_top
    have hind : ∀ y ∈ Submodule.span (RatFunc (ZMod p)) (s : Set F),
        y ∈ Submodule.span (RatFunc K) (s : Set F) := fun y hy => by
      refine Submodule.span_induction (fun z hz => Submodule.subset_span hz)
        (Submodule.zero_mem _) (fun z w _ _ hz hw => Submodule.add_mem _ hz hw) ?_ hy
      intro c z _ hz
      have : c • z = (RatFunc.mapRingHom pm hpm c) • z := by
        rw [Algebra.smul_def, Algebra.smul_def]
        exact congrArg (· * z) (hmap_base c).symm
      rw [this]; exact Submodule.smul_mem _ _ hz
    exact hind x hx
  haveI : FiniteDimensional (RatFunc K) F := hfd
  refine ⟨constSubfield_finite p F, htow, hfd, ?_⟩
  intro x hx
  haveI := constSubfield_isIntegral p F
  exact ⟨⟨x, isAlgebraic_iff_isIntegral.mpr (isIntegral_trans x (isAlgebraic_iff_isIntegral.mp hx))⟩, rfl⟩

end GlobalConst

section PlaceBridge

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]

lemma isTrivialOn_of_finite (h : IsGlobalFunctionField k F) (v : ValuationSubring F) :
    v.valuation.IsTrivialOn k := by
  have : Finite k := h.1
  constructor
  intro a ha
  let u : kˣ := Units.mk0 a ha
  have hpow : u ^ Nat.card kˣ = 1 := pow_card_eq_one'
  have hv : v.valuation (algebraMap k F a) ^ Nat.card kˣ = 1 := by
    rw [← map_pow, ← map_pow]
    change v.valuation (algebraMap k F (u ^ Nat.card kˣ).val) = 1
    rw [hpow, Units.val_one, map_one, map_one]
  have hpos : 0 < Nat.card kˣ := Nat.card_pos
  rcases lt_trichotomy (v.valuation (algebraMap k F a)) 1 with hlt | heq | hgt
  · exact absurd hv (ne_of_lt (pow_lt_one₀ zero_le hlt hpos.ne'))
  · exact heq
  · exact absurd hv (ne_of_gt (one_lt_pow₀ hgt hpos.ne'))

lemma maxIdeal_ne_bot_of_ne_top (v : GlobalFunctionFieldPlace k F) :
    IsLocalRing.maximalIdeal v.valSubring ≠ ⊥ := by
  have hn : v.valSubring.valuation.IsNontrivial :=
    not_not.mp (v.valSubring.eq_top_iff.not.mp v.ne_top)
  obtain ⟨x, hx, hxv⟩ := Valuation.isNontrivial_iff_exists_lt_one _ |>.mp hn
  let t : v.valSubring := ⟨x, v.valSubring.mem_of_valuation_le_one x hxv.le⟩
  have ht := (v.valSubring.valuation_lt_one_iff t).mpr hxv
  intro he
  rw [he, Submodule.mem_bot] at ht
  exact hx (congrArg Subtype.val ht)

def placeEquiv (h : IsGlobalFunctionField k F) :
    {v : ValuationSubring F // IsDiscreteValuationRing v} ≃ GlobalFunctionFieldPlace k F where
  toFun v :=
    { valSubring := v.val
      ne_top := by
        intro htop
        haveI := v.property
        have hnb : IsLocalRing.maximalIdeal v.val ≠ ⊥ :=
          IsDiscreteValuationRing.not_a_field v.val
        obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnb
        have hxv0 : x.val ≠ 0 := fun e => hx0 (Subtype.ext e)
        have hinv_mem : x.val⁻¹ ∈ v.val := by
          have hm : x.val⁻¹ ∈ (⊤ : ValuationSubring F) := trivial
          exact SetLike.le_def.mp htop.ge hm
        have hu : IsUnit x :=
          ⟨⟨x, ⟨x.val⁻¹, hinv_mem⟩,
            Subtype.ext (mul_inv_cancel₀ hxv0),
            Subtype.ext (inv_mul_cancel₀ hxv0)⟩, rfl⟩
        exact IsLocalRing.notMem_maximalIdeal.mpr hu hx
      isTrivialOn := isTrivialOn_of_finite h v.val }
  invFun v := ⟨v.valSubring, isDiscreteValuationRing v h⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := GlobalFunctionFieldPlace.ext_valSubring rfl

end PlaceBridge

section FinitePlaces

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]

lemma comap_ne_top (h : IsGlobalFunctionField k F) (v : GlobalFunctionFieldPlace k F) :
    v.valSubring.comap (algebraMap (RatFunc k) F) ≠ ⊤ := by
  haveI : FunctionField k F := h.2.2.1
  haveI : IsScalarTower k (RatFunc k) F := h.2.1
  haveI : Algebra.IsIntegral (RatFunc k) F := Algebra.IsIntegral.of_finite (RatFunc k) F
  intro htop
  apply v.ne_top
  rw [eq_top_iff]
  intro x _
  obtain ⟨q, hqm, hqe⟩ := Algebra.IsIntegral.isIntegral (R := RatFunc k) x
  have hmem : ∀ i, algebraMap (RatFunc k) F (q.coeff i) ∈ v.valSubring := fun i => by
    have : q.coeff i ∈ (⊤ : ValuationSubring (RatFunc k)) := trivial
    rw [← htop] at this
    exact this
  let q' : Polynomial v.valSubring :=
    ∑ i ∈ Finset.range (q.natDegree + 1),
      Polynomial.monomial i ⟨algebraMap (RatFunc k) F (q.coeff i), hmem i⟩
  have hcoeff_q' : ∀ m : ℕ, (q'.coeff m).val = algebraMap (RatFunc k) F (q.coeff m) := fun m => by
    change v.valSubring.subtype (q'.coeff m) = _
    dsimp [q']
    have hcoeff_sum : (∑ i ∈ Finset.range (q.natDegree + 1),
        Polynomial.monomial i (⟨algebraMap (RatFunc k) F (q.coeff i), hmem i⟩ : v.valSubring)).coeff m =
        ∑ i ∈ Finset.range (q.natDegree + 1),
          (Polynomial.monomial i (⟨algebraMap (RatFunc k) F (q.coeff i), hmem i⟩ : v.valSubring)).coeff m :=
      map_sum (Polynomial.lcoeff v.valSubring m) _ _
    rw [hcoeff_sum]
    change (v.valSubring.subtype (∑ i ∈ Finset.range (q.natDegree + 1),
      (Polynomial.monomial i (⟨algebraMap (RatFunc k) F (q.coeff i), hmem i⟩ : v.valSubring)).coeff m)) = _
    rw [map_sum v.valSubring.subtype]
    by_cases hm : m < q.natDegree + 1
    · rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hb
        change ((Polynomial.monomial b (⟨algebraMap (RatFunc k) F (q.coeff b), hmem b⟩ : v.valSubring)).coeff m).val = 0
        rw [Polynomial.coeff_monomial_of_ne _ hb.symm]; rfl
      · intro hc; exact absurd (Finset.mem_range.mpr hm) hc
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      · intro b hb
        change ((Polynomial.monomial b (⟨algebraMap (RatFunc k) F (q.coeff b), hmem b⟩ : v.valSubring)).coeff m).val = 0
        rw [Polynomial.coeff_monomial_of_ne _ (by have := Finset.mem_range.mp hb; omega)]; rfl
  have hdeg : q'.natDegree = q.natDegree := by
    refine le_antisymm ?_ ?_
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
      exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    · apply Polynomial.le_natDegree_of_ne_zero
      intro e
      have h1 := hcoeff_q' q.natDegree
      rw [e, ZeroMemClass.coe_zero, hqm.coeff_natDegree, map_one] at h1
      exact zero_ne_one h1
  have hq'_monic : q'.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    exact Subtype.ext (by rw [hcoeff_q', hqm.coeff_natDegree, map_one]; rfl)
  have hq'_ev : Polynomial.eval₂ (algebraMap v.valSubring F) x q' = 0 := by
    rw [Polynomial.eval₂_eq_sum_range, hdeg, ← hqe, Polynomial.eval₂_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by rw [← hcoeff_q' i]; rfl
  by_contra hx_not
  have hxi : x⁻¹ ∈ v.valSubring := (v.valSubring.mem_or_inv_mem x).resolve_left hx_not
  have hxi_lt : v.valSubring.valuation x⁻¹ < 1 := by
    apply lt_of_le_of_ne ((v.valSubring.valuation_le_one_iff _).mpr hxi)
    intro he
    have h1 := v.valSubring.valuation.map_inv x
    rw [he] at h1
    exact hx_not ((v.valSubring.valuation_le_one_iff x).mp (inv_eq_one.mp h1.symm).le)
  have hxpos : 0 < v.valSubring.valuation x :=
    pos_iff_ne_zero.mpr (v.valSubring.valuation.ne_zero_iff.mpr (fun e => hx_not (e ▸ v.valSubring.zero_mem)))
  have hxgt : 1 < v.valSubring.valuation x :=
    (inv_lt_one_iff₀.mp hxi_lt).resolve_left (not_le_of_gt hxpos)
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hq'_monic.coeff_natDegree,
    map_one, one_mul] at hq'_ev
  have heq_pow : x ^ q'.natDegree = -(∑ i ∈ Finset.range q'.natDegree,
      (q'.coeff i).val * x ^ i) := eq_neg_of_add_eq_zero_right hq'_ev
  have hlt : v.valSubring.valuation (x ^ q'.natDegree) < v.valSubring.valuation x ^ q'.natDegree := by
    rw [heq_pow, v.valSubring.valuation.map_neg]
    have val_sum_lt : ∀ (s : Finset ℕ) (f : ℕ → F) {b : v.valSubring.ValueGroup},
        0 < b → (∀ i ∈ s, v.valSubring.valuation (f i) < b) →
        v.valSubring.valuation (∑ i ∈ s, f i) < b := by
      intro s f b hb hlt
      induction s using Finset.induction_on with
      | empty => simpa using hb
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (v.valSubring.valuation.map_add _ _).trans_lt
          (max_lt (hlt a (Finset.mem_insert_self a s))
            (ih fun i hi => hlt i (Finset.mem_insert_of_mem hi)))
    refine val_sum_lt _ _ (pow_pos hxpos _) fun i hi => ?_
    rw [map_mul, map_pow]
    calc v.valSubring.valuation (q'.coeff i).val * v.valSubring.valuation x ^ i
        ≤ 1 * v.valSubring.valuation x ^ i :=
          mul_le_mul_of_nonneg_right ((v.valSubring.valuation_le_one_iff _).mpr (q'.coeff i).property) zero_le
      _ = v.valSubring.valuation x ^ i := one_mul _
      _ < v.valSubring.valuation x ^ q'.natDegree := pow_lt_pow_right₀ hxgt (Finset.mem_range.mp hi)
  exact lt_irrefl _ (by rwa [map_pow] at hlt)

def restrictPlace (h : IsGlobalFunctionField k F) (v : GlobalFunctionFieldPlace k F) :
    GlobalFunctionFieldPlace k (RatFunc k) where
  valSubring := v.valSubring.comap (algebraMap (RatFunc k) F)
  ne_top := comap_ne_top h v
  isTrivialOn := by
    have : Finite k := h.1
    exact isTrivialOn_of_finite (k := k) (F := RatFunc k) (ratFunc_isGlobalFunctionField k this) _

lemma restrictPlace_degree_le (h : IsGlobalFunctionField k F) (v : GlobalFunctionFieldPlace k F) :
    (restrictPlace h v).degree ≤ v.degree := by
  let w := restrictPlace h v
  haveI : IsScalarTower k (RatFunc k) F := h.2.1
  let f : w.valSubring →+* v.valSubring :=
    { toFun := fun x => ⟨algebraMap (RatFunc k) F x.val, x.property⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ _ _) }
  have hf_loc : IsLocalHom f := by
    constructor
    intro x hx
    have hxn : x.val ≠ 0 := fun e => hx.ne_zero (Subtype.ext (by simp [f, e]))
    have hinv : (algebraMap (RatFunc k) F x.val)⁻¹ ∈ v.valSubring := by
      have h1 := hx.unit.inv.property
      have he : (hx.unit.inv.val : F) * algebraMap (RatFunc k) F x.val = 1 :=
        congrArg Subtype.val hx.unit.inv_val
      have : (hx.unit.inv.val : F) = (algebraMap (RatFunc k) F x.val)⁻¹ :=
        eq_inv_of_mul_eq_one_left he
      exact this ▸ hx.unit.inv.property
    have hinv' : x.val⁻¹ ∈ w.valSubring := by
      change algebraMap (RatFunc k) F x.val⁻¹ ∈ v.valSubring
      rwa [map_inv₀]
    exact ⟨⟨x, ⟨x.val⁻¹, hinv'⟩, Subtype.ext (mul_inv_cancel₀ hxn),
      Subtype.ext (inv_mul_cancel₀ hxn)⟩, rfl⟩
  letI : IsLocalHom f := hf_loc
  let g : w.residueField →ₐ[k] v.residueField :=
    { toRingHom := IsLocalRing.ResidueField.map f
      commutes' := fun a => by
        change IsLocalRing.ResidueField.map f (IsLocalRing.residue _ ⟨algebraMap k (RatFunc k) a, _⟩) =
          IsLocalRing.residue _ ⟨algebraMap k F a, _⟩
        rw [IsLocalRing.ResidueField.map_residue]
        congr 1; apply Subtype.ext
        exact (IsScalarTower.algebraMap_apply k (RatFunc k) F a).symm }
  haveI : FiniteDimensional k v.residueField := finiteDimensional_residueField v h
  exact LinearMap.finrank_le_finrank_of_injective (f := g.toLinearMap) g.toRingHom.injective

lemma finite_ratFunc_places_degree_le [Finite k] (d : ℕ) :
    {w : GlobalFunctionFieldPlace k (RatFunc k) | w.degree ≤ d}.Finite := by
  classical
  let S_poly : Set (Polynomial k) := {f | f.Monic ∧ Irreducible f ∧ f.natDegree ≤ d}
  have hS_fin : S_poly.Finite := by
    let T : Set (Polynomial k) := {f | f.natDegree ≤ d}
    have hT_fin : T.Finite := by
      let φ : (Fin (d + 1) → k) → Polynomial k := fun c =>
        ∑ i : Fin (d + 1), Polynomial.monomial i.val (c i)
      refine (Set.finite_range φ).subset fun f hf => ?_
      refine ⟨fun i => f.coeff i.val, ?_⟩
      ext m
      change (∑ i : Fin (d + 1), Polynomial.monomial i.val (f.coeff i.val)).coeff m = f.coeff m
      rw [show (∑ i : Fin (d + 1), Polynomial.monomial i.val (f.coeff i.val)).coeff m =
          ∑ i : Fin (d + 1), (Polynomial.monomial i.val (f.coeff i.val)).coeff m from
        map_sum (Polynomial.lcoeff k m) _ _]
      by_cases hm : m < d + 1
      · rw [Finset.sum_eq_single ⟨m, hm⟩]
        · simp
        · intro b _ hb
          change (Polynomial.monomial b.val (f.coeff b.val)).coeff m = 0
          rw [Polynomial.coeff_monomial_of_ne _ (fun e => hb (Fin.ext e.symm))]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero]
        · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf (by omega))).symm
        · intro b _
          change (Polynomial.monomial b.val (f.coeff b.val)).coeff m = 0
          rw [Polynomial.coeff_monomial_of_ne _ (by omega)]
    exact hT_fin.subset fun f hf => hf.2.2
  have hmap : ∀ w : GlobalFunctionFieldPlace k (RatFunc k), w.degree ≤ d →
      w = ratFuncInftyPlace k ∨
      ∃ f ∈ S_poly,
        (∀ g : Polynomial k, algebraMap (Polynomial k) (RatFunc k) g ∈ w.valSubring) ∧
        ∀ g : Polynomial k,
          (∃ h : algebraMap (Polynomial k) (RatFunc k) g ∈ w.valSubring,
            (⟨algebraMap (Polynomial k) (RatFunc k) g, h⟩ : w.valSubring) ∈
              IsLocalRing.maximalIdeal w.valSubring) ↔ f ∣ g := by
    intro w hwd
    by_cases hX : (RatFunc.X : RatFunc k) ∈ w.valSubring
    · right
      have hpoly : ∀ g : Polynomial k, algebraMap (Polynomial k) (RatFunc k) g ∈ w.valSubring := by
        intro g
        induction g using Polynomial.induction_on' with
        | add a b ha hb => rw [map_add]; exact w.valSubring.add_mem _ _ ha hb
        | monomial m a =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
          exact w.valSubring.mul_mem _ _ (w.valSubring.algebraMap_mem_of_isTrivialOn a)
            (w.valSubring.pow_mem hX m)
      let φ : Polynomial k →+* w.valSubring :=
        { toFun := fun g => ⟨algebraMap (Polynomial k) (RatFunc k) g, hpoly g⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun a b => Subtype.ext (map_add _ _ _) }
      let P : Ideal (Polynomial k) := (IsLocalRing.maximalIdeal w.valSubring).comap φ
      have hP_prime : P.IsPrime := Ideal.IsPrime.comap φ
      have hP_ne_bot : P ≠ ⊥ := by
        intro hbot
        apply w.ne_top
        rw [eq_top_iff]
        intro z _
        obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial k) z
        have hbn : b ∉ P := by
          rw [hbot, Ideal.mem_bot]
          exact mem_nonZeroDivisors_iff_ne_zero.mp hb
        have hbu : IsUnit (φ b) := IsLocalRing.notMem_maximalIdeal.mp hbn
        have hbinv : (algebraMap (Polynomial k) (RatFunc k) b)⁻¹ ∈ w.valSubring := by
          have he : (hbu.unit.inv.val : RatFunc k) * algebraMap _ _ b = 1 :=
            congrArg Subtype.val hbu.unit.inv_val
          exact (eq_inv_of_mul_eq_one_left he) ▸ hbu.unit.inv.property
        rw [div_eq_mul_inv]
        exact w.valSubring.mul_mem _ _ (hpoly a) hbinv
      let f := (Submodule.IsPrincipal.generator P) *
        Polynomial.C (Submodule.IsPrincipal.generator P).leadingCoeff⁻¹
      have hg0 : Submodule.IsPrincipal.generator P ≠ 0 := by
        intro e; apply hP_ne_bot
        rw [← Submodule.IsPrincipal.span_singleton_generator P, e, Submodule.span_zero_singleton]
      have hspan : P = Ideal.span {f} := by
        have hu : IsUnit (Polynomial.C (Submodule.IsPrincipal.generator P).leadingCoeff⁻¹) :=
          Polynomial.isUnit_C.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg0)).isUnit
        rw [← Submodule.IsPrincipal.span_singleton_generator P]
        exact (Ideal.span_singleton_mul_right_unit hu _).symm
      have hf_monic : f.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg0)]
      have hf_irr : Irreducible f :=
        ((Ideal.span_singleton_prime hf_monic.ne_zero).mp (hspan ▸ hP_prime)).irreducible
      have hf_deg : f.natDegree ≤ d := by
        let q0 : Polynomial k →ₐ[k] w.residueField :=
          { toRingHom := (IsLocalRing.residue w.valSubring).comp φ
            commutes' := fun a => rfl }
        let q : (Polynomial k ⧸ P) →ₐ[k] w.residueField :=
          Ideal.Quotient.liftₐ P q0 fun g hg => by
            change IsLocalRing.residue w.valSubring (φ g) = 0
            exact (IsLocalRing.residue_eq_zero_iff (φ g)).mpr hg
        have hP_max : P.IsMaximal := hspan.symm ▸ PrincipalIdealRing.isMaximal_of_irreducible hf_irr
        letI : Field (Polynomial k ⧸ P) := @Ideal.Quotient.field _ _ P hP_max
        have hq_inj : Function.Injective q := q.toRingHom.injective
        have : FiniteDimensional k w.residueField :=
          finiteDimensional_residueField w (ratFunc_isGlobalFunctionField k (inferInstance : Finite k))
        have hle := LinearMap.finrank_le_finrank_of_injective (f := q.toLinearMap) hq_inj
        have hfr : Module.finrank k (Polynomial k ⧸ P) = f.natDegree := by
          have hpb := (AdjoinRoot.powerBasis hf_monic.ne_zero).finrank
          have hfr' : Module.finrank k (Polynomial k ⧸ Ideal.span {f}) = f.natDegree := by
            change Module.finrank k (AdjoinRoot f) = f.natDegree
            simpa [AdjoinRoot.powerBasis_dim] using hpb
          let eqv : (Polynomial k ⧸ P) ≃ₗ[k] (Polynomial k ⧸ Ideal.span {f}) :=
            { Ideal.quotEquivOfEq hspan with
              map_smul' := fun c x => by
                obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
                rfl }
          exact eqv.finrank_eq.trans hfr'
        have hwdeg : w.degree = Module.finrank k w.residueField := rfl
        exact (hfr.symm.le.trans hle).trans (hwdeg ▸ hwd)
      refine ⟨f, ⟨hf_monic, hf_irr, hf_deg⟩, hpoly, fun g => ?_⟩
      constructor
      · rintro ⟨hgw, hm⟩
        exact Ideal.mem_span_singleton.mp (show g ∈ Ideal.span {f} by rw [← hspan]; exact hm)
      · intro hd
        exact ⟨hpoly g, show g ∈ P by rw [hspan]; exact Ideal.mem_span_singleton.mpr hd⟩
    · left
      apply GlobalFunctionFieldPlace.ext_valSubring
      have hXi : (RatFunc.X : RatFunc k)⁻¹ ∈ w.valSubring :=
        (w.valSubring.mem_or_inv_mem RatFunc.X).resolve_left hX
      have hXi_lt : w.valSubring.valuation (RatFunc.X : RatFunc k)⁻¹ < 1 := by
        apply lt_of_le_of_ne ((w.valSubring.valuation_le_one_iff _).mpr hXi)
        intro he
        have : (RatFunc.X : RatFunc k) ∈ w.valSubring := by
          rw [← w.valSubring.valuation_le_one_iff]
          have h1 := w.valSubring.valuation.map_inv (RatFunc.X : RatFunc k)
          rw [he] at h1
          exact (inv_eq_one.mp h1.symm).le
        exact hX this
      have hXpos : 0 < w.valSubring.valuation (RatFunc.X : RatFunc k) :=
        pos_iff_ne_zero.mpr (w.valSubring.valuation.ne_zero_iff.mpr RatFunc.X_ne_zero)
      have hXgt : 1 < w.valSubring.valuation (RatFunc.X : RatFunc k) :=
        (inv_lt_one_iff₀.mp hXi_lt).resolve_left (not_le_of_gt hXpos)
      have hpoly_val : ∀ g : Polynomial k, g ≠ 0 →
          w.valSubring.valuation (algebraMap (Polynomial k) (RatFunc k) g) =
            (w.valSubring.valuation (RatFunc.X : RatFunc k)) ^ g.natDegree := by
        intro g hg
        let d_g := g.natDegree
        have hsum_eq : g = (∑ i ∈ Finset.range d_g, Polynomial.C (g.coeff i) * Polynomial.X ^ i) +
            Polynomial.C (g.coeff d_g) * Polynomial.X ^ d_g := by
          rw [← Finset.sum_range_succ, ← Polynomial.as_sum_range_C_mul_X_pow g]
        have hlead : w.valSubring.valuation
            (algebraMap (Polynomial k) (RatFunc k)
              (Polynomial.C (g.coeff d_g) * Polynomial.X ^ d_g)) =
            (w.valSubring.valuation (RatFunc.X : RatFunc k)) ^ d_g := by
          rw [map_mul, map_pow, map_mul, map_pow]
          have hc : w.valSubring.valuation (algebraMap k (RatFunc k) (g.coeff d_g)) = 1 :=
            valuation_algebraMap_eq_one w _ (Polynomial.leadingCoeff_ne_zero.mpr hg)
          change w.valSubring.valuation (algebraMap k (RatFunc k) (g.coeff d_g)) *
            w.valSubring.valuation (RatFunc.X : RatFunc k) ^ d_g = _
          rw [hc, one_mul]
        have hrest : w.valSubring.valuation
            (algebraMap (Polynomial k) (RatFunc k)
              (∑ i ∈ Finset.range d_g, Polynomial.C (g.coeff i) * Polynomial.X ^ i)) <
            (w.valSubring.valuation (RatFunc.X : RatFunc k)) ^ d_g := by
          rw [map_sum]
          refine Valuation.map_sum_lt _ (pow_pos hXpos _).ne' ?_
          intro i hi
          by_cases hci : g.coeff i = 0
          · simp [hci, pow_pos hXpos]
          · rw [map_mul, map_pow, map_mul, map_pow]
            change w.valSubring.valuation (algebraMap k (RatFunc k) (g.coeff i)) *
              w.valSubring.valuation (RatFunc.X : RatFunc k) ^ i < _
            rw [valuation_algebraMap_eq_one w _ hci, one_mul]
            exact pow_lt_pow_right₀ hXgt (Finset.mem_range.mp hi)
        conv_lhs => rw [hsum_eq]
        rw [map_add, add_comm,
          w.valSubring.valuation.map_add_eq_of_lt_left (hrest.trans_eq hlead.symm), hlead]
      ext z
      change z ∈ w.valSubring ↔ z ∈ (RatFunc.inftyValuation k).valuationSubring
      rw [← w.valSubring.valuation_le_one_iff, Valuation.mem_valuationSubring_iff]
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial k) z
      have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
      by_cases ha0 : a = 0
      · simp [ha0]
      rw [map_div₀, map_div₀, hpoly_val a ha0, hpoly_val b hb0,
        RatFunc.inftyValuation_apply, RatFunc.inftyValuation_apply,
        RatFunc.inftyValuation.polynomial k ha0, RatFunc.inftyValuation.polynomial k hb0]
      rw [div_le_one₀ (pow_pos hXpos _), pow_le_pow_iff_right₀ hXgt,
        div_le_one₀ (WithZero.exp_pos (a := (b.natDegree : ℤ))), WithZero.exp_le_exp]
      exact Int.ofNat_le.symm
  let toPlace : S_poly → Set (GlobalFunctionFieldPlace k (RatFunc k)) := fun f =>
    {w | (∀ g : Polynomial k, algebraMap (Polynomial k) (RatFunc k) g ∈ w.valSubring) ∧
      ∀ g : Polynomial k,
        (∃ h : algebraMap (Polynomial k) (RatFunc k) g ∈ w.valSubring,
          (⟨algebraMap (Polynomial k) (RatFunc k) g, h⟩ : w.valSubring) ∈
            IsLocalRing.maximalIdeal w.valSubring) ↔ f.val ∣ g}
  have hsub_le : ∀ (f : S_poly) (w1 w2 : GlobalFunctionFieldPlace k (RatFunc k)),
      w1 ∈ toPlace f → w2 ∈ toPlace f → w1.valSubring ≤ w2.valSubring := by
    intro f w1 w2 hw1 hw2
    have hdiv : ∀ (m : ℕ) (a b : Polynomial k), b.natDegree ≤ m → b ≠ 0 →
        algebraMap (Polynomial k) (RatFunc k) a / algebraMap (Polynomial k) (RatFunc k) b ∈ w1.valSubring →
        algebraMap (Polynomial k) (RatFunc k) a / algebraMap (Polynomial k) (RatFunc k) b ∈ w2.valSubring := by
      intro m
      induction m with
      | zero =>
        intro a b hbm hb0 _
        have hnb : ¬ f.val ∣ b := fun hd => by
          have h1 := Polynomial.natDegree_le_of_dvd hd hb0
          have h2 : 0 < f.val.natDegree := f.property.2.1.natDegree_pos
          omega
        have hbn : (⟨algebraMap (Polynomial k) (RatFunc k) b, hw2.1 b⟩ : w2.valSubring) ∉
            IsLocalRing.maximalIdeal w2.valSubring := fun hm => hnb ((hw2.2 b).mp ⟨hw2.1 b, hm⟩)
        have hbu : IsUnit (⟨algebraMap (Polynomial k) (RatFunc k) b, hw2.1 b⟩ : w2.valSubring) :=
          IsLocalRing.notMem_maximalIdeal.mp hbn
        have hbinv : (algebraMap (Polynomial k) (RatFunc k) b)⁻¹ ∈ w2.valSubring := by
          have he : (hbu.unit.inv.val : RatFunc k) * algebraMap _ _ b = 1 :=
            congrArg Subtype.val hbu.unit.inv_val
          exact (eq_inv_of_mul_eq_one_left he) ▸ hbu.unit.inv.property
        rw [div_eq_mul_inv]
        exact w2.valSubring.mul_mem _ _ (hw2.1 a) hbinv
      | succ m ih =>
        intro a b hbm hb0 hz
        by_cases hfb : f.val ∣ b
        · have hfa : f.val ∣ a := by
            by_contra hna
            have han : (⟨algebraMap (Polynomial k) (RatFunc k) a, hw1.1 a⟩ : w1.valSubring) ∉
                IsLocalRing.maximalIdeal w1.valSubring := fun hm => hna ((hw1.2 a).mp ⟨hw1.1 a, hm⟩)
            have hau : IsUnit (⟨algebraMap (Polynomial k) (RatFunc k) a, hw1.1 a⟩ : w1.valSubring) :=
              IsLocalRing.notMem_maximalIdeal.mp han
            have hb_mem : (⟨algebraMap (Polynomial k) (RatFunc k) b, hw1.1 b⟩ : w1.valSubring) ∈
                IsLocalRing.maximalIdeal w1.valSubring := ((hw1.2 b).mpr hfb).2
            have h1 : (⟨algebraMap (Polynomial k) (RatFunc k) a / algebraMap (Polynomial k) (RatFunc k) b, hz⟩ : w1.valSubring) *
                ⟨algebraMap (Polynomial k) (RatFunc k) b, hw1.1 b⟩ =
                ⟨algebraMap (Polynomial k) (RatFunc k) a, hw1.1 a⟩ :=
              Subtype.ext (div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb0))
            exact IsLocalRing.notMem_maximalIdeal.mpr hau (h1 ▸ Ideal.mul_mem_left _ _ hb_mem)
          obtain ⟨a', rfl⟩ := hfa
          obtain ⟨b', rfl⟩ := hfb
          have hb'0 : b' ≠ 0 := right_ne_zero_of_mul hb0
          have hf0 : algebraMap (Polynomial k) (RatFunc k) f.val ≠ 0 :=
            (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr f.property.1.ne_zero
          have heq : algebraMap (Polynomial k) (RatFunc k) (f.val * a') /
              algebraMap (Polynomial k) (RatFunc k) (f.val * b') =
              algebraMap (Polynomial k) (RatFunc k) a' / algebraMap (Polynomial k) (RatFunc k) b' := by
            rw [map_mul, map_mul, mul_div_mul_left _ _ hf0]
          have hdeg : b'.natDegree ≤ m := by
            have := Polynomial.natDegree_mul f.property.1.ne_zero hb'0
            have hfp : 0 < f.val.natDegree := f.property.2.1.natDegree_pos
            omega
          rw [heq] at hz ⊢
          exact ih a' b' hdeg hb'0 hz
        · have hbn : (⟨algebraMap (Polynomial k) (RatFunc k) b, hw2.1 b⟩ : w2.valSubring) ∉
              IsLocalRing.maximalIdeal w2.valSubring := fun hm => hfb ((hw2.2 b).mp ⟨hw2.1 b, hm⟩)
          have hbu : IsUnit (⟨algebraMap (Polynomial k) (RatFunc k) b, hw2.1 b⟩ : w2.valSubring) :=
            IsLocalRing.notMem_maximalIdeal.mp hbn
          have hbinv : (algebraMap (Polynomial k) (RatFunc k) b)⁻¹ ∈ w2.valSubring := by
            have he : (hbu.unit.inv.val : RatFunc k) * algebraMap _ _ b = 1 :=
              congrArg Subtype.val hbu.unit.inv_val
            exact (eq_inv_of_mul_eq_one_left he) ▸ hbu.unit.inv.property
          rw [div_eq_mul_inv]
          exact w2.valSubring.mul_mem _ _ (hw2.1 a) hbinv
    intro z hz
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial k) z
    exact hdiv b.natDegree a b le_rfl (mem_nonZeroDivisors_iff_ne_zero.mp hb) hz
  have hsub : ∀ f : S_poly, (toPlace f).Subsingleton := fun f w1 hw1 w2 hw2 =>
    GlobalFunctionFieldPlace.ext_valSubring
      (le_antisymm (hsub_le f w1 w2 hw1 hw2) (hsub_le f w2 w1 hw2 hw1))
  have hfin_union : (⋃ f : S_poly, toPlace f).Finite := by
    haveI : Finite S_poly := hS_fin.to_subtype
    exact Set.finite_iUnion fun f => (hsub f).finite
  exact ((Set.finite_singleton (ratFuncInftyPlace k)).union hfin_union).subset fun w hw => by
    rcases hmap w hw with rfl | ⟨f, hf, hpoly, hfg⟩
    · exact Or.inl rfl
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨f, hf⟩, hpoly, hfg⟩)

lemma finite_places_degree_le (h : IsGlobalFunctionField k F) (d : ℕ) :
    {v : GlobalFunctionFieldPlace k F | v.degree ≤ d}.Finite := by
  haveI : Finite k := h.1
  have hbase := finite_ratFunc_places_degree_le (k := k) d
  have hfib : ∀ w : GlobalFunctionFieldPlace k (RatFunc k),
      {v : GlobalFunctionFieldPlace k F | restrictPlace h v = w}.Finite := by
    intro w
    obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (maxIdeal_ne_bot_of_ne_top w)
    have ht_lt : w.valSubring.valuation (t : RatFunc k) < 1 :=
      (w.valSubring.valuation_lt_one_iff t).mp ht
    have htn : (t : RatFunc k) ≠ 0 := fun e => ht0 (Subtype.ext e)
    have htF : algebraMap (RatFunc k) F (t : RatFunc k) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap (RatFunc k) F).injective).mpr htn
    refine (finite_not_mem_valSubring h (algebraMap (RatFunc k) F (t : RatFunc k))⁻¹
      (inv_ne_zero htF)).subset ?_
    intro v hv hinv
    have hv_eq : v.valSubring.comap (algebraMap (RatFunc k) F) = w.valSubring :=
      congrArg GlobalFunctionFieldPlace.valSubring hv
    have hinv' : (t : RatFunc k)⁻¹ ∈ w.valSubring := by
      have hmem : (t : RatFunc k)⁻¹ ∈ v.valSubring.comap (algebraMap (RatFunc k) F) := by
        change algebraMap (RatFunc k) F (t : RatFunc k)⁻¹ ∈ v.valSubring
        rwa [map_inv₀]
      exact SetLike.le_def.mp hv_eq.le hmem
    have h1 := (w.valSubring.valuation_le_one_iff _).mpr hinv'
    have hpos : 0 < w.valSubring.valuation (t : RatFunc k) :=
      pos_iff_ne_zero.mpr (w.valSubring.valuation.ne_zero_iff.mpr htn)
    rw [map_inv₀] at h1
    exact not_lt_of_ge ((inv_le_one_iff₀.mp h1).resolve_left (not_le_of_gt hpos)) ht_lt
  haveI : Finite {w : GlobalFunctionFieldPlace k (RatFunc k) | w.degree ≤ d} := hbase.to_subtype
  exact (Set.finite_iUnion fun w : {w : GlobalFunctionFieldPlace k (RatFunc k) | w.degree ≤ d} =>
    hfib w.val).subset fun v hv =>
    Set.mem_iUnion.mpr ⟨⟨restrictPlace h v, (restrictPlace_degree_le h v).trans hv⟩, rfl⟩

end FinitePlaces

section PicZero

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]

lemma ell_le_add_weighted (h : IsGlobalFunctionField k F)
    (A E : GlobalFunctionFieldPlace k F →₀ ℤ) (hE : 0 ≤ E) :
    (ell h A : ℤ) ≤ (ell h (A - E) : ℤ) + weighted E := by
  have e := ell_add_effective_le h (A - E) E hE
  rwa [sub_add_cancel] at e

lemma riemann_ineq (h : IsGlobalFunctionField k F) :
    ∃ g : ℤ, ∀ D : GlobalFunctionFieldPlace k F →₀ ℤ, defect h D ≤ g := by
  let x : Fˣ := Units.mk0 (algebraMap (RatFunc k) F RatFunc.X)
    ((map_ne_zero_iff _ (algebraMap (RatFunc k) F).injective).mpr RatFunc.X_ne_zero)
  have ht : Transcendental k x.val := parameter_transcendental k F h
  obtain ⟨D₀, _, hgrow⟩ := pole_growth h x ht
  let N : ℕ := Module.finrank k⟮x.val⟯ F
  have hP_eq : weighted (-divisor h (diagonalUnitsEmbedding h x) ⊔ 0) = (N : ℤ) := by
    apply le_antisymm _ (pole_lower_bound h x ht)
    have hdp : degree h (diagonalUnitsEmbedding h x) = 0 := degree_principal h x
    have hsplit : degree h (diagonalUnitsEmbedding h x) =
        weighted (divisor h (diagonalUnitsEmbedding h x) ⊔ 0) -
        weighted (-divisor h (diagonalUnitsEmbedding h x) ⊔ 0) := by
      rw [degree, ← map_sub]
      congr 1; ext v
      simp only [Finsupp.sub_apply, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply]
      omega
    have hzu := zero_upper_bound h x ht
    omega
  let P : GlobalFunctionFieldPlace k F →₀ ℤ := -divisor h (diagonalUnitsEmbedding h x) ⊔ 0
  change weighted P = (N : ℤ) at hP_eq
  refine ⟨1 + weighted D₀, fun D => ?_⟩
  let Dpos := D ⊔ 0
  have hDpos_nonneg : 0 ≤ Dpos := le_sup_right
  have hw_nonneg : 0 ≤ weighted Dpos := by
    rw [weighted_apply]
    exact Finset.sum_nonneg fun v _ => mul_nonneg (Int.natCast_nonneg _) (hDpos_nonneg v)
  have hN_pos : 0 < N := by
    haveI : FunctionField k F := h.2.2.1
    haveI : IsScalarTower k (RatFunc k) F := h.2.1
    haveI := FunctionField.finiteDimensional_of_adjoin_transcendental ht
    exact Module.finrank_pos
  let m : ℕ := (weighted Dpos).toNat + 1
  have hmN : weighted Dpos < (m : ℤ) * (N : ℤ) := by
    have h1 : weighted Dpos < (m : ℤ) := by omega
    have h2 : (m : ℤ) ≤ (m : ℤ) * (N : ℤ) :=
      le_mul_of_one_le_right (Int.natCast_nonneg m) (by exact_mod_cast hN_pos)
    omega
  have hell_pos : 0 < ell h (D₀ + m • P - Dpos) := by
    have h1 := ell_le_add_weighted h (D₀ + m • P) Dpos hDpos_nonneg
    have h2 : (m : ℤ) * (N : ℤ) ≤ (ell h (D₀ + m • P) : ℤ) := by exact_mod_cast hgrow m
    omega
  have hne : ∃ y : F, y ≠ 0 ∧ y ∈ space h (D₀ + m • P - Dpos) := by
    by_contra! hall
    have hbot : space h (D₀ + m • P - Dpos) = ⊥ := eq_bot_iff.mpr fun y hy => by
      by_contra h0; exact hall y h0 hy
    rw [ell, hbot, finrank_bot] at hell_pos
    exact lt_irrefl 0 hell_pos
  obtain ⟨y, hy0, hy⟩ := hne
  let u : Fˣ := Units.mk0 y hy0
  have hle : D ≤ D₀ + m • P + divisor h (diagonalUnitsEmbedding h u) := by
    intro v
    have h1 := (mem_space_unit h (D₀ + m • P - Dpos) u).mp hy v
    have h2 : D v ≤ Dpos v := le_sup_left (a := D) (b := 0) v
    simp only [Finsupp.sub_apply, Finsupp.add_apply] at h1 ⊢
    omega
  have hdef_le := defect_mono h _ _ hle
  rw [defect_principal_translate, degree_principal, add_zero] at hdef_le
  have hdef_bd : defect h (D₀ + m • P) ≤ 1 + weighted D₀ := by
    unfold defect
    rw [map_add, map_nsmul, nsmul_eq_mul, hP_eq]
    have h2 : (m : ℤ) * (N : ℤ) ≤ (ell h (D₀ + m • P) : ℤ) := by exact_mod_cast hgrow m
    omega
  exact hdef_le.trans hdef_bd

lemma picZero_finite (h : IsGlobalFunctionField k F) :
    ∃ R : Finset (GlobalFunctionFieldPlace k F →₀ ℤ),
      (∀ D ∈ R, weighted D = 0) ∧
      ∀ D : GlobalFunctionFieldPlace k F →₀ ℤ, weighted D = 0 →
        ∃ r ∈ R, ∃ x : Fˣ, D - r = divisor h (diagonalUnitsEmbedding h x) := by
  classical
  obtain ⟨g, hg⟩ := riemann_ineq h
  let x : Fˣ := Units.mk0 (algebraMap (RatFunc k) F RatFunc.X)
    ((map_ne_zero_iff _ (algebraMap (RatFunc k) F).injective).mpr RatFunc.X_ne_zero)
  have ht : Transcendental k x.val := parameter_transcendental k F h
  let P : GlobalFunctionFieldPlace k F →₀ ℤ := -divisor h (diagonalUnitsEmbedding h x) ⊔ 0
  have hP_pos : 0 < weighted P := by
    have : FunctionField k F := h.2.2.1
    have : IsScalarTower k (RatFunc k) F := h.2.1
    have := FunctionField.finiteDimensional_of_adjoin_transcendental ht
    have h1 : (Module.finrank k⟮x.val⟯ F : ℤ) ≤ weighted P := pole_lower_bound h x ht
    have h2 : (0 : ℤ) < Module.finrank k⟮x.val⟯ F := by exact_mod_cast Module.finrank_pos
    omega
  let m : ℕ := (max g 0).toNat
  let D₀ : GlobalFunctionFieldPlace k F →₀ ℤ := m • P
  have hd₀_nonneg : 0 ≤ weighted D₀ := by
    rw [map_nsmul, nsmul_eq_mul]; exact mul_nonneg (Int.natCast_nonneg m) hP_pos.le
  have hd₀_ge : g ≤ weighted D₀ := by
    rw [map_nsmul, nsmul_eq_mul]
    have h1 : (m : ℤ) = max g 0 := Int.toNat_of_nonneg (le_max_right g 0)
    have h2 : (m : ℤ) ≤ (m : ℤ) * weighted P := le_mul_of_one_le_right (by omega) hP_pos
    have h3 : g ≤ max g 0 := le_max_left g 0
    omega
  let d₀ : ℕ := (weighted D₀).toNat
  have hS_fin : {v : GlobalFunctionFieldPlace k F | v.degree ≤ d₀}.Finite :=
    finite_places_degree_le h d₀
  let S : Finset (GlobalFunctionFieldPlace k F) := hS_fin.toFinset
  let Eff : Set (GlobalFunctionFieldPlace k F →₀ ℤ) := {E | 0 ≤ E ∧ weighted E = weighted D₀}
  have hEff_fin : Eff.Finite := by
    let φ : (S → Fin (d₀ + 1)) → (GlobalFunctionFieldPlace k F →₀ ℤ) := fun c =>
      ∑ v : S, Finsupp.single v.val (c v).val
    refine (Set.finite_range φ).subset fun E hE => ?_
    have hsupp : ∀ v ∈ E.support, v ∈ S := fun v hv => by
      rw [Set.Finite.mem_toFinset]
      have hpos : 1 ≤ E v :=
        Int.add_one_le_of_lt (lt_of_le_of_ne (hE.1 v) (Finsupp.mem_support_iff.mp hv).symm)
      have hle : (v.degree : ℤ) * E v ≤ weighted E := by
        rw [weighted_apply]
        exact Finset.single_le_sum (fun w _ => mul_nonneg (Int.natCast_nonneg _) (hE.1 w)) hv
      have hle2 : (v.degree : ℤ) ≤ weighted D₀ :=
        (le_mul_of_one_le_right (Int.natCast_nonneg _) hpos).trans (hle.trans_eq hE.2)
      have hd₀_eq : (d₀ : ℤ) = weighted D₀ := Int.toNat_of_nonneg hd₀_nonneg
      change v.degree ≤ d₀
      omega
    have hval : ∀ v : S, E v.val < (d₀ + 1 : ℕ) := fun v => by
      by_cases hv : v.val ∈ E.support
      · have hle : (v.val.degree : ℤ) * E v.val ≤ weighted E := by
          rw [weighted_apply]
          exact Finset.single_le_sum (fun w _ => mul_nonneg (Int.natCast_nonneg _) (hE.1 w)) hv
        have hpos : (1 : ℤ) ≤ v.val.degree := by exact_mod_cast degree_pos v.val h
        have hle2 : E v.val ≤ weighted D₀ :=
          (le_mul_of_one_le_left (hE.1 v.val) hpos).trans (hle.trans_eq hE.2)
        have hd₀_eq : (d₀ : ℤ) = weighted D₀ := Int.toNat_of_nonneg hd₀_nonneg
        omega
      · rw [Finsupp.notMem_support_iff.mp hv]; omega
    refine ⟨fun v => ⟨(E v.val).toNat, by have := hval v; have := hE.1 v.val; omega⟩, ?_⟩
    ext v
    change (∑ b : S, Finsupp.single b.val (Int.toNat (E b.val) : ℤ)) v = E v
    rw [show (∑ b : S, Finsupp.single b.val (Int.toNat (E b.val) : ℤ)) v =
        ∑ b : S, Finsupp.single b.val (Int.toNat (E b.val) : ℤ) v from
      map_sum (Finsupp.applyAddHom v : (GlobalFunctionFieldPlace k F →₀ ℤ) →+ ℤ) _ _]
    by_cases hv : v ∈ S
    · rw [Finset.sum_eq_single ⟨v, hv⟩]
      · simp [Int.toNat_of_nonneg (hE.1 v)]
      · intro b _ hb
        change Finsupp.single b.val (Int.toNat (E b.val) : ℤ) v = 0
        exact Finsupp.single_eq_of_ne (fun e => hb (Subtype.ext e.symm))
      · intro hc; exact absurd (Finset.mem_univ _) hc
    · rw [Finset.sum_eq_zero]
      · exact (Finsupp.notMem_support_iff.mp fun hs => hv (hsupp v hs)).symm
      · intro b _
        change Finsupp.single b.val (Int.toNat (E b.val) : ℤ) v = 0
        exact Finsupp.single_eq_of_ne (fun e => hv (e ▸ b.property))
  let R : Finset (GlobalFunctionFieldPlace k F →₀ ℤ) := hEff_fin.toFinset.image (fun E => E - D₀)
  refine ⟨R, ?_, ?_⟩
  · intro r hr
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hr
    rw [map_sub, ((Set.Finite.mem_toFinset _).mp hE).2, sub_self]
  · intro D hD
    have hell_pos : 0 < ell h (D + D₀) := by
      have hd := hg (D + D₀)
      unfold defect at hd
      rw [map_add, hD, zero_add] at hd
      omega
    have hne : ∃ y : F, y ≠ 0 ∧ y ∈ space h (D + D₀) := by
      by_contra! hall
      have hbot : space h (D + D₀) = ⊥ := eq_bot_iff.mpr fun y hy => by
        by_contra h0; exact hall y h0 hy
      rw [ell, hbot, finrank_bot] at hell_pos
      exact lt_irrefl 0 hell_pos
    obtain ⟨y, hy0, hy⟩ := hne
    let u : Fˣ := Units.mk0 y hy0
    let E : GlobalFunctionFieldPlace k F →₀ ℤ := D + D₀ + divisor h (diagonalUnitsEmbedding h u)
    have hE : E ∈ Eff := by
      refine ⟨fun v => (mem_space_unit h (D + D₀) u).mp hy v, ?_⟩
      change weighted (D + D₀ + divisor h (diagonalUnitsEmbedding h u)) = weighted D₀
      rw [map_add, map_add, hD, zero_add]
      change weighted D₀ + degree h (diagonalUnitsEmbedding h u) = weighted D₀
      rw [degree_principal, add_zero]
    refine ⟨E - D₀, Finset.mem_image.mpr ⟨E, (Set.Finite.mem_toFinset _).mpr hE, rfl⟩, u⁻¹, ?_⟩
    rw [map_inv, divisor_inv]
    ext v
    simp only [E, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.neg_apply]
    omega

end PicZero

end ICCDL
