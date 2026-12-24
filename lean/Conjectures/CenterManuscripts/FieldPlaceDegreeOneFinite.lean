import Mathlib
import Conjectures.CenterManuscripts.PlaneHighFiniteness
import Conjectures.CenterManuscripts.FieldPlaceResidueDegree
import Conjectures.CenterManuscripts.FieldPlaceFinitePoles
import Conjectures.CenterManuscripts.FieldSplitFactorFinite

/- The arithmetic input is the verified plane height bound in H31PlaneCurve.
   Curve places and repartitions follow MerelAllDimensions M014, M030, M031.
   These imported files and H06RiemannRoch adapt lsernau/abc-lean
   6b1a33c1a32933e35fb9584b09ac00f74f4eea16 under Apache 2.0.
   See the imported PlaneHighFiniteness module for attribution. -/

namespace DegreesAux
open Curve IntermediateField MvPolynomial
noncomputable section

abbrev V (K F : Type) [Field K] [Field F] [Algebra K F] :=
  {v : Subalgebra K F // v ≠ ⊤ ∧ ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v}
abbrev D (K F : Type) [Field K] [Field F] [Algebra K F] :=
  RestrictedProduct (fun _ : V K F => F) (fun v => v.1) Filter.cofinite

variable {K F : Type} [Field K] [Field F] [Algebra K F]

def placeV (P : Place K F) : V K F :=
  ⟨ValuationSubring.IsOver.toSubalgebra P.algebraMap_mem_ring, by
    intro ht
    apply P.ring_ne_top
    exact top_unique (fun x _ => show x ∈ ValuationSubring.IsOver.toSubalgebra
      P.algebraMap_mem_ring from ht.symm ▸ (show x ∈ (⊤ : Subalgebra K F) from trivial)),
   P.ring.mem_or_inv_mem⟩

variable [IsFunctionField K F]

def index : Place K F ≃ V K F := Equiv.ofBijective placeV (by
  constructor
  · intro p q hpq
    apply Place.eq_of_ring_le
    intro z hz
    change z ∈ (placeV q).1
    rw [← hpq]
    exact hz
  · intro v
    let O : ValuationSubring F := ⟨v.1.toSubring, v.2.2⟩
    have hk : O.IsOver K := fun c => v.1.algebraMap_mem c
    rcases Curve.eq_top_or_exists_ring_eq O hk with ht | ⟨P, hP⟩
    · exact False.elim (v.2.1 (top_unique fun z _ => show z ∈ O from
        ht.symm ▸ (show z ∈ (⊤ : ValuationSubring F) from trivial)))
    · refine ⟨P, Subtype.ext ?_⟩
      ext z
      change z ∈ P.ring ↔ z ∈ O
      rw [hP])

def reindex : D K F ≃ₗ[K] repartitions K F := by
  let e : Place K F ≃ V K F := index
  exact {
    toFun x := ⟨fun p => x.1 (e p), e.injective.tendsto_cofinite.eventually x.2⟩
    invFun y := ⟨fun v => y.1 (e.symm v), by
      filter_upwards [e.symm.injective.tendsto_cofinite.eventually y.2] with v hv
      change y.1 (e.symm v) ∈ (e (e.symm v)).1 at hv
      rwa [Equiv.apply_symm_apply] at hv⟩
    left_inv x := Subtype.ext (funext fun v => congrArg x.1 (e.apply_symm_apply v))
    right_inv y := Subtype.ext (funext fun p => congrArg y.1 (e.symm_apply_apply p))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

theorem adelic_eq [PerfectField K] :
    (let I := Submodule.span K {x : D K F | ∀ v, x.1 v ∈ v.1}
     let J := Submodule.span K {x : D K F | ∃ c : F, ∀ v, x.1 v = c}
     Module.finrank K (D K F ⧸ (I ⊔ J))) = Curve.genus K F := by
  let I := Submodule.span K {x : D K F | ∀ v, x.1 v ∈ v.1}
  let J := Submodule.span K {x : D K F | ∃ c : F, ∀ v, x.1 v = c}
  let idx : Place K F ≃ V K F := index
  let e := reindex (K := K) (F := F)
  let A := (0 : Divisor K F).approximable
  suffices h : (I ⊔ J).map e.toLinearMap = A by
    exact (Submodule.Quotient.equiv _ _ e h).finrank_eq.trans Divisor.speciality_zero
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · intro x hx
      change e x ∈ (0 : Divisor K F).approximable
      apply Submodule.mem_sup_left
      intro p
      simpa using (show p.1 ((e x).1 p) ≤ 1 from hx (idx p))
    · rintro x ⟨c, hc⟩
      change e x ∈ (0 : Divisor K F).approximable
      apply Submodule.mem_sup_right
      exact ⟨c, Subtype.ext (funext fun p => (hc (idx p)).symm)⟩
  · intro y hy
    obtain ⟨a, ha, b, ⟨c, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hy
    refine ⟨e.symm a + e.symm (Repartition.principal c), Submodule.add_mem_sup
      (Submodule.subset_span ?_) (Submodule.subset_span ?_), by simp⟩
    · intro v
      obtain ⟨p, rfl⟩ := idx.surjective v
      have eq : (e.symm a).1 (idx p) = a.1 p :=
        congrArg (fun t : repartitions K F => t.1 p) (e.apply_symm_apply a)
      rw [eq]
      change p.1 (a.1 p) ≤ 1
      simpa using ha p
    · exact ⟨c, fun _ => rfl⟩

section Extend
variable {L E : Type} [Field L] [Field E] [Algebra K L] [Algebra L E] [Algebra K E]
    [Algebra F E] [IsScalarTower K L E] [IsScalarTower K F E]

theorem extend_regular (ω : Ω[F⁄K]) (hw : ω ∈ regularForms K F) :
    KaehlerDifferential.map K L F E ω ∈ regularForms L E := by
  apply (Submodule.mem_iInf _).mpr
  intro Q
  let O := Q.ring.comap (algebraMap F E)
  have hO : O.IsOver K := fun c => by
    change algebraMap F E (algebraMap K F c) ∈ Q.ring
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply K L E]
    exact Q.algebraMap_mem_ring _
  obtain ⟨P, hp⟩ := Curve.exists_place_ring_le_valuationSubring O hO
  let m := KaehlerDifferential.map K L F E
  have hle : formsOn K (P.ring : Set F) ≤
      ((formsOn L (Q.ring : Set E)).restrictScalars K).comap (m.restrictScalars K) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨c,hc,u,hu,rfl⟩
    change m (c • diff K u) ∈ formsOn L (Q.ring : Set E)
    refine Submodule.subset_span ⟨algebraMap F E c, hp hc, algebraMap F E u, hp hu, ?_⟩
    rw [map_smul, algebraMap_smul]
    simp [diff, m]
  exact hle ((Submodule.mem_iInf _).mp hw P)

set_option maxHeartbeats 1600000 in
theorem genus_two [CharZero K] [CharZero L] [Algebra.IsAlgebraic K L]
    [IsFunctionField L E] (hc : algebraicClosure K F = ⊥)
    (hg : 2 ≤ Curve.genus K F) : 2 ≤ Curve.genus L E := by
  let i := IsScalarTower.toAlgHom K F E
  let m := KaehlerDifferential.map K L F E
  have tr (f : F) (hf : Transcendental K f) : Transcendental L (algebraMap F E f) := by
    have ht : Transcendental K (i f) := fun h => hf ((isAlgebraic_algHom_iff i i.injective).mp h)
    exact ht.extendScalars L
  haveI : Nontrivial (regularForms K F) :=
    Module.nontrivial_of_finrank_pos (show 0 < Module.finrank K (regularForms K F) from by
      exact lt_of_lt_of_le (by decide : 0 < 2) hg)
  obtain ⟨ω, hw⟩ := exists_ne (0 : regularForms K F)
  obtain ⟨η, independent⟩ :=
    exists_linearIndependent_pair_of_one_lt_finrank (R := K) (M := regularForms K F) hg hw
  have ωne : ω.val ≠ 0 := fun h => hw (Subtype.ext h)
  obtain ⟨f,hf⟩ := Curve.exists_smul_eq_of_ne_zero ωne η.val
  have tf : Transcendental K f := by
    intro alg
    have hb : f ∈ (⊥ : IntermediateField K F) := hc ▸ mem_algebraicClosure_iff.mpr alg
    obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp hb
    rw [algebraMap_smul] at hf
    exact (LinearIndependent.pair_iff' hw).mp independent a (Subtype.ext hf)
  have mn : m ω.val ≠ 0 := by
    obtain ⟨x,hx⟩ := IsFunctionField.exists_isSeparating (k := K) (K := F)
    obtain ⟨a,ha⟩ := Curve.exists_smul_eq_of_ne_zero ωne (diff K x)
    have hn : m (diff K x) ≠ 0 := by
      simpa [m, diff] using (tr x hx.transcendental).diff_ne_zero
    rw [← ha, map_smul] at hn
    exact right_ne_zero_of_smul hn
  let u : regularForms L E := ⟨m ω.val, extend_regular ω.val ω.property⟩
  let v : regularForms L E := ⟨m η.val, extend_regular η.val η.property⟩
  have indep : LinearIndependent L ![u, v] := by
    apply (LinearIndependent.pair_iff' (show u ≠ 0 from fun h => mn (congrArg Subtype.val h))).mpr
    intro a ha
    have e : a • m ω.val = m η.val := congrArg Subtype.val ha
    rw [← hf, map_smul] at e
    have eq : algebraMap L E a = algebraMap F E f :=
      smul_left_injective E mn (by simpa only [algebraMap_smul] using e)
    exact tr f tf (eq ▸ isAlgebraic_algebraMap a)
  haveI : FiniteDimensional L (regularForms L E) := by
    rw [← Curve.map_sections_divForm mn]
    infer_instance
  simpa [Curve.genus] using indep.fintype_card_le_finrank
end Extend

section Rational
variable [NumberField K] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
  [FiniteDimensional (RatFunc K) F]

omit [IsFunctionField K F] in
theorem ff : IsFunctionField K F := by
  have : Algebra.EssFiniteType K F := .comp K (RatFunc K) F
  apply Curve.IsFunctionField.of_trdeg_eq_one
  rw [← trdeg_add_eq K (RatFunc K) (A := F), Curve.IsFunctionField.trdeg_eq,
    trdeg_eq_zero (R := RatFunc K) (A := F), add_zero]

theorem infinite_points {x y : F} {G : MvPolynomial (Fin 2) K}
    (model : IsPlaneModel G x y)
    (hinf : {v : V K F | Nonempty (↥v.1 →ₐ[K] K)}.Infinite) :
    {u : Fin 2 → K | aeval u G = 0}.Infinite := by
  classical
  intro finite
  have poles := Conjectures.CenterManuscripts.FieldPlaceFinitePoles K F
  have union := finite.biUnion (fun u _ => poles (x - algebraMap K F (u 0))⁻¹)
  apply hinf
  refine (((poles x).union (poles y)).union union).subset ?_
  rintro v ⟨φ⟩
  by_cases hx : x ∈ v.1
  · by_cases hy : y ∈ v.1
    · let z : Fin 2 → v.1 := ![⟨x,hx⟩, ⟨y,hy⟩]
      have hz : aeval z G = 0 := by
        apply (show Function.Injective v.1.val from fun _ _ h => Subtype.ext h)
        rw [comp_aeval_apply, map_zero]
        have ez : (fun i => v.1.val (z i)) = ![x,y] := by funext i; fin_cases i <;> rfl
        rw [ez, model.aeval_eq_zero]
      let u := fun i => φ (z i)
      have hu : aeval u G = 0 := by
        unfold u
        rw [← comp_aeval_apply, hz, map_zero]
      refine Or.inr (Set.mem_iUnion₂.mpr ⟨u, hu, ?_⟩)
      intro hi
      let b := z 0 - algebraMap K v.1 (u 0)
      have hne : x - algebraMap K F (u 0) ≠ 0 := sub_ne_zero.mpr fun e =>
        model.transcendental (e.symm ▸ isAlgebraic_algebraMap _)
      have eq : b * (⟨_,hi⟩ : v.1) = 1 := Subtype.ext (mul_inv_cancel₀ hne)
      have hb : φ b = 0 := by simp [b, u]
      exact zero_ne_one (by simpa only [map_mul, hb, zero_mul, map_one] using congrArg φ eq)
    · exact Or.inl (Or.inr hy)
  · exact Or.inl (Or.inl hx)
end Rational

end
end DegreesAux

open DegreesAux Curve MvPolynomial IntermediateField NumberField in
set_option maxHeartbeats 3200000 in
theorem Conjectures.CenterManuscripts.FieldPlaceDegreeOneFinite : (by
  classical
  exact let V := fun (K F : Type) [Field K] [Field F] [Algebra K F] => {v : Subalgebra K F // v ≠ ⊤ ∧ ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v}; let D := fun (K F : Type) [Field K] [Field F] [Algebra K F] => {v : V K F | let m := Ideal.span {x : ↥v.1 | ¬ IsUnit x}; Module.rank K (↥v.1 ⧸ m) = 1}; let adelic := fun (K F : Type) [Field K] [Field F] [Algebra K F] => let A := RestrictedProduct (fun _ : V K F => F) (fun v => v.1) Filter.cofinite; let I := Submodule.span K {x : A | ∀ v, x.1 v ∈ v.1}; let J := Submodule.span K {x : A | ∃ c : F, ∀ v, x.1 v = c}; Module.finrank K (A ⧸ (I ⊔ J)); ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F], algebraicClosure K F = ⊥ → 2 ≤ adelic K F → (D K F).Finite) := by
  classical
  intro V D adelic K F _ _ _ _ _ _ _ hc hg
  haveI : Curve.IsFunctionField K F := DegreesAux.ff
  have hg' : 2 ≤ Curve.genus K F := le_trans hg (DegreesAux.adelic_eq (K := K) (F := F)).le
  by_contra h
  have hi : {v : V K F | Nonempty (↥v.1 →ₐ[K] K)}.Infinite := by
    exact (congrArg Set.Infinite (Conjectures.CenterManuscripts.FieldPlaceResidueDegree K F)).mpr h
  obtain ⟨x,hx⟩ := Curve.IsFunctionField.exists_isSeparating (k := K) (K := F)
  haveI := hx.finite
  haveI := hx.separable
  obtain ⟨y,hy⟩ := Field.exists_primitive_element K⟮x⟯ F
  obtain ⟨G, eq⟩ := Curve.exists_isIrreducibleEquation hx.transcendental y
  have mf : Curve.IsPlaneModel G x y := ⟨eq, Curve.adjoin_pair_eq_top_iff.mpr hy⟩
  have inf := DegreesAux.infinite_points mf hi
  let L := AlgebraicClosure K
  let i := algebraMap K L
  have irr : Irreducible (G.map i) := FactorDescent.geometric L eq.irreducible inf
  have d : (G.map i).degreeOf 1 ≠ 0 := by
    rw [← mem_vars_iff_degreeOf_ne_zero, vars_map_of_injective _ i.injective,
      mem_vars_iff_degreeOf_ne_zero]
    exact eq.degreeOf_ne_zero
  obtain ⟨E, _, _, u, v, model⟩ := Curve.exists_isPlaneModel_of_irreducible irr d
  haveI := model.isFunctionField
  letI : Algebra K E := ((algebraMap L E).comp i).toAlgebra
  haveI : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq' rfl
  have generic : Curve.IsIrreducibleEquation G u v := by
    refine ⟨eq.irreducible, model.transcendental.restrictScalars i.injective, ?_⟩
    rw [← aeval_map_algebraMap L]
    exact model.aeval_eq_zero
  obtain ⟨j,_,_⟩ := mf.exists_algHom generic
  letI : Algebra F E := j.toRingHom.toAlgebra
  haveI : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq fun a => (j.commutes a).symm
  have high := DegreesAux.genus_two (L := L) (E := E) hc hg'
  have : Algebra.IsAlgebraic ℚ L := .trans ℚ K L
  have bound (e : Fin 2 →₀ ℕ) : absLogHeight₁ (G.coeff e) ≤ G.coeffHeight :=
    G.coeff.single_eval_le_sum absLogHeight₁_zero absLogHeight₁_nonneg e
  apply inf
  exact (Set.Finite.pi' fun _ ↦ finite_setOf_absLogHeight₁_le K _).subset fun _ ↦
    PlaneModel.absLogHeight₁_le_of_two_le_genus model le_rfl bound high
