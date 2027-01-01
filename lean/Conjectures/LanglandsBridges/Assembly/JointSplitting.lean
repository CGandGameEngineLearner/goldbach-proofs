import Conjectures.LanglandsBridges.Assembly.ExactInputPlaces
import Conjectures.Liuxiv.FunctionFieldSplitting

/-! liuxiv:2612.0205v3, Proposition 2.5, Step 1. The minimal common splitting
field is a genuine finite Galois extension inside the separable closure. Tests
for unramifiedness use all prolongations to the algebraic closure. No auxiliary
extension, finite deletion, or fixed common hyperspecial family is assumed. -/
open Liuxiv.FunctionFieldSplitting Liuxiv.CommonSplittingTransport
open Liuxiv.FunctionFieldWeilProjection LiuSynthesis Filter
namespace DanusWeil.Places
noncomputable section
variable (k F : Type) [Field k] [Fintype k] [Field F] [Algebra k F]

def sepRestrict : G F →* Absolute F :=
  AlgEquiv.restrictNormalHom (F := F) (K₁ := AlgebraicClosure F) (SeparableClosure F)

theorem sepRestrict_continuous : Continuous (sepRestrict F) :=
  InfiniteGalois.restrictNormalHom_continuous (separableClosure F (AlgebraicClosure F))

theorem sepRestrict_surjective : Function.Surjective (sepRestrict F) :=
  AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := SeparableClosure F) (E := AlgebraicClosure F)

variable {B C : Type} [Group B] [Group C]
    (α : Absolute F →* MulAut B) (β : Absolute F →* MulAut C)
    (ha : IsOpen (α.ker : Set (Absolute F))) (hb : IsOpen (β.ker : Set (Absolute F)))

def jointAbsolute : G F →* common α β := (jointMap α β).comp (sepRestrict F)
def jointWeil : W k F →* common α β := (jointAbsolute F α β).comp (j k F)

theorem jointAbsolute_continuous : Continuous (jointAbsolute F α β) :=
  QuotientGroup.continuous_mk.comp (sepRestrict_continuous F)

theorem jointWeil_continuous : Continuous (jointWeil k F α β) :=
  (jointAbsolute_continuous F α β).comp (cj k F)

include ha hb in
theorem jointWeil_surjective (full : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x) :
    Function.Surjective (jointWeil k F α β) := by
  let := discrete_common α β ha hb
  intro y
  obtain ⟨τ,hτ⟩ := QuotientGroup.mk'_surjective (jointKernel α β) y
  obtain ⟨σ,hσ⟩ := sepRestrict_surjective F τ
  have h : jointAbsolute F α β σ = y := by
    change jointMap α β (sepRestrict F σ) = y
    rw [hσ];exact hτ
  exact (dense_j k F full).exists_mem_open
    ((isOpen_discrete {y}).preimage (jointAbsolute_continuous F α β)) ⟨σ,h⟩

variable [Algebra (Polynomial k) F] [Algebra (RatFunc k) F]
  [IsScalarTower (Polynomial k) (RatFunc k) F]
  [FunctionField k F] [Algebra.IsSeparable (RatFunc k) F]
attribute [local instance] Atlas.ring Atlas.dedekind Atlas.algebra Atlas.fractions Atlas.constants Atlas.ft
local notation "O₁" => (Atlas.R (reciprocalChart k F))

/-- Every absolute inertia element at every prolongation fixes this subfield.
Only `basePlace` is used in the definition; the chosen `charts` enter in the proof. -/
def fixesInertia (E : IntermediateField F (SeparableClosure F)) (U : Set (Point F k)) : Prop :=
  ∀ g ∈ inertiaOver F (basePlace F k '' U), sepRestrict F g ∈ E.fixingSubgroup

include ha hb in
theorem jointFixesIff (U : Set (Point F k)) :
    fixesInertia k F (field α ⊔ field β) U ↔
      ∀ v ∈ U, ∀ w ∈ inertiaAt k F v, α (sepRestrict F (j k F w)) = 1 ∧
        β (sepRestrict F (j k F w)) = 1 := by
  let := discrete_common α β ha hb
  let : T2Space (common α β) := DiscreteTopology.toT2Space
  have hker : (field α ⊔ field β).fixingSubgroup = (jointMap α β).ker := by
    rw [← compositum α β ha hb, kernel_field _ (pair_open α β ha hb), pair_ker]
    exact (QuotientGroup.ker_mk' (jointKernel α β)).symm
  have eq : fixesInertia k F (field α ⊔ field β) U ↔
      closedOver F (basePlace F k '' U) ≤ (jointAbsolute F α β).ker := by
    unfold fixesInertia
    rw [hker]
    constructor
    · intro h
      exact Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal h)
        (isClosed_eq (jointAbsolute_continuous F α β) continuous_const)
    · exact fun h g hg => h (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure hg))
  rw [eq, intrinsic_inertia k F (charts k F O₁) (basePlace F k) U (restricts F k)]
  constructor
  · intro h v hv w hw
    exact (jointMap_eq_one α β _).mp (h (Subgroup.le_topologicalClosure _
      (Subgroup.subset_normalClosure ⟨w,⟨v,hv,hw⟩,rfl⟩)))
  · intro h
    apply Subgroup.topologicalClosure_minimal
    · apply Subgroup.normalClosure_le_normal
      rintro _ ⟨w,⟨v,hv,hw⟩,rfl⟩
      exact (jointMap_eq_one α β _).mpr (h v hv w hw)
    · exact isClosed_eq (jointAbsolute_continuous F α β) continuous_const

#print axioms sepRestrict_surjective
#print axioms jointWeil_surjective
#print axioms jointFixesIff

include ha hb in
theorem jointDescent (full : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x)
    (U : Set (Point F k)) :
    fixesInertia k F (field α ⊔ field β) U ↔
      ∃! q : WeilOver k F (basePlace F k '' U) →* common α β,
        Continuous q ∧ Function.Surjective q ∧
        q.comp (project k F (basePlace F k '' U)) = jointWeil k F α β := by
  let := discrete_common α β ha hb
  let : T2Space (common α β) := DiscreteTopology.toT2Space
  have desc := unramified_iff k F full (charts k F O₁) (basePlace F k) U (restricts F k)
    _ (jointWeil k F α β) (jointWeil_continuous k F α β)
  rw [jointFixesIff k F α β ha hb]
  constructor
  · intro h
    obtain ⟨q,⟨hc,he⟩,uniq⟩ := desc.mp (fun v hv w hw => (jointMap_eq_one α β _).mpr (h v hv w hw))
    refine ⟨q,⟨hc,?_,he⟩,fun r hr => uniq r ⟨hr.1,hr.2.2⟩⟩
    intro y
    obtain ⟨w,rfl⟩ := jointWeil_surjective k F α β ha hb full y
    exact ⟨_, DFunLike.congr_fun he w⟩
  · rintro ⟨q,⟨hc,_,he⟩,_⟩
    have hu : ∀ v ∈ U, inertiaAt k F v ≤ (jointWeil k F α β).ker := by
      apply desc.mpr
      refine ⟨q,⟨hc,he⟩,?_⟩
      intro q' h'
      ext y
      obtain ⟨w,rfl⟩ := project_surjective k F (basePlace F k '' U) y
      exact DFunLike.congr_fun (h'.2.trans he.symm) w
    exact fun v hv w hw => (jointMap_eq_one α β _).mp (hu v hv hw)

omit [Algebra (Polynomial k) F] [Algebra (RatFunc k) F]
  [IsScalarTower (Polynomial k) (RatFunc k) F] [FunctionField k F]
  [Algebra.IsSeparable (RatFunc k) F] in
include ha hb in
theorem jointFieldData :
    FiniteDimensional F (field α ⊔ field β : IntermediateField F (SeparableClosure F)) ∧
    IsGalois F (field α ⊔ field β : IntermediateField F (SeparableClosure F)) ∧
    Finite (common α β) ∧ DiscreteTopology (common α β) ∧
    (∀ E : IntermediateField F (SeparableClosure F), field α ⊔ field β ≤ E ↔
      E.fixingSubgroup ≤ α.ker ∧ E.fixingSubgroup ≤ β.ker) ∧
    (∀ w : W k F, (leftAction α β) (jointWeil k F α β w) = α (sepRestrict F (j k F w)) ∧
       (rightAction α β) (jointWeil k F α β w) = β (sepRestrict F (j k F w))) := by
  rw [← compositum α β ha hb]
  obtain ⟨fin,gal⟩ := finite_galois (pair α β) (pair_open α β ha hb)
  refine ⟨fin,gal,finite_common_group α β ha hb,discrete_common α β ha hb,?_,fun w => ⟨rfl,rfl⟩⟩
  intro E
  rw [minimal _ (pair_open α β ha hb),pair_ker]
  exact le_inf_iff

include ha hb in
theorem jointGeometric (U : Set (Point F k)) (v : Point F k) (hv : v ∈ U)
    (fix : fixesInertia k F (field α ⊔ field β) U)
    (q : WeilOver k F (basePlace F k '' U) →* common α β)
    (he : q.comp (project k F (basePlace F k '' U)) = jointWeil k F α β)
    (z : LiftAt k F v) :
    let t := q (project k F (basePlace F k '' U) (standardLift k F v).geometric)
    (∀ x : field (pair α β), (commonEquiv α β ha hb t x).val =
      sepRestrict F (j k F z.geometric) x.val) ∧
    (∀ y : field β, (targetEquiv α β hb (QuotientGroup.mk t) y).val =
      sepRestrict F (j k F z.geometric) y.val) := by
  intro t
  have hu : inertiaAt k F v ≤ (jointWeil k F α β).ker := fun w hw =>
    (jointMap_eq_one α β _).mpr ((jointFixesIff k F α β ha hb U).mp fix v hv w hw)
  have ht : t = jointWeil k F α β z.geometric := (DFunLike.congr_fun he _).trans
    (ArithmeticLift.independent (fun i => (charts k F O₁ i).valuation) v
      (jointWeil k F α β) hu (standardLift k F v) z)
  rw [ht]
  exact ⟨common_apply α β ha hb _, target_apply α β hb _⟩

include ha hb in
theorem jointUnramifiedCofinite :
    ∀ᶠ v in cofinite, inertiaAt k F v ≤ (jointWeil k F α β).ker := by
  let := discrete_common α β ha hb
  let d := jointWeil k F α β
  have ho : IsOpen (d.ker : Set (W k F)) := (isOpen_discrete {1}).preimage
    (jointWeil_continuous k F α β)
  exact inertia_cofinite k F (fun i => (charts k F O₁ i).valuation)
    (poles F (FunctionField.ringOfIntegers k F) (infinity k F O₁) (fun j => above F O₁ j.val))
    _ ho d.ker.one_mem

include ha hb in
/-- `allow` records the allowed source levels at unramified source places;
`Hgood` records unramified target places. Both are separate from the twist.
The **only** inertia input about either action is unramifiedness of its own
splitting field there, measured at every prolongation. Uπ is not cut down by Hgood. -/
theorem exactCommonSource [DecidableEq (Point F k)] {E X : Type} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup X] [Module ℂ X]
    (full : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x)
    (r : SemidirectProduct B (W k F) ((leftAction α β).comp (jointWeil k F α β)) →*
      SemidirectProduct C (W k F) ((rightAction α β).comp (jointWeil k F α β)))
    (A : Point F k → Type) [∀ i, Group (A i)] [∀ i, TopologicalSpace (A i)]
    [∀ i, IsTopologicalGroup (A i)] (K : ∀ i, Subgroup (A i))
    [Fact (∀ i, IsOpen (K i : Set (A i)))]
    (ρ : Representation ℂ (Adeles A K) E) (π : Representation ℂ (Adeles A K) X)
    (occ : Occurs ρ π) (simple : CyclicSimple π) (x : X) (hx : x ≠ 0)
    (allow : ∀ i, Set (Subgroup (A i))) (Hgood : Set (Point F k)) (hH : Hgoodᶜ.Finite)
    (ok : ∀ᶠ i in cofinite, K i ∈ allow i) (hK : ∀ i, IsCompact (K i : Set (A i)))
    (hallow : ∀ i, ∀ M ∈ allow i, IsOpen (M : Set (A i)) ∧ IsCompact (M : Set (A i)))
    (src : fixesInertia k F (field α) {i | (allow i).Nonempty})
    (tgt : fixesInertia k F (field β) Hgood) :
    let d := jointWeil k F α β
    let U := {i | (∃ M ∈ allow i, ∃ y : X, y ≠ 0 ∧
        ∀ a ∈ M, π (RestrictedProduct.mulSingle K i a) y = y) ∧ i ∈ Hgood ∧
        ∀ w ∈ inertiaAt k F i, (r ⟨1,w⟩).left = 1}
    ∃ (L : ∀ i, Subgroup (A i)) (h : ∀ᶠ i in cofinite, L i = K i),
      let π' := π.comp (relevel h).toMulEquiv.toMonoidHom
      let R := {i | L i ∈ allow i} ∩ Hgood
      let Uπ := {i | i ∈ sourcePlaces A L π' ∧ L i ∈ allow i ∧ inertiaAt k F i ≤ d.ker}
      (∀ i, IsOpen (L i : Set (A i)) ∧ IsCompact (L i : Set (A i))) ∧
      Occurs (ρ.comp (relevel h).toMulEquiv.toMonoidHom) π' ∧ CyclicSimple π' ∧
      Rᶜ.Finite ∧ U ⊆ Uπ ∧ Uπᶜ.Finite ∧
      inputPlaces k F ((leftAction α β).comp d) ((rightAction α β).comp d) r
        (sourcePlaces A L π' ∩ R) = U ∧
      fixesInertia k F (field α ⊔ field β) U ∧
      (∃! q : WeilOver k F (basePlace F k '' U) →* common α β, Continuous q ∧
        Function.Surjective q ∧ q.comp (project k F (basePlace F k '' U)) = d) ∧
      (U = Set.univ → Uπ = Set.univ ∧ R = Set.univ ∧ sourcePlaces A L π' = Set.univ ∧
        inputPlaces k F ((leftAction α β).comp d) ((rightAction α β).comp d) r
          (sourcePlaces A L π' ∩ R) = Set.univ) := by
  intro d U
  obtain ⟨L,h,hout,hin,eq⟩ := selectSourceLevels π allow ok x hx (occ.2.1 x)
  let π' := π.comp (relevel h).toMulEquiv.toMonoidHom
  let R := {i | L i ∈ allow i} ∩ Hgood
  let Uπ := {i | i ∈ sourcePlaces A L π' ∧ L i ∈ allow i ∧ inertiaAt k F i ≤ d.ker}
  have fixed : fixesInertia k F (field α ⊔ field β) U := by
    rintro g ⟨V,⟨i,hi,rfl⟩,hV⟩
    rw [IntermediateField.fixingSubgroup_sup]
    exact ⟨src g ⟨_,⟨i,⟨hi.1.choose,hi.1.choose_spec.1⟩,rfl⟩,hV⟩,
      tgt g ⟨_,⟨i,hi.2.1,rfl⟩,hV⟩⟩
  have hpair := (jointFixesIff k F α β ha hb U).mp fixed
  have sel (i) (hi : i ∈ U) : i ∈ sourcePlaces A L π' ∧ L i ∈ allow i :=
    Set.ext_iff.mp eq i |>.mpr hi.1
  have sub : U ⊆ Uπ := fun i hi => ⟨(sel i hi).1,(sel i hi).2,
    fun w hw => (jointMap_eq_one α β _).mpr (hpair i hi w hw)⟩
  have subR : U ⊆ R := fun i hi => ⟨(sel i hi).2,hi.2.1⟩
  have exactU : inputPlaces k F ((leftAction α β).comp d) ((rightAction α β).comp d) r
      (sourcePlaces A L π' ∩ R) = U := by
    ext i
    constructor
    · intro hI
      exact ⟨(Set.ext_iff.mp eq i).mp ⟨hI.1.1,hI.1.2.1⟩,hI.1.2.2,fun w hw => (hI.2 w hw).2.2⟩
    · intro hi
      exact ⟨⟨(sel i hi).1,subR hi⟩,fun w hw =>
        ⟨(hpair i hi w hw).1,(hpair i hi w hw).2,hi.2.2 w hw⟩⟩
  have co : ({i | L i ∈ allow i}ᶜ : Set (Point F k)).Finite := by
    have ev : ∀ᶠ i in cofinite, L i ∈ allow i := (h.and ok).mono fun i hi => hi.1.symm ▸ hi.2
    exact ev
  have coπ : Uπᶜ.Finite := by
    have hc : ∀ᶠ i in cofinite, i ∈ sourcePlaces A K π := sourceCofinite A K (π := π) x hx (occ.2.1 x)
    change ∀ᶠ i in cofinite, i ∈ Uπ
    filter_upwards [hc,ok,jointUnramifiedCofinite k F α β ha hb] with i hi hiK unram
    have sel' := (Set.ext_iff.mp eq i).mpr ⟨K i, hiK, hi⟩
    exact ⟨sel'.1,sel'.2,unram⟩
  refine ⟨L,h,?_,occ.alongEquiv (relevel h),simple.alongEquiv (relevel h).toMulEquiv,?_,sub,coπ,exactU,
    fixed,(jointDescent k F α β ha hb full U).mp fixed,?_⟩
  · intro i
    by_cases hi : L i ∈ allow i
    · exact hallow i _ hi
    · rw [hout i (fun hu => hi (hin i hu))]
      exact ⟨Fact.out (p := ∀ i, IsOpen (K i : Set (A i))) i,hK i⟩
  · rw [Set.compl_inter]
    exact co.union hH
  · intro hu
    have subS : U ⊆ sourcePlaces A L π' := fun i hi => (sel i hi).1
    exact ⟨Set.eq_univ_of_univ_subset (hu ▸ sub),Set.eq_univ_of_univ_subset (hu ▸ subR),
      Set.eq_univ_of_univ_subset (hu ▸ subS),exactU.trans hu⟩

#print axioms jointDescent
#print axioms jointFieldData
#print axioms jointUnramifiedCofinite
#print axioms jointGeometric
#print axioms exactCommonSource

end
end DanusWeil.Places
