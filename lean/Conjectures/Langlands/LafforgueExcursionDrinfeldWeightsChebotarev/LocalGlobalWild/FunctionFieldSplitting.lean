
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.LocalGlobalWild.FunctionFieldOpenWeil

/-!
# Common splitting groups of two actions with open kernels
-/



namespace LFInfra.LocalGlobalWild.CommonSplittingTransport
section
variable {H Δ : Type*} [Group H] [Group Δ] (φH : Δ →* MulAut H)
  {Δ₀ : Subgroup Δ} [Δ₀.Normal] (hΔ₀ : Δ₀ ≤ φH.ker)

/-- Factoring the splitting action through any normal subgroup acting trivially. -/
def descendAction : (Δ ⧸ Δ₀) →* MulAut H :=
  QuotientGroup.lift Δ₀ φH hΔ₀
end

variable {Δ G H : Type*} [Group Δ] [Group G] [Group H]
    (σ : Δ →* MulAut G) (τ : Δ →* MulAut H)

/- The subgroup invisible to both dual actions. -/
abbrev jointKernel := σ.ker ⊓ τ.ker

abbrev common := Δ ⧸ jointKernel σ τ

abbrev jointMap := QuotientGroup.mk' (jointKernel σ τ)

abbrev leftAction : common σ τ →* MulAut G :=
  descendAction σ (show jointKernel σ τ ≤ σ.ker from inf_le_left)

abbrev rightAction : common σ τ →* MulAut H :=
  descendAction τ (show jointKernel σ τ ≤ τ.ker from inf_le_right)

theorem jointMap_eq_one (δ : Δ) :
    jointMap σ τ δ = 1 ↔ σ δ = 1 ∧ τ δ = 1 := by
  exact QuotientGroup.eq_one_iff (N := jointKernel σ τ) δ

theorem joint_faithful : (leftAction σ τ).ker ⊓ (rightAction σ τ).ker = ⊥ := by
  refine bot_unique ?_
  intro q hq
  obtain ⟨δ, rfl⟩ := QuotientGroup.mk'_surjective (jointKernel σ τ) q
  exact (jointMap_eq_one σ τ δ).mpr ⟨hq.1, hq.2⟩

def toLeft : common σ τ →* (Δ ⧸ σ.ker) := QuotientGroup.map _ _ (MonoidHom.id Δ) (fun _ h => h.1)

def toRight : common σ τ →* (Δ ⧸ τ.ker) := QuotientGroup.map _ _ (MonoidHom.id Δ) (fun _ h => h.2)

theorem projections :
    Function.Surjective (toLeft σ τ) ∧ Function.Surjective (toRight σ τ) ∧
    Function.Injective ((toLeft σ τ).prod (toRight σ τ)) := by
  refine ⟨?_, ?_, (MonoidHom.ker_eq_bot_iff _).mp (bot_unique ?_)⟩
  · intro q
    obtain ⟨δ, rfl⟩ := QuotientGroup.mk'_surjective σ.ker q
    exact ⟨jointMap σ τ δ, rfl⟩
  · intro q
    obtain ⟨δ, rfl⟩ := QuotientGroup.mk'_surjective τ.ker q
    exact ⟨jointMap σ τ δ, rfl⟩
  · intro q hq
    obtain ⟨δ, rfl⟩ := QuotientGroup.mk'_surjective (jointKernel σ τ) q
    change (QuotientGroup.mk' σ.ker δ, QuotientGroup.mk' τ.ker δ) = (1, 1) at hq
    exact (jointMap_eq_one σ τ δ).mpr
      ⟨(QuotientGroup.eq_one_iff (N := σ.ker) δ).mp (congrArg Prod.fst hq),
       (QuotientGroup.eq_one_iff (N := τ.ker) δ).mp (congrArg Prod.snd hq)⟩

end LFInfra.LocalGlobalWild.CommonSplittingTransport

open scoped LFInfra.LocalGlobalWild.WeilIntegralTopology

noncomputable section
namespace LFInfra.LocalGlobalWild.FunctionFieldSplitting
open FunctionFieldWeilProjection AbsoluteInertia WeilGroupDegree CommonSplittingTransport
open IntermediateField FunctionFieldOpenWeil WeilIntegralTopology WeilContinuousExtension
variable {F G H : Type*} [Field F] [Group G] [Group H]
  (α : Absolute F →* MulAut G) (β : Absolute F →* MulAut H)
  (ha : IsOpen (α.ker : Set (Absolute F))) (hb : IsOpen (β.ker : Set (Absolute F)))

section Single
variable {J : Type*} [Group J] (r : Absolute F →* J)
  (hr : IsOpen (r.ker : Set (Absolute F)))

def field : IntermediateField F (SeparableClosure F) := fixedField r.ker

include hr in
theorem kernel_field : (field r).fixingSubgroup = r.ker :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨r.ker, r.ker.isClosed_of_isOpen hr⟩

include hr in
theorem finite_galois : FiniteDimensional F (field r) ∧ IsGalois F (field r) := by
  apply (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois _).mp
  rw [kernel_field r hr]
  exact ⟨hr, inferInstance⟩

include hr in
theorem minimal (E : IntermediateField F (SeparableClosure F)) :
    field r ≤ E ↔ E.fixingSubgroup ≤ r.ker := by
  constructor
  · intro he
    rw [← kernel_field r hr]
    exact (le_fixedField_iff_le_fixingSubgroup _ _).mp
      (by rw [InfiniteGalois.fixedField_fixingSubgroup]; exact he)
  · intro he
    have hle : field r ≤ fixedField E.fixingSubgroup :=
      (le_fixedField_iff_le_fixingSubgroup _ _).mpr (by rwa [kernel_field r hr])
    rwa [InfiniteGalois.fixedField_fixingSubgroup] at hle

def fieldEquiv (hr : IsOpen (r.ker : Set (Absolute F))) :
    (Absolute F ⧸ r.ker) ≃* Gal(field r / F) :=
  InfiniteGalois.normalAutEquivQuotient ⟨r.ker, r.ker.isClosed_of_isOpen hr⟩

theorem fieldEquiv_apply (g : Absolute F) (x : field r) :
    (fieldEquiv r hr (QuotientGroup.mk g) x).val = g x.val := by
  have : IsGalois F (field r) := (finite_galois r hr).2
  exact AlgEquiv.restrictNormalHom_apply (field r) g x

end Single

def pair : Absolute F →* (MulAut G × MulAut H) := α.prod β

theorem pair_ker : (pair α β).ker = jointKernel α β := by
  ext x
  exact Prod.ext_iff

include ha hb in
theorem pair_open : IsOpen ((pair α β).ker : Set (Absolute F)) := by
  rw [pair_ker]
  exact ha.inter hb

include ha hb in
theorem compositum : field (pair α β) = field α ⊔ field β := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup (field α ⊔ field β),
    fixingSubgroup_sup, kernel_field α ha, kernel_field β hb]
  exact congrArg fixedField (pair_ker α β)

def commonEquiv (ha : IsOpen (α.ker : Set (Absolute F))) (hb : IsOpen (β.ker : Set (Absolute F))) :
    common α β ≃* Gal(field (pair α β) / F) :=
  (QuotientGroup.quotientMulEquivOfEq (pair_ker α β).symm).trans
    (fieldEquiv _ (pair_open α β ha hb))

theorem common_apply (g : Absolute F) (x : field (pair α β)) :
    (commonEquiv α β ha hb (jointMap α β g) x).val = g x.val :=
  fieldEquiv_apply _ (pair_open α β ha hb) g x

include ha hb in
theorem finite_common_group : Finite (common α β) := by
  have : FiniteDimensional F (field (pair α β)) := (finite_galois _ (pair_open α β ha hb)).1
  exact Finite.of_injective _ (commonEquiv α β ha hb).injective

theorem target_kernel : (toRight α β).ker = (rightAction α β).ker := by
  ext x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (jointKernel α β) x
  exact QuotientGroup.eq_one_iff (N := β.ker) g

/-- The effective target quotient of the common group is the Galois group
of the field fixed by the kernel of the target action. -/
def targetEquiv (hb : IsOpen (β.ker : Set (Absolute F))) :
    (common α β ⧸ (rightAction α β).ker) ≃* Gal(field β / F) :=
  ((QuotientGroup.quotientMulEquivOfEq (target_kernel α β).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (toRight α β) (projections α β).2.1)).trans
      (fieldEquiv β hb)

theorem target_apply (g : Absolute F) (x : field β) :
    (targetEquiv α β hb (QuotientGroup.mk (jointMap α β g)) x).val = g x.val :=
  fieldEquiv_apply β hb g x

include ha hb in
theorem target_le : field β ≤ field (pair α β) := by
  rw [compositum α β ha hb]
  exact le_sup_right

theorem target_restrict (z : common α β) (x : field β) :
    (commonEquiv α β ha hb z (inclusion (target_le α β ha hb) x)).val =
      (targetEquiv α β hb (QuotientGroup.mk z) x).val := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (jointKernel α β) z
  rw [common_apply, target_apply]
  rfl

variable {k : Type*} [Field k] [Algebra k F] [Finite k]
  (p : ℕ) [Fact p.Prime] [CharP k p]

def weilMap (k : Type*) [Field k] [Algebra k F] [Finite k]
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    weilSubgroup (projection k F p) →* common α β :=
  (jointMap α β).comp (weilSubgroup (projection k F p)).subtype

include ha hb in
theorem discrete_common : DiscreteTopology (common α β) :=
  QuotientGroup.discreteTopology (ha.inter hb)

theorem continuous_map :
    Continuous (fun w : weilSubgroup (projection k F p) => weilMap α β k p w) :=
  QuotientGroup.continuous_mk.comp continuous_subtype_val

variable [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F)

include h ha hb in
theorem surjective_map : Function.Surjective (weilMap α β k p) := by
  have := discrete_common α β ha hb
  intro z
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (jointKernel α β) z
  have ho : IsOpen ((jointMap α β) ⁻¹' {z}) :=
    (isOpen_discrete _).preimage QuotientGroup.continuous_mk
  exact (FunctionFieldWeilProjection.dense k F p h).exists_mem_open ho ⟨g, hg⟩

variable (v : GlobalFunctionFieldPlace k F)

def locus : Set (GlobalFunctionFieldPlace k F) :=
  {w | ∀ A : Above w, inertia A.val ≤ (pair α β).ker}

omit [Finite k] [Algebra (RatFunc k) F] in
theorem locus_iff (A : Above v) :
    v ∈ locus α β ↔ inertia A.val ≤ α.ker ∧ inertia A.val ≤ β.ker := by
  change (∀ D : Above v, inertia D.val ≤ (pair α β).ker) ↔ _
  rw [← iSup_le_iff, ← generated, generated_le_iff v A, pair_ker]
  exact le_inf_iff

omit [Finite k] in
include ha hb h in
theorem cofinite_locus : (locus α β (k := k))ᶜ.Finite := by
  let N : OpenSubgroup (Absolute F) := ⟨(pair α β).ker, pair_open α β ha hb⟩
  apply (finite_ramification h N).subset
  intro w hw
  exact not_forall.mp hw

omit [Algebra (RatFunc k) F] in
theorem weil_inertia (A : Above v) : v ∈ locus α β ↔
    ∀ w, w.val ∈ inertia A.val → weilMap α β k p w = 1 := by
  rw [locus_iff α β v A]
  constructor
  · intro hi w hw
    exact (jointMap_eq_one α β w.val).mpr ⟨hi.1 hw, hi.2 hw⟩
  · intro hi
    have hm (g : Absolute F) (hg : g ∈ inertia A.val) : α g = 1 ∧ β g = 1 := by
      let y : (projection k F p).ker := ⟨g, inertia_geometric v p A hg⟩
      exact (jointMap_eq_one α β g).mp (hi (geom (projection k F p) y) hg)
    exact ⟨fun g hg => (hm g hg).1, fun g hg => (hm g hg).2⟩

include h ha hb in
theorem open_map (U : Set (GlobalFunctionFieldPlace k F)) :
    U ⊆ locus α β ↔
    ∃! r : onOpen k F p U →* common α β,
      WeilContinuous _ r ∧ Function.Surjective r ∧ r.comp (restrictW p U) = weilMap α β k p := by
  have := discrete_common α β ha hb
  have : T2Space (common α β) := DiscreteTopology.toT2Space
  have hc : WeilContinuous (projection k F p) (weilMap α β k p) := by
    apply (weilContinuous_iff _ _).mpr
    exact QuotientGroup.continuous_mk.comp continuous_subtype_val
  have he := descent p h (weilMap α β k p) U hc
  constructor
  · intro hs
    obtain ⟨r, ⟨hr, er⟩, hu⟩ := he.mp (fun w hw =>
      ⟨(exists_above w).some, (weil_inertia α β p w _).mp (hs hw)⟩)
    refine ⟨r, ⟨hr, ?_, er⟩, fun s h' => hu s ⟨h'.1, h'.2.2⟩⟩
    intro z
    obtain ⟨x, hx⟩ := surjective_map α β ha hb p h z
    exact ⟨restrictW p U x, (DFunLike.congr_fun er x).trans hx⟩
  · rintro ⟨r, ⟨_, _, er⟩, _⟩ w hw
    apply (weil_inertia α β p w (exists_above w).some).mpr
    intro x hx
    rw [← er, MonoidHom.comp_apply, restrict_inertia w p U hw _ x hx, map_one]

open ValuationOrbit

/-- Both quotient coordinates act by the given lift, including on the smaller
splitting field. -/
theorem frobenius_restrict (U : Set (GlobalFunctionFieldPlace k F)) (hv : v ∈ U)
    (r : onOpen k F p U →* common α β) (hr : r.comp (restrictW p U) = weilMap α β k p)
    (A : Above v) (w : weilSubgroup (projection k F p)) (hw : Lifts v A p w) :
    let z := r (frobenius v p U hv h A)
    (∀ x : field (pair α β), (commonEquiv α β ha hb z x).val = w.val x.val) ∧
    (∀ y : field β, (targetEquiv α β hb (QuotientGroup.mk z) y).val = w.val y.val) := by
  rw [← restrict_lift v p h U hv A w hw]
  have he := DFunLike.congr_fun hr w
  change r (restrictW p U w) = jointMap α β w.val at he
  rw [he]
  exact ⟨common_apply α β ha hb w.val, target_apply α β hb w.val⟩

end LFInfra.LocalGlobalWild.FunctionFieldSplitting
end
