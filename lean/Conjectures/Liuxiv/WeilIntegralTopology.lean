import Conjectures.Liuxiv.WeilContinuousExtension
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Instances.Int

/-!
# The integral topology and inertia quotients of a Weil group

Liu v2, Set-up 2.1(1),(6) and p. 391. The degree coordinate is discrete.
Only the geometric kernel receives its original subspace topology.
-/

namespace Liuxiv.WeilIntegralTopology

open WeilGroupDegree WeilContinuousExtension Multiplicative Topology

variable {Γ Λ H : Type*} [Group Γ] [Group Λ] [Group H]
  (c : Γ →* Multiplicative ProfiniteInt)

def graph : Subgroup (Γ × Multiplicative ℤ) := {
  carrier := {x | (c x.1).toAdd = (x.2.toAdd : ProfiniteInt)}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change (c (a.1 * b.1)).toAdd = ((a.2 * b.2).toAdd : ProfiniteInt)
    rw [map_mul, toAdd_mul, toAdd_mul, Int.cast_add, show (c a.1).toAdd = _ from ha,
      show (c b.1).toAdd = _ from hb]
  inv_mem' := by
    intro a ha
    change (c a.1⁻¹).toAdd = ((a.2⁻¹).toAdd : ProfiniteInt)
    rw [map_inv, toAdd_inv, toAdd_inv, Int.cast_neg, show (c a.1).toAdd = _ from ha] }

def forget : graph c →* Γ := (MonoidHom.fst _ _).comp (graph c).subtype

def degree : graph c →* Multiplicative ℤ := (MonoidHom.snd _ _).comp (graph c).subtype

theorem degree_relation (x : graph c) :
    (c (forget c x)).toAdd = ((degree c x).toAdd : ProfiniteInt) := x.property

theorem forget_injective : Function.Injective (forget c) := by
  intro x y h
  refine Subtype.ext (Prod.ext h (toAdd.injective (intCast_injective ?_)))
  change ((degree c x).toAdd : ProfiniteInt) = ((degree c y).toAdd : ProfiniteInt)
  rw [← degree_relation, ← degree_relation, h]

noncomputable def integralEquiv : graph c ≃* weilSubgroup c := {
  toFun := fun x => ⟨forget c x, _, degree_relation c x⟩
  invFun := fun w => ⟨(w.val, ofAdd (degInt c w)), (intCast_degInt c w).symm⟩
  left_inv := fun _ => forget_injective c rfl
  right_inv := fun _ => rfl
  map_mul' := fun _ _ => rfl }

theorem degree_integralEquiv (x : graph c) :
    degInt c (integralEquiv c x) = (degree c x).toAdd := degInt_unique c _ (degree_relation c x).symm

def geometric : c.ker →* graph c := MonoidHom.mk' (fun x : c.ker => (⟨(x.val, 1), by
    change (c x.val).toAdd = ((1 : Multiplicative ℤ).toAdd : ProfiniteInt)
    rw [MonoidHom.mem_ker.mp x.property, toAdd_one, toAdd_one, Int.cast_zero]⟩ : graph c))
    (fun _ _ => Subtype.ext (Prod.ext rfl (one_mul _).symm))

theorem integralEquiv_geometric (x : c.ker) :
    integralEquiv c (geometric c x) = geom c x := rfl

theorem range_geometric :
    Set.range (geometric c) = (degree c) ⁻¹' {1} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rfl
  · intro hx
    change degree c x = 1 at hx
    have h : forget c x ∈ c.ker := by
      rw [MonoidHom.mem_ker]
      apply toAdd.injective
      rw [degree_relation, hx, toAdd_one, Int.cast_zero, toAdd_one]
    exact ⟨⟨_, h⟩, forget_injective c rfl⟩

variable [TopologicalSpace Γ]

theorem continuous_forget : Continuous (forget c) := continuous_fst.comp continuous_subtype_val

theorem continuous_degree : Continuous (degree c) := continuous_snd.comp continuous_subtype_val

theorem continuous_geometric : Continuous (geometric c) := (continuous_subtype_val.prodMk continuous_const).subtype_mk _

theorem openEmbedding_geometric : IsOpenEmbedding (geometric c) := by
  refine ⟨IsEmbedding.of_comp (continuous_geometric c) (continuous_forget c)
    IsEmbedding.subtypeVal, ?_⟩
  rw [range_geometric]
  exact (isOpen_discrete _).preimage (continuous_degree c)

variable [IsTopologicalGroup Γ] [TopologicalSpace H] [IsTopologicalGroup H]

theorem continuous_iff_geometric (r : graph c →* H) :
    Continuous r ↔ Continuous (r.comp (geometric c)) := by
  refine ⟨fun h => h.comp (continuous_geometric c), fun h => ?_⟩
  apply continuous_of_continuousAt_one
  have ht := (openEmbedding_geometric c).continuousAt_iff (g := r) (x := 1) |>.mp h.continuousAt
  rwa [map_one] at ht

theorem continuous_iff_geom (r : weilSubgroup c →* H) :
    Continuous (r.comp (integralEquiv c).toMonoidHom) ↔ Continuous (r.comp (geom c)) := continuous_iff_geometric c _

section Maps

variable (d : Λ →* Multiplicative ProfiniteInt) (q : Γ →* Λ) (hq : d.comp q = c)

section Algebra

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ]

def integralMap : weilSubgroup c →* weilSubgroup d := MonoidHom.mk' (fun w : weilSubgroup c => (⟨q w.val, by
    obtain ⟨n, hn⟩ := w.property
    exact ⟨n, by rw [← MonoidHom.comp_apply, hq, hn]⟩⟩ : weilSubgroup d))
    (fun x y => Subtype.ext (map_mul q x.val y.val))

theorem degree_integralMap (x : weilSubgroup c) :
    degInt d (integralMap c d q hq x) = degInt c x := by
  apply degInt_unique
  change (degInt c x : ProfiniteInt) = (d (q x.val)).toAdd
  rw [← MonoidHom.comp_apply, hq, intCast_degInt]

theorem surjective_integralMap (hs : Function.Surjective q) :
    Function.Surjective (integralMap c d q hq) := by
  intro y
  obtain ⟨x, hx⟩ := hs y.val
  have hw : x ∈ weilSubgroup c := by
    obtain ⟨n, hn⟩ := y.property
    exact ⟨n, by rw [← hq, MonoidHom.comp_apply, hx, hn]⟩
  exact ⟨⟨x, hw⟩, Subtype.ext hx⟩

def kernelMap : c.ker →* d.ker := MonoidHom.mk' (fun w : c.ker => (⟨q w.val, by
    rw [MonoidHom.mem_ker, ← MonoidHom.comp_apply, hq]
    exact w.property⟩ : d.ker)) (fun x y => Subtype.ext (map_mul q x.val y.val))

theorem surjective_kernelMap (hs : Function.Surjective q) :
    Function.Surjective (kernelMap c d q hq) := by
  intro y
  obtain ⟨x, hx⟩ := hs y.val
  have hw : x ∈ c.ker := by
    rw [MonoidHom.mem_ker, ← hq, MonoidHom.comp_apply, hx]
    exact y.property
  exact ⟨⟨x, hw⟩, Subtype.ext hx⟩

end Algebra

def WeilContinuous (r : weilSubgroup c →* H) : Prop := Continuous (r.comp (integralEquiv c).toMonoidHom)

theorem weilContinuous_iff (r : weilSubgroup c →* H) :
    WeilContinuous c r ↔ Continuous (r.comp (geom c)) := continuous_iff_geom c r

variable [TopologicalSpace Λ] [IsTopologicalGroup Λ]
  [CompactSpace Γ] [T2Space Λ]

theorem continuous_pullback_iff (hc : ContinuousResidues c)
    (hcont : Continuous q) (hs : Function.Surjective q) (r : weilSubgroup d →* H) :
    WeilContinuous c (r.comp (integralMap c d q hq)) ↔ WeilContinuous d r := by
  have : CompactSpace c.ker := isCompact_iff_compactSpace.mp (closed_ker c hc).isCompact
  have h : Continuous (kernelMap c d q hq) :=
    (hcont.comp continuous_subtype_val).subtype_mk _
  have hquot := h.isClosedMap.isQuotientMap h (surjective_kernelMap c d q hq hs)
  rw [weilContinuous_iff, weilContinuous_iff]
  exact (hquot.continuous_iff (g := r.comp (geom d))).symm

theorem existsUnique_descent (hc : ContinuousResidues c)
    (hcont : Continuous q) (hs : Function.Surjective q) (r : weilSubgroup c →* H)
    (hr : WeilContinuous c r) :
    (∃! s : weilSubgroup d →* H, WeilContinuous d s ∧
      s.comp (integralMap c d q hq) = r) ↔ (integralMap c d q hq).ker ≤ r.ker := by
  let f := integralMap c d q hq
  have hf : Function.Surjective f := surjective_integralMap c d q hq hs
  constructor
  · rintro ⟨s, ⟨_, he⟩, _⟩
    intro x hx
    rw [MonoidHom.mem_ker, ← he, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx, map_one]
  · intro hk
    let e := MonoidHom.liftOfSurjective (G₃ := H) f hf
    let s := e ⟨r, hk⟩
    have he : s.comp f = r := congrArg Subtype.val (e.symm_apply_apply ⟨r, hk⟩)
    refine ⟨s, ⟨(continuous_pullback_iff c d q hq hc hcont hs s).mp ?_, he⟩, ?_⟩
    · change WeilContinuous c (s.comp f)
      rwa [he]
    · rintro t ⟨_, ht⟩
      apply MonoidHom.ext
      intro y
      obtain ⟨x, rfl⟩ := hf y
      exact DFunLike.congr_fun (ht.trans he.symm) x

end Maps

section Inertia

variable {P : Type*} (I : P → Subgroup Γ) (U : Set P)

def inertiaClosure : Subgroup Γ := (Subgroup.normalClosure (⋃ v ∈ U, (I v : Set Γ))).topologicalClosure

instance normal_inertiaClosure : (inertiaClosure I U).Normal := Subgroup.is_normal_topologicalClosure _

theorem closed_inertiaClosure : IsClosed (inertiaClosure I U : Set Γ) := Subgroup.isClosed_topologicalClosure _

theorem inertia_le (v : P) (hv : v ∈ U) : I v ≤ inertiaClosure I U := by
  intro x hx
  apply Subgroup.le_topologicalClosure
  apply Subgroup.subset_normalClosure
  exact Set.mem_iUnion₂.mpr ⟨v, hv, hx⟩

theorem inertiaClosure_le {N : Subgroup Γ} [N.Normal] (hN : IsClosed (N : Set Γ))
    (h : ∀ v ∈ U, I v ≤ N) : inertiaClosure I U ≤ N := by
  apply Subgroup.topologicalClosure_minimal _ _ hN
  apply Subgroup.normalClosure_le_normal
  intro x hx
  obtain ⟨v, hv, hi⟩ := Set.mem_iUnion₂.mp hx
  exact h v hv hi

def geometricKernel (r : weilSubgroup c →* H) : Subgroup Γ := (r.comp (geom c)).ker.map c.ker.subtype

theorem geometricKernel_closed [T2Space H] (hc : ContinuousResidues c)
    (r : weilSubgroup c →* H) (hr : WeilContinuous c r) :
    IsClosed (geometricKernel c r : Set Γ) := by
  have h : IsClosed ((r.comp (geom c)).ker : Set c.ker) :=
    isClosed_eq ((weilContinuous_iff c r).mp hr) continuous_const
  exact (closed_ker c hc).isClosedMap_subtype_val _ h

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] [TopologicalSpace H] [IsTopologicalGroup H] in
theorem mem_geometricKernel_iff (r : weilSubgroup c →* H) (x : weilSubgroup c) :
    x.val ∈ geometricKernel c r ↔ c x.val = 1 ∧ r x = 1 := by
  constructor
  · intro hx
    obtain ⟨y, hy, he⟩ := Subgroup.mem_map.mp hx
    have h : geom c y = x := Subtype.ext he
    exact ⟨he ▸ (show c (c.ker.subtype y) = 1 from y.property),
      h ▸ (show r (geom c y) = 1 from hy)⟩
  · rintro ⟨h, he⟩
    exact Subgroup.mem_map.mpr ⟨⟨x.val, h⟩, he, rfl⟩

theorem geometricKernel_normal [T2Space H] (hc : ContinuousResidues c)
    (hd : DenseRange (fun w : weilSubgroup c => w.val))
    (r : weilSubgroup c →* H) (hr : WeilContinuous c r) :
    (geometricKernel c r).Normal := by
  constructor
  intro x hx g
  refine hd.induction_on (p := fun z => z * x * z⁻¹ ∈ geometricKernel c r) g ?_ ?_
  · exact (geometricKernel_closed c hc r hr).preimage
      ((continuous_id.mul continuous_const).mul continuous_id.inv)
  intro w
  obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
  apply (mem_geometricKernel_iff c r (w * geom c y * w⁻¹)).mpr
  constructor
  · change c (w.val * y.val * w.val⁻¹) = 1
    rw [map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp y.property, mul_one, mul_inv_cancel]
  · rw [map_mul, map_mul, map_inv, show r (geom c y) = 1 from hy, mul_one, mul_inv_cancel]

def quotientDegree (hc : ContinuousResidues c) (hi : ∀ v ∈ U, I v ≤ c.ker) :
    (Γ ⧸ inertiaClosure I U) →* Multiplicative ProfiniteInt := QuotientGroup.lift _ c (inertiaClosure_le I U (closed_ker c hc) hi)

theorem quotientDegree_comp (hc : ContinuousResidues c) (hi : ∀ v ∈ U, I v ≤ c.ker) :
    (quotientDegree c I U hc hi).comp (QuotientGroup.mk' (inertiaClosure I U)) = c := rfl

def restrictToOpen (hc : ContinuousResidues c) (hi : ∀ v ∈ U, I v ≤ c.ker) :
    weilSubgroup c →* weilSubgroup (quotientDegree c I U hc hi) := integralMap c _ _ (quotientDegree_comp c I U hc hi)

theorem restrictToOpen_surjective (hc : ContinuousResidues c)
    (hi : ∀ v ∈ U, I v ≤ c.ker) :
    Function.Surjective (restrictToOpen c I U hc hi) := surjective_integralMap c _ _ (quotientDegree_comp c I U hc hi)
    (QuotientGroup.mk'_surjective _)

theorem ker_restrictToOpen (hc : ContinuousResidues c)
    (hi : ∀ v ∈ U, I v ≤ c.ker) (x : weilSubgroup c) :
    x ∈ (restrictToOpen c I U hc hi).ker ↔ x.val ∈ inertiaClosure I U := by
  rw [MonoidHom.mem_ker, Subtype.ext_iff]
  exact QuotientGroup.eq_one_iff x.val

theorem unramified_iff_descends [CompactSpace Γ] [T2Space H]
    (hc : ContinuousResidues c) (hi : ∀ v ∈ U, I v ≤ c.ker)
    (hd : DenseRange (fun w : weilSubgroup c => w.val))
    (r : weilSubgroup c →* H) (hr : WeilContinuous c r) :
    (∀ v ∈ U, ∀ w : weilSubgroup c, w.val ∈ I v → r w = 1) ↔
      ∃! s : weilSubgroup (quotientDegree c I U hc hi) →* H,
        WeilContinuous _ s ∧ s.comp (restrictToOpen c I U hc hi) = r := by
  have : IsClosed (inertiaClosure I U : Set Γ) := closed_inertiaClosure I U
  have hq : Continuous (QuotientGroup.mk' (inertiaClosure I U)) := continuous_quot_mk
  rw [restrictToOpen, existsUnique_descent c _ _ (quotientDegree_comp c I U hc hi) hc
    hq (QuotientGroup.mk'_surjective (inertiaClosure I U)) r hr]
  constructor
  · intro h
    have := geometricKernel_normal c hc hd r hr
    have hle : inertiaClosure I U ≤ geometricKernel c r := by
      apply inertiaClosure_le I U (geometricKernel_closed c hc r hr)
      intro v hv x hx
      let y : c.ker := ⟨x, hi v hv hx⟩
      exact Subgroup.mem_map.mpr ⟨y, h v hv (geom c y) hx, rfl⟩
    intro w hw
    exact ((mem_geometricKernel_iff c r w).mp
      (hle ((ker_restrictToOpen c I U hc hi w).mp hw))).2
  · intro h v hv w hw
    exact h ((ker_restrictToOpen c I U hc hi w).mpr (inertia_le I U v hv hw))

end Inertia

end Liuxiv.WeilIntegralTopology
