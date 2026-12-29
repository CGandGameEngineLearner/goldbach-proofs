import Mathlib

/-!
# Finite sets of places and levels in a restricted product

Splitting off finitely many places works for noncommutative groups in
independent universes. In the topology statements only the local subgroups
need to be open. A tail contained in an open subgroup does not need even
this hypothesis.
-/

open Filter RestrictedProduct
open scoped RestrictedProduct

universe u v

namespace Liuxiv.RestrictedProductLevelSplit

variable {ι : Type u} {G : ι → Type v} [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))

/-- Projection to the places outside a set. -/
private def outside (S : Set ι) (x : Πʳ i, [G i, K i]) :
    Πʳ i : {i : ι // i ∉ S}, [G i.val, K i.val] :=
  ⟨fun i => x i.val, Subtype.val_injective.tendsto_cofinite.eventually x.property⟩

/-- A bound off a finite set in the complement gives a bound off a finite set
in the entire index type. -/
private theorem extend_eventually (S : Set ι) (hS : S.Finite) (p : ι → Prop)
    (h : ∀ᶠ i : {i // i ∉ S} in cofinite, p i.val) : ∀ᶠ i in cofinite, p i := by
  rw [eventually_cofinite] at h ⊢
  refine (hS.union (h.image Subtype.val)).subset ?_
  intro i hi
  by_cases hs : i ∈ S
  · exact Or.inl hs
  · exact Or.inr ⟨⟨i,hs⟩,hi,rfl⟩

/-- Join a tuple at finitely many places to a restricted tuple away from them. -/
private def joinPlaces (S : Set ι) [DecidablePred (· ∈ S)] (hS : S.Finite)
    (x : (∀ i : S, G i.val) × Πʳ i : {i : ι // i ∉ S}, [G i.val, K i.val]) :
    Πʳ i, [G i, K i] :=
  ⟨fun i => if h : i ∈ S then x.1 ⟨i,h⟩ else x.2 ⟨i,h⟩, by
    apply extend_eventually S hS
    filter_upwards [x.2.property] with i hi
    rw [dite_eq_right i.property]
    exact hi⟩

/-- Split off the unrestricted factors indexed by a finset. -/
noncomputable def splitFinsetMulEquiv (S : Finset ι) :
    (Πʳ i, [G i, K i]) ≃* ((∀ i : S, G i.val) ×
      Πʳ i : {i : ι // i ∉ S}, [G i.val, K i.val]) := by
  classical
  exact
    { toFun := fun x => (fun i => x i.val, outside K S x)
      invFun := joinPlaces K S S.finite_toSet
      left_inv := by
        intro x
        apply RestrictedProduct.ext
        intro i
        change (if _h : i ∈ (S : Set ι) then x i else x i) = x i
        split <;> rfl
      right_inv := by
        intro x
        refine Prod.ext (funext fun i => ?_) (RestrictedProduct.ext _ _ fun i => ?_)
        · exact dite_eq_left i.property
        · exact dite_eq_right i.property
      map_mul' := fun _ _ => rfl }

@[simp] theorem splitFinsetMulEquiv_fst_apply (S : Finset ι)
    (x : Πʳ i, [G i, K i]) (i : S) :
    (splitFinsetMulEquiv K S x).1 i = x i.val := rfl

@[simp] theorem splitFinsetMulEquiv_snd_apply (S : Finset ι)
    (x : Πʳ i, [G i, K i]) (i : {i : ι // i ∉ S}) :
    (splitFinsetMulEquiv K S x).2 i = x i.val := rfl

theorem splitFinsetMulEquiv_symm_apply_of_mem (S : Finset ι)
    (z : (∀ i : S, G i.val) × Πʳ i : {i : ι // i ∉ S}, [G i.val, K i.val])
    {i : ι} (hi : i ∈ S) : (splitFinsetMulEquiv K S).symm z i = z.1 ⟨i,hi⟩ := by
  have e := (splitFinsetMulEquiv K S).apply_symm_apply z
  exact congrArg (fun a => a.1 ⟨i,hi⟩) e

theorem splitFinsetMulEquiv_symm_apply_of_notMem (S : Finset ι)
    (z : (∀ i : S, G i.val) × Πʳ i : {i : ι // i ∉ S}, [G i.val, K i.val])
    {i : ι} (hi : i ∉ S) : (splitFinsetMulEquiv K S).symm z i = z.2 ⟨i,hi⟩ := by
  have e := (splitFinsetMulEquiv K S).apply_symm_apply z
  exact congrArg (fun a => a.2 ⟨i,hi⟩) e

section Place
variable [DecidableEq ι]

/-- Separate the factor at a single place. -/
def splitPlaceMulEquiv (u : ι) :
    (Πʳ i, [G i, K i]) ≃* (G u × Πʳ i : {i : ι // i ≠ u}, [G i.val, K i.val]) where
  toFun x := (x u, outside K {u} x)
  invFun z := joinPlaces K {u} (Set.finite_singleton u)
    (fun i => Pi.mulSingle u z.1 i.val, z.2)
  left_inv := by
    intro x
    apply RestrictedProduct.ext
    intro i
    by_cases e : i = u
    · subst i
      exact (dite_eq_left (Set.mem_singleton u)).trans (Pi.mulSingle_eq_same u _)
    · exact dite_eq_right (show i ∉ ({u} : Set ι) from e)
  right_inv := by
    intro z
    refine Prod.ext ?_ (RestrictedProduct.ext _ _ fun i => ?_)
    · exact (dite_eq_left (Set.mem_singleton u)).trans (Pi.mulSingle_eq_same u _)
    · exact dite_eq_right (show i.val ∉ ({u} : Set ι) from i.property)
  map_mul' _ _ := rfl

@[simp] theorem splitPlaceMulEquiv_fst_apply (u : ι) (x : Πʳ i, [G i, K i]) :
    (splitPlaceMulEquiv K u x).1 = x u := rfl

@[simp] theorem splitPlaceMulEquiv_snd_apply (u : ι) (x : Πʳ i, [G i, K i])
    (i : {i : ι // i ≠ u}) : (splitPlaceMulEquiv K u x).2 i = x i.val := rfl

@[simp] theorem splitPlaceMulEquiv_symm_apply_same (u : ι)
    (z : G u × Πʳ i : {i : ι // i ≠ u}, [G i.val, K i.val]) :
    (splitPlaceMulEquiv K u).symm z u = z.1 :=
  congrArg Prod.fst ((splitPlaceMulEquiv K u).apply_symm_apply z)

theorem splitPlaceMulEquiv_symm_apply_of_ne (u : ι)
    (z : G u × Πʳ i : {i : ι // i ≠ u}, [G i.val, K i.val])
    {i : ι} (hi : i ≠ u) : (splitPlaceMulEquiv K u).symm z i = z.2 ⟨i,hi⟩ := by
  have e := (splitPlaceMulEquiv K u).apply_symm_apply z
  exact congrArg (fun a => a.2 ⟨i,hi⟩) e

/-- Insert the identity at the omitted coordinate. -/
def awayPlaceHom (u : ι) :
    (Πʳ i : {i : ι // i ≠ u}, [G i.val, K i.val]) →* (Πʳ i, [G i, K i]) :=
  (splitPlaceMulEquiv K u).symm.toMonoidHom.comp (MonoidHom.inr _ _)

theorem eq_mulSingle_mul_awayPlace (u : ι) (x : Πʳ i, [G i, K i]) :
    x = mulSingleMonoidHom K u (splitPlaceMulEquiv K u x).1 *
      awayPlaceHom K u (splitPlaceMulEquiv K u x).2 := by
  apply RestrictedProduct.ext
  intro i
  change x i = mulSingle K u (x u) i * (splitPlaceMulEquiv K u).symm
    (1,(splitPlaceMulEquiv K u x).2) i
  by_cases h : i = u
  · subst i
    rw [mulSingle_eq_same, splitPlaceMulEquiv_symm_apply_same, mul_one]
  · rw [mulSingle_eq_of_ne K _ h, splitPlaceMulEquiv_symm_apply_of_ne K u _ h,one_mul]
    rfl

theorem commute_mulSingle_of_ne {u v : ι} (huv : u ≠ v) (g : G u) (h : G v) :
    Commute (mulSingleMonoidHom K u g) (mulSingleMonoidHom K v h) := by
  apply RestrictedProduct.ext
  intro i
  change mulSingle K u g i * mulSingle K v h i = mulSingle K v h i * mulSingle K u g i
  by_cases e : i = u
  · subst i
    simp only [mulSingle_eq_of_ne K h huv,mul_one,one_mul]
  · simp only [mulSingle_eq_of_ne K g e,mul_one,one_mul]

end Place

section Topology

variable [∀ i, TopologicalSpace (G i)]

private theorem continuous_outside (S : Set ι) : Continuous (outside K S) :=
  RestrictedProduct.mapAlong_continuous G (fun i : {i // i ∉ S} => G i.val)
    (𝓕₁ := cofinite) (𝓕₂ := cofinite) (A₁ := fun i => K i) (A₂ := fun i => K i.val)
    Subtype.val Subtype.val_injective.tendsto_cofinite (fun _ => id)
    (.of_forall fun _ => Set.mapsTo_id _) (fun _ => continuous_id)

/-- A uniform finite exceptional set lets us use a single principal stage. -/
private theorem continuous_of_uniform {X : Type*} [TopologicalSpace X]
    (f : X → Πʳ i, [G i, K i]) (hf : ∀ i, Continuous fun x => f x i)
    (hu : ∀ᶠ i in cofinite, ∀ x, f x i ∈ K i) : Continuous f := by
  let T := {i | ∀ x, f x i ∈ K i}
  have hT : cofinite ≤ 𝓟 T := le_principal_iff.mpr hu
  let g : X → Πʳ i, [G i, K i]_[𝓟 T] :=
    fun x => ⟨fun i => f x i, eventually_principal.mpr fun _ hi => hi x⟩
  have hg : Continuous g := RestrictedProduct.continuous_rng_of_principal.mpr (continuous_pi hf)
  exact (RestrictedProduct.continuous_inclusion hT).comp hg

/-- The inverse of a splitting is continuous on each principal stage,
uniformly in the unrestricted coordinates. -/
private theorem continuous_assembly (S : Set ι) (hS : S.Finite)
    (ho : ∀ i, IsOpen (K i : Set (G i)))
    {Y : Type*} [TopologicalSpace Y]
    (f : Y × (Πʳ i : {i // i ∉ S}, [G i.val, K i.val]) → Πʳ i, [G i, K i])
    (hin : ∀ i ∈ S, Continuous fun x => f x i)
    (hout : ∀ x, ∀ (i : {i // i ∉ S}), f x i.val = x.2 i) : Continuous f := by
  apply (RestrictedProduct.continuous_dom_prod_left (fun i => ho i.val)).mpr
  intro T hT
  apply continuous_of_uniform
  · intro i
    by_cases hi : i ∈ S
    · exact (hin i hi).comp (continuous_id.prodMap (RestrictedProduct.continuous_inclusion hT))
    · simp_rw [Function.comp_apply,show ∀ x, f x i = x.2 ⟨i,hi⟩ from fun x => hout x ⟨i,hi⟩]
      exact (RestrictedProduct.continuous_eval (⟨i,hi⟩ : {i // i ∉ S})).comp
        ((RestrictedProduct.continuous_inclusion hT).comp continuous_snd)
  · apply extend_eventually S hS
    filter_upwards [le_principal_iff.mp hT] with i hi
    intro x
    rw [Function.comp_apply,hout]
    exact eventually_principal.mp x.2.property i hi

variable [hKopen : Fact (∀ i, IsOpen (K i : Set (G i)))]

/-- The finite-place equivalence is a homeomorphism for open reference groups. -/
noncomputable def splitFinsetHomeomorph (S : Finset ι) :
    (Πʳ i, [G i, K i]) ≃ₜ ((∀ i : S, G i.val) ×
      Πʳ i : {i : ι // i ∉ S}, [G i.val, K i.val]) where
  toEquiv := (splitFinsetMulEquiv K S).toEquiv
  continuous_toFun := (continuous_pi fun i => RestrictedProduct.continuous_eval i.val).prodMk
    (continuous_outside K S)
  continuous_invFun := by
    apply continuous_assembly K S S.finite_toSet hKopen.out (splitFinsetMulEquiv K S).symm
    · intro i hi
      simp_rw [splitFinsetMulEquiv_symm_apply_of_mem K S _ hi]
      exact (continuous_apply (⟨i,hi⟩ : S)).comp continuous_fst
    · exact fun z i => splitFinsetMulEquiv_symm_apply_of_notMem K S z i.property

variable [DecidableEq ι]

/-- Topological splitting at one specified place. -/
def splitPlaceHomeomorph (u : ι) :
    (Πʳ i, [G i, K i]) ≃ₜ (G u × Πʳ i : {i : ι // i ≠ u}, [G i.val, K i.val]) where
  toEquiv := (splitPlaceMulEquiv K u).toEquiv
  continuous_toFun := (RestrictedProduct.continuous_eval u).prodMk (continuous_outside K {u})
  continuous_invFun := by
    apply continuous_assembly K {u} (Set.finite_singleton _) hKopen.out (splitPlaceMulEquiv K u).symm
    · intro i hi
      obtain rfl : i = u := hi
      refine continuous_fst.congr ?_
      intro z
      exact (splitPlaceMulEquiv_symm_apply_same K i z).symm
    · exact fun z i => splitPlaceMulEquiv_symm_apply_of_ne K u z i.property

omit hKopen in
/-- Local factors carry their original topology even without an openness assumption. -/
theorem isEmbedding_mulSingle_of_topology (u : ι) :
    Topology.IsEmbedding (mulSingleMonoidHom K u) := by
  have cont : Continuous (mulSingleMonoidHom K u) := by
    apply continuous_of_uniform
    · intro i
      change Continuous fun g => mulSingle K u g i
      by_cases e : i = u
      · subst i
        simp_rw [mulSingle_eq_same]
        exact continuous_id
      · simp_rw [fun g => mulSingle_eq_of_ne K g e]
        exact continuous_const
    · filter_upwards [eventually_cofinite_ne u] with i hi
      intro g
      change mulSingle K u g i ∈ K i
      rw [mulSingle_eq_of_ne K _ hi]
      exact (K i).one_mem
  refine Topology.IsEmbedding.of_comp cont (RestrictedProduct.continuous_eval u) ?_
  change Topology.IsEmbedding (fun g => mulSingle K u g u)
  simp_rw [mulSingle_eq_same]
  exact .id

/-- A local factor is embedded in the split topological product. -/
theorem isEmbedding_mulSingle (u : ι) :
    Topology.IsEmbedding (mulSingleMonoidHom K u) := by
  let e := splitPlaceHomeomorph K u
  have c := (isEmbedding_mulSingle_of_topology K u).continuous
  refine Topology.IsEmbedding.of_comp c (e.continuous.fst) ?_
  change Topology.IsEmbedding (fun g => mulSingle K u g u)
  simp_rw [mulSingle_eq_same]
  exact .id

end Topology

/-- Impose a joint subgroup condition on the finite block and the standard
reference group at each remaining place. -/
def productLevel (S : Finset ι) (J : Subgroup (∀ i : S, G i.val)) :
    Subgroup (Πʳ i, [G i, K i]) where
  carrier := {x | (fun i : S => x i.val) ∈ J ∧ ∀ i, i ∉ S → x i ∈ K i}
  one_mem' := ⟨J.one_mem, fun i _ => (K i).one_mem⟩
  mul_mem' := fun ha hb => ⟨J.mul_mem ha.1 hb.1,
    fun i hi => (K i).mul_mem (ha.2 i hi) (hb.2 i hi)⟩
  inv_mem' := fun ha => ⟨J.inv_mem ha.1, fun i hi => (K i).inv_mem (ha.2 i hi)⟩

theorem mem_productLevel {S : Finset ι} {J : Subgroup (∀ i : S, G i.val)}
    {x : Πʳ i, [G i, K i]} : x ∈ productLevel K S J ↔
    (fun i : S => x i.val) ∈ J ∧ ∀ i, i ∉ S → x i ∈ K i := Iff.rfl

/-- The standard product, with value one prescribed throughout the finite block. -/
def tailLevel (S : Finset ι) : Subgroup (Πʳ i, [G i, K i]) :=
  productLevel K S ⊥

/-- The product of all the reference subgroups. -/
def fullLevel : Subgroup (Πʳ i, [G i, K i]) :=
  productLevel K ∅ ⊤

theorem mem_fullLevel {x : Πʳ i, [G i, K i]} :
    x ∈ fullLevel K ↔ ∀ i, x i ∈ K i :=
  ⟨fun hx i => hx.2 i (Finset.notMem_empty i), fun h => ⟨Subgroup.mem_top _,fun i _ => h i⟩⟩

/-- The tuples representing members of a product level. -/
noncomputable def productLevelMulEquiv (S : Finset ι) (J : Subgroup (∀ i : S, G i.val)) :
    productLevel K S J ≃* (J × (∀ i : {i : ι // i ∉ S}, K i.val)) where
  toFun x := (⟨fun i => x.val i.val,x.property.1⟩,
    fun i => ⟨x.val i.val,x.property.2 i.val i.property⟩)
  invFun y :=
    ⟨(splitFinsetMulEquiv K S).symm (y.1.val, RestrictedProduct.structureMap
        (fun i : {i : ι // i ∉ S} => G i.val) (fun i => K i.val) cofinite y.2), by
      rw [mem_productLevel]
      constructor
      · change (splitFinsetMulEquiv K S ((splitFinsetMulEquiv K S).symm _)).1 ∈ J
        rw [MulEquiv.apply_symm_apply]
        exact y.1.property
      · intro i hi
        rw [splitFinsetMulEquiv_symm_apply_of_notMem K S _ hi]
        exact (y.2 ⟨i,hi⟩).property⟩
  left_inv := by
    intro x
    apply Subtype.ext
    exact (splitFinsetMulEquiv K S).symm_apply_apply x.val
  right_inv := by
    intro y
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst ((splitFinsetMulEquiv K S).apply_symm_apply
        (y.1.val, RestrictedProduct.structureMap
          (fun i : {i : ι // i ∉ S} => G i.val) (fun i => K i.val) cofinite y.2))
    · funext i
      apply Subtype.ext
      exact splitFinsetMulEquiv_symm_apply_of_notMem K S
        (y.1.val, RestrictedProduct.structureMap
          (fun i : {i : ι // i ∉ S} => G i.val) (fun i => K i.val) cofinite y.2) i.property
  map_mul' _ _ := rfl

section LevelTopology

variable [∀ i, TopologicalSpace (G i)]

/-- Only the topology on the product of reference groups is needed here. -/
theorem exists_tailLevel_le_of_isOpen (L : Subgroup (Πʳ i, [G i, K i]))
    (hL : IsOpen (L : Set (Πʳ i, [G i, K i]))) : ∃ S : Finset ι, tailLevel K S ≤ L := by
  let e := RestrictedProduct.structureMap G (fun i => K i) cofinite
  have ce : Continuous e := RestrictedProduct.isEmbedding_structureMap.continuous
  have one : (1 : ∀ i, K i) ∈ e ⁻¹' (L : Set _) := L.one_mem
  obtain ⟨S,u,atOne,sub⟩ := isOpen_pi_iff.mp (hL.preimage ce) _ one
  refine ⟨S,?_⟩
  intro x hx
  have fixed : (fun i : S => x i.val) = 1 := (Subgroup.mem_bot.mp hx.1)
  have mid (i : ι) (hi : i ∈ S) : x i = 1 := congrFun fixed ⟨i,hi⟩
  have hxK (i) : x i ∈ K i := by
    by_cases h : i ∈ S
    · rw [mid i h]
      exact (K i).one_mem
    exact hx.2 i h
  let y : ∀ i, K i := fun i => ⟨x i,hxK i⟩
  have hy : y ∈ (S : Set ι).pi u := by
    intro i hi
    have h : y i = 1 := Subtype.ext (mid i hi)
    rw [h]
    exact (atOne i hi).2
  exact sub hy

variable [hKopen : Fact (∀ i, IsOpen (K i : Set (G i)))]

/-- Product topology on a level, allowing a non-product subgroup on its finite block. -/
noncomputable def productLevelHomeomorph (S : Finset ι) (J : Subgroup (∀ i : S, G i.val)) :
    productLevel K S J ≃ₜ (J × (∀ i : {i : ι // i ∉ S}, K i.val)) where
  toEquiv := (productLevelMulEquiv K S J).toEquiv
  continuous_toFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact (splitFinsetHomeomorph K S).continuous.comp continuous_subtype_val |>.fst
    · apply continuous_pi
      intro i
      apply Continuous.subtype_mk
      exact (RestrictedProduct.continuous_eval i.val).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (splitFinsetHomeomorph K S).symm.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (RestrictedProduct.isEmbedding_structureMap.continuous.comp continuous_snd))

theorem isOpen_productLevel (S : Finset ι) (J : Subgroup (∀ i : S, G i.val))
    (hJ : IsOpen (J : Set (∀ i : S, G i.val))) :
    IsOpen (productLevel K S J : Set (Πʳ i, [G i, K i])) := by
  have c : Continuous (fun x : Πʳ i, [G i, K i] => fun i : S => x i.val) :=
    continuous_pi fun i => RestrictedProduct.continuous_eval i.val
  exact (hJ.preimage c).inter
    (RestrictedProduct.isOpen_forall_imp_mem (p := fun i => i ∉ S) hKopen.out)

theorem isCompact_productLevel (S : Finset ι) (J : Subgroup (∀ i : S, G i.val))
    (hJ : IsCompact (J : Set (∀ i : S, G i.val)))
    (hKcomp : ∀ i, i ∉ S → IsCompact (K i : Set (G i))) :
    IsCompact (productLevel K S J : Set (Πʳ i, [G i, K i])) := by
  have : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  have : ∀ i : {i : ι // i ∉ S}, CompactSpace (K i.val) :=
    fun i => isCompact_iff_compactSpace.mp (hKcomp i.val i.property)
  exact isCompact_iff_compactSpace.mpr (productLevelHomeomorph K S J).symm.compactSpace

end LevelTopology

/-- The intersection has finite index on the compact side. -/
theorem finite_index_inf_of_isCompact_of_isOpen {H : Type*} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] (L₁ L₂ : Subgroup H)
    (hL₁ : IsCompact (L₁ : Set H)) (hL₂ : IsOpen (L₂ : Set H)) :
    (L₂.subgroupOf L₁).FiniteIndex := by
  have : CompactSpace L₁ := isCompact_iff_compactSpace.mp hL₁
  have ho : IsOpen (L₂.subgroupOf L₁ : Set L₁) := hL₂.preimage continuous_subtype_val
  have : DiscreteTopology (L₁ ⧸ L₂.subgroupOf L₁) := QuotientGroup.discreteTopology ho
  have : Finite (L₁ ⧸ L₂.subgroupOf L₁) := finite_of_compact_of_discrete
  exact Subgroup.finiteIndex_of_finite_quotient

/-- On enlarging a finite block, impose the reference groups on the new places. -/
private def enlargeBlock {S T : Finset ι} (h : S ⊆ T) (J : Subgroup (∀ i : S, G i.val)) :
    Subgroup (∀ i : T, G i.val) where
  carrier := {x | (fun i : S => x ⟨i.val,h i.property⟩) ∈ J ∧
    ∀ i : T, i.val ∉ S → x i ∈ K i.val}
  one_mem' := ⟨J.one_mem, fun i _ => (K i.val).one_mem⟩
  mul_mem' := fun ha hb => ⟨J.mul_mem ha.1 hb.1,
    fun i hi => (K i.val).mul_mem (ha.2 i hi) (hb.2 i hi)⟩
  inv_mem' := fun ha => ⟨J.inv_mem ha.1, fun i hi => (K i.val).inv_mem (ha.2 i hi)⟩

private theorem change_block {S T : Finset ι} (h : S ⊆ T) (J : Subgroup (∀ i : S, G i.val)) :
    productLevel K S J = productLevel K T (enlargeBlock K h J) := by
  apply SetLike.ext
  intro x
  constructor
  · intro hx
    exact ⟨⟨hx.1,fun i hi => hx.2 i.val hi⟩, fun i hi => hx.2 i (mt (@h i) hi)⟩
  · intro hx
    refine ⟨hx.1.1,?_⟩
    intro i hi
    by_cases h' : i ∈ T
    · exact hx.1.2 ⟨i,h'⟩ hi
    exact hx.2 i h'

section Intersection

variable [DecidableEq ι] (S₁ S₂ : Finset ι)
    (J₁ : Subgroup (∀ i : S₁, G i.val)) (J₂ : Subgroup (∀ i : S₂, G i.val))

/-- Local conditions on the union of the two exceptional sets. -/
def productLevelInfFactor : Subgroup (∀ i : (S₁ ∪ S₂ : Finset ι), G i.val) :=
  enlargeBlock K Finset.subset_union_left J₁ ⊓ enlargeBlock K Finset.subset_union_right J₂

theorem productLevel_inf_eq :
    productLevel K S₁ J₁ ⊓ productLevel K S₂ J₂ =
      productLevel K (S₁ ∪ S₂) (productLevelInfFactor K S₁ S₂ J₁ J₂) := by
  rw [change_block K (show S₁ ⊆ S₁ ∪ S₂ from Finset.subset_union_left) J₁,
      change_block K (show S₂ ⊆ S₁ ∪ S₂ from Finset.subset_union_right) J₂]
  apply SetLike.ext
  intro x
  exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,⟨h.1.2,h.2⟩⟩⟩

theorem mulSingle_mem_productLevel {S : Finset ι} (J : Subgroup (∀ i : S, G i.val))
    {u : ι} (hu : u ∉ S) {g : G u} (hg : g ∈ K u) :
    mulSingleMonoidHom K u g ∈ productLevel K S J := by
  change mulSingle K u g ∈ productLevel K S J
  rw [mem_productLevel]
  constructor
  · have h : (fun i : S => mulSingle K u g i.val) = 1 := by
      funext i
      exact mulSingle_eq_of_ne K g (fun e => hu (e ▸ i.property))
    rw [h]
    exact J.one_mem
  · intro i _
    by_cases e : i = u
    · subst i
      rwa [mulSingle_eq_same]
    rw [mulSingle_eq_of_ne K _ e]
    exact (K i).one_mem

theorem mulSingle_mem_productLevel_inf {u : ι} (hu : u ∉ S₁ ∪ S₂) {g : G u}
    (hg : g ∈ K u) :
    mulSingleMonoidHom K u g ∈ productLevel K S₁ J₁ ⊓ productLevel K S₂ J₂ := by
  rw [productLevel_inf_eq]
  exact mulSingle_mem_productLevel K _ hu hg

end Intersection

section Example

/-- An infinite discrete local group with a nontrivial finite subgroup. -/
abbrev ExGroup (_ : ℕ) := Multiplicative ℤ × Multiplicative (ZMod 2)

/-- Use the discrete topology only within this example. -/
local instance exTopology : TopologicalSpace (Multiplicative ℤ × Multiplicative (ZMod 2)) := ⊥


local instance exDiscrete : DiscreteTopology (Multiplicative ℤ × Multiplicative (ZMod 2)) :=
  ⟨rfl⟩

/-- The two-element factor at each place. -/
def exCompactSubgroup (n : ℕ) : Subgroup (ExGroup n) :=
  (⊥ : Subgroup (Multiplicative ℤ)).prod ⊤

theorem exCompactSubgroup_isCompact (n : ℕ) : IsCompact (exCompactSubgroup n : Set (ExGroup n)) := by
  have sub : (exCompactSubgroup n : Set (ExGroup n)) ⊆
      Set.range (fun k : Multiplicative (ZMod 2) => ((1 : Multiplicative ℤ), k)) := by
    intro p hp
    exact ⟨p.2,Prod.ext (Subgroup.mem_bot.mp hp.1).symm rfl⟩
  exact ((Set.finite_range _).subset sub).isCompact

theorem exCompactSubgroup_isOpen (n : ℕ) : IsOpen (exCompactSubgroup n : Set (ExGroup n)) :=
  isOpen_discrete _

theorem exGroup_not_compact (n : ℕ) : ¬CompactSpace (ExGroup n) := by
  intro h
  have f : Finite (ExGroup n) := finite_of_compact_of_discrete
  have : Finite ℤ := Finite.of_injective
    (fun z : ℤ => ((Multiplicative.ofAdd z,1) : ExGroup n))
    (fun _ _ eq => congrArg (fun p : ExGroup n => p.1.toAdd) eq)
  exact not_finite ℤ

theorem exFullLevel_nontrivial_and_proper :
    fullLevel exCompactSubgroup ≠ ⊥ ∧ fullLevel exCompactSubgroup ≠ ⊤ := by
  let a : ExGroup 0 := (1,Multiplicative.ofAdd 1)
  let b : ExGroup 0 := (Multiplicative.ofAdd 1,1)
  have ha : a ∈ exCompactSubgroup 0 := ⟨Subgroup.mem_bot.mpr rfl,Subgroup.mem_top _⟩
  have na : a ≠ 1 := by decide
  have nb : b ∉ exCompactSubgroup 0 := fun m =>
    (show (1 : ℤ) ≠ 0 by decide) (congrArg Multiplicative.toAdd (Subgroup.mem_bot.mp m.1))
  constructor
  · intro h
    have hm : mulSingle exCompactSubgroup 0 a ∈ fullLevel exCompactSubgroup :=
      mulSingle_mem_productLevel exCompactSubgroup ⊤ (Finset.notMem_empty 0) ha
    rw [h,Subgroup.mem_bot] at hm
    have eq := DFunLike.congr_fun hm 0
    rw [mulSingle_eq_same] at eq
    exact na eq
  · intro h
    have hm : mulSingle exCompactSubgroup 0 b ∈ fullLevel exCompactSubgroup := by
      rw [h]
      exact Subgroup.mem_top _
    have atZero := (mem_fullLevel exCompactSubgroup).mp hm 0
    rw [mulSingle_eq_same] at atZero
    exact nb atZero

end Example
end Liuxiv.RestrictedProductLevelSplit
