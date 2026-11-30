import New.Congruences.FirstOrder.RitterWeissLocalIdeles
import Lib.ClassField.Global.RayClassGroup

/-!
# Marking finite places: the residual units split off the local units

`residualUnits S U` are the idèles of `U` with component `1` at the places of `S`. For the ray
subgroup `U = rayIdeleSubgroup K S T` (units outside `S ∪ T`, principal units at `T`) and a finite
set `M` of places disjoint from `S` and `T`, the residual units for `S` are the residual units for
`S ∪ M` times the local units at the places of `M`. In idèle classes:

* `residualClasses_ray_union_le`: the residual classes for `S ∪ M` lie in those for `S`;
* `residualClasses_ray_le_sup`: the residual classes for `S` lie in the residual classes for
  `S ∪ M` joined with those residual classes for `S` that are supported at the places of `M`.

This is the finite-place counterpart of `residualClasses_union` (infinite places), for the step
"a finite place is added to the marked set" of the change of places in the Ritter–Weiss cone
(Dasgupta–Kakde–Silliman–Wang, arXiv 2310.16399, Lemma 2.5).
-/

noncomputable section

namespace New.OddPart.RitterWeiss

open NumberField
open scoped NumberField.AdeleRing Classical

variable {K : Type*} [Field K] [NumberField K] (S M : Finset (FinPlace K)) (T : Set (FinPlace K))

/-- The ray subgroup grows with the set of unrestricted places. -/
theorem rayIdeleSubgroup_mono_left {S S' : Set (FinPlace K)} (h : S ⊆ S') :
    rayIdeleSubgroup K S T ≤ rayIdeleSubgroup K S' T := fun _ ha ↦
  ⟨ha.1, fun w hw ↦ ha.2 w fun hw' ↦ hw (hw'.imp (fun x ↦ h x) id)⟩

/-- An idèle with trivial component at `w` has valuation one there. -/
theorem valued_eq_one_of_ideleAt_eq_one {w : FinPlace K} {x : (𝔸f K)ˣ} (h : ideleAt w x = 1) :
    Valued.v (x.val w : LocField w) = 1 := by
  have h1 : (x.val w : LocField w) = 1 := congrArg Units.val h
  rw [h1, map_one]

/-- The residual units for the larger marked set are residual units for the smaller one. -/
theorem residualUnits_ray_union_le :
    residualUnits (S ∪ M) (rayIdeleSubgroup K (↑(S ∪ M) : Set (FinPlace K)) T) ≤
      residualUnits S (rayIdeleSubgroup K (↑S : Set (FinPlace K)) T) := by
  rintro x ⟨hx, hker⟩
  have hk : ∀ w ∈ S ∪ M, ideleAt w x = 1 := fun w hw ↦
    Subgroup.mem_iInf.mp hker ⟨w, hw⟩
  refine ⟨⟨hx.1, fun w hw ↦ ?_⟩, Subgroup.mem_iInf.mpr fun w ↦
    hk w.val (Finset.mem_union_left _ w.property)⟩
  by_cases hM : w ∈ M
  · exact valued_eq_one_of_ideleAt_eq_one (hk w (Finset.mem_union_right _ hM))
  · refine hx.2 w fun hw' ↦ hw (hw'.imp (fun h ↦ ?_) id)
    exact (Finset.mem_union.mp (Finset.mem_coe.mp h)).resolve_right hM

/-- The product of the components at the places of `M`, as an idèle. -/
def componentsAt (x : (𝔸f K)ˣ) : (𝔸f K)ˣ := ∏ w ∈ M, locIdele w (ideleAt w x)

theorem ideleAt_componentsAt_of_mem (x : (𝔸f K)ˣ) {w : FinPlace K} (hw : w ∈ M) :
    ideleAt w (componentsAt M x) = ideleAt w x := by
  rw [componentsAt, map_prod, Finset.prod_eq_single w]
  · exact ideleAt_locIdele _ _
  · exact fun i _ hi ↦ ideleAt_locIdele_of_ne hi.symm _
  · exact fun h ↦ False.elim (h hw)

theorem ideleAt_componentsAt_of_notMem (x : (𝔸f K)ˣ) {w : FinPlace K} (hw : w ∉ M) :
    ideleAt w (componentsAt M x) = 1 := by
  rw [componentsAt, map_prod]
  exact Finset.prod_eq_one fun i hi ↦
    ideleAt_locIdele_of_ne (fun e : w = i ↦ hw (e.symm ▸ hi)) _

variable {S M T}

/-- The components at `M` of a residual unit for `S` form a residual unit for `S`. -/
theorem componentsAt_mem_residualUnits (hSM : Disjoint S M) (hMT : ∀ w ∈ M, w ∉ T)
    {x : (𝔸f K)ˣ} (hx : x ∈ residualUnits S (rayIdeleSubgroup K (↑S : Set (FinPlace K)) T)) :
    componentsAt M x ∈ residualUnits S (rayIdeleSubgroup K (↑S : Set (FinPlace K)) T) := by
  refine ⟨Subgroup.prod_mem _ fun w hw ↦ ?_, Subgroup.mem_iInf.mpr fun w ↦
    ideleAt_componentsAt_of_notMem M x (Finset.disjoint_left.mp hSM w.property)⟩
  refine locIdele_mem_rayIdeleSubgroup_of_notMem (hMT w hw) ?_
  refine hx.1.2 w fun h ↦ h.elim (fun hS ↦ ?_) (hMT w hw)
  exact Finset.disjoint_left.mp hSM (Finset.mem_coe.mp hS) hw

/-- A residual unit for `S` divided by its components at `M` is a residual unit for `S ∪ M`. -/
theorem div_componentsAt_mem_residualUnits (hSM : Disjoint S M) (hMT : ∀ w ∈ M, w ∉ T)
    {x : (𝔸f K)ˣ} (hx : x ∈ residualUnits S (rayIdeleSubgroup K (↑S : Set (FinPlace K)) T)) :
    x / componentsAt M x ∈
      residualUnits (S ∪ M) (rayIdeleSubgroup K (↑(S ∪ M) : Set (FinPlace K)) T) := by
  have hle : rayIdeleSubgroup K (↑S : Set (FinPlace K)) T ≤
      rayIdeleSubgroup K (↑(S ∪ M) : Set (FinPlace K)) T :=
    rayIdeleSubgroup_mono_left T fun w hw ↦
      Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hw))
  refine ⟨Subgroup.div_mem _ (hle hx.1) (hle (componentsAt_mem_residualUnits hSM hMT hx).1),
    Subgroup.mem_iInf.mpr fun w ↦ ?_⟩
  change ideleAt w.val (x / componentsAt M x) = 1
  rw [map_div, div_eq_one]
  by_cases hM : w.val ∈ M
  · exact (ideleAt_componentsAt_of_mem M x hM).symm
  · rw [ideleAt_componentsAt_of_notMem M x hM]
    exact Subgroup.mem_iInf.mp hx.2
      ⟨w.val, (Finset.mem_union.mp w.property).resolve_right hM⟩

variable (S M T) (A : Finset (InfinitePlace K))

/-- The residual classes for the larger marked set lie in those for the smaller one. -/
theorem residualClasses_ray_union_le :
    residualClasses (residualUnits (S ∪ M) (rayIdeleSubgroup K (↑(S ∪ M) : Set (FinPlace K)) T)) A ≤
      residualClasses (residualUnits S (rayIdeleSubgroup K (↑S : Set (FinPlace K)) T)) A :=
  Subgroup.map_mono (inf_le_inf_right _ (Subgroup.comap_mono (residualUnits_ray_union_le S M T)))

variable {S M T}

/-- **Marking the finite places of `M`.** A residual class for `S` is a residual class for
`S ∪ M` times a residual class for `S` supported at the places of `M`. -/
theorem residualClasses_ray_le_sup (hSM : Disjoint S M) (hMT : ∀ w ∈ M, w ∉ T) :
    residualClasses (residualUnits S (rayIdeleSubgroup K (↑S : Set (FinPlace K)) T)) A ≤
      residualClasses (residualUnits (S ∪ M)
          (rayIdeleSubgroup K (↑(S ∪ M) : Set (FinPlace K)) T)) A ⊔
        (residualClasses (residualUnits S (rayIdeleSubgroup K (↑S : Set (FinPlace K)) T)) A ⊓
          ⨆ w : M, (finitePlaceClass w.val).range) := by
  let q := QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K)
  let incl : (𝔸f K)ˣ →* IdeleGroup (𝓞 K) K :=
    Units.map (MonoidHom.inr (InfiniteAdeleRing K) (𝔸f K))
  rintro _ ⟨x, ⟨hx, harch⟩, rfl⟩
  have hx' : finitePart K x ∈ residualUnits S (rayIdeleSubgroup K (↑S : Set (FinPlace K)) T) := hx
  let a := componentsAt M (finitePart K x)
  have hfin : finitePart K (incl a) = a := rfl
  have hinf (w : InfinitePlace K) : infiniteAt w (incl a) = 1 := rfl
  have h1 : q (x / incl a) ∈ residualClasses (residualUnits (S ∪ M)
      (rayIdeleSubgroup K (↑(S ∪ M) : Set (FinPlace K)) T)) A := by
    refine ⟨x / incl a, ⟨?_, Subgroup.mem_iInf.mpr fun w ↦ ?_⟩, rfl⟩
    · change finitePart K (x / incl a) ∈ residualUnits (S ∪ M)
        (rayIdeleSubgroup K (↑(S ∪ M) : Set (FinPlace K)) T)
      rw [map_div, hfin]
      exact div_componentsAt_mem_residualUnits hSM hMT hx'
    · change infiniteAt w.val (x / incl a) = 1
      rw [map_div, hinf, div_one]
      exact Subgroup.mem_iInf.mp harch w
  have h2 : q (incl a) ∈
      residualClasses (residualUnits S (rayIdeleSubgroup K (↑S : Set (FinPlace K)) T)) A :=
    ⟨incl a, ⟨componentsAt_mem_residualUnits hSM hMT hx', Subgroup.mem_iInf.mpr fun w ↦ hinf w.val⟩,
      rfl⟩
  have h3 : q (incl a) ∈ ⨆ w : M, (finitePlaceClass w.val).range := by
    change q (incl (∏ w ∈ M, locIdele w (ideleAt w (finitePart K x)))) ∈ _
    rw [map_prod, map_prod]
    exact Subgroup.prod_mem _ fun w hw ↦ Subgroup.mem_iSup_of_mem ⟨w, hw⟩ ⟨_, rfl⟩
  change q x ∈ _
  rw [← div_mul_cancel (q x) (q (incl a)), ← map_div]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left h1) (Subgroup.mem_sup_right ⟨h2, h3⟩)

end New.OddPart.RitterWeiss
