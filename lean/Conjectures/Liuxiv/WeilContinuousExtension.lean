import Conjectures.Liuxiv.WeilGroupDegree
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Compact
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Regular
import Mathlib.Tactic.Group

/-!
# Extending a homomorphism from a Weil subgroup

The integer powers of a degree-one element realize every residue. Compactness
then gives density after allowing the geometric kernel. For extension we use
the closure of the graph and identify the fibre over the identity by testing
against open normal subgroups.
-/

open Liuxiv.WeilGroupDegree Multiplicative
open scoped Pointwise

namespace Liuxiv.WeilContinuousExtension

variable {Γ J : Type*} [Group Γ] [Group J] (c : Γ →* Multiplicative ProfiniteInt)

/-- Include the geometric kernel as the elements of degree zero. -/
def geom : c.ker →* weilSubgroup c where
  toFun p := ⟨p.1, 0, by rw [MonoidHom.mem_ker.mp p.2]; simp⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem deg_zpow (w : weilSubgroup c) (n : ℤ) :
    degInt c (w ^ n) = n * degInt c w := by
  change (degHom c (w ^ n)).toAdd = _
  rw [map_zpow, toAdd_zpow, degHom_apply, zsmul_eq_mul, Int.cast_id]

private theorem deg_pow (w : weilSubgroup c) (n : ℕ) :
    degInt c (w ^ n) = (n : ℤ) * degInt c w := by
  simpa only [zpow_natCast] using deg_zpow c w (n : ℤ)

private theorem factor (w u : weilSubgroup c) (h : degInt c w = degInt c u) :
    ∃ p : c.ker, w = geom c p * u := by
  have hk : degInt c (w * u⁻¹) = 0 := by rw [degInt_mul, degInt_inv, h, add_neg_cancel]
  let p : c.ker := ⟨(w * u⁻¹).val, (degInt_eq_zero_iff c _).mp hk⟩
  have he : geom c p = w * u⁻¹ := rfl
  exact ⟨p, by rw [he, inv_mul_cancel_right]⟩

variable (φ : weilSubgroup c) (hφ : degInt c φ = 1)

include hφ in
theorem weil_cover (F : weilSubgroup c) (a : ℕ+) (hF : degInt c F = (a : ℕ))
    (w : weilSubgroup c) :
    ∃ (p : c.ker) (n : ℤ) (i : Fin a), w = geom c p * F ^ n * φ ^ (i : ℕ) := by
  let d := degInt c w
  let m := ((a : ℕ) : ℤ)
  have hm : 0 < m := by unfold m; exact_mod_cast a.pos
  have hn := Int.emod_nonneg d hm.ne'
  have hl := Int.emod_lt_of_pos d hm
  let i : Fin a := ⟨(d % m).toNat, by omega⟩
  have hi : ((i : ℕ) : ℤ) = d % m := Int.toNat_of_nonneg hn
  have he : degInt c w = degInt c (F ^ (d / m) * φ ^ (i : ℕ)) := by
    rw [degInt_mul, deg_zpow, deg_pow, hF, hφ, hi, mul_one, add_comm, mul_comm]
    exact (Int.emod_add_mul_ediv d m).symm
  obtain ⟨p, hp⟩ := factor c _ _ he
  exact ⟨p, d / m, i, by rw [mul_assoc]; exact hp⟩

variable [TopologicalSpace Γ]

/-- Continuity of the projection tested at every positive modulus. -/
def ContinuousResidues : Prop :=
  ∀ n : ℕ+, Continuous (fun x : Γ => residue n (c x).toAdd)

theorem closed_ker (hc : ContinuousResidues c) : IsClosed (c.ker : Set Γ) := by
  have he : (c.ker : Set Γ) = ⋂ n : ℕ+, {x : Γ | residue n (c x).toAdd = 0} := by
    ext x
    rw [Set.mem_iInter]
    change c x = 1 ↔ ∀ n : ℕ+, residue n (c x).toAdd = 0
    constructor
    · intro h n
      rw [h, toAdd_one, map_zero]
    · intro h
      apply toAdd.injective
      apply Subtype.ext
      funext n
      exact h n
  rw [he]
  exact isClosed_iInter (fun n => isClosed_eq (hc n) continuous_const)

variable [IsTopologicalGroup Γ] [CompactSpace Γ]

private theorem residue_down {x y : ProfiniteInt} {i j : ℕ+} (hd : (i : ℕ) ∣ j)
    (h : residue j x = residue j y) : residue i x = residue i y :=
  (x.2 i j hd).symm.trans ((congrArg (ZMod.castHom hd (ZMod i)) h).trans (y.2 i j hd))

include hφ in
theorem dense_weil (hc : ContinuousResidues c) :
    DenseRange (fun w : weilSubgroup c => w.val) := by
  intro x
  let H := (weilSubgroup c).topologicalClosure
  let S (n : ℕ+) := (H : Set Γ) ∩ {y : Γ | residue n (c y).toAdd = residue n (c x).toAdd}
  have hcl (n : ℕ+) : IsClosed (S n) :=
    (weilSubgroup c).isClosed_topologicalClosure.inter (isClosed_eq (hc n) continuous_const)
  have hd : Directed (· ⊇ ·) S := by
    intro i j
    refine ⟨i * j, ?_, ?_⟩
    · intro y hy
      exact ⟨hy.1, residue_down (j := i * j) (dvd_mul_right (i : ℕ) (j : ℕ)) hy.2⟩
    · intro y hy
      exact ⟨hy.1, residue_down (j := i * j) (dvd_mul_left (j : ℕ) (i : ℕ)) hy.2⟩
  have hn (n : ℕ+) : (S n).Nonempty := by
    obtain ⟨m, hm⟩ := ZMod.intCast_surjective (residue n (c x).toAdd)
    refine ⟨(φ ^ m).val, (weilSubgroup c).le_topologicalClosure (φ ^ m).2, ?_⟩
    change residue n (c (φ ^ m).val).toAdd = _
    rw [← intCast_degInt, deg_zpow, hφ, mul_one, map_intCast, hm]
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S hd hn (fun i => (hcl i).isCompact) hcl
  have hs := Set.mem_iInter.mp hy
  have hey : c x = c y := by
    apply toAdd.injective
    apply Subtype.ext
    funext i
    exact (hs i).2.symm
  have hxy : x * y⁻¹ ∈ weilSubgroup c := by
    refine ⟨0, ?_⟩
    rw [map_mul, map_inv, hey, mul_inv_cancel, toAdd_one, Int.cast_zero]
  have hx : x ∈ H := by
    simpa only [inv_mul_cancel_right] using
      H.mul_mem ((weilSubgroup c).le_topologicalClosure hxy) (hs 1).1
  have hsub : (weilSubgroup c : Set Γ) ⊆ Set.range (fun w : weilSubgroup c => w.val) :=
    fun z hz => ⟨⟨z, hz⟩, rfl⟩
  exact closure_mono hsub hx

variable [TopologicalSpace J] [IsTopologicalGroup J] [T2Space J]
  (ρ : weilSubgroup c →* J) (hc : ContinuousResidues c)
  (hp : Continuous (fun p : c.ker => ρ (geom c p)))

omit [IsTopologicalGroup Γ] [T2Space J] in
include hφ hc hp in
theorem compact_iff_frob (F : weilSubgroup c) (a : ℕ+) (hF : degInt c F = (a : ℕ)) :
    IsCompact (closure (Set.range ρ)) ↔
      IsCompact (closure (Set.range fun n : ℤ => ρ F ^ n)) := by
  constructor
  · intro h
    apply h.of_isClosed_subset isClosed_closure
    apply closure_mono
    rintro _ ⟨n, rfl⟩
    exact ⟨F ^ n, map_zpow ρ F n⟩
  · intro h
    let : CompactSpace c.ker := isCompact_iff_compactSpace.mp (closed_ker c hc).isCompact
    have hk := isCompact_range hp
    have hi := (Set.finite_range (fun i : Fin a => ρ φ ^ (i : ℕ))).isCompact
    apply ((hk.mul h).mul hi).closure.of_isClosed_subset isClosed_closure
    apply closure_mono
    rintro _ ⟨w, rfl⟩
    obtain ⟨p, n, i, rfl⟩ := weil_cover c φ hφ F a hF w
    rw [map_mul, map_mul, map_pow, map_zpow]
    exact ⟨_, ⟨_, ⟨p, rfl⟩, _, subset_closure ⟨n, rfl⟩, rfl⟩, _, ⟨i, rfl⟩, rfl⟩

section DenseKernel

variable {C : Type*} [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
  [CompactSpace C] [ZeroDimensionalSpace C] [T2Space C]

omit [IsTopologicalGroup Γ] in
include hφ hc in
/-- Test density simultaneously in an open coset and in the residue
corresponding to the index of its defining normal subgroup. -/
theorem kernel_of_dense (t : weilSubgroup c →* C) (ht : DenseRange t)
    (pr : C →* Γ) (hpr : Continuous pr)
    (he : ∀ w : weilSubgroup c, pr (t w) = w.val)
    (htp : Continuous (fun p : c.ker => t (geom c p))) (x : C) (hx : c (pr x) = 1) :
    ∃ p : c.ker, t (geom c p) = x := by
  let : CompactSpace c.ker := isCompact_iff_compactSpace.mp (closed_ker c hc).isCompact
  let K := Set.range (fun p : c.ker => t (geom c p))
  have hK : IsClosed K := (isCompact_range htp).isClosed
  change x ∈ K
  rw [← hK.closure_eq, mem_closure_iff]
  intro U ho hu
  have hopen : IsOpen ((fun y => x * y) ⁻¹' U) :=
    ho.preimage (continuous_const.mul continuous_id)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    hopen (by simpa using hu)
  let H : Subgroup C := N.toSubgroup
  let : H.Normal := N.isNormal'
  let : H.FiniteIndex := N.toOpenSubgroup.finiteIndex_of_finite_quotient
  let a : ℕ+ := ⟨H.index, Subgroup.index_pos⟩
  let V := {z : C | x⁻¹ * z ∈ H} ∩ {z : C | residue a (c (pr z)).toAdd = 0}
  have hv : IsOpen V := by
    refine IsOpen.inter ?_ ?_
    · exact N.isOpen.preimage (continuous_const.mul continuous_id)
    · exact (isOpen_discrete ({0} : Set (ZMod a))).preimage ((hc a).comp hpr)
  have hxv : x ∈ V := by
    change x⁻¹ * x ∈ H ∧ residue a (c (pr x)).toAdd = 0
    rw [inv_mul_cancel, hx, toAdd_one, map_zero]
    exact ⟨H.one_mem, rfl⟩
  obtain ⟨_, ⟨hw, hz⟩, w, rfl⟩ := mem_closure_iff.mp (ht x) V hv hxv
  change residue a (c (pr (t w))).toAdd = 0 at hz
  rw [he, ← intCast_degInt, map_intCast] at hz
  obtain ⟨n, hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (degInt c w) a).mp hz
  have heq : degInt c w = degInt c ((φ ^ (a : ℕ)) ^ n) := by
    rw [deg_zpow, deg_pow, hφ, mul_one, mul_comm]
    exact hn
  obtain ⟨p, hp'⟩ := factor c _ _ heq
  have hpow : (t φ ^ (a : ℕ)) ^ n ∈ H := H.zpow_mem (H.pow_index_mem (t φ)) n
  have htw : t w = t (geom c p) * (t φ ^ (a : ℕ)) ^ n := by
    rw [hp', map_mul, map_zpow, map_pow]
  change x⁻¹ * t w ∈ H at hw
  have hnear := H.mul_mem hw (H.inv_mem hpow)
  rw [htw, mul_assoc, mul_inv_cancel_right] at hnear
  refine ⟨t (geom c p), ?_, ⟨p, rfl⟩⟩
  have hres : x * (x⁻¹ * t (geom c p)) ∈ U := hN hnear
  rwa [mul_inv_cancel_left] at hres

end DenseKernel

variable [T2Space Γ] [TotallyDisconnectedSpace Γ] [TotallyDisconnectedSpace J]

include hc hφ hp in
theorem extend_of_compact (hρ : IsCompact (closure (Set.range ρ))) :
    ∃! f : Γ →ₜ* J, ∀ w : weilSubgroup c, f w.val = ρ w := by
  let g : weilSubgroup c →* Γ × J := (weilSubgroup c).subtype.prod ρ
  let H := g.range.topologicalClosure
  have hclosed : IsClosed (H : Set (Γ × J)) := g.range.isClosed_topologicalClosure
  have hsub : (H : Set (Γ × J)) ⊆ Set.univ ×ˢ closure (Set.range ρ) := by
    apply closure_minimal _ (isClosed_univ.prod isClosed_closure)
    rintro _ ⟨w, rfl⟩
    exact ⟨Set.mem_univ _, subset_closure ⟨w, rfl⟩⟩
  let : CompactSpace H := isCompact_iff_compactSpace.mp
    ((isCompact_univ.prod hρ).of_isClosed_subset hclosed hsub)
  let t : weilSubgroup c →* H :=
    g.codRestrict H (fun w => g.range.le_topologicalClosure ⟨w, rfl⟩)
  have ht : DenseRange t := by
    intro x
    apply mem_closure_iff.mpr
    intro U ho hu
    obtain ⟨V, hv, rfl⟩ := isOpen_induced_iff.mp ho
    have hx : x.val ∈ closure (Set.range g) := x.2
    obtain ⟨_, hz, w, rfl⟩ := mem_closure_iff.mp hx V hv hu
    exact ⟨t w, hz, ⟨w, rfl⟩⟩
  let pr : H →* Γ := (MonoidHom.fst Γ J).comp H.subtype
  let snd : H →* J := (MonoidHom.snd Γ J).comp H.subtype
  have hpr : Continuous pr := continuous_subtype_val.fst
  have hsnd : Continuous snd := continuous_subtype_val.snd
  have he (w : weilSubgroup c) : pr (t w) = w.val := rfl
  have htp : Continuous (fun p : c.ker => t (geom c p)) :=
    (continuous_subtype_val.prodMk hp).subtype_mk _
  have hinj : Function.Injective pr := by
    apply (MonoidHom.ker_eq_bot_iff pr).mp
    apply eq_bot_iff.mpr
    intro x hx
    have hx1 : pr x = 1 := hx
    obtain ⟨p, rfl⟩ := kernel_of_dense c φ hφ hc t ht pr hpr he htp x
      (by rw [hx1, map_one])
    have hp1 : p = 1 := Subtype.ext hx1
    rw [hp1, map_one, map_one]
    exact Subgroup.one_mem _
  have hd := dense_weil c φ hφ hc
  have hsurj : Function.Surjective pr := by
    intro x
    apply hd.induction_on (p := fun z => z ∈ Set.range pr) x (isCompact_range hpr).isClosed
    exact fun w => ⟨t w, he w⟩
  let e := MulEquiv.ofBijective pr ⟨hinj, hsurj⟩
  have hcont : Continuous e.symm :=
    Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv) hpr
  let f : Γ →ₜ* J := ⟨snd.comp e.symm.toMonoidHom, hsnd.comp hcont⟩
  have hf (w : weilSubgroup c) : f w.val = ρ w := by
    change snd (e.symm (e (t w))) = ρ w
    rw [e.symm_apply_apply]
    rfl
  refine ⟨f, hf, ?_⟩
  intro u hu
  have hfun : (u : Γ → J) = f := hd.equalizer u.continuous f.continuous
    (funext fun w => (hu w).trans (hf w).symm)
  exact DFunLike.coe_injective hfun

include hc hφ hp in
theorem extension_iff_frob (F : weilSubgroup c) (a : ℕ+) (hF : degInt c F = (a : ℕ)) :
    (∃! f : Γ →ₜ* J, ∀ w : weilSubgroup c, f w.val = ρ w) ↔
      IsCompact (closure (Set.range fun n : ℤ => ρ F ^ n)) := by
  rw [← compact_iff_frob c φ hφ ρ hc hp F a hF]
  refine ⟨?_, extend_of_compact c φ hφ ρ hc hp⟩
  rintro ⟨f, hf, _⟩
  have hk := isCompact_range f.continuous
  apply hk.of_isClosed_subset isClosed_closure
  exact closure_minimal (by rintro _ ⟨w, rfl⟩; exact ⟨w.val, hf w⟩) hk.isClosed

end Liuxiv.WeilContinuousExtension
