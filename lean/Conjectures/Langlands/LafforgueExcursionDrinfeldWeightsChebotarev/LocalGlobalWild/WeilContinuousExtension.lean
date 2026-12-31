
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.LocalGlobalWild.WeilGroupDegree
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Compact
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Regular
import Mathlib.Tactic.Group

/-!
# Density of the Weil subgroup and continuity of residue coordinates
-/



open LFInfra.LocalGlobalWild.WeilGroupDegree Multiplicative
open scoped Pointwise

namespace LFInfra.LocalGlobalWild.WeilContinuousExtension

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

end LFInfra.LocalGlobalWild.WeilContinuousExtension
