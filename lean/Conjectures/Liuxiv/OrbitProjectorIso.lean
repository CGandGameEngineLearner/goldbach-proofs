import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.GroupWithZero.Invertible
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Pi

/-!
# Orbit projection onto the trivial character

Liu, 2612.0205v2, Set-up 2.1(8), pp. 9–10, and §25, p. 388.
The finite averaging operator selects the trivial Y-character. An independent
orbit sum is needed only for injectivity of the map out of one fixed fiber.
-/

namespace Liuxiv.OrbitProjectorIso

variable {k M Y Θ : Type*} [CommRing k] [AddCommGroup M] [Module k M]
    [Group Y] [Fintype Y] [MulAction Y Θ]

def avgProjector
    (T : Y →* Module.End k M) [Invertible (Fintype.card Y : k)] : Module.End k M where
  toFun x := ⅟(Fintype.card Y : k) • ∑ y, T y x
  map_add' x z := by simp only [map_add, Finset.sum_add_distrib, smul_add]
  map_smul' c x := by
    simp only [map_smul, ← Finset.smul_sum, RingHom.id_apply]
    exact smul_comm _ _ _

theorem avgProjector_comp_action
    (T : Y →* Module.End k M) [Invertible (Fintype.card Y : k)] (y : Y) (x : M) :
    avgProjector T (T y x) = avgProjector T x := by
  change ⅟(Fintype.card Y : k) • (∑ z, T z (T y x)) = _
  simp_rw [← mul_apply_eq_comp, ← map_mul]
  exact congrArg (fun v => ⅟(Fintype.card Y : k) • v)
    (Equiv.sum_comp (Equiv.mulRight y) (fun z => T z x))

theorem action_comp_avgProjector
    (T : Y →* Module.End k M) [Invertible (Fintype.card Y : k)] (y : Y) (x : M) :
    T y (avgProjector T x) = avgProjector T x := by
  change T y (⅟(Fintype.card Y : k) • (∑ z, T z x)) = _
  rw [map_smul, map_sum]
  simp_rw [← mul_apply_eq_comp, ← map_mul]
  exact congrArg (fun v => ⅟(Fintype.card Y : k) • v)
    (Equiv.sum_comp (Equiv.mulLeft y) (fun z => T z x))

theorem avgProjector_idempotent
    (T : Y →* Module.End k M) [Invertible (Fintype.card Y : k)] (x : M) :
    avgProjector T (avgProjector T x) = avgProjector T x := by
  change ⅟(Fintype.card Y : k) • (∑ z, T z (avgProjector T x)) = _
  simp only [action_comp_avgProjector, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul k, invOf_smul_smul]

omit [Fintype Y] in
private theorem orbit_mem (σ : Θ) : σ ∈ MulAction.orbit Y σ :=
  ⟨1, one_smul Y σ⟩

def orbitSum
    (V : Θ → Submodule k M) (σ : Θ) : Submodule k M :=
  ⨆ θ ∈ MulAction.orbit Y σ, V θ

def stabFixed
    (T : Y →* Module.End k M)
    (V : Θ → Submodule k M) (σ : Θ) : Submodule k (V σ) where
  carrier := {v | ∀ y ∈ MulAction.stabilizer Y σ, T y v.val = v.val}
  zero_mem' _ _ := map_zero _
  add_mem' := by
    intro v w h g y hy
    change T y (v.val + w.val) = _
    rw [map_add, h y hy, g y hy]
    rfl
  smul_mem' := by
    intro c v h y hy
    change T y (c • v.val) = _
    rw [map_smul, h y hy]
    rfl

omit [Fintype Y] in
private theorem sigma_le (V : Θ → Submodule k M) (σ : Θ) : V σ ≤ orbitSum (Y := Y) V σ :=
  le_iSup₂_of_le σ (orbit_mem (Y := Y) σ) le_rfl

theorem orbitSum_map_eq_sigma_map
    (T : Y →* Module.End k M) [Invertible (Fintype.card Y : k)]
    (V : Θ → Submodule k M)
    (hTV : ∀ (y : Y) (θ : Θ), ∀ x ∈ V θ, T y x ∈ V (y • θ)) (σ : Θ) :
    (orbitSum (Y := Y) V σ).map (avgProjector T) = (V σ).map (avgProjector T) := by
  refine le_antisymm ?_ (Submodule.map_mono (sigma_le V σ))
  refine Submodule.map_le_iff_le_comap.mpr (iSup₂_le ?_)
  rintro θ ⟨y, rfl⟩ x hx
  exact ⟨T y⁻¹ x, by simpa using hTV y⁻¹ _ x hx, avgProjector_comp_action T _ x⟩

theorem avgProjector_maps_orbitSum
    (T : Y →* Module.End k M) [Invertible (Fintype.card Y : k)]
    (V : Θ → Submodule k M)
    (hTV : ∀ (y : Y) (θ : Θ), ∀ x ∈ V θ, T y x ∈ V (y • θ)) (σ : Θ) :
    (orbitSum (Y := Y) V σ).map (avgProjector T) ≤ orbitSum (Y := Y) V σ := by
  rw [orbitSum_map_eq_sigma_map T V hTV]
  rintro _ ⟨x, hx, rfl⟩
  apply Submodule.smul_mem
  refine Submodule.sum_mem _ fun y _ => ?_
  have hle : V (y • σ) ≤ orbitSum (Y := Y) V σ :=
    le_iSup₂_of_le (y • σ) ⟨y, rfl⟩ le_rfl
  exact hle (hTV y σ x hx)

theorem orbitSum_map_eq_stabFixed_map
    (T : Y →* Module.End k M) [Invertible (Fintype.card Y : k)]
    (V : Θ → Submodule k M)
    (hTV : ∀ (y : Y) (θ : Θ), ∀ x ∈ V θ, T y x ∈ V (y • θ)) (σ : Θ)
    [Fintype (MulAction.stabilizer Y σ)]
    [Invertible (Fintype.card (MulAction.stabilizer Y σ) : k)] : (orbitSum (Y := Y) V σ).map (avgProjector T) =
      ((stabFixed T V σ).map (V σ).subtype).map (avgProjector T) := by
  rw [orbitSum_map_eq_sigma_map T V hTV]
  refine le_antisymm ?_ (Submodule.map_mono ?_)
  · rintro _ ⟨x, hx, rfl⟩
    let H := MulAction.stabilizer Y σ
    let S := T.comp H.subtype
    have hv : avgProjector S x ∈ V σ := by
      apply Submodule.smul_mem
      apply Submodule.sum_mem
      intro y _
      exact (MulAction.mem_stabilizer_iff.mp y.property) ▸ hTV y.val σ x hx
    have hw : (⟨_, hv⟩ : V σ) ∈ stabFixed T V σ :=
      fun y hy => action_comp_avgProjector S ⟨y, hy⟩ x
    refine ⟨_, ⟨_, hw, rfl⟩, ?_⟩
    change avgProjector T (⅟(Fintype.card H : k) • ∑ y : H, T y.val x) = _
    rw [map_smul, map_sum]
    simp only [avgProjector_comp_action, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul k, invOf_smul_smul]
  · rintro _ ⟨v, _, rfl⟩
    exact v.property

theorem avgProjector_stabFixed_decomp
    (T : Y →* Module.End k M) [Invertible (Fintype.card Y : k)]
    (V : Θ → Submodule k M)
    (hTV : ∀ (y : Y) (θ : Θ), ∀ x ∈ V θ, T y x ∈ V (y • θ)) (σ : Θ)
    [Fintype (MulAction.stabilizer Y σ)] (v : stabFixed T V σ) :
    ∃ u ∈ (⨆ (θ : Θ) (_ : θ ≠ σ), V θ),
      avgProjector T v.1.1 = (⅟(Fintype.card Y : k) * (Fintype.card (MulAction.stabilizer Y σ) : k)) • v.1.1 + u := by
  classical
  let p := fun y : Y => y ∈ MulAction.stabilizer Y σ
  let f := fun y : Y => T y v.val.val
  let s := ∑ y ∈ Finset.univ.filter (fun y => ¬ p y), f y
  refine ⟨⅟(Fintype.card Y : k) • s, ?_, ?_⟩
  · apply Submodule.smul_mem
    refine Submodule.sum_mem _ fun y hy => ?_
    have hne : y • σ ≠ σ := fun he => (Finset.mem_filter.mp hy).2 (MulAction.mem_stabilizer_iff.mpr he)
    have hle : V (y • σ) ≤ ⨆ (θ : Θ) (_ : θ ≠ σ), V θ :=
      le_iSup₂_of_le (y • σ) hne le_rfl
    exact hle (hTV y σ _ v.val.property)
  · have he : ∑ y, f y = (Fintype.card (MulAction.stabilizer Y σ) : k) • v.val.val + s := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p f]
      congr 1
      rw [Finset.sum_subtype (p := fun y => y ∈ MulAction.stabilizer Y σ) _
        (fun y => by simp [p]) f]
      rw [Finset.sum_congr rfl (g := fun _ => v.val.val) (fun y _ => v.property y.val y.property),
        Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
    change ⅟(Fintype.card Y : k) • (∑ y, f y) = _
    rw [he, smul_add, mul_smul]

def stabToOrbitProj
    (T : Y →* Module.End k M) [Invertible (Fintype.card Y : k)]
    (V : Θ → Submodule k M) (σ : Θ) :
    stabFixed T V σ →ₗ[k] (orbitSum (Y := Y) V σ).map (avgProjector T) :=
  ((avgProjector T).comp ((V σ).subtype.comp (stabFixed T V σ).subtype)).codRestrict _
    (fun v => ⟨_, sigma_le (Y := Y) V σ v.val.property, rfl⟩)

theorem stabToOrbitProj_bijective
    (T : Y →* Module.End k M) [Invertible (Fintype.card Y : k)]
    (V : Θ → Submodule k M) (hIndep : iSupIndep V)
    (hTV : ∀ (y : Y) (θ : Θ), ∀ x ∈ V θ, T y x ∈ V (y • θ)) (σ : Θ)
    [Fintype (MulAction.stabilizer Y σ)]
    [Invertible (Fintype.card (MulAction.stabilizer Y σ) : k)] :
    Function.Bijective (stabToOrbitProj T V σ) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    obtain ⟨u, hu, he⟩ := avgProjector_stabFixed_decomp T V hTV σ v
    have hz : avgProjector T v.val.val = 0 := congrArg Subtype.val hv
    rw [hz, eq_comm, add_eq_zero_iff_eq_neg] at he
    have h0 := Submodule.disjoint_def.mp (hIndep σ) _ ((V σ).smul_mem _ v.val.property)
      (by rw [he]; exact Submodule.neg_mem _ hu)
    rw [mul_smul, (isUnit_of_invertible _).smul_eq_zero,
      (isUnit_of_invertible _).smul_eq_zero] at h0
    exact Subtype.ext (Subtype.ext h0)
  · intro w
    have hw := (orbitSum_map_eq_stabFixed_map T V hTV σ).le w.property
    obtain ⟨_, ⟨v, hv, rfl⟩, he⟩ := hw
    exact ⟨⟨v, hv⟩, Subtype.ext he⟩

noncomputable def orbitProjectorEquiv
    (T : Y →* Module.End k M) [Invertible (Fintype.card Y : k)]
    (V : Θ → Submodule k M) (hIndep : iSupIndep V)
    (hTV : ∀ (y : Y) (θ : Θ), ∀ x ∈ V θ, T y x ∈ V (y • θ)) (σ : Θ)
    [Fintype (MulAction.stabilizer Y σ)]
    [Invertible (Fintype.card (MulAction.stabilizer Y σ) : k)] :
    stabFixed T V σ ≃ₗ[k] (orbitSum (Y := Y) V σ).map (avgProjector T) :=
  LinearEquiv.ofBijective _ (stabToOrbitProj_bijective T V hIndep hTV σ)

theorem avgProjector_comm_level {K : Type*} [Group K]
    (T : Y →* Module.End k M) [Invertible (Fintype.card Y : k)]
    (ρK : K →* Module.End k M) (hTK : ∀ (y : Y) (g : K), T y * ρK g = ρK g * T y) (g : K) (x : M) :
    avgProjector T (ρK g x) = ρK g (avgProjector T x) := by
  change ⅟(Fintype.card Y : k) • (∑ y, T y (ρK g x)) =
    ρK g (⅟(Fintype.card Y : k) • ∑ y, T y x)
  rw [map_smul, map_sum]
  simp_rw [← mul_apply_eq_comp, hTK]

theorem orbitProjectorEquiv_level_fixed_iff {K : Type*} [Group K]
    (T : Y →* Module.End k M) [Invertible (Fintype.card Y : k)]
    (V : Θ → Submodule k M) (hIndep : iSupIndep V)
    (hTV : ∀ (y : Y) (θ : Θ), ∀ x ∈ V θ, T y x ∈ V (y • θ)) (σ : Θ)
    [Fintype (MulAction.stabilizer Y σ)]
    [Invertible (Fintype.card (MulAction.stabilizer Y σ) : k)]
    (ρK : K →* Module.End k M) (hTK : ∀ (y : Y) (g : K), T y * ρK g = ρK g * T y)
    (hKV : ∀ (g : K) (θ : Θ), ∀ x ∈ V θ, ρK g x ∈ V θ) (v : stabFixed T V σ) :
    (∀ g : K, ρK g v.1.1 = v.1.1) ↔
      (∀ g : K, ρK g (orbitProjectorEquiv T V hIndep hTV σ v).1 = (orbitProjectorEquiv T V hIndep hTV σ v).1) := by
  let e := orbitProjectorEquiv T V hIndep hTV σ
  change (∀ g, ρK g v.val.val = v.val.val) ↔
    (∀ g, ρK g (avgProjector T v.val.val) = avgProjector T v.val.val)
  constructor
  · intro h g
    rw [← avgProjector_comm_level T ρK hTK, h g]
  · intro h g
    let w : V σ := ⟨_, hKV g σ _ v.val.property⟩
    have hw : w ∈ stabFixed T V σ := by
      intro y hy
      change T y (ρK g v.val.val) = ρK g v.val.val
      rw [← mul_apply_eq_comp, hTK, mul_apply_eq_comp, v.property y hy]
    have he : e ⟨w, hw⟩ = e v :=
      Subtype.ext ((avgProjector_comm_level T ρK hTK g v.val.val).trans (h g))
    exact congrArg (fun x : stabFixed T V σ => x.val.val) (e.injective he)

end Liuxiv.OrbitProjectorIso
