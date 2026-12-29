import Mathlib

/-!
# Principal projection on an orbit sum

Theorem 4.3, principal projection step (Liuxiv 2612.0205v1, pp. 28 and 34).
The stabilizer average produces representatives. Independence is used only to
recover a representative from its distinguished component.
-/

noncomputable section
namespace Liuxiv.OrbitProjectorIso

variable {k M Y Θ : Type*} [CommRing k] [AddCommGroup M] [Module k M]
  [Group Y] [Fintype Y] [MulAction Y Θ]

def avgProjector (T : Y →* Module.End k M) [Invertible (Fintype.card Y : k)] : Module.End k M :=
  ⅟(Fintype.card Y : k) • ∑ y, T y

private theorem avg_apply (T : Y →* Module.End k M) [Invertible (Fintype.card Y : k)]
    (x : M) : avgProjector T x = ⅟(Fintype.card Y : k) • ∑ y, T y x := by
  simp [avgProjector, LinearMap.sum_apply]

theorem avgProjector_comp_action
    (T : Y →* Module.End k M) [Invertible (Fintype.card Y : k)] (y : Y) (x : M) : avgProjector T (T y x) = avgProjector T x := by
  rw [avg_apply, avg_apply]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight y) _ _ fun z => by simp

theorem action_comp_avgProjector
    (T : Y →* Module.End k M) [Invertible (Fintype.card Y : k)] (y : Y) (x : M) : T y (avgProjector T x) = avgProjector T x := by
  rw [avg_apply, map_smul, map_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft y) _ _ fun z => by simp

theorem avgProjector_idempotent
    (T : Y →* Module.End k M) [Invertible (Fintype.card Y : k)] (x : M) : avgProjector T (avgProjector T x) = avgProjector T x := by
  conv => lhs; rw [avg_apply]
  simp only [action_comp_avgProjector, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul k, invOf_smul_smul]

def orbitSum {Y : Type*} [Group Y] [MulAction Y Θ] (V : Θ → Submodule k M)
    (σ : Θ) : Submodule k M :=
  ⨆ θ ∈ MulAction.orbit Y σ, V θ

def stabFixed (T : Y →* Module.End k M) (V : Θ → Submodule k M) (σ : Θ) : Submodule k (V σ) :=
  { carrier := {v | ∀ y ∈ MulAction.stabilizer Y σ, T y v.val = v.val}
    zero_mem' := fun y _ => by simp
    add_mem' := fun {v w} hv hw y hy => by simp [hv y hy, hw y hy]
    smul_mem' := fun r v hv y hy => by simp [hv y hy] }

omit [Fintype Y] in
private theorem orbit_le (V : Θ → Submodule k M) (σ : Θ) (y : Y) :
    V (y • σ) ≤ orbitSum (Y := Y) V σ :=
  le_iSup₂_of_le _ (show y • σ ∈ MulAction.orbit Y σ from ⟨y, rfl⟩) le_rfl

omit [Fintype Y] in
private theorem base_le (V : Θ → Submodule k M) (σ : Θ) :
    V σ ≤ orbitSum (Y := Y) V σ := by
  simpa using orbit_le V σ (1 : Y)

theorem avgProjector_maps_orbitSum (T : Y →* Module.End k M) [Invertible (Fintype.card Y : k)]
    (V : Θ → Submodule k M) (hTV : ∀ (y : Y) (θ : Θ), ∀ x ∈ V θ, T y x ∈ V (y • θ)) (σ : Θ)
    : (orbitSum (Y := Y) V σ).map (avgProjector T) ≤ orbitSum (Y := Y) V σ := by
  rw [Submodule.map_le_iff_le_comap]
  unfold orbitSum
  refine iSup₂_le fun θ hθ => ?_
  obtain ⟨z, rfl⟩ := hθ
  intro x hx
  change avgProjector T x ∈ orbitSum (Y := Y) V σ
  rw [avg_apply]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun y _ => ?_)
  apply orbit_le V σ (y * z)
  rw [mul_smul]
  exact hTV y _ x hx

theorem orbitSum_map_eq_sigma_map (T : Y →* Module.End k M) [Invertible (Fintype.card Y : k)]
    (V : Θ → Submodule k M) (hTV : ∀ (y : Y) (θ : Θ), ∀ x ∈ V θ, T y x ∈ V (y • θ)) (σ : Θ)
    : (orbitSum (Y := Y) V σ).map (avgProjector T) = (V σ).map (avgProjector T) := by
  refine le_antisymm ?_ (Submodule.map_mono (base_le V σ))
  rw [Submodule.map_le_iff_le_comap]
  refine iSup₂_le fun θ hθ => ?_
  obtain ⟨y, rfl⟩ := hθ
  intro x hx
  refine ⟨T y⁻¹ x, ?_, avgProjector_comp_action T _ x⟩
  simpa using hTV y⁻¹ (y • σ) x hx

theorem orbitSum_map_eq_stabFixed_map
    (T : Y →* Module.End k M) [Invertible (Fintype.card Y : k)] (V : Θ → Submodule k M)
    (hTV : ∀ (y : Y) (θ : Θ), ∀ x ∈ V θ, T y x ∈ V (y • θ))
    (σ : Θ) [Fintype (MulAction.stabilizer Y σ)]
    [Invertible (Fintype.card (MulAction.stabilizer Y σ) : k)]
    : (orbitSum (Y := Y) V σ).map (avgProjector T) = ((stabFixed T V σ).map (V σ).subtype).map (avgProjector T) := by
  rw [orbitSum_map_eq_sigma_map T V hTV σ]
  refine le_antisymm ?_ (Submodule.map_mono ?_)
  · rintro _ ⟨x, hx, rfl⟩
    let S := MulAction.stabilizer Y σ
    let R : S →* Module.End k M := T.comp S.subtype
    have hm : avgProjector R x ∈ V σ := by
      rw [avg_apply]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun y _ => ?_)
      have hy : (y : Y) • σ = σ := y.property
      change T (y : Y) x ∈ V σ
      simpa only [hy] using hTV y σ x hx
    refine ⟨avgProjector R x, ⟨⟨_, hm⟩, ?_, rfl⟩, ?_⟩
    · intro y hy
      exact action_comp_avgProjector R ⟨y, hy⟩ x
    · rw [avg_apply R, map_smul, map_sum]
      have he (y : S) : avgProjector T (R y x) = avgProjector T x :=
        avgProjector_comp_action T y x
      simp only [he, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k,
        invOf_smul_smul]
  · rintro _ ⟨x, _, rfl⟩
    exact x.property

theorem avgProjector_stabFixed_decomp
    (T : Y →* Module.End k M) [Invertible (Fintype.card Y : k)] (V : Θ → Submodule k M)
    (hTV : ∀ (y : Y) (θ : Θ), ∀ x ∈ V θ, T y x ∈ V (y • θ))
    (σ : Θ) [Fintype (MulAction.stabilizer Y σ)] (v : stabFixed T V σ)
    : ∃ u ∈ (⨆ (θ : Θ) (_ : θ ≠ σ), V θ), avgProjector T v.1.1 = (⅟(Fintype.card Y : k) * (Fintype.card (MulAction.stabilizer Y σ) : k)) • v.1.1 + u := by
  classical
  let S := MulAction.stabilizer Y σ
  let A := Finset.univ.filter fun y : Y => y ∈ S
  have hs : ∑ y ∈ A, T y v.val.val = (Fintype.card S : k) • v.val.val := by
    rw [Nat.cast_smul_eq_nsmul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_bij' (fun y hy => (⟨y, (Finset.mem_filter.mp hy).2⟩ : S))
      (fun y _ => y.val) (fun _ _ => Finset.mem_univ _) (fun y _ =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property⟩)
      (fun _ _ => rfl) (fun _ _ => rfl) ?_
    exact fun y hy => v.property y (Finset.mem_filter.mp hy).2
  rw [avg_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => y ∈ S),
    hs, smul_add, mul_smul]
  refine ⟨_, Submodule.smul_mem _ _ (Submodule.sum_mem _ fun y hy => ?_), rfl⟩
  have hne : y • σ ≠ σ := (Finset.mem_filter.mp hy).2
  exact (le_iSup₂_of_le (y • σ) hne le_rfl : V (y • σ) ≤
    ⨆ θ, ⨆ (_ : θ ≠ σ), V θ) (hTV y σ _ v.val.property)

def stabToOrbitProj (T : Y →* Module.End k M) [Invertible (Fintype.card Y : k)]
    (V : Θ → Submodule k M) (σ : Θ)
    : stabFixed T V σ →ₗ[k] (orbitSum (Y := Y) V σ).map (avgProjector T) :=
  ((avgProjector T).comp ((V σ).subtype.comp (stabFixed T V σ).subtype)).codRestrict _
    (fun v => ⟨_, base_le V σ v.val.property, rfl⟩)

theorem stabToOrbitProj_bijective (T : Y →* Module.End k M) [Invertible (Fintype.card Y : k)]
    (V : Θ → Submodule k M) (hIndep : iSupIndep V)
    (hTV : ∀ (y : Y) (θ : Θ), ∀ x ∈ V θ, T y x ∈ V (y • θ))
    (σ : Θ) [Fintype (MulAction.stabilizer Y σ)]
    [Invertible (Fintype.card (MulAction.stabilizer Y σ) : k)]
    : Function.Bijective (stabToOrbitProj T V σ) := by
  constructor
  · apply (injective_iff_map_eq_zero _).2
    intro v hv
    have hz : avgProjector T v.val.val = 0 := congrArg Subtype.val hv
    obtain ⟨u, hu, he⟩ := avgProjector_stabFixed_decomp T V hTV σ v
    rw [hz, eq_comm, add_eq_zero_iff_eq_neg] at he
    let c := ⅟(Fintype.card Y : k) * (Fintype.card (MulAction.stabilizer Y σ) : k)
    have hc : c • v.val.val = 0 :=
      (Submodule.disjoint_def.mp (hIndep σ)) _ ((V σ).smul_mem c v.val.property)
        (he.symm ▸ Submodule.neg_mem _ hu)
    apply Subtype.ext
    apply Subtype.ext
    change v.val.val = 0
    unfold c at hc
    rw [mul_smul, invOf_smul_eq_iff, smul_zero,
      smul_eq_iff_eq_invOf_smul, smul_zero] at hc
    exact hc
  · rintro ⟨x, hx⟩
    rw [orbitSum_map_eq_stabFixed_map T V hTV σ] at hx
    obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hx
    exact ⟨⟨v, hv⟩, rfl⟩

noncomputable def orbitProjectorEquiv
    (T : Y →* Module.End k M) [Invertible (Fintype.card Y : k)]
    (V : Θ → Submodule k M) (hIndep : iSupIndep V)
    (hTV : ∀ (y : Y) (θ : Θ), ∀ x ∈ V θ, T y x ∈ V (y • θ))
    (σ : Θ) [Fintype (MulAction.stabilizer Y σ)]
    [Invertible (Fintype.card (MulAction.stabilizer Y σ) : k)]
    : stabFixed T V σ ≃ₗ[k] (orbitSum (Y := Y) V σ).map (avgProjector T) :=
  LinearEquiv.ofBijective _ (stabToOrbitProj_bijective T V hIndep hTV σ)

theorem avgProjector_comm_level {K : Type*} [Group K]
    (T : Y →* Module.End k M) [Invertible (Fintype.card Y : k)] (ρK : K →* Module.End k M)
    (hTK : ∀ (y : Y) (g : K), T y * ρK g = ρK g * T y) (g : K) (x : M) : avgProjector T (ρK g x) = ρK g (avgProjector T x) := by
  rw [avg_apply, avg_apply, map_smul, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun y _ => DFunLike.congr_fun (hTK y g) x

theorem orbitProjectorEquiv_level_fixed_iff {K : Type*} [Group K]
    (T : Y →* Module.End k M) [Invertible (Fintype.card Y : k)]
    (V : Θ → Submodule k M) (hIndep : iSupIndep V)
    (hTV : ∀ (y : Y) (θ : Θ), ∀ x ∈ V θ, T y x ∈ V (y • θ))
    (σ : Θ) [Fintype (MulAction.stabilizer Y σ)]
    [Invertible (Fintype.card (MulAction.stabilizer Y σ) : k)] (ρK : K →* Module.End k M)
    (hTK : ∀ (y : Y) (g : K), T y * ρK g = ρK g * T y)
    (hKV : ∀ (g : K) (θ : Θ), ∀ x ∈ V θ, ρK g x ∈ V θ) (v : stabFixed T V σ)
    : (∀ g : K, ρK g v.1.1 = v.1.1) ↔ (∀ g : K, ρK g (orbitProjectorEquiv T V hIndep hTV σ v).1 = (orbitProjectorEquiv T V hIndep hTV σ v).1) := by
  change (∀ g, ρK g v.val.val = v.val.val) ↔
    ∀ g, ρK g (avgProjector T v.val.val) = avgProjector T v.val.val
  constructor
  · intro h g
    rw [← avgProjector_comm_level T ρK hTK, h g]
  · intro h g
    let w : V σ := ⟨ρK g v.val.val, hKV g σ _ v.val.property⟩
    have hw : w ∈ stabFixed T V σ := by
      intro y hy
      change T y (ρK g v.val.val) = ρK g v.val.val
      exact (DFunLike.congr_fun (hTK y g) v.val.val).trans
        (congrArg (ρK g) (v.property y hy))
    have he : (⟨w, hw⟩ : stabFixed T V σ) = v := by
      apply (stabToOrbitProj_bijective T V hIndep hTV σ).1
      apply Subtype.ext
      exact (avgProjector_comm_level T ρK hTK g v.val.val).trans (h g)
    exact congrArg (fun z : stabFixed T V σ => z.val.val) he

end Liuxiv.OrbitProjectorIso
