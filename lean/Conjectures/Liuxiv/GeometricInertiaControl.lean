import Conjectures.Liuxiv.ProfiniteLinearImage

/-!
Ambient control of geometric inertia (liuxiv:2612.0205v1, Theorem 3.1, p. 9).
The subgroup K has the induced topology. Only G needs a basis of open normal
subgroups at one. Finiteness of ramification at finite level is an input.
-/

namespace Liuxiv.GeometricInertiaControl

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [ZeroDimensionalSpace G] {K : Subgroup G} {V : Type*}

/-- Cut an arbitrary open neighbourhood in K by an open normal subgroup of G. -/
theorem exists_ambient_normal {U : Set K} (ho : IsOpen U) (h1 : (1 : K) ∈ U) :
    ∃ N : OpenNormalSubgroup G, ∀ k : K, (k : G) ∈ N → k ∈ U := by
  obtain ⟨S, hS, rfl⟩ := isOpen_induced_iff.mp ho
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hS h1
  exact ⟨N, fun _ hk => hN hk⟩

/-- The ambient and intrinsic tests for inertia have the same finite-exception property. -/
theorem inertia_control_iff (I : V → Subgroup K) :
    (∀ N : OpenNormalSubgroup G, {v | ¬ (I v).map K.subtype ≤ N.toSubgroup}.Finite) ↔
    (∀ L : OpenNormalSubgroup K, {v | ¬ I v ≤ L.toSubgroup}.Finite) := by
  constructor
  · intro h L
    obtain ⟨N, hN⟩ := exists_ambient_normal (K := K) L.toOpenSubgroup.isOpen (one_mem L)
    apply (h N).subset
    intro v hv hle
    exact hv fun k hk => hN k (hle ⟨k, hk, rfl⟩)
  · intro h N
    let L : OpenNormalSubgroup K :=
      { toSubgroup := N.toSubgroup.comap K.subtype
        isOpen' := N.toOpenSubgroup.isOpen.preimage continuous_subtype_val }
    apply (h L).subset
    intro v hv hle
    exact hv (Subgroup.map_le_iff_le_comap.mpr hle)

variable {W H A : Type*} [Group W] [Group H] [NormedRing A] [NormedAlgebra ℝ A]

/-- Only the composite on K is required to be continuous. -/
theorem ambient_kernel (j : K →* W) (r : W →* H) (ι : H →* A)
    (hι : Function.Injective ι) (hc : Continuous fun k => ι (r (j k))) :
    ∃ N : OpenNormalSubgroup G, ∀ k : K, (k : G) ∈ N → r (j k) = 1 := by
  let U := {k : K | ‖ι (r (j k)) - 1‖ < 1 / 2}
  have ho : IsOpen U := isOpen_lt (hc.sub continuous_const).norm continuous_const
  obtain ⟨N, hN⟩ := exists_ambient_normal ho (by simp [U])
  refine ⟨N, fun k hk => hι ?_⟩
  rw [map_one]
  apply Liuxiv.ProfiniteLinearImage.eq_one_of_powers
  intro n
  rw [← map_pow, ← map_pow, ← map_pow]
  exact hN (k ^ n) (N.toSubgroup.pow_mem hk n)

/-- A single ambient finite-level test bounds all places where inertia acts nontrivially. -/
theorem finite_bad_places (I : V → Subgroup K)
    (hI : ∀ N : OpenNormalSubgroup G, {v | ¬ (I v).map K.subtype ≤ N.toSubgroup}.Finite)
    (j : K →* W) (r : W →* H) (ι : H →* A)
    (hι : Function.Injective ι) (hc : Continuous fun k => ι (r (j k))) :
    {v | ∃ k ∈ I v, r (j k) ≠ 1}.Finite := by
  obtain ⟨N, hN⟩ := ambient_kernel j r ι hι hc
  apply (hI N).subset
  rintro v ⟨k, hk, hne⟩ hle
  exact hne (hN k (hle ⟨k, hk, rfl⟩))

end Liuxiv.GeometricInertiaControl
