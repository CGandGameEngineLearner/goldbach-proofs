import Conjectures.Liuxiv.ProfiniteLinearImage

/-!
# Ambient open normal subgroups and geometric inertia

Liu, liuxiv 2612.0205v2, Setup 2.1(6) and the proof of Theorem 1.3.
The subgroup carries the induced topology. In particular the compactness
used to find an open normal subgroup is that of the ambient group.
-/

namespace Liuxiv.GeometricInertiaControl

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [ZeroDimensionalSpace G] (K : Subgroup G)

/-- Intersections with ambient open normal subgroups refine all
neighbourhoods of the identity that are open in the subgroup. -/
theorem exists_ambient_normal (U : Set K) (ho : IsOpen U) (h1 : 1 ∈ U) :
    ∃ N : OpenNormalSubgroup G, ∀ k : K, (k : G) ∈ N → k ∈ U := by
  obtain ⟨T, hT, rfl⟩ := isOpen_induced_iff.mp ho
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hT h1
  exact ⟨N, fun _ hk => hN hk⟩

/-- Neither normality of K nor ambient normality of L is required. -/
theorem inertia_control_iff {V : Type*} (I : V → Subgroup K) :
    (∀ N : OpenNormalSubgroup G,
      {v | ¬ (I v).map K.subtype ≤ N.toSubgroup}.Finite) ↔
    (∀ L : OpenNormalSubgroup K, {v | ¬ I v ≤ L.toSubgroup}.Finite) := by
  constructor
  · intro h L
    obtain ⟨N, hN⟩ := exists_ambient_normal K L.toOpenSubgroup
      L.toOpenSubgroup.isOpen L.toSubgroup.one_mem
    refine (h N).subset fun v hv hle => hv ?_
    exact fun k hk => hN k (Subgroup.map_le_iff_le_comap.mp hle hk)
  · intro h N
    let L : OpenNormalSubgroup K :=
      ⟨OpenSubgroup.comap K.subtype continuous_subtype_val N.toOpenSubgroup,
        N.isNormal'.comap K.subtype⟩
    exact (h L).subset fun _ hv hle => hv (Subgroup.map_le_iff_le_comap.mpr hle)

variable {W H A : Type*} [Group W] [Group H] [NormedRing A] [NormedAlgebra ℝ A]
    (j : K →* W) (r : W →* H) (ι : H →* A)

/-- Apply the small-powers criterion on K inside a single ambient subgroup.
Only the displayed composite has to be continuous. -/
theorem ambient_kernel (hι : Function.Injective ι)
    (hc : Continuous fun k => ι (r (j k))) :
    ∃ N : OpenNormalSubgroup G, ∀ k : K, (k : G) ∈ N → r (j k) = 1 := by
  let U := {k : K | ‖ι (r (j k)) - 1‖ < 1 / 2}
  have ho : IsOpen U := isOpen_lt (hc.sub continuous_const).norm continuous_const
  obtain ⟨N, hN⟩ := exists_ambient_normal K U ho (by simp [U])
  refine ⟨N, fun k hk => hι ?_⟩
  rw [map_one]
  apply ProfiniteLinearImage.eq_one_of_powers
  intro n
  rw [← map_pow, ← map_pow, ← map_pow]
  exact hN (k ^ n) (N.toSubgroup.pow_mem hk n)

/-- A place with a nontrivial inertia image must already be exceptional
for the ambient subgroup found above. -/
theorem finite_bad_places {V : Type*} (I : V → Subgroup K)
    (hI : ∀ N : OpenNormalSubgroup G,
      {v | ¬ (I v).map K.subtype ≤ N.toSubgroup}.Finite)
    (hι : Function.Injective ι) (hc : Continuous fun k => ι (r (j k))) :
    {v | ∃ k ∈ I v, r (j k) ≠ 1}.Finite := by
  obtain ⟨N, hN⟩ := ambient_kernel K j r ι hι hc
  refine (hI N).subset ?_
  rintro v ⟨k, hk, hne⟩ hle
  exact hne (hN k (Subgroup.map_le_iff_le_comap.mp hle hk))

end Liuxiv.GeometricInertiaControl
