import Conjectures.Liuxiv.ProfiniteLinearImage

/-!
# Inertia in a subgroup with its induced topology

Liu, 2612.0205v1, p. 9, §3, and the unramified locus in v2, Set-up 2.1(6),
p. 9, and proof of Theorem 1.3, p. 391. The open-normal comparison is purely
topological. The kernel assertion here concerns the real normed algebra
hypothesis of the original task. Arithmetic finiteness of ramification for
finite extensions is a separate input.
-/

namespace Liuxiv.GeometricInertiaControl

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [ZeroDimensionalSpace G] (K : Subgroup G) {V : Type*}

/-- Relative neighborhoods of one contain traces of ambient open normal
subgroups. In particular K does not have to be a closed subgroup. -/
theorem exists_ambient_normal {U : Set K} (hU : IsOpen U) (h1 : (1 : K) ∈ U) :
    ∃ N : OpenNormalSubgroup G, ∀ k : K, (k : G) ∈ N → k ∈ U := by
  obtain ⟨O, ho, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨N, hN⟩ :=
    ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho (show (1 : G) ∈ O from h1)
  exact ⟨N, fun _ hk => hN hk⟩

/-- Testing almost-everywhere containment inside K or in the ambient group
gives the same condition. Only ambient subgroups are pulled back. -/
theorem inertia_control_iff (I : V → Subgroup K) :
    (∀ N : OpenNormalSubgroup G,
      {v | ¬ (I v).map K.subtype ≤ N.toOpenSubgroup.toSubgroup}.Finite) ↔
    (∀ L : OpenNormalSubgroup K,
      {v | ¬ I v ≤ L.toOpenSubgroup.toSubgroup}.Finite) := by
  constructor
  · intro h L
    obtain ⟨N, hN⟩ := exists_ambient_normal K L.toOpenSubgroup.isOpen
      L.toOpenSubgroup.toSubgroup.one_mem
    apply (h N).subset
    intro v hv hmap
    exact hv fun k hk => hN k (hmap ⟨k, hk, rfl⟩)
  · intro h N
    let L : OpenNormalSubgroup K :=
      ⟨OpenSubgroup.comap K.subtype continuous_subtype_val N.toOpenSubgroup,
        N.isNormal'.comap K.subtype⟩
    apply (h L).subset
    exact fun _ hv hle => hv (Subgroup.map_le_iff_le_comap.mpr hle)

variable {W H A : Type*} [Group W] [Group H] [NormedRing A] [NormedAlgebra ℝ A]

/-- Restrict every power to the same small ball by taking an ambient normal
subgroup first. Only the displayed composite on K has to be continuous. -/
theorem ambient_kernel (j : K →* W) (r : W →* H) (ι : H →* A)
    (hι : Function.Injective ι) (hc : Continuous fun k => ι (r (j k))) :
    ∃ N : OpenNormalSubgroup G, ∀ k : K, (k : G) ∈ N → r (j k) = 1 := by
  let U := {k : K | ‖ι (r (j k)) - 1‖ < 1 / 2}
  have hU : IsOpen U := isOpen_lt (hc.sub continuous_const).norm continuous_const
  obtain ⟨N, hN⟩ := exists_ambient_normal K hU (by simp [U])
  refine ⟨N, fun k hk => hι ?_⟩
  rw [map_one]
  apply ProfiniteLinearImage.eq_one_of_powers
  intro n
  rw [← map_pow, ← map_pow, ← map_pow]
  apply hN
  exact N.toOpenSubgroup.toSubgroup.pow_mem hk n

/-- One ambient finite quotient controls all bad places at once. -/
theorem finite_bad_places (I : V → Subgroup K)
    (hI : ∀ N : OpenNormalSubgroup G,
      {v | ¬ (I v).map K.subtype ≤ N.toOpenSubgroup.toSubgroup}.Finite)
    (j : K →* W) (r : W →* H) (ι : H →* A)
    (hι : Function.Injective ι) (hc : Continuous fun k => ι (r (j k))) :
    {v | ∃ k ∈ I v, r (j k) ≠ 1}.Finite := by
  obtain ⟨N, hN⟩ := ambient_kernel K j r ι hι hc
  apply (hI N).subset
  rintro v ⟨k, hk, hne⟩ hmap
  exact hne (hN k (hmap ⟨k, hk, rfl⟩))

end Liuxiv.GeometricInertiaControl
