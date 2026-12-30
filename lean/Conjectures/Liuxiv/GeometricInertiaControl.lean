import Conjectures.Liuxiv.ProfiniteLinearImage

/-!
# Inertia control from the ambient group

Jihao Liu, liuxiv:2612.0205v2, Set-up 2.1(6), p. 9, and the proof of
Theorem 1.3, p. 391. The subgroup K has its induced topology. Only the
ambient group needs compactness or a basis of clopen sets.
-/

namespace Liuxiv.GeometricInertiaControl
open ProfiniteLinearImage

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [ZeroDimensionalSpace G] (K : Subgroup G)

/-- Trace an ambient open normal subgroup inside a relative neighbourhood. -/
theorem exists_ambient_normal (U : Set K) (ho : IsOpen U) (h1 : (1 : K) ∈ U) :
    ∃ N : OpenNormalSubgroup G, ∀ k : K, (k : G) ∈ N → k ∈ U := by
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.mp ho
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO h1
  exact ⟨N, fun _ hk => hN hk⟩

variable {V : Type*} (I : V → Subgroup K)

/-- Normality of L in K suffices. The reverse direction uses the preimage
under the inclusion, which is again open and normal. -/
theorem inertia_control_iff :
    (∀ N : OpenNormalSubgroup G,
      {v | ¬ (I v).map K.subtype ≤ N.toOpenSubgroup.toSubgroup}.Finite) ↔
    (∀ L : OpenNormalSubgroup K,
      {v | ¬ I v ≤ L.toOpenSubgroup.toSubgroup}.Finite) := by
  constructor
  · intro h L
    obtain ⟨N, hN⟩ := exists_ambient_normal K (L : Set K) L.toOpenSubgroup.isOpen
      L.toOpenSubgroup.one_mem
    apply (h N).subset
    intro v hv hle
    exact hv (fun k hk => hN k (hle ⟨k, hk, rfl⟩))
  · intro h N
    let L : OpenNormalSubgroup K :=
      ⟨OpenSubgroup.comap K.subtype continuous_subtype_val N.toOpenSubgroup,
        N.isNormal'.comap K.subtype⟩
    apply (h L).subset
    intro v hv hle
    exact hv (Subgroup.map_le_iff_le_comap.mpr hle)

variable {W H A : Type*} [Group W] [Group H] [NormedRing A] [NormedAlgebra ℝ A]
  (j : K →* W) (r : W →* H) (ι : H →* A) (hι : Function.Injective ι)
  (hc : Continuous fun k => ι (r (j k)))

include hι hc in
/-- Smallness of every power is obtained by powering inside N. No
topology on W or H, or extension of j to G, is used. -/
theorem ambient_kernel :
    ∃ N : OpenNormalSubgroup G, ∀ k : K, (k : G) ∈ N → r (j k) = 1 := by
  let U := {k : K | ‖ι (r (j k)) - 1‖ < 1 / 2}
  have ho : IsOpen U := isOpen_lt (hc.sub continuous_const).norm continuous_const
  obtain ⟨N, hN⟩ := exists_ambient_normal K U ho (by simp [U])
  refine ⟨N, fun k hk => hι ?_⟩
  rw [map_one]
  apply eq_one_of_powers
  intro n
  rw [← map_pow, ← map_pow, ← map_pow]
  exact hN (k ^ n) (N.toSubgroup.pow_mem hk n)

include hι hc in
theorem finite_bad_places
    (hI : ∀ N : OpenNormalSubgroup G,
      {v | ¬ (I v).map K.subtype ≤ N.toOpenSubgroup.toSubgroup}.Finite) :
    {v | ∃ k ∈ I v, r (j k) ≠ 1}.Finite := by
  obtain ⟨N, hN⟩ := ambient_kernel K j r ι hι hc
  apply (hI N).subset
  rintro v ⟨k, hk, hne⟩ hle
  exact hne (hN k (hle ⟨k, hk, rfl⟩))

end Liuxiv.GeometricInertiaControl
