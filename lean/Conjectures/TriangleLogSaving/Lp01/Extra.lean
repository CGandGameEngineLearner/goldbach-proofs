import Conjectures.TriangleLogSaving.Lp01.PBase
namespace LP01

theorem notA_extra : 1150944923 ∉ A := by
  intro h
  have hh : entry 1150944923 0 ∈ col 1150944923 :=
    Finset.mem_image.mpr ⟨0, by decide, rfl⟩
  have hp := ((Finset.mem_filter.mp h).2 _ hh).2.2.1
  change Nat.Prime 59941020883 at hp
  have he := (Nat.dvd_prime hp).mp (show 15823 ∣ 59941020883 by decide)
  omega

end LP01
