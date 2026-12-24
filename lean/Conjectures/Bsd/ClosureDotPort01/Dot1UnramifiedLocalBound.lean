import Conjectures.Goldbach.BsdClosurePlaceUnramLeInvP
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Place_Frobenius
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_ShaFiniteness_Pad_Dense
namespace DOT1.UnramifiedLocalBound
open NumberField
open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.ShaFiniteness
theorem local_unram_bound (F : Amb) [NumberField F] [IsGalois ℚ F]
    {p : Nat.Primes} (e : Pad p) (hu : Unram F p) {z : ℂ}
    (hz : z ∈ F ⊔ padQ e) (hsmall : ‖e z‖ < 1) :
    ‖e z‖ ≤ (p.val : ℝ)⁻¹ := by
  by_cases hzero : z = 0
  · rw [hzero, map_zero, norm_zero]
    positivity
  have hpos : 0 < ‖e z‖ := norm_pos_iff.mpr (fun h => hzero (e.injective (h.trans (map_zero e).symm)))
  obtain ⟨y,hy⟩ := padApprox F e hz hpos
  rw [map_sub] at hy
  have he : ‖e (y : ℂ)‖ = ‖e z‖ := by
    apply le_antisymm
    · have h := IsUltrametricDist.norm_add_le_max (e (y : ℂ) - e z) (e z)
      rw [sub_add_cancel, max_eq_right hy.le] at h
      exact h
    · by_contra! hlt
      have h := IsUltrametricDist.norm_add_le_max (e z - e (y : ℂ)) (e (y : ℂ))
      rw [sub_add_cancel, norm_sub_rev] at h
      exact (not_lt_of_ge h) (max_lt hy hlt)
  have hs : ‖padRes F e y‖ < 1 := by
    change ‖e (y : ℂ)‖ < 1
    rwa [he]
  have hb := Conjectures.Goldbach.BsdClosurePlaceUnramLeInvP hu (padRes F e) hs
  change ‖e (y : ℂ)‖ ≤ (p.val : ℝ)⁻¹ at hb
  rwa [he] at hb
end DOT1.UnramifiedLocalBound
