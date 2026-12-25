import Mathlib
import Conjectures.Bsd.ClosureUpperAirSqvfV1

theorem Conjectures.Bsd.UpperSvSqDiceScene :
    (Conjectures.Bsd.UpperAirSqVfV1.SqCore.SvSqDiceScene) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Ω _ p q η hη hp h
    rw [← Finset.sum_sub_distrib]
    calc |∑ ω : Ω, (p ω - q ω)| ≤ ∑ ω : Ω, |p ω - q ω| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ω : Ω, η := Finset.sum_le_sum (fun ω _ => h ω)
      _ = (Fintype.card Ω : ℝ) * η := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · intro Ω _ _ p s hp hsum
    have hcompl := Finset.sum_add_sum_compl s p
    rw [hsum] at hcompl
    have hs : 0 ≤ ∑ ω ∈ s, p ω :=
      Finset.sum_nonneg (fun ω _ => hp ω)
    have hsc : 0 ≤ ∑ ω ∈ sᶜ, p ω :=
      Finset.sum_nonneg (fun ω _ => hp ω)
    exact ⟨hcompl, hs, by linarith⟩
  · intro Ω _ p a b hp hsum h
    have hdiff : (∑ ω : Ω, p ω * a ω) - ∑ ω : Ω, p ω * b ω =
        ∑ ω : Ω, p ω * (a ω - b ω) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun ω _ => by ring)
    rw [hdiff]
    calc |∑ ω : Ω, p ω * (a ω - b ω)| ≤ ∑ ω : Ω, |p ω * (a ω - b ω)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ω : Ω, p ω := by
          apply Finset.sum_le_sum
          intro ω _
          rw [abs_mul, abs_of_nonneg (hp ω)]
          calc p ω * |a ω - b ω| ≤ p ω * 1 :=
                mul_le_mul_of_nonneg_left (h ω) (hp ω)
            _ = p ω := mul_one _
      _ = 1 := hsum
