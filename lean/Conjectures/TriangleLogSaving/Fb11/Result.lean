import Conjectures.TriangleLogSaving.Fb11.Finish

noncomputable section
namespace FB11
open Filter Finset
open scoped Classical

lemma kap_pos : 0 < kap := by
  exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

private lemma quotient_cancel (u v t : ℝ) :
    |u - v / kap| ≤
      |u - rate (1/2) * t| + |v - rate (2/5) * t| / kap := by
  have hl : Real.log (4/3) ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 4/3)).ne'
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  have hr : rate (2/5) / kap = rate (1/2) := by
    rw [rate,ite_eq_right (by norm_num : (2/5:ℝ) ≠ 1/2),rate,ite_eq_left rfl,kap]
    field_simp
  have he : u - v / kap =
      (u - rate (1/2) * t) - (v - rate (2/5) * t) / kap := by
    rw [← hr]
    ring
  calc
    _ = |(u - rate (1/2) * t) - (v - rate (2/5) * t) / kap| := congrArg abs he
    _ ≤ _ := by
      refine (abs_sub _ _).trans ?_
      rw [abs_div,abs_of_pos kap_pos]

theorem solve (hg : Grh) : ∀ ε : ℝ, 0 < ε →
    ∃ X₀ : ℕ, 1025 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
    ∀ Y : ℕ, X ≤ Y → Y+H X ≤ 2*X →
      (∑ n ∈ J X Y, |((D n).card:ℝ) - ((A n).card:ℝ)/kap|) <
        ε*H X*X/(Real.log X)^2 := by
  intro ε he
  have hk := kap_pos
  have h₁ := one_band hg (1/2) (Or.inl rfl) (ε/4) (by positivity)
  have h₂ := one_band hg (2/5) (Or.inr rfl) (ε*kap/4) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h₁.and h₂)
  refine ⟨max 1025 N, le_max_left _ _, ?_⟩
  intro X hX Y hXY hYX
  have hlarge := (le_max_left 1025 N).trans hX
  have hv : valid X Y := ⟨hXY,hYX⟩
  obtain ⟨hd,ha⟩ := hN X ((le_max_right 1025 N).trans hX)
  specialize hd Y hv
  specialize ha Y hv
  have had : obs (1/2) = D := by funext n; simp [obs]
  have haa : obs (2/5) = A := by funext n; norm_num [obs]
  rw [had] at hd
  rw [haa] at ha
  have heq : (ε * kap / 4 * H X * X / L X ^ 2) / kap =
      ε / 4 * H X * X / L X ^ 2 := by
    field_simp
  have hz : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hl : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have ht : 0 < H X := Nat.ceil_pos.mpr (by positivity)
  have hpos : 0 < ε * H X *X/(Real.log X)^2 := by positivity
  refine lt_of_le_of_lt (sum_le_sum fun n (_hn : n ∈ J X Y) =>
    quotient_cancel ((D n).card:ℝ) ((A n).card:ℝ) (primeRow Y n)) ?_
  rw [sum_add_distrib,← sum_div]
  refine lt_of_le_of_lt (add_le_add hd (div_le_div_of_nonneg_right ha hk.le)) ?_
  rw [heq]
  unfold L
  apply lt_of_eq_of_lt _ (half_lt_self hpos)
  ring

end FB11
end
