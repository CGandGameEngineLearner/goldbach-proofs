import Conjectures.EdgePublic.FerroCycleDensityMagnetization.Tiles

noncomputable section
namespace FTOD.CD
open Filter Matrix Axis Equiv Finset Two
open scoped Topology Classical

variable {r l w : ℕ} {β m : ℝ}

def phaseW (h : r ≤ l) (β m : ℝ) (q : ℕ) (p : Letter w) :=
  thermal l β (pol (boxSites r l) m q * lift h (tileSum p r)) / V r

private def driftW (B : Finset (X l)) (β m : ℝ) (q : ℕ) (ρ : Perm (X l)) :=
  thermal l β (pol B m q * sym ρ) - fee m q * thermal l β (sym ρ)

private lemma word_both (s : Scale) (hb : 0 < β) (hg : Mag β m) (hs : s.SquareFloor β m)
    (q : ℕ) (ρ : ∀ n, Perm (X (s.l n))) :
    Tendsto (fun n => driftW (s.block n) β m q (ρ n)) atTop (𝓝 0) := by
  have h := ((word_mark s hb hg hs q ρ).add
    (word_mark s hb hg hs q (fun n => (ρ n)⁻¹))).div_const 2
  rw [add_zero,zero_div] at h
  refine h.congr fun n => ?_
  rw [driftW,sym,reverse_T,Matrix.mul_smul,mul_add,thermal_smul,thermal_smul,heat_add,heat_add]
  ring

private lemma word_uniform (s : Scale) (hb : 0 < β) (hg : Mag β m) (hs : s.SquareFloor β m)
    (q : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ρ, |driftW (s.block n) β m q ρ| < ε := by
  have hx (n : ℕ) : ∃ ρ : Perm (X (s.l n)),
      (∀ τ, |driftW (s.block n) β m q τ| < ε) ∨
      ε ≤ |driftW (s.block n) β m q ρ| := by
    by_cases h : ∀ τ, |driftW (s.block n) β m q τ| < ε
    · exact ⟨1,.inl h⟩
    push Not at h
    obtain ⟨ρ,hρ⟩ := h
    exact ⟨ρ,.inr hρ⟩
  choose ρ hρ using hx
  filter_upwards [Metric.tendsto_nhds.mp (word_both s hb hg hs q ρ) ε he] with n hn
  rw [Real.dist_eq,sub_zero] at hn
  exact (hρ n).resolve_right (not_le.mpr hn)

private lemma word_average (h : r ≤ l) (hw : w+3 ∣ r+3) (β m : ℝ)
    (q : ℕ) (p : Letter w) {ε : ℝ}
    (he : ∀ ρ, |driftW (boxSites r l) β m q ρ| < ε * V w) :
    |phaseW h β m q p - fee m q * obs p l β / V w| ≤ ε := by
  have hr := volume_pos r
  have hv := volume_pos w
  have hc := tile_count hw
  have hsum : fee m q * obs p l β / V w =
      (∑ _j : ↥(grid w r), fee m q * obs p l β) / V r := by
    rw [sum_const,nsmul_eq_mul,card_univ, div_eq_div_iff hv.ne' hr.ne',← hc]
    ring
  rw [hsum,phaseW,tileSum,map_sum,mul_sum,thermal_sum,← sub_div,
    ← sum_sub_distrib,abs_div,Nat.abs_cast,div_le_iff₀ hr]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : ↥(grid w r), ε * V w := by
      refine sum_le_sum fun j _ => ?_
      rw [← tile_mean h hw p j,tile_lift]
      exact (he _).le
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ,← hc]; ring

theorem tile_match (s : Scale) (hb : 0 < β) (hg : Mag β m) (hs : s.SquareFloor β m)
    (q : ℕ) (p : Letter w) (hw : ∀ n, w+3 ∣ s.r n+3) :
    Tendsto (fun n => phaseW (s.le n) β m q p -
      fee m q * obs p (s.l n) β / V w) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hd := mul_pos (half_pos he) (volume_pos w)
  filter_upwards [word_uniform s hb hg hs q hd] with n hn
  rw [Real.dist_eq,sub_zero]
  exact (word_average (s.le n) (hw n) β m q p hn).trans_lt (half_lt_self he)

end FTOD.CD
