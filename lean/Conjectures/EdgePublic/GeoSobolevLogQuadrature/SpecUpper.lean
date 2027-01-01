import Conjectures.EdgePublic.GeoSobolevLogQuadrature.SpecBands
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.SpecDyad
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.SpecTerm

noncomputable section
namespace GSQ

variable {n J : ℕ} {β : ℝ} {P : ℕ → ℝ → ℝ}

lemma spec_rescale (β : ℝ) {J R C : ℝ} (hj : 0 < J) (hr : 0 < R) (E : ℝ) :
    (R^2)^(β-2) * J^(-2*β) * (C * J^4 * E) =
      C * (1/8:ℝ)^(4-2*β) * ((8*J/R)^(4-2*β) * E) := by
  have he : (R^2)^(β-2) = R^(-(4-2*β)) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hr.le]
    push_cast
    ring_nf
  have hJ : J^(-2*β) * J^4 = J^(4-2*β) := by
    rw [← Real.rpow_natCast,← Real.rpow_add hj]
    push_cast
    ring_nf
  have hh : (1/8:ℝ)^(4-2*β) * (8*J/R)^(4-2*β) = R^(-(4-2*β)) * J^(4-2*β) := by
    rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/8) (by positivity),
      show (1/8:ℝ)*(8*J/R) = J/R by ring, Real.div_rpow hj.le hr.le,Real.rpow_neg hr.le]
    ring
  rw [he]
  linear_combination R^(-(4-2*β)) * C * E * hJ - C * E * hh

lemma spec_band_scaled (β r : ℝ) (hr : 0 < r) :
    r^(4-2*β) * (if r < 1 then r ^ ((1:ℝ)/8) else r ^ (-(2:ℝ))) =
    specRate (4+1/8-2*β) (2-2*β) r := by
  unfold specRate
  split <;> rw [← Real.rpow_add hr] <;> ring_nf

lemma spec_partial (hs : SpecCapEnergy) (hb : 1 < β) (hb' : β < 201/100) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ x : Fin n → CQ.Y,
    CapScale.Opt 0 x → ∀ M : ℕ,
    (∑ l ∈ Finset.range M, specTerm β x (l+1)) ≤ C := by
  obtain ⟨D,hd,hD⟩ := spec_band_data hs
  have ha : 0 < 4+1/8-2*β := by linarith
  have hz : 2-2*β < 0 := by linarith
  let C := D * (1/8:ℝ)^(4-2*β)
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C * specBudget (4+1/8-2*β) (2-2*β),mul_pos hc (spec_budget_pos ha hz),?_⟩
  intro n hn x hx M
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let R := Real.sqrt (n:ℝ)
  have hr : 0 < R := Real.sqrt_pos.mpr hn'
  have he : R^2 = (n:ℝ) := Real.sq_sqrt hn'.le
  apply spec_dyadic_bound ha hz _ (spec_nn β x) hc.le (by positivity : 0 < 8/R)
  intro J hj
  have hj' : (0:ℝ) < J := by exact_mod_cast hj
  have hh := hD n hn x hx J hj
  apply (spec_band_ineq x hn hj hb).trans
  apply (mul_le_mul_of_nonneg_left hh (by positivity :
    0 ≤ (n:ℝ)^(β-2)*(J:ℝ)^(-2*β))).trans
  let r := 8*(J:ℝ)/R
  let e := if r < 1 then r ^ ((1:ℝ)/8) else r ^ (-(2:ℝ))
  change (n:ℝ)^(β-2)*(J:ℝ)^(-2*β)*(D*(J:ℝ)^4*e) ≤
    C * specRate (4+1/8-2*β) (2-2*β) (8/R*J)
  have hi := spec_rescale β (C:=D) hj' hr e
  rw [he] at hi
  rw [hi,show 8/R*(J:ℝ) = r by unfold r; ring]
  exact le_of_eq (congrArg (fun y => C*y) (spec_band_scaled β r (by unfold r; positivity)))

lemma spec_series (h : CQ.Leg P) (β : ℝ) (x : Fin n → CQ.Y) (hn : 2 ≤ n)
    (C : ℝ) (hh : ∀ M : ℕ, (∑ l ∈ Finset.range M, specTerm β x (l+1)) ≤ C) :
    Summable (equalTerm β P x) ∧ (∑' l, equalTerm β P x l) * (n:ℝ)^β ≤ C := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hb (M : ℕ) :
      (∑ l ∈ Finset.range M, equalTerm β P x l) ≤ C / (n:ℝ)^β := by
    rw [le_div_iff₀ (by positivity),mul_comm,Finset.mul_sum]
    simpa only [spec_scale h β x hn] using hh M
  exact ⟨summable_of_sum_range_le (equal_nn h β x) hb,
    (le_div_iff₀ (by positivity)).mp (Real.tsum_le_of_sum_range_le (equal_nn h β x) hb)⟩

end GSQ
