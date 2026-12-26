import Conjectures.Collatz.InverseGridSplit.Uniform
import Conjectures.Collatz.InverseGridSplit.Residue

/- The powers of two below 3^k give a grid in the exponent.
Each grid point comes from an eligible endpoint. -/
noncomputable section
namespace IGRID
open Real

def E := exp (log 3 / log 2)

variable {k H d : ℕ}

private theorem exponent_le : log 3 / log 2 ≤ 2 := by
  rw [div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))]
  have h := log_le_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ) ≤ 2^2)
  simpa only [log_pow,Nat.cast_ofNat] using h

private theorem digit (hk : 0 < k) :
    (d:ℝ)/k ≤ log 3 / log 2 ↔ 2^d ≤ 3^k := by
  rw [div_le_div_iff₀ (by positivity) (log_pos (by norm_num : (1:ℝ)<2)),
    mul_comm (log 3),← log_pow,← log_pow,log_le_log_iff (by positivity) (by positivity)]
  norm_cast

private theorem cutoff (hk : 0 < k) (h : (d:ℝ)/k ≤ log 3 / log 2) : d ≤ 2*k := by
  have hd := h.trans exponent_le
  rw [div_le_iff₀ (by positivity : (0:ℝ)<k)] at hd
  exact_mod_cast hd

private theorem mesh {t : ℝ} (ht : t ≤ log 3 / log 2)
    (hl : (d:ℝ)/k ≤ t) (hu : t ≤ ((d:ℝ)+1)/k) :
    |exp ((d:ℝ)/k) - exp t| ≤ scale k := by
  have h4 : t ≤ 4 := by linarith only [ht,exponent_le]
  refine (exp_lip (hl.trans h4) h4).trans ?_
  rw [abs_of_nonpos (sub_nonpos.mpr hl)]
  unfold scale
  rw [show exp 4 / (k:ℝ) = exp 4 * (1/k) by ring]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [add_div] at hu
  linarith only [hu]

theorem below_E (hk : 0 < k) (hh : H < 3^k) : 1 ≤ value k H ∧ value k H ≤ E := by
  have hl : level k H ≤ Nat.log 2 (3^k) :=
    (level_mono k hh.le).trans (min_le_right _ _)
  have hp := (Nat.pow_le_pow_right (by decide : 0 < 2) hl).trans
    (Nat.pow_log_le_self _ (by positivity))
  exact ⟨one_le_exp_iff.mpr (by positivity),exp_le_exp.mpr ((digit hk).mpr hp)⟩

theorem near_E (hk : 0 < k) (hh : 3^k ≤ H) (hu : H ≤ 2*3^k) :
    |value k H - E| ≤ 2*scale k := by
  let d := Nat.log 2 (3^k)
  have hl : (d:ℝ)/k ≤ log 3 / log 2 := (digit hk).mpr (Nat.pow_log_le_self _ (by positivity))
  have hb : log 3 / log 2 ≤ ((d:ℝ)+1)/k := by
    have hn : ¬(2^(d+1) ≤ 3^k) := not_le.mpr (Nat.lt_pow_succ_log_self (by decide) _)
    have h := (not_le.mp (mt (digit hk).mp hn)).le
    simpa only [Nat.cast_add,Nat.cast_one] using h
  have he : level k (3^k) = d := min_eq_right (cutoff hk hl)
  refine (abs_sub_le _ (value k (3^k)) _).trans ?_
  rw [two_mul]
  refine add_le_add (value_gap hk hh hu (by positivity)) ?_
  unfold value E
  rw [he]
  exact mesh le_rfl hl hb

theorem realize_value {t : ℝ} (hk : 0 < k) (hl : 1 ≤ t) (hu : t ≤ E) :
    ∃ y : ℕ, Y k y ∧ |value k ((2^(2*k)*y) % (3^k)) - t| ≤ scale k := by
  have ht : 0 < t := lt_of_lt_of_le zero_lt_one hl
  have hu' : log t ≤ log 3 / log 2 := (log_le_iff_le_exp ht).mpr hu
  let d := ⌊log t * k⌋₊
  have hd : (d:ℝ)/k ≤ log t := (div_le_iff₀ (by positivity)).mpr
    (Nat.floor_le (mul_nonneg (log_nonneg hl) (Nat.cast_nonneg k)))
  have hb : log t ≤ ((d:ℝ)+1)/k := (le_div_iff₀ (by positivity)).mpr
    (Nat.lt_floor_add_one _).le
  have hz : 2^d % 3 ≠ 0 := by simpa using IRAD.zunit d (by decide : 1 % 3 ≠ 0)
  have hr : 2^d < 3^k := by
    refine lt_of_le_of_ne ((digit hk).mp (hd.trans hu')) ?_
    intro he
    exact hz (Nat.mod_eq_zero_of_dvd (he.symm ▸ dvd_pow_self 3 hk.ne'))
  obtain ⟨y,hy,hy',hy'',hres⟩ := realize hk hr hz
  refine ⟨y,⟨hy,hy',hy''⟩,?_⟩
  have h := mesh hu' hd hb
  rw [exp_log ht] at h
  rw [hres,value,level,Nat.log_pow (by decide),min_eq_right (cutoff hk (hd.trans hu'))]
  exact h

end IGRID
end
