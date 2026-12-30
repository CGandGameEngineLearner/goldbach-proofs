import Index182
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open PowerSeries
noncomputable section

variable {K : Type} [NormedField K] [IsAlgClosed K]

def radius (x : K) {n : ℕ} (hn : 0 < n) := ‖(IsAlgClosed.exists_pow_nat_eq x hn).choose‖

theorem radius_pow (x : K) {n : ℕ} (hn : 0 < n) : radius x hn ^ n = ‖x‖ := by
  rw [radius,← norm_pow,(IsAlgClosed.exists_pow_nat_eq x hn).choose_spec]

theorem radius_nonneg (x : K) {n : ℕ} (hn : 0 < n) : 0 ≤ radius x hn := norm_nonneg _

theorem radius_pos (x : K) {n : ℕ} (hn : 0 < n) (h : 0 < ‖x‖) : 0 < radius x hn := by
  apply (pow_lt_pow_iff_left₀ le_rfl (radius_nonneg x hn) hn.ne').mp
  rwa [zero_pow hn.ne',radius_pow]

theorem radius_lt (x : K) {n : ℕ} (hn : 0 < n) (h : ‖x‖ < 1) : radius x hn < 1 := by
  apply (pow_lt_pow_iff_left₀ (radius_nonneg x hn) zero_le_one hn.ne').mp
  rwa [radius_pow,one_pow]

theorem radius_le {x y : K} {n : ℕ} (hn : 0 < n) (h : ‖x‖ ≤ ‖y‖) :
    radius x hn ≤ radius y hn := by
  apply (pow_le_pow_iff_left₀ (radius_nonneg x hn) (radius_nonneg y hn) hn.ne').mp
  rwa [radius_pow,radius_pow]

theorem radius_scale (x : K) {m n e : ℕ} (hm : 0 < m) (hn : 0 < n) (h : n = m * e) :
    radius x hm = radius x hn ^ e := by
  apply (pow_left_inj₀ (radius_nonneg x hm) (pow_nonneg (radius_nonneg x hn) e) hm.ne').mp
  rw [radius_pow,← pow_mul,mul_comm e,← h,radius_pow]
#print axioms radius_scale
