import Conjectures.EdgePublic.FerroDisjointBlockDeficit.Single
import Conjectures.EdgePublic.FerroDisjointBlockDeficit.Select
import Conjectures.EdgePublic.FerroDisjointBlockDeficit.CutFloor
import Conjectures.EdgePublic.FerroDisjointBlockDeficit.UpperWindow
import Conjectures.EdgePublic.FerroDisjointBlockDeficit.LowerResult

noncomputable section
namespace FTOD.EndWindow
open Filter Finset Axis
open scoped Classical Topology

variable {r l q : ℕ} {β m t s a ε u : ℝ}

def slopeK (q : ℕ) (m : ℝ) := (q:ℝ)*m^(2*(q-1))

private lemma log_bound {w z h b d : ℝ} (hw : 0 < w) (hz : 0 < z)
    (hh : 0 < h) (he : w ≤ Real.exp b * Real.sqrt (z * (Real.exp d * h))) :
    Real.log w ≤ Real.log z + b + (d + Real.log (h / z))/2 := by
  have hi := Real.log_le_log hw he
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity),Real.log_exp,
    Real.log_sqrt (by positivity),Real.log_mul hz.ne' (by positivity),
    Real.log_mul (Real.exp_pos _).ne' hh.ne',Real.log_exp] at hi
  rw [Real.log_div hh.ne' hz.ne']
  linarith only [hi]

private lemma sign_k (m : ℝ) (hq : 1 ≤ q) :
    slopeK q m * m^2 = (q:ℝ)*m^(2*q) := by
  unfold slopeK
  rw [mul_assoc, ← pow_add,show 2*(q-1)+2=2*q by omega]

theorem log_upper (hr : r+3 ∣ l+3) (hb : 0 < β) (ht : 0 ≤ t)
    (hc : cost (V r)*t ≤ 1/2) (hs : 0 < s) (hs' : 2*s ≤ 1) (hq : 1 ≤ q)
    (hu : 0 < u) (he : 2*s*slopeK q m = u * V r)
    (hrate : rate β u r l ≤ -(m^2)+ε)
    (hw : 0 < window (boxSites r l) (grid r l) β t q s) :
    Real.log (window (boxSites r l) (grid r l) β t q s) ≤
      Real.log (part l β 0) + 4 * cost (V r)*t*(1+s*(grid r l).card) +
      s * (grid r l).card * (-(m^(2*q)) + slopeK q m * ε) := by
  have hl : r ≤ l := Nat.le_of_add_le_add_right (Nat.le_of_dvd (by omega) hr)
  have hh := window_bound (grid_tiling hr) hb ht
    (by rw [boxSites_card hl];exact hc) hs.le hs' hq m
  rw [boxSites_card hl,mul_assoc (2*s) (q:ℝ),← slopeK,he,
    mul_div_cancel_right₀ _ (volume_pos r).ne'] at hh
  refine (log_bound hw (part_zero l hb) (raw_pos hb (quad_transpose _ _) _ _) hh).trans ?_
  have h0 := (div_le_iff₀ (mul_pos hu (volume_pos l))).mp hrate
  have unit : u * (V l:ℝ) = 2*s*slopeK q m*(grid r l).card := by
    rw [← grid_volume hr,he]; ring
  rw [unit] at h0
  linarith only [h0,congrArg (fun y : ℝ => s*(grid r l).card*y) (sign_k m hq)]

theorem log_lower (hr : r+3 ∣ l+3) (hb : 0 < β) (ht : 0 < t)
    (ht' : t ≤ β/2) (hs : 0 < s) (ha : 0 < a) (ha' : a ≤ 1) (q k : ℕ)
    (hsmall : s * envelope t 1 (q*reach r) ≤ 1/2) :
    0 < window (boxSites r l) (grid r l) β t q s ∧
    Real.log (part l β 0) - a * (V l:ℝ) -
      s * (grid r l).card * (radius (boxSites r l) β a k q + (drift (q*reach r) k a + t*tax r q k)) -
      2*(s*envelope t 1 (q*reach r))^2 * (grid r l).card ≤
      Real.log (window (boxSites r l) (grid r l) β t q s) := by
  have hl : r ≤ l := Nat.le_of_add_le_add_right (Nat.le_of_dvd (by omega) hr)
  obtain ⟨P⟩ := expansion_exists (grid_tiling hr) q
  obtain ⟨hw,h⟩ := window_lower P k ht ht' hs.le ha.le zero_le_one hsmall (base_pos _ hb _ _)
  have hc := Real.log_le_log (Real.exp_pos _) (lap_min l hb ha.le k)
  rw [Real.log_exp,lap_eq,Real.log_div (base_pos l hb a k).ne' (part_zero _ hb).ne'] at hc
  have hu := sum_le_sum (s := (univ : Finset ↥(grid r l)))
    (fun j _ => one_slot hl P j k ha.le ha' ht.le ht' hb)
  rw [← Finset.sum_div,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] at hu
  rw [mul_div_assoc] at h
  exact ⟨hw,(le_trans (by linarith only [hc, mul_le_mul_of_nonneg_left hu hs.le]) h)⟩

end FTOD.EndWindow
