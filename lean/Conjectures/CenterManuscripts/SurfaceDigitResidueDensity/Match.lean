import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitResidueDensity.Choose
import Conjectures.CenterManuscripts.SurfaceDigitResidueDensity.Height
import Conjectures.CenterManuscripts.SurfaceFilterBarrier.Decision

/-!
The absolute log error tends to zero along the selected sequence because the shifted weight is
little-o of the digit parameter. The interior gap then certifies the exact digit count.
-/

namespace SDR
noncomputable section
open Filter Topology Finset
open SurfaceCore SurfaceDigitLength SurfaceGrowthGap SFB
variable {D : Data} {M : ℕ} {F : E} {u w v : Word} {L : LiftHyp D}

open Real
lemma log_dig {z t : ℤ} {b : ℕ} (hz : 0 < z) (hb : 2 ≤ b)
    (h1 : ((t:ℝ)-1)*log b < log z) (h2 : log z < (t:ℝ)*log b) : (dig b z:ℤ) = t := by
  have hl := Real.log_pos (show (1:ℝ)<b by exact_mod_cast (show 1 < b from hb))
  have ha : (0:ℝ)<z := by positivity
  have h3 := log_lt_log ha (show (z:ℝ) < (b:ℝ)^dig b z by exact_mod_cast lt_pow_dig hb hz)
  have h4 := log_le_log (by positivity : (0:ℝ)<(b:ℝ)^(dig b z - 1))
    (show (b:ℝ)^(dig b z - 1) ≤ z by exact_mod_cast pow_dig_le hz)
  rw [log_pow] at h3 h4
  have h5 : 1 ≤ dig b z := by rw [dig_of_pos hz];omega
  rw [Nat.cast_sub h5,Nat.cast_one] at h4
  have h6 : (t:ℝ)-1 < dig b z := lt_of_mul_lt_mul_right (h1.trans h3) hl.le
  have h7 : (dig b z:ℝ)-1 < t := lt_of_mul_lt_mul_right (h4.trans_lt h2) hl.le
  have h8 : t-1 < (dig b z:ℤ) := by exact_mod_cast h6
  have h9 : (dig b z:ℤ)-1 < t := by exact_mod_cast h7
  omega

def factor (A b : ℕ) := 2*(A:ℝ)/log b
def logShift (A C : ℕ) := log C / (2*A)

lemma close_dig {C A b e : ℕ} (hC : 1 ≤ C) (hA : 1 ≤ A) (hb : 2 ≤ b)
    {t z : ℤ} {K y δ : ℝ} (ht : 1 ≤ t) (hz : 0 < z)
    (h1 : (Tv C A e b t:ℝ) * |log z - (y+δ)*log (Tv C A e b t)| ≤ K * (y+1))
    (h2 : (K*(y+1) + |y+δ| *(b+(A:ℝ)*(1+e))) / t < log b / 8)
    (h3 : 1/8 < (t:ℝ) - factor A b * (y+δ) * (logShift A C+log t))
    (h4 : (t:ℝ) - factor A b * (y+δ) * (logShift A C+log t) < 7/8) :
    (dig b z:ℤ) = t := by
  have hl := Real.log_pos (show (1:ℝ)<b by exact_mod_cast (show 1 < b from hb))
  obtain ⟨h5,h6⟩ := tv_err C A b e hC hA t ht
  have h7 : (0:ℝ)<t := by exact_mod_cast (show 0<t from ht)
  have h8 := (div_lt_iff₀ h7).mp h2
  have h9 : |log z - (y+δ)*(log C+2*A*log t)| < log b / 8 := by
    apply lt_of_mul_lt_mul_left _ h7.le
    rw [mul_comm _ (log b / 8)]
    apply lt_of_le_of_lt _ h8
    rw [show log z - (y+δ)*(log C+2*A*log t) =
      log z - (y+δ)*log (Tv C A e b t) + (y+δ)*(log (Tv C A e b t) - (log C+2*A*log t)) by ring]
    apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) h7.le).trans
    rw [mul_add,abs_mul,mul_left_comm (t:ℝ) |y+δ|]
    exact add_le_add ((mul_le_mul_of_nonneg_right (by exact_mod_cast h5) (abs_nonneg _)).trans h1)
      (mul_le_mul_of_nonneg_left h6 (abs_nonneg _))
  have he : factor A b * (y+δ) * (logShift A C+log t) * log b = (y+δ)*(log C+2*A*log t) := by
    unfold factor logShift;field_simp
  have h10 := mul_lt_mul_of_pos_right h3 hl
  have h11 := mul_lt_mul_of_pos_right h4 hl
  rw [sub_mul,he] at h10 h11
  apply log_dig hz hb <;> linarith [(abs_lt.mp h9).1,(abs_lt.mp h9).2]

variable {W : ℕ → Prop} {S : Setup W}
lemma digits_eventually (L : LiftHyp S.D) (hB : SIO.Budget S.D S.X) {b e : ℕ} (hb : 2 ≤ b)
    {t : ℕ → ℤ} (ht : Tendsto (fun n => (t n:ℝ)) atTop atTop) {w : ℕ → Word} {p : ℕ → Pt}
    (hw : ∀ n, Reduced (w n) ∧ (w n).head? = some 0)
    (hp : ∀ n, link S.X (S.T b e (t n)) e (w n) (p n))
    (h : let u := fun n => factor S.A b * ((wt (w n) (start S.D) 0:ℝ) + offset S.X)
         Tendsto (fun n => u n / t n) atTop (𝓝 0) ∧
         ∀ᶠ n in atTop, 1/8 < (t n:ℝ) - u n * (logShift S.A S.C+log (t n)) ∧
           (t n:ℝ) - u n * (logShift S.A S.C+log (t n)) < 7/8) :
    ∀ᶠ n in atTop, (dig b (p n 2):ℤ) = t n := by
  have ha : 1 ≤ S.A := by unfold Setup.A;omega
  have hc : 1 ≤ S.C := le_trans (by have := S.t2;omega) S.leC
  have ht' : Tendsto t atTop atTop := by
    apply tendsto_atTop.2;intro x
    filter_upwards [ht.eventually (eventually_ge_atTop (x:ℝ))] with n hn
    exact_mod_cast hn
  have hT : Tendsto (fun n => S.T b e (t n)) atTop atTop :=
    tendsto_atTop_mono' _ ((ht'.eventually (eventually_ge_atTop 1)).mono
      fun n hn => (tv_err _ _ b e hc ha _ hn).1) ht'
  obtain ⟨K,_,hk⟩ := log_z S.good L hB e
  let y n := (wt (w n) (start S.D) 0:ℝ)
  have hl := Real.log_pos (show (1:ℝ)<b by exact_mod_cast (show 1 < b from hb))
  have hf : 0 < factor S.A b := by unfold factor; positivity
  have hu : Tendsto (fun n => (y n+offset S.X)/(t n:ℝ)) atTop (𝓝 0) := by
    have h1 := h.1.div_const (factor S.A b)
    rw [zero_div] at h1
    apply h1.congr'
    filter_upwards with n
    change factor S.A b * (y n + offset S.X) / t n / factor S.A b = _
    rw [div_right_comm,mul_div_cancel_left₀ _ hf.ne']
  have hv : Tendsto (fun n => (K*(y n+1)+|y n+offset S.X| *(b+(S.A:ℝ)*(1+e)))/t n)
      atTop (𝓝 0) := by
    have h1 := ((hu.add ((tendsto_const_nhds (x:=1-offset S.X)).div_atTop ht)).const_mul K).add
      (hu.abs.mul_const (b+(S.A:ℝ)*(1+e)))
    simp only [add_zero,mul_zero,abs_zero,zero_mul] at h1
    apply h1.congr'
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
    rw [abs_div,abs_of_pos hn]; ring
  filter_upwards [ht'.eventually (eventually_ge_atTop 1),hT.eventually hk,
    hv.eventually (gt_mem_nhds (by positivity : 0 < log b / 8)),h.2] with n hn h1 h2 h3
  have h4 := hp n
  have hz := (core_at S.good S.X (S.size b e _) e _ (hw n).1 _ _ _ h4.1 h4.2.1 h4.2.2).2.2.1
  exact close_dig hc ha hb hn hz (h1 (S.size _ _ _) (S.env_good _ _ _) _ (hw n).1 (hw n).2 _ h4)
    h2 h3.1 h3.2

end
end SDR
