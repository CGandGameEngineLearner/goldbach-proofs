import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z22Blend

section PartSquareSample
noncomputable section
namespace Shape
open Quarter Finset Complex BH04
open scoped Classical
variable {K k n : ℕ} {V R : ℝ} {ω : Pick K}

def sqMark (K : ℕ) (a : BlkIdx K → ℝ) (e : BlkIdx K) : Wave :=
  val (flag K true e * a e) * atom (2*Real.log (mBlk K e))
def upSquare (ω : Pick K) : Wave := ∑ e, sqMark K (hit ω) e
def meanSquare (K k : ℕ) : Wave := ∑ e, sqMark K (qBlk K k) e

lemma atom_scale (x t a : ℝ) : atom (a*x) t = atom x (a*t) := by
  unfold atom osc;congr 3;ring

lemma sqMark_sum (K : ℕ) (a : BlkIdx K → ℝ) (t : ℝ) :
    (∑ e, sqMark K a e) t = ∑ e, freqW K true (2*t) e * (a e:ℂ) := by
  rw [wave_sum];refine sum_congr rfl fun e _ => ?_
  rw [sqMark,Pi.mul_apply,atom_scale,freqW,val,ofReal_mul,atom];ring

lemma sqPick (ω : Pick K) (k : ℕ) (t : ℝ) :
    upSquare ω t - meanSquare K k t = cpick K k (freqW K true (2*t)) ω := by
  rw [upSquare,meanSquare,sqMark_sum,sqMark_sum,cpick,←sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  cases hw : ω e <;> simp [hit,etaE,hw,mul_sub]

lemma sqMean (hK : minK ≤ (K:ℝ)) (k : ℕ) (t : ℝ) :
    meanSquare K k t =
      (3:ℂ)^((↑(2*t):ℂ)*I) *
        ((MBlk K k:ℂ)/(↑(K^2:ℕ)) * pSum (K^2) (-((↑(2*t):ℂ)*I))) := by
  rw [meanSquare,sqMark_sum,Fintype.sum_sum_type,
    sum_eq_zero (s:=univ) (f:=fun p : ↥(Q1Set K) => freqW K true (2*t) (Sum.inr p) *
      (qBlk K k (Sum.inr p):ℂ)) (by simp [freqW,flag]),add_zero,
    pSum,mul_sum,mul_sum,←sumAB (K:=K)]
  refine sum_congr rfl fun ab _ => ?_
  rw [freqW,flag,ite_eq_left rfl,ofReal_one,one_mul,qBlk,pick,
    ←show atom (Real.log (mBlk K (Sum.inl ab))) (2*t) =
      osc (2*t) (Real.log (mBlk K (Sum.inl ab))) from rfl,
    ←cast_cpow _ (mpos hK _),mBlk,three,cpow_three,neg_neg]
  push_cast;ring

lemma sqMain (hK : minK ≤ (K:ℝ)) (k : ℕ) (t : ℝ) :
    meanSquare K k t - squareWave K k t =
    (3:ℂ)^((↑(2*t):ℂ)*I) * discrepancy (MBlk K k) (K^2) (-((↑(2*t):ℂ)*I)) := by
  have hn : 1 ≤ K^2 := by have := N_ge hK;omega
  have hn' : ((↑(K^2:ℕ)):ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  rw [sqMean hK,discrepancy,mul_sub,mul_sub,pole_mul hn,neg_neg,sub_neg_eq_add]
  congr 1
  rw [squareWave,atom_add,Pi.mul_apply,blockL,base,←cast_cpow _ hn]
  have he := cast_cpow 3 (by decide) (2*t)
  simp only [Nat.cast_ofNat] at he
  rw [←he]
  field_simp <;> ring

lemma growth_double (t : ℝ) : growth (2*t) ≤ 2*growth t := by
  have he : 1+|2*t| ≤ 2*(1+|t|) := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)];linarith
  have hl := Real.log_le_log (by positivity) he
  rw [Real.log_mul (by norm_num) (by positivity)] at hl
  unfold growth
  linarith [Real.log_two_lt_d9,Real.log_nonneg (by simp : 1 ≤ 1+|t|)]

lemma Raw.sqMain_bound (h : Raw K k) (hRH : RiemannHypothesis) (t : ℝ) :
    ‖meanSquare K k t - squareWave K k t‖ ≤ 2*growth t := by
  have hu := discrepancy_bound hRH h.hK le_rfl k (s:=-((↑(2*t):ℂ)*I)) (by simp)
  have hh := cast_cpow 3 (by decide) (2*t)
  simp only [Nat.cast_ofNat] at hh
  rw [sqMain h.hK,hh,norm_mul,atom_norm,one_mul]
  apply hu.trans
  simp only [neg_re,mul_I_re,ofReal_im,neg_zero,Real.rpow_zero,mul_one,
    neg_im,mul_I_im,ofReal_re,abs_neg]
  refine (mul_le_of_le_one_left (Real.log_nonneg (by linarith [abs_nonneg (2*t)])) ?_).trans
    ((growth_log _).trans (growth_double t))
  rw [div_le_one (by linarith [(aBox_bounds h.hK).hlogN])]
  linarith [h.hL,(aBox_bounds h.hK).hlogN]

lemma Chosen.sqDiff (h : Chosen k V R ω) (hRH : RiemannHypothesis) (t : ℝ) :
    ‖upSquare ω t - squareWave K k t‖ ≤
      70 * Real.sqrt K * blockL K * growth t := by
  have he := h.toRaw.logbig
  have hb := growth_one t
  have hk : 1 ≤ Real.sqrt K := Real.one_le_sqrt.mpr (by linarith [(aBox_bounds h.hK).hK_ge])
  have hz : Real.sqrt (freqL K (2*t)) ≤ 5*blockL K * growth t := by
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (by linarith) (growth_pos t).le,?_⟩
    have hu : freqL K (2*t) ≤ 5*blockL K * growth t := by
      have h1 : Real.log (1+|2*t|) ≤ 2*growth t := (le_add_of_nonneg_left zero_le_one).trans
        (growth_double t)
      change 3 * blockL K + Real.log (1+|2*t|) ≤ _
      nlinarith
    exact hu.trans (le_self_pow₀ (by nlinarith) (by decide))
  apply (norm_sub_le_norm_sub_add_norm_sub _ (meanSquare K k t) _).trans
  rw [sqPick ω k]
  apply (add_le_add ((h.freq true _).trans
    (mul_le_mul_of_nonneg_left hz (by positivity))) (h.toRaw.sqMain_bound hRH t)).trans
  nlinarith only [mul_le_mul_of_nonneg_right
    (show 1 ≤ Real.sqrt K * blockL K by nlinarith) (growth_pos t).le,growth_pos t]
end Shape
end
end PartSquareSample
