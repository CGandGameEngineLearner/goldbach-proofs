import RectCharacter
import RectGamma

open Real Finset TernaryGoldbach.Explicit
noncomputable section
namespace GoldbachEnergy

theorem dn_order_box {d Q : ℕ} [NeZero d] (hd : d ≤ Q) : DN d ≤ DN Q := by
  have hp : (0:ℝ)<d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have h : (d:ℝ) ≤ Q := by exact_mod_cast hd
  unfold DN
  apply Real.log_le_log (by positivity)
  gcongr

theorem three_le_dn {Q : ℕ} (hq : 0<Q) : 3 ≤ DN Q := by
  have hp : (1:ℝ) ≤ Q := by exact_mod_cast hq
  have hbase : (27:ℝ) ≤ 512*(Q:ℝ)^9*((Q:ℝ)+1)/0.355 := by
    have h := one_le_pow₀ hp (n:=9)
    rw [le_div_iff₀ (by norm_num)]
    nlinarith only [mul_le_mul h (show (1:ℝ) ≤ (Q:ℝ)+1 by linarith) (by norm_num) (by positivity)]
  apply (Real.le_log_iff_exp_le (lt_of_lt_of_le (by norm_num) hbase)).mpr
  have e : Real.exp 3 ≤ 27 := by
    rw [show (3:ℝ)=(3:ℕ)*(1:ℝ) by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 3).trans (by norm_num)
  exact e.trans hbase

def trivialBox (Q : ℕ) (a b U V θ : ℝ) :=
  logBP Q 0/Real.log 5 * logNormBox a b U V θ

theorem conductor_on_box {q Q : ℕ} {N δ a b U V θ R gap G GU : ℝ} {g u : ZeroTiling}
    (hq : 0 < q) (hQ : q ≤ Q) (hn : 0<N) (ha : a ≤ Real.log N) (hb : Real.log N ≤ b)
    (hU : 0<U) (hu : U ≤ ‖twistRate δ‖) (hv : ‖twistRate δ‖ ≤ V) (ht : |(twistRate δ).arg| ≤ θ)
    (hR : 0<R) (hr : R ≤ Real.sqrt N) (hgap : 0<gap ∧ gap ≤ gapAngle (twistRate δ))
    (hg : ∀ (d : ℕ) [NeZero d], d ≤ Q → gammaBudget d (twistRate δ) g ≤ G)
    (hgu : ∀ (d : ℕ) [NeZero d], d ≤ Q → gammaBudget d 1 u ≤ GU) :
    conductorBudget q N δ g u ≤ Real.sqrt N*G+(GU+7+trivialBox Q a b U V θ+verticalBox (DN Q) V R gap) := by
  have h3 := three_le_dn (hq.trans_le hQ)
  have hd0 : 0 ≤ DN Q := by linarith
  have hcoef : 0 ≤ leftCoeff (DN Q) := by unfold leftCoeff; positivity
  have hnorm := logNorm_in_box hn ha hb hU hu hv ht
  have hlog : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have char_le (d : ℕ) [NeZero d] (hd : d ≤ Q) (D : ℝ) (hD : D ≤ DN Q) :
      charBudget d D N δ g u ≤ Real.sqrt N*G+(GU+7+trivialBox Q a b U V θ+verticalBox (DN Q) V R gap) := by
    have h1 := mul_le_mul (div_le_div_of_nonneg_right (logBP_order hd 0) hlog) hnorm
      (norm_nonneg _) (div_nonneg ((logBP_nonneg d 0).trans (logBP_order hd 0)) hlog)
    have h2 := mul_le_mul_of_nonneg_left (hg d hd) (Real.sqrt_nonneg N)
    have h3 := hgu d hd
    have h4 := vertical_in_box hn hR hr hv hgap.1 hgap.2 hD hcoef
    unfold charBudget residueBudget trivialBox
    rw [show (10:ℝ)/2=5 by norm_num]
    unfold logBP at h1 ⊢
    linarith only [h1,h2,h3,h4]
  unfold conductorBudget
  apply max_le
  · exact char_le 1 (by omega) 3 h3
  · apply sup'_le; intro d hd
    have hdq : d ≤ q := by rcases mem_insert.mp hd with he|he; omega; exact Nat.le_of_dvd hq (Nat.mem_divisors.mp he).1
    have hd0 : 0 < d := by rcases mem_insert.mp hd with he|he; omega; exact Nat.pos_of_mem_divisors he
    letI : NeZero d := ⟨hd0.ne'⟩
    exact char_le d (hdq.trans hQ) (DN d) (dn_order_box (hdq.trans hQ))

#print axioms conductor_on_box
end GoldbachEnergy
