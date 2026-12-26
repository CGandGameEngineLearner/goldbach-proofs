import Conjectures.TriangleLogSaving.Ra01.Gain
import Conjectures.TriangleLogSaving.Ra01.Exponential

namespace RAOne.LB.Rule
open Finset Real Ra05Graph LatinAsymptotics
variable {k m s : ℕ} (R : Rule ℚ k m s)

def gurvQ (d : ℕ) : ℚ := (((d:ℚ)-1)/d)^(d-1)
def normQ : ℚ :=
  let q := m-16
  (m.factorial:ℚ) / ((q.factorial:ℚ)/(q:ℚ)^q) * R.p^s

def logChecks (μ U V b : ℚ) : Bool :=
  expOK R.normQ (μ+16*U+b) 4096 &&
  allFinAux (fun d => expOK (1/gurvQ d) (-(U+V*d)) 128) (m+1) &&
  allFinAux (fun e => if R.mass e = 0 then true else
    expOK (1/R.mass e) (R.col e + V * copies k * e - b/m) 256) (k+1)

lemma log_norm {μ U b : ℚ} (hp : 0 < R.toReal.p)
    (hc : expOK R.normQ (μ+16*U+b) 4096 = true) :
    log m.factorial - log (tailFac (m-16)) + s*log R.toReal.p ≤
    (μ:ℝ)+16*U+b := by
  have hf : 0 < (m.factorial:ℝ) := by positivity
  have ht := tailFac_pos (m-16)
  have he : (R.normQ:ℝ) = m.factorial / tailFac (m-16) * R.toReal.p ^ s := by
    simp only [normQ, tailFac,toReal]
    push_cast
    rfl
  have hn : (0:ℝ) < R.normQ := by rw [he]; positivity
  have hu := log_upper _ _ _ (by exact_mod_cast hn : 0 < R.normQ) hc
  rw [he,log_mul (by positivity) (by positivity),log_div hf.ne' ht.ne',log_pow] at hu
  push_cast at hu
  exact hu

lemma log_gurvQ {U V : ℚ} (d : ℕ) (h : expOK (1/gurvQ d) (-(U+V*d)) 128 = true) :
    (U:ℝ)+V*d ≤ log (gurvitsG d) := by
  have heg : (gurvQ d:ℝ) = gurvitsG d := by simp [gurvQ,gurvitsG]
  have hp : 0 < gurvQ d := by exact_mod_cast (heg.symm ▸ gurvitsG_pos d : (0:ℝ)<gurvQ d)
  have hu := log_lower _ _ _ hp h
  rw [heg] at hu
  push_cast at hu
  exact hu

lemma log_mass {V b : ℚ} (e : ℕ) (he : 0 < R.toReal.mass e)
    (h : (if R.mass e = 0 then true else
      expOK (1/R.mass e) (R.col e + V * copies k * e - b/m) 256) = true) :
    (b:ℝ)/m ≤ R.toReal.col e + V * copies k * e + log (R.toReal.mass e) := by
  have heq : (R.mass e:ℝ) = R.toReal.mass e := by simp [mass,toReal]
  have hp : 0 < R.mass e := by exact_mod_cast (he.trans_eq heq.symm)
  rw [ite_eq_right hp.ne'] at h
  have hu := log_upper _ _ _ (by positivity) h
  push_cast at hu
  rw [heq, one_div, log_inv] at hu
  change (b:ℝ)/m ≤ (R.col e:ℝ) + _ + _
  linarith only [hu]

theorem checked_gain (E : Fin k → Fin m → Bool) (h : k+(k+s) = m) (hk : k = 16 ∨ k = 8)
    {μ U V b : ℚ} (hp : 0 < R.toReal.p) (hc : R.logChecks μ U V b = true)
    (ht : ∀ j, 0 < R.toReal.T (colDeg E) j) :
    log m.factorial - gain (board (order h) E) -
      (∑ j, log (R.toReal.T (colDeg E) j)) + s*log R.toReal.p ≤
      (μ:ℝ) + ∑ j, R.toReal.col (colDeg E j) := by
  simp only [logChecks,Bool.and_eq_true] at hc
  have h0 := R.log_norm hp hc.1.1
  have h1 := gain_lower E h hk (U:=U) (V:=V) (fun d hd =>
    log_gurvQ d (allFinAux_sound hc.1.2 d (Nat.lt_succ_of_le hd)))
  have h2 : (∑ _j : Fin m, (b:ℝ)/m) ≤
      ∑ j, (R.toReal.col (colDeg E j) + V * copies k * colDeg E j +
        log (R.toReal.T (colDeg E) j)) := by
    exact sum_le_sum fun j _ => R.log_mass _ (ht j)
      (allFinAux_sound hc.2 _ (Nat.lt_succ_of_le (col_le E j)))
  have hm : 0 < m := by omega
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity),
    sum_add_distrib, sum_add_distrib, ← mul_sum] at h2
  linarith only [h0,h1,h2]

end RAOne.LB.Rule
