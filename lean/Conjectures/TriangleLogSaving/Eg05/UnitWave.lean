import Conjectures.TriangleLogSaving.Eg05.ArcLift
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Mathlib.Analysis.PSeries

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05.Fourier

variable {L Q n m : ℕ} [NeZero L]

def units (q : ℕ) := (range q).filter (fun a => a.Coprime q)

lemma units_card (q : ℕ) : (units q).card = q.totient := by
  rw [Nat.totient_eq_card_coprime,units]
  simp only [Nat.coprime_comm]

def amplitude (t : ZMod L) : ℝ := 1/(addOrderOf t).totient
def meanWave (t : ZMod L) : ℂ :=
  ((ArithmeticFunction.moebius (addOrderOf t) : ℤ):ℂ)/(addOrderOf t).totient

lemma amp_pos (t : ZMod L) : 0 < amplitude t := by
  have := Nat.totient_pos.mpr (addOrderOf_pos t)
  unfold amplitude
  positivity

lemma amp_le_one (t : ZMod L) : amplitude t ≤ 1 :=
  one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (by exact_mod_cast Nat.totient_pos.mpr (addOrderOf_pos t)) |>.trans_eq (by norm_num)

omit [NeZero L] in
lemma norm_meanWave (t : ZMod L) : ‖meanWave t‖ ≤ amplitude t := by
  unfold meanWave amplitude
  rw [norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (GoldbachDensity.norm_moebius_le _) (by positivity)

lemma ord_scale_coprime (t : ZMod L) (hc : (addOrderOf t).Coprime m) :
    addOrderOf ((m:ZMod L)*t) = addOrderOf t := by
  rw [← nsmul_eq_mul,addOrderOf_nsmul,hc.gcd_eq_one,Nat.div_one]

lemma mean_scale (t : ZMod L) (hc : (addOrderOf t).Coprime m) :
    meanWave ((m:ZMod L)*t) = meanWave t := by
  rw [meanWave,ord_scale_coprime t hc] <;> rfl

lemma amp_scale (t : ZMod L) (hc : (addOrderOf t).Coprime m) :
    amplitude ((m:ZMod L)*t) = amplitude t := by
  rw [amplitude,ord_scale_coprime t hc] <;> rfl

lemma amp_monotone {K : ℕ} [NeZero K] {t : ZMod L} {u : ZMod K}
    (hd : addOrderOf t ∣ addOrderOf u) : amplitude u ≤ amplitude t := by
  have h := Nat.totient_pos.mpr (addOrderOf_pos t)
  exact one_div_le_one_div_of_le (by positivity)
    (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.totient_pos.mpr (addOrderOf_pos u))
      (Nat.totient_dvd_of_dvd hd)))

lemma rational_wave (t : ZMod L) :
    ∃ a : ℕ, a.Coprime (addOrderOf t) ∧ ∀ r : ℕ,
      wave t r = GoldbachDensity.rationalPhase a (addOrderOf t) r := by
  let n := (-t).val
  let d := L.gcd n
  have hn : (n : ZMod L) = -t := ZMod.natCast_zmod_val _
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (NeZero.pos _)
  have he : addOrderOf t = L/d := by
    rw [← addOrderOf_neg t,← hn,ZMod.addOrderOf_coe _ (NeZero.ne L)]
  refine ⟨n/d,by rw [he]; exact (Nat.coprime_div_gcd_div_gcd hd).symm,?_⟩
  intro r
  have h1 : (↑(n/d:ℕ):ℂ)*d = n := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right L n)
  have h2 : (↑(addOrderOf t):ℂ)*d = L := by
    rw [he]
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left L n)
  have h3 : ((-(r:ℤ)*n:ℤ):ZMod L) = ((r:ℤ):ZMod L)*t := by
    rw [Int.cast_mul,Int.cast_natCast,hn,Int.cast_neg,neg_mul_neg]
  rw [wave,← h3,ZMod.stdAddChar_coe,GoldbachDensity.rationalPhase]
  have hq := addOrderOf_pos t
  refine congrArg Complex.exp ?_
  push_cast
  rw [div_eq_div_iff (by exact_mod_cast NeZero.ne L : (L:ℂ) ≠ 0) (by exact_mod_cast hq.ne' : (↑(addOrderOf t):ℂ) ≠ 0),← h1,← h2]
  ring

theorem mean_eq (t : ZMod L) :
    (∑ a ∈ units (addOrderOf t), wave t a) / (addOrderOf t).totient = meanWave t := by
  obtain ⟨n,hn,e⟩ := rational_wave t
  simp_rw [e]
  rw [units,GoldbachDensity.coprime_ramanujan_eq_moebius (addOrderOf_pos _) hn] <;> rfl

lemma totient_decay : ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q →
    q*(1/(q.totient:ℝ))^3 ≤ C*(q:ℝ)^(-(3/2:ℝ)) := by
  obtain ⟨C,hC,h⟩ := GoldbachDensity.totient_ratio_bound (show (0:ℝ)<1/6 by norm_num)
  refine ⟨C^3,by positivity,?_⟩
  intro q hq
  have hx : 0 < (q:ℝ) := by exact_mod_cast hq
  have he := pow_le_pow_left₀ (by positivity) (h q hq) 3
  rw [mul_pow,← Real.rpow_mul_natCast hx.le,show 1/6*(↑(3:ℕ):ℝ) =
    -(3/2:ℝ)+(2:ℕ) by norm_num, Real.rpow_add hx,Real.rpow_natCast] at he
  apply le_of_mul_le_mul_right _ (pow_pos hx 2)
  convert he using 1 <;> ring

lemma amp_budget : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (Q : ℕ),
    ∑ t ∈ centers L Q, amplitude t ^ 3 ≤ C := by
  obtain ⟨R,hR,h⟩ := totient_decay
  let u := fun q : ℕ => (q:ℝ)^(-(3/2:ℝ))
  have hu : Summable u := Real.summable_nat_rpow.mpr (by norm_num)
  have hn (q) : 0 ≤ u q := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have ht : 0 ≤ ∑' q, u q := tsum_nonneg hn
  refine ⟨R*((∑' q, u q)+1),by positivity,?_⟩
  intro L _ Q
  let S := centers L Q
  have hm (t) (ht : t ∈ S) : addOrderOf t ∈ Icc 1 Q :=
    mem_Icc.mpr ⟨addOrderOf_pos _,(mem_centers _).mp ht⟩
  rw [← sum_fiberwise_of_maps_to hm]
  apply le_trans (b:=∑ q ∈ Icc 1 Q, R*u q)
  · refine sum_le_sum fun q hq => ?_
    let T := S.filter fun t => addOrderOf t = q
    have hp := (mem_Icc.mp hq).1
    have hc : T.card ≤ q := order_card hp _ (fun _ ht => dvd_of_eq (mem_filter.mp ht).2)
    apply le_trans _ (h q hp)
    calc
      _ = ∑ _ ∈ T, (1/(q.totient:ℝ))^3 :=
        sum_congr rfl fun t ht => by rw [amplitude,(mem_filter.mp ht).2]
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left ((hu.sum_le_tsum _ (fun n _ => hn n)).trans
      (le_add_of_nonneg_right zero_le_one)) hR.le

end EG05.Fourier
end
