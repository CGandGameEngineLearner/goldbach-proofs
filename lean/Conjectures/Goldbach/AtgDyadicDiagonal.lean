import Mathlib
import Conjectures.Goldbach.DivisorCountSubpower

noncomputable section
open Finset ArithmeticFunction
open scoped Classical
namespace AtgDiag
def Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
def W (n : ℕ) := (Finset.range n).filter fun p => n < 3*p ∧ 3*p < 2*n
def R (n : ℕ) := (W n).filter fun p => 1 < n-p ∧ n < (n-p).minFac^5
def l (n : ℕ) := Real.log n
def U (n : ℕ) := n / (3 * l n ^ 2) * ∏ p ∈ n.primeFactors.filter (2 < ·), ((p:ℝ)-1)/(p-2:ℝ)
def om (m : ℕ) := m.primeFactorsList.length
def lam (m : ℕ) := (-1:ℝ)^om m
def cut (n : ℕ) := Nat.sqrt (Nat.sqrt n)
def a (n d : ℕ) := ∑ k ∈ d.divisors.filter (cut n < ·), (ArithmeticFunction.moebius k : ℝ)
def z (n x : ℕ) := if x ∈ R n then lam (n-x) else 0
def D (n h : ℕ) := (Finset.Ico h (2*h)).filter (cut n < ·)
def E (n h : ℕ) := Finset.Ioc (cut n) (n/h)
def diag (n h : ℕ) := ∑ e ∈ E n h, ArithmeticFunction.vonMangoldt e *
    ∑ d ∈ D n h, (a n d * z n (d*e))^2
def scales (n : ℕ) := (Finset.range (n+1)).filter fun h =>
    (∃ k ∈ Finset.range (n+1), h = 2^k) ∧ cut n < 2*h ∧ h*cut n ≤ n
def slack (n h : ℕ) := ((U n * l n / (8 * (scales n).card))^2) / (1 + ∑ e ∈ E n h, ArithmeticFunction.vonMangoldt e)

lemma du (n : ℕ) : n / (3*l n^2) ≤ U n := by
  unfold U
  apply le_mul_of_one_le_right (by positivity)
  apply one_le_prod₀
  intro p hp
  have ha : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma sc (n : ℕ) (hn : 0 < n) :
    (scales n).card ≤ (2^Nat.log 2 n : ℕ).divisors.card := by
  apply card_le_card
  intro h hh
  simp only [scales,mem_filter] at hh
  obtain ⟨hi,⟨k,hk,rfl⟩,_⟩ := hh
  obtain hl := Nat.le_of_lt_succ (mem_range.mp hi)
  exact Nat.mem_divisors.mpr ⟨pow_dvd_pow 2 (Nat.le_log_of_pow_le (by decide) hl),
    by positivity⟩

lemma av (n d : ℕ) : |a n d| ≤ (d.divisors.card:ℝ) := by
  unfold a
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine (sum_le_card_nsmul _ _ (1:ℝ) ?_).trans ?_
  · intro k _
    exact_mod_cast (abs_moebius_le_one (n := k))
  rw [nsmul_eq_mul,mul_one]
  exact_mod_cast card_filter_le _ _

lemma zv (n x : ℕ) : |z n x| ≤ 1 := by
  unfold z lam
  split <;> simp [abs_pow]

lemma estimate {n h L V S B M Δ : ℝ} (hn : 0 < n) (hh : 0 < h) (hh' : h ≤ n)
    (hl : 0 < L) (hs : 0 < S) (hb : 1 ≤ B)
    (hL : L ≤ B) (hS : S ≤ B) (hU : n/(3*L^2) ≤ V)
    (hM : 0 ≤ M) (hm : M ≤ n/h*B) (hd : Δ ≤ M*(h*B^2))
    (hbig : 4608*B^8 ≤ h) :
    Δ ≤ ((V*L/(8*S))^2)/(1+M)/4 := by
  have hb0 : 0 < B := by linarith
  have hpos : 1 ≤ n/h := (one_le_div hh).mpr hh'
  have h1 : 1 + M ≤ 2*n/h*B := by
    have : 1 ≤ n/h*B := one_le_mul_of_one_le_of_one_le hpos hb
    rw [mul_div_assoc]
    linarith
  have h2 : Δ ≤ n*B^3 := by
    refine hd.trans ((mul_le_mul_of_nonneg_right hm (by positivity)).trans (le_of_eq ?_))
    field_simp
  have hv : n/(24*B^2) ≤ V*L/(8*S) := by
    calc
      _ ≤ n/(24*(L*S)) := by rw [sq]; gcongr
      _ = n/(3*L^2)*L/(8*S) := by field_simp; ring
      _ ≤ _ := by gcongr
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4), le_div_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2
    (by norm_num : (0:ℝ) ≤ 4)) (by positivity : 0 ≤ 1+M)) ?_
  refine le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) ?_
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hv 2)
  field_simp
  <;> linarith

lemma dia_bound {n h : ℕ} {B : ℝ} (hh : 0 < h) (hhn : h ≤ n)
    (hb : 0 ≤ B) (hbnd : ∀ j : ℕ, 0 < j → j ≤ 2*n → (j.divisors.card:ℝ) ≤ B) :
    diag n h ≤ (∑ e ∈ E n h, vonMangoldt e) * ((h:ℝ)*B^2) := by
  rw [diag, Finset.sum_mul]
  refine sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left ?_ vonMangoldt_nonneg)
  have hd : (D n h).card ≤ h :=
    (card_filter_le _ _).trans (by rw [Nat.card_Ico]; omega)
  refine (sum_le_card_nsmul _ _ (B^2) ?_).trans ?_
  · intro d hmem
    have hd' := mem_Ico.mp (mem_filter.mp hmem).1
    have ha := (av n d).trans (hbnd d (by omega) (by omega))
    rw [← sq_abs, abs_mul]
    exact pow_le_pow_left₀ (by positivity)
      ((mul_le_of_le_one_right (abs_nonneg _) (zv _ _)).trans ha) 2
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity)

lemma lambda_sum {n h : ℕ} (hh : 0 < h) {B : ℝ} (hb : 0 ≤ B) (hl : l n ≤ B) :
    (∑ e ∈ E n h, vonMangoldt e) ≤ (n:ℝ)/h*B := by
  refine (sum_le_card_nsmul _ _ B ?_).trans ?_
  · intro e he
    obtain ⟨h1,h2⟩ := mem_Ioc.mp he
    have h3 : 0 < e := Nat.zero_lt_of_lt h1
    have h4 := h2.trans (Nat.div_le_self n h)
    exact vonMangoldt_le_log.trans ((Real.log_le_log (by positivity) (by exact_mod_cast h4)).trans hl)
  rw [nsmul_eq_mul,E,Nat.card_Ioc]
  apply mul_le_mul_of_nonneg_right _ hb
  rw [le_div_iff₀ (by positivity : (0:ℝ) < h)]
  exact_mod_cast le_trans (Nat.mul_le_mul_right h (Nat.sub_le (n/h) (cut n))) (Nat.div_mul_le_self n h)

lemma large_scale {n h : ℕ} (hs : cut n < 2*h)
    {C : ℝ} (hC : 0 < C) (hl : 9216^8*C^64*2 ≤ n) :
    4608*(C*(2*(n:ℝ))^((1:ℝ)/64))^8 ≤ h := by
  have hsq : n < (2*h)^4 := by
    rw [show 4 = 2*2 by decide,pow_mul, ← Nat.sqrt_lt', ← Nat.sqrt_lt']
    exact hs
  have hn' : (n:ℝ) ≤ (2*(h:ℝ))^4 := by exact_mod_cast hsq.le
  let B := C*(2*(n:ℝ))^((1:ℝ)/64)
  have he : B^64 = C^64*(2*(n:ℝ)) := by
    unfold B
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hi : (9216*B^8)^8 ≤ (2*(h:ℝ))^8 := by
    calc
      _ = 9216^8*C^64*2*(n:ℝ) := by
        rw [mul_pow,← pow_mul,show 8*8=64 by decide,he]
        ring
      _ ≤ (n:ℝ)^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hl (by positivity)
      _ ≤ ((2*(h:ℝ))^4)^2 := by gcongr
      _ = _ := by rw [← pow_mul]
  have hbound : 9216*B^8 ≤ 2*(h:ℝ) := le_of_pow_le_pow_left₀ (by decide) (by positivity) hi
  change 4608*B^8 ≤ h
  linarith

theorem main : Ev fun n => ∀ h ∈ scales n, diag n h ≤ slack n h / 4 := by
  obtain ⟨A,ha,hd⟩ := Conjectures.Goldbach.DivisorCountSubpower (1/64) (by norm_num)
  let C := A+64
  have hc : 0 < C := by unfold C; positivity
  refine ⟨max 40003 ⌈9216^8*C^64*2⌉₊,le_max_left _ _,?_⟩
  intro n h0 _ h hh
  have hl := (max_le_iff.mp h0).1
  have hlarge : 9216^8*C^64*2 ≤ (n:ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr (max_le_iff.mp h0).2)
  have hn : 0 < n := by omega
  have hn1 : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hll : 0 < l n := Real.log_pos hn1
  have hs : 0 < (scales n).card := card_pos.mpr ⟨h,hh⟩
  simp only [scales, mem_filter,mem_range] at hh
  have hcut := hh.2.2.1
  have hh' : 0 < h := by omega
  have hhn := Nat.le_of_lt_succ hh.1
  let B := C*(2*(n:ℝ))^((1:ℝ)/64)
  have hb : 1 ≤ B := one_le_mul_of_one_le_of_one_le (by unfold C; linarith)
    (Real.one_le_rpow (by linarith) (by norm_num))
  have hb0 : 0 ≤ B := by linarith
  have hj (j : ℕ) (h1 : 0 < j) (h2 : j ≤ 2*n) : (j.divisors.card:ℝ) ≤ B := by
    apply (hd j h1).trans
    have hle : (j:ℝ) ≤ 2*n := by exact_mod_cast h2
    have hle' : A ≤ C := by unfold C; linarith
    unfold B
    gcongr
  have hbS : ((scales n).card:ℝ) ≤ B := by
    apply le_trans (Nat.cast_le.mpr (sc n hn))
    exact hj _ (by positivity) ((Nat.pow_log_le_self 2 hn.ne').trans (by omega))
  have hbl : l n ≤ B := by
    refine (Real.log_le_rpow_div (by positivity : 0 ≤ (n:ℝ)) (by norm_num : 0 < (1:ℝ)/64)).trans ?_
    rw [div_eq_mul_inv,mul_comm]
    have : ((1:ℝ)/64)⁻¹ ≤ C := by unfold C; norm_num; linarith
    unfold B
    gcongr
    <;> linarith
  have hm : 0 ≤ (∑ e ∈ E n h, vonMangoldt e) := sum_nonneg (fun _ _ => vonMangoldt_nonneg)
  exact estimate (by positivity) (by positivity) (by exact_mod_cast hhn)
    hll (by positivity) hb hbl hbS (du n) hm (lambda_sum hh' hb0 hbl)
    (dia_bound hh' hhn hb0 hj) (large_scale hcut hc hlarge)
end AtgDiag
end

theorem Conjectures.Goldbach.AtgDyadicDiagonal : (by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let W (n : ℕ) := (Finset.range n).filter fun p => n < 3*p ∧ 3*p < 2*n
  let R (n : ℕ) := (W n).filter fun p => 1 < n-p ∧ n < (n-p).minFac^5
  let l (n : ℕ) := Real.log n
  let U (n : ℕ) := n / (3 * l n ^ 2) * ∏ p ∈ n.primeFactors.filter (2 < ·), ((p:ℝ)-1)/(p-2:ℝ)
  let om (m : ℕ) := m.primeFactorsList.length
  let lam (m : ℕ) := (-1:ℝ)^om m
  let cut (n : ℕ) := Nat.sqrt (Nat.sqrt n)
  let a (n d : ℕ) := ∑ k ∈ d.divisors.filter (cut n < ·), (ArithmeticFunction.moebius k : ℝ)
  let z (n x : ℕ) := if x ∈ R n then lam (n-x) else 0
  let D (n h : ℕ) := (Finset.Ico h (2*h)).filter (cut n < ·)
  let E (n h : ℕ) := Finset.Ioc (cut n) (n/h)
  let diag (n h : ℕ) := ∑ e ∈ E n h, ArithmeticFunction.vonMangoldt e *
    ∑ d ∈ D n h, (a n d * z n (d*e))^2
  let scales (n : ℕ) := (Finset.range (n+1)).filter fun h =>
    (∃ k ∈ Finset.range (n+1), h = 2^k) ∧ cut n < 2*h ∧ h*cut n ≤ n
  let slack (n h : ℕ) := ((U n * l n / (8 * (scales n).card))^2) / (1 + ∑ e ∈ E n h, ArithmeticFunction.vonMangoldt e)
  exact Ev fun n => ∀ h ∈ scales n, diag n h ≤ slack n h / 4) := by
  exact AtgDiag.main
