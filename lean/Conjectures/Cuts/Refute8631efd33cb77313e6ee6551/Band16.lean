import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band16A

/-
Analytic number theory adapted from Mikhail Ivanov, DOI 10.5281/zenodo.25456332,
via Conjectures.ArxivProblems.HoweOrderTwo (commit 1f412fae2d).
MIT License

Copyright (c) 2026 Mikhail Ivanov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/


/- Upstream section TerminalHarmonic. -/
section
open scoped BigOperators Classical
open ArithmeticFunction

namespace FiveCycle.TerminalHarmonic

set_option maxHeartbeats 650000 in
private theorem Icc_eq_Ioc (N : ℕ) : Finset.Icc 1 N = Finset.Ioc 0 N := by
  ext k
  simp only [Finset.mem_Icc, Finset.mem_Ioc, Nat.succ_le_iff]

set_option maxHeartbeats 650000 in
private theorem sum_mangoldt (N : ℕ) :
    (∑ d ∈ Finset.Icc 1 N, vonMangoldt d) ≤ 6*(N : ℝ) := by
  have hLog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hLog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith
  calc
    _ = Chebyshev.psi (N : ℝ) := by rw [Chebyshev.psi, Nat.floor_natCast, Icc_eq_Ioc]
    _ ≤ (Real.log 4 + 4)*(N : ℝ) := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith : Real.log 4 + 4 ≤ (6 : ℝ)) (Nat.cast_nonneg _)

set_option maxHeartbeats 650000 in
private theorem p_le_mangoldt (w p : ℕ) : MassConvolution.P w p ≤ vonMangoldt p := by
  by_cases h : p.Prime ∧ w < p
  · rw [MassConvolution.P, if_pos h, vonMangoldt_apply_prime h.1]
  · simpa only [MassConvolution.P, if_neg h] using (vonMangoldt_nonneg : 0 ≤ vonMangoldt p)

set_option maxHeartbeats 650000 in
theorem raw (w N : ℕ) :
    (∑ p ∈ Finset.Icc 1 N, MassConvolution.P w p) ≤ 6*(N : ℝ) :=
  (Finset.sum_le_sum fun p _ => p_le_mangoldt w p).trans (sum_mangoldt N)

set_option maxHeartbeats 650000 in
private theorem sum_logs (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, Real.log k) =
      ∑ d ∈ Finset.Icc 1 N, vonMangoldt d * (↑(N/d:ℕ):ℝ) := by
  calc
    _ = ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N, if d ∣ k then vonMangoldt d else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hk
      have hset : k.divisors = (Finset.Icc 1 N).filter (fun d => d ∣ k) := by
        ext d
        rw [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun ⟨hd, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd hl, (Nat.le_of_dvd hl hd).trans hh⟩, hd⟩,
          fun ⟨_, hd⟩ => ⟨hd, Nat.ne_of_gt hl⟩⟩
      rw [← Finset.sum_filter, ← hset, vonMangoldt_sum]
    _ = ∑ d ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, if d ∣ k then vonMangoldt d else 0 :=
      Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Icc_eq_Ioc,
        Nat.Ioc_filter_dvd_card_eq_div, mul_comm]

set_option maxHeartbeats 650000 in
private theorem weighted_sum (N : ℕ) :
    (∑ d ∈ Finset.Icc 1 N, vonMangoldt d * ((N:ℝ)/(d:ℝ))) ≤
      (∑ k ∈ Finset.Icc 1 N, Real.log k) + ∑ d ∈ Finset.Icc 1 N, vonMangoldt d := by
  rw [sum_logs, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d hd => ?_
  have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
  have hdiv := (Nat.div_lt_iff_lt_mul hdpos).mp (Nat.lt_succ_self (N/d))
  have h : (N:ℝ)/(d:ℝ) ≤ (↑(N/d:ℕ):ℝ)+1 := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hdpos)).mpr
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using
      (Nat.cast_le.mpr hdiv.le : (N:ℝ) ≤ (↑((N/d+1)*d:ℕ):ℝ))
  rw [← mul_add_one]
  exact mul_le_mul_of_nonneg_left h vonMangoldt_nonneg

set_option maxHeartbeats 650000 in
theorem upper (w : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    (∑ p ∈ Finset.Icc 1 N, MassConvolution.P w p / (p:ℝ)) ≤ Real.log N + 6 := by
  have hlogs : (∑ k ∈ Finset.Icc 1 N, Real.log k) ≤ (N:ℝ)*Real.log N := calc
    _ ≤ ∑ _k ∈ Finset.Icc 1 N, Real.log N := by
      refine Finset.sum_le_sum fun k hk => ?_
      obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hk
      exact Real.log_le_log (Nat.cast_pos.mpr hl) (Nat.cast_le.mpr hh)
    _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hN)
  calc
    _ ≤ (N:ℝ) * (∑ p ∈ Finset.Icc 1 N, vonMangoldt p / (p:ℝ)) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun p _ => div_le_div_of_nonneg_right
          (p_le_mangoldt w p) (Nat.cast_nonneg p)) (Nat.cast_nonneg N)
    _ = ∑ p ∈ Finset.Icc 1 N, vonMangoldt p * ((N:ℝ)/(p:ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    _ ≤ _ := (weighted_sum N).trans
      ((add_le_add hlogs (sum_mangoldt N)).trans_eq (by ring))

end FiveCycle.TerminalHarmonic
end

/- Upstream section FreezeDelta. -/
section
open scoped BigOperators Classical
open FiveCycle.MassConvolution

namespace FiveCycle.FreezeDelta

set_option maxHeartbeats 650000 in
private theorem term (w u : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    |ShiftTriangle.delta w c u| ≤ P w u + c := by
  have hp : 0 ≤ P w u := by
    unfold P
    split
    · next hu => exact Real.log_nonneg (by exact_mod_cast hu.1.one_le)
    · exact le_rfl
  have hU : 0 ≤ U w u c ∧ U w u c ≤ c := by
    unfold U
    split
    · exact ⟨hc, le_rfl⟩
    · exact ⟨le_rfl, hc⟩
  change |P w u - U w u c| ≤ _
  rw [sub_eq_add_neg]
  calc
    _ ≤ |P w u| + |-U w u c| := abs_add_le _ _
    _ = P w u + U w u c := by rw [abs_of_nonneg hp, abs_neg, abs_of_nonneg hU.1]
    _ ≤ _ := add_le_add le_rfl hU.2

set_option maxHeartbeats 650000 in
theorem bound (w Y : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    (∑ u ∈ Finset.Icc 1 Y, |ShiftTriangle.delta w c u|) ≤ (6+c)*(Y:ℝ) := by
  calc
    _ ≤ ∑ u ∈ Finset.Icc 1 Y, (P w u + c) := Finset.sum_le_sum fun u _ => term w u hc
    _ = (∑ u ∈ Finset.Icc 1 Y, P w u) + (Y:ℝ)*c := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    _ ≤ 6*(Y:ℝ) + (Y:ℝ)*c := add_le_add (TerminalHarmonic.raw w Y) le_rfl
    _ = _ := by ring

end FiveCycle.FreezeDelta
end

/- Upstream section SlotLevel. -/
section
open scoped BigOperators Classical

namespace FiveCycle.SlotLevel

set_option maxHeartbeats 650000 in
noncomputable def cap (R n : ℕ) (e : ℝ) :=
  |e| + ∑ j ∈ Finset.range (n+1), (R:ℝ)^j

set_option maxHeartbeats 650000 in
private theorem axis_bound {p R : ℕ} (hR : 0 < R) (x : ℝ) :
    0 ≤ SlotWeight.axis p R x ∧ SlotWeight.axis p R x ≤ R := by
  have hp : (1 : ℝ) ≤ (↑(4*p+1:ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ 4*p+1 by omega)
  have hR' : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hd : (↑(4*p+1:ℕ):ℝ)/R ≤ max ((↑(4*p+1:ℕ):ℝ)/R) x := le_max_left _ _
  have hpos := (div_pos (zero_lt_one.trans_le hp) hR').trans_le hd
  have hscale : (1 : ℝ) ≤ (R : ℝ) * max ((↑(4*p+1:ℕ):ℝ)/R) x := by
    simpa only [mul_comm] using hp.trans ((div_le_iff₀ hR').mp hd)
  have hcut : 0 ≤ MassRamp.cut p R x ∧ MassRamp.cut p R x ≤ 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  exact ⟨div_nonneg hcut.1 hpos.le, (div_le_iff₀ hpos).mpr (hcut.2.trans hscale)⟩

set_option maxHeartbeats 650000 in
private theorem product_bound {p R m : ℕ} (hR : 0 < R) (l : List ℕ) :
    let a := fun (q : ℕ) => SlotWeight.axis p R (Real.log q / Real.log m)
    0 ≤ (l.map a).prod ∧ (l.map a).prod ≤ (R:ℝ)^l.length := by
  dsimp only
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    obtain ⟨h0, h1⟩ := axis_bound (p := p) hR (Real.log q / Real.log m)
    exact ⟨mul_nonneg h0 ih.1, mul_le_mul h1 ih.2 ih.1 (Nat.cast_nonneg _)⟩

set_option maxHeartbeats 650000 in
private theorem test_bound {p R m j : ℕ} (hR : 0 < R) {l : List ℕ} (hl : l.length = j) :
    |SlotValue.tests p R m j l| ≤ (R:ℝ)^j := by
  obtain ⟨h0, h1⟩ := product_bound (p := p) (m := m) hR l
  have hf (k : ℕ) : (1 : ℝ) ≤ k.factorial := by
    exact_mod_cast (Nat.factorial_pos k)
  have hd : (1 : ℝ) ≤ (j.factorial:ℝ)*(↑((j-1).factorial):ℝ) :=
    one_le_mul_of_one_le_of_one_le (hf j) (hf (j-1))
  rw [SlotValue.tests, SlotWeight.g, abs_of_nonneg (div_nonneg h0 (zero_le_one.trans hd))]
  exact (div_le_self h0 hd).trans (hl ▸ h1)

set_option maxHeartbeats 650000 in
private theorem merge_length {i : ℕ} {l : List ℕ} (h : i+1 < l.length) :
    (SlotIndex.merge i l).length + 1 = l.length := by
  induction i generalizing l with
  | zero =>
    match l with
    | [] => simp at h
    | [_] => simp at h
    | _ :: _ :: _ => simp [SlotIndex.merge]
  | succ i ih =>
    cases l with
    | nil => simp at h
    | cons q l =>
      have hi : i+1 < l.length := by simp only [List.length_cons] at h; omega
      have hh := ih hi
      simp only [SlotIndex.merge, List.length_cons]
      omega

set_option maxHeartbeats 650000 in
private theorem avg_bound {j : ℕ} {H : SlotReplace.Test} {l : List ℕ} {B : ℝ}
    (hj : 0 < j) (hl : l.length = j+1) (hH : ∀ l : List ℕ, l.length = j → |H l| ≤ B) :
    |SlotJoin.avg j H l| ≤ B := by
  rw [SlotJoin.avg, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j)]
  apply (div_le_iff₀ (Nat.cast_pos.mpr hj)).mpr
  calc
    _ ≤ ∑ i ∈ Finset.range j, |H (SlotIndex.merge i l)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range j, B := by
      refine Finset.sum_le_sum fun i hi => hH _ ?_
      have hi' := Finset.mem_range.mp hi
      have hm := merge_length (l := l) (by omega : i+1 < l.length)
      omega
    _ = _ := by simp [mul_comm]

set_option maxHeartbeats 650000 in
private theorem at_length {p R m : ℕ} (e : ℝ) (hR : 0 < R)
    (j : ℕ) (l : List ℕ) (hl : l.length = j) :
    |SlotTelescoping.level e (SlotValue.tests p R m) j l| ≤ cap R j e := by
  induction j generalizing l with
  | zero =>
    rw [SlotTelescoping.level, abs_zero, cap]
    positivity
  | succ j ih =>
    cases j with
    | zero =>
      rw [SlotTelescoping.level, abs_neg, cap]
      exact le_add_of_nonneg_right (by positivity)
    | succ j =>
      have ha := avg_bound (j := j+1) (l := l) (by omega) hl ih
      have hg := test_bound (p := p) (m := m) hR hl
      rw [SlotTelescoping.level]
      calc
        _ ≤ cap R (j+1) e + (R:ℝ)^(j+2) := (abs_add_le _ _).trans (add_le_add ha hg)
        _ = cap R (j+2) e := by
          unfold cap
          rw [Finset.sum_range_succ (f := fun i : ℕ => (R:ℝ)^i) (j+2), add_assoc]

set_option maxHeartbeats 650000 in
theorem bound {p R m n j : ℕ} {l : List ℕ} (e : ℝ) (hR : 0 < R) (hj : j ≤ n)
    (hl : l.length = j) :
    |SlotTelescoping.level e (SlotValue.tests p R m) j l| ≤ cap R n e := by
  refine (at_length (p := p) (m := m) e hR j l hl).trans ?_
  unfold cap
  apply add_le_add (le_refl _)
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hj)) (fun _ _ _ => by positivity)

end FiveCycle.SlotLevel
end

/- Upstream section SlotDivisors. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.SlotAxis FiveCycle.MassConvolution

namespace FiveCycle.SlotDivisors

variable {m w i j : ℕ} {l : List ℕ}

set_option maxHeartbeats 850000 in
theorem nonneg (w q : ℕ) : 0 ≤ P w q := by
  unfold P
  split
  · next h => exact Real.log_nonneg (by exact_mod_cast h.1.one_le)
  exact le_rfl

set_option maxHeartbeats 850000 in
theorem pos (w i : ℕ) (l : List ℕ) : 0 ≤ others (P w) i l := by
  induction i generalizing l with
  | zero =>
    cases l with
    | nil => simp [others]
    | cons x l =>
      rw [others]
      induction l with
      | nil => simp
      | cons a l ih => exact mul_nonneg (nonneg w a) ih
  | succ i ih =>
    cases l with
    | nil => simp [others]
    | cons x l => exact mul_nonneg (nonneg w x) (ih l)

set_option maxHeartbeats 850000 in
theorem member (hm : 0 < m) (hl : l ∈ rows m j) (hi : i < j) : entry i l ∈ m.divisors := by
  obtain ⟨hl,he⟩ := (mem hm).mp hl
  have hh : i < l.length := hi.trans_eq hl.symm
  have h : entry i l ∈ l := by
    rw [entry,List.getElem?_eq_getElem hh,Option.getD_some]
    exact List.getElem_mem hh
  exact Nat.mem_divisors.mpr ⟨he ▸ List.dvd_prod h,hm.ne'⟩

set_option maxHeartbeats 850000 in
theorem logs (w : ℕ) (hm : 0 < m) :
    (∑ d ∈ m.divisors, P w d) ≤ Real.log m := by
  have hs : MassRough.small 0 = ∅ := by simp [MassRough.small]
  have he := (MassConvolution.bound (w := 0) hm (by norm_num : (0:ℝ) ≤ 1)).1
  simp only [U,hs,Finset.disjoint_empty_left,if_true,mul_one,one_mul] at he
  refine le_trans (Finset.sum_le_sum fun d _ => ?_) (sub_nonneg.mp he)
  by_cases h : d.Prime ∧ w < d
  · exact le_of_eq (by rw [P,P,if_pos h,if_pos ⟨h.1,h.1.pos⟩])
  rw [P,if_neg h]
  exact nonneg 0 d

set_option maxHeartbeats 850000 in
theorem step (w : ℕ) (hm : 0 < m) (hl : l ∈ rows m j) (hi : i < j)
    (k : ℕ) (hk : k = i+1 ∨ (k = 0 ∧ i = 0)) :
    (∑ d ∈ (entry i l).divisors, others (P w) k (splitAtFactor d i l)) ≤
      others (P w) i l * Real.log m := by
  have ha := member hm hl hi
  have hp := Nat.pos_of_mem_divisors ha
  have hh := (logs w hp).trans (Real.log_le_log (by positivity)
    (Nat.cast_le.mpr (Nat.le_of_dvd hm (Nat.mem_divisors.mp ha).1)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (pos w i l))
  rcases hk with rfl|⟨rfl,rfl⟩
  · rw [Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl fun d _ => ?_)
    have he := factor (d := d) (P w) (fun _ => 1) (hi.trans_eq ((mem hm).mp hl).1.symm)
    simpa only [mul_one] using he
  · cases l with
    | nil => have := ((mem hm).mp hl).1; simp at this; omega
    | cons a l =>
      simp only [entry,List.getElem?_cons_zero,Option.getD_some,splitAtFactor,others,
        List.map_cons,List.prod_cons,← Finset.sum_mul,Nat.sum_div_divisors]
      exact le_of_eq (mul_comm _ _)

end FiveCycle.SlotDivisors
end

/- Upstream section SlotProduct. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.SlotAxis FiveCycle.MassConvolution

namespace FiveCycle.SlotProduct

open FiveCycle.SlotReplace FiveCycle.SlotDivisors

variable {m w i j : ℕ} {c B : ℝ}

set_option maxHeartbeats 850000 in
theorem sum_other (w : ℕ) (hm : 0 < m) (hj : 1 ≤ j) (hi : i < j) :
    (∑ l ∈ rows m j, others (P w) i l) ≤ Real.log m ^ (j-1) := by
  induction j, hj using Nat.le_induction generalizing i with
  | base =>
    have he : rows m 1 = {[m]} := by
      ext l
      rw [mem hm,Finset.mem_singleton]
      constructor
      · rintro ⟨hl,hh⟩
        obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hl
        simpa using hh
      · rintro rfl; simp
    simp [he,show i = 0 by omega,others]
  | succ j hj ih =>
    have he : i-1 < j := by omega
    rw [← sum_expand hm he]
    refine le_trans (Finset.sum_le_sum fun l hl => SlotDivisors.step w hm hl he i
      (by omega)) ?_
    rw [← Finset.sum_mul,show j+1-1 = j-1+1 by omega,pow_succ]
    exact mul_le_mul_of_nonneg_right (ih he)
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ m from hm)))

set_option maxHeartbeats 850000 in
def HasSquare (w m : ℕ) := ∃ p : ℕ, p.Prime ∧ w < p ∧ p^2 ∣ m

set_option maxHeartbeats 850000 in
noncomputable def fee (w m : ℕ) (c : ℝ) :=
  if HasSquare w m then c else 0

set_option maxHeartbeats 850000 in
theorem residual {a : ℕ} (w : ℕ) (hc : 0 ≤ c) (ha : a ∈ m.divisors) :
    |SlotReplace.rem (P w) (fun d => U w d c) a| ≤ fee w m c * Real.log m := by
  have hp := Nat.pos_of_mem_divisors ha
  have hd := (Nat.mem_divisors.mp ha).1
  have hm := Nat.pos_of_ne_zero (Nat.mem_divisors.mp ha).2
  obtain ⟨hl,hu⟩ := MassConvolution.bound (w := w) hp hc
  rw [SlotReplace.rem,abs_of_nonneg hl]
  refine hu.trans ?_
  split
  · next h =>
    obtain ⟨p,hp',hw,h⟩ := h
    rw [fee,if_pos (show HasSquare w m from ⟨p,hp',hw,h.trans hd⟩)]
    exact mul_le_mul (by unfold U; split <;> first | exact le_rfl | exact hc)
      (Real.log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_of_dvd hm hd)))
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ a from hp))) hc
  · exact mul_nonneg (by unfold fee; split <;> positivity)
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ m from hm)))

set_option maxHeartbeats 850000 in
theorem bound (w : ℕ) (hm : 1 < m) (hj : 1 ≤ j) (hi : i < j)
    (hc : 0 ≤ c) (hb : 0 ≤ B) (H : Test)
    (hh : ∀ l ∈ rows m j, |H l| ≤ B) :
    |marked (P w) (SlotReplace.rem (P w) (fun d => U w d c)) m j i H| ≤
      Real.log m ^ j * fee w m c * B := by
  have hm' : 0 < m := by omega
  have hl := Real.log_pos (show (1:ℝ) < m by exact_mod_cast hm)
  have hf : 0 ≤ fee w m c := by unfold fee; split <;> positivity
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ l ∈ rows m j, others (P w) i l * (fee w m c * Real.log m) * B := by
      refine Finset.sum_le_sum fun l h => ?_
      rw [abs_mul,abs_mul,abs_of_nonneg (pos w i l)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (residual w hc (member hm' h hi)) (pos w i l)) (hh l h) (abs_nonneg _)
        (mul_nonneg (pos w i l) (by positivity))
    _ ≤ _ := by
      rw [← Finset.sum_mul,← Finset.sum_mul]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (sum_other w hm' hj hi) (by positivity)) hb).trans_eq ?_
      rw [mul_comm (fee w m c),← mul_assoc,← pow_succ,Nat.sub_add_cancel hj]

end FiveCycle.SlotProduct
end

/- Upstream section SlotSquare. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.SlotAxis FiveCycle.MassConvolution

namespace FiveCycle.SlotSquare

open FiveCycle.SlotLevel FiveCycle.SlotProduct FiveCycle.SlotValue FiveCycle.SlotTelescoping

variable {m i j R n : ℕ} {c : ℝ} (p w : ℕ) (e : ℝ)

set_option maxHeartbeats 850000 in
theorem item (hm : 1 < m) (hj : 1 ≤ j) (hn : j ≤ n) (hR : 0 < R) (hc : 0 ≤ c) :
    |E (P w) (fun d => U w d c) e (tests p R m) m j| ≤
      (j.factorial:ℝ) * (fee w m c * cap R n e / Real.log m) := by
  have hb : 0 ≤ cap R n e := by unfold cap; positivity
  have hl := Real.log_pos (show (1:ℝ) < m by exact_mod_cast hm)
  have he : |SlotJoin.squares (P w) (fun d => U w d c) m j
      (level e (tests p R m) j)| ≤ j * (Real.log m ^ j * fee w m c * cap R n e) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have ht := Finset.sum_le_sum (s := Finset.range j) (fun i hi =>
      SlotProduct.bound w hm hj (Finset.mem_range.mp hi) hc hb (level e (tests p R m) j)
        (fun l h => SlotLevel.bound e hR hn ((mem (by omega : 0 < m)).mp h).1))
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using ht
  have hg : 0 ≤ SlotTelescoping.norm m j / Real.log m := by unfold SlotTelescoping.norm; positivity
  rw [E,abs_mul,abs_of_nonneg hg]
  refine (mul_le_mul_of_nonneg_right he hg).trans_eq ?_
  have hf : j.factorial = j*(j-1).factorial := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
    exact Nat.factorial_succ i
  rw [hf,Nat.cast_mul,SlotTelescoping.norm]
  field_simp

set_option maxHeartbeats 850000 in
noncomputable def cost (R n : ℕ) (e : ℝ) :=
  (∑ j ∈ Finset.Ico 1 n, (j.factorial:ℝ)) * cap R n e

set_option maxHeartbeats 850000 in
theorem pointwise (hm : 1 < m) (n : ℕ) (hR : 0 < R) (hc : 0 ≤ c) :
    |SlotSum.square p R w n e c m| ≤ cost R n e * fee w m c / Real.log m := by
  rw [SlotSum.square]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine (Finset.sum_le_sum fun j hj => item p w e hm (Finset.mem_Ico.mp hj).1
    (Finset.mem_Ico.mp hj).2.le hR hc).trans_eq ?_
  rw [← Finset.sum_mul,cost]; ring

end FiveCycle.SlotSquare
end

/- Upstream section SlotCount. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.SlotAxis FiveCycle.MassConvolution

namespace FiveCycle.SlotCount

open FiveCycle.SlotSquare FiveCycle.SlotProduct FiveCycle.MassBox

variable {N w R : ℕ} {c : ℝ}

set_option maxHeartbeats 850000 in
theorem count (N : ℕ) (hw : 2 ≤ w) :
    (((Finset.Ioc N (2*N)).filter (HasSquare w)).card:ℝ) ≤ 8*(N:ℝ)/w := by
  let T := Finset.Ioc 1 (2*N+1)
  have ht := SieveSquares.bound T w (2*N+1) hw (fun _ hi => Finset.mem_Ioc.mp hi)
  by_cases hn : N = 0
  · simp [hn]
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  refine le_trans ?_ (ht.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg w)))
  · apply Nat.cast_le.mpr
    apply Finset.card_le_card_of_injOn (fun i => i+1)
    · intro i hi
      obtain ⟨hl,p,hp,hu,h⟩ := Finset.mem_filter.mp hi
      obtain ⟨hx,hy⟩ := Finset.mem_Ioc.mp hl
      change i+1 ∈ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,by omega⟩,p,hp,hu,?_⟩
      rw [show (i+1)^2 = i*(i+2)+1 by ring,Nat.add_sub_cancel]
      exact dvd_mul_of_dvd_left h _
    · intro a _ b _ he
      exact Nat.add_right_cancel he
  · push_cast
    linarith

set_option maxHeartbeats 850000 in
theorem log_ratio (hn : 2 ≤ N) : Real.log (↑(2*N:ℕ):ℝ) ≤ 2*Real.log N := by
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by positivity) (by positivity)]
  linarith only [Real.log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hn : (2:ℝ) ≤ N)]

set_option maxHeartbeats 850000 in
theorem sum (p n : ℕ) (e : ℝ) (hn : 2 ≤ N) (hw : 2 ≤ w) (hR : 0 < R)
    (hc : 0 ≤ c) {B : ℝ} (hb : 0 ≤ B) (f : ℕ → ℝ)
    (hf : ∀ i ∈ Finset.Ioc N (2*N), |f i| ≤ B) :
    scale N * (∑ i ∈ Finset.Ioc N (2*N), SlotSum.square p R w n e c i * f i) ≤
      16 * cost R n e * (c/w) * B := by
  let A := cost R n e
  have ha : 0 ≤ A := by unfold A cost SlotLevel.cap; positivity
  have hl := Real.log_pos (show (1:ℝ) < N by exact_mod_cast (show 1 < N by omega))
  have hs : 0 ≤ scale N := div_nonneg
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*N by omega))) (Nat.cast_nonneg _)
  have he : (∑ i ∈ Finset.Ioc N (2*N), SlotSum.square p R w n e c i * f i) ≤
      ∑ i ∈ Finset.Ioc N (2*N), if HasSquare w i then A*c/Real.log N * B else 0 := by
    refine Finset.sum_le_sum fun i hi => le_trans (le_abs_self _) ?_
    have h := (Finset.mem_Ioc.mp hi).1
    have hu := Real.log_le_log (by positivity : 0 < (N:ℝ)) (Nat.cast_le.mpr h.le)
    have hv := pointwise p w e (by omega : 1 < i) n hR hc
    rw [abs_mul]
    by_cases hq : HasSquare w i
    · rw [fee,if_pos hq] at hv
      rw [if_pos hq]
      exact mul_le_mul (hv.trans (div_le_div_of_nonneg_left (mul_nonneg ha hc) hl hu))
        (hf i hi) (abs_nonneg _) (by positivity)
    · rw [fee,if_neg hq,mul_zero,zero_div] at hv
      rw [if_neg hq,le_antisymm hv (abs_nonneg _),zero_mul]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at he
  refine (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_right
    (count N hw) (by positivity))) hs).trans ?_
  rw [scale]
  refine (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (log_ratio hn) (Nat.cast_nonneg N)) (by positivity)).trans_eq ?_
  change _ = 16 * A * (c/w) * B
  field_simp
  ring

end FiveCycle.SlotCount
end

/- Upstream section SlotCenter. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.BoxDyadic FiveCycle.MassBox FiveCycle.MassData

namespace FiveCycle.SlotCenter

set_option maxHeartbeats 850000 in
noncomputable def lower (s : ℕ) := BoxPrime.mu s / 46080
set_option maxHeartbeats 850000 in
noncomputable def ratio (s : ℕ) := capValue s / lower s + 1

variable {s : ℕ}

set_option maxHeartbeats 850000 in
theorem positive (hs : 100 ≤ s) : 0 < lower s ∧ 0 < ratio s := by
  have h : 0 < lower s := div_pos (BoxPrime.mu_pos hs) (by norm_num)
  exact ⟨h,by unfold ratio capValue; positivity⟩

set_option maxHeartbeats 850000 in
theorem eventual (hs : 100 ≤ s) :
    ∀ᶠ m : ℕ in atTop, 2 ≤ N s m ∧ lower s ≤ center s m ∧
      ∀ i ∈ Finset.Ioc (N s m) (2*N s m), |F s m i - center s m| ≤ ratio s * center s m := by
  obtain ⟨T₀,hT⟩ := BoxMass.mass_lower
  filter_upwards [eventually_ge_atTop T₀,eventually_ge_atTop (step 0 1*18)]
    with m hT' hh
  have hm : 1 ≤ m := le_trans (by decide : 1 ≤ step 0 1 * 18) hh
  have b := MassData.bounds hs (by decide : 1 ≤ 1) (le_refl 18) hh
  have hn := b.zmin.trans b.zmax
  have hc : lower s ≤ center s m := by
    have ht : T₀ ≤ 2^left s m := (hT'.trans b.slots).trans (Nat.lt_two_pow_self.le)
    have hx : 8^m * 2^left s m ≤ 2^right s m := by
      rw [show 8 = (2:ℕ)^3 by decide,← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by decide) b.width
    exact div_le_div_of_nonneg_right (hT _ m (12*s-3) (2*s) ht hm (by omega) hx) (by norm_num)
  refine ⟨by omega,hc,fun i hi => ?_⟩
  have hpos := (positive hs).1
  have he : 1 < 2^left s m := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (Nat.ne_of_gt (hm.trans b.slots))
  have hx : X s m < (2^left s m)^(4*s+1) := by
    rw [X,← pow_mul]; exact Nat.pow_lt_pow_right (by decide) b.count
  obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hi
  rw [← b.equal] at hu
  have hb : 0 ≤ F s m i ∧ F s m i ≤ capValue s := by
    rw [F]
    split
    · exact ⟨Nat.cast_nonneg _,BoxWeight.cap (fun _ hp => (Finset.mem_filter.mp hp).2)
        (fun _ hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1.le) he hx
        (by omega) (by omega) _⟩
    · unfold capValue; exact ⟨le_rfl,by positivity⟩
  have hh := mul_le_mul_of_nonneg_left hc (show 0 ≤ capValue s / lower s by unfold capValue; positivity)
  rw [div_mul_cancel₀ _ hpos.ne'] at hh
  rw [ratio,add_mul,one_mul,abs_le]
  constructor <;> linarith only [hh,hb.1,hb.2,hpos,hc]

end FiveCycle.SlotCenter
end

/- Upstream section SlotEuler. -/
section
open scoped BigOperators Classical

namespace FiveCycle.SlotEuler

set_option maxHeartbeats 650000 in
private noncomputable def factor (p : ℕ) : ℝ := 1 - 1 / (p : ℝ)^2

set_option maxHeartbeats 650000 in
private theorem telescoping (n : ℕ) :
    (∏ i ∈ Finset.range n, factor (i+2)) =
      ((n : ℝ)+2) / (2*((n : ℝ)+1)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, factor]
    push_cast
    field_simp
    ring

set_option maxHeartbeats 650000 in
private theorem lower_product (S : Finset ℕ) (w : ℕ)
    (hs : ∀ p ∈ S, 2 ≤ p ∧ p ≤ w) :
    (1/2 : ℝ) ≤ ∏ p ∈ S, factor p := by
  let n := w+1-2
  let T := (Finset.range n).image (fun i => i+2)
  have hsub : S ⊆ T := by
    intro p hp
    obtain ⟨hl, hh⟩ := hs p hp
    exact Finset.mem_image.mpr ⟨p-2, Finset.mem_range.mpr (by unfold n; omega), by omega⟩
  have hprod : (∏ p ∈ T, factor p) = ((n:ℝ)+2) / (2*((n:ℝ)+1)) := by
    unfold T
    rw [Finset.prod_image (fun _ _ _ _ he => Nat.add_right_cancel he)]
    exact telescoping n
  calc
    _ ≤ ∏ p ∈ T, factor p := by
      rw [hprod]
      exact (le_div_iff₀ (by positivity)).mpr (by linarith)
    _ ≤ _ := by
      apply Finset.prod_le_prod_of_subset_of_le_one₀ hsub
      · intro p hp
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
        have h : (1:ℝ) ≤ (↑(i+2:ℕ):ℝ)^2 :=
          one_le_pow₀ (by exact_mod_cast (show 1 ≤ i+2 by omega))
        exact sub_nonneg.mpr (div_le_one_of_le₀ h (zero_le_one.trans h))
      · intro p _ _
        exact sub_le_self _ (by positivity)

set_option maxHeartbeats 650000 in
theorem upper {w : ℕ} (hw : 1 < w) :
    0 < MassClass.V w ∧ 1 / MassClass.V w ≤ 4 * (1 + 48 * Real.log w) := by
  let S := PrimeMask.mask 1 w
  have hprime : MasterCrt.Primes S := PrimeMask.prime 1 w
  have hle (p : ℕ) (hp : p ∈ S) : p ≤ w := (PrimeMask.mem.mp hp).2.1
  have hpos : 0 < MassClass.V w := by
    unfold MassClass.V ShortPair.model
    exact Finset.prod_pos fun p hp =>
      sub_pos.mpr ((PrimeMask.limits hp).2.1.trans_lt (by norm_num))
  have hprod : (∏ p ∈ S, factor p) = MassClass.V w * ShortLogMoment.mass S := by
    change (∏ p ∈ S, factor p) =
      (∏ p ∈ S, (1 - 1/(p:ℝ))) * ∏ p ∈ S, (1 + 1/(p:ℝ))
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    unfold factor
    rw [← one_div_pow]
    ring
  have hl := lower_product S w (fun p hp => ⟨(hprime p hp).two_le, hle p hp⟩)
  rw [hprod] at hl
  have hb := hl.trans (mul_le_mul_of_nonneg_left (ShortTruncate.mertens hw hprime hle) hpos.le)
  refine ⟨hpos, (div_le_iff₀ hpos).mpr ?_⟩
  linarith only [hb]

end FiveCycle.SlotEuler
end

/- Upstream section SlotPrice. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotSum FiveCycle.MassBox FiveCycle.MassData FiveCycle.SlotCenter

namespace FiveCycle.SlotPrice

set_option maxHeartbeats 850000 in
noncomputable def C (w : ℕ) := 1 / MassClass.V w

set_option maxHeartbeats 850000 in
theorem decay {A : ℝ} (ha : 0 ≤ A) : ∀ᶠ w : ℕ in atTop, A * (C w/w) ≤ 1/64 := by
  have ht := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hs : Tendsto (fun w : ℝ => A * (4 * (1/w + 48 * (Real.log w/w)))) atTop (nhds 0) := by
    have hh := ((tendsto_inv_atTop_zero.add (ht.const_mul 48)).const_mul 4).const_mul A
    simpa only [one_div,mul_zero,add_zero,id_eq] using hh
  filter_upwards [eventually_ge_atTop 2,
    (hs.comp tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/64))] with w hw hh
  have he : C w / w ≤ 4 * (1/(w:ℝ) + 48 * (Real.log w/w)) := by
    refine le_trans (div_le_div_of_nonneg_right (SlotEuler.upper hw).2 (Nat.cast_nonneg w)) ?_
    exact le_of_eq (by ring)
  exact (mul_le_mul_of_nonneg_left he ha).trans (le_of_lt hh)

set_option maxHeartbeats 850000 in
theorem eventual {s R : ℕ} (p n : ℕ) (e : ℝ) (hs : 100 ≤ s) (hR : 0 < R) :
    ∃ W : ℕ, ∀ᶠ m : ℕ in atTop, ∀ w : ℕ, W ≤ w →
      centerSum s m (square p R w n e (C w)) ≤ center s m/64 := by
  have hr := (SlotCenter.positive hs).2
  have ha : 0 ≤ 16 * SlotSquare.cost R n e * ratio s := by
    unfold SlotSquare.cost SlotLevel.cap
    positivity
  obtain ⟨W,hW⟩ := eventually_atTop.1 (decay ha)
  refine ⟨max W 2,?_⟩
  filter_upwards [SlotCenter.eventual hs] with m hh
  intro w hw
  obtain ⟨hw',hw⟩ := max_le_iff.mp hw
  have hc : 0 ≤ C w := div_nonneg zero_le_one (SlotEuler.upper hw).1.le
  obtain ⟨hn,hl,hf⟩ := hh
  have hp := (SlotCenter.positive hs).1.trans_le hl
  have ht := SlotCount.sum p n e hn hw hR hc (mul_pos hr hp).le
    (fun i => F s m i - center s m) hf
  refine ht.trans ?_
  linarith only [mul_le_mul_of_nonneg_right (hW w hw') hp.le]

end FiveCycle.SlotPrice
end

/- Upstream section MarkMissing. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.MasterCrt FiveCycle.ShortCount

namespace FiveCycle.MarkMissing

open FiveCycle.MarkSplit FiveCycle.MarkModel FiveCycle.MarkAvoid FiveCycle.PrimeMask FiveCycle.MassClass
open FiveCycle.SlotPrice FiveCycle.MassConvolution FiveCycle.ShiftTriangle

variable {S : Finset ℕ} {u v w z B : ℕ} {h : ℝ}

set_option maxHeartbeats 850000 in
theorem point (hw : 1 < w) (hz : z < u) (hh : Real.log u ≤ h) :
    (if miss S u v then |delta w (C w) u| else 0) ≤
      h * (if Disjoint (mask 1 z) (bad S v u) then 1 else 0) +
      C w * (if Disjoint (mask 1 w) (bad S v u) then 1 else 0) := by
  have hc : 0 ≤ C w := div_nonneg zero_le_one (SlotEuler.upper hw).1.le
  have hp : 0 ≤ h := (Real.log_nonneg (by exact_mod_cast (show 1 ≤ u by omega))).trans hh
  by_cases hm : miss S u v
  · rw [if_pos hm,delta,Pi.sub_apply]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (SlotDivisors.nonneg _ _),P]
      split
      · next hq => rw [if_pos (MarkAvoid.prime hm hq.1 hz),mul_one]; exact hh
      split <;> simp [hp]
    · rw [U]
      split
      · next hq => rw [if_pos (MarkAvoid.rough hm hq),mul_one,abs_of_nonneg hc]
      rw [abs_zero]
      split <;> simp [hc]
  rw [if_neg hm]
  split_ifs <;> positivity

set_option maxHeartbeats 850000 in
theorem bound (hw : 1 < w) (hz : w ≤ z) (hb : z ≤ B) (hh : Real.log B ≤ h)
    (hs : S ⊆ mask 1 w) (hp : ∀ p ∈ S, 5 ≤ p) (hv : ∀ p ∈ S, ¬p ∣ v) :
    (∑ u ∈ Finset.Ioc z B, if miss S u v then |delta w (C w) u| else 0) ≤
      2 * B * (h * V z + 1) * E S + h * (z:ℝ)^880 + C w * (w:ℝ)^880 := by
  have hc : 0 ≤ C w := div_nonneg zero_le_one (SlotEuler.upper hw).1.le
  have hh' : 0 ≤ h := (Real.log_nonneg (by exact_mod_cast (show 1 ≤ B by omega))).trans hh
  have hs' : S ⊆ mask 1 z := by
    intro p h
    obtain ⟨h1,h2,h3⟩ := PrimeMask.mem.mp (hs h)
    exact PrimeMask.mem.mpr ⟨h1,h2.trans hz,h3⟩
  have hu (u : ℕ) (hu : u ∈ Finset.Ioc z B) :=
    point (S := S) (v := v) hw (Finset.mem_Ioc.mp hu).1
      ((Real.log_le_log (by exact_mod_cast (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hu).1)
        (Nat.cast_le.mpr (Finset.mem_Ioc.mp hu).2)).trans hh)
  refine (Finset.sum_le_sum hu).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have h1 := MarkSieve.bound hb (by omega : 1 ≤ z) hs' hp hv
  have h2 := MarkSieve.bound hb (by omega : 1 ≤ w) hs hp hv
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 hh') (mul_le_mul_of_nonneg_left h2 hc)).trans ?_
  have h3 : C w * V w = 1 := div_mul_cancel₀ _ (SlotEuler.upper hw).1.ne'
  have h4 := (SlotEuler.upper (hw.trans_le hz)).1
  have h5 := MarkModel.E_nonneg hp
  have h6 := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) z) hh') (mul_nonneg h4.le h5)
  have h7 := mul_nonneg (Nat.cast_nonneg (α := ℝ) z) h5
  linarith only [congrArg (fun x : ℝ => x * (((B:ℝ)-z) * E S)) h3,h6,h7]

end FiveCycle.MarkMissing
end

/- Upstream section MarkCostOne. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.MasterCrt FiveCycle.ShortCount

namespace FiveCycle.MarkCostOne

open FiveCycle.SlotPrice FiveCycle.MassConvolution FiveCycle.ShiftTriangle FiveCycle.MarkAvoid

variable {u v w B z p : ℕ} {h : ℝ}

set_option maxHeartbeats 850000 in
theorem delta (hw : 1 < w) (hu : 1 ≤ u) (hh : Real.log u ≤ h) :
    |ShiftTriangle.delta w (C w) u| ≤ h + C w := by
  have hc : 0 ≤ C w := div_nonneg zero_le_one (SlotEuler.upper hw).1.le
  have hp := (Real.log_nonneg (by exact_mod_cast hu : (1:ℝ) ≤ u)).trans hh
  rw [ShiftTriangle.delta,Pi.sub_apply]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (SlotDivisors.nonneg _ _),P]
    split <;> assumption
  · rw [U]
    split
    · exact (abs_of_nonneg hc).le
    · rw [abs_zero]; exact hc

set_option maxHeartbeats 850000 in
theorem square (hw : 1 < w) (hz : z ≤ B) (hh : Real.log B ≤ h)
    (hp : p.Prime) (hv : ¬p ∣ v) (hb : p^2 ≤ B) :
    (∑ u ∈ Finset.Ioc z B, if u*v ≡ 1 [MOD p^2] then |ShiftTriangle.delta w (C w) u| else 0) ≤
      (h+C w) * (2*(B:ℝ)/(p:ℝ)^2) := by
  have hc : 0 ≤ C w := div_nonneg zero_le_one (SlotEuler.upper hw).1.le
  have hB : 1 ≤ B := le_trans (Nat.one_le_pow _ _ hp.pos) hb
  have hh' := (Real.log_nonneg (by exact_mod_cast hB : (1:ℝ) ≤ B)).trans hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (MarkSquare.bound hp hv hz hb)
    (add_nonneg hh' hc))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu => ?_
  have h' : 1 ≤ u := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hu).1
  split
  · rw [mul_one]
    exact delta hw h' ((Real.log_le_log (by positivity)
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp hu).2)).trans hh)
  · rw [mul_zero]

end FiveCycle.MarkCostOne
end

/- Upstream section MarkPoint. -/
section
open scoped BigOperators

namespace FiveCycle.MarkPoint

def marks (P : Finset ℕ) (z : ℕ) : Finset ℕ :=
  P.filter (fun p => p ∣ z)

def ω (P : Finset ℕ) (z : ℕ) : ℕ :=
  (marks P z).card

noncomputable def localZ (P : Finset ℕ) (z : ℕ) : ℝ :=
  ∑ p ∈ marks P z, 1 / (1 + (ω P (z / p) : ℝ))

private theorem erase_subset {P : Finset ℕ} {p z : ℕ}
    (hP : ∀ q ∈ P, q.Prime) (hp : p ∈ marks P z) :
    (marks P z).erase p ⊆ marks P (z / p) := by
  obtain ⟨hpP, hd⟩ := Finset.mem_filter.mp hp
  intro q hq
  obtain ⟨hne, hq⟩ := Finset.mem_erase.mp hq
  obtain ⟨hqP, hqd⟩ := Finset.mem_filter.mp hq
  rw [← Nat.div_mul_cancel hd] at hqd
  refine Finset.mem_filter.mpr ⟨hqP, ((hP q hqP).dvd_mul.mp hqd).resolve_right ?_⟩
  intro hqp
  exact hne ((Nat.dvd_prime (hP p hpP)).mp hqp |>.resolve_left (hP q hqP).ne_one)

private theorem div_eq_erase {P : Finset ℕ} {p z : ℕ}
    (hP : ∀ q ∈ P, q.Prime) (hp : p ∈ marks P z) (hsq : ¬ p ^ 2 ∣ z) :
    marks P (z / p) = (marks P z).erase p := by
  refine Finset.Subset.antisymm ?_ (erase_subset hP hp)
  have hd := (Finset.mem_filter.mp hp).2
  intro q hq
  obtain ⟨hqP, hqd⟩ := Finset.mem_filter.mp hq
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr
    ⟨hqP, hqd.trans (Nat.div_dvd_of_dvd hd)⟩⟩
  intro he
  subst q
  apply hsq
  simpa only [pow_two, Nat.div_mul_cancel hd] using
    (mul_dvd_mul hqd (dvd_refl p) : p * p ∣ (z / p) * p)

theorem bound {P : Finset ℕ} {z : ℕ} (hP : ∀ p ∈ P, p.Prime) :
    0 ≤ localZ P z ∧ localZ P z ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun p _ => by positivity
  by_cases hn : (marks P z).Nonempty
  · have hc : 0 < ((marks P z).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hn
    calc
      localZ P z ≤ ∑ _p ∈ marks P z, 1 / ((marks P z).card : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hcard := Finset.card_le_card (erase_subset hP hp)
        rw [Finset.card_erase_of_mem hp] at hcard
        apply one_div_le_one_div_of_le hc
        have hNat : (marks P z).card ≤ 1 + ω P (z / p) := by
          change (marks P z).card ≤ 1 + (marks P (z / p)).card
          omega
        exact_mod_cast hNat
      _ = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self hc.ne']
  · have he := Finset.not_nonempty_iff_eq_empty.mp hn
    unfold localZ
    rw [he, Finset.sum_empty]
    exact zero_le_one

theorem eq_one {P : Finset ℕ} {z : ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hn : (marks P z).Nonempty) (hsq : ∀ p ∈ P, ¬ p ^ 2 ∣ z) :
    localZ P z = 1 := by
  have hc : 0 < ((marks P z).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hn
  calc
    localZ P z = ∑ _p ∈ marks P z, 1 / ((marks P z).card : ℝ) := by
      apply Finset.sum_congr rfl
      intro p hp
      have hNat : 1 + ω P (z / p) = (marks P z).card := by
        unfold ω
        rw [div_eq_erase hP hp (hsq p (Finset.mem_filter.mp hp).1), Finset.card_erase_of_mem hp]
        have := Finset.card_pos.mpr hn
        omega
      have he : 1 + (ω P (z / p) : ℝ) = ((marks P z).card : ℝ) := by
        exact_mod_cast hNat
      rw [he]
    _ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self hc.ne']

end FiveCycle.MarkPoint
end

/- Upstream section MarkLoss. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.MasterCrt FiveCycle.ShortCount

namespace FiveCycle.MarkLoss

open FiveCycle.MarkPoint FiveCycle.MarkAvoid

variable {I S : Finset ℕ} {P : ℕ → Finset ℕ} {u v z : ℕ}

set_option maxHeartbeats 850000 in
noncomputable def Z (I : Finset ℕ) (P : ℕ → Finset ℕ) (z : ℕ) :=
  ∏ i ∈ I, localZ (P i) z

set_option maxHeartbeats 850000 in
theorem factor (hp : ∀ i ∈ I, Primes (P i)) : 0 ≤ Z I P z ∧ Z I P z ≤ 1 :=
  ⟨Finset.prod_nonneg (fun i hi => (MarkPoint.bound (hp i hi)).1),
    Finset.prod_le_one₀ (fun i hi => (MarkPoint.bound (hp i hi)).1)
      (fun i hi => (MarkPoint.bound (hp i hi)).2)⟩

set_option maxHeartbeats 850000 in
theorem loss (hp : ∀ i ∈ I, Primes (P i)) (hs : ∀ i ∈ I, P i ⊆ S)
    (huv : 1 ≤ u*v) :
    1 - Z I P (u*v-1) ≤ (∑ i ∈ I, if miss (P i) u v then (1:ℝ) else 0) +
      (∑ p ∈ S, if u*v ≡ 1 [MOD p^2] then (1:ℝ) else 0) := by
  let L (i : ℕ) := if miss (P i) u v then (1:ℝ) else 0
  let R (p : ℕ) := if u*v ≡ 1 [MOD p^2] then (1:ℝ) else 0
  have hl (i : ℕ) : 0 ≤ L i := by unfold L; split <;> norm_num
  have hr (p : ℕ) : 0 ≤ R p := by unfold R; split <;> norm_num
  have h0 := Finset.sum_nonneg (s := I) fun i _ => hl i
  have h1 := Finset.sum_nonneg (s := S) fun p _ => hr p
  have h2 := sub_le_self (1:ℝ) (factor (z := u*v-1) hp).1
  by_cases hm : ∃ i ∈ I, miss (P i) u v
  · obtain ⟨i,hi,he⟩ := hm
    have hh := Finset.single_le_sum (f := L) (fun i _ => hl i) hi
    rw [show L i = 1 from if_pos he] at hh
    exact h2.trans (hh.trans (le_add_of_nonneg_right h1))

  by_cases hd : ∃ p ∈ S, u*v ≡ 1 [MOD p^2]
  · obtain ⟨p,hp',he⟩ := hd
    have hh := Finset.single_le_sum (f := R) (fun i _ => hr i) hp'
    rw [show R p = 1 from if_pos he] at hh
    exact h2.trans (hh.trans (le_add_of_nonneg_left h0))
  have hz : Z I P (u*v-1) = 1 := by
    refine Finset.prod_eq_one fun i hi => MarkPoint.eq_one (hp i hi) ?_ ?_
    · by_contra hn
      refine hm ⟨i,hi,fun p h he => hn ⟨p,?_⟩⟩
      exact Finset.mem_filter.mpr ⟨h,(Nat.modEq_iff_dvd' huv).mp he.symm⟩
    · exact fun p h he => hd ⟨p,hs i hi h,((Nat.modEq_iff_dvd' huv).mpr he).symm⟩
  rw [hz,sub_self]
  exact add_nonneg h0 h1

end FiveCycle.MarkLoss
end

/- Upstream section TagChoice. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.MasterCrt

namespace FiveCycle.TagChoice

set_option maxHeartbeats 850000 in
abbrev Tags (I : Finset ℕ) (P : ℕ → Finset ℕ) := (i : ↥I) → ↥(P i.val)
variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {z : ℕ}

set_option maxHeartbeats 850000 in
def product (f : Tags I P) := ∏ i : ↥I, (f i).val

set_option maxHeartbeats 850000 in
def extend (f : Tags I P) (i : ℕ) := if h : i ∈ I then (f ⟨i,h⟩).val else 1

set_option maxHeartbeats 850000 in
theorem extend_mem (f : Tags I P) (i : ℕ) (hi : i ∈ I) : extend f i ∈ P i := by
  rw [extend,dif_pos hi]
  exact (f ⟨i,hi⟩).property

set_option maxHeartbeats 850000 in
theorem extend_prod (f : Tags I P) : (∏ i ∈ I, extend f i) = product f := by
  rw [← Finset.prod_attach,product]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [extend,dif_pos i.property]

set_option maxHeartbeats 850000 in
theorem positive (hp : ∀ i ∈ I, Primes (P i)) (f : Tags I P) : 0 < product f :=
  Finset.prod_pos fun i _ => (hp i i.property _ (f i).property).pos

set_option maxHeartbeats 850000 in
private theorem eq_idx (hd : Set.PairwiseDisjoint (I : Set ℕ) P) (f g : Tags I P)
    {i j : ↥I} (he : (f i).val = (g j).val) : i = j := by
  apply Subtype.ext
  by_contra hn
  exact Finset.disjoint_left.mp (hd i.property j.property hn)
    (f i).property (he.symm ▸ (g j).property)

set_option maxHeartbeats 850000 in
theorem dvd_iff (hp : ∀ i ∈ I, Primes (P i)) (hd : Set.PairwiseDisjoint (I : Set ℕ) P)
    (f : Tags I P) : product f ∣ z ↔ ∀ i, (f i).val ∣ z := by
  constructor
  · intro h i
    exact (Finset.dvd_prod_of_mem (fun j => (f j).val) (Finset.mem_univ i)).trans h
  intro h
  apply Int.natCast_dvd_natCast.mp
  rw [product,Nat.cast_prod]
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hn
    exact Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hp _ i.property _ (f i).property)
      (hp _ j.property _ (f j).property)).mpr fun he => hn (eq_idx hd f f he))
  · exact fun i _ => Int.natCast_dvd_natCast.mpr (h i)

set_option maxHeartbeats 850000 in
theorem injective (hp : ∀ i ∈ I, Primes (P i)) (hd : Set.PairwiseDisjoint (I : Set ℕ) P) :
    Function.Injective (product (I := I) (P := P)) := by
  intro f g h
  funext i
  have ht := hp _ i.property _ (f i).property
  have hdiv := (dvd_iff hp hd f).mp (dvd_of_eq h) i
  obtain ⟨j,_,hj⟩ := (ht.prime.dvd_finsetProd_iff (fun j => (g j).val)).mp hdiv
  have he := ((Nat.dvd_prime (hp _ j.property _ (g j).property)).mp hj).resolve_left ht.ne_one
  obtain rfl := eq_idx hd f g he
  exact Subtype.ext he

end FiveCycle.TagChoice
end

/- Upstream section MinorArray. -/
section
open scoped BigOperators Classical
open FiveCycle.TagChoice

namespace FiveCycle.MinorArray

set_option maxHeartbeats 850000 in
abbrev Arr (I : Finset ℕ) (P : ℕ → Finset ℕ) (m : ℕ) := Fin m → Tags I P

set_option maxHeartbeats 850000 in
abbrev Pick (I : Finset ℕ) (m : ℕ) := ↥I → Fin m

variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {m : ℕ}

set_option maxHeartbeats 850000 in
def total (A : Arr I P m) := ∏ j, product (A j)

set_option maxHeartbeats 850000 in
def Unique (A : Arr I P m) := ∀ i : ↥I, Function.Injective (fun j => A j i)

set_option maxHeartbeats 850000 in
def fill (q : Pick I (m+1)) (X : Arr I P m) (f : Tags I P) : Arr I P (m+1) :=
  fun j i => Fin.insertNth (α := fun _ => ↥(P i.val)) (q i) (f i) (fun k => X k i) j

set_option maxHeartbeats 850000 in
@[simp] theorem fill_apply_same (q : Pick I (m+1)) (X : Arr I P m) (f : Tags I P)
    (i : ↥I) : fill q X f (q i) i = f i :=
  Fin.insertNth_apply_same (α := fun _ => ↥(P i.val)) (q i) (f i) (fun k => X k i)

set_option maxHeartbeats 850000 in
@[simp] theorem fill_apply_succAbove (q : Pick I (m+1)) (X : Arr I P m) (f : Tags I P)
    (i : ↥I) (j : Fin m) : fill q X f ((q i).succAbove j) i = X j i :=
  Fin.insertNth_apply_succAbove (α := fun _ => ↥(P i.val)) (q i) (f i) (fun k => X k i) j

set_option maxHeartbeats 850000 in
theorem total_fill (q : Pick I (m+1)) (X : Arr I P m) (f : Tags I P) :
    total (fill q X f) = total X * product f := by
  unfold total TagChoice.product
  calc
    _ = ∏ i : ↥I, ∏ j : Fin (m+1), (fill q X f j i).val := Finset.prod_comm
    _ = ∏ i : ↥I, (f i).val * ∏ j : Fin m, (X j i).val := by
      apply Finset.prod_congr rfl
      intro i _
      rw [Fin.prod_univ_succAbove _ (q i)]
      simp only [fill_apply_same, fill_apply_succAbove]
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_comm]
      exact mul_comm _ _

set_option maxHeartbeats 850000 in
theorem unique_fill (q : Pick I (m+1)) (X : Arr I P m) (f : Tags I P) :
    Unique (fill q X f) ↔ Unique X ∧ ∀ i j, X j i ≠ f i := by
  constructor
  · intro hn
    refine ⟨?_, ?_⟩
    · intro i j k he
      apply Fin.succAbove_right_injective (p := q i)
      apply hn i
      simpa only [fill_apply_succAbove] using he
    · intro i j he
      apply Fin.succAbove_ne (q i) j
      apply hn i
      simpa only [fill_apply_succAbove, fill_apply_same] using he
  · rintro ⟨hx, hf⟩ i j k he
    rcases (q i).eq_self_or_eq_succAbove j with rfl | ⟨r, rfl⟩ <;>
      rcases (q i).eq_self_or_eq_succAbove k with rfl | ⟨s, rfl⟩
    · rfl
    · exact (hf i s (by simpa only [fill_apply_same, fill_apply_succAbove] using he.symm)).elim
    · exact (hf i r (by simpa only [fill_apply_succAbove, fill_apply_same] using he)).elim
    · exact congrArg (q i).succAbove (hx i (by simpa only [fill_apply_succAbove] using he))

set_option maxHeartbeats 850000 in
theorem fill_bijective (q : Pick I (m+1)) :
    Function.Bijective (fun z : Arr I P m × Tags I P => fill q z.1 z.2) := by
  constructor
  · intro a b he
    refine Prod.ext ?_ ?_
    · funext j i
      have hh := congrFun (congrFun he ((q i).succAbove j)) i
      simpa only [fill_apply_succAbove] using hh
    · funext i
      have hh := congrFun (congrFun he (q i)) i
      simpa only [fill_apply_same] using hh
  · intro A
    refine ⟨(fun j i => A ((q i).succAbove j) i, fun i => A (q i) i), ?_⟩
    funext j i
    rcases (q i).eq_self_or_eq_succAbove j with rfl | ⟨r, rfl⟩
    · exact fill_apply_same _ _ _ _
    · exact fill_apply_succAbove _ _ _ _ _

end FiveCycle.MinorArray
end

/- Upstream section StairScale. -/
section
open Filter

namespace FiveCycle.StairScale

set_option maxHeartbeats 650000 in
private theorem square_le (n : ℕ) (hn : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hlin : 2*n+1 ≤ 4*n := by omega
    have hmul : 4*n ≤ n*n := Nat.mul_le_mul_right _ hn
    calc
      _ ≤ n^2*2 := by nlinarith only [hlin.trans hmul]
      _ ≤ 2^n*2 := Nat.mul_le_mul_right _ ih
      _ = _ := (pow_succ 2 n).symm

set_option maxHeartbeats 650000 in
theorem bounds {b k d : ℕ} (hd : 8 ≤ d) (_hk : 1 ≤ k) (hbk : b ≤ 2*d*k)
    (hb : 2^(16*d) ≤ b) :
    let q := 2*Nat.log 2 b+2
    let Q := 2^q
    q ≤ k ∧ b^2 ≤ Q ∧ Q ≤ 4*b^2 ∧ Q^2 ≤ 2^k := by
  let l := Nat.log 2 b
  let q := 2*l+2
  let Q : ℕ := 2^q
  change q ≤ k ∧ b^2 ≤ Q ∧ Q ≤ 4*b^2 ∧ Q^2 ≤ 2^k
  have hb0 : 0 < b := (Nat.pow_pos (by decide : 0 < (2:ℕ))).trans_le hb
  have hL : 16*d ≤ l := Nat.le_log_of_pow_le (by decide) hb
  have hpow : (2:ℕ)^l ≤ b := Nat.pow_log_le_self 2 hb0.ne'
  have hb' : b < (2:ℕ)^(l+1) := Nat.lt_pow_succ_log_self (by decide) b
  have hlin : 2*d*(4*l+4) ≤ (2:ℕ)^l := calc
    _ = (8*d)*(l+1) := by ring
    _ ≤ (8*d)*(2*l) := Nat.mul_le_mul_left _ (by omega)
    _ = (16*d)*l := by ring
    _ ≤ l*l := Nat.mul_le_mul_right _ hL
    _ = l^2 := by rw [pow_two]
    _ ≤ _ := square_le l (by omega)
  have hkBig : 4*l+4 ≤ k :=
    Nat.le_of_mul_le_mul_left (hlin.trans (hpow.trans hbk)) (by omega)
  have hq2 : q*2 ≤ k := by unfold q; omega
  refine ⟨by omega, ?_, ?_, ?_⟩
  · calc
      _ ≤ ((2:ℕ)^(l+1))^2 := Nat.pow_le_pow_left hb'.le _
      _ = Q := by
        change ((2:ℕ)^(l+1))^2 = (2:ℕ)^(2*l+2)
        rw [← pow_mul, show (l+1)*2 = 2*l+2 by omega]
  · calc
      _ = 4*((2:ℕ)^l)^2 := by
        change (2:ℕ)^(2*l+2) = 4*((2:ℕ)^l)^2
        rw [← pow_mul, show 2*l+2 = 2+l*2 by omega, pow_add, show (2:ℕ)^2 = 4 by decide]
      _ ≤ _ := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hpow _)
  · change ((2:ℕ)^q)^2 ≤ 2^k
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hq2

set_option maxHeartbeats 650000 in
theorem eventual {d : ℕ} (hd : 8 ≤ d) :
    ∀ᶠ b : ℕ in atTop, ∀ {k : ℕ}, 1 ≤ k → b ≤ 2*d*k →
      let q := 2*Nat.log 2 b+2
      let Q := 2^q
      q ≤ k ∧ b^2 ≤ Q ∧ Q ≤ 4*b^2 ∧ Q^2 ≤ 2^k := by
  filter_upwards [eventually_ge_atTop ((2:ℕ)^(16*d))] with b hb
  intro k hk hbk
  exact bounds hd hk hbk hb

end FiveCycle.StairScale
end

/- Upstream section BandGrid. -/
section
open Filter

namespace FiveCycle.BandGrid

set_option maxHeartbeats 850000 in
def g (K b : ℕ) := Nat.log 2 b / (100*(60*K+1))
set_option maxHeartbeats 850000 in
def a (K b i : ℕ) := Nat.log 2 b / 10 + (2*i+1)*g K b
set_option maxHeartbeats 850000 in
def lo (K b i : ℕ) := 2 ^ a K b i
set_option maxHeartbeats 850000 in
def hi (K b i : ℕ) := 2 ^ (a K b i + g K b)

variable {K b i j : ℕ}

set_option maxHeartbeats 850000 in
theorem limits (hb : 0 < b) (hg : 1 ≤ g K b) (hi' : i ≤ 60*K) :
    b < (lo K b i)^10 ∧ (hi K b i)^8 ≤ b ∧ lo K b i < hi K b i := by
  let l := Nat.log 2 b
  have hh : 50*((2*i+2)*g K b) ≤ l := by
    calc
      _ = g K b * (100*(i+1)) := by ring
      _ ≤ g K b * (100*(60*K+1)) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ l := Nat.div_mul_le_self _ _
  have h0 : 1 ≤ (2*i+1)*g K b := Nat.mul_pos (by omega) hg
  have h1 : l+1 ≤ a K b i*10 := by unfold a; omega
  have h2 : (a K b i + g K b)*8 ≤ l := by
    rw [show 2*i+2 = 2*i+1+1 by omega,add_mul,one_mul] at hh
    unfold a
    omega
  unfold lo hi
  rw [← pow_mul,← pow_mul]
  exact ⟨(Nat.lt_pow_succ_log_self (by decide : 1 < 2) b).trans_le
    (Nat.pow_le_pow_right (by decide) h1),
    (Nat.pow_le_pow_right (by decide : 0 < 2) h2).trans (Nat.pow_log_le_self _ hb.ne'),
    Nat.pow_lt_pow_right (by decide) (by omega)⟩

set_option maxHeartbeats 850000 in
theorem step (K b i : ℕ) : hi K b i = 2^g K b * lo K b i := by
  rw [hi,lo,add_comm,pow_add]

set_option maxHeartbeats 850000 in
theorem gap (hij : i < j) : 2^g K b * hi K b i ≤ lo K b j := by
  have he := Nat.mul_le_mul_right (g K b) (show 2*i+1+2 ≤ 2*j+1 by omega)
  rw [add_mul,two_mul (g K b)] at he
  rw [hi,lo,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold a; omega)

set_option maxHeartbeats 850000 in
theorem grows (K t : ℕ) : ∀ᶠ b : ℕ in atTop, t ≤ g K b := by
  filter_upwards [eventually_ge_atTop ((2:ℕ)^(t*(100*(60*K+1))))] with b hb
  exact (Nat.le_div_iff_mul_le (by omega : 0 < 100*(60*K+1))).mpr (Nat.le_log_of_pow_le (by decide) hb)

end FiveCycle.BandGrid
end

/- Upstream section BandSize. -/
section
open Filter

namespace FiveCycle.BandSize

open FiveCycle.BandGrid
variable {K b i j C : ℕ}

set_option maxHeartbeats 850000 in
private theorem square (n : ℕ) (hn : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h := Nat.mul_le_mul_right n hn
    rw [pow_succ 2 n]
    nlinarith only [ih,h,hn]

set_option maxHeartbeats 850000 in
theorem lower (hg : 10*C+4 ≤ g K b) (i : ℕ) :
    C * (Nat.log 2 b+1) ≤ lo K b i ∧ b^C ≤ 2^lo K b i := by
  have hh : g K b ≤ (2*i+1)*g K b := Nat.le_mul_of_pos_left _ (by omega)
  have hc : 10*C ≤ a K b i := by unfold a; omega
  have hl : Nat.log 2 b+1 ≤ 10*a K b i := by unfold a; omega
  have he : C * (Nat.log 2 b+1) ≤ lo K b i := calc
    _ ≤ C * (10*a K b i) := Nat.mul_le_mul_left _ hl
    _ = (10*C)*a K b i := by ring
    _ ≤ (a K b i)^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hc
    _ ≤ _ := square _ (by unfold a; omega)
  refine ⟨he, (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) b).le C).trans ?_⟩
  rw [← pow_mul,mul_comm (Nat.log 2 b+1)]
  exact Nat.pow_le_pow_right (by decide) he

set_option maxHeartbeats 850000 in
theorem upper (hb : 0 < b) (hg : K+3 ≤ g K b) (hi' : i ≤ 60*K) :
    (3+K*hi K b i)^4 ≤ b := by
  have hh := (limits hb (by omega : 1 ≤ g K b) hi').2.1
  have h0 : K+3 ≤ hi K b i := hg.trans ((Nat.le_add_left _ (a K b i)).trans Nat.lt_two_pow_self.le)
  have he : 3 + K*hi K b i ≤ (hi K b i)^2 := by
    have hu := Nat.mul_le_mul_right (hi K b i) h0
    rw [pow_two]
    rw [add_mul] at hu
    omega
  refine (Nat.pow_le_pow_left he 4).trans ?_
  rw [← pow_mul]
  exact hh

set_option maxHeartbeats 850000 in
theorem separated (hg : 1 ≤ g K b) (hij : i < j) : hi K b i < lo K b j := by
  have h : 0 < hi K b i := Nat.pow_pos (by decide)
  have he : 1 < (2:ℕ)^g K b := Nat.one_lt_two_pow (by omega)
  exact lt_of_lt_of_le (by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right he h)
    (gap hij)

end FiveCycle.BandSize
end

/- Upstream section MarkEuler. -/
section
open scoped BigOperators
open FiveCycle.PrimeMask FiveCycle.PrimeModel FiveCycle.ShortPair

namespace FiveCycle.MarkEuler

set_option maxHeartbeats 650000 in
def band (x y : ℕ) : Finset ℕ :=
  (Finset.Ioc x y).filter Nat.Prime

set_option maxHeartbeats 650000 in
theorem E_le {S : Finset ℕ} (hS : ∀ p ∈ S, 2 ≤ p) :
    MarkModel.E S ≤ model S inv := by
  unfold MarkModel.E model inv
  apply Finset.prod_le_prod₀
  · intro p hp
    have h : (2 : ℝ) ≤ p := by exact_mod_cast hS p hp
    exact sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by linarith))
  · intro p hp
    have h : (2 : ℝ) ≤ p := by exact_mod_cast hS p hp
    exact sub_le_sub_left (one_div_le_one_div_of_le (by linarith) (by linarith)) _

set_option maxHeartbeats 650000 in
theorem factor {x y : ℕ} (hxy : x ≤ y) :
    MassClass.V y = MassClass.V x * model (band x y) inv := by
  have hsub : mask 1 x ⊆ mask 1 y := by
    intro p hp
    obtain ⟨hpp, hpx, hp1⟩ := PrimeMask.mem.mp hp
    exact PrimeMask.mem.mpr ⟨hpp, hpx.trans hxy, hp1⟩
  have hband : (mask 1 y) \ (mask 1 x) = band x y := by
    ext p
    rw [Finset.mem_sdiff, band, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨hy, hx⟩
      obtain ⟨hp, hpy, hp1⟩ := PrimeMask.mem.mp hy
      exact ⟨⟨lt_of_not_ge (fun h => hx (PrimeMask.mem.mpr ⟨hp, h, hp1⟩)), hpy⟩, hp⟩
    · rintro ⟨⟨hpx, hpy⟩, hp⟩
      exact ⟨PrimeMask.mem.mpr ⟨hp, hpy, hp.not_dvd_one⟩,
        fun hh => (not_le_of_gt hpx) (PrimeMask.mem.mp hh).2.1⟩
  have hsplit : mask 1 x ∪ band x y = mask 1 y := by
    rw [← hband, Finset.union_comm, Finset.sdiff_union_of_subset hsub]
  have hdis : Disjoint (mask 1 x) (band x y) := by
    rw [← hband]
    exact Finset.disjoint_sdiff
  unfold MassClass.V model
  rw [← Finset.prod_union hdis, hsplit]

set_option maxHeartbeats 650000 in
theorem ratio {x y : ℕ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    model (band x y) inv = MassClass.V y / MassClass.V x := by
  have hVx := (SlotEuler.upper (show 1 < x by omega)).1
  apply (eq_div_iff hVx.ne').mpr
  rw [mul_comm, ← factor hxy]

set_option maxHeartbeats 650000 in
private theorem V_log {x : ℕ} (hx : 2 ≤ x) :
    MassClass.V x * Real.log (x : ℝ) ≤ 1 := by
  have hVx := (SlotEuler.upper (show 1 < x by omega)).1
  have hlog : Real.log (x : ℝ) ≤ Real.log ((x : ℝ) + 1) :=
    Real.log_le_log (by exact_mod_cast (show 0 < x by omega)) (by linarith)
  have hmask : MassClass.V x * Real.log ((x : ℝ) + 1) ≤ 1 := by
    simpa only [Nat.totient_one, Nat.cast_one, mul_one, MassClass.V] using
      (PrimeMask.bound (m := 1) (show 1 ≤ x by omega) (by decide : 0 < (1:ℕ)))
  exact (mul_le_mul_of_nonneg_left hlog hVx.le).trans hmask

set_option maxHeartbeats 650000 in
theorem ratio_bounds {x y : ℕ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    Real.log (x : ℝ) / (4 * (1 + 48 * Real.log (y : ℝ))) ≤ MassClass.V y / MassClass.V x ∧
      MassClass.V y / MassClass.V x ≤ 4 * (1 + 48 * Real.log (x : ℝ)) / Real.log (y : ℝ) := by
  have hy : 2 ≤ y := hx.trans hxy
  obtain ⟨hVx, hCx⟩ := SlotEuler.upper (show 1 < x by omega)
  obtain ⟨hVy, hCy⟩ := SlotEuler.upper (show 1 < y by omega)
  have hlx : 0 < Real.log (x : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hly : 0 < Real.log (y : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have hCy_pos : 0 < 4 * (1 + 48 * Real.log (y : ℝ)) := by positivity
  have hleft : 1 / (4 * (1 + 48 * Real.log (y : ℝ))) ≤ MassClass.V y := by
    apply (div_le_iff₀ hCy_pos).mpr
    simpa only [mul_comm] using (div_le_iff₀ hVy).mp hCy
  have hright : Real.log (x : ℝ) ≤ 1 / MassClass.V x := by
    apply (le_div_iff₀ hVx).mpr
    simpa only [mul_comm] using V_log hx
  have hVy' : MassClass.V y ≤ 1 / Real.log (y : ℝ) := (le_div_iff₀ hly).mpr (V_log hy)
  constructor
  · calc
      _ = (1 / (4 * (1 + 48 * Real.log (y : ℝ)))) * Real.log (x : ℝ) := by ring
      _ ≤ MassClass.V y * (1 / MassClass.V x) := mul_le_mul hleft hright hlx.le hVy.le
      _ = _ := by ring
  · calc
      _ = MassClass.V y * (1 / MassClass.V x) := by ring
      _ ≤ (1 / Real.log (y : ℝ)) * (4 * (1 + 48 * Real.log (x : ℝ))) :=
        mul_le_mul hVy' hCx (by positivity) (by positivity)
      _ = _ := by ring

set_option maxHeartbeats 650000 in
theorem bound {x y : ℕ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    MarkModel.E (band x y) ≤ MassClass.V y / MassClass.V x ∧
      MarkModel.E (band x y) ≤ 4 * (1 + 48 * Real.log (x : ℝ)) / Real.log (y : ℝ) := by
  have he := E_le (S := band x y) (fun p hp => (Finset.mem_filter.mp hp).2.two_le)
  rw [ratio hx hxy] at he
  exact ⟨he, he.trans (ratio_bounds hx hxy).2⟩

end FiveCycle.MarkEuler
end
