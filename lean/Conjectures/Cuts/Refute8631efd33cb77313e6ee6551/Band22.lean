import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band22A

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


/- Upstream section StairError. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.TerminalMean FiveCycle.TerminalClip

namespace FiveCycle.StairError

open FiveCycle.StairGrid

variable {N H J Q a c u : ℕ} {F : ℕ → ℕ → ℝ} {D : ℕ → ℝ} {A : ℝ}

set_option maxHeartbeats 850000 in
noncomputable def piece (N a c : ℕ) (F : ℕ → ℕ → ℝ) (u : ℕ) :=
  ∑ v ∈ Finset.Ioc (N/a) (2*N/c), F u v

set_option maxHeartbeats 850000 in
noncomputable def full (N : ℕ) (F : ℕ → ℕ → ℝ) (u : ℕ) :=
  ∑ v ∈ Finset.Ioc (N/u) (2*N/u), F u v

set_option maxHeartbeats 850000 in
theorem inner (hN : N = H*J) (hh : 0 < H) (hQ : 2*Q ≤ J) (hq : 0 < Q)
    (hHa : H ≤ a) (hu : a < u) (huc : u ≤ c) (hw : Q*(c-a) ≤ a)
    (ha : 0 ≤ A) (hf : ∀ v ∈ Finset.Ioc (N/u) (2*N/u), |F u v| ≤ A) :
    |full N F u - piece N a c F u| ≤ 4*(J:ℝ)/Q * A := by
  let S := Finset.Ioc (N/u) (2*N/u)
  let T := Finset.Ioc (N/a) (2*N/c)
  have he : T ⊆ S := Finset.Ioc_subset_Ioc
    (Nat.div_le_div_left hu.le (hh.trans_le hHa)) (Nat.div_le_div_left huc ((hh.trans_le hHa).trans hu))
  have hc : ((S \ T).card:ℝ) ≤ 4*(J:ℝ)/Q := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact_mod_cast StairGap.omitted hN hh hQ hHa hu huc hw

  rw [full,piece,← Finset.sum_sdiff_eq_sub he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (s := S \ T) (fun v hv => hf v (Finset.mem_sdiff.mp hv).1)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc ha

set_option maxHeartbeats 850000 in
noncomputable def rectangles (N H Q : ℕ) (F : ℕ → ℕ → ℝ) :=
  ∑ j ∈ Finset.range Q, ∑ u ∈ strip H Q j,
    piece N (edge H Q j) (edge H Q (j+1)) F u

set_option maxHeartbeats 850000 in
theorem band (hN : N = H*J) (hh : 0 < H) (hQ : 2*Q ≤ J) (hq : 0 < Q) (hd : Q ∣ H)
    (ha : 0 ≤ A) (hf : ∀ u ∈ Finset.Ioc H (2*H), ∀ v ∈ Finset.Ioc (N/u) (2*N/u),
      |F u v| ≤ A * |D u|)
    (hs : ∑ u ∈ Finset.Icc 1 (2*H), |D u| ≤ 9 * (↑(2*H:ℕ):ℝ)) :
    |(∑ u ∈ Finset.Ioc H (2*H), full N F u) - rectangles N H Q F| ≤
      72*A*N/Q := by
  let L := 4*(J:ℝ)/Q
  calc
    _ ≤ ∑ u ∈ Finset.Ioc H (2*H), L * (A * |D u|) := by
      rw [bands hd,bands hd,rectangles,← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      rw [← Finset.sum_sub_distrib]
      obtain ⟨hl,_,hr,he⟩ := limits hh hd (Finset.mem_range.mp hj)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u hu => ?_)
      obtain ⟨hu',hu''⟩ := Finset.mem_Ioc.mp hu
      exact inner hN hh hQ hq hl hu' hu'' (he.le.trans hl) (by positivity)
        (hf u (Finset.Ioc_subset_Ioc hl hr hu))
    _ ≤ L * (A * (9 * (↑(2*H:ℕ):ℝ))) := by
      rw [← Finset.mul_sum,← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by unfold L; positivity)
      apply mul_le_mul_of_nonneg_left _ ha
      refine le_trans ?_ hs
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi => Finset.mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hi).1,
          (Finset.mem_Ioc.mp hi).2⟩) (fun _ _ _ => abs_nonneg _)
    _ = _ := by unfold L; rw [hN]; push_cast; ring

end FiveCycle.StairError
end

/- Upstream section StairBand. -/
section
open scoped BigOperators Classical

namespace FiveCycle.StairBand

set_option maxHeartbeats 650000 in
private theorem indices_cases {b k i : ℕ} (hi : i ∈ StairPartition.indices b k) :
    (k ≤ i ∧ i < b/2-k) ∨ (b/2+k ≤ i ∧ i < b-k-1) := by
  simpa only [StairPartition.indices, Finset.mem_union, Finset.mem_Ico] using hi

set_option maxHeartbeats 650000 in
theorem bounds {b k i : ℕ} (hk : 2*k+2 ≤ b/2) (hi : i ∈ StairPartition.indices b k) :
    let H : ℕ := 2^i
    let N : ℕ := 2^(b-1)
    let J : ℕ := 2^(b-1-i)
    N = H*J ∧ 2^k ≤ H ∧ 2*2^k ≤ J ∧ H ≤ 2^b ∧ 2*H ≤ 2*N := by
  have hc := indices_cases hi
  have hil : k ≤ i := by omega
  have hiu : i ≤ b-1 := by omega
  have hj : k+1 ≤ b-1-i := by omega
  change (2:ℕ)^(b-1) = 2^i * 2^(b-1-i) ∧ 2^k ≤ 2^i ∧ 2*2^k ≤ 2^(b-1-i) ∧
    2^i ≤ 2^b ∧ 2*2^i ≤ 2*2^(b-1)
  refine ⟨?_, Nat.pow_le_pow_right (by decide) hil, ?_,
    Nat.pow_le_pow_right (by decide) (by omega),
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hiu)⟩
  · rw [← pow_add, show i+(b-1-i) = b-1 by omega]
  · rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) hj

set_option maxHeartbeats 650000 in
theorem separated {b k i V : ℕ} (hk : 2*k+2 ≤ b/2) (hi : i ∈ StairPartition.indices b k)
    (he : Even b) (hV : V ≤ 2^(b-1-i)) (hJ : 2^(b-1-i) ≤ 2*V) :
    (2:ℕ)^(2*k)*2^i ≤ V ∨ 2^(2*k)*V ≤ 2^i := by
  have hb : 2*(b/2) = b := by
    obtain ⟨q, hq⟩ := he
    omega
  rcases indices_cases hi with h | h
  · left
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    calc
      _ = (2:ℕ)^(2*k+i+1) := by rw [← pow_add, pow_succ']
      _ ≤ 2^(b-1-i) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := hJ
  · right
    calc
      _ ≤ (2:ℕ)^(2*k)*2^(b-1-i) := Nat.mul_le_mul_left _ hV
      _ = 2^(2*k+(b-1-i)) := (pow_add 2 _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

end FiveCycle.StairBand
end

/- Upstream section MarginTail. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.TerminalMean FiveCycle.TerminalClip

namespace FiveCycle.MarginTail

open FiveCycle.MassConvolution FiveCycle.FreezeHarmonic

variable {x j n : ℕ} {h : ℝ}

set_option maxHeartbeats 850000 in
theorem raw (w j : ℕ) (hx : 1 ≤ x) :
    (∑ v ∈ Finset.Icc 1 x, ∑ l ∈ rows v (j+1), (l.map (P w)).prod) ≤
      6 * x * (Real.log x + 6*j)^j := by
  let S := ∑ v ∈ Finset.Icc 1 x, ∑ l ∈ rows v (j+1), (l.map (P w)).prod
  have hs : 0 ≤ S := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => TerminalTail.prod_pos _ _
  have he : S = ∑ v ∈ Finset.Icc 1 x, ∑ l ∈ rows v (j+1), TerminalTail.clipped w x l := by
    refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨hp,hu⟩ := Finset.mem_Icc.mp hv
    obtain ⟨hlen,hprod⟩ := (mem hp).mp hl
    have hh := positive hp hl
    cases l with
    | nil => simp at hlen
    | cons q l =>
      have hq := hh q (by simp)
      rw [List.prod_cons] at hprod
      exact (if_pos ((Nat.le_mul_of_pos_left l.prod hq).trans (hprod.le.trans hu))).symm
  have hf : (1:ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
  refine (le_mul_of_one_le_left hs hf).trans ?_
  rw [he]
  exact TerminalTail.restricted w j hx le_rfl

set_option maxHeartbeats 850000 in
theorem slice (w : ℕ) (hx : 1 ≤ x) (hh : 0 < h) (hl : Real.log x ≤ h)
    (hn : 6*(n:ℝ) ≤ h) (hj : j ∈ Finset.Ico 1 n) :
    (∑ v ∈ Finset.Icc 1 x, (∑ l ∈ rows v j, (l.map (P w)).prod) / h^j) ≤
      6 * x * (2:ℝ)^n / h := by
  obtain ⟨hj,hjn⟩ := Finset.mem_Ico.mp hj
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have hk : k ≤ n := by omega
  have hx' := Real.log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ x)
  have hk' : (k:ℝ) ≤ n := Nat.cast_le.mpr hk
  have hu : Real.log x + 6*k ≤ 2*h := by linarith
  rw [← Finset.sum_div]
  refine (div_le_div_of_nonneg_right ((raw w k hx).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu _) (by positivity)))
    (by positivity)).trans ?_
  rw [mul_pow,pow_succ,← mul_assoc,mul_comm (h^k) h,mul_div_mul_right _ _ (by positivity)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) hk) (by positivity)) hh.le

set_option maxHeartbeats 850000 in
theorem bound (w : ℕ) (hx : 1 ≤ x) (hh : 0 < h) (hl : Real.log x ≤ h)
    (hn : 6*(n:ℝ) ≤ h) :
    (∑ v ∈ Finset.Icc 1 x, weight h w n v) ≤ (6 * C n / h) * x := by
  unfold weight
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun j hj => slice w hx hh hl hn hj)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show n-1 ≤ n+1 by omega))
    (by positivity)).trans_eq ?_
  unfold C
  ring

end FiveCycle.MarginTail
end

/- Upstream section MarginPoint. -/
section
open scoped BigOperators Classical
open FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.SlotAxis FiveCycle.MassConvolution

namespace FiveCycle.MarginPoint

set_option maxHeartbeats 650000 in
private theorem rows_bound (w : ℕ) {v j : ℕ} (hv : 0 < v) (hj : 1 ≤ j) :
    (∑ l ∈ rows v j, (l.map (P w)).prod) ≤ (Real.log v)^j := by
  have h0 : 0 < j := hj
  have hlog : 0 ≤ Real.log v := Real.log_nonneg (by exact_mod_cast hv)
  calc
    _ ≤ ∑ l ∈ rows v j, others (P w) 0 l * Real.log v := by
      refine Finset.sum_le_sum fun l hl => ?_
      have hd := SlotDivisors.member hv hl h0
      have hentry : P w (entry 0 l) ≤ Real.log v := by
        unfold P
        split
        · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd))
            (Nat.cast_le.mpr (Nat.le_of_dvd hv (Nat.mem_divisors.mp hd).1))
        · exact hlog
      have hi := h0.trans_eq ((SlotRows.mem hv).mp hl).1.symm
      rw [← SlotAxis.restore (P w) hi]
      exact mul_le_mul_of_nonneg_left hentry (SlotDivisors.pos w 0 l)
    _ = (∑ l ∈ rows v j, others (P w) 0 l) * Real.log v := (Finset.sum_mul ..).symm
    _ ≤ (Real.log v)^(j-1)*Real.log v :=
      mul_le_mul_of_nonneg_right (SlotProduct.sum_other w hv hj h0) hlog
    _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hj]

set_option maxHeartbeats 650000 in
theorem bound {h : ℝ} {v : ℕ} (hh : 0 < h) (hv : 0 < v) (hlog : Real.log v ≤ h)
    (w n : ℕ) : FreezeHarmonic.weight h w n v ≤ (n:ℝ) := by
  have hvlog : 0 ≤ Real.log v := Real.log_nonneg (by exact_mod_cast hv)
  unfold FreezeHarmonic.weight
  calc
    _ ≤ ∑ _j ∈ Finset.Ico 1 n, (1:ℝ) := by
      refine Finset.sum_le_sum fun j hj => (div_le_one (pow_pos hh j)).mpr ?_
      exact (rows_bound w hv (Finset.mem_Ico.mp hj).1).trans (pow_le_pow_left₀ hvlog hlog j)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, mul_one]
      exact Nat.cast_le.mpr (Nat.sub_le n 1)

set_option maxHeartbeats 650000 in
theorem one (h : ℝ) (w n : ℕ) : FreezeHarmonic.weight h w n 1 = 0 := by
  unfold FreezeHarmonic.weight
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' := (Finset.mem_Ico.mp hj).1
  have hsum : (∑ l ∈ rows 1 j, (l.map (P w)).prod) ≤ 0 := by
    simpa only [Nat.cast_one, Real.log_one, zero_pow (Nat.ne_of_gt hj')] using
      rows_bound w (by decide : 0 < (1:ℕ)) hj'
  have h0 : 0 ≤ ∑ l ∈ rows 1 j, (l.map (P w)).prod := by
    refine Finset.sum_nonneg fun l _ => List.prod_nonneg fun x hx => ?_
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
    exact SlotDivisors.nonneg w q
  rw [le_antisymm hsum h0, zero_div]

end FiveCycle.MarginPoint
end

/- Upstream section FreezeSupport. -/
section
open scoped BigOperators Classical
open FiveCycle.SlotRows FiveCycle.MassConvolution

namespace FiveCycle.FreezeSupport

set_option maxHeartbeats 650000 in
private theorem factor_zero {w q a : ℕ} (hq : q.Prime) (hw : q ≤ w) (hd : q ∣ a) :
    P w a = 0 := by
  unfold P
  split
  · next ha =>
      have he := (Nat.dvd_prime_two_le ha.1 hq.two_le).mp hd
      exact False.elim ((not_le_of_gt ha.2) (he ▸ hw))
  · rfl

set_option maxHeartbeats 650000 in
private theorem product_zero {w q : ℕ} (hq : q.Prime) (hw : q ≤ w) (l : List ℕ)
    (hd : q ∣ l.prod) : (l.map (P w)).prod = 0 := by
  induction l with
  | nil =>
    exact False.elim (hq.ne_one (Nat.dvd_one.mp hd))
  | cons a l ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with ha | hl
    · simp only [List.map_cons, List.prod_cons, factor_zero hq hw ha, zero_mul]
    · simp only [List.map_cons, List.prod_cons, ih hl, mul_zero]

set_option maxHeartbeats 650000 in
theorem row {v w j : ℕ} {l : List ℕ} (hv : 0 < v)
    (hd : ¬ Disjoint (MassRough.small w) v.primeFactors) (hl : l ∈ rows v j) :
    (l.map (P w)).prod = 0 := by
  obtain ⟨q, hq, hqv⟩ := Finset.not_disjoint_iff.mp hd
  obtain ⟨hqI, hprime⟩ := Finset.mem_filter.mp hq
  have hwq := (Finset.mem_Icc.mp hqI).2
  have hp := ((SlotRows.mem hv).mp hl).2
  exact product_zero hprime hwq l (hp.symm ▸ Nat.dvd_of_mem_primeFactors hqv)

set_option maxHeartbeats 650000 in
theorem weight {v w : ℕ} (hv : 0 < v)
    (hd : ¬ Disjoint (MassRough.small w) v.primeFactors) (h : ℝ) (n : ℕ) :
    FreezeHarmonic.weight h w n v = 0 := by
  unfold FreezeHarmonic.weight
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Finset.sum_eq_zero (fun l hl => row hv hd hl), zero_div]

set_option maxHeartbeats 650000 in
theorem beta {v w : ℕ} (hv : 0 < v)
    (hd : ¬ Disjoint (MassRough.small w) v.primeFactors) (N p R n : ℕ) (e : ℝ) :
    FreezeFixed.beta N p R w n e v = 0 := by
  rw [FreezeFixed.beta, ShiftTriangle.B]
  apply mul_eq_zero.mpr
  right
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Finset.sum_eq_zero (fun l hl => by rw [row hv hd hl, zero_mul]), mul_zero]

end FiveCycle.FreezeSupport
end

/- Upstream section MarginBeta. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.TerminalMean FiveCycle.TerminalClip

namespace FiveCycle.MarginBeta

open FiveCycle.FreezeBound FiveCycle.FreezeFixed

variable {N v n R y : ℕ}

set_option maxHeartbeats 850000 in
theorem large (_hN : 2 ≤ N) (hv : v ∈ Finset.Icc 1 (2*N)) :
    N < (2*N/v)*v := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hv
  have he := Nat.mod_add_div (2*N) v
  have hr := Nat.mod_lt (2*N) hl
  have hpos : 1 ≤ 2*N/v := (Nat.le_div_iff_mul_le hl).mpr (by simpa using hu)
  have ht := Nat.le_mul_of_pos_right v hpos
  rw [mul_comm (2*N/v)]
  omega

set_option maxHeartbeats 850000 in
theorem point (hN : 2 ≤ N) (hR : 0 < R) (hv : v ∈ Finset.Icc 1 (2*N))
    (p w n : ℕ) (e : ℝ) :
    |beta N p R w n e v| ≤ major N R w n e v := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hv
  have hpos : 1 ≤ 2*N/v := (Nat.le_div_iff_mul_le hl).mpr (by simpa using hu)
  exact (price p w n e hN hR hpos hl (large hN hv) (Nat.div_mul_le_self _ _)).1

set_option maxHeartbeats 850000 in
theorem bounded (hN : 2 ≤ N) (hR : 0 < R) (hv : v ∈ Finset.Icc 1 (2*N))
    (p w n : ℕ) (e : ℝ) :
    |beta N p R w n e v| ≤ n * FreezeSum.C n R e := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hv
  have hp : 0 < H N := Real.log_pos (by exact_mod_cast (show 1 < 2*N by omega))
  exact (point hN hR hv p w n e).trans (mul_le_mul_of_nonneg_right
    (MarginPoint.bound hp hl (Real.log_le_log (by positivity) (Nat.cast_le.mpr hu)) w n)
    (FreezeSum.positive _ _ _))

set_option maxHeartbeats 850000 in
theorem initial (hN : 2 ≤ N) (hR : 0 < R) (hn : 6*(n:ℝ) ≤ H N)
    (hy : 1 ≤ y) (hu : y ≤ 2*N) (p w : ℕ) (e : ℝ) :
    ∑ v ∈ Finset.Icc 1 y, |beta N p R w n e v| ≤
      (6 * budget n R e / H N) * y := by
  have hp : 0 < H N := Real.log_pos (by exact_mod_cast (show 1 < 2*N by omega))
  refine (Finset.sum_le_sum (s := Finset.Icc 1 y) (fun v hv =>
    point hN hR (Finset.Icc_subset_Icc le_rfl hu hv) p w n e)).trans ?_
  unfold major
  rw [← Finset.sum_mul]
  have hl : Real.log y ≤ H N := Real.log_le_log (by positivity) (Nat.cast_le.mpr hu)
  exact (mul_le_mul_of_nonneg_right (MarginTail.bound w hy hp hl hn)
    (FreezeSum.positive _ _ _)).trans_eq (by unfold budget; ring)

end FiveCycle.MarginBeta
end

/- Upstream section StairTriangle. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.TerminalMean FiveCycle.TerminalClip

namespace FiveCycle.StairTriangle

open FiveCycle.SlotReplace FiveCycle.ShiftTriangle FiveCycle.MarginCut FiveCycle.StairPartition FiveCycle.StairError

set_option maxHeartbeats 850000 in
noncomputable def term (G D B : Weight) (u v : ℕ) := G (u*v) * D u * B v

set_option maxHeartbeats 850000 in
noncomputable def stair (N b k Q : ℕ) (F : ℕ → ℕ → ℝ) :=
  (1/(N:ℝ)) * ∑ i ∈ indices b k, rectangles N (2^i) Q F

variable {N b k q : ℕ} {G D B : Weight} {A : ℝ}

set_option maxHeartbeats 850000 in
theorem expand (G D B : Weight) (hN : N = 2^(b-1)) (hk : 2*k+2 ≤ b/2) :
    tri N G (fun u => if u ∈ lost b k then 0 else D u) (fun _ => B) =
      (1/(N:ℝ)) * ∑ i ∈ indices b k,
        ∑ u ∈ Finset.Ioc (2^i) (2^(i+1)), full N (term G D B) u := by
  have he : 2*N = 2^b := by
    rw [hN,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ b)]
  rw [tri,← dyads _ hk,← he,Finset.sdiff_eq_filter,Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun u hu => ?_
  have hp := (Finset.mem_Icc.mp hu).1
  by_cases h : u ∈ lost b k
  · simp [h]
  simp only [if_neg h,if_pos h]
  have hset : Finset.Ioc (N/u) (2*N/u) =
      (Finset.Icc 1 (2*N/u)).filter (fun v => N < u*v) := by
    ext v
    simp only [Finset.mem_filter,Finset.mem_Ioc,Finset.mem_Icc,Nat.div_lt_iff_lt_mul hp,
      mul_comm v u]
    have he' : N < u*v → 1 ≤ v := by
      intro hx
      exact Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt hx)
    exact ⟨fun ⟨h1,h2⟩ => ⟨⟨he' h1,h2⟩,h1⟩,fun ⟨h1,h2⟩ => ⟨h2,h1.2⟩⟩
  rw [full,hset,Finset.sum_filter]
  rfl

set_option maxHeartbeats 850000 in
theorem price (hN : N = 2^(b-1)) (hk : 2*k+2 ≤ b/2) (hq : q ≤ k) (ha : 0 ≤ A)
    (hf : ∀ u v : ℕ, 0 < u → v ∈ Finset.Ioc (N/u) (2*N/u) → |term G D B u v| ≤ A * |D u|)
    (hs : ∀ y : ℕ, 2^k ≤ y → ∑ u ∈ Finset.Icc 1 y, |D u| ≤ 9 * y) :
    |tri N G (fun u => if u ∈ lost b k then 0 else D u) (fun _ => B) -
      stair N b k (2^q) (term G D B)| ≤ 72*A*b/(↑(2^q:ℕ):ℝ) := by
  have hn : 0 < N := by rw [hN]; positivity
  rw [expand G D B hN hk,stair,← mul_sub,abs_mul,abs_of_nonneg
    (by positivity : 0 ≤ 1/(N:ℝ)),← Finset.sum_sub_distrib]
  let L := 72*A*N/(↑(2^q:ℕ):ℝ)
  have he (i : ℕ) (hi : i ∈ indices b k) :
      |(∑ u ∈ Finset.Ioc (2^i) (2^(i+1)), full N (term G D B) u) -
        rectangles N (2^i) (2^q) (term G D B)| ≤ L := by
    obtain ⟨hj,hH,hJ,_,_⟩ := StairBand.bounds hk hi
    have hqi : q ≤ i := hq.trans ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hH)
    rw [pow_succ']
    exact band (hN.trans hj) (by positivity)
      ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hq)).trans hJ)
      (by positivity) (pow_dvd_pow 2 hqi) ha
      (fun u hu v hv => hf u v ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hu).1) hv)
      (hs _ (hH.trans (Nat.le_mul_of_pos_left _ (by decide))))
  refine le_trans (mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum he)) (by positivity)) ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have hl : 0 ≤ L := by unfold L; positivity
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card b k)) hl) (by positivity)).trans_eq ?_
  unfold L
  field_simp

end FiveCycle.StairTriangle
end

/- Upstream section MarginRemove. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.TerminalMean FiveCycle.TerminalClip

namespace FiveCycle.MarginRemove

open FiveCycle.SlotReplace FiveCycle.ShiftTriangle

variable {N : ℕ} {G D B : Weight} {A K : ℝ}

set_option maxHeartbeats 850000 in
theorem estimate (hN : 0 < N) (ha : 0 ≤ A) (hk : 0 ≤ K)
    (hg : ∀ i ∈ Finset.Ioc N (2*N), |G i| ≤ A)
    (hb : ∀ y : ℕ, 1 ≤ y → y ≤ 2*N → ∑ v ∈ Finset.Icc 1 y, |B v| ≤ K*y)
    (D : Weight) (S : Finset ℕ) :
    |tri N G D (fun _ => B) - tri N G (fun u => if u ∈ S then 0 else D u) (fun _ => B)| ≤
      2*A*K * ∑ u ∈ S, |D u| / u := by
  let F (u v : ℕ) := if N < u*v then G (u*v) * D u * B v else 0
  let L := A*K*(↑(2*N:ℕ):ℝ)
  have hl : 0 ≤ L := by unfold L; positivity
  have he : tri N G D (fun _ => B) - tri N G (fun u => if u ∈ S then 0 else D u) (fun _ => B) =
      (1/(N:ℝ)) * ∑ u ∈ (Finset.Icc 1 (2*N)).filter (· ∈ S), ∑ v ∈ Finset.Icc 1 (2*N/u), F u v := by
    rw [tri,tri,← mul_sub,← Finset.sum_sub_distrib,Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : u ∈ S <;> simp [h,F]

  have hrow (u : ℕ) (hu : u ∈ Finset.Icc 1 (2*N)) :
      |∑ v ∈ Finset.Icc 1 (2*N/u), F u v| ≤ L*(|D u| / u) := by
    obtain ⟨hl',hu'⟩ := Finset.mem_Icc.mp hu
    have hy : 1 ≤ 2*N/u := (Nat.le_div_iff_mul_le hl').mpr (by simpa using hu')
    have hq : (↑(2*N/u:ℕ):ℝ) ≤ (↑(2*N:ℕ):ℝ)/u := Nat.cast_div_le
    calc
      _ ≤ ∑ v ∈ Finset.Icc 1 (2*N/u), |F u v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v ∈ Finset.Icc 1 (2*N/u), A * |D u| * |B v| := by
        refine Finset.sum_le_sum fun v hv => ?_
        have h := (Nat.le_div_iff_mul_le hl').mp (Finset.mem_Icc.mp hv).2
        unfold F
        split
        · next h0 =>
          rw [abs_mul,abs_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (hg _ (Finset.mem_Ioc.mpr ⟨h0,(mul_comm _ _).le.trans h⟩))
              (abs_nonneg _)) (abs_nonneg _)
        · rw [abs_zero]; positivity
      _ ≤ A * |D u| * (K * ((↑(2*N:ℕ):ℝ)/u)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left ((hb _ hy (Nat.div_le_self _ _)).trans
          (mul_le_mul_of_nonneg_left hq hk)) (by positivity)
      _ = _ := by unfold L; ring
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/(N:ℝ))]
  have hh := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
    (s := (Finset.Icc 1 (2*N)).filter (· ∈ S)) (fun u hu => hrow u (Finset.mem_filter.mp hu).1))
  rw [← Finset.mul_sum] at hh
  have ht := Finset.sum_le_sum_of_subset_of_nonneg (s := (Finset.Icc 1 (2*N)).filter (· ∈ S))
    (t := S) (f := fun u => |D u| / u) (fun u h => (Finset.mem_filter.mp h).2)
    (fun _ _ _ => by positivity)
  refine (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left ht hl))
    (by positivity : 0 ≤ 1/(N:ℝ))).trans_eq ?_
  unfold L
  push_cast
  field_simp

end FiveCycle.MarginRemove
end

/- Upstream section MarginScales. -/
section
open Filter FiveCycle.BoxDyadic FiveCycle.MassData

namespace FiveCycle.MarginScales

set_option maxHeartbeats 650000 in
private theorem bits_ge {s m : ℕ} (hs : 100 ≤ s) : m ≤ bits s m := by
  have hs0 : 0 < s := by omega
  exact Nat.le_mul_of_pos_left _ (show 0 < 24*s*s by positivity)

set_option maxHeartbeats 650000 in
theorem eventual {s d : ℕ} (hs : 100 ≤ s) (hd : 8 ≤ d) :
    ∀ᶠ m : ℕ in atTop,
      let b := bits s m
      let a := SlotCut.index s m
      let k := b/d
      196 ≤ 2^a ∧ 442*a ≤ k ∧ 2*k+2 ≤ b/2 ∧ 1 ≤ k ∧ b ≤ 2*d*k := by
  filter_upwards [SlotCut.lower hs 196, SlotCut.small hs (442*d), eventually_ge_atTop (2*d)]
    with m hW hsmall hm
  let b := bits s m
  let a := SlotCut.index s m
  let k := b/d
  change 196 ≤ 2^a ∧ 442*a ≤ k ∧ 2*k+2 ≤ b/2 ∧ 1 ≤ k ∧ b ≤ 2*d*k
  have hmb : m ≤ b := bits_ge hs
  have hd0 : 0 < d := by omega
  have hb : d ≤ b := by omega
  have hk : 1 ≤ k :=
    (Nat.le_div_iff_mul_le hd0).mpr (by simpa only [one_mul] using hb)
  have hlo : 442*a ≤ k := (Nat.le_div_iff_mul_le hd0).mpr (calc
    _ = a*(442*d) := by ring
    _ ≤ m := hsmall
    _ ≤ b := hmb)
  have hdiv : k*d ≤ b := Nat.div_mul_le_self _ _
  have hk8 : 8*k ≤ b := calc
    _ = k*8 := by ring
    _ ≤ k*d := Nat.mul_le_mul_left k hd
    _ ≤ b := hdiv
  have hmid : 2*k+2 ≤ b/2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)
  have htop : b < (k+1)*d := (Nat.div_lt_iff_lt_mul hd0).mp (Nat.lt_succ_self k)
  refine ⟨hW, hlo, hmid, hk, ?_⟩
  calc
    _ ≤ (k+1)*d := htop.le
    _ ≤ (2*k)*d := Nat.mul_le_mul_right d (by omega)
    _ = _ := by ring

set_option maxHeartbeats 650000 in
theorem decay {s : ℕ} (hs : 100 ≤ s) (A : ℝ) (hA : 0 ≤ A) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop,
      A * (↑(SlotCut.index s m+1:ℕ):ℝ)^2 ≤ δ * Real.log (↑(2*N s m:ℕ):ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let L : ℕ := max 1 ⌈4*A/(δ*Real.log 2)⌉₊
  filter_upwards [eventually_ge_atTop (max 1 (L^4))] with m hm
  obtain ⟨hm1, hmL⟩ := max_le_iff.mp hm
  let a := SlotCut.index s m
  have hmb : m ≤ bits s m := bits_ge hs
  have hLa : L ≤ a := (SlotCut.root s m L).mpr (hmL.trans hmb)
  have ha1 : 1 ≤ a := (le_max_left _ _).trans hLa
  have hab : a^4 ≤ bits s m := (SlotCut.root s m a).mp le_rfl
  have hac : (4*A/(δ*Real.log 2)) ≤ (a:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hLa))
  have hlarge : 4*A ≤ (δ*Real.log 2)*(a:ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ (mul_pos hd hlog2)).mp hac
  have hbitsPos := hm1.trans hmb
  have hN : 2*N s m = 2^(bits s m) := by
    rw [N, mul_comm, ← pow_succ, Nat.sub_add_cancel hbitsPos]
  have hLogN : Real.log (↑(2*N s m:ℕ):ℝ) = (bits s m:ℝ)*Real.log 2 := by
    rw [hN, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have ha1' : (1:ℝ) ≤ a := by exact_mod_cast ha1
  have ha2 : (a:ℝ) ≤ (a:ℝ)^2 := by
    rw [pow_two]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ha1' (Nat.cast_nonneg a)
  have hstep : (↑(a+1:ℕ):ℝ)^2 ≤ 4*(a:ℝ)^2 := calc
    _ ≤ (2*(a:ℝ))^2 := by
      apply pow_le_pow_left₀ (by positivity)
      rw [Nat.cast_add, Nat.cast_one]
      linarith only [ha1']
    _ = _ := by ring
  change A * (↑(a+1:ℕ):ℝ)^2 ≤ _
  calc
    _ ≤ A * (4*(a:ℝ)^2) := mul_le_mul_of_nonneg_left hstep hA
    _ = (4*A)*(a:ℝ)^2 := by ring
    _ ≤ ((δ*Real.log 2)*(a:ℝ))*(a:ℝ)^2 :=
      mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ ≤ ((δ*Real.log 2)*(a:ℝ)^2)*(a:ℝ)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha2 (mul_nonneg hd.le hlog2.le))
        (by positivity)
    _ = (δ*Real.log 2)*(a:ℝ)^4 := by ring
    _ ≤ (δ*Real.log 2)*(bits s m:ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hab) (mul_nonneg hd.le hlog2.le)
    _ = _ := by rw [hLogN]; ring

end FiveCycle.MarginScales
end

/- Upstream section MarginPrice. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.TerminalMean FiveCycle.TerminalClip

namespace FiveCycle.MarginPrice

open FiveCycle.BoxDyadic FiveCycle.SlotCut FiveCycle.FreezeBound FiveCycle.MassData FiveCycle.MarginCut

variable {s : ℕ}

set_option maxHeartbeats 850000 in
theorem height (hs : 100 ≤ s) : ∀ᶠ m : ℕ in atTop,
    H (N s m) = (bits s m:ℝ) * Real.log 2 := by
  filter_upwards [eventually_ge_atTop (step 0 1 * 18)] with m hm
  have he := (MassData.bounds hs (by decide : 1 ≤ 1) (le_refl 18) hm).equal
  rw [H,← he,X,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]

set_option maxHeartbeats 850000 in
theorem small (hs : 100 ≤ s) (A : ℝ) (ha : 0 ≤ A) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ d : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      A * fee (index s m) (bits s m/d) ≤ δ * H (N s m) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < δ/2 * Real.log 2 := by positivity
  obtain ⟨d₀,hd₀⟩ := exists_nat_gt (A*72/(δ/2 * Real.log 2))
  filter_upwards [eventually_ge_atTop d₀] with d hd'
  have hD : A*72 ≤ d * (δ/2 * Real.log 2) :=
    (div_le_iff₀ hc).mp (hd₀.le.trans (Nat.cast_le.mpr hd'))
  filter_upwards [MarginScales.decay hs (A*200018) (by positivity) (δ/2)
    (by positivity),height hs] with m he ht
  have hb : (↑(bits s m/d:ℕ):ℝ) * d ≤ (bits s m:ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (bits s m) d
  have h1 := mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α := ℝ) (bits s m/d))
  have h2 := mul_le_mul_of_nonneg_right hb hc.le
  have h3 : A*72*↑(bits s m/d:ℕ) ≤ δ/2*H (N s m) := by
    rw [ht]
    linarith only [h1,h2]
  change A * 200018 * (↑(index s m+1:ℕ):ℝ)^2 ≤ δ/2 * H (N s m) at he
  rw [Nat.cast_add,Nat.cast_one] at he
  unfold fee
  have hp := mul_nonneg ha (Nat.cast_nonneg (α := ℝ) (index s m))
  have hq := mul_nonneg ha (sq_nonneg (index s m:ℝ))
  linarith only [h3,he,hp,hq]

end FiveCycle.MarginPrice
end

/- Upstream section FreezeTriangle. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.TerminalMean FiveCycle.TerminalClip

namespace FiveCycle.FreezeTriangle

open FiveCycle.SlotReplace FiveCycle.ShiftTriangle

variable {N : ℕ} {G D M : Weight} {b f : ℕ → Weight} {A B C ε : ℝ}

set_option maxHeartbeats 850000 in
theorem difference (hN : 0 < N) (ha : 0 ≤ A) (hc : 0 ≤ C) (he : 0 ≤ ε)
    (hg : ∀ i ∈ Finset.Ioc N (2*N), |G i| ≤ A)
    (hd : ∀ y : ℕ, ∑ u ∈ Finset.Icc 1 y, |D u| ≤ C * y)
    (hm : ∀ v ∈ Finset.Icc 1 (2*N), 0 ≤ M v)
    (hb : ∑ v ∈ Finset.Icc 1 (2*N), M v / v ≤ B)
    (hp : ∀ u v : ℕ, 0 < u → 0 < v → N < u*v → u*v ≤ 2*N →
      |b u v - f u v| ≤ M v * ε) :
    |tri N G D b - tri N G D f| ≤ 2*A*C*ε*B := by
  let F (u v : ℕ) := if N < u*v then G (u*v) * D u * (b u v - f u v) else 0
  have hsub : tri N G D b - tri N G D f =
      (1/(N:ℝ)) * ∑ v ∈ Finset.Icc 1 (2*N), ∑ u ∈ Finset.Icc 1 (2*N/v), F u v := by
    rw [tri,tri,← mul_sub,← TerminalRows.flip (2*N) F,← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold F
    split <;> simp only [mul_sub,sub_zero]
  let L := A*ε*C*(↑(2*N:ℕ):ℝ)
  have hL : 0 ≤ L := by unfold L; positivity

  have hrow (v : ℕ) (hv : v ∈ Finset.Icc 1 (2*N)) :
      |∑ u ∈ Finset.Icc 1 (2*N/v), F u v| ≤ L*(M v / v) := by
    have hv' := (Finset.mem_Icc.mp hv).1
    have hm' := hm v hv
    have hq : (↑(2*N/v:ℕ):ℝ) ≤ (↑(2*N:ℕ):ℝ)/v := by
      exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self (2*N) v)
    calc
      _ ≤ ∑ u ∈ Finset.Icc 1 (2*N/v), |F u v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ Finset.Icc 1 (2*N/v), A * (M v * ε) * |D u| := by
        refine Finset.sum_le_sum fun u hu => ?_
        obtain ⟨hu',hx⟩ := Finset.mem_Icc.mp hu
        have h := (Nat.le_div_iff_mul_le hv').mp hx
        unfold F
        split
        · next h0 =>
          rw [abs_mul,abs_mul,mul_right_comm A]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (hg _ (Finset.mem_Ioc.mpr ⟨h0,h⟩))
            (abs_nonneg _)) (hp u v hu' hv' h0 h) (abs_nonneg _) (by positivity)
        · rw [abs_zero]; positivity
      _ ≤ A * (M v * ε) * (C * ((↑(2*N:ℕ):ℝ)/v)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left ((hd _).trans (mul_le_mul_of_nonneg_left hq hc))
          (by positivity)
      _ = _ := by unfold L; ring
  rw [hsub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/(N:ℝ))]
  have hh := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hrow)
  rw [← Finset.mul_sum] at hh
  refine (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left hb hL))
    (by positivity : 0 ≤ 1/(N:ℝ))).trans_eq ?_
  unfold L
  push_cast
  field_simp

end FiveCycle.FreezeTriangle
end

/- Upstream section FreezeDecay. -/
section
open Filter FiveCycle.BoxDyadic FiveCycle.MassData

namespace FiveCycle.FreezeDecay

set_option maxHeartbeats 650000 in
theorem decay {s : ℕ} (hs : 100 ≤ s) (A : ℝ) (hA : 0 ≤ A) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop,
      A * (6 + SlotPrice.C (SlotCut.W s m)) /
        Real.log (↑(2*N s m:ℕ):ℝ) ≤ δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let L : ℕ := ⌈384*A/δ⌉₊
  let M : ℕ := ⌈20*A/(δ*Real.log 2)⌉₊
  have hL : 384*A ≤ δ*(L:ℝ) := by
    simpa only [L, mul_comm] using (div_le_iff₀ hd).mp (Nat.le_ceil (384*A/δ))
  filter_upwards [SlotCut.lower hs 2, SlotCut.small hs L, eventually_ge_atTop (max 1 M)]
    with m hw hidx hm
  obtain ⟨hm1, hmM⟩ := max_le_iff.mp hm
  have hMC : 20*A ≤ (m:ℝ)*(δ*Real.log 2) :=
    (div_le_iff₀ (mul_pos hd hlog2)).mp
      ((Nat.le_ceil (20*A/(δ*Real.log 2))).trans (Nat.cast_le.mpr hmM))
  have hs0 : 0 < s := by omega
  have hbits : m ≤ bits s m := Nat.le_mul_of_pos_left _ (show 0 < 24*s*s by positivity)
  have hbitsPos : 1 ≤ bits s m := hm1.trans hbits
  have hN : 2*N s m = 2^(bits s m) := by
    rw [N, mul_comm, ← pow_succ, Nat.sub_add_cancel hbitsPos]
  have hLogN : Real.log (↑(2*N s m:ℕ):ℝ) = (bits s m:ℝ)*Real.log 2 := by
    rw [hN, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hden : 0 < Real.log (↑(2*N s m:ℕ):ℝ) := by
    rw [hLogN]
    exact mul_pos (Nat.cast_pos.mpr hbitsPos) hlog2
  have hCW : SlotPrice.C (SlotCut.W s m) ≤ 4*(1 + 48*((SlotCut.index s m:ℝ)*Real.log 2)) := by
    have hu := (SlotEuler.upper (w := SlotCut.W s m) hw).2
    rw [SlotCut.W, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hu
    exact hu
  have hidx' : (SlotCut.index s m:ℝ)*(L:ℝ) ≤ (m:ℝ) := by exact_mod_cast hidx
  have hscaled : 384*A*(SlotCut.index s m:ℝ) ≤ δ*(m:ℝ) := calc
    _ ≤ (δ*(L:ℝ))*(SlotCut.index s m:ℝ) :=
      mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg _)
    _ = δ*((SlotCut.index s m:ℝ)*(L:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hidx' hd.le
  apply (div_le_iff₀ hden).mpr
  rw [hLogN]
  have hden' : (m:ℝ)*Real.log 2 ≤ (bits s m:ℝ)*Real.log 2 :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hbits) hlog2.le
  nlinarith only [mul_le_mul_of_nonneg_left hCW hA, hMC,
    mul_le_mul_of_nonneg_right hscaled hlog2.le, mul_le_mul_of_nonneg_left hden' hd.le]

end FiveCycle.FreezeDecay
end

/- Upstream section TerminalMoment. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.TerminalMean FiveCycle.TerminalClip

namespace FiveCycle.TerminalMoment

open FiveCycle.TerminalTheta

variable {N n i j w : ℕ} {δ : ℝ}

set_option maxHeartbeats 850000 in
theorem mass (j : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ w : ℕ, μ N w (j+1) (fun _ _ => 1) ≤ 24 := by
  filter_upwards [TerminalLimit.uniform j zero_lt_one,eventually_ge_atTop 2] with N h hn
  intro w
  have hh := h w (2*N) (by omega) le_rfl (by rw [one_mul])
  rw [one_pow,mul_one] at hh
  refine le_trans (TerminalMean.mono hn ?_) hh
  intro m hm l hl
  obtain ⟨hl',hu⟩ := Finset.mem_Ioc.mp hm
  obtain ⟨he,hp⟩ := (mem (by omega : 0 < m)).mp hl
  cases l with
  | nil => simp at he
  | cons q l =>
    rw [List.prod_cons] at hp
    have hq := Nat.pos_of_mul_pos_right (show 0 < q*l.prod by omega)
    rw [test,if_pos (show (q::l).tail.prod ≤ 2*N from
      (Nat.le_mul_of_pos_left _ hq).trans (hp.le.trans hu))]

set_option maxHeartbeats 850000 in
theorem tail (j : ℕ) (hu : δ < 1) :
    ∀ᶠ N : ℕ in atTop, ∀ w i : ℕ, i < j+1 →
      μ N w (j+1) (event δ i) ≤ 24*(1-δ)^j := by
  filter_upwards [TerminalLimit.uniform j (sub_pos.mpr hu),eventually_ge_atTop 2] with N h hn
  intro w i hi
  obtain ⟨y,hy,hx,he,ha⟩ := major hn hu j
  have hz : 0 < j+1 := by omega
  have ht := TerminalMean.swap (N := N) (w := w) hi hz (event δ 0)
  refine le_trans (le_of_eq ?_) ((TerminalMean.mono hn ha).trans (h w y hy hx he))
  refine Eq.trans ?_ ht
  refine TerminalMean.congr fun m hm l hl => ?_
  have hp := ((mem ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hm).1)).mp hl).1
  unfold event θ
  rw [TerminalSwap.entry (hi.trans_eq hp.symm) (hz.trans_eq hp.symm) (hz.trans_eq hp.symm),
    Equiv.swap_apply_right]

set_option maxHeartbeats 850000 in
noncomputable def energy (n : ℕ) : Func := fun m l => ∑ i ∈ Finset.range n, θ i m l ^ 2

set_option maxHeartbeats 850000 in
theorem second (j : ℕ) (hd : 0 < δ) (hu : δ < 1) :
    ∀ᶠ N : ℕ in atTop, ∀ w : ℕ, μ N w (j+1) (energy (j+1)) ≤
      24*δ + (↑(j+1:ℕ):ℝ)*(24*(1-δ)^j) := by
  filter_upwards [mass j,tail j hu,eventually_ge_atTop 2] with N h ht hn
  intro w
  have he : μ N w (j+1) (energy (j+1)) ≤ μ N w (j+1)
      (fun m l => δ * 1 + ∑ i ∈ Finset.range (j+1), event δ i m l) := by
    refine TerminalMean.mono hn fun m hm l hl => ?_
    have hp : 1 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
    rw [← total hp hl,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨hl',hu'⟩ := TerminalTheta.range hp hl (Finset.mem_range.mp hi)
    by_cases h : δ ≤ θ i m l
    · rw [event,if_pos h]
      nlinarith only [mul_nonneg hd.le hl',mul_le_mul_of_nonneg_right hu' hl',hu']
    rw [event,if_neg h,add_zero,sq]
    exact mul_le_mul_of_nonneg_right (le_of_not_ge h) hl'
  rw [TerminalMean.add,TerminalMean.mul,TerminalMean.sum] at he
  refine he.trans (add_le_add (by simpa only [mul_comm δ] using mul_le_mul_of_nonneg_left (h w) hd.le) ?_)
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.range (j+1)) (fun i hi => ht w i (Finset.mem_range.mp hi))

end FiveCycle.TerminalMoment
end

/- Upstream section TerminalCovariance. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.TerminalMean FiveCycle.TerminalClip

namespace FiveCycle.TerminalCovariance

open FiveCycle.TerminalTheta

set_option maxHeartbeats 850000 in
noncomputable def x (n i : ℕ) : Func := fun m l => θ i m l - 1/n
set_option maxHeartbeats 850000 in
noncomputable def cross (n i j : ℕ) : Func := fun m l => x n i m l * x n j m l

variable {N n i j k w m : ℕ} {l : List ℕ}

set_option maxHeartbeats 850000 in
theorem centered (hm : 1 < m) (hn : 0 < n) (hl : l ∈ rows m n) :
    ∑ i ∈ Finset.range n, x n i m l = 0 := by
  unfold x
  rw [Finset.sum_sub_distrib,total hm hl,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    mul_one_div,div_self (by positivity),sub_self]

set_option maxHeartbeats 850000 in
theorem equal (N w : ℕ) (hi : i < n) (hj : j < n) (hk : k < n)
    (hij : i ≠ j) (hik : i ≠ k) :
    μ N w n (cross n i j) = μ N w n (cross n i k) := by
  rw [← TerminalMean.swap hj hk (cross n i j)]
  refine TerminalMean.congr fun m hm l hl => ?_
  have hp := ((mem ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hm).1)).mp hl).1
  unfold cross x θ
  have hh {v : ℕ} (hv : v < l.length) := TerminalSwap.entry (hj.trans_eq hp.symm) (hk.trans_eq hp.symm) hv
  rw [hh (hi.trans_eq hp.symm),hh (hj.trans_eq hp.symm),Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hij hik]

set_option maxHeartbeats 850000 in
theorem negative (w : ℕ) (hN : 2 ≤ N) (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    μ N w n (cross n i j) ≤ 0 := by
  have hz : μ N w n (fun _ _ => 0) = 0 := by
    simp [μ,SlotTelescoping.T,SlotReplace.pureSum]
  have hs : ∑ k ∈ Finset.range n, μ N w n (cross n i k) = 0 := by
    rw [← TerminalMean.sum]
    refine Eq.trans (TerminalMean.congr ?_) hz
    intro m hm l hl
    have hh := (Finset.mem_Ioc.mp hm).1
    unfold cross
    rw [← Finset.mul_sum,centered (by omega : 1 < m) (by omega : 0 < n) hl,mul_zero]
  by_contra! h
  have hp : 0 < ∑ k ∈ Finset.range n, μ N w n (cross n i k) := by
    refine Finset.sum_pos' ?_ ⟨j,Finset.mem_range.mpr hj,h⟩
    intro k hk
    by_cases he : i = k
    · subst k
      exact hz.symm.le.trans (TerminalMean.mono hN (fun _ _ _ _ => mul_self_nonneg _))
    exact h.le.trans_eq (equal N w hi hj (Finset.mem_range.mp hk) hij he)
  exact (ne_of_gt hp) hs

end FiveCycle.TerminalCovariance
end

/- Upstream section TerminalVariance. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.TerminalMean FiveCycle.TerminalClip

namespace FiveCycle.TerminalVariance

open FiveCycle.TerminalTheta FiveCycle.TerminalCovariance FiveCycle.TerminalMoment

variable {N n k w m : ℕ} {l : List ℕ}

set_option maxHeartbeats 850000 in
theorem diagonal (hm : 1 < m) (hn : 0 < n) (hl : l ∈ rows m n) :
    ∑ i ∈ Finset.range n, cross n i i m l ≤ energy n m l := by
  have he (i : ℕ) : cross n i i m l =
      θ i m l ^ 2 - (2/n)*x n i m l - (1/(n:ℝ))^2 := by
    unfold cross x
    ring
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,centered hm hn hl,
    mul_zero,sub_zero,energy]
  exact sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)

set_option maxHeartbeats 850000 in
noncomputable def dev (n k : ℕ) : Func := fun m l => ∑ i ∈ Finset.range k, x n i m l

set_option maxHeartbeats 850000 in
theorem partial_bound (w : ℕ) (hN : 2 ≤ N) (hn : 0 < n) (hk : k ≤ n) :
    μ N w n (fun m l => dev n k m l ^ 2) ≤ μ N w n (energy n) := by
  have hdiag : μ N w n (fun m l => ∑ i ∈ Finset.range k, cross n i i m l) ≤
      μ N w n (energy n) := by
    refine TerminalMean.mono hN fun m hm l hl => ?_
    have := (Finset.mem_Ioc.mp hm).1
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
      (fun i _ _ => mul_self_nonneg _)).trans (diagonal (by omega) hn hl)
  refine le_trans ?_ hdiag
  have he (m : ℕ) (l : List ℕ) :
      dev n k m l ^ 2 = ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, cross n i j m l := by
    simp only [dev,sq,Finset.sum_mul,Finset.mul_sum,cross]
    exact Finset.sum_comm
  simp only [he,TerminalMean.sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := (Finset.mem_range.mp hi).trans_le hk
  calc
    _ ≤ ∑ j ∈ Finset.range k, if i = j then μ N w n (cross n i i) else 0 := by
      refine Finset.sum_le_sum fun j hj => ?_
      split
      · next h => subst j; exact le_rfl
      · next h => exact negative w hN hi' ((Finset.mem_range.mp hj).trans_le hk) h
    _ = _ := by simp [hi]

end FiveCycle.TerminalVariance
end

/- Upstream section TerminalDistance. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.TerminalMean FiveCycle.TerminalClip

namespace FiveCycle.TerminalDistance

open FiveCycle.TerminalTheta FiveCycle.TerminalCovariance FiveCycle.TerminalMoment
open FiveCycle.TerminalVariance FiveCycle.TerminalPrefix

set_option maxHeartbeats 850000 in
def base (n : ℕ) := List.replicate n 2
set_option maxHeartbeats 850000 in
noncomputable def dist (n : ℕ) : Func := fun m l => D m (2^n) n l (base n)

variable {n k i N : ℕ} {ε : ℝ}

set_option maxHeartbeats 850000 in
theorem valid (n : ℕ) : base n ∈ rows (2^n) n := by
  rw [mem (by positivity : 0 < (2:ℕ)^n)]
  simp [base,List.prod_replicate]

set_option maxHeartbeats 850000 in
theorem reference (hi : i < n) :
    θ i (2^n) (base n) = 1/n := by
  have he : entry i (base n) = 2 := by
    simp [entry,base,hi]
  rw [θ,he,Nat.cast_pow,Real.log_pow]
  have h : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hz : 0 < Real.log (↑(2:ℕ):ℝ) := Real.log_pos (by norm_num)
  field_simp

set_option maxHeartbeats 850000 in
private theorem abs_est (y : ℝ) (h : 0 < ε) : |y| ≤ ε*1 + (1/ε)*y^2 := by
  rw [mul_one,one_div,inv_mul_eq_div,← sub_le_iff_le_add',le_div_iff₀ h]
  nlinarith only [sq_nonneg (|y|-ε),sq_abs y,mul_nonneg (abs_nonneg y) h.le]

set_option maxHeartbeats 850000 in
theorem estimate (w : ℕ) (hN : 2 ≤ N) (hn : 0 < n) (h : 0 < ε) :
    μ N w n (dist n) ≤ (↑(n-1:ℕ):ℝ) *
      (ε*μ N w n (fun _ _ => 1) + (1/ε)*μ N w n (energy n)) := by
  rw [show (↑(n-1:ℕ):ℝ) *
      (ε*μ N w n (fun _ _ => 1) + (1/ε)*μ N w n (energy n)) =
      ∑ _ ∈ Finset.range (n-1), (ε*μ N w n (fun _ _ => 1) + (1/ε)*μ N w n (energy n)) by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]]
  unfold dist D
  rw [TerminalMean.sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' : k+1 ≤ n := by have := Finset.mem_range.mp hk; omega
  have he : μ N w n (fun m l => |TerminalPrefix.prefixValue m l (k+1) -
      TerminalPrefix.prefixValue (2^n) (base n) (k+1)|) ≤
      μ N w n (fun m l => ε*1 + (1/ε)*dev n (k+1) m l ^ 2) := by
    refine TerminalMean.mono hN fun m _ l _ => ?_
    have ht : TerminalPrefix.prefixValue m l (k+1) -
        TerminalPrefix.prefixValue (2^n) (base n) (k+1) = dev n (k+1) m l := by
      rw [TerminalPrefix.prefixValue,TerminalPrefix.prefixValue,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      change θ i m l - θ i (2^n) (base n) = θ i m l - 1/n
      rw [reference ((Finset.mem_range.mp hi).trans_le hk')]
    rw [ht]
    exact abs_est _ h
  rw [TerminalMean.add,TerminalMean.mul,TerminalMean.mul] at he
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (partial_bound w hN hn hk') (by positivity)))

end FiveCycle.TerminalDistance
end

/- Upstream section TerminalConcentration. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.TerminalMean FiveCycle.TerminalClip

namespace FiveCycle.TerminalConcentration

open FiveCycle.TerminalMoment FiveCycle.TerminalDistance
variable {B : ℝ}

set_option maxHeartbeats 850000 in
theorem small (hB : 0 < B) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ w : ℕ, μ N w (j+1) (energy (j+1)) ≤ B := by
  let δ := min (B/48) (1/2)
  have hd : 0 < δ := by unfold δ; positivity
  have hu : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hl := sub_nonneg.mpr hu.le
  have hr : 1-δ < 1 := by linarith
  have ht := ((tendsto_self_mul_const_pow_of_lt_one hl hr).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one hl hr)).const_mul 24
  rw [zero_add,mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hB))] with j hj
  filter_upwards [second j hd hu] with N hn
  intro w
  have hh : 24 * ((j:ℝ)*(1-δ)^j + (1-δ)^j) < B/2 := hj
  have hd' : δ ≤ B/48 := min_le_left _ _
  refine (hn w).trans ?_
  push_cast
  linarith only [hh,hd']

set_option maxHeartbeats 850000 in
theorem uniform (hB : 0 < B) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ w : ℕ,
      μ N w (j+1) (TerminalDistance.dist (j+1)) ≤ j*B := by
  let ε := B/48
  have he : 0 < ε := by unfold ε; positivity
  filter_upwards [small (show 0 < ε*(B/2) by positivity)] with j hj
  filter_upwards [mass j,hj,eventually_ge_atTop 2] with N hn hs hN
  intro w
  have hh := estimate w hN (show 0 < j+1 by omega) he
  rw [Nat.add_sub_cancel] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine (add_le_add (mul_le_mul_of_nonneg_left (hn w) he.le)
    (mul_le_mul_of_nonneg_left (hs w) (show 0 ≤ 1/ε by positivity))).trans ?_
  rw [← mul_assoc (1/ε),div_mul_cancel₀ _ he.ne',one_mul]
  unfold ε
  linarith

end FiveCycle.TerminalConcentration
end

/- Upstream section TerminalConstant. -/
section
open scoped BigOperators Classical
open FiveCycle.SlotJoin FiveCycle.SlotTelescoping

namespace FiveCycle.TerminalConstant

set_option maxHeartbeats 650000 in
theorem translate (e : ℝ) (g : ℕ → SlotReplace.Test) (j : ℕ) (l : List ℕ) :
    level e g (j+1) l = level 0 g (j+1) l - e := by
  induction j generalizing l with
  | zero => simp [level]
  | succ j ih =>
    change avg (j+1) (level e g (j+1)) l + g (j+2) l =
      avg (j+1) (level 0 g (j+1)) l + g (j+2) l - e
    unfold avg
    simp only [ih, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_range]
    rw [sub_div, mul_div_cancel_left₀ _ (by positivity)]
    ring

end FiveCycle.TerminalConstant
end

/- Upstream section TerminalChoice. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.TerminalMean FiveCycle.TerminalClip

namespace FiveCycle.TerminalChoice

open FiveCycle.SlotTelescoping FiveCycle.SlotValue FiveCycle.TerminalDistance FiveCycle.TerminalLevel

set_option maxHeartbeats 850000 in
noncomputable def offset (p R n : ℕ) :=
  level 0 (tests p R (2^n)) n (base n)

set_option maxHeartbeats 850000 in
noncomputable def cost (p R n : ℕ) (e : ℝ) : Func :=
  fun i l => |level e (tests p R i) n l|

variable {N j R : ℕ} {B : ℝ}

set_option maxHeartbeats 850000 in
theorem bound (p w : ℕ) (hN : 2 ≤ N) (hR : 0 < R) (j : ℕ) :
    μ N w (j+1) (cost p R (j+1) (offset p R (j+1))) ≤
      (L R R / j) * μ N w (j+1) (TerminalDistance.dist (j+1)) := by
  rw [← TerminalMean.mul]
  refine TerminalMean.mono hN fun m hm l hl => ?_
  have h : 1 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
  have ht : 1 < (2:ℕ)^(j+1) := one_lt_pow₀ (by decide) (by omega)
  rw [cost,TerminalConstant.translate,offset,div_mul_eq_mul_div]
  exact TerminalLevel.uniform p 0 hR h ht hl (valid _)

set_option maxHeartbeats 850000 in
theorem choose (p : ℕ) (hR : 0 < R) (hB : 0 < B) :
    ∃ n : ℕ, ∃ e : ℝ, R ≤ n ∧ ∀ᶠ N : ℕ in atTop, ∀ w : ℕ, μ N w n (cost p R n e) ≤ B := by
  have hc := TerminalLevel.nonneg R R
  let δ := B / (L R R + 1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨j,hj,h⟩ := ((eventually_ge_atTop R).and (TerminalConcentration.uniform hd)).exists
  refine ⟨j+1,offset p R (j+1),by omega,?_⟩
  filter_upwards [h,eventually_ge_atTop 2] with N hn hN
  intro w
  have hp : 0 < j := by omega
  refine (bound p w hN hR j).trans ?_
  refine (mul_le_mul_of_nonneg_left (hn w) (show 0 ≤ L R R / j by positivity)).trans ?_
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  exact (mul_le_mul_of_nonneg_right (by linarith : L R R ≤ L R R + 1) hd.le).trans_eq
    (mul_div_cancel₀ _ (by positivity))

end FiveCycle.TerminalChoice
end

/- Upstream section TerminalPair. -/
section
open scoped BigOperators Classical
open FiveCycle.MassBox FiveCycle.MassConvolution FiveCycle.SlotTelescoping FiveCycle.TerminalMean

namespace FiveCycle.TerminalPair

set_option maxHeartbeats 650000 in
theorem bound {N : ℕ} (hN : 2 ≤ N) (w n : ℕ) (f : Func) (g : ℕ → ℝ)
    {A : ℝ} (_hA : 0 ≤ A) (hg : ∀ i ∈ Finset.Ioc N (2*N), |g i| ≤ A) :
    scale N * (∑ i ∈ Finset.Ioc N (2*N), T (P w) i n (f i) * g i) ≤
      A * μ N w n (fun i l => |f i l|) := by
  calc
    _ = μ N w n (fun i l => f i l * g i) := by
      unfold μ
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold T SlotReplace.pureSum
      have hs : (∑ l ∈ SlotRows.rows i n, (l.map (P w)).prod * (f i l * g i)) =
          (∑ l ∈ SlotRows.rows i n, (l.map (P w)).prod * f i l) * g i := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hs]
      ring
    _ ≤ μ N w n (fun i l => A * |f i l|) := by
      refine TerminalMean.mono hN fun i hi l _ => ?_
      calc
        f i l * g i ≤ |f i l * g i| := le_abs_self _
        _ = |f i l| * |g i| := abs_mul _ _
        _ ≤ |f i l| * A := mul_le_mul_of_nonneg_left (hg i hi) (abs_nonneg _)
        _ = _ := mul_comm _ _
    _ = _ := TerminalMean.mul N w n A (fun i l => |f i l|)

end FiveCycle.TerminalPair
end

/- Upstream section SlotGrid. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.MassRamp FiveCycle.MassData FiveCycle.SlotSum

namespace FiveCycle.SlotGrid

variable {s r p n : ℕ}

set_option maxHeartbeats 850000 in
theorem eventual (hs : 100 ≤ s) (c : MassFee.Choice (K s) r p)
    (hn : denom s r p ≤ n) :
    ∀ᶠ m : ℕ in atTop, ∀ w : ℕ, w ≤ 2^(m/step r p) → Grid s r p m n w := by
  let d := step r p
  have hp := c.pos
  have hd : 0 < d := by unfold d step; positivity
  have hk : 1 ≤ K s := by unfold K; exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  have he : 2 ≤ denom s r p := by
    have hh : 4 ≤ 4*K s*d :=
      (Nat.le_mul_of_pos_right _ hk).trans (Nat.le_mul_of_pos_right _ hd)
    exact le_trans (by decide) hh
  filter_upwards [MassReady.ready hs c,eventually_ge_atTop ((4*p+3)*d)] with m h hm
  intro w hw
  let u := m/d
  have hu : 4*p+3 ≤ u := (Nat.le_div_iff_mul_le hd).mpr hm
  have hu' : 1 ≤ u := by omega
  have hb : 2^u ≤ lo p u :=
    Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ hp)
  refine ⟨by omega,he.trans hn,2^u,one_lt_pow₀ (by decide) (by omega),hw,?_,?_⟩
  · rw [← h.dyad,BoxDyadic.X,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have hh : m < d*(u+1) := by
      rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self u)
    have hn' : 4*K s*d ≤ n := hn
    have hu'' : u+1 ≤ 4*u := by omega
    change K s*m ≤ u*n
    calc
      _ ≤ K s*(d*(4*u)) := Nat.mul_le_mul_left _ (hh.le.trans (Nat.mul_le_mul_left _ hu''))
      _ = u*(4*K s*d) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hn'
  · intro i hi q hq hq'
    exact (MassRamp.both hs hp hu rfl hi h.dyad).1 q hq (hq'.trans hb)

end FiveCycle.SlotGrid
end

/- Upstream section SlotTail. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.MassBox FiveCycle.MassRough FiveCycle.MassData FiveCycle.MassClass FiveCycle.SlotPrice FiveCycle.SlotSum

namespace FiveCycle.SlotTail

open FiveCycle.SlotCut FiveCycle.MassRamp
variable {s r p n : ℕ}

set_option maxHeartbeats 850000 in
def Terminal (s r p n : ℕ) (e : ℝ) (m : ℕ) :=
  centerSum s m (lastTerm p (denom s r p) (W s m) n e) ≤ center s m/64

set_option maxHeartbeats 850000 in
def Exchange (s r p n : ℕ) (e : ℝ) (m : ℕ) :=
  centerSum s m (shift p (denom s r p) (W s m) n e (C (W s m))) ≤ center s m/64

set_option maxHeartbeats 850000 in
theorem eventual (hs : 100 ≤ s) (c : MassFee.Choice (K s) r p)
    (hn : denom s r p ≤ n) (e : ℝ) :
    ∀ᶠ m : ℕ in atTop, Terminal s r p n e m → Exchange s r p n e m →
      MassTarget.Correlation s r p m := by
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  obtain ⟨L,A,hA⟩ := SlotSingle.eventual hs e
  obtain ⟨B,hB⟩ := SlotPrice.eventual p n e hs hr
  filter_upwards [SlotGrid.eventual hs c hn,hA,hB,SlotCut.lower hs A,
    SlotCut.lower hs B,SlotCut.small hs L,SlotCut.small hs (step r p)]
    with m hg ha hb ha' hb' hL ht
  have hh : W s m ≤ 2^(m/step r p) :=
    Nat.pow_le_pow_right (by decide) ((Nat.le_div_iff_mul_le hw).mpr ht)
  have he : W s m ^ L ≤ 2^m := by
    rw [W,← pow_mul]; exact Nat.pow_le_pow_right (by decide) hL
  exact fun hl hv => SlotSum.enough (hg _ hh) e (C (W s m)) hl (ha _ ha' he) hv (hb _ hb')

end FiveCycle.SlotTail
end

/- Upstream section TerminalEstimate. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.TerminalMean FiveCycle.TerminalClip

namespace FiveCycle.TerminalEstimate

open FiveCycle.MassBox FiveCycle.MassData FiveCycle.SlotSum FiveCycle.SlotTail FiveCycle.MassRamp
open FiveCycle.SlotCenter

variable {s r p : ℕ}

set_option maxHeartbeats 850000 in
theorem grows (hs : 100 ≤ s) : Tendsto (N s) atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [eventually_ge_atTop (a+1)] with m hm
  have hs' : 0 < s := by omega
  have h : m ≤ BoxDyadic.bits s m := Nat.le_mul_of_pos_left _ (by positivity)
  exact le_trans (show a ≤ BoxDyadic.bits s m - 1 by omega) Nat.lt_two_pow_self.le

set_option maxHeartbeats 850000 in
theorem terminal (hs : 100 ≤ s) (c : MassFee.Choice (K s) r p) :
    ∃ n : ℕ, ∃ e : ℝ, denom s r p ≤ n ∧ ∀ᶠ m : ℕ in atTop, Terminal s r p n e m := by
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  obtain ⟨hl,hq⟩ := SlotCenter.positive hs
  obtain ⟨n,e,hn,he⟩ := TerminalChoice.choose p hr (show 0 < 1 / (64 * ratio s) by positivity)
  refine ⟨n,e,hn,?_⟩
  filter_upwards [SlotCenter.eventual hs,(grows hs).eventually he] with m hc hh
  obtain ⟨hN,hc,hf⟩ := hc
  have hc' : 0 < center s m := hl.trans_le hc
  have hx : 0 ≤ ratio s * center s m := by positivity
  refine (TerminalPair.bound hN (SlotCut.W s m) n
    (fun i => SlotTelescoping.level e (SlotValue.tests p (denom s r p) i) n)
    (fun i => F s m i - center s m) hx hf).trans ?_
  refine (mul_le_mul_of_nonneg_left (hh (SlotCut.W s m)) hx).trans_eq ?_
  field_simp

end FiveCycle.TerminalEstimate
end

/- Upstream section FreezeExchange. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotRows FiveCycle.SlotIndex FiveCycle.TerminalMean FiveCycle.TerminalClip

namespace FiveCycle.FreezeExchange

open FiveCycle.MassBox FiveCycle.MassData FiveCycle.SlotSum FiveCycle.SlotCut FiveCycle.SlotCenter
open FiveCycle.FreezeBound FiveCycle.FreezeFixed FiveCycle.ShiftTriangle

set_option maxHeartbeats 850000 in
noncomputable def compare (s p R n : ℕ) (e : ℝ) (m : ℕ) :=
  tri (N s m) (fun i => F s m i - center s m)
    (delta (W s m) (SlotPrice.C (W s m))) (fun _ => beta (N s m) p R (W s m) n e)

variable {s n R : ℕ}

set_option maxHeartbeats 850000 in
theorem height (hs : 100 ≤ s) (n : ℕ) :
    ∀ᶠ m : ℕ in atTop, 6*(n:ℝ) ≤ H (N s m) := by
  have ht : Tendsto (fun m => 2 * N s m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) (TerminalEstimate.grows hs)
  exact (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp ht)).eventually (eventually_ge_atTop _)

set_option maxHeartbeats 850000 in
theorem eventual (hs : 100 ≤ s) (p : ℕ) (e : ℝ) (hR : 0 < R) (hn : 1 ≤ n) :
    ∀ᶠ m : ℕ in atTop,
      |centerSum s m (shift p R (W s m) n e (SlotPrice.C (W s m))) - compare s p R n e m| ≤
        center s m / 128 := by
  have hr := (SlotCenter.positive hs).2
  have hc : 0 ≤ budget n R e := mul_nonneg
    (zero_le_one.trans (FreezeHarmonic.C_ge_one n)) (FreezeSum.positive n R e)
  have ht := FreezeDecay.decay hs (4 * ratio s * budget n R e) (by positivity)
    (1/128) (by norm_num)
  filter_upwards [ht,SlotCenter.eventual hs,SlotCut.lower hs 2,height hs n]
    with m h hcenter hw hh
  obtain ⟨hN,hc',hf⟩ := hcenter
  have hz := (SlotCenter.positive hs).1.trans_le hc'
  have hv : 0 ≤ SlotPrice.C (W s m) := div_nonneg zero_le_one (SlotEuler.upper hw).1.le
  have hp : 0 < H (N s m) := lt_of_lt_of_le (by positivity) hh

  rw [ShiftTriangle.identity _ _ _ _ _ hn,compare]
  have hmaj (v : ℕ) (_ : v ∈ Finset.Icc 1 (2*N s m)) :
      0 ≤ major (N s m) R (W s m) n e v := mul_nonneg
    (FreezeHarmonic.weight_nonneg hp.le _ _ _) (FreezeSum.positive _ _ _)
  refine (FreezeTriangle.difference (by omega : 0 < N s m)
    (show 0 ≤ ratio s * center s m by positivity) (show 0 ≤ 6 + SlotPrice.C (W s m) by positivity)
    (show 0 ≤ 2/H (N s m) by positivity) hf (fun y => FreezeDelta.bound _ y hv)
    hmaj (mass _ _ _ hN hh) (fun u v hu hv' hl hx =>
      (price p (W s m) n e hN hR hu hv' hl hx).2)).trans ?_
  have hlast := mul_le_mul_of_nonneg_right h hz.le
  unfold H
  refine le_trans (le_of_eq ?_) (hlast.trans_eq ?_) <;> ring

end FiveCycle.FreezeExchange
end
