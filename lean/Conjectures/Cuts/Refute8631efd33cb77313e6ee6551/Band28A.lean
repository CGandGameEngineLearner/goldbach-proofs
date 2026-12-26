import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band27
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Nat.Log
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Fin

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


/- Upstream section DyadLoss. -/
section
namespace FiveCycle.DyadLoss

set_option maxHeartbeats 850000 in
private theorem discount {S N u j : ℕ} (hN : 1 ≤ N) (hu : 2^(u*(j+1)) ≤ N)
    (hS : S^(j+1) ≤ N^j) : (S : ℝ) ≤ N*(1/(2 : ℝ)^u) := by
  have hN₀ : (0 : ℝ) ≤ N := by exact_mod_cast (show 0 ≤ N from zero_le_one.trans hN)
  have hSR : (S : ℝ)^(j+1) ≤ (N : ℝ)^j := by exact_mod_cast hS
  have huR : (2 : ℝ)^(u*(j+1)) ≤ N := by exact_mod_cast hu
  rw [← div_eq_mul_one_div, le_div_iff₀ (by positivity)]
  apply (pow_le_pow_iff_left₀ (by positivity) hN₀ (by omega : j+1 ≠ 0)).mp
  calc
    _ = (S : ℝ)^(j+1)*(2 : ℝ)^(u*(j+1)) := by rw [mul_pow, ← pow_mul]
    _ ≤ (N : ℝ)^j*N := mul_le_mul hSR huR (by positivity) (pow_nonneg hN₀ _)
    _ = _ := (pow_succ _ _).symm

set_option maxHeartbeats 850000 in
theorem price {N q U k u : ℕ} {t : ℝ} (hN : 1 ≤ N) (hu : 2^(40*u) ≤ N)
    (hq : (q*U)^5 ≤ N^4) (hk : |t|^6 ≤ (N : ℝ)^k) :
    q*U ≤ N ∧ (↑(q*U : ℕ) : ℝ) ≤ N*(1/(2 : ℝ)^u) ∧
      |t| * ((q : ℝ)*U/N)^(k+1) ≤ 1/(2 : ℝ)^u := by
  have hqN := (Nat.pow_le_pow_iff_left (by decide : (5 : ℕ) ≠ 0)).mp
    (hq.trans (Nat.pow_le_pow_right hN (by decide : 4 ≤ 5)))
  have hu₅ : 2^(u*5) ≤ N :=
    (Nat.pow_le_pow_right (by decide) (by omega : u*5 ≤ 40*u)).trans hu
  refine ⟨hqN, discount (j := 4) hN hu₅ hq, ?_⟩
  let B : ℝ := N
  let X : ℝ := (q : ℝ)*U/B
  let E : ℝ := |t| * X^(k+1)
  have hB : 1 ≤ B := by unfold B; exact_mod_cast hN
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hX₀ : 0 ≤ X := by unfold X; positivity
  have hE₀ : 0 ≤ E := mul_nonneg (abs_nonneg _) (pow_nonneg hX₀ _)
  have hqR : ((q : ℝ)*U)^5 ≤ B^4 := by
    unfold B
    exact_mod_cast hq
  have hX : X^5 ≤ 1/B := calc
    _ = ((q : ℝ)*U)^5/B^5 := by unfold X; rw [div_pow]
    _ ≤ B^4/B^5 := div_le_div_of_nonneg_right hqR (pow_nonneg hB₀.le _)
    _ = _ := by
      rw [show B^5 = B^4*B by ring, ← div_div, div_self (pow_ne_zero _ hB₀.ne')]
  have hpow : E^30 ≤ 1/B := calc
    _ = (|t|^6)^5*(X^5)^(6*(k+1)) := by
      unfold E
      rw [mul_pow, ← pow_mul (|t|) 6 5, ← pow_mul X (k+1) 30, ← pow_mul X 5 (6*(k+1))]
      congr 2
      omega
    _ ≤ (B^k)^5*(1/B)^(6*(k+1)) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hk _) (pow_le_pow_left₀ (by positivity) hX _)
        (by positivity) (by positivity)
    _ = B^(5*k)/B^(6*(k+1)) := by rw [← pow_mul, mul_comm k 5, one_div_pow, mul_one_div]
    _ ≤ B^(5*k)/B^(5*k+1) := div_le_div_of_nonneg_left (pow_nonneg hB₀.le _) (pow_pos hB₀ _)
      (pow_le_pow_right₀ hB (by omega))
    _ = _ := by rw [pow_succ, ← div_div, div_self (pow_ne_zero _ hB₀.ne')]
  change E ≤ 1/(2 : ℝ)^u
  apply (pow_le_pow_iff_left₀ hE₀ (by positivity) (by decide : (30 : ℕ) ≠ 0)).mp
  refine hpow.trans ?_
  rw [one_div_pow, ← pow_mul]
  have hu₃₀ : 2^(u*30) ≤ N :=
    (Nat.pow_le_pow_right (by decide) (by omega : u*30 ≤ 40*u)).trans hu
  exact one_div_le_one_div_of_le (by positivity) (by unfold B; exact_mod_cast hu₃₀)

set_option maxHeartbeats 850000 in
theorem card {S N u : ℕ} (hN : 1 ≤ N) (hu : 2^(40*u) ≤ N) (hS : S^40 ≤ N^39) :
    (S : ℝ) ≤ N*(1/(2 : ℝ)^u) := by
  have hu' : 2^(u*40) ≤ N := by simpa only [mul_comm u 40] using hu
  exact discount (j := 39) hN hu' hS

end FiveCycle.DyadLoss
end

/- Upstream section DyadDegree. -/
section
open Filter FiveCycle.WideLate

namespace FiveCycle.DyadDegree

set_option maxHeartbeats 850000 in
theorem eventual {D : ℕ} (hD : 1 ≤ D) :
    ∀ᶠ b : ℕ in atTop, 2^20 ≤ u D b ∧ (u D b)^20 ≤ start D b ∧
      ∀ j : ℕ, start D b ≤ j → ∀ t : ℝ, |t|+3 ≤ (2 : ℝ)^(2*b+3) →
        |t|^6 ≤ ((2 : ℝ)^j)^(u D b) := by
  let A := 1024*C D*(128*C D)^20
  have hC : 0 < C D := by unfold C; omega
  have hA : 1 ≤ A := by change 0 < A; unfold A; positivity
  filter_upwards [RareLimit.eventual A 41, WideLate.eventual hD,
    eventually_ge_atTop (2^1024 : ℕ)] with b hbRare hbLate hbLog
  obtain ⟨hb, _, _, _, _, _, _, hscale, _⟩ := hbLate
  have hlog : 1024 ≤ Nat.log 2 b := Nat.le_log_of_pow_le (by decide : 1 < 2) hbLog
  have hl : 1024 ≤ ell b := by unfold ell; omega
  have hl₀ : 0 < ell b := by omega
  have hlarge : 2^20 ≤ u D b := calc
    _ = (1024 : ℕ)^2 := by decide
    _ ≤ (ell b)^2 := Nat.pow_le_pow_left hl _
    _ ≤ _ := Nat.le_mul_of_pos_left _ (show 0 < 128*C D by positivity)
  have hsize : (u D b)^20 ≤ start D b := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 1024*C D*ell b)).2
    calc
      _ = A*(ell b)^41 := by
        unfold u A
        rw [mul_pow, ← pow_mul]
        ring
      _ ≤ (A*ell b)^41 := by
        rw [mul_pow]
        apply Nat.mul_le_mul_right
        simpa only [pow_one] using Nat.pow_le_pow_right hA (by decide : 1 ≤ 41)
      _ ≤ b := by simpa only [ell, Nat.add_comm 1] using hbRare
  have hdegree : K D*ell b ≤ u D b := calc
    _ = (128*C D)*(1024*ell b) := by unfold K; ring
    _ ≤ (128*C D)*(ell b*ell b) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hl)
    _ = _ := by rw [u, pow_two]
  refine ⟨hlarge, hsize, ?_⟩
  intro j hj t ht
  have hexp : 18*b ≤ j*u D b := calc
    _ ≤ start D b*K D*ell b := hscale
    _ = start D b*(K D*ell b) := mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul hj hdegree
  calc
    _ ≤ ((2 : ℝ)^(2*b+3))^6 :=
      pow_le_pow_left₀ (abs_nonneg _) (by linarith only [ht]) _
    _ = (2 : ℝ)^((2*b+3)*6) := (pow_mul _ _ _).symm
    _ ≤ (2 : ℝ)^(18*b) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ (2 : ℝ)^(j*u D b) := pow_le_pow_right₀ (by norm_num) hexp
    _ = _ := pow_mul _ _ _

end FiveCycle.DyadDegree
end

/- Upstream section DyadGoal. -/
section
open scoped BigOperators Classical

namespace FiveCycle.DyadGoal

open Filter FiveCycle.WideLate FiveCycle.DyadPhase

set_option maxHeartbeats 850000 in
noncomputable def exceptional (N q U k : ℕ) (t : ℝ) :=
  (Finset.Ioc N (2*N)).filter fun n =>
    U*(1/(2:ℝ)^k) < ‖total k U (coeff q t n)‖

set_option maxHeartbeats 850000 in
def Count : Prop := ∀ N q r k : ℕ, ∀ t : ℝ,
  2^20 ≤ k → 2^(k^20) ≤ N → 6^200 ≤ N → 1 ≤ q → q^40 ≤ N →
  (N:ℝ) ≤ |t|^3 → |t|^6 ≤ (N:ℝ)^k →
  (q*2^r)^5 ≤ N^4 → N^4 < (2*q*2^r)^5 →
    (exceptional N q (2^r) k t).card^40 ≤ N^39

set_option maxHeartbeats 850000 in
theorem length {q N : ℕ} (hq : 1 ≤ q) (h : q^40 ≤ N) :
    ∃ r : ℕ, (q*2^r)^5 ≤ N^4 ∧ N^4 < (2*q*2^r)^5 := by
  have hn := (one_le_pow₀ (n:=40) hq).trans h
  have he : ∃ r : ℕ, N^4 < (2*q*2^r)^5 := by
    refine ⟨N^4, Nat.lt_two_pow_self.trans_le ?_⟩
    exact (Nat.le_mul_of_pos_left _ (by omega : 0 < 2*q)).trans
      (Nat.le_self_pow (by decide : 5 ≠ 0) _)
  refine ⟨Nat.find he,?_,Nat.find_spec he⟩
  generalize hx : Nat.find he = r
  cases r with
  | zero =>
    rw [pow_zero,mul_one]
    exact (pow_le_pow_right₀ hq (by decide : 5 ≤ 40)).trans
      (h.trans (Nat.le_self_pow (by decide : 4 ≠ 0) _))
  | succ r =>
    have hh := Nat.find_min he (show r < Nat.find he by omega)
    rw [pow_succ' (2:ℕ) r,← mul_assoc,mul_comm q 2]
    exact le_of_not_gt hh

set_option maxHeartbeats 850000 in
theorem dyadic (h : Count) : WideGoal.Dyadic := by
  intro D hD
  filter_upwards [WideLate.eventual hD,DyadDegree.eventual hD] with b hb hk
  intro q hq hqb χ _ z hz ht j hj _ hN
  let k := u D b
  let N := 2^j
  obtain ⟨_,_,_,_,hl,hh,_,_,hr⟩ := hb
  obtain ⟨h₁,h₂,h₃⟩ := hk
  have hq' := NeZero.pos q
  have hle : 2^(start D b) ≤ N := pow_le_pow_right₀ (by decide) hj
  have hqN : q^40 ≤ N := calc
    _ ≤ (b^64)^40 := Nat.pow_le_pow_left hqb 40
    _ = b^2560 := by rw [← pow_mul]
    _ ≤ _ := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^12)).trans (hl.trans hle)
  have hn : 1 ≤ N := one_le_pow₀ (by decide)
  obtain ⟨r,hlo,hhi⟩ := length hq' hqN
  have hu : 2^(k^20) ≤ N := (pow_le_pow_right₀ (by decide) h₂).trans hle
  have hp : |z.im|^6 ≤ (N:ℝ)^k := by
    simpa only [N,Nat.cast_pow,Nat.cast_ofNat] using h₃ j hj _ ht
  have hc := h N q r k z.im h₁ hu (hh.trans hle) hq' hqN
    (by simpa only [N,Nat.cast_pow,Nat.cast_ofNat] using hN) hp hlo hhi
  have h40 : 2^(40*k) ≤ N := by
    have hk' : 40 ≤ k := by unfold k; omega
    refine le_trans (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) ?_) hu
    exact (Nat.mul_le_mul_right k hk').trans
      ((sq k).symm.le.trans (pow_le_pow_right₀ (by omega) (by decide)))
  have hs : 0 ≤ z.re := by linarith [(abs_le.mp hz).1]
  obtain ⟨hl',hu',he'⟩ := DyadLoss.price hn h40 hlo hp
  have hd := DyadLoss.card hn h40 hc
  change ‖WideBlocks.total χ z N‖ ≤ 5*(N:ℝ)/(2:ℝ)^k
  rw [div_eq_mul_one_div]
  refine DyadAverage.bound χ hs (by positivity) (by positivity) hl' hu' hd ?_
  intro n hn' hn''
  refine row_bound (Finset.mem_Ioc.mp hn').1 hn he' (le_of_not_gt ?_)
  exact fun h' => hn'' (Finset.mem_filter.mpr ⟨hn',h'⟩)

end FiveCycle.DyadGoal
end

/- Upstream section DyadFixed. -/
section
open scoped BigOperators Classical

namespace FiveCycle.DyadFixed

open Filter FiveCycle.WideLate FiveCycle.DyadPhase FiveCycle.DyadGoal

set_option maxHeartbeats 850000 in
def Count : Prop := ∀ j q r k : ℕ, ∀ t : ℝ,
  2^20 ≤ k → k^20 ≤ j → j < 2^k → r ≤ j → 6^200 ≤ 2^j → 1 ≤ q → q^40 ≤ 2^j →
  (2:ℝ)^j ≤ |t|^3 → |t|^6 ≤ ((2:ℝ)^j)^k →
  (q*2^r)^5 ≤ (2^j)^4 → (2^j)^4 < (2*q*2^r)^5 →
    ((exceptional (2^j) q (2^r) k t).card:ℝ) ≤ (2:ℝ)^j * (1/(2:ℝ)^k)

set_option maxHeartbeats 850000 in
private theorem late {b D j : ℕ} (hD : 1 ≤ D) (hj : j ≤ 5*b) : j < 2^(u D b) := by
  have he : b < 2^ell b := by
    simpa only [ell,add_comm 1] using Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) b
  have hc : 1 ≤ C D := by unfold C; omega
  have hl : 1 ≤ ell b := by unfold ell; omega
  have hk : ell b + 3 ≤ u D b := calc
    _ ≤ 128*ell b := by omega
    _ ≤ _ := Nat.mul_le_mul (by omega : 128 ≤ 128*C D) (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  refine lt_of_lt_of_le ?_ (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hk)
  rw [pow_add]
  omega

set_option maxHeartbeats 850000 in
theorem dyadic (h : Count) : WideGoal.Dyadic := by
  intro D hD
  filter_upwards [WideLate.eventual hD,DyadDegree.eventual hD] with b hb hk
  intro q hq hqb χ _ z hz ht j hj hj' hN
  let k := u D b
  let N := 2^j
  obtain ⟨_,_,_,_,hl,hh,_,_,hr⟩ := hb
  obtain ⟨h₁,h₂,h₃⟩ := hk
  have hq' := NeZero.pos q
  have hle : 2^(start D b) ≤ N := pow_le_pow_right₀ (by decide) hj
  have hqN : q^40 ≤ N := calc
    _ ≤ (b^64)^40 := Nat.pow_le_pow_left hqb 40
    _ = b^2560 := by rw [← pow_mul]
    _ ≤ _ := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^12)).trans (hl.trans hle)
  have hn : 1 ≤ N := one_le_pow₀ (by decide)
  obtain ⟨r,hlo,hhi⟩ := length hq' hqN
  have hp : |z.im|^6 ≤ (N:ℝ)^k := by
    simpa only [N,Nat.cast_pow,Nat.cast_ofNat] using h₃ j hj _ ht
  have hu : 2^(k^20) ≤ N := (pow_le_pow_right₀ (by decide) h₂).trans hle
  have h40 : 2^(40*k) ≤ N := by
    have hk' : 40 ≤ k := by unfold k; omega
    refine le_trans (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) ?_) hu
    exact (Nat.mul_le_mul_right k hk').trans
      ((sq k).symm.le.trans (pow_le_pow_right₀ (by omega) (by decide)))
  have hs : 0 ≤ z.re := by linarith [(abs_le.mp hz).1]
  obtain ⟨hl',hu',he'⟩ := DyadLoss.price hn h40 hlo hp
  have hrj : r ≤ j := (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
    ((Nat.le_mul_of_pos_left _ hq').trans hl')
  have hd : ((exceptional N q (2^r) k z.im).card:ℝ) ≤ N*(1/(2:ℝ)^k) := by
    simpa only [N,Nat.cast_pow,Nat.cast_ofNat] using h j q r k z.im h₁ (h₂.trans hj)
      (late hD hj') hrj (hh.trans hle) hq' hqN hN (h₃ j hj _ ht) hlo hhi
  change ‖WideBlocks.total χ z N‖ ≤ 5*(N:ℝ)/(2:ℝ)^k
  rw [div_eq_mul_one_div]
  refine DyadAverage.bound χ hs (by positivity) (by positivity) hl' hu' hd ?_
  intro n hn' hn''
  refine row_bound (Finset.mem_Ioc.mp hn').1 hn he' (le_of_not_gt ?_)
  exact fun h' => hn'' (Finset.mem_filter.mpr ⟨hn',h'⟩)

end FiveCycle.DyadFixed
end

/- Upstream section MomentGoal. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MomentGoal

open FiveCycle.MomentGrid FiveCycle.DyadPhase FiveCycle.DyadGoal

set_option maxHeartbeats 850000 in
noncomputable def high (k r : ℕ) :=
  Finset.univ.filter fun x : Grid k r => (2:ℝ)^r / (2:ℝ)^(k+1) ≤ ‖value x‖

set_option maxHeartbeats 850000 in
def Bound : Prop := ∀ k r : ℕ, 2^20 ≤ k → r < 2^k → (high k r).card ≤ 2^(k^10)

set_option maxHeartbeats 850000 in
private theorem num {k j : ℕ} (hk : 2^20 ≤ k) (hj : k^20 ≤ j) :
    16*k ≤ 2^k ∧ k^10 + (1+j-j/20) + k ≤ j := by
  have hs : k ≤ k^10 := Nat.le_self_pow (by decide : 10 ≠ 0) _
  constructor
  · have h (n : ℕ) (hn : 16 ≤ n) : 16*n ≤ 2^n := by
      induction n, hn using Nat.le_induction with
      | base => decide
      | succ n _ ih => rw [pow_succ]; omega
    exact h k (by omega)
  have he : 60*k^10 ≤ j := by
    refine le_trans (Nat.mul_le_mul_right _ (show 60 ≤ k^10 by omega)) ?_
    rwa [← pow_add]
  omega

set_option maxHeartbeats 850000 in
theorem reduce (h : Bound) : DyadFixed.Count := by
  intro j q r k t hk hj hj' hr hn hq hq' ht ht' _ hU
  let S := exceptional (2^j) q (2^r) k t
  let f (n : ℕ) := node k r (coeff q t n)
  obtain ⟨hl,hu⟩ := num hk hj
  have hm : ∀ n ∈ S, f n ∈ high k r := by
    intro n ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      MomentRound.large _ hl (Finset.mem_filter.mp ha).2⟩
  have hs (x : Grid k r) :
      (S.filter fun n => f n = x).card ≤ 2^(1+j-j/20) := by
    have hL : 32 ≤ (2:ℕ)^(2*k) :=
      (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show 5 ≤ 2*k by omega))
    refine FibreCount.bound (N:=2^j) (U:=2^r) (t:=t) hn hq (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)))
      hL (k:=k) hq' ?_ ?_ hU rfl ?_ ?_
    · simpa only [Nat.cast_pow,Nat.cast_ofNat] using ht
    · simpa only [Nat.cast_pow,Nat.cast_ofNat] using ht'
    · intro n h'
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp h').1).1
    intro n hn' m hm'
    exact same ((Finset.mem_filter.mp hn').2.trans (Finset.mem_filter.mp hm').2.symm)
  have hc : S.card ≤ 2^(k^10 + (1+j-j/20)) := by
    rw [Finset.card_eq_sum_card_fiberwise hm,pow_add]
    refine (Finset.sum_le_sum (fun x _ => hs x)).trans ?_
    rw [Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (h k r hk (hr.trans_lt hj'))
  have hh : S.card * 2^k ≤ 2^j :=
    (Nat.mul_le_mul_right _ hc).trans (by rw [← pow_add]; exact pow_le_pow_right₀ (by decide) hu)
  rw [mul_one_div,le_div_iff₀ (by positivity)]
  exact_mod_cast hh

end FiveCycle.MomentGoal
end

/- Upstream section MomentRoot. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MomentRoot

open FiveCycle.MomentGrid FiveCycle.MomentMass
variable {k r : ℕ}

set_option maxHeartbeats 850000 in
def m (k : ℕ) := (k^2+1)*k

set_option maxHeartbeats 850000 in
def Estimate : Prop := ∀ k r : ℕ, 2^20 ≤ k → r < 2^k →
    2^(r*K k) * H (fun _ : Grid k r => 1) (m k) (2^r) 1 1 (k+1) ≤
    2^(k^9 + r*(2*m k)) * mass (fun _ : Grid k r => 1) (m k) (2^r) 1 1

set_option maxHeartbeats 850000 in
theorem small (hk : 2^20 ≤ k) : m k < 2^(2*k) := by
  have aux (n : ℕ) (hn : 16 ≤ n) : n^3 ≤ 2^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ 2]
      nlinarith [Nat.mul_le_mul_right (n^2) hn,Nat.mul_le_mul_right n hn]
  have h := aux k (by omega)
  have he : (2:ℕ)^(k+1) ≤ 2^(2*k) := pow_le_pow_right₀ (by decide) (by omega)
  rw [pow_succ] at he
  unfold m
  nlinarith [Nat.mul_le_mul_right k (show 2 ≤ k^2 by nlinarith)]

set_option maxHeartbeats 850000 in
theorem budget (hk : 2^20 ≤ k) : k^9 + 2*k*k + (k+1)*(2*m k) ≤ k^10 := by
  have h : 1 ≤ k := by omega
  have p (d : ℕ) (hd : d ≤ 9) := pow_le_pow_right₀ h hd
  unfold m
  nlinarith [p 1 (by decide),p 2 (by decide),p 3 (by decide),p 4 (by decide),
    Nat.mul_le_mul_right (k^9) (show 16 ≤ k by omega)]

set_option maxHeartbeats 850000 in
theorem lower (b : ℕ) :
    (MomentGoal.high k r).card * ((2:ℝ)^r / 2^(k+1))^(2*b) ≤
    H (fun _ : Grid k r => 1) b (2^r) 1 1 (k+1) := by
  simp only [H,F_top,Nat.cast_pow,Nat.cast_ofNat,one_mul,← Finset.sum_filter]
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun x hx =>
    pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hx).2 _

set_option maxHeartbeats 850000 in
theorem reduce (he : Estimate) : MomentGoal.Bound := by
  intro k r hk hr
  have h := (mul_le_mul_of_nonneg_left (lower (k:=k) (r:=r) (m k))
    (show (0:ℝ) ≤ 2^(r*K k) by positivity)).trans (he k r hk hr)
  have hu := h.trans (mul_le_mul_of_nonneg_left (mass_top (small hk)) (by positivity))
  rw [card] at hu
  push_cast at hu
  rw [div_pow,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)] at hu
  have hs : ((MomentGoal.high k r).card:ℝ) ≤ (2:ℝ)^(k^10) := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^(r*K k + r*(2*m k)) by positivity)
    calc
      _ = 2^(r*K k) * ((MomentGoal.high k r).card * ((2:ℝ)^r)^(2*m k)) := by
        rw [pow_add,← pow_mul]
        ring
      _ ≤ _ := hu
      _ = 2^(k^9 + 2*k*k + (k+1)*(2*m k)) * (2:ℝ)^(r*K k + r*(2*m k)) := by
        simp only [← pow_mul,← pow_add]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (budget hk))
        (by positivity)
  exact_mod_cast hs

end FiveCycle.MomentRoot
end

/- Upstream section MarkLength. -/
section
namespace FiveCycle.MarkLength

set_option maxHeartbeats 850000 in
def v (k r : ℕ) := (r+k-1)/k

set_option maxHeartbeats 850000 in
def R (k r : ℕ) : ℕ → ℕ
  | 0 => r
  | j+1 => R k r j - v k (R k r j)

set_option maxHeartbeats 850000 in
theorem bounds {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    v k r ≤ r ∧ r ≤ v k r*k ∧ v k r*k ≤ r+k := by
  have hk₀ : 0 < k := hk
  have hrk : r ≤ r*k := Nat.le_mul_of_pos_right _ hk₀
  have hdiv : v k r < r+1 := (Nat.div_lt_iff_lt_mul hk₀).2 (by
    rw [Nat.add_mul, one_mul]
    omega)
  have he := Nat.mod_add_div (r+k-1) k
  have hm := Nat.mod_lt (r+k-1) hk₀
  have hlo : r ≤ v k r*k := by
    unfold v
    rw [mul_comm _ k]
    omega
  have hhi : v k r*k ≤ r+k := (Nat.div_mul_le_self (r+k-1) k).trans (Nat.sub_le _ _)
  exact ⟨by omega, hlo, hhi⟩

set_option maxHeartbeats 850000 in
private theorem below (k r s j : ℕ) : R k r (s+j) ≤ R k r s := by
  induction j with
  | zero => simp
  | succ j ih =>
    change R k r (s+j) - v k (R k r (s+j)) ≤ R k r s
    exact (Nat.sub_le _ _).trans ih

set_option maxHeartbeats 850000 in
private theorem decrease {k r : ℕ} (hk : 1 ≤ k) (s j : ℕ) :
    j * R k r (s+j) ≤ k*(R k r s - R k r (s+j)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    let a := R k r (s+j)
    let b := R k r (s+(j+1))
    have ha : a ≤ R k r s := below k r s j
    have hv := bounds hk a
    have he : b+v k a = a := by
      change a-v k a+v k a = a
      exact Nat.sub_add_cancel hv.1
    have hb : b ≤ a := by omega
    change (j+1)*b ≤ k*(R k r s-b)
    calc
      _ = j*b+b := by rw [Nat.add_mul, one_mul]
      _ ≤ j*a + k*v k a := Nat.add_le_add (Nat.mul_le_mul_left _ hb)
        (hb.trans (by rw [mul_comm]; exact hv.2.1))
      _ ≤ k*(R k r s-a)+k*v k a := Nat.add_le_add ih le_rfl
      _ = _ := by
        rw [← Nat.mul_add]
        congr 1
        omega

set_option maxHeartbeats 850000 in
private theorem half {k r : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    2*R k r (s+k) ≤ R k r s := by
  have h := Nat.le_of_mul_le_mul_left (decrease (r := r) hk s k) (show 0 < k from hk)
  omega

set_option maxHeartbeats 850000 in
theorem ends {k r : ℕ} (hk : 1 ≤ k) (hr : r < 2^k) : R k r (k^2) = 0 := by
  have steps (j : ℕ) : 2^j * R k r (j*k) ≤ r := by
    induction j with
    | zero => simp [R]
    | succ j ih =>
      have he : (j+1)*k = j*k+k := by rw [Nat.add_mul, one_mul]
      calc
        _ = 2^j * (2*R k r (j*k+k)) := by rw [he, pow_succ, mul_assoc]
        _ ≤ 2^j * R k r (j*k) := Nat.mul_le_mul_left _ (half hk (j*k))
        _ ≤ _ := ih
  rw [pow_two]
  by_contra hn
  exact (not_le_of_gt hr) ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn)).trans (steps k))

end FiveCycle.MarkLength
end

/- Upstream section MomentClosure. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MomentClosure

open FiveCycle.MomentGrid FiveCycle.MomentMass FiveCycle.MomentInduction FiveCycle.MarkLength

set_option maxHeartbeats 850000 in
theorem levels {k r : ℕ} (hk : 2^20 ≤ k) (hr : r < 2^k)
    (d j : ℕ) (hj : j+d = k^2) :
    AtLevel k r (R k r j) ((d+1)*k) (k+1+j) (k^6 + 2*k^6*d) := by
  have hk' : 1 ≤ k := by omega
  induction d generalizing j with
  | zero =>
    rw [Nat.add_zero] at hj
    subst j
    rw [ends hk' hr]
    exact stop (by positivity) (Nat.le_add_right _ _)
  | succ d ih =>
    by_cases hn : R k r j < k^4
    · exact stop hn (Nat.le_add_right _ _)
    have h := ih (j+1) (by omega)
    rw [show (d+1+1)*k = k+(d+1)*k by ring,
      show k^6+2*k^6*(d+1) = k^6+2*k^6*d + 2*k^6 by ring]
    have hv := bounds hk' (R k r j)
    have he : R k r j = v k (R k r j) + R k r (j+1) := by
      rw [R,Nat.add_sub_of_le hv.1]
    exact prev hk (Nat.mul_pos (Nat.succ_pos d) hk') (Nat.mul_le_mul_right _ (by omega))
      (MarkBudget.threshold hk (by omega)) (le_of_not_gt hn) he hv.2.1 hv.2.2 h

set_option maxHeartbeats 850000 in
theorem estimate : MomentRoot.Estimate := by
  intro k r hk hr
  have hh := levels hk hr (k^2) 0 (by omega) 1 1 one_ne_zero (fun _ => 1)
    (fun _ => zero_le_one)
  refine hh.trans ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right (MarkBudget.total hk) _))
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)

set_option maxHeartbeats 850000 in
theorem bound : MomentGoal.Bound := MomentRoot.reduce estimate

set_option maxHeartbeats 850000 in
theorem wide : TwistTarget.Wide :=
  WideGoal.wide (DyadFixed.dyadic (MomentGoal.reduce bound))

set_option maxHeartbeats 850000 in
theorem slot : SignedGoal.Slot := BalanceSlot.slot (TwistTarget.band wide)

end FiveCycle.MomentClosure
end

/- Upstream section MinorGoal. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorGoal

open Filter FiveCycle.MassBox FiveCycle.MassData FiveCycle.MassRamp FiveCycle.BandFamily FiveCycle.BoxDyadic
open FiveCycle.SlotCut FiveCycle.MinorCell FiveCycle.StairGrid FiveCycle.PairTags FiveCycle.StairPartition

set_option maxHeartbeats 850000 in
def Bound (J : ℕ) : Prop := ∀ d : ℕ, 8 ≤ d → ∀ᶠ b : ℕ in atTop, Test J b (b/d)

variable {s d J R : ℕ}

set_option maxHeartbeats 850000 in
theorem all (h : Bound J) (hs : 100 ≤ s) (hd : 8 ≤ d) (hJ : 1 ≤ J) (hR : 0 < R)
    (p n : ℕ) (e : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ I P, Family J (bits s m) I P →
      SignalTransfer.allCells (fun b N Y _ _ => ArcTask.minor b N Y) s p R n e d m I P := by
  filter_upwards [SignalTransfer.eventual hs hd hJ hR p n e,MarginScales.eventual hs hd,
    (StairExchange.grows hs).eventually (StairScale.eventual hd),
    (StairExchange.grows hs).eventually (BandGrid.grows J (max (J+3) 32)),
    (StairExchange.grows hs).eventually (h d hd)] with m hcell hm hsc hg ht
  intro I P hf i hi j hj y hy ha
  have hc := (hcell I P hf i hi j hj y hy ha).1
  let b := bits s m
  have heven : Even b := ⟨12*s*s*m,by unfold b bits; ring⟩
  obtain ⟨_,hv,hk,h1,h2⟩ := hm
  obtain ⟨hq,_,_,_⟩ := hsc h1 h2
  obtain ⟨hl,_,hr,_,hB,hlo,hhi,hH,hV,hsep⟩ :=
    TagGeometry.bounds heven hk hq hi (Finset.mem_range.mp hj)
  have he : b ≤ y^10 ∧ y+3 ≤ index s m := by
    obtain ⟨z,hz⟩ := ha
    obtain ⟨f,hf',_⟩ := Finset.mem_image.mp hz
    rw [← (Finset.mem_filter.mp hf').2]
    exact (TagRange.bounds hc.hb hg hf hJ f).2.2
  have hvl := (SlotCut.root s m (index s m)).mp le_rfl
  have hvu : b < (index s m + 1)^4 := lt_of_not_ge fun hn =>
    (Nat.not_succ_le_self _) ((SlotCut.root s m _).mpr hn)
  refine orient ht hf ha hc.hx hvl hvu he.1 he.2 (by omega) hH hV hsep hlo hhi ?_ ?_ ?_ hc.hd ?_ ?_
  · intro u hu
    obtain ⟨h3,h4⟩ := Finset.mem_Ioc.mp hu
    exact Finset.mem_Ioc.mpr ⟨hl.trans_lt h3,h4.trans hr⟩
  · intro u hu
    obtain ⟨h3,h4⟩ := Finset.mem_Ioc.mp hu
    exact Finset.mem_Ioc.mpr ⟨h3,h4.trans hB⟩
  · intro u hu z hz
    obtain ⟨h3,h4⟩ := Finset.mem_Ioc.mp hu
    exact StairGeometry.inside ((by positivity : 0 < (2:ℕ)^i).trans_le hl)
      (h3.trans_le h4) h3 h4 hz
  · intro u hu hdu _ hq'
    exact PairRough.delta_coprime ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hu).1) hdu hq'
  intro u hu hdu _ hq'
  exact PairRough.beta_coprime ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hu).1) hdu hq'

set_option maxHeartbeats 850000 in
theorem minor (h : Bound J) (hj : 16 ∣ J) (hJ : 1 ≤ J) : SignedGoal.Minor := by
  filter_upwards [eventually_ge_atTop 100] with s hs
  intro r p c n e _
  have hp := c.pos
  have hw : 0 < step r p := by unfold step; positivity
  have hs' : 0 < s := by omega
  have hr : 0 < denom s r p := by unfold denom K; positivity
  apply (eventually_ge_atTop 8).frequently.mono
  intro d hd
  refine ⟨J,hj,hJ,?_⟩
  filter_upwards [all h hs hd hJ hr p n e] with m hm
  exact fun _ => hm

end FiveCycle.MinorGoal
end

/- Upstream section MinorPower. -/
section
namespace FiveCycle.MinorPower

set_option maxHeartbeats 850000 in
def log (b : ℕ) := Nat.log 2 b

set_option maxHeartbeats 850000 in
def M (b : ℕ) := 2^(log b/100+1)

set_option maxHeartbeats 850000 in
def j (b : ℕ) := log b/7+1

set_option maxHeartbeats 850000 in
def n (b : ℕ) := 2^(j b)

set_option maxHeartbeats 850000 in
private theorem log_lower {b : ℕ} (hb : 2^14 ≤ b) : 14 ≤ log b :=
  Nat.le_log_of_pow_le (by decide : 1 < 2) hb

set_option maxHeartbeats 850000 in
private theorem rounded {b a : ℕ} (hb : 2^14 ≤ b) (ha : 2 ≤ a) :
    2 ≤ 2^(log b/a+1) ∧ 2^(log b/a+1) ≤ b ∧
      b < (2^(log b/a+1))^a ∧ (2^(log b/a+1))^a ≤ 2^a*b ∧
      log b+1 ≤ (log b/a+1)*a := by
  let l := log b
  let q := l/a
  have hl : 14 ≤ l := log_lower hb
  have ha₀ : 0 < a := by omega
  have hb₀ : b ≠ 0 := ((by decide : 0 < (2 : ℕ)^14).trans_le hb).ne'
  have hbLo : 2^l ≤ b := Nat.pow_log_le_self 2 hb₀
  have hbHi : b < 2^(l+1) := Nat.lt_pow_succ_log_self (by decide) b
  have hq : q*a ≤ l := Nat.div_mul_le_self l a
  have hq₁ : q+1 ≤ l := by
    have h := (Nat.mul_le_mul_left q ha).trans hq
    rw [mul_comm q 2] at h
    omega
  have hup : l+1 ≤ (q+1)*a := (Nat.div_lt_iff_lt_mul ha₀).mp (Nat.lt_succ_self q)
  have hlo : (q+1)*a ≤ a+l := by rw [Nat.add_mul, one_mul]; omega
  refine ⟨?_, ?_, ?_, ?_, hup⟩
  · exact (show (2 : ℕ)^1 ≤ 2^(q+1) from Nat.pow_le_pow_right (by decide) (Nat.succ_pos q))
  · exact (Nat.pow_le_pow_right (by decide) hq₁).trans hbLo
  · exact hbHi.trans_le ((Nat.pow_le_pow_right (by decide) hup).trans_eq (pow_mul _ _ _))
  · calc
      _ = 2^((q+1)*a) := (pow_mul _ _ _).symm
      _ ≤ 2^(a+l) := Nat.pow_le_pow_right (by decide) hlo
      _ = 2^a*2^l := pow_add _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ hbLo

set_option maxHeartbeats 850000 in
theorem sizes {b : ℕ} (hb : 2^14 ≤ b) :
    2 ≤ M b ∧ M b ≤ b ∧ b < (M b)^100 ∧ (M b)^100 ≤ 2^100*b ∧
      4 ≤ n b ∧ n b ≤ b ∧ b < (n b)^7 ∧ (n b)^7 ≤ 2^7*b ∧ log b+1 ≤ 7*j b := by
  obtain ⟨hM₀, hM, hM₁, hM₂, _⟩ := rounded hb (by decide : 2 ≤ 100)
  obtain ⟨_, hn, hn₁, hn₂, hj⟩ := rounded hb (by decide : 2 ≤ 7)
  have hj₂ : 2 ≤ j b := by
    have hh : 2 ≤ log b/7 := (Nat.le_div_iff_mul_le (by decide : 0 < (7 : ℕ))).2 (log_lower hb)
    unfold j
    omega
  have hn₀ : 4 ≤ n b := (show (2 : ℕ)^2 ≤ 2^(j b) from Nat.pow_le_pow_right (by decide) hj₂)
  exact ⟨hM₀, hM, hM₁, hM₂, hn₀, hn, hn₁, hn₂, by simpa only [j, mul_comm 7] using hj⟩

set_option maxHeartbeats 850000 in
theorem dominates {J b R : ℕ} (hb : 2^14 ≤ b) (hR : R^8 ≤ J^8*b)
    (hJ : (4*J)^200 ≤ (n b)^11) : 2*M b*R ≤ n b := by
  obtain ⟨_, _, _, hM, _, _, hn, _, _⟩ := sizes hb
  apply (Nat.pow_le_pow_iff_left (by decide : (200 : ℕ) ≠ 0)).mp
  calc
    _ = 2^200*((M b)^100)^2*(R^8)^25 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ 2^200*(2^100*b)^2*(J^8*b)^25 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM _)) (Nat.pow_le_pow_left hR _)
    _ = (4*J)^200*b^27 := by ring
    _ ≤ (n b)^11*((n b)^7)^27 := Nat.mul_le_mul hJ (Nat.pow_le_pow_left hn.le _)
    _ = _ := by rw [← pow_mul, ← pow_add]

set_option maxHeartbeats 850000 in
theorem space {b d : ℕ} (hb : 2^14 ≤ b) (hd : 1 ≤ d)
    (hl : 131072*d ≤ (n b)^5) : 512*(n b)^2 ≤ b/d := by
  obtain ⟨_, _, _, _, _, _, _, hn, _⟩ := sizes hb
  apply (Nat.le_div_iff_mul_le (show 0 < d from hd)).2
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < (128 : ℕ))
  calc
    _ = (65536*d)*(n b)^2 := by ring
    _ ≤ (n b)^5*(n b)^2 :=
      Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right d (by decide : 65536 ≤ 131072)).trans hl)
    _ = (n b)^7 := by rw [← pow_add]
    _ ≤ _ := hn

end FiveCycle.MinorPower
end

/- Upstream section MinorScale. -/
section
open Filter FiveCycle.MinorPower

namespace FiveCycle.MinorScale

set_option maxHeartbeats 850000 in
private theorem padding {J b R v : ℕ} (hb : 2^14 ≤ b) (hR : R^8 ≤ J^8*b)
    (hv : 1 ≤ v) (hbV : b < (v+1)^4) (hJ : (6*J)^200*2^108 ≤ v^92) :
    2*(M b+1)*R ≤ v := by
  obtain ⟨hM₀, _, _, hM, _, _, _, _, _⟩ := sizes hb
  have hMv : 2*(M b+1) ≤ 3*M b := by omega
  have hV : b ≤ (2*v)^4 :=
    hbV.le.trans (Nat.pow_le_pow_left (by omega) _)
  apply (Nat.pow_le_pow_iff_left (by decide : (200 : ℕ) ≠ 0)).mp
  calc
    _ ≤ (3*M b*R)^200 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hMv) _
    _ = 3^200*((M b)^100)^2*(R^8)^25 := by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ 3^200*(2^100*b)^2*(J^8*b)^25 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM _)) (Nat.pow_le_pow_left hR _)
    _ = (6*J)^200*b^27 := by ring
    _ ≤ (6*J)^200*((2*v)^4)^27 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hV _)
    _ = ((6*J)^200*2^108)*v^108 := by rw [← pow_mul (2*v) 4 27, mul_pow (2 : ℕ) v, mul_assoc]
    _ ≤ v^92*v^108 := Nat.mul_le_mul_right _ hJ
    _ = _ := by rw [← pow_add]

set_option maxHeartbeats 850000 in
theorem eventual (J d : ℕ) (hd : 1 ≤ d) :
    ∀ᶠ b : ℕ in atTop, ∀ R v : ℕ, R^8 ≤ J^8*b → b < (v+1)^4 →
      2*M b*R ≤ n b ∧ 2*(M b+1)*R ≤ v ∧ 512*(n b)^2 ≤ b/d := by
  let t := max ((4*J)^200) (131072*d)
  let u := (6*J)^200*2^108
  filter_upwards [eventually_ge_atTop (2^14 : ℕ), eventually_ge_atTop ((t+1)^7),
    eventually_ge_atTop ((u+1)^4)] with b hb hbN hbV
  intro R v hR hv
  obtain ⟨_, _, _, _, _, _, hn, _, _⟩ := sizes hb
  have ht : t < n b := by
    apply lt_of_not_ge
    intro ht'
    exact hn.not_ge ((Nat.pow_le_pow_left (ht'.trans (Nat.le_succ t)) 7).trans hbN)
  have hu : u < v := by
    apply lt_of_not_ge
    intro hu'
    exact hv.not_ge ((Nat.pow_le_pow_left (Nat.add_le_add_right hu' 1) 4).trans hbV)
  have hJ : (4*J)^200 ≤ (n b)^11 :=
    ((show (4*J)^200 ≤ t from le_max_left _ _).trans ht.le).trans
      (Nat.le_self_pow (by decide : 11 ≠ 0) _)
  have hD : 131072*d ≤ (n b)^5 :=
    ((show 131072*d ≤ t from le_max_right _ _).trans ht.le).trans
      (Nat.le_self_pow (by decide : 5 ≠ 0) _)
  have hU : (6*J)^200*2^108 ≤ v^92 := hu.le.trans (Nat.le_self_pow (by decide : 92 ≠ 0) _)
  exact ⟨dominates hb hR hJ, padding hb hR (by omega) hv hU, space hb hd hD⟩

end FiveCycle.MinorScale
end

/- Upstream section MinorTarget. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorTarget

open Filter FiveCycle.MinorArray FiveCycle.MinorCell FiveCycle.MinorMask FiveCycle.MinorFill
open FiveCycle.PairTags FiveCycle.BandFamily FiveCycle.BandGrid FiveCycle.TagChoice FiveCycle.MinorPower

set_option maxHeartbeats 850000 in
def width (b : ℕ) := M b - 1

set_option maxHeartbeats 850000 in
def Signed (b y L V : ℕ) (I : Finset ℕ) (P : ℕ → Finset ℕ)
    (S T : Finset ℕ) (D B : ℕ → ℝ) (F : Tests I P (width b+1))
    (r : ℕ → Tags I P) : Prop :=
  ∀ i ∈ Finset.range b, ‖MinorLayer.sum b (2^y) (tags I P y)
      (coeff S T D B (MinorPieces.piece F r i))‖ ≤ 238*(L:ℝ)*V*↑(2^y:ℕ)/b^16

set_option maxHeartbeats 850000 in
def Need (J : ℕ) : Prop := ∀ᶠ b : ℕ in atTop,
  ∀ I P, Family J b I P → ∀ y, (tags I P y).Nonempty →
  ∀ N k v L V S T D B, Box b N k v y L V S T D B →
    2*M b*MinorBand.R J b I ≤ n b → 2*(M b+1)*MinorBand.R J b I ≤ v →
    512*(n b)^2 ≤ k →
    ∃ F : Tests I P (width b+1), Safe F b (2^v) ∧
      ∀ r : ℕ → Tags I P, (∀ a ∈ tags I P y, product (r a) = a) →
        Signed b y L V I P S T D B F r

set_option maxHeartbeats 850000 in
theorem bound {J : ℕ} (h : Need J) : MinorGoal.Bound J := by
  intro d hd
  filter_upwards [h,MinorScale.eventual J d (by omega),MinorBand.prime_lower J 222,
    BandGrid.grows J 244,eventually_ge_atTop (2^14+3*J)] with b he hsc hp hg hb
  intro I P hf y ha N v L V S T D B hx
  have hr := MinorBand.bounds (by omega : 0 < b) (by omega) hf
  obtain ⟨hl,hu,hs⟩ := hsc _ _ hr hx.vhigh
  obtain ⟨F,hF,hg'⟩ := he I P hf y ha N _ v L V S T D B hx hl hu hs
  obtain ⟨r,hrr⟩ := MinorFill.select ha
  have hm := (sizes (by omega : 2^14 ≤ b)).2.1
  have hmb : width b ≤ b := (Nat.sub_le _ _).trans hm
  have htb : width b * MinorBand.R J b I < b := by
    have hu' := Nat.mul_le_mul_right (MinorBand.R J b I)
      (show width b ≤ M b + 1 by unfold width; omega)
    rw [mul_assoc] at hu
    have hv := hx.vk.trans (Nat.div_le_self _ _)
    omega
  refine MinorMask.minor hx (by omega)
    (fun a h' => ⟨(PairTags.bounds hf hg y a h').2.1,(PairTags.bounds hf hg y a h').2.2.1⟩)
    ⟨MinorPieces.piece F r,?_,hg' r hrr⟩
  exact MinorPieces.cheap hx hf (by omega) (by omega) hmb htb
    (fun i hi p hp' => (hp I P hf i hi p hp').2.le) hF hg hrr

end FiveCycle.MinorTarget
end

/- Upstream section MinorFixed. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorFixed

open Filter FiveCycle.MinorArray FiveCycle.MinorCell FiveCycle.MinorFill FiveCycle.MinorTarget
open FiveCycle.PairTags FiveCycle.BandFamily FiveCycle.TagChoice FiveCycle.MinorPower FiveCycle.MinorFilter

set_option maxHeartbeats 850000 in
def tests (J b y : ℕ) {I : Finset ℕ} {P : ℕ → Finset ℕ} : Tests I P (width b+1) :=
  fun A x s => OK (MinorMenu.data J b y A) (probe x s)

set_option maxHeartbeats 850000 in
theorem safe (J : ℕ) (hJ : 1 ≤ J) : ∀ᶠ b : ℕ in atTop,
    ∀ I P, Family J b I P → ∀ y, (tags I P y).Nonempty →
    ∀ v, 2*(M b+1)*MinorBand.R J b I ≤ v →
      Safe (I:=I) (P:=P) (tests J b y) b (2^v) := by
  filter_upwards [MinorNumbers.eventual J hJ,eventually_ge_atTop (2^14+8+4*J)]
    with b he hb
  intro I P hf y hy v hv A _
  obtain ⟨hl,hu,_⟩ := sizes (by omega : 2^14 ≤ b)
  have hw : width b + 1 = M b := by unfold width; omega
  have hr := Nat.mul_le_mul_right (MinorBand.R J b I)
    (show width b+2 ≤ 2*(M b+1) by omega)
  obtain ⟨h0,h1⟩ := he I P hf y hy
  exact allowed _ (MinorMenu.legal hf hy (hr.trans hv) A)
    (MinorPrice.cost hf (by omega) (by omega) h0 h1 A)

set_option maxHeartbeats 850000 in
def Estimate (J : ℕ) : Prop := ∀ᶠ b : ℕ in atTop,
  ∀ I P, Family J b I P → ∀ y, (tags I P y).Nonempty →
  ∀ N k v L V S T D B, Box b N k v y L V S T D B →
    2*M b*MinorBand.R J b I ≤ n b → 2*(M b+1)*MinorBand.R J b I ≤ v →
    512*(n b)^2 ≤ k →
    ∀ r : ℕ → Tags I P, (∀ a ∈ tags I P y, product (r a) = a) →
      Signed b y L V I P S T D B (tests J b y) r

set_option maxHeartbeats 850000 in
theorem need {J : ℕ} (hJ : 1 ≤ J) (h : Estimate J) : Need J := by
  filter_upwards [safe J hJ,h] with b hs he
  intro I P hf y hy N k v L V S T D B hx hl hu hk
  exact ⟨tests J b y,hs I P hf y hy v hu,he I P hf y hy N k v L V S T D B hx hl hu hk⟩

end FiveCycle.MinorFixed
end

/- Upstream section MinorAngular. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorAngular

open FiveCycle.MinorVertex FiveCycle.MinorArray FiveCycle.MinorCount FiveCycle.MinorFlat FiveCycle.TagChoice
open FiveCycle.MinorFill FiveCycle.MinorPad FiveCycle.MinorCell FiveCycle.BandFamily FiveCycle.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open FiveCycle.MinorGraph FiveCycle.MinorRoot FiveCycle.MinorLine
variable {g : MinorRoot.Root} {Z n : ℕ}

set_option maxHeartbeats 850000 in
def check (J b y : ℕ) (s d : ℤ) (X : Arr I P (m+1)) (u : Vec) :=
  MinorFilter.OK (MinorMenu.data J b y X) (fun j Q => MinorLine.Bad u s d j 1 Q)

set_option maxHeartbeats 850000 in
def allow (F : Tests I P m) (x : Vertex I P m) := F x.1 (pos x).1 (pos x).2

set_option maxHeartbeats 850000 in
theorem physical (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    (J b y : ℕ) (x : Vertex I P (MinorTarget.width b+1)) (u : Vec)
    (hx : MinorFrame.act g u = (((pos x).1:ℤ),((pos x).2:ℤ))) :
    allow (MinorFixed.tests J b y) x ↔ check J b y g.2.1 g.2.2 x.1 u := by
  have hf : MinorFilter.probe (pos x).1 (pos x).2 =
      (fun j Q => MinorLine.Bad u g.2.1 g.2.2 j 1 Q) := by
    funext j Q
    exact propext (MinorLine.physical (MinorRoot.det hU hV hg)
      (congrArg Prod.fst hx) (congrArg Prod.snd hx) j 1 Q)
  unfold allow MinorFixed.tests check
  rw [hf]

set_option maxHeartbeats 850000 in
theorem test_iff (F : Tests I P (m+1)) (r : ℕ → Tags I P) (e : Edge I P m) :
    test F (r e.1.1) (r e.1.2) e.2.2 e.2.1 ↔
    allow F (left r e) ∧ allow F (right r e) := by
  simp only [test,pass,allow,left,right,rev,Prod.fst_swap,Prod.snd_swap,pos,total_fill]

end FiveCycle.MinorAngular
end

/- Upstream section MinorLabel. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorLabel

open FiveCycle.MinorVertex FiveCycle.MinorArray FiveCycle.MinorCount FiveCycle.MinorFlat FiveCycle.TagChoice
open FiveCycle.MinorFill FiveCycle.MinorPad FiveCycle.MinorCell FiveCycle.BandFamily FiveCycle.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open FiveCycle.MinorGraph FiveCycle.MinorRoot FiveCycle.MinorLine
variable {g : MinorRoot.Root} {Z n : ℕ}

set_option maxHeartbeats 850000 in
abbrev Label (I : Finset ℕ) (P : ℕ → Finset ℕ) (m : ℕ) := (ℕ × ℕ) × Draw I P m × ℤ
set_option maxHeartbeats 850000 in
abbrev Arrow (I : Finset ℕ) (P : ℕ → Finset ℕ) (m : ℕ) := Label I P m × Vec × Vec

set_option maxHeartbeats 850000 in
def source (r : ℕ → Tags I P) (a : Arrow I P m) : Arr I P (m+1) × Vec :=
  (fill a.1.2.1.1 a.1.2.1.2 (r a.1.1.2),a.2.1)
set_option maxHeartbeats 850000 in
def target (r : ℕ → Tags I P) (a : Arrow I P m) : Arr I P (m+1) × Vec :=
  (fill a.1.2.1.1 a.1.2.1.2 (r a.1.1.1),a.2.2)

set_option maxHeartbeats 850000 in
def shape (r : ℕ → Tags I P) (i : ℕ) (a : Arrow I P m) :=
  Nat.log 2 (total a.1.2.1.2) = i ∧
  accept (r a.1.1.1) (r a.1.1.2) a.1.2.1 ∧
  MinorLine.det a.2.1 a.2.2 = (total a.1.2.1.2:ℤ) * a.1.2.2

set_option maxHeartbeats 850000 in
noncomputable def arrows (r : ℕ → Tags I P) (A : Finset ℕ) (Y i : ℕ) (C : Finset Vec) :
    Finset (Arrow I P m) :=
  ((PairOverlap.good A ×ˢ (Finset.univ ×ˢ MinorKernel.window Y)) ×ˢ (C ×ˢ C)).filter (shape r i)

set_option maxHeartbeats 850000 in
noncomputable def factor (b Y i : ℕ) (a : Arrow I P m) : ℂ :=
  rate i a.1.2.1 * MinorKernel.κ b Y (a.1.2.2-a.1.1.2+a.1.1.1)

set_option maxHeartbeats 850000 in
def point (g : Root) (x : Vertex I P m) : Vec :=
  MinorFrame.back g (((pos x).1:ℤ),((pos x).2:ℤ))

set_option maxHeartbeats 850000 in
def forward (r : ℕ → Tags I P) (g : Root) (e : Edge I P m) : Arrow I P m :=
  ((e.1,e.2.2,z e),point g (left r e),point g (right r e))

set_option maxHeartbeats 850000 in
theorem weight (r : ℕ → Tags I P) (g : Root) (b Y i : ℕ) (e : Edge I P m) :
    factor b Y i (forward r g e) = scalar b Y i e := rfl

set_option maxHeartbeats 850000 in
theorem endpoints (r : ℕ → Tags I P) (g : Root) (e : Edge I P m) :
    source r (forward r g e) = ((left r e).1,point g (left r e)) ∧
    target r (forward r g e) = ((right r e).1,point g (right r e)) := ⟨rfl,rfl⟩

end FiveCycle.MinorLabel
end

/- Upstream section MinorNear. -/
section
open scoped Classical

namespace FiveCycle.MinorNear

set_option maxHeartbeats 850000 in
abbrev Pos := ℕ × ℕ

set_option maxHeartbeats 850000 in
def det (x y : Pos) : ℤ := (x.1 : ℤ)*y.2 - (x.2 : ℤ)*y.1

set_option maxHeartbeats 850000 in
def Near (U H a : ℕ) (x y : Pos) : Prop :=
  U^2*(det x y).natAbs ≤ 2*a*H*x.1*y.1

set_option maxHeartbeats 850000 in
theorem one {U H : ℕ} {x y : Pos} (hx : U ≤ x.1) (hy : U ≤ y.1)
    (hd : (det x y).natAbs ≤ 2*H) : Near U H 1 x y := by
  unfold Near
  calc
    _ ≤ (U*U)*(2*H) := by rw [pow_two]; exact Nat.mul_le_mul_left _ hd
    _ ≤ (x.1*y.1)*(2*H) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hx hy)
    _ = _ := by ring

set_option maxHeartbeats 850000 in
theorem add {U H a b : ℕ} {x y z : Pos} (hy : 0 < y.1)
    (hxy : Near U H a x y) (hyz : Near U H b y z) : Near U H (a+b) x z := by
  have he : (y.1 : ℤ)*det x z = (z.1 : ℤ)*det x y + (x.1 : ℤ)*det y z := by
    unfold det
    ring
  have ht : y.1*(det x z).natAbs ≤ z.1*(det x y).natAbs + x.1*(det y z).natAbs := by
    have hh := Int.natAbs_add_le ((z.1 : ℤ)*det x y) ((x.1 : ℤ)*det y z)
    rw [← he] at hh
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using hh
  unfold Near at hxy hyz ⊢
  apply Nat.le_of_mul_le_mul_left _ hy
  calc
    _ = U^2*(y.1*(det x z).natAbs) := by ring
    _ ≤ U^2*(z.1*(det x y).natAbs + x.1*(det y z).natAbs) := Nat.mul_le_mul_left _ ht
    _ = z.1*(U^2*(det x y).natAbs) + x.1*(U^2*(det y z).natAbs) := by ring
    _ ≤ z.1*(2*a*H*x.1*y.1) + x.1*(2*b*H*y.1*z.1) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hxy) (Nat.mul_le_mul_left _ hyz)
    _ = _ := by ring

set_option maxHeartbeats 850000 in
private theorem recover {U : ℕ} {x y z : Pos} (hx : 0 < x.1) (hc : x.1.Coprime x.2)
    (hy : U ≤ y.1) (hz : U ≤ z.1) (he : det x y = det x z)
    (hd : (y.1-U)/x.1 = (z.1-U)/x.1) : y = z := by
  have hm : y.1-U ≡ z.1-U [MOD x.1] := by
    apply Nat.ModEq.cancel_left_of_coprime hc
    apply Nat.modEq_iff_dvd.mpr
    use (z.2 : ℤ) - y.2
    unfold det at he
    push_cast [Nat.cast_sub hy, Nat.cast_sub hz]
    linear_combination he
  have hv := Nat.mod_add_div (y.1-U) x.1
  rw [show (y.1-U) % x.1 = (z.1-U) % x.1 from hm, hd, Nat.mod_add_div] at hv
  have h₁ : y.1 = z.1 := by omega
  have hi : (x.1 : ℤ)*y.2 = (x.1 : ℤ)*z.2 := by
    unfold det at he
    rw [h₁] at he
    exact sub_left_inj.mp he
  exact Prod.ext h₁ (Nat.eq_of_mul_eq_mul_left hx (by exact_mod_cast hi))

set_option maxHeartbeats 850000 in
theorem card (U H q : ℕ) (x : Pos) (S : Finset Pos)
    (hU : 0 < U) (hc : x.1.Coprime x.2) (hx : U ≤ x.1 ∧ x.1 ≤ 16*U)
    (hS : ∀ y ∈ S, U ≤ y.1 ∧ y.1 ≤ 16*U ∧ Near U H q x y) :
    S.card ≤ 16*(1024*q*H+1) := by
  let B := 512*q*H
  let T := (Finset.Icc (-(B : ℤ)) (B : ℤ)) ×ˢ Finset.range 16
  let enc (y : Pos) := (det x y, (y.1-U)/x.1)
  have hxpos := hU.trans_le hx.1
  have hmap (y : Pos) (hy : y ∈ S) : enc y ∈ T := by
    obtain ⟨hl, hh, hn⟩ := hS y hy
    have hbound : (det x y).natAbs ≤ B := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < U^2 from Nat.pow_pos hU)
      calc
        _ ≤ 2*q*H*x.1*y.1 := hn
        _ ≤ 2*q*H*(16*U)*(16*U) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hx.2) hh
        _ = _ := by unfold B; ring
    have habs : |det x y| ≤ (B : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hbound
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp habs), ?_⟩
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hxpos).mpr
    have hu := hx.1
    omega
  have hinj : Set.InjOn enc (↑S : Set Pos) := by
    intro y hy z hz he
    exact recover hxpos hc (hS y hy).1 (hS z hz).1
      (congrArg Prod.fst he) (congrArg Prod.snd he)
  have hI : (Finset.Icc (-(B : ℤ)) (B : ℤ)).card = 2*B+1 := by
    rw [Int.card_Icc]
    omega
  calc
    S.card ≤ T.card := Finset.card_le_card_of_injOn enc hmap hinj
    _ = (2*B+1)*16 := by
      dsimp only [T]
      rw [Finset.card_product, Finset.card_range, hI]
    _ = _ := by unfold B; ring

end FiveCycle.MinorNear
end

/- Upstream section MinorSupport. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorSupport

open FiveCycle.MinorAction FiveCycle.MinorNear
variable {α : Type} {E : Finset α} {K : α → α → ℂ} {P : α → Pos} {U H : ℕ}

set_option maxHeartbeats 850000 in
noncomputable def fibre (P : α → Pos) (p : Pos) (x : α) : ℂ := if P x = p then 1 else 0

set_option maxHeartbeats 850000 in
noncomputable def rows (E : Finset α) (K : α → α → ℂ) (P : α → Pos) (q : ℕ) (x : α) : Finset Pos :=
  (E.image P).filter fun p => (act E K)^[q] (fibre P p) x ≠ 0

set_option maxHeartbeats 850000 in
structure Geometry (E : Finset α) (K : α → α → ℂ) (P : α → Pos) (U H : ℕ) : Prop where
  pos : 0 < U
  range : ∀ x ∈ E, U ≤ (P x).1 ∧ (P x).1 ≤ 16*U
  prim : ∀ x ∈ E, (P x).1.Coprime (P x).2
  step : ∀ x ∈ E, ∀ y ∈ E, K x y ≠ 0 → (det (P x) (P y)).natAbs ≤ 2*H

set_option maxHeartbeats 850000 in
theorem expand {f : α → ℂ} {F : Pos → ℂ} (hf : ∀ x ∈ E, f x = F (P x))
    (K : α → α → ℂ) (q : ℕ) (x : α) (hx : x ∈ E) :
    (act E K)^[q] f x =
      ∑ p ∈ E.image P, F p * (act E K)^[q] (fibre P p) x := by
  induction q generalizing x with
  | zero =>
    simp [fibre,hf x hx,Finset.mem_image_of_mem P hx]
  | succ q ih =>
    simp only [Function.iterate_succ_apply',act]
    rw [Finset.sum_congr (s₂:=E) rfl (fun y hy => congrArg (K x y * ·) (ih y hy))]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _

set_option maxHeartbeats 850000 in
theorem near (h : Geometry E K P U H) {p : Pos} (q : ℕ) (x : α) (hx : x ∈ E)
    (hn : (act E K)^[q] (fibre P p) x ≠ 0) : Near U H q (P x) p := by
  induction q generalizing x with
  | zero =>
    have he : P x = p := by by_contra hh; simp [fibre,hh] at hn
    rw [← he]
    simp [Near,det,mul_comm]
  | succ q ih =>
    rw [Function.iterate_succ_apply',act] at hn
    obtain ⟨y,hy,hxy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨hab,hc⟩ := mul_ne_zero_iff.mp hxy
    rw [add_comm]
    exact MinorNear.add (h.pos.trans_le (h.range y hy).1)
      (one (h.range x hx).1 (h.range y hy).1 (h.step x hx y hy hab)) (ih y hy hc)

set_option maxHeartbeats 850000 in
theorem card (h : Geometry E K P U H) (q : ℕ) (x : α) (hx : x ∈ E) :
    (rows E K P q x).card ≤ 16*(1024*q*H+1) := by
  refine MinorNear.card U H q (P x) _ h.pos (h.prim x hx) (h.range x hx) ?_
  intro p hp
  obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hp
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hm
  exact ⟨(h.range y hy).1,(h.range y hy).2,near h q x hx hn⟩

end FiveCycle.MinorSupport
end

/- Upstream section MinorGeometry. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorGeometry

open FiveCycle.MinorVertex FiveCycle.MinorArray FiveCycle.MinorCount FiveCycle.MinorFlat FiveCycle.TagChoice
open FiveCycle.MinorFill FiveCycle.MinorPad FiveCycle.MinorCell FiveCycle.BandFamily FiveCycle.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open FiveCycle.MinorGraph

set_option maxHeartbeats 850000 in
theorem position (hr : ∀ a ∈ A, product (r a) = a) {e : Edge I P m}
    (he : e ∈ edges F r Y i A S T) :
    pos (left r e) = (total e.2.2.2 * e.1.2 * e.2.1.1.1,e.2.1.2.2) := by
  have hc := (Finset.mem_product.mp (Finset.mem_filter.mp
    (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1).1).2
  simp only [pos,left,total_fill,hr _ hc]

set_option maxHeartbeats 850000 in
theorem determinant (hr : ∀ a ∈ A, product (r a) = a) {e : Edge I P m}
    (he : e ∈ edges F r Y i A S T) :
    MinorNear.det (pos (left r e)) (pos (right r e)) = (total e.2.2.2:ℤ)*z e := by
  rw [right,position hr he,position hr (reverse_mem e he)]
  simp only [MinorNear.det,rev,Prod.fst_swap,Prod.snd_swap,z,det,ArcGate.t,Nat.cast_mul]
  ring

set_option maxHeartbeats 850000 in
theorem dyad (hf : Family J b I P) {e : Edge I P m}
    (he : e ∈ edges F r Y i A S T) :
    2^i ≤ total e.2.2.2 ∧ total e.2.2.2 < 2*2^i := by
  have hl := (Finset.mem_filter.mp he).2.2.1
  rw [← hl,← pow_succ']
  exact ⟨Nat.pow_log_le_self _ (MinorPieces.size hf _).1.ne',
    Nat.lt_pow_succ_log_self (by decide) _⟩

set_option maxHeartbeats 850000 in
theorem geometry (hf : Family J b I P) (hr : ∀ a ∈ A, product (r a) = a) (hu : 0 < U)
    (F : Tests I P (m+1)) (Y i L V : ℕ) (S T : Finset ℕ) :
    MinorSupport.Geometry (vertices I P (m+1) U L V) (K F r b Y i A S T) pos U (2^i*Y) := by
  refine ⟨hu,fun x hx => (Finset.mem_filter.mp hx).2.2.2,
    fun x hx => (Finset.mem_filter.mp hx).2.2.1,?_⟩
  intro x _ y _ hxy
  unfold K at hxy
  obtain ⟨e,he,rfl,rfl⟩ := MinorPush.edge _ _ _ _ hxy
  rw [determinant hr he,Int.natAbs_mul,Int.natAbs_natCast,← mul_assoc]
  have hz : |z e| ≤ (Y:ℤ) := abs_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp he).2.1)
  rw [← Int.natCast_natAbs] at hz
  exact Nat.mul_le_mul (dyad hf he).2.le (by exact_mod_cast hz)

end FiveCycle.MinorGeometry
end

/- Upstream section MinorWord. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorWord

open FiveCycle.MinorAction FiveCycle.MinorPush
open scoped ComplexConjugate
variable {α β : Type} {E : Finset α} {R : Finset β} {s t : β → α} {n : ℕ}

set_option maxHeartbeats 850000 in
abbrev Word (β : Type) (n : ℕ) := Fin (n+1) → β
set_option maxHeartbeats 850000 in
def start (s : β → α) (p : Word β n) := s (p 0)
set_option maxHeartbeats 850000 in
def stop (t : β → α) (p : Word β n) := t (p (Fin.last n))
set_option maxHeartbeats 850000 in
noncomputable def coeff (k : β → ℂ) (p : Word β n) := ∏ i, k (p i)

set_option maxHeartbeats 850000 in
noncomputable def usable (E : Finset α) (R : Finset β) (s t : β → α) :=
  R.filter fun e => s e ∈ E ∧ t e ∈ E

set_option maxHeartbeats 850000 in
noncomputable def paths (E : Finset α) (R : Finset β) (s t : β → α) (n : ℕ) :
    Finset (Word β n) :=
  (Fintype.piFinset (fun _ => usable E R s t)).filter fun p =>
    ∀ i : Fin n, t (p i.castSucc) = s (p i.succ)

set_option maxHeartbeats 850000 in
theorem row (k : β → ℂ) (f : α → ℂ) {x : α} (hx : x ∈ E) :
    act E (kernel R s t k) f x =
      ∑ e ∈ usable E R s t, if s e = x then k e*f (t e) else 0 := by
  simp only [act,kernel,Finset.sum_mul,usable,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hs : s e = x
  · simp [hs,hx,ite_mul]
  simp [hs]

set_option maxHeartbeats 850000 in
theorem mem_path {p : Word β n} : p ∈ paths E R s t n ↔
    (∀ i, p i ∈ usable E R s t) ∧ ∀ i : Fin n, t (p i.castSucc) = s (p i.succ) := by
  simp only [paths,Finset.mem_filter,Fintype.mem_piFinset]

set_option maxHeartbeats 850000 in
theorem sum_one (g : Word β 0 → ℂ) :
    (∑ p ∈ paths E R s t 0, g p) = ∑ e ∈ usable E R s t, g (fun _ => e) := by
  symm
  refine Finset.sum_bij' (fun e _ _ => e) (fun p _ => p 0)
    (fun e he => mem_path.mpr ⟨fun _ => he,fun i => Fin.elim0 i⟩)
    (fun p hp => (mem_path.mp hp).1 0) (fun _ _ => rfl) ?_ (fun _ _ => rfl)
  intro p _
  funext i
  exact congrArg p (by omega)

set_option maxHeartbeats 850000 in
theorem sum_succ (g : Word β (n+1) → ℂ) :
    (∑ p ∈ paths E R s t (n+1), g p) =
      ∑ e ∈ usable E R s t, ∑ p ∈ paths E R s t n,
        if t e = start s p then g (Fin.cons e p) else 0 := by
  let A := ((usable E R s t) ×ˢ (paths E R s t n)).filter fun z => t z.1 = start s z.2
  have hh : (∑ z ∈ A, g (Fin.cons z.1 z.2)) =
      ∑ e ∈ usable E R s t, ∑ p ∈ paths E R s t n,
        if t e = start s p then g (Fin.cons e p) else 0 := by
    rw [Finset.sum_filter,Finset.sum_product]
  refine Eq.trans ?_ hh
  symm
  refine Finset.sum_bij' (fun z _ => Fin.cons z.1 z.2) (fun p _ => (p 0,fun i => p i.succ))
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    obtain ⟨hz',ha⟩ := Finset.mem_filter.mp hz
    obtain ⟨he,hp⟩ := Finset.mem_product.mp hz'
    obtain ⟨hi,hj⟩ := mem_path.mp hp
    refine mem_path.mpr ⟨?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using he
      | succ j => simpa using hi j
    intro i
    cases i using Fin.cases with
    | zero => simpa [start] using ha
    | succ j => simpa using hj j
  · intro p hp
    obtain ⟨hi,hj⟩ := mem_path.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi 0,mem_path.mpr
      ⟨fun i => hi i.succ,fun i => hj i.succ⟩⟩,hj 0⟩
  · intro z _
    refine Prod.ext ?_ ?_
    · simp
    funext j
    simp
  intro p _
  funext i
  cases i using Fin.cases <;> simp

end FiveCycle.MinorWord
end

/- Upstream section MinorFrameBox. -/
section
open FiveCycle.MinorRoot FiveCycle.MinorFrame

namespace FiveCycle.MinorFrameBox

set_option maxHeartbeats 850000 in
theorem coords {U V D : ℕ} {g : Root} (hU : 0 < U) (hV : 0 < V)
    (hg : g ∈ roots U V) (x : ℕ × ℕ) (hx : x.2 ≤ 2*V)
    (hdet : (MinorNear.det (g.1,g.2.1) x).natAbs ≤ D) :
    (back g ((x.1:ℤ),(x.2:ℤ))).1.natAbs ≤ D+2 ∧
      (back g ((x.1:ℤ),(x.2:ℤ))).2.natAbs ≤ D+2 := by
  let w := back g ((x.1:ℤ),(x.2:ℤ))
  obtain ⟨hrange, hd, _⟩ := Finset.mem_filter.mp hg
  have hs := (Finset.mem_Ioc.mp (Finset.mem_product.mp (Finset.mem_product.mp hrange).2).1).1
  have hact : act g w = ((x.1:ℤ),(x.2:ℤ)) := act_back hU hV hg _
  have hrow := congrArg (fun z : MinorLine.Vec => z.2) hact
  change (g.2.1:ℤ)*w.1 + (g.2.2:ℤ)*w.2 = (x.2:ℤ) at hrow
  have hw₂ : w.2 = MinorNear.det (g.1,g.2.1) x := by
    dsimp [w, back, MinorNear.det]
    ring
  have hb₂ : w.2.natAbs ≤ D := by rwa [hw₂]
  have he : (g.2.1:ℤ)*w.1 = (x.2:ℤ) + (-(g.2.2:ℤ))*w.2 := by
    linear_combination hrow
  have htri : g.2.1*w.1.natAbs ≤ x.2 + g.2.2*w.2.natAbs := by
    have ht := Int.natAbs_add_le (x.2:ℤ) ((-(g.2.2:ℤ))*w.2)
    rw [← he] at ht
    simpa only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_neg] using ht
  refine ⟨?_, hb₂.trans (by omega)⟩
  apply Nat.le_of_mul_le_mul_left _ (hV.trans hs)
  calc
    _ ≤ x.2 + g.2.2*w.2.natAbs := htri
    _ ≤ 2*g.2.1 + g.2.1*D :=
      Nat.add_le_add (hx.trans (Nat.mul_le_mul_left _ hs.le)) (Nat.mul_le_mul hd.le hb₂)
    _ = _ := by ring

set_option maxHeartbeats 850000 in
theorem short {V H q : ℕ} (x y : ℕ × ℕ) (hv : 0 < V)
    (hx : x.2 ≤ 2*V) (hy : y.2 ≤ 2*V)
    (hn : MinorNear.Near V H q x.swap y.swap) : (MinorNear.det y x).natAbs ≤ 8*q*H := by
  have he : MinorNear.det x.swap y.swap = MinorNear.det y x := by
    dsimp [MinorNear.det, Prod.swap]
    ring
  unfold MinorNear.Near at hn
  rw [he] at hn
  apply Nat.le_of_mul_le_mul_left _ (show 0 < V^2 from Nat.pow_pos hv)
  calc
    _ ≤ 2*q*H*x.2*y.2 := hn
    _ ≤ 2*q*H*(2*V)*(2*V) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hx) hy
    _ = _ := by ring

end FiveCycle.MinorFrameBox
end
