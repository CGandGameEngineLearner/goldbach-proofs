import Conjectures.Cuts.Refute6c680ab9592b8aa72db0d867.Part027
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
Adapted from the Mikhail Ivanov formal Baillie–PSW proof.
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

/- Adapted from BPSW.DyadLoss in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.DyadLoss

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

end BPSW.DyadLoss
end

/- Adapted from BPSW.DyadDegree in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open Filter BPSW.WideLate

namespace BPSW.DyadDegree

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

end BPSW.DyadDegree
end

/- Adapted from BPSW.DyadGoal in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.DyadGoal

open Filter BPSW.WideLate BPSW.DyadPhase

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

set_option maxHeartbeats 850000 in
theorem not_correct_ss (h : Count) (hm : SignedGoal.Minor) :
    ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement :=
  WideGoal.not_correct_ss (dyadic h) hm

end BPSW.DyadGoal
end

/- Adapted from BPSW.DyadFixed in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.DyadFixed

open Filter BPSW.WideLate BPSW.DyadPhase BPSW.DyadGoal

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

set_option maxHeartbeats 850000 in
theorem not_correct_ss (h : Count) (hm : SignedGoal.Minor) :
    ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement :=
  WideGoal.not_correct_ss (dyadic h) hm

end BPSW.DyadFixed
end

/- Adapted from BPSW.MomentGoal in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MomentGoal

open BPSW.MomentGrid BPSW.DyadPhase BPSW.DyadGoal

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

set_option maxHeartbeats 850000 in
theorem not_correct_ss (h : Bound) (hm : SignedGoal.Minor) :
    ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement :=
  DyadFixed.not_correct_ss (reduce h) hm

end BPSW.MomentGoal
end

/- Adapted from BPSW.MomentRoot in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MomentRoot

open BPSW.MomentGrid BPSW.MomentMass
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

set_option maxHeartbeats 850000 in
theorem not_correct_ss (he : Estimate) (hm : SignedGoal.Minor) :
    ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement :=
  MomentGoal.not_correct_ss (reduce he) hm

end BPSW.MomentRoot
end

/- Adapted from BPSW.MarkLength in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.MarkLength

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

end BPSW.MarkLength
end

/- Adapted from BPSW.MomentClosure in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MomentClosure

open BPSW.MomentGrid BPSW.MomentMass BPSW.MomentInduction BPSW.MarkLength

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

set_option maxHeartbeats 850000 in
theorem not_correct_ss (hm : SignedGoal.Minor) :
    ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement :=
  SignedGoal.not_correct_ss slot hm

end BPSW.MomentClosure
end

/- Adapted from BPSW.MinorGoal in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorGoal

open Filter BPSW.MassBox BPSW.MassData BPSW.MassRamp BPSW.BandFamily BPSW.BoxDyadic
open BPSW.SlotCut BPSW.MinorCell BPSW.StairGrid BPSW.PairTags BPSW.StairPartition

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
theorem minor (h : Bound J) (hj : 4 ∣ J) (hJ : 1 ≤ J) : SignedGoal.Minor := by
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

set_option maxHeartbeats 850000 in
theorem not_correct_ss (h : Bound J) (hj : 4 ∣ J) (hJ : 1 ≤ J) :
    ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement :=
  MomentClosure.not_correct_ss (minor h hj hJ)

end BPSW.MinorGoal
end

/- Adapted from BPSW.MinorPower in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.MinorPower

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

end BPSW.MinorPower
end

/- Adapted from BPSW.MinorScale in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open Filter BPSW.MinorPower

namespace BPSW.MinorScale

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

end BPSW.MinorScale
end

/- Adapted from BPSW.MinorTarget in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorTarget

open Filter BPSW.MinorArray BPSW.MinorCell BPSW.MinorMask BPSW.MinorFill
open BPSW.PairTags BPSW.BandFamily BPSW.BandGrid BPSW.TagChoice BPSW.MinorPower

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

set_option maxHeartbeats 850000 in
theorem not_correct_ss (h : Need 8000) :
    ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement :=
  MinorGoal.not_correct_ss (bound h) ⟨2000,rfl⟩ (by decide)

end BPSW.MinorTarget
end

/- Adapted from BPSW.MinorFixed in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorFixed

open Filter BPSW.MinorArray BPSW.MinorCell BPSW.MinorFill BPSW.MinorTarget
open BPSW.PairTags BPSW.BandFamily BPSW.TagChoice BPSW.MinorPower BPSW.MinorFilter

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

set_option maxHeartbeats 850000 in
theorem not_correct_ss (h : Estimate 8000) :
    ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement :=
  MinorTarget.not_correct_ss (need (by decide) h)

end BPSW.MinorFixed
end

/- Adapted from BPSW.MinorAngular in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorAngular

open BPSW.MinorVertex BPSW.MinorArray BPSW.MinorCount BPSW.MinorFlat BPSW.TagChoice
open BPSW.MinorFill BPSW.MinorPad BPSW.MinorCell BPSW.BandFamily BPSW.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open BPSW.MinorGraph BPSW.MinorRoot BPSW.MinorLine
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

end BPSW.MinorAngular
end

/- Adapted from BPSW.MinorLabel in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorLabel

open BPSW.MinorVertex BPSW.MinorArray BPSW.MinorCount BPSW.MinorFlat BPSW.TagChoice
open BPSW.MinorFill BPSW.MinorPad BPSW.MinorCell BPSW.BandFamily BPSW.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open BPSW.MinorGraph BPSW.MinorRoot BPSW.MinorLine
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

end BPSW.MinorLabel
end

/- Adapted from BPSW.MinorNear in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped Classical

namespace BPSW.MinorNear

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

end BPSW.MinorNear
end

/- Adapted from BPSW.MinorSupport in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorSupport

open BPSW.MinorAction BPSW.MinorNear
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

end BPSW.MinorSupport
end

/- Adapted from BPSW.MinorGeometry in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorGeometry

open BPSW.MinorVertex BPSW.MinorArray BPSW.MinorCount BPSW.MinorFlat BPSW.TagChoice
open BPSW.MinorFill BPSW.MinorPad BPSW.MinorCell BPSW.BandFamily BPSW.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open BPSW.MinorGraph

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

end BPSW.MinorGeometry
end

/- Adapted from BPSW.MinorWord in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorWord

open BPSW.MinorAction BPSW.MinorPush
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

end BPSW.MinorWord
end

/- Adapted from BPSW.MinorFrameBox in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open BPSW.MinorRoot BPSW.MinorFrame

namespace BPSW.MinorFrameBox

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

end BPSW.MinorFrameBox
end

/- Adapted from BPSW.MinorWalkNear in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped Classical
open BPSW.MinorWord

namespace BPSW.MinorWalkNear

set_option maxHeartbeats 850000 in
private theorem enlarge {V H a b : ℕ} {x y : ℕ × ℕ} (hab : a ≤ b)
    (h : MinorNear.Near V H a x y) : MinorNear.Near V H b x y := by
  unfold MinorNear.Near at h ⊢
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hab))))

set_option maxHeartbeats 850000 in
private theorem near_self (V H a : ℕ) (x : ℕ × ℕ) : MinorNear.Near V H a x x := by
  have hz : MinorNear.det x x = 0 := by unfold MinorNear.det; ring
  simp [MinorNear.Near, hz]

variable {α β : Type} {E : Finset α} {R : Finset β} {s t : β → α}
variable {P : α → ℕ × ℕ} {V H n : ℕ}

set_option maxHeartbeats 850000 in
private theorem edge (hv' : ∀ x ∈ E, V < (P x).2 ∧ (P x).2 ≤ 2*V)
    (he : ∀ e ∈ usable E R s t, (MinorNear.det (P (s e)) (P (t e))).natAbs ≤ 2*H)
    {e : β} (hu : e ∈ usable E R s t) :
    MinorNear.Near V H 1 (P (s e)).swap (P (t e)).swap := by
  obtain ⟨_, hs, ht⟩ := Finset.mem_filter.mp hu
  have hswap : MinorNear.det (P (s e)).swap (P (t e)).swap = -MinorNear.det (P (s e)) (P (t e)) := by
    dsimp [MinorNear.det, Prod.swap]
    ring
  refine MinorNear.one (hv' _ hs).1.le (hv' _ ht).1.le ?_
  rw [hswap, Int.natAbs_neg]
  exact he _ hu

set_option maxHeartbeats 850000 in
theorem near (hv : 0 < V) (hv' : ∀ x ∈ E, V < (P x).2 ∧ (P x).2 ≤ 2*V)
    (he : ∀ e ∈ usable E R s t, (MinorNear.det (P (s e)) (P (t e))).natAbs ≤ 2*H)
    (p : Word β n) (hp : p ∈ paths E R s t n) (i : Fin (n+1)) :
    MinorNear.Near V H (n+1) (P (s (p i))).swap (P (stop t p)).swap ∧
      MinorNear.Near V H (n+1) (P (t (p i))).swap (P (stop t p)).swap := by
  induction n with
  | zero =>
      have hi : i = 0 := by omega
      subst i
      exact ⟨edge hv' he ((mem_path.mp hp).1 0), near_self _ _ _ _⟩
  | succ n ih =>
      obtain ⟨huse, hjoin⟩ := mem_path.mp hp
      let tail : Word β n := fun i => p i.succ
      have htail : tail ∈ paths E R s t n :=
        mem_path.mpr ⟨fun i => huse i.succ, fun i => hjoin i.succ⟩
      have hstop : stop t tail = stop t p := rfl
      cases i using Fin.cases with
      | zero =>
          have hj : t (p 0) = s (tail 0) := hjoin 0
          have ht := (ih tail htail 0).1
          rw [← hj, hstop] at ht
          have hmem := (Finset.mem_filter.mp (huse 0)).2.2
          have hmid : 0 < (P (t (p 0))).swap.1 := hv.trans (hv' _ hmem).1
          have hc := MinorNear.add hmid (edge hv' he (huse 0)) ht
          rw [show 1+(n+1) = n+1+1 by omega] at hc
          exact ⟨hc, enlarge (Nat.le_succ _) ht⟩
      | succ i =>
          have htailNear := ih tail htail i
          rw [hstop] at htailNear
          exact ⟨enlarge (Nat.le_succ _) htailNear.1, enlarge (Nat.le_succ _) htailNear.2⟩

set_option maxHeartbeats 850000 in
theorem bound (hv : 0 < V) (hv' : ∀ x ∈ E, V < (P x).2 ∧ (P x).2 ≤ 2*V)
    (he : ∀ e ∈ usable E R s t, (MinorNear.det (P (s e)) (P (t e))).natAbs ≤ 2*H)
    (p : Word β n) (hp : p ∈ paths E R s t n) (i : Fin (n+1)) :
    (MinorNear.det (P (stop t p)) (P (s (p i)))).natAbs ≤ 8*(n+1)*H ∧
      (MinorNear.det (P (stop t p)) (P (t (p i)))).natAbs ≤ 8*(n+1)*H := by
  have hu := (mem_path.mp hp).1
  obtain ⟨_, hs, ht⟩ := Finset.mem_filter.mp (hu i)
  have he' : stop t p ∈ E := (Finset.mem_filter.mp (hu (Fin.last n))).2.2
  obtain ⟨hstart, hend⟩ := near hv hv' he p hp i
  exact ⟨MinorFrameBox.short _ _ hv (hv' _ hs).2 (hv' _ he').2 hstart,
    MinorFrameBox.short _ _ hv (hv' _ ht).2 (hv' _ he').2 hend⟩

end BPSW.MinorWalkNear
end

/- Adapted from BPSW.MinorPath in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorPath

open BPSW.MinorAction BPSW.MinorPush
open scoped ComplexConjugate
variable {α β : Type} {E : Finset α} {R : Finset β} {s t : β → α} {n : ℕ}
open BPSW.MinorWord

set_option maxHeartbeats 850000 in
theorem start_mem {p : Word β n} (hp : p ∈ paths E R s t n) : start s p ∈ E :=
  (Finset.mem_filter.mp ((mem_path.mp hp).1 0)).2.1

set_option maxHeartbeats 850000 in
theorem stop_mem {p : Word β n} (hp : p ∈ paths E R s t n) : stop t p ∈ E :=
  (Finset.mem_filter.mp ((mem_path.mp hp).1 (Fin.last n))).2.2

set_option maxHeartbeats 850000 in
theorem iterate (k : β → ℂ) (f : α → ℂ) (n : ℕ) {x : α} (hx : x ∈ E) :
    (act E (kernel R s t k))^[n+1] f x =
    ∑ p ∈ paths E R s t n, if start s p = x then coeff k p * f (stop t p) else 0 := by
  induction n generalizing x with
  | zero =>
    rw [Function.iterate_one,row k f hx,sum_one]
    simp [start,stop,coeff]
  | succ n ih =>
    rw [Function.iterate_succ_apply',row _ _ hx,sum_succ]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [ih (Finset.mem_filter.mp he).2.2]
    by_cases hs : s e = x
    · rw [if_pos hs,Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases ht : t e = start s p
      · rw [if_pos ht,if_pos ht.symm]
        simp [start,stop,coeff,Fin.prod_univ_succ,hs,mul_assoc]
      rw [if_neg ht,if_neg (Ne.symm ht),mul_zero]
    simp [start,hs]

end BPSW.MinorPath
end

/- Adapted from BPSW.MinorDoubling in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorDoubling

open BPSW.MinorAction
variable {α : Type} {E : Finset α} {K : α → α → ℂ} {w C : ℝ} {f g : α → ℂ}

set_option maxHeartbeats 850000 in
theorem iterate (h : MinorAction.Symm E K) (hw : 0 ≤ w) (hc : 0 < C)
    (hf : energy E w f ≤ C) (j : ℕ) :
    energy E w (act E K f)^(2^j)*C ≤ C^(2^j)*energy E w ((act E K)^[2^j] f) := by
  induction j with
  | zero => simp [mul_comm]
  | succ j ih =>
    let q := 2^j
    have hh := (double h hw f q).trans
      (mul_le_mul_of_nonneg_right hf (nonneg hw _ _))
    rw [pow_succ',mul_comm 2 (2^j),pow_mul,pow_mul,mul_comm (2^j) 2]
    apply (mul_le_mul_iff_left₀ hc).mp
    calc
      _ = ((energy E w (act E K f))^q*C)^2 := by rw [mul_pow]; ring
      _ ≤ (C^q*energy E w ((act E K)^[q] f))^2 :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg (nonneg hw _ _) _) hc.le) ih _
      _ = (C^q)^2*energy E w ((act E K)^[q] f)^2 := mul_pow _ _ _
      _ ≤ (C^q)^2*(C*energy E w ((act E K)^[2*q] f)) :=
        mul_le_mul_of_nonneg_left hh (sq_nonneg _)
      _ = _ := by dsimp [q]; ring

set_option maxHeartbeats 850000 in
theorem bound (h : MinorAction.Symm E K) (hw : 0 ≤ w) (hc : 0 < C)
    (hf : energy E w f ≤ C) (hg : energy E w g ≤ C) (j : ℕ) :
    ‖form E w f (act E K g)‖^(2*2^j)*C ≤ C^(2*2^j)*energy E w ((act E K)^[2^j] f) := by
  let q := 2^j
  have hh := (cs hw E (act E K f) g).trans
    (mul_le_mul_of_nonneg_left hg (nonneg hw _ _))
  rw [← move h,pow_mul]
  calc
    _ ≤ (energy E w (act E K f)*C)^q*C :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hh _) hc.le
    _ = C^q*(energy E w (act E K f)^q*C) := by rw [mul_pow]; ring
    _ ≤ C^q*(C^q*energy E w ((act E K)^[q] f)) :=
      mul_le_mul_of_nonneg_left (iterate h hw hc hf j) (pow_nonneg hc.le _)
    _ = _ := by rw [← mul_assoc,← pow_add,← two_mul]

end BPSW.MinorDoubling
end

/- Adapted from BPSW.MinorReturn in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorReturn

open BPSW.MinorAction BPSW.MinorNear BPSW.MinorSupport
variable {α : Type} {E : Finset α} {K : α → α → ℂ} {P : α → Pos} {U H : ℕ}
  {w B C : ℝ} {f g : α → ℂ} {F : Pos → ℂ}

set_option maxHeartbeats 850000 in
noncomputable def moment (E : Finset α) (K : α → α → ℂ) (P : α → Pos)
    (w : ℝ) (q : ℕ) : ℝ :=
  ∑ p ∈ E.image P, energy E w ((act E K)^[q] (fibre P p))

set_option maxHeartbeats 850000 in
theorem point (h : Geometry E K P U H) (hf : ∀ x ∈ E, f x = F (P x))
    (hB : ∀ p ∈ E.image P, ‖F p‖ ≤ B) (q : ℕ) (x : α) (hx : x ∈ E) :
    ‖(act E K)^[q] f x‖^2 ≤ ↑(16*(1024*q*H+1):ℕ) * (B^2 *
      ∑ p ∈ E.image P, ‖(act E K)^[q] (fibre P p) x‖^2) := by
  let t (p : Pos) := (act E K)^[q] (fibre P p) x
  let S := rows E K P q x
  have hs : S ⊆ E.image P := Finset.filter_subset _ _
  have he : (act E K)^[q] f x = ∑ p ∈ S, F p * t p := by
    rw [expand hf _ _ _ hx]
    symm
    apply Finset.sum_subset hs
    intro p hp hn
    have hz : t p = 0 := by
      by_contra hh
      exact hn (Finset.mem_filter.mpr ⟨hp,hh⟩)
    rw [hz,mul_zero]
  rw [he]
  refine (ArcCauchy.single S _).trans (mul_le_mul (by exact_mod_cast MinorSupport.card h q x hx)
    ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (s:=S) (g:=fun p => B^2 * ‖t p‖^2) ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  intro p hp
  rw [norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hB p (hs hp)) _) (sq_nonneg _)

set_option maxHeartbeats 850000 in
theorem norm_energy (h : Geometry E K P U H) (hw : 0 ≤ w)
    (hf : ∀ x ∈ E, f x = F (P x)) (hB : ∀ p ∈ E.image P, ‖F p‖ ≤ B) (q : ℕ) :
    energy E w ((act E K)^[q] f) ≤ ↑(16*(1024*q*H+1):ℕ) * B^2 * moment E K P w q := by
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (point h hf hB q)) hw).trans_eq ?_
  unfold moment energy
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_comm,← Finset.mul_sum]
  ring

set_option maxHeartbeats 850000 in
theorem contract (h : Geometry E K P U H) (hs : MinorAction.Symm E K)
    (hw : 0 ≤ w) (hc : 0 < C) (hf : ∀ x ∈ E, f x = F (P x))
    (hB : ∀ p ∈ E.image P, ‖F p‖ ≤ B)
    (he : energy E w f ≤ C) (hg : energy E w g ≤ C) (j : ℕ) :
    ‖form E w f (act E K g)‖^(2*2^j)*C ≤
      C^(2*2^j)*↑(16*(1024*2^j*H+1):ℕ)*B^2*moment E K P w (2^j) := by
  refine (MinorDoubling.bound hs hw hc he hg j).trans ?_
  rw [mul_assoc (C^_) _ (B^2),mul_assoc (C^_)]
  exact mul_le_mul_of_nonneg_left (norm_energy h hw hf hB _) (pow_nonneg hc.le _)

end BPSW.MinorReturn
end

/- Adapted from BPSW.MinorPaired in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorPaired

open BPSW.MinorAction BPSW.MinorPush
open scoped ComplexConjugate
variable {α β : Type} {E : Finset α} {R : Finset β} {s t : β → α} {n : ℕ}

open BPSW.MinorWord BPSW.MinorPath BPSW.MinorNear BPSW.MinorSupport BPSW.MinorReturn

set_option maxHeartbeats 850000 in
noncomputable def pairs (E : Finset α) (R : Finset β) (s t : β → α) (P : α → Pos)
    (n : ℕ) :=
  ((paths E R s t n) ×ˢ (paths E R s t n)).filter fun z =>
    start s z.1 = start s z.2 ∧ P (stop t z.1) = P (stop t z.2)

set_option maxHeartbeats 850000 in
noncomputable def amplitude (w : ℝ) (k : β → ℂ) (z : Word β n × Word β n) :=
  (w:ℂ)*conj (coeff k z.1)*coeff k z.2

set_option maxHeartbeats 850000 in
theorem sum_square [DecidableEq α] (A : Finset α) (B : Finset β) (w : ℝ) (a : β → ℂ)
    (d : β → α) (hd : ∀ p ∈ B, d p ∈ A) :
    (∑ x ∈ A, (w:ℂ)*↑(‖∑ p ∈ B, if d p = x then a p else 0‖^2:ℝ)) =
    ∑ p ∈ B ×ˢ B, if d p.1 = d p.2 then (w:ℂ)*conj (a p.1)*a p.2 else 0 := by
  simp only [Complex.ofReal_pow,← Complex.mul_conj',map_sum,Finset.sum_mul,Finset.mul_sum]
  simp_rw [← Finset.sum_product' (s:=B) (t:=B)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_eq_single_of_mem (d p.2) (hd _ (Finset.mem_product.mp hp).2)]
  · by_cases he : d p.1 = d p.2 <;> simp [he]
    ring
  intro y _ hne
  simp [hne.symm]

set_option maxHeartbeats 850000 in
theorem moment_eq (E : Finset α) (R : Finset β) (s t : β → α) (P : α → Pos)
    (w : ℝ) (k : β → ℂ) (n : ℕ) :
    (moment E (kernel R s t k) P w (n+1) : ℂ) =
    ∑ z ∈ pairs E R s t P n, amplitude w k z := by
  let d (p : Word β n) := (P (stop t p),start s p)
  have he (p : Word β n) (hp : p ∈ paths E R s t n) :
      d p ∈ E.image P ×ˢ E :=
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem P (stop_mem hp),start_mem hp⟩
  refine Eq.trans ?_ ((sum_square _ _ w (coeff k) d he).trans ?_)
  · simp only [moment,energy,Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum,
      Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun x hx => ?_
    rw [MinorPath.iterate k _ n hx]
    have hh (u : Word β n) :
        (if start s u = x then coeff k u*fibre P p (stop t u) else 0) =
        if d u = (p,x) then coeff k u else 0 := by
      by_cases hs : start s u = x <;> by_cases ht : P (stop t u) = p <;>
        simp [d,hs,ht,fibre]
    simp_rw [hh]
  rw [pairs,Finset.sum_filter]
  exact Finset.sum_congr rfl fun z _ => by simp only [d,Prod.mk.injEq,and_comm,amplitude]

end BPSW.MinorPaired
end

/- Adapted from BPSW.MinorPinned in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorPinned

open BPSW.MinorAction BPSW.MinorPush
open scoped ComplexConjugate
variable {α β : Type} {E : Finset α} {R : Finset β} {s t : β → α} {n : ℕ}

open BPSW.MinorWord BPSW.MinorPath BPSW.MinorNear BPSW.MinorRoot BPSW.MinorPaired

set_option maxHeartbeats 850000 in
noncomputable def pinned (E : Finset α) (R : Finset β) (s t : β → α) (G : α → Prop)
    (n : ℕ) :=
  ((paths E R s t n) ×ˢ (paths E R s t n)).filter fun z =>
    start s z.1 = start s z.2 ∧ G (stop t z.1) ∧ G (stop t z.2)

set_option maxHeartbeats 850000 in
theorem mem {G : α → Prop} {z : Word β n × Word β n} :
    z ∈ pinned E R s t G n ↔ z.1 ∈ paths E R s t n ∧ z.2 ∈ paths E R s t n ∧
      start s z.1 = start s z.2 ∧ G (stop t z.1) ∧ G (stop t z.2) := by
  simp only [pinned,Finset.mem_filter,Finset.mem_product,and_assoc]

set_option maxHeartbeats 850000 in
def endAt (P : α → Pos) (g : Root) (x : α) := P x = (g.1,g.2.1)

set_option maxHeartbeats 850000 in
theorem unique {U V : ℕ} (hU : 0 < U) (hV : 0 < V) {p : Pos}
    (hu : U ≤ p.1 ∧ p.1 ≤ 16*U) (hv : V < p.2 ∧ p.2 ≤ 2*V) (hp : p.1.Coprime p.2) :
    ∃! g : Root, g ∈ roots U V ∧ p = (g.1,g.2.1) := by
  obtain ⟨d,hd,h⟩ := MinorRoot.exists_unique hU hV hu.1 hu.2 hv.1 hv.2 hp
  refine ⟨(p.1,p.2,d),⟨hd,rfl⟩,?_⟩
  rintro ⟨u,s,r⟩ ⟨hr,he⟩
  change p = (u,s) at he
  subst p
  exact congrArg (fun z => (u,s,z)) (h r hr)

set_option maxHeartbeats 850000 in
theorem group {U V : ℕ} (hU : 0 < U) (hV : 0 < V) {P : α → Pos}
    (h : ∀ x ∈ E, (U ≤ (P x).1 ∧ (P x).1 ≤ 16*U) ∧
      (V < (P x).2 ∧ (P x).2 ≤ 2*V) ∧ (P x).1.Coprime (P x).2)
    (k : β → ℂ) (w : ℝ) (n : ℕ) :
    (MinorReturn.moment E (kernel R s t k) P w (n+1):ℂ) =
      ∑ g ∈ roots U V, ∑ z ∈ pinned E R s t (endAt P g) n, amplitude w k z := by
  have eq (g : Root) :
      pinned E R s t (endAt P g) n =
      (pairs E R s t P n).filter (fun z => endAt P g (stop t z.1)) := by
    ext z
    simp only [mem,Finset.mem_filter,pairs,Finset.mem_product,endAt]
    grind
  rw [moment_eq]
  simp_rw [eq,Finset.sum_filter]
  rw [Finset.sum_comm (s:=roots U V)]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hx := stop_mem (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
  obtain ⟨hu,hv,hp⟩ := h _ hx
  obtain ⟨g,⟨hg,he⟩,ht⟩ := unique hU hV hu hv hp
  rw [Finset.sum_eq_single_of_mem g hg,if_pos (show endAt P g (stop t z.1) from he)]
  intro r hr hn
  exact if_neg fun he' => hn (ht r ⟨hr,he'⟩)

end BPSW.MinorPinned
end

/- Adapted from BPSW.MinorDatum in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorDatum

open BPSW.MinorVertex BPSW.MinorArray BPSW.MinorCount BPSW.MinorFlat BPSW.TagChoice
open BPSW.MinorFill BPSW.MinorPad BPSW.MinorCell BPSW.BandFamily BPSW.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open BPSW.MinorGraph BPSW.MinorRoot BPSW.MinorLine
variable {g : MinorRoot.Root} {Z n : ℕ}

open BPSW.MinorLabel BPSW.MinorGeometry BPSW.MinorWord BPSW.MinorPinned

set_option maxHeartbeats 850000 in
theorem use_iff {α β : Type} {E : Finset α} {R : Finset β} {s t : β → α} {e : β} :
    e ∈ usable E R s t ↔ e ∈ R ∧ s e ∈ E ∧ t e ∈ E := Finset.mem_filter

set_option maxHeartbeats 850000 in
theorem forward_mem (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    (hr : ∀ a ∈ A, product (r a) = a) {e : Edge I P m}
    (he : e ∈ edges F r Y i A S T) {C : Finset Vec}
    (hl : point g (left r e) ∈ C) (ht : point g (right r e) ∈ C) :
    forward r g e ∈ arrows r A Y i C := by
  obtain ⟨hm,hz,hi,ha,_⟩ := Finset.mem_filter.mp he
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
    ⟨(Finset.mem_product.mp hm).1,Finset.mem_product.mpr ⟨Finset.mem_univ _,hz⟩⟩,
      Finset.mem_product.mpr ⟨hl,ht⟩⟩,hi,ha,?_⟩
  change MinorLine.det (point g (left r e)) (point g (right r e)) = (total e.2.2.2:ℤ)*z e
  rw [← MinorFrame.det_act hU hV hg,point,point,MinorFrame.act_back hU hV hg,
    MinorFrame.act_back hU hV hg]
  exact determinant hr he

set_option maxHeartbeats 850000 in
theorem bound (hf : Family J b I P) (hV : 0 < V) (hr : ∀ a ∈ A, product (r a) = a)
    (p : Word (Edge I P m) n)
    (hp : p ∈ paths (vertices I P (m+1) U L V) (edges F r Y i A S T) (left r) (right r) n)
    (hg : endAt pos g (stop (right r) p)) (l : Fin (n+1)) :
    (MinorNear.det (g.1,g.2.1) (pos (left r (p l)))).natAbs ≤ 8*(n+1)*(2^i*Y) ∧
    (MinorNear.det (g.1,g.2.1) (pos (right r (p l)))).natAbs ≤ 8*(n+1)*(2^i*Y) := by
  unfold endAt at hg
  rw [← hg]
  refine MinorWalkNear.bound (P:=pos) (H:=2^i*Y) hV (fun x hx => Finset.mem_Ioc.mp
    (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2).2) ?_ p hp l
  intro e he
  have hm := (use_iff.mp he).1
  rw [determinant hr hm,Int.natAbs_mul,Int.natAbs_natCast,← mul_assoc]
  have hz : |z e| ≤ (Y:ℤ) := abs_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).2.1)
  rw [← Int.natCast_natAbs] at hz
  exact Nat.mul_le_mul (dyad hf hm).2.le (by exact_mod_cast hz)

end BPSW.MinorDatum
end

/- Adapted from BPSW.MinorRecode in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorRecode

open BPSW.MinorAction BPSW.MinorPush
open scoped ComplexConjugate
variable {α β : Type} {E : Finset α} {R : Finset β} {s t : β → α} {n : ℕ}

open BPSW.MinorWord BPSW.MinorPinned BPSW.MinorPaired
variable {γ δ : Type} {E' : Finset γ} {R' : Finset δ} {s' t' : δ → γ}
  {G : α → Prop} {G' : γ → Prop} {a : α → γ} {d : β → δ}

set_option maxHeartbeats 850000 in
def Each (E : Finset α) (R : Finset β) (s t : β → α) (G : α → Prop)
    (n : ℕ) (H : β → Prop) : Prop :=
  ∀ p ∈ paths E R s t n, G (stop t p) → ∀ i, H (p i)

set_option maxHeartbeats 850000 in
structure Maps (E : Finset α) (R : Finset β) (s t : β → α) (G : α → Prop)
    (E' : Finset γ) (R' : Finset δ) (s' t' : δ → γ) (G' : γ → Prop)
    (n : ℕ) (a : α → γ) (d : β → δ) : Prop where
  edge : Each E R s t G n fun e =>
    d e ∈ usable E' R' s' t' ∧ s' (d e) = a (s e) ∧ t' (d e) = a (t e)
  last : ∀ x ∈ E, G x → G' (a x)

set_option maxHeartbeats 850000 in
def liftPair (d : β → δ) (z : Word β n × Word β n) :=
  (d ∘ z.1,d ∘ z.2)

variable (h : Maps E R s t G E' R' s' t' G' n a d)
include h in
set_option maxHeartbeats 850000 in
theorem single {p : Word β n} (hp : p ∈ paths E R s t n) (hg : G (stop t p)) :
    d ∘ p ∈ paths E' R' s' t' n ∧ G' (stop t' (d ∘ p)) ∧ start s' (d ∘ p) = a (start s p) := by
  have hh := h.edge p hp hg
  refine ⟨mem_path.mpr ⟨fun i => (hh i).1,?_⟩,?_,(hh 0).2.1⟩
  · intro i
    exact (hh i.castSucc).2.2.trans ((congrArg a ((mem_path.mp hp).2 i)).trans
      (hh i.succ).2.1.symm)
  rw [stop,Function.comp_apply,(hh (Fin.last n)).2.2]
  exact h.last _ (MinorPath.stop_mem hp) hg

include h in
set_option maxHeartbeats 850000 in
theorem pair {z : Word β n × Word β n} (hz : z ∈ pinned E R s t G n) :
    liftPair d z ∈ pinned E' R' s' t' G' n := by
  obtain ⟨hl,hr,he,hgl,hgr⟩ := mem.mp hz
  obtain ⟨hl',hg',he'⟩ := single h hl hgl
  obtain ⟨hr',hh',hf'⟩ := single h hr hgr
  exact mem.mpr ⟨hl',hr',he'.trans ((congrArg a he).trans hf'.symm),hg',hh'⟩

set_option maxHeartbeats 850000 in
theorem inverse {r : δ → β} (hi : Each E R s t G n (fun e => r (d e) = e))
    {z : Word β n × Word β n} (hz : z ∈ pinned E R s t G n) :
    liftPair r (liftPair d z) = z := by
  obtain ⟨hl,hr,_,hgl,hgr⟩ := mem.mp hz
  exact Prod.ext (funext (hi _ hl hgl)) (funext (hi _ hr hgr))

set_option maxHeartbeats 850000 in
theorem weight {k : β → ℂ} {k' : δ → ℂ} (w : ℝ)
    (he : Each E R s t G n (fun e => k' (d e) = k e)) {z : Word β n × Word β n}
    (hz : z ∈ pinned E R s t G n) :
    amplitude w k' (liftPair d z) = amplitude w k z := by
  obtain ⟨hl,hr,_,hgl,hgr⟩ := mem.mp hz
  have eq (p : Word β n) (hp : p ∈ paths E R s t n) (hg : G (stop t p)) :
      coeff k' (d ∘ p) = coeff k p :=
    Finset.prod_congr rfl fun i _ => he p hp hg i
  simp only [amplitude,liftPair,eq _ hl hgl,eq _ hr hgr]

end BPSW.MinorRecode
end

/- Adapted from BPSW.MinorNormal in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorNormal

open BPSW.MinorVertex BPSW.MinorArray BPSW.MinorCount BPSW.MinorFlat BPSW.TagChoice
open BPSW.MinorFill BPSW.MinorPad BPSW.MinorCell BPSW.BandFamily BPSW.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open BPSW.MinorGraph BPSW.MinorRoot BPSW.MinorLine
variable {g : MinorRoot.Root} {Z n : ℕ}
open BPSW.MinorPlace BPSW.MinorLabel BPSW.MinorAngular BPSW.MinorWord BPSW.MinorPinned

set_option maxHeartbeats 850000 in
def finish (a : Place I P m) := a.2 = (1,0)

set_option maxHeartbeats 850000 in
def pairOf (x y : Vertex I P m) : Pair := ((x.2.1,y.2.2),(y.2.1,x.2.2))

set_option maxHeartbeats 850000 in
def backward (r : ℕ → Tags I P) (g : Root) (a : Arrow I P m) : Edge I P m :=
  (a.1.1,pairOf (decode g (source r a)) (decode g (target r a)),a.1.2.1)

set_option maxHeartbeats 850000 in
noncomputable def nodes (J b y L V Z U : ℕ) (g : Root)
    (I : Finset ℕ) (P : ℕ → Finset ℕ) (m : ℕ) :=
  (places I P (m+1) U L V Z g).filter fun a => check J b y g.2.1 g.2.2 a.1 a.2

set_option maxHeartbeats 850000 in
theorem back_forward (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    (hf : Family J b I P) (r : ℕ → Tags I P) (e : Edge I P m) :
    backward r g (forward r g e) = e := by
  unfold backward
  change (e.1,pairOf (decode g (encode g (left r e))) (decode g (encode g (right r e))),e.2.2) = e
  rw [decode_encode hU hV hg hf,decode_encode hU hV hg hf]
  rfl

set_option maxHeartbeats 850000 in
theorem encode_ok (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V) (J b y : ℕ)
    (x : Vertex I P (MinorTarget.width b+1)) :
    allow (MinorFixed.tests J b y) x ↔ check J b y g.2.1 g.2.2 (encode g x).1 (encode g x).2 :=
  physical hU hV hg J b y x _ (MinorFrame.act_back hU hV hg _)

set_option maxHeartbeats 850000 in
theorem decode_ok (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    {a : Place I P (MinorTarget.width b+1)}
    (ha : a ∈ nodes J b y L V Z U g I P (MinorTarget.width b)) :
    allow (MinorFixed.tests J b y) (decode g a) := by
  rw [encode_ok hU hV hg,encode_decode hU hV hg (Finset.mem_filter.mp ha).1]
  exact (Finset.mem_filter.mp ha).2

set_option maxHeartbeats 850000 in
theorem clip_mem (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    {x : Vertex I P m} (hx : x ∈ vertices I P m U L V)
    (hh : (MinorNear.det (g.1,g.2.1) (pos x)).natAbs ≤ Z) :
    point g x ∈ clip (Z+2) := by
  have hs := (Finset.mem_Ioc.mp
    (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2).2).2
  have hr := MinorFrameBox.coords hU hV hg (pos x) hs hh
  have h1 : (point g x).1.natAbs ≤ Z+2 := hr.1
  have h2 : (point g x).2.natAbs ≤ Z+2 := hr.2
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (by omega),Finset.mem_Icc.mpr (by omega)⟩

end BPSW.MinorNormal
end

/- Adapted from BPSW.MinorForward in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorForward

open BPSW.MinorVertex BPSW.MinorArray BPSW.MinorCount BPSW.MinorFlat BPSW.TagChoice
open BPSW.MinorFill BPSW.MinorPad BPSW.MinorCell BPSW.BandFamily BPSW.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open BPSW.MinorGraph BPSW.MinorRoot BPSW.MinorLine
variable {g : MinorRoot.Root} {Z n : ℕ}
open BPSW.MinorPlace BPSW.MinorLabel BPSW.MinorAngular BPSW.MinorWord BPSW.MinorPinned

open BPSW.MinorNormal BPSW.MinorDatum BPSW.MinorTarget BPSW.MinorRecode

set_option maxHeartbeats 400000 in
def span (n i Y : ℕ) := 8*(n+1)*(2^i*Y)+2

set_option maxHeartbeats 400000 in
theorem put (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    (hf : Family J b I P) {x : Vertex I P (width b+1)}
    (hx : x ∈ vertices I P (width b+1) U L V)
    (hc : point g x ∈ clip Z) (ha : allow (MinorFixed.tests J b y) x) :
    encode g x ∈ nodes J b y L V Z U g I P (width b) := by
  have hm : encode g x ∈ places I P (width b+1) U L V Z g :=
    encode_mem hU hV hg hf hx hc
  exact Finset.mem_filter.mpr ⟨hm,(encode_ok hU hV hg J b y x).mp ha⟩

set_option maxHeartbeats 400000 in
theorem maps (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    (hf : Family J b I P) (hr : ∀ a ∈ A, product (r a) = a)
    (y i L Y n : ℕ) :
    Maps (vertices I P (width b+1) U L V)
      (edges (MinorFixed.tests J b y) r Y i A (Finset.Ioc L (2*L)) (Finset.Ioc V (2*V)))
      (left r) (right r) (endAt pos g)
      (nodes J b y L V (span n i Y) U g I P (width b))
      (arrows r A Y i (clip (span n i Y))) (source r) (target r) finish
      n (encode g) (forward r g) := by
  constructor
  · intro p hp hend l
    obtain ⟨he,hl,ht⟩ := use_iff.mp ((mem_path.mp hp).1 l)
    obtain ⟨h1,h2⟩ := MinorDatum.bound hf hV hr p hp hend l
    have cl := clip_mem hU hV hg hl h1
    have ct := clip_mem hU hV hg ht h2
    obtain ⟨hfl,hft⟩ := (test_iff (MinorFixed.tests J b y) r (p l)).mp (Finset.mem_filter.mp he).2.2.2.2
    refine ⟨use_iff.mpr ⟨forward_mem hU hV hg hr he cl ct,?_,?_⟩,rfl,rfl⟩
    · exact put hU hV hg hf hl cl hfl
    exact put hU hV hg hf ht ct hft
  intro x _ hx
  unfold endAt at hx
  simp only [finish,encode,hx,MinorFrame.back_root hU hV hg]

end BPSW.MinorForward
end

/- Adapted from BPSW.MinorDecode in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorDecode

open BPSW.MinorVertex BPSW.MinorArray BPSW.MinorCount BPSW.MinorFlat BPSW.TagChoice
open BPSW.MinorFill BPSW.MinorPad BPSW.MinorCell BPSW.BandFamily BPSW.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open BPSW.MinorGraph BPSW.MinorRoot BPSW.MinorLine
variable {g : MinorRoot.Root} {Z n : ℕ}
open BPSW.MinorPlace BPSW.MinorLabel BPSW.MinorAngular BPSW.MinorWord BPSW.MinorPinned

open BPSW.MinorNormal
set_option maxHeartbeats 850000 in
private theorem loc (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    {x : Place I P m} (hx : x ∈ places I P m U L V Z g) :
    MinorFrame.act g x.2 = (((pos (decode g x)).1:ℤ),((pos (decode g x)).2:ℤ)) := by
  have he := congrArg Prod.snd (encode_decode hU hV hg hx)
  exact (congrArg (MinorFrame.act g) he.symm).trans (MinorFrame.act_back hU hV hg _)

set_option maxHeartbeats 850000 in
theorem finish_decode (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    {x : Place I P m} (hx : x ∈ places I P m U L V Z g)
    (he : finish x) : endAt pos g (decode g x) := by
  have hl := loc hU hV hg hx
  unfold finish at he
  rw [he] at hl
  simp only [MinorFrame.act,dot,mul_one,mul_zero,add_zero,Prod.mk.injEq,Int.ofNat_inj] at hl
  exact Prod.ext hl.1.symm hl.2.symm

set_option maxHeartbeats 850000 in
theorem recover (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    (hf : Family J b I P) (hr : ∀ a ∈ A, product (r a) = a)
    {a : Arrow I P m} (ha : a ∈ arrows r A Y i (clip Z))
    (hl : source r a ∈ places I P (m+1) U L V Z g)
    (ht : target r a ∈ places I P (m+1) U L V Z g) :
    z (backward r g a) = a.1.2.2 ∧ forward r g (backward r g a) = a := by
  have hh := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).1).1
  obtain ⟨hac,_⟩ := Finset.mem_filter.mp hh
  obtain ⟨hac₁,hac₂⟩ := Finset.mem_product.mp hac
  have hz : z (backward r g a) = a.1.2.2 := by
    apply mul_left_cancel₀ (by exact_mod_cast (MinorPieces.size hf a.1.2.1.2).1.ne' :
      (total a.1.2.1.2:ℤ) ≠ 0)
    have hd := (Finset.mem_filter.mp ha).2.2.2
    rw [← hd]
    change _ = MinorLine.det (source r a).2 (target r a).2
    rw [← MinorFrame.det_act hU hV hg,loc hU hV hg hl,loc hU hV hg ht]
    simp only [backward,z,MinorCount.det,ArcGate.t,pairOf,MinorLine.det,pos,decode,source,
      target,total_fill,hr _ hac₁,hr _ hac₂,Nat.cast_mul]
    ring
  refine ⟨hz,Prod.ext ?_ ?_⟩
  · exact Prod.ext rfl (Prod.ext rfl hz)
  have hl' := congrArg Prod.snd (encode_decode hU hV hg hl)
  have ht' := congrArg Prod.snd (encode_decode hU hV hg ht)
  exact Prod.ext hl' ht'

end BPSW.MinorDecode
end

/- Adapted from BPSW.MinorBackward in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorBackward

open BPSW.MinorVertex BPSW.MinorArray BPSW.MinorCount BPSW.MinorFlat BPSW.TagChoice
open BPSW.MinorFill BPSW.MinorPad BPSW.MinorCell BPSW.BandFamily BPSW.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open BPSW.MinorGraph BPSW.MinorRoot BPSW.MinorLine
variable {g : MinorRoot.Root} {Z n : ℕ}
open BPSW.MinorPlace BPSW.MinorLabel BPSW.MinorAngular BPSW.MinorWord BPSW.MinorPinned

open BPSW.MinorNormal BPSW.MinorDatum BPSW.MinorTarget BPSW.MinorRecode BPSW.MinorDecode

set_option maxHeartbeats 400000 in
theorem maps (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    (hf : Family J b I P) (hr : ∀ a ∈ A, product (r a) = a)
    (y i L Y Z n : ℕ) :
    Maps (nodes J b y L V Z U g I P (width b))
      (arrows r A Y i (clip Z)) (source r) (target r) finish
      (vertices I P (width b+1) U L V)
      (edges (MinorFixed.tests J b y) r Y i A (Finset.Ioc L (2*L)) (Finset.Ioc V (2*V)))
      (left r) (right r) (endAt pos g) n (decode g) (backward r g) := by
  constructor
  · intro p hp _ l
    obtain ⟨he,hl,ht⟩ := use_iff.mp ((mem_path.mp hp).1 l)
    have hl' := (Finset.mem_filter.mp hl).1
    have ht' := (Finset.mem_filter.mp ht).1
    have h1 := decode_mem hU hV hg hf hl'
    have h2 := decode_mem hU hV hg hf ht'
    have hz := (recover hU hV hg hf hr he hl' ht').1
    obtain ⟨h0,hi,ha,_⟩ := Finset.mem_filter.mp he
    obtain ⟨hac,hs⟩ := Finset.mem_product.mp (Finset.mem_product.mp h0).1
    obtain ⟨hL,hS⟩ := Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2
    obtain ⟨hR,hN⟩ := Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2
    refine ⟨use_iff.mpr ⟨?_,h1,h2⟩,rfl,rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hac,Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hL,hN⟩,Finset.mem_product.mpr ⟨hR,hS⟩⟩,
      Finset.mem_univ _⟩⟩,?_,hi,ha,?_⟩
    · rw [hz]
      exact (Finset.mem_product.mp hs).2
    exact (test_iff (MinorFixed.tests J b y) r (backward r g (p l))).mpr
      ⟨decode_ok (a:=source r (p l)) hU hV hg hl,decode_ok (a:=target r (p l)) hU hV hg ht⟩
  intro x hx hh
  exact finish_decode hU hV hg (Finset.mem_filter.mp hx).1 hh

set_option maxHeartbeats 400000 in
theorem undo (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    (hf : Family J b I P) (hr : ∀ a ∈ A, product (r a) = a)
    (y i L Y Z n : ℕ) :
    Each (nodes J b y L V Z U g I P (width b)) (arrows r A Y i (clip Z))
      (source r) (target r) finish n (fun a => forward r g (backward r g a) = a) := by
  intro p hp _ l
  obtain ⟨he,hl,ht⟩ := use_iff.mp ((mem_path.mp hp).1 l)
  exact (recover hU hV hg hf hr he (Finset.mem_filter.mp hl).1 (Finset.mem_filter.mp ht).1).2

end BPSW.MinorBackward
end

/- Adapted from BPSW.MinorChange in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorChange

open BPSW.MinorVertex BPSW.MinorArray BPSW.MinorCount BPSW.MinorFlat BPSW.TagChoice
open BPSW.MinorFill BPSW.MinorPad BPSW.MinorCell BPSW.BandFamily BPSW.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open BPSW.MinorGraph BPSW.MinorRoot BPSW.MinorLine
variable {g : MinorRoot.Root} {Z n : ℕ}
open BPSW.MinorPlace BPSW.MinorLabel BPSW.MinorAngular BPSW.MinorWord BPSW.MinorPinned

open BPSW.MinorNormal BPSW.MinorTarget BPSW.MinorRecode BPSW.MinorPaired

set_option maxHeartbeats 850000 in
noncomputable def value (J b y L V U i Y n : ℕ) (g : Root)
    (A : Finset ℕ) (r : ℕ → Tags I P) (w : ℝ) : ℂ :=
  ∑ z ∈ pinned (nodes J b y L V (MinorForward.span n i Y) U g I P (width b))
    (arrows r A Y i (clip (MinorForward.span n i Y))) (source r) (target r) finish n,
      amplitude w (factor b Y i) z

set_option maxHeartbeats 850000 in
theorem change_root (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    (hf : Family J b I P) (hr : ∀ a ∈ A, product (r a) = a)
    (y i L Y n : ℕ) (w : ℝ) :
    (∑ z ∈ pinned (vertices I P (width b+1) U L V)
      (edges (MinorFixed.tests J b y) r Y i A (Finset.Ioc L (2*L)) (Finset.Ioc V (2*V)))
      (left r) (right r) (endAt pos g) n, amplitude w (scalar b Y i) z) =
      value J b y L V U i Y n g A r w := by
  have h1 := MinorForward.maps hU hV hg hf hr y i L Y n
  have h2 := MinorBackward.maps hU hV hg hf hr y i L Y (MinorForward.span n i Y) n
  have h3 := MinorBackward.undo hU hV hg hf hr y i L Y (MinorForward.span n i Y) n
  unfold value
  refine Finset.sum_bij' (fun z _ => liftPair (forward r g) z)
    (fun z _ => liftPair (backward r g) z)
    (fun _ hz => MinorRecode.pair h1 hz) (fun _ hz => MinorRecode.pair h2 hz)
    (fun _ hz => MinorRecode.inverse ?_ hz)
    (fun _ hz => MinorRecode.inverse h3 hz)
    (fun _ hz => (MinorRecode.weight w ?_ hz).symm)
  · exact fun p _ _ l => back_forward hU hV hg hf r (p l)
  exact fun p _ _ l => MinorLabel.weight r g b Y i (p l)

end BPSW.MinorChange
end

/- Adapted from BPSW.MinorFactor in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorFactor

open BPSW.MinorVertex BPSW.MinorArray BPSW.MinorCount BPSW.MinorFlat BPSW.TagChoice
open BPSW.MinorFill BPSW.MinorPad BPSW.MinorCell BPSW.BandFamily BPSW.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open BPSW.MinorGraph

set_option maxHeartbeats 850000 in
noncomputable def fee (I : Finset ℕ) (P : ℕ → Finset ℕ) (i : ℕ) : ℝ :=
  (MinorProb.V I P)^2/↑(2^i:ℕ)

set_option maxHeartbeats 850000 in
noncomputable def mass (I : Finset ℕ) (P : ℕ → Finset ℕ) (m : ℕ) : ℝ :=
  1/(MinorProb.V I P)^m

set_option maxHeartbeats 850000 in
theorem rate_eq (hf : Family J b I P) (d : Draw I P m) (i : ℕ) :
    fee I P i * mass I P (m+1) * rate i d = μ d := by
  have hp := (MinorPieces.size hf d.2).1
  have hn := zero_lt_one.trans_le (MinorVertex.one_le hf)
  unfold fee mass rate μ MinorProb.prob
  rw [pow_succ]
  field_simp
  rw [pow_succ']

set_option maxHeartbeats 850000 in
theorem combine (hf : Family J b I P) (e : Edge I P m) (i Y : ℕ)
    (u v : ℂ) (h : conj u*v = (wt D B e.2.1:ℂ)) :
    (fee I P i:ℂ)*((mass I P (m+1):ℂ)*conj u*scalar b Y i e*v) =
      phase b Y e*((wt D B e.2.1:ℂ)*(μ e.2.2:ℂ)) := by
  rw [← h,← rate_eq hf _ i,Complex.ofReal_mul,Complex.ofReal_mul,scalar]
  ring

set_option maxHeartbeats 850000 in
theorem subset (h : Box b N k v y L V S T D B) (F : Tests I P (m+1))
    (r : ℕ → Tags I P) (A : Finset ℕ) (Y i : ℕ) :
    edges F r Y i A S T ⊆ edges F r Y i A (Finset.Ioc L (2*L)) (Finset.Ioc V (2*V)) := by
  apply Finset.filter_subset_filter
  have hp := Finset.product_subset_product h.left h.right
  exact Finset.product_subset_product (Finset.Subset.refl _)
    (Finset.product_subset_product (Finset.product_subset_product hp hp) (Finset.Subset.refl _))

end BPSW.MinorFactor
end

/- Adapted from BPSW.MinorUnique in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.BandFamily BPSW.TagChoice BPSW.MinorArray

namespace BPSW.MinorUnique

variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {m : ℕ}

set_option maxHeartbeats 850000 in
private def slots (A : Arr I P m) (i : ↥I) : Finset ↥(P i.val) :=
  Finset.univ.image (fun j => A j i)

set_option maxHeartbeats 850000 in
private theorem card_slots (A : Arr I P m) (hA : Unique A) (i : ↥I) :
    (slots A i).card = m := by
  rw [slots, Finset.card_image_of_injective _ (hA i), Finset.card_univ, Fintype.card_fin]

set_option maxHeartbeats 850000 in
private theorem total_eq_prod_slots (A : Arr I P m) (hA : Unique A) :
    total A = ∏ i : ↥I, ∏ p ∈ slots A i, p.val := by
  unfold total TagChoice.product
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun i _ =>
    (Finset.prod_image (f := Subtype.val) (hA i).injOn).symm

set_option maxHeartbeats 850000 in
private theorem slot_dvd (A : Arr I P m) (i : ↥I) (j : Fin m) : (A j i).val ∣ total A :=
  (Finset.dvd_prod_of_mem (fun k : ↥I => (A j k).val) (Finset.mem_univ i)).trans
    (Finset.dvd_prod_of_mem (fun k => product (A k)) (Finset.mem_univ j))

set_option maxHeartbeats 850000 in
theorem eq_of_dvd {J b W u : ℕ} (h : Family J b I P) (hg : 1 ≤ BandGrid.g J b)
    (hW : ∀ i ∈ I, ∀ p ∈ P i, p ≤ W) (A A' : Arr I P m) (hA : Unique A) (hA' : Unique A')
    (hd : total A' ∣ total A * u) (hu : ∀ p : ℕ, p.Prime → p ≤ W → ¬ p ∣ u) :
    total A' = total A ∧ ∀ i, Set.range (fun j => A' j i) = Set.range (fun j => A j i) := by
  have he (i : ↥I) : slots A' i = slots A i := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro p hp
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
      have hprime := MinorTag.is_prime h (A' j) i
      have hle := hW i i.property _ (A' j i).property
      have hpA := (hprime.dvd_mul.mp ((slot_dvd A' i j).trans hd)).resolve_right
        (hu _ hprime hle)
      obtain ⟨k, _, hk⟩ := (hprime.prime.dvd_finsetProd_iff (fun k => product (A k))).mp hpA
      obtain ⟨r, hr⟩ := (MinorTag.product_dvd_iff h (A k) _ hprime).mp hk
      have hir : i = r := by
        apply Subtype.ext
        by_contra hne
        exact Finset.disjoint_left.mp (BandFamily.disjoint h hg i.property r.property hne)
          (A' j i).property (hr.symm ▸ (A k r).property)
      subst r
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, Subtype.ext hr.symm⟩
    · rw [card_slots A hA, card_slots A' hA']
  refine ⟨?_, ?_⟩
  · rw [total_eq_prod_slots A hA, total_eq_prod_slots A' hA']
    exact Finset.prod_congr rfl fun i _ => by rw [he i]
  · intro i
    ext x
    have hx : x ∈ slots A' i ↔ x ∈ slots A i := by rw [he i]
    simpa only [slots, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range] using hx

end BPSW.MinorUnique
end

/- Adapted from BPSW.MinorVector in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped Classical
open BPSW.BandFamily BPSW.MinorVertex BPSW.MinorCell BPSW.MinorArray

namespace BPSW.MinorVector

variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {m : ℕ}

set_option maxHeartbeats 850000 in
noncomputable def vec (S T : Finset ℕ) (D B : ℕ → ℝ) (x : Vertex I P m) : ℂ :=
  if x.2.1 ∈ S ∧ x.2.2 ∈ T then ((D x.2.1*B x.2.2:ℝ):ℂ) else 0

variable {J b N k v y L V : ℕ} {S T : Finset ℕ} {D B : ℕ → ℝ}

set_option maxHeartbeats 850000 in
theorem size (h : Box b N k v y L V S T D B) (x : Vertex I P m) :
    ‖vec S T D B x‖ ≤ (b:ℝ)^4 := by
  unfold vec
  split
  · rename_i hx
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact h.size _ hx.1 _ hx.2
  · simp only [norm_zero]
    positivity

set_option maxHeartbeats 850000 in
private theorem eq_of_pos_nz (h : Box b N k v y L V S T D B) (hf : Family J b I P)
    (hg : 1 ≤ BandGrid.g J b) (hW : ∀ i ∈ I, ∀ p ∈ P i, p ≤ 2^v)
    {x x' : Vertex I P m} (hx : MinorArray.Unique x.1) (hx' : MinorArray.Unique x'.1)
    (he : pos x = pos x') (hnz : vec S T D B x ≠ 0) : vec S T D B x = vec S T D B x' := by
  have hmem : x.2.1 ∈ S ∧ x.2.2 ∈ T := by
    by_contra hn
    exact hnz (if_neg hn)
  have hD : D x.2.1 ≠ 0 := by
    intro hd
    apply hnz
    simp [vec, hmem, hd]
  have hr := h.roughL _ hmem.1 hD
  have hnot (p : ℕ) (hp : p.Prime) (hpW : p ≤ 2^v) : ¬ p ∣ x.2.1 :=
    hp.coprime_iff_not_dvd.mp (MinorDet.small hr hp.pos hpW).symm
  have hfirst : total x.1 * x.2.1 = total x'.1 * x'.2.1 := congrArg Prod.fst he
  have hdvd : total x'.1 ∣ total x.1 * x.2.1 := by
    rw [hfirst]
    exact dvd_mul_right _ _
  have ht := (MinorUnique.eq_of_dvd hf hg hW x.1 x'.1 hx hx' hdvd hnot).1
  have hu : x.2.1 = x'.2.1 :=
    Nat.eq_of_mul_eq_mul_left (MinorPieces.size hf x.1).1 (by simpa only [ht] using hfirst)
  have hs : (pos x).2 = (pos x').2 := congrArg Prod.snd he
  change x.2.2 = x'.2.2 at hs
  simp only [vec, hu, hs]

set_option maxHeartbeats 850000 in
theorem const (h : Box b N k v y L V S T D B) (hf : Family J b I P)
    (hg : 1 ≤ BandGrid.g J b) (hW : ∀ i ∈ I, ∀ p ∈ P i, p ≤ 2^v) (m U : ℕ) :
    ∃ F : (ℕ × ℕ) → ℂ, ∀ x ∈ vertices I P m U L V, vec S T D B x = F (pos x) := by
  let E := vertices I P m U L V
  let F (z : ℕ × ℕ) : ℂ :=
    if hz : ∃ y ∈ E, pos y = z ∧ vec S T D B y ≠ 0 then
      vec S T D B (Classical.choose hz)
    else 0
  refine ⟨F, ?_⟩
  intro x hx
  by_cases hs : ∃ y ∈ E, pos y = pos x ∧ vec S T D B y ≠ 0
  · have hchosen := Classical.choose_spec hs
    have hu : MinorArray.Unique x.1 := (Finset.mem_filter.mp hx).2.1
    have hv : MinorArray.Unique (Classical.choose hs).1 :=
      (Finset.mem_filter.mp hchosen.1).2.1
    simp only [F, dif_pos hs]
    exact (eq_of_pos_nz h hf hg hW hv hu hchosen.2.1 hchosen.2.2).symm
  · simp only [F, dif_neg hs]
    by_contra hn
    exact hs ⟨x, hx, rfl, hn⟩

end BPSW.MinorVector
end

/- Adapted from BPSW.MinorEnds in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorEnds

open BPSW.MinorVertex BPSW.MinorArray BPSW.MinorCount BPSW.MinorFlat BPSW.TagChoice
open BPSW.MinorFill BPSW.MinorPad BPSW.MinorCell BPSW.BandFamily BPSW.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open BPSW.MinorGraph

open BPSW.MinorVector

set_option maxHeartbeats 850000 in
theorem inside (D B : ℕ → ℝ) {e : Edge I P m} (he : e ∈ edges F r Y i A S T) :
    conj (vec S T D B (left r e)) * vec S T D B (right r e) = (wt D B e.2.1:ℂ) := by
  obtain ⟨hl,hr⟩ := Finset.mem_product.mp
    (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp he).1).2).1
  obtain ⟨hu,hn⟩ := Finset.mem_product.mp hl
  obtain ⟨hx,hs⟩ := Finset.mem_product.mp hr
  simp only [vec,right,left,rev,Prod.fst_swap,Prod.snd_swap,hu,hn,hx,hs,and_self,ite_true,
    map_mul,Complex.conj_ofReal,wt,Complex.ofReal_mul]
  ring

set_option maxHeartbeats 850000 in
theorem outside (D B : ℕ → ℝ) {e : Edge I P m} {S' T' : Finset ℕ}
    (he : e ∈ edges F r Y i A S' T') (hn : e ∉ edges F r Y i A S T) :
    vec S T D B (left r e) = 0 ∨ vec S T D B (right r e) = 0 := by
  by_cases h : e.2.1.1.1 ∈ S ∧ e.2.1.2.2 ∈ T
  · right
    have hh : ¬ (e.2.1.2.1 ∈ S ∧ e.2.1.1.2 ∈ T) := by
      intro hx
      obtain ⟨ha,hb⟩ := Finset.mem_filter.mp he
      apply hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp ha).1,
        Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h.1,hx.2⟩,
          Finset.mem_product.mpr ⟨hx.1,h.2⟩⟩,Finset.mem_univ _⟩⟩,hb⟩
    exact if_neg hh
  exact Or.inl (if_neg h)

end BPSW.MinorEnds
end

/- Adapted from BPSW.MinorPrimitive in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open BPSW.MinorCell BPSW.MinorCount BPSW.ArcGate

namespace BPSW.MinorPrimitive

variable {b N k v y L V a c : ℕ} {S T : Finset ℕ} {D B : ℕ → ℝ} {z : ℤ}

set_option maxHeartbeats 850000 in
theorem left (h : Box b N k v y L V S T D B)
    (ha : 1 < a) (ha' : a < 2*2^y) (hc : 0 < c) (hc' : c < 2*2^y)
    (hac : a.Coprime c) (hz : |z| ≤ (↑(2^y:ℕ):ℤ)) {p : Pair}
    (hp : p ∈ layer a c S T D B z) (Δ : ℕ) (hΔ : 0 < Δ) (hΔ' : Δ ≤ 2^v) :
    (Δ*c*p.1.1).Coprime p.2.2 := by
  have hz0 := (MinorCount.reversible h ha ha' hc hc' hac hz hp).1
  obtain ⟨hp0, hw, he⟩ := Finset.mem_filter.mp hp
  have hs := (Finset.mem_product.mp (Finset.mem_product.mp hp0).2).2
  simp only [MinorCount.wt, mul_ne_zero_iff] at hw
  have hs' := h.roughR _ hs hw.2.2
  have hlim := (MinorCount.limits h).1
  have ht : t c a (p.2.1*p.2.2) (p.1.2*p.1.1) = -z := by
    unfold MinorCount.det t at he
    unfold t
    push_cast at he ⊢
    linear_combination -he
  have ht0 : t c a (p.2.1*p.2.2) (p.1.2*p.1.1) ≠ 0 := by
    rw [ht]
    exact neg_ne_zero.mpr hz0
  have htw : |t c a (p.2.1*p.2.2) (p.1.2*p.1.1)| ≤ (↑(2^v:ℕ):ℤ) := by
    rw [ht, abs_neg]
    exact hz.trans (Int.ofNat_le.mpr (by omega))
  have hsu := MinorDet.coprime hs' ht0 htw
  have hsc := MinorDet.small hs' hc (by omega : c ≤ 2^v)
  have hsΔ := MinorDet.small hs' hΔ hΔ'
  exact (Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_mul_iff_right.mpr ⟨hsΔ,hsc⟩,hsu⟩).symm

end BPSW.MinorPrimitive
end

/- Adapted from BPSW.MinorBoth in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorBoth

open BPSW.MinorVertex BPSW.MinorArray BPSW.MinorCount BPSW.MinorFlat BPSW.TagChoice
open BPSW.MinorFill BPSW.MinorPad BPSW.MinorCell BPSW.BandFamily BPSW.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open BPSW.MinorGraph

open BPSW.MinorGeometry
set_option maxHeartbeats 850000 in
theorem first (h : Box b N k v y L V S T D B) (hf : Family J b I P)
    (hg : 244 ≤ BandGrid.g J b) (hb : 1 ≤ b) (hv : m * MinorBand.R J b I ≤ v)
    (hr : ∀ a ∈ tags I P y, product (r a) = a) {e : Edge I P m}
    (he : e ∈ edges F r (2^y) i (tags I P y) S T) (hw : wt D B e.2.1 ≠ 0) :
    left r e ∈ vertices I P (m+1) (2^i*2^y*L) L V := by
  obtain ⟨hem,hz,_,⟨hu,_,hu'⟩,_⟩ := Finset.mem_filter.mp he
  obtain ⟨hac,hp⟩ := Finset.mem_product.mp hem
  obtain ⟨hac',hcop⟩ := Finset.mem_filter.mp hac
  obtain ⟨ha,hc⟩ := Finset.mem_product.mp hac'
  obtain ⟨hpa,_⟩ := Finset.mem_product.mp hp
  obtain ⟨hh,hg'⟩ := Finset.mem_product.mp hpa
  have hs := h.right (Finset.mem_product.mp hg').2
  have hl := h.left (Finset.mem_product.mp hh).1
  have hprod := MinorPieces.size hf e.2.2.2
  have hd := dyad hf he
  have hA := PairTags.bounds hf hg y _ ha
  have hC := PairTags.bounds hf hg y _ hc
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
    Finset.mem_product.mpr ⟨hl,hs⟩⟩,(unique_fill _ _ _).mpr ⟨hu,hu'⟩,?_⟩
  rw [position hr he]
  refine ⟨MinorPrimitive.left h ((large h hb).trans_le hA.2.1) hA.2.2.1 hC.1 hC.2.2.1 hcop
      (z:=z e) (abs_le.mpr (Finset.mem_Icc.mp hz)) (p:=e.2.1)
      (Finset.mem_filter.mpr ⟨hpa,hw,rfl⟩) _ hprod.1
      (hprod.2.trans (Nat.pow_le_pow_right (by decide) hv)),?_,?_⟩
  · exact Nat.mul_le_mul (Nat.mul_le_mul hd.1 hC.2.1) (Finset.mem_Ioc.mp hl).1.le
  refine (Nat.mul_le_mul (Nat.mul_le_mul hd.2.le hC.2.2.1.le) (Finset.mem_Ioc.mp hl).2).trans ?_
  calc
    _ = 8*(2^i*2^y*L) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

set_option maxHeartbeats 850000 in
theorem both (h : Box b N k v y L V S T D B) (hf : Family J b I P)
    (hg : 244 ≤ BandGrid.g J b) (hb : 1 ≤ b) (hv : m * MinorBand.R J b I ≤ v)
    (hr : ∀ a ∈ tags I P y, product (r a) = a) {e : Edge I P m}
    (he : e ∈ edges F r (2^y) i (tags I P y) S T) (hw : wt D B e.2.1 ≠ 0) :
    left r e ∈ vertices I P (m+1) (2^i*2^y*L) L V ∧
    right r e ∈ vertices I P (m+1) (2^i*2^y*L) L V := by
  refine ⟨first h hf hg hb hv hr he hw,first h hf hg hb hv hr (reverse_mem e he) ?_⟩
  simpa only [wt,rev,Prod.fst_swap,Prod.snd_swap,mul_comm] using hw

end BPSW.MinorBoth
end

/- Adapted from BPSW.MinorIdentity in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorIdentity

open BPSW.MinorVertex BPSW.MinorArray BPSW.MinorCount BPSW.MinorFlat BPSW.TagChoice
open BPSW.MinorFill BPSW.MinorPad BPSW.MinorCell BPSW.BandFamily BPSW.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open BPSW.MinorGraph

open BPSW.MinorVector BPSW.MinorAction BPSW.MinorEnds BPSW.MinorFactor
set_option maxHeartbeats 850000 in
theorem identity (h : Box b N k v y L V S T D B) (hf : Family J b I P)
    (hg : 244 ≤ BandGrid.g J b) (hb : 1 ≤ b) (hv : m * MinorBand.R J b I ≤ v)
    (hr : ∀ a ∈ tags I P y, product (r a) = a) (F : Tests I P (m+1)) (i : ℕ) :
    MinorLayer.sum b (2^y) (tags I P y) (MinorMask.coeff S T D B (MinorPieces.piece F r i)) =
      (fee I P i:ℂ)*form (vertices I P (m+1) (2^i*2^y*L) L V) (MinorFactor.mass I P (m+1))
        (vec S T D B) (act (vertices I P (m+1) (2^i*2^y*L) L V)
          (K F r b (2^y) i (tags I P y) (Finset.Ioc L (2*L)) (Finset.Ioc V (2*V))) (vec S T D B)) := by
  rw [flat,K,MinorPush.expand,Finset.mul_sum]
  have hs := MinorFactor.subset h F r (tags I P y) (2^y) i
  refine Eq.trans ?_ (Finset.sum_subset hs ?_)
  · refine Finset.sum_congr rfl fun e he => ?_
    have heq := MinorFactor.combine hf e i (2^y) _ _ (inside D B he)
    split
    · exact heq.symm
    next hn =>
      have hw : wt D B e.2.1 = 0 := by
        by_contra hh
        exact hn (MinorBoth.both h hf hg hb hv hr he hh)
      simp [hw]
  intro e he hn
  rcases outside D B he hn with hl | hr'
  · simp [hl]
  simp [hr']

end BPSW.MinorIdentity
end

/- Adapted from BPSW.MinorSaving in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.MinorSaving

set_option maxHeartbeats 850000 in
private theorem linear_le (n : ℕ) (hn : 8 ≤ n) : 16*n ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
      rw [pow_succ]
      exact (show 16*(n+1) ≤ (16*n)*2 by omega).trans (Nat.mul_le_mul_right 2 ih)

set_option maxHeartbeats 850000 in
private theorem support {n q H : ℕ} (hn : 32 ≤ n) (hq : n = 2*q)
    (hH : 1 ≤ H) (hpow : H^2 ≤ 2^n) : 16*(16*(1024*q*H+1)) ≤ 4^n := by
  have hH' : H ≤ (2:ℕ)^q := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp
    rwa [← pow_mul, mul_comm q 2, ← hq]
  have hqH : 1 ≤ q*H := Nat.mul_pos (by omega) hH
  have hC : 16*(1024*q*H+1) ≤ n*2^n := calc
    _ ≤ 16*(1024*q*H+q*H) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hqH _)
    _ = 16400*(q*H) := by ring
    _ ≤ 32768*(q*H) := Nat.mul_le_mul_right _ (by decide)
    _ = n*((2:ℕ)^14*H) := by rw [hq]; ring
    _ ≤ n*((2:ℕ)^14*2^q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hH')
    _ = n*2^(14+q) := by rw [pow_add]
    _ ≤ n*2^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ 16*(n*2^n) := Nat.mul_le_mul_left _ hC
    _ = (16*n)*2^n := by rw [mul_assoc]
    _ ≤ 2^n*2^n := Nat.mul_le_mul_right _ (linear_le n (by omega))
    _ = _ := (mul_pow (2 : ℕ) 2 n).symm

set_option maxHeartbeats 850000 in
theorem bound {b U V H n q : ℕ} {x μ : ℝ} (hx : 0 ≤ x) (hμ : 0 ≤ μ)
    (hb : 1 ≤ b) (hU : 0 < U) (hV : 0 < V) (hn : 32 ≤ n) (hq : n = 2*q)
    (hH : 1 ≤ H) (hpow : H^2 ≤ 2^n)
    (hm : μ*(b:ℝ)^(26*n) ≤ 16*(U:ℝ)*V)
    (hc : x^n * (16*(U:ℝ)*V*(b:ℝ)^8) ≤
      (16*(U:ℝ)*V*(b:ℝ)^8)^n * ↑(16*(1024*q*H+1):ℕ) * ((b:ℝ)^4)^2 * μ) :
    x ≤ 64*(U:ℝ)*V/(b:ℝ)^18 := by
  let B : ℝ := b
  let W : ℝ := 16*(U:ℝ)*V
  let E : ℝ := W*B^8
  let C : ℝ := ↑(16*(1024*q*H+1):ℕ)
  have hB : 0 < B := by
    change (0 : ℝ) < (b : ℝ)
    exact_mod_cast (show 0 < b by omega)
  have hW : 0 < W := by unfold W; positivity
  have hE : 0 < E := mul_pos hW (pow_pos hB _)
  have hCp : 0 ≤ C := Nat.cast_nonneg _
  have hCn : C ≤ (4:ℝ)^n := by
    have hh := (Nat.le_mul_of_pos_left (16*(1024*q*H+1)) (by decide : 0 < 16)).trans
      (support hn hq hH hpow)
    dsimp only [C]
    exact_mod_cast hh
  have hs : (x*B^26)^n ≤ (4*E)^n := by
    apply (mul_le_mul_iff_left₀ hE).mp
    calc
      _ = (x^n*E)*B^(26*n) := by rw [mul_pow x (B^26) n, pow_mul B 26 n]; ring
      _ ≤ (E^n*C*(B^4)^2*μ)*B^(26*n) :=
        mul_le_mul_of_nonneg_right hc (pow_nonneg hB.le _)
      _ = E^n*(B^4)^2*(C*(μ*B^(26*n))) := by ring
      _ ≤ E^n*(B^4)^2*((4:ℝ)^n*W) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hCn hm (mul_nonneg hμ (pow_nonneg hB.le _)) (by positivity))
          (mul_nonneg (pow_nonneg hE.le _) (sq_nonneg _))
      _ = _ := by
        rw [mul_pow (4:ℝ) E n, show (B^4)^2 = B^8 from (pow_mul B 4 2).symm]
        change E^n*B^8*((4:ℝ)^n*W) = ((4:ℝ)^n*E^n)*(W*B^8)
        ring
  have hr : x*B^26 ≤ 4*E :=
    (pow_le_pow_iff_left₀ (mul_nonneg hx (pow_nonneg hB.le _))
      (mul_nonneg (by positivity) hE.le) (by omega : n ≠ 0)).mp hs
  apply (le_div_iff₀ (pow_pos hB 18)).mpr
  apply (mul_le_mul_iff_left₀ (pow_pos hB 8)).mp
  calc
    _ = x*B^26 := by rw [mul_assoc, ← pow_add]
    _ ≤ 4*E := hr
    _ = _ := by unfold E W B; ring

end BPSW.MinorSaving
end

/- Adapted from BPSW.MinorBilinear in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorBilinear

open BPSW.MinorAction BPSW.MinorNear BPSW.MinorSupport BPSW.MinorReturn
variable {α : Type} {E : Finset α} {K : α → α → ℂ} {P : α → Pos} {U H b V j : ℕ}
  {w : ℝ} {f g : α → ℂ} {F : Pos → ℂ}

set_option maxHeartbeats 850000 in
theorem bound (h : Geometry E K P U H) (hs : MinorAction.Symm E K)
    (hw : 0 ≤ w) (hb : 1 ≤ b) (hV : 0 < V) (hn : 32 ≤ 2*2^j)
    (hH : 1 ≤ H) (hpow : H^2 ≤ 2^(2*2^j))
    (hf : ∀ x ∈ E, f x = F (P x)) (hB : ∀ p ∈ E.image P, ‖F p‖ ≤ (b:ℝ)^4)
    (he : energy E w f ≤ 16*(U:ℝ)*V*b^8) (hg : energy E w g ≤ 16*(U:ℝ)*V*b^8)
    (hm : moment E K P w (2^j)*(b:ℝ)^(26*(2*2^j)) ≤ 16*(U:ℝ)*V) :
    ‖form E w f (act E K g)‖ ≤ 64*(U:ℝ)*V/b^18 := by
  have hU := h.pos
  exact MinorSaving.bound (norm_nonneg _) (Finset.sum_nonneg fun _ _ => nonneg hw _ _)
    hb hU hV hn rfl hH hpow hm (contract h hs hw (by positivity) hf hB he hg j)

end BPSW.MinorBilinear
end

/- Adapted from BPSW.MinorTransfer in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorTransfer

open BPSW.MinorVertex BPSW.MinorArray BPSW.MinorCount BPSW.MinorFlat BPSW.TagChoice
open BPSW.MinorFill BPSW.MinorPad BPSW.MinorCell BPSW.BandFamily BPSW.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}
open BPSW.MinorGraph

open BPSW.MinorVector BPSW.MinorAction BPSW.MinorFactor BPSW.MinorReturn

set_option maxHeartbeats 850000 in
noncomputable def ret (F : Tests I P (m+1)) (r : ℕ → Tags I P)
    (b y i L V q : ℕ) :=
  moment (vertices I P (m+1) (2^i*2^y*L) L V)
    (K F r b (2^y) i (tags I P y) (Finset.Ioc L (2*L)) (Finset.Ioc V (2*V))) pos
    (MinorFactor.mass I P (m+1)) q

set_option maxHeartbeats 850000 in
private theorem scale {x : ℂ} {d Y : ℕ} (hV : 0 ≤ MinorProb.V I P)
    (ht : MinorProb.V I P ≤ b) (hb : 1 ≤ b) (hd : 0 < d)
    (hh : ‖x‖ ≤ 64*↑(d*Y*L:ℕ)*V/(b:ℝ)^18) :
    ‖(↑((MinorProb.V I P)^2/(d:ℝ)):ℂ)*x‖ ≤ 238*(L:ℝ)*V*Y/b^16 := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ hV ht 2)
    (by positivity : 0 ≤ (d:ℝ))) hh (norm_nonneg _) (by positivity)).trans ?_
  push_cast
  calc
    _ = 64*(L:ℝ)*V*Y/b^16 := by field_simp
    _ ≤ _ := by gcongr; norm_num

set_option maxHeartbeats 850000 in
theorem transfer (h : Box b N k v y L V S T D B) (hf : Family J b I P)
    (hg : 244 ≤ BandGrid.g J b) (hb : 1 ≤ b) (hv : m * MinorBand.R J b I ≤ v)
    (ht : MinorProb.V I P ≤ b) (hW : ∀ i ∈ I, ∀ p ∈ P i, p ≤ 2^v)
    (hr : ∀ a ∈ tags I P y, product (r a) = a) {j : ℕ} (hn : 32 ≤ 2*2^j)
    (hp : (2^i*2^y)^2 ≤ 2^(2*2^j))
    (hm : ret F r b y i L V (2^j)*(b:ℝ)^(26*(2*2^j)) ≤ 16*↑(2^i*2^y*L:ℕ)*V) :
    ‖MinorLayer.sum b (2^y) (tags I P y) (MinorMask.coeff S T D B (MinorPieces.piece F r i))‖ ≤
      238*(L:ℝ)*V*↑(2^y:ℕ)/b^16 := by
  let U := 2^i*2^y*L
  let E := vertices I P (m+1) U L V
  have hv' := zero_lt_one.trans_le (MinorVertex.one_le hf)
  obtain ⟨_,_,hl,hV⟩ := limits h
  have hL : 0 < L := lt_of_lt_of_le (by positivity) hl
  obtain ⟨G,hG⟩ := MinorVector.const h hf (by omega) hW (m+1) U
  have hB (p) (hp : p ∈ E.image pos) : ‖G p‖ ≤ (b:ℝ)^4 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    rw [← hG x hx]
    exact MinorVector.size h _
  have he := MinorVertex.energy (m:=m+1) (U:=U) (L:=L) (V:=V) hf (vec S T D B)
    (fun x _ => MinorVector.size h x)
  rw [MinorIdentity.identity h hf hg hb hv hr]
  refine scale hv'.le ht hb (by positivity) ?_
  exact MinorBilinear.bound (MinorGeometry.geometry hf hr (by positivity) _ _ _ _ _ _ _)
    (MinorGraph.symm _ _ _ _ _ _ _ _ _) (by unfold MinorFactor.mass; positivity) hb hV hn
    (by exact Nat.one_le_iff_ne_zero.mpr (by positivity)) hp hG hB he he hm

end BPSW.MinorTransfer
end

