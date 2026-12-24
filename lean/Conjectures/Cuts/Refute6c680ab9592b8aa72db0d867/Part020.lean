import Conjectures.Cuts.Refute6c680ab9592b8aa72db0d867.Part019
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.Order.Ring.Nat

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

/- Adapted from BPSW.WideBlocks in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.WideBlocks

open BPSW.BalanceWave BPSW.WideDiff BPSW.TwistSeries
variable {b q j u a m : ℕ} {χ : DirichletCharacter ℂ q} {z : ℂ} {R : ℝ}

set_option maxHeartbeats 850000 in
noncomputable def weight (σ : ℝ) (N n : ℕ) := Real.exp (σ*(Real.log N - Real.log n))

set_option maxHeartbeats 850000 in
noncomputable def total (χ : DirichletCharacter ℂ q) (z : ℂ) (N : ℕ) :=
  ∑ n ∈ Finset.Ioc N (2*N), (weight z.re N n:ℂ) * χ n * spin z.im n

set_option maxHeartbeats 850000 in
theorem split (χ : DirichletCharacter ℂ q) (z : ℂ) (N : ℕ) :
    (∑ n ∈ Finset.Ioc N (2*N), wave χ z n) =
    (Real.exp (-z.re*Real.log N):ℂ)*total χ z N := by
  rw [total,Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have h := Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hn).1
  simp only [wave,if_neg h.ne',weight,spin,Complex.ofReal_exp,Complex.ofReal_mul,
    Complex.ofReal_neg,Complex.ofReal_sub]
  rw [show -z * ↑(Real.log n) = -↑z.re * ↑(Real.log N) +
      (↑z.re * (↑(Real.log N) - ↑(Real.log n)) +
        -↑(Real.log n) * (↑z.im * Complex.I)) by
        linear_combination -(Real.log n:ℂ) * (Complex.re_add_im z).symm,
    Complex.exp_add,Complex.exp_add]
  ring

set_option maxHeartbeats 850000 in
theorem block (hz : |z.re-1| ≤ 4*R)
    (hp : Real.exp (4*R*((j:ℝ)*Real.log 2)) / (2:ℝ)^u ≤ 1/(b:ℝ)^2)
    (h : ‖total χ z (2^j)‖ ≤ 5*(↑((2:ℕ)^j):ℝ)/(2:ℝ)^u) :
    ‖∑ n ∈ Finset.Ioc (2^j) (2*2^j), wave χ z n‖ ≤ 5/(b:ℝ)^2 := by
  rw [split,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  have ht := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (show 1-z.re ≤ 4*R by linarith [(abs_le.mp hz).1])
    (by positivity : 0 ≤ (j:ℝ)*Real.log 2))
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans ?_
  calc
    _ = 5 * (Real.exp ((1-z.re)*((j:ℝ)*Real.log 2)) / (2:ℝ)^u) := by
      rw [show (1-z.re)*((j:ℝ)*Real.log 2) =
        -z.re*((j:ℝ)*Real.log 2) + (j:ℝ)*Real.log 2 by ring,Real.exp_add,
        Real.exp_nat_mul,Real.exp_log (by norm_num),Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right ht
      (by positivity : 0 ≤ (2:ℝ)^u)).trans hp) (by norm_num : (0:ℝ) ≤ 5)).trans_eq (by ring)

set_option maxHeartbeats 850000 in
theorem bound (hb : 64 ≤ b) (ha : a ≤ m) (hm : m ≤ 5*b)
    (hz : |z.re-1| ≤ 4*R)
    (hp : ∀ j : ℕ, j ≤ 5*b → Real.exp (4*R*((j:ℝ)*Real.log 2)) / (2:ℝ)^u ≤ 1/(b:ℝ)^2)
    (h : ∀ j : ℕ, a ≤ j → j < m → ‖total χ z (2^j)‖ ≤ 5*(↑((2:ℕ)^j):ℝ)/(2:ℝ)^u) :
    ‖S χ (2^m) z‖ ≤ ‖S χ (2^a) z‖ + 1 := by
  have he (k : ℕ) (hl : a ≤ k) (hu : k ≤ m) :
      ‖S χ (2^k) z‖ ≤ ‖S χ (2^a) z‖ + k*(5/(b:ℝ)^2) := by
    induction k, hl using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (by positivity)
    | succ k hk ih =>
      have hnext : S χ (2^(k+1)) z =
          S χ (2^k) z + ∑ n ∈ Finset.Ioc (2^k) (2*2^k), wave χ z n := by
        rw [S,S,pow_succ',Finset.sum_Ioc_consecutive _ (Nat.zero_le _) (by omega)]
      rw [hnext]
      refine (norm_add_le _ _).trans ((add_le_add (ih (by omega))
        (block hz (hp k (by omega)) (h k hk hu))).trans_eq ?_)
      push_cast
      ring
  refine (he m ha le_rfl).trans (add_le_add le_rfl ?_)
  have hm' : (m:ℝ) ≤ 5*(b:ℝ) := by exact_mod_cast hm
  have hb' : (64:ℝ) ≤ b := by exact_mod_cast hb
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith

end BPSW.WideBlocks
end

/- Adapted from BPSW.GramDual in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.GramDual

open scoped ComplexConjugate

set_option maxHeartbeats 850000 in
theorem bound {α β : Type} (E : Finset α) (I : Finset β) (F : α → β → ℂ)
    (a : β → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hr : ∀ i ∈ E, (∑ j ∈ E, ‖∑ v ∈ I, F i v * conj (F j v)‖) ≤ R) :
    (∑ i ∈ E, ‖∑ v ∈ I, a v * F i v‖^2) ≤ R * ∑ v ∈ I, ‖a v‖^2 := by
  let c (i : α) := conj (∑ v ∈ I, a v * F i v)
  let d (v : β) := ∑ i ∈ E, c i * F i v
  let H (i j : α) := ∑ v ∈ I, F i v * conj (F j v)
  let S := ∑ i ∈ E, ‖∑ v ∈ I, a v * F i v‖^2
  have hs : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he (i j : α) : H i j = conj (H j i) := by
    simp only [H,map_sum,map_mul,starRingEnd_self_apply]
    exact Finset.sum_congr rfl fun v _ => mul_comm _ _
  have hD : (∑ v ∈ I, ‖d v‖^2) ≤ R*S := by
    refine (le_abs_self _).trans ?_
    unfold d
    rw [← Real.norm_eq_abs,← Complex.norm_real,SignalMatrix.energy]
    refine (SignalMatrix.schur E c H (fun i _ j _ => by rw [he i j,Complex.norm_conj]) hr).trans_eq ?_
    simp only [c,Complex.norm_conj,S]
  have hid : (S:ℂ) = ∑ v ∈ I, a v * d v := by
    simp only [S,Complex.ofReal_sum,Complex.ofReal_pow,← Complex.mul_conj']
    simp only [d,Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (∑ v ∈ I, a v * F i v) * c i = _
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => by ring
  have ht : S ≤ ∑ v ∈ I, ‖a v‖ * ‖d v‖ := by
    conv_lhs => rw [← abs_of_nonneg hs, ← Real.norm_eq_abs, ← Complex.norm_real,hid]
    exact (norm_sum_le _ _).trans_eq (by simp only [norm_mul])
  have hu : S^2 ≤ (∑ v ∈ I, ‖a v‖^2) * (R*S) :=
    (pow_le_pow_left₀ hs ht 2).trans
      ((Finset.sum_mul_sq_le_sq_mul_sq I (fun v => ‖a v‖) (fun v => ‖d v‖)).trans
        (mul_le_mul_of_nonneg_left hD (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  rcases hs.eq_or_lt with hz | hp
  · exact hz.ge.trans (mul_nonneg hR (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  apply le_of_mul_le_mul_right _ hp
  change S*S ≤ R*(∑ v ∈ I, ‖a v‖^2)*S
  rw [← pow_two]
  exact hu.trans_eq (by ring)

end BPSW.GramDual
end

/- Adapted from BPSW.SignalPhase in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.SignalPhase

open BPSW.ArcNode BPSW.ArcSmooth

set_option maxHeartbeats 850000 in
noncomputable def rot (P H : ℕ) (k : ℤ) (n : ℕ) : ℂ :=
  e (Real.log ((n:ℝ) / H) / P * k)

set_option maxHeartbeats 850000 in
theorem norm_rot (P H : ℕ) (k : ℤ) (n : ℕ) : ‖rot P H k n‖ = 1 := norm_e _

set_option maxHeartbeats 850000 in
theorem mul {H V u v : ℕ} (hH : 0 < H) (hV : 0 < V) (hu : 0 < u) (hv : 0 < v)
    (P : ℕ) (k : ℤ) :
    rot P (H*V) k (u*v) = rot P H k u * rot P V k v := by
  unfold rot
  rw [Nat.cast_mul,Nat.cast_mul,← div_mul_div_comm,Real.log_mul (by positivity) (by positivity), add_div,add_mul,e_add]

variable {q G : ℕ} [NeZero q] [NeZero G]

set_option maxHeartbeats 850000 in
theorem classify (A : Finset ℕ) (f : ℕ → ℂ) (g : ZMod q → ℂ) :
    (∑ a ∈ A, f a * g a) = ∑ z : ZMod q,
        (∑ a ∈ A with (↑(a:ℕ):ZMod q) = z, f a) * g z := by
  simp only [Finset.sum_filter,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => by simp

set_option maxHeartbeats 850000 in
noncomputable def peak (G : ℕ) [NeZero G] (r : ℤ) (a : ℕ) :=
  ZMod.stdAddChar ((r:ZMod G) * (-(a:ZMod G)))

set_option maxHeartbeats 850000 in
noncomputable def twist (c : ℕ) (z x : ZMod q) :=
  ZMod.stdAddChar ((c:ZMod q)*z*(x-1))

set_option maxHeartbeats 850000 in
noncomputable def short (G : ℕ) [NeZero G] (r : ℤ) (P Y : ℕ) (A : Finset ℕ)
    (z : ZMod q) (k : ℤ) :=
  (∑ a ∈ A with (↑(a:ℕ):ZMod q) = z, peak G r a * rot P Y k a) / (Y:ℂ)

set_option maxHeartbeats 850000 in
noncomputable def long (c P L : ℕ) (S T : Finset ℕ) (D B : ℕ → ℝ)
    (z : ZMod q) (k : ℤ) :=
  (∑ u ∈ S, ∑ v ∈ T, (↑(D u * B v):ℂ) * twist c z (↑(u*v:ℕ)) * rot P L k (u*v)) / (L:ℂ)

set_option maxHeartbeats 850000 in
noncomputable def left (P H : ℕ) (S : Finset ℕ) (D : ℕ → ℝ)
    (x : ZMod q) (k : ℤ) :=
  (∑ u ∈ S with (↑(u:ℕ):ZMod q) = x, (D u:ℂ) * rot P H k u) / (H:ℂ)

set_option maxHeartbeats 850000 in
noncomputable def right (c P V : ℕ) (T : Finset ℕ) (B : ℕ → ℝ)
    (z x : ZMod q) (k : ℤ) :=
  (∑ v ∈ T, (B v:ℂ) * twist c z (x*v) * rot P V k v) / (V:ℂ)

end BPSW.SignalPhase
end

/- Adapted from BPSW.GramRight in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.GramRight

open scoped ComplexConjugate
open BPSW.SignalPhase

set_option maxHeartbeats 850000 in
noncomputable def mat (P V : ℕ) (k l : ℤ) :=
  ∑ v ∈ Finset.Ioc V (2*V), rot P V k v * conj (rot P V l v)

set_option maxHeartbeats 850000 in
theorem bound {q : ℕ} [NeZero q] {P V b : ℕ} {E : Finset ℤ} {T : Finset ℕ}
    {B : ℕ → ℝ} (hv : 0 < V) (ht : T ⊆ Finset.Ioc V (2*V))
    (hb : ∀ v ∈ T, |B v| ≤ (b:ℝ)^2)
    (hr : ∀ k ∈ E, (∑ l ∈ E, ‖mat P V k l‖) ≤ (V:ℝ)*P*(b:ℝ)^2)
    (c : ℕ) (z x : ZMod q) :
    (∑ k ∈ E, ‖right c P V T B z x k‖^2) ≤ (P:ℝ)*(b:ℝ)^6 := by
  let I := Finset.Ioc V (2*V)
  let a (v : ℕ) := if v ∈ T then (B v:ℂ) * twist c z (x*v) else 0
  have ha (v : ℕ) : ‖a v‖^2 ≤ (b:ℝ)^4 := by
    by_cases h : v ∈ T
    · simp only [a,if_pos h,twist,norm_mul,ArcOrtho.norm_char,mul_one,
        Complex.norm_real,Real.norm_eq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hb v h) 2).trans_eq (by ring)
    · simp only [a,if_neg h,norm_zero]
      norm_num
  have hs : (∑ v ∈ I, ‖a v‖^2) ≤ (V:ℝ)*(b:ℝ)^4 := by
    have hc : I.card = V := by unfold I; rw [Nat.card_Ioc]; omega
    refine (Finset.sum_le_sum fun v (_ : v ∈ I) => ha v).trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul,hc]
  have hid (k : ℤ) : right c P V T B z x k =
      (∑ v ∈ I, a v * rot P V k v)/(V:ℂ) := by
    unfold right
    congr 1
    rw [← Finset.sum_subset (show T ⊆ I from ht) (f := fun v => a v * rot P V k v)
      (fun v _ hv' => by simp [a,hv'])]
    exact Finset.sum_congr rfl fun v h => by simp only [a,if_pos h]
  simp only [hid,norm_div,Complex.norm_natCast,div_pow,← Finset.sum_div]
  apply (div_le_iff₀ (by positivity : 0 < (V:ℝ)^2)).mpr
  exact (GramDual.bound E I (rot P V) a (by positivity : 0 ≤ (V:ℝ)*P*(b:ℝ)^2) hr).trans
    ((mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (V:ℝ)*P*(b:ℝ)^2)).trans_eq (by ring))

end BPSW.GramRight
end

/- Adapted from BPSW.SignalHarmonic in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.SignalHarmonic

set_option maxHeartbeats 650000 in
private theorem compare {X : ℕ} (S : Finset ℕ) (d : ℕ → ℕ)
    (hd : ∀ r ∈ S, d r ∈ Finset.Icc 1 X) (hi : Set.InjOn d (S : Set ℕ)) :
    (∑ r ∈ S, 1/(d r:ℝ)) ≤ 1 + Real.log X := by
  have hs : S.image d ⊆ Finset.Icc 1 X := by
    intro k hk
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
    exact hd r hr
  calc
    _ = ∑ k ∈ S.image d, 1/(k:ℝ) := by rw [Finset.sum_image hi]
    _ ≤ ∑ k ∈ Finset.Icc 1 X, 1/(k:ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun k _ _ => div_nonneg zero_le_one (Nat.cast_nonneg k))
    _ = (harmonic X : ℝ) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      simp only [one_div, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ _ := harmonic_le_one_add_log X

set_option maxHeartbeats 650000 in
theorem bound {E : Finset ℕ} {n X : ℕ}
    (hE : E ⊆ Finset.Icc 1 X) (hn : n ∈ E) :
    (∑ r ∈ E, 1 / |(n:ℝ)-(r:ℝ)|) ≤ 2*(1+Real.log X) := by
  let S := E.filter (fun r => r < n)
  let T := E.filter (fun r => n < r)
  let w (r : ℕ) : ℝ := 1 / |(n:ℝ)-(r:ℝ)|
  have hnX := (Finset.mem_Icc.mp (hE hn)).2
  have hs (r : ℕ) (hr : r ∈ S) : r < n := (Finset.mem_filter.mp hr).2
  have ht (r : ℕ) (hr : r ∈ T) : n < r := (Finset.mem_filter.mp hr).2
  have hS : (∑ r ∈ S, w r) ≤ 1 + Real.log X := by
    calc
      _ = ∑ r ∈ S, 1/((n-r:ℕ):ℝ) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hle : r ≤ n := (hs r hr).le
        have hre : (r:ℝ) ≤ n := by exact_mod_cast hle
        simp only [w, abs_of_nonneg (sub_nonneg.mpr hre), Nat.cast_sub hle]
      _ ≤ _ := by
        refine compare S (fun r => n-r) ?_ ?_
        · intro r hr
          have := hs r hr
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro a ha b hb he
          have h₁ := hs a ha
          have h₂ := hs b hb
          change n-a = n-b at he
          omega
  have hT : (∑ r ∈ T, w r) ≤ 1 + Real.log X := by
    calc
      _ = ∑ r ∈ T, 1/((r-n:ℕ):ℝ) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hle : n ≤ r := (ht r hr).le
        have hre : (n:ℝ) ≤ r := by exact_mod_cast hle
        simp only [w, abs_of_nonpos (sub_nonpos.mpr hre), neg_sub, Nat.cast_sub hle]
      _ ≤ _ := by
        refine compare T (fun r => r-n) ?_ ?_
        · intro r hr
          have hrE := (Finset.mem_filter.mp hr).1
          have hrX := (Finset.mem_Icc.mp (hE hrE)).2
          have := ht r hr
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro a ha b hb he
          have h₁ := ht a ha
          have h₂ := ht b hb
          change a-n = b-n at he
          omega
  have hsplit : (∑ r ∈ S, w r) + (∑ r ∈ T, w r) = ∑ r ∈ E, w r := by
    simp only [S, T, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rcases lt_trichotomy r n with h | rfl | h
    · simp [h, not_lt_of_ge h.le]
    · simp [w]
    · simp [h, not_lt_of_ge h.le]
  change (∑ r ∈ E, w r) ≤ _
  rw [← hsplit]
  linarith only [hS, hT]

end BPSW.SignalHarmonic
end

/- Adapted from BPSW.GramKernel in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.GramKernel

open scoped ComplexConjugate
open BPSW.SignalPhase BPSW.ArcNode BPSW.ArcSmooth BPSW.ArcGrid BPSW.GramRight

set_option maxHeartbeats 850000 in
theorem conj_e (t : ℝ) : conj (e t) = e (-t) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_neg]
  ring

set_option maxHeartbeats 850000 in
theorem kernel (P V : ℕ) (k l : ℤ) :
    ‖mat P V k l‖ = ‖∑ v ∈ Finset.Ioc V (2*V), rot P V (↑(k-l).natAbs) v‖ := by
  have he (v : ℕ) : rot P V k v * conj (rot P V l v) = rot P V (k-l) v := by
    unfold rot
    rw [conj_e,← e_add,Int.cast_sub]
    congr 1
    ring
  simp only [mat,he]
  rcases le_total l k with h | h
  · rw [show (↑(k-l).natAbs:ℤ) = k-l by omega]
  rw [show (↑(k-l).natAbs:ℤ) = -(k-l) by omega,← Complex.norm_conj
    (∑ v ∈ Finset.Ioc V (2*V), rot P V (k-l) v)]
  simp only [map_sum,rot,conj_e,Int.cast_neg,mul_neg]

set_option maxHeartbeats 850000 in
theorem harmonic {m : ℕ} {E : Finset ℤ} (h : E ⊆ freq m) (k : ℤ) (hk : k ∈ E) :
    (∑ l ∈ E, 1/((k-l).natAbs:ℝ)) ≤ 2*(1+Real.log (2*m+1:ℕ)) := by
  let f (l : ℤ) := (l + m + 1).toNat
  have hf (l : ℤ) (hl : l ∈ E) : -(m:ℤ) ≤ l ∧ l ≤ m := Finset.mem_Icc.mp (h hl)
  have hi : Set.InjOn f (E : Set ℤ) := by
    intro a ha b hb he
    have := hf a ha
    have := hf b hb
    unfold f at he
    omega
  have hu : E.image f ⊆ Finset.Icc 1 (2*m+1) := by
    refine Finset.image_subset_iff.mpr fun l hl => Finset.mem_Icc.mpr ?_
    have := hf l hl
    unfold f
    constructor <;> omega
  have hh := SignalHarmonic.bound hu (Finset.mem_image_of_mem f hk)
  rw [Finset.sum_image hi] at hh
  refine le_trans (le_of_eq ?_) hh
  refine Finset.sum_congr rfl fun l hl => ?_
  have he : (k-l) = (f k:ℤ) - f l := by
    have := hf k hk
    have := hf l hl
    unfold f
    omega
  rw [he]
  simp

end BPSW.GramKernel
end

/- Adapted from BPSW.DiffCauchy in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.DiffCauchy

open scoped ComplexConjugate

set_option maxHeartbeats 850000 in
theorem bound {Q V : ℕ} (F : ℕ → ℕ → ℂ) {s : ℂ} {R W : ℝ} (hq : 0 < Q)
    (hR : 0 ≤ R) (hQ : 1 ≤ (Q:ℝ)*R) (hw : 0 ≤ W) (hW : 4*R ≤ W^2)
    (hs : ∀ i < Q, (∑ n ∈ Finset.Ioc 0 (2*V), F i n) = s)
    (hd : ∀ i < Q, (∑ n ∈ Finset.Ioc 0 (2*V), ‖F i n‖^2) ≤ (V:ℝ))
    (hoff : ∀ i < Q, ∀ k < Q, i < k →
      ‖∑ n ∈ Finset.Ioc 0 (2*V), F i n * conj (F k n)‖ ≤ (V:ℝ)*R) :
    ‖s‖ ≤ (V:ℝ)*W := by
  let I := Finset.Ioc 0 (2*V)
  let E := Finset.range Q
  let H (i k : ℕ) := ∑ n ∈ I, F i n * conj (F k n)
  have he (i k : ℕ) : H i k = conj (H k i) := by
    simp only [H,map_sum,map_mul,starRingEnd_self_apply]
    exact Finset.sum_congr rfl fun n _ => mul_comm _ _
  have hr (i : ℕ) (hi : i ∈ E) : (∑ k ∈ E, ‖H i k‖) ≤ 2*(Q:ℝ)*V*R := by
    have h₁ := Finset.mem_range.mp hi
    have ht (k : ℕ) (hk : k ∈ E) :
        ‖H i k‖ ≤ (if k = i then (V:ℝ) else 0) + V*R := by
      have h₂ := Finset.mem_range.mp hk
      rcases lt_trichotomy i k with h | rfl | h
      · exact (hoff _ h₁ _ h₂ h).trans (le_add_of_nonneg_left (by split <;> positivity))
      · rw [if_pos rfl]
        refine (norm_sum_le _ _).trans ?_
        simp only [norm_mul,Complex.norm_conj,← pow_two]
        exact (hd _ h₁).trans (le_add_of_nonneg_right (by positivity))
      · rw [he,Complex.norm_conj]
        exact (hoff _ h₂ _ h₁ h).trans (le_add_of_nonneg_left (by split <;> positivity))
    refine (Finset.sum_le_sum ht).trans ?_
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq' E i,if_pos hi,Finset.sum_const,
      nsmul_eq_mul,show E.card = Q from Finset.card_range Q]
    linarith only [mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg V)]
  have hen : (∑ n ∈ I, ‖∑ i ∈ E, F i n‖^2) ≤ 2*(Q:ℝ)*V*R*Q := by
    have hu := SignalMatrix.energy E I (fun _ => 1) F
    simp only [one_mul] at hu
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs,← Complex.norm_real,hu]
    refine (SignalMatrix.schur E (fun _ => 1) H
      (fun i _ k _ => by rw [he i k,Complex.norm_conj]) hr).trans_eq ?_
    simp [E]
  have hi : (∑ n ∈ I, ∑ i ∈ E, F i n) = (Q:ℂ)*s := by
    rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl fun i h => hs i (Finset.mem_range.mp h)).trans (by simp)
  have ht := (ArcCauchy.single I (fun n => ∑ i ∈ E, F i n)).trans
    (mul_le_mul_of_nonneg_left hen (Nat.cast_nonneg _))
  rw [hi,norm_mul,Complex.norm_natCast,show I.card = 2*V by simp [I],Nat.cast_mul,
    Nat.cast_ofNat] at ht
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hq : (0:ℝ) < Q)
  apply le_of_sq_le_sq _ (by positivity)
  exact ht.trans (by linarith only [mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ (Q:ℝ)^2*(V:ℝ)^2)])

end BPSW.DiffCauchy
end

/- Adapted from BPSW.DiffShift in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.DiffShift

open scoped ComplexConjugate
open BPSW.ArcNode BPSW.ArcSmooth

variable {V B i k : ℕ}

set_option maxHeartbeats 850000 in
theorem translate {α : Type} [AddCommMonoid α] (hb : B ≤ 2*V) (hi : i ≤ V)
    (f : ℕ → α) :
    (∑ n ∈ Finset.Ioc 0 (2*V), if n+i ∈ Finset.Ioc V B then f (n+i) else 0) =
      ∑ v ∈ Finset.Ioc V B, f v := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun n _ => n+i) (fun n hn => (Finset.mem_filter.mp hn).2)
    (fun n _ m _ he => by omega) ?_ (fun _ _ => rfl)
  intro v hv
  obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hv
  have he : v-i+i = v := by omega
  exact ⟨v-i,Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,by omega⟩,by rw [he]; exact hv⟩,he⟩

set_option maxHeartbeats 850000 in
noncomputable def line (V B : ℕ) (f : ℕ → ℝ) (i n : ℕ) :=
  if n+i ∈ Finset.Ioc V B then e (f (n+i)) else 0

set_option maxHeartbeats 850000 in
theorem pair (hb : B ≤ 2*V) (hi : i ≤ V) (hik : i ≤ k) (f : ℕ → ℝ) :
    (∑ n ∈ Finset.Ioc 0 (2*V), line V B f i n * conj (line V B f k n)) =
      ∑ v ∈ Finset.Ioc V (B-(k-i)), e (f v - f (v+(k-i))) := by
  rw [← translate (Nat.le_trans (Nat.sub_le B (k-i)) hb) hi]
  refine Finset.sum_congr rfl fun n _ => ?_
  have he : n+i+(k-i) = n+k := by omega
  simp only [line,Finset.mem_Ioc,he]
  split_ifs <;> first | omega | simp only [map_zero, zero_mul, mul_zero] | rw [GramKernel.conj_e,← e_add,sub_eq_add_neg]

set_option maxHeartbeats 850000 in
theorem bound {Q S L : ℕ} (f : ℕ → ℝ) {R W : ℝ} (hb : B ≤ 2*V) (hq : 0 < Q)
    (hs : Q*S ≤ L) (hl : L ≤ V)
    (hR : 0 ≤ R) (hQ : 1 ≤ (Q:ℝ)*R) (hw : 0 ≤ W) (hW : 4*R ≤ W^2)
    (hoff : ∀ h : ℕ, S ≤ h → h ≤ L →
      ‖∑ v ∈ Finset.Ioc V (B-h), e (f v - f (v+h))‖ ≤ (V:ℝ)*R) :
    ‖∑ n ∈ Finset.Ioc V B, e (f n)‖ ≤ (V:ℝ)*W := by
  have ht (i : ℕ) (hi : i < Q) : i*S ≤ L := (Nat.mul_le_mul_right S hi.le).trans hs
  refine DiffCauchy.bound (fun i => line V B f (i*S)) hq hR hQ hw hW ?_ ?_ ?_
  · intro i hi
    exact translate hb ((ht i hi).trans hl) (fun n => e (f n))
  · intro i hi
    have hc : (Finset.Ioc V B).card ≤ V := by rw [Nat.card_Ioc]; omega
    have he (n : ℕ) : ‖line V B f (i*S) n‖^2 =
        if n+i*S ∈ Finset.Ioc V B then (1:ℝ) else 0 := by
      unfold line
      split <;> simp [norm_e]
    simp only [he]
    rw [translate hb ((ht i hi).trans hl) (fun _ => (1:ℝ)),Finset.sum_const,
      nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr hc
  · intro i hi k hk hik
    rw [pair hb ((ht i hi).trans hl) (Nat.mul_le_mul_right S hik.le)]
    refine hoff _ ?_ ((Nat.sub_le _ _).trans (ht k hk))
    have hg := Nat.mul_le_mul_right S (show i+1 ≤ k from hik)
    rw [Nat.add_mul,one_mul] at hg
    omega

end BPSW.DiffShift
end

/- Adapted from BPSW.DyadTranslate in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.DyadTranslate

open BPSW.WideBlocks BPSW.TwistSeries
variable {N s q : ℕ} {σ : ℝ} {z : ℂ}

set_option maxHeartbeats 850000 in
noncomputable def W (σ : ℝ) (N n : ℕ) : ℝ :=
  if n ∈ Finset.Ioc N (2*N) then weight σ N n else 0

set_option maxHeartbeats 850000 in
private theorem unit (hs : 0 ≤ σ) {n : ℕ} (hn : n ∈ Finset.Ioc N (2*N)) :
    0 < weight σ N n ∧ weight σ N n ≤ 1 := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hn
  have hp : 0 < N := by omega
  exact ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hs
    (sub_nonpos.mpr (Real.log_le_log (by positivity) (Nat.cast_le.mpr hl.le))))⟩

set_option maxHeartbeats 850000 in
private theorem variation_point (hs : 0 ≤ σ) (hi : s ≤ N) (n : ℕ) :
    |W σ N (n+s) - W σ N n| ≤
      (if n ∈ Finset.Ioc (N-s) N then (2:ℝ) else 0) + (W σ N n - W σ N (n+s)) := by
  unfold W
  by_cases hn : n ∈ Finset.Ioc N (2*N)
  · rw [if_pos hn,abs_of_nonpos]
    · linarith [show (0:ℝ) ≤ (if n ∈ Finset.Ioc (N-s) N then 2 else 0) by split <;> norm_num]
    apply sub_nonpos.mpr
    split
    · have hp : 0 < n := Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hn).1
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (sub_le_sub_left (Real.log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_add_right n s))) _) hs)
    exact (unit hs hn).1.le
  rw [if_neg hn]
  split
  · next h =>
      have hh : n ∈ Finset.Ioc (N-s) N := by
        simp only [Finset.mem_Ioc] at hn h ⊢
        omega
      rw [if_pos hh,sub_zero,abs_of_pos (unit hs h).1]
      linarith [(unit hs h).2]
  split <;> norm_num

set_option maxHeartbeats 850000 in
theorem variation (hs : 0 ≤ σ) (hi : s ≤ N) :
    (∑ n ∈ Finset.Ioc 0 (2*N), |W σ N (n+s) - W σ N n|) ≤ 2*(s:ℝ) := by
  have he (i : ℕ) (h : i ≤ N) :
      ∑ n ∈ Finset.Ioc 0 (2*N), W σ N (n+i) =
        ∑ n ∈ Finset.Ioc N (2*N), weight σ N n :=
    DiffShift.translate le_rfl h _
  refine (Finset.sum_le_sum (fun n _ => variation_point hs hi n)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,he s hi,show
    (∑ n ∈ Finset.Ioc 0 (2*N), W σ N n) =
    ∑ n ∈ Finset.Ioc N (2*N), weight σ N n from he 0 (Nat.zero_le _),sub_self,add_zero,
    ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have hid : (Finset.Ioc 0 (2*N)).filter (fun n => n ∈ Finset.Ioc (N-s) N) =
      Finset.Ioc (N-s) N := by
    ext n
    simp only [Finset.mem_filter,Finset.mem_Ioc]
    omega
  rw [hid,Nat.card_Ioc,show N-(N-s)=s by omega,mul_comm]

set_option maxHeartbeats 850000 in
theorem shift (χ : DirichletCharacter ℂ q) (hs : 0 ≤ z.re) (hi : s ≤ N) (hq : q ∣ s) :
    ‖total χ z N - ∑ n ∈ Finset.Ioc N (2*N),
      (weight z.re N n:ℂ) * χ n * spin z.im (n+s)‖ ≤ 2*(s:ℝ) := by
  let F (n : ℕ) := χ n * spin z.im (n+s)
  have hχ (n : ℕ) : χ (↑(n+s : ℕ)) = χ n := by
    rw [Nat.cast_add,(ZMod.natCast_eq_zero_iff _ _).mpr hq,add_zero]
  have he : total χ z N = ∑ n ∈ Finset.Ioc 0 (2*N), (W z.re N (n+s):ℂ) * F n := by
    rw [total,← DiffShift.translate le_rfl hi]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [W,F,hχ,mul_assoc]
    split <;> simp
  have he' : (∑ n ∈ Finset.Ioc N (2*N), (weight z.re N n:ℂ) * χ n * spin z.im (n+s)) =
      ∑ n ∈ Finset.Ioc 0 (2*N), (W z.re N n:ℂ) * F n := by
    rw [← DiffShift.translate le_rfl (Nat.zero_le N)]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [W,F,Nat.add_zero,mul_assoc]
    split <;> simp
  rw [he,he',← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans (variation hs hi))
  intro n _
  rw [← sub_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (by
    unfold F
    rw [norm_mul,norm_spin,mul_one]
    exact χ.norm_le_one _)

end BPSW.DyadTranslate
end

/- Adapted from BPSW.DyadAverage in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.DyadAverage

open BPSW.WideBlocks BPSW.TwistSeries
variable {N U q : ℕ} {χ : DirichletCharacter ℂ q} {z : ℂ} {v : ℝ} {S : Finset ℕ}

set_option maxHeartbeats 850000 in
noncomputable def row (q U : ℕ) (t : ℝ) (n : ℕ) :=
  ∑ j ∈ Finset.Ioc 0 U, spin t (n+q*j)

set_option maxHeartbeats 850000 in
private theorem sums (hv : 0 ≤ v) (hs : 0 ≤ z.re)
    (hcard : (S.card:ℝ) ≤ N*v)
    (hrow : ∀ n ∈ Finset.Ioc N (2*N), n ∉ S → ‖row q U z.im n‖ ≤ 2*U*v) :
    ‖∑ n ∈ Finset.Ioc N (2*N), (weight z.re N n:ℂ) * χ n * row q U z.im n‖ ≤
      3*N*U*v := by
  let I := Finset.Ioc N (2*N)
  have hc : I.card = N := by unfold I; rw [Nat.card_Ioc]; omega
  have he (n : ℕ) (hn : n ∈ I) : ‖(weight z.re N n:ℂ) * χ n * row q U z.im n‖ ≤
      2*U*v + if n ∈ S then (U:ℝ) else 0 := by
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hn
    have hp : 0 < N := by omega
    have hw : ‖(weight z.re N n:ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real,weight,Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hs
        (sub_nonpos.mpr (Real.log_le_log (by positivity) (Nat.cast_le.mpr hl.le))))
    rw [norm_mul,norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ hw (norm_nonneg _)
      (χ.norm_le_one _))).trans ?_
    split
    · refine le_add_of_nonneg_of_le (by positivity) ((norm_sum_le _ _).trans ?_)
      simp [norm_spin]
    · next h => simpa only [add_zero] using hrow n hn h
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum he).trans ?_)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,hc,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul]
  have hsub : (↑(I.filter fun n => n ∈ S).card:ℝ) ≤ N*v :=
    le_trans (Nat.cast_le.mpr (Finset.card_le_card fun n hn => (Finset.mem_filter.mp hn).2)) hcard
  linarith only [mul_le_mul_of_nonneg_right hsub (Nat.cast_nonneg U)]

set_option maxHeartbeats 850000 in
theorem bound (χ : DirichletCharacter ℂ q) (hs : 0 ≤ z.re)
    (hu : 0 < U) (hv : 0 ≤ v) (hn : q*U ≤ N) (hq : (↑(q*U:ℕ):ℝ) ≤ N*v)
    (hcard : (S.card:ℝ) ≤ N*v)
    (hrow : ∀ n ∈ Finset.Ioc N (2*N), n ∉ S → ‖row q U z.im n‖ ≤ 2*U*v) :
    ‖total χ z N‖ ≤ 5*N*v := by
  let G (j n : ℕ) := (weight z.re N n:ℂ)*χ n*spin z.im (n+q*j)
  let F (j : ℕ) := ∑ n ∈ Finset.Ioc N (2*N), G j n
  let J := Finset.Ioc 0 U
  have hc : J.card = U := by simp [J]
  have ht (j : ℕ) (hj : j ∈ J) : ‖total χ z N - F j‖ ≤ 2*(N*v) := by
    have hh := Nat.mul_le_mul_left q (Finset.mem_Ioc.mp hj).2
    exact (DyadTranslate.shift χ hs (hh.trans hn) (dvd_mul_right q j)).trans
      (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hh).trans hq) (by norm_num))
  have he : ‖(U:ℂ)*total χ z N - ∑ j ∈ J, F j‖ ≤ U*(2*(N*v)) := by
    have hh := (norm_sum_le _ _).trans (Finset.sum_le_sum ht)
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hc,Finset.sum_const,nsmul_eq_mul,hc] at hh
    exact hh
  have hf : ‖∑ j ∈ J, F j‖ ≤ 3*N*U*v := by
    unfold F G
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    exact sums hv hs hcard hrow
  have hm := norm_add_le ((U:ℂ)*total χ z N - ∑ j ∈ J, F j) (∑ j ∈ J, F j)
  rw [sub_add_cancel,norm_mul,Complex.norm_natCast] at hm
  refine le_of_mul_le_mul_left (hm.trans ((add_le_add he hf).trans_eq ?_)) (by positivity)
  ring

end BPSW.DyadAverage
end

/- Adapted from BPSW.DyadTaylor in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators

namespace BPSW.DyadTaylor

set_option maxHeartbeats 650000 in
private noncomputable def remainder (k : ℕ) (x : ℝ) :=
  -Real.log (1+x) - ∑ j ∈ Finset.Ioc 0 k, (-1 : ℝ)^j*x^j/(j : ℝ)

set_option maxHeartbeats 650000 in
private theorem next (k : ℕ) :
    remainder (k+1) = fun x => remainder k x - (-1 : ℝ)^(k+1)*x^(k+1)/(↑(k+1 : ℕ) : ℝ) := by
  funext x
  unfold remainder
  rw [Finset.sum_Ioc_succ_top (Nat.zero_le k)]
  ring

set_option maxHeartbeats 650000 in
private theorem diff (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (remainder k) (-((-1 : ℝ)^k)*x^k/(1+x)) x := by
  have hx₀ : 1+x ≠ 0 := by linarith
  induction k with
  | zero =>
    have h := (((hasDerivAt_id' x).const_add (1 : ℝ)).log hx₀).fun_neg
    have hzero : remainder 0 = fun y => -Real.log (1+y) := by
      funext y
      simp [remainder]
    rw [hzero]
    simpa only [pow_zero, mul_one, neg_div] using! h
  | succ k ih =>
    have hk : (↑(k+1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hc : HasDerivAt
        (fun y : ℝ => (-1 : ℝ)^(k+1)*y^(k+1)/(↑(k+1 : ℕ) : ℝ))
        ((-1 : ℝ)^(k+1)*x^k) x := by
      have hd := ((hasDerivAt_pow (k+1) x).const_mul ((-1 : ℝ)^(k+1))).div_const (↑(k+1 : ℕ) : ℝ)
      have he : (-1 : ℝ)^(k+1)*(↑(k+1 : ℕ)*x^(k+1-1))/(↑(k+1 : ℕ) : ℝ) =
          (-1 : ℝ)^(k+1)*x^k := by
        rw [Nat.add_sub_cancel]
        field_simp [hk]
      rwa [he] at hd
    rw [next]
    have he : -((-1 : ℝ)^(k+1))*x^(k+1)/(1+x) =
        -((-1 : ℝ)^k)*x^k/(1+x) - (-1 : ℝ)^(k+1)*x^k := by
      rw [pow_succ (-1 : ℝ) k, pow_succ x k]
      field_simp [hx₀]
      ring
    rw [he]
    exact ih.sub hc

set_option maxHeartbeats 650000 in
theorem bound (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    |-(Real.log (1+x)) - ∑ j ∈ Finset.Ioc 0 k, (-1 : ℝ)^j*x^j/(j : ℝ)| ≤ x^(k+1) := by
  have hz : remainder k 0 = 0 := by
    unfold remainder
    have hsum : (∑ j ∈ Finset.Ioc 0 k, (-1 : ℝ)^j*(0 : ℝ)^j/(j : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [zero_pow (Nat.ne_of_gt (Finset.mem_Ioc.mp hj).1), mul_zero, zero_div]
    rw [add_zero, Real.log_one, neg_zero, hsum, sub_zero]
  have hD (y : ℝ) (hy : y ∈ Set.Icc 0 x) : ‖deriv (remainder k) y‖ ≤ x^k := by
    have hp : 0 < 1+y := by linarith only [hy.1]
    rw [(diff k hy.1).deriv, Real.norm_eq_abs]
    simp only [abs_div, abs_mul, abs_neg, abs_pow, abs_one, one_pow, one_mul,
      abs_of_nonneg hy.1, abs_of_pos hp]
    exact (div_le_self (pow_nonneg hy.1 _) (by linarith only [hy.1])).trans
      (pow_le_pow_left₀ hy.1 hy.2 _)
  have h := (convex_Icc 0 x).norm_image_sub_le_of_norm_deriv_le
    (fun y (hy : y ∈ Set.Icc 0 x) => (diff k hy.1).differentiableAt) hD ⟨le_rfl,hx⟩ ⟨hx,le_rfl⟩
  change |remainder k x| ≤ x^(k+1)
  simpa only [hz, sub_zero, Real.norm_eq_abs, abs_of_nonneg hx, pow_succ] using h

end BPSW.DyadTaylor
end

/- Adapted from BPSW.DyadPhase in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.DyadPhase

open BPSW.TwistSeries BPSW.ArcNode BPSW.DyadAverage
variable {q k n j N U : ℕ} {t v : ℝ}

set_option maxHeartbeats 850000 in
noncomputable def coeff (q : ℕ) (t : ℝ) (n i : ℕ) : ℝ :=
  (-1:ℝ)^i*t*(q:ℝ)^i / (2*Real.pi*(i:ℝ)*(n:ℝ)^i)

set_option maxHeartbeats 850000 in
noncomputable def phase (k : ℕ) (c : ℕ → ℝ) (j : ℕ) := ∑ i ∈ Finset.Ioc 0 k, c i * (j:ℝ)^i

set_option maxHeartbeats 850000 in
noncomputable def total (k U : ℕ) (c : ℕ → ℝ) := ∑ j ∈ Finset.Ioc 0 U, e (phase k c j)

set_option maxHeartbeats 850000 in
private theorem eqn (q k j : ℕ) (t : ℝ) (hn : 0 < n) :
    2*Real.pi*phase k (coeff q t n) j =
      t * ∑ i ∈ Finset.Ioc 0 k, (-1:ℝ)^i * ((q:ℝ)*j/n)^i/i := by
  rw [phase,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := (Finset.mem_Ioc.mp hi).1
  rw [coeff,div_pow,mul_pow]
  field_simp

set_option maxHeartbeats 850000 in
theorem point (q k j : ℕ) (t : ℝ) (hn : 0 < n) :
    ‖spin t (n+q*j) - spin t n * e (phase k (coeff q t n) j)‖ ≤
      |t| * ((q:ℝ)*j/n)^(k+1) := by
  let x := (q:ℝ)*j/n
  let a := phase k (coeff q t n) j
  let y := t*(-Real.log (1+x)) - 2*Real.pi*a
  have he : Real.log (↑(n+q*j:ℕ):ℝ) = Real.log n + Real.log (1+x) := by
    rw [← Real.log_mul (by positivity) (by unfold x; positivity : 1+x ≠ 0)]
    congr 1
    unfold x
    push_cast
    field_simp
  have hid : spin t (n+q*j) = spin t n * e a * Complex.exp (Complex.I * (y:ℂ)) := by
    unfold spin e
    rw [← Complex.exp_add,← Complex.exp_add,he]
    congr 1
    unfold y
    push_cast
    ring
  have hnorm : ‖e a‖ = 1 := by
    simp [e,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  have hi : ‖Complex.exp (Complex.I*(y:ℂ)) - 1‖ ≤ |y| := by
    rw [← Real.norm_eq_abs]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  rw [hid,show spin t n * e a * Complex.exp (Complex.I * (y:ℂ)) - spin t n * e a =
    spin t n * e a * (Complex.exp (Complex.I * (y:ℂ)) - 1) by ring,norm_mul,norm_mul,
    norm_spin,hnorm,one_mul,one_mul]
  refine hi.trans ?_
  unfold y a
  rw [eqn q k j t hn,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (DyadTaylor.bound x (by unfold x; positivity) k) (abs_nonneg _)

set_option maxHeartbeats 850000 in
theorem row_bound (hn : N < n) (hN : 0 < N)
    (he : |t| * ((q:ℝ)*U/N)^(k+1) ≤ v)
    (h : ‖total k U (coeff q t n)‖ ≤ U*v) :
    ‖row q U t n‖ ≤ 2*U*v := by
  have hn' := hN.trans hn
  have hp (j : ℕ) (hj : j ∈ Finset.Ioc 0 U) :
      ‖spin t (n+q*j) - spin t n * e (phase k (coeff q t n) j)‖ ≤ v := by
    refine (point q k j t hn').trans (le_trans ?_ he)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Finset.mem_Ioc.mp hj).2) (Nat.cast_nonneg q : (0:ℝ) ≤ q))
        (Nat.cast_nonneg n)).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (Nat.cast_le.mpr hn.le))) _) (abs_nonneg _)
  have he' := (norm_sum_le _ _).trans (Finset.sum_le_sum hp)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,Nat.card_Ioc,
    Nat.sub_zero] at he'
  have hu := norm_add_le (row q U t n - spin t n * total k U (coeff q t n))
    (spin t n * total k U (coeff q t n))
  rw [sub_add_cancel,norm_mul,norm_spin,one_mul] at hu
  exact hu.trans ((add_le_add he' h).trans_eq (by ring))

end BPSW.DyadPhase
end

/- Adapted from BPSW.FibreSpace in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.FibreSpace

open BPSW.DyadPhase
variable {N q d m n : ℕ} {t : ℝ}

set_option maxHeartbeats 850000 in
private theorem mag (q d n : ℕ) (t : ℝ) :
    |coeff q t n d| = |t| * (q:ℝ)^d / (2*Real.pi*(d:ℝ)*(n:ℝ)^d) := by
  rw [coeff,abs_div,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (by positivity : 0 ≤ (q:ℝ)^d),abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi*(d:ℝ)*(n:ℝ)^d)]

set_option maxHeartbeats 850000 in
theorem small (hd : 1 ≤ d) (hn : N < n) (ht : |t| * (q:ℝ)^d < (N:ℝ)^d) :
    |coeff q t n d| < 1/4 := by
  have hn' : 0 < n := by omega
  have h₁ : (4:ℝ) ≤ 2*Real.pi*(d:ℝ) := by
    have hh : (1:ℝ) ≤ d := by exact_mod_cast hd
    exact (by linarith [Real.two_le_pi] : (4:ℝ) ≤ 2*Real.pi).trans
      (le_mul_of_one_le_right (by positivity) hh)
  rw [mag,div_lt_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm _ (4:ℝ)]
  exact (mul_lt_mul_of_pos_left ht (by norm_num : (0:ℝ) < 4)).trans_le
    (mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hn.le) d)
      (by positivity) (by positivity))

set_option maxHeartbeats 850000 in
theorem spacing (hd : 1 ≤ d) (hn : 0 < n) (hm : n ≤ m) (q : ℕ) (t : ℝ) :
    ((m:ℝ)-n) * (|t| * (q:ℝ)^d) ≤
      2*Real.pi*n*(m:ℝ)^d * |coeff q t n d - coeff q t m d| := by
  have hm' := hn.trans_le hm
  let x := ((m:ℝ)-n)/n
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hm)) (by positivity)
  have he : 1+x = (m:ℝ)/n := by unfold x; field_simp; ring
  have hb : (d:ℝ)*x ≤ ((m:ℝ)/n)^d-1 := by
    have h := one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ x) d
    rw [he] at h
    linarith
  have hdiff : coeff q t n d - coeff q t m d = coeff q t m d * (((m:ℝ)/n)^d-1) := by
    unfold coeff
    rw [div_pow]
    field_simp
  rw [hdiff,abs_mul,mag,abs_of_nonneg ((by positivity : 0 ≤ (d:ℝ)*x).trans hb)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ |t| * (q:ℝ)^d / (2*Real.pi*(d:ℝ)*(m:ℝ)^d))) (by positivity))
  apply le_of_eq
  unfold x
  field_simp

set_option maxHeartbeats 850000 in
theorem close {x y : ℝ} {M : ℕ} (hm : 4 ≤ M) (hx : |x| < 1/4) (hy : |y| < 1/4)
    (he : ⌊(M:ℝ)*x⌋ ≡ ⌊(M:ℝ)*y⌋ [ZMOD (M:ℤ)]) :
    (M:ℝ)*|x-y| ≤ 1 := by
  have hp : (4:ℝ) ≤ M := by exact_mod_cast hm
  have hl := (abs_lt.mp hx).1
  have hu := (abs_lt.mp hx).2
  have hl' := (abs_lt.mp hy).1
  have hu' := (abs_lt.mp hy).2
  have hi : |⌊(M:ℝ)*y⌋ - ⌊(M:ℝ)*x⌋| < (M:ℤ) := by
    have hh : |(⌊(M:ℝ)*y⌋:ℝ) - (⌊(M:ℝ)*x⌋:ℝ)| < M := by
      apply abs_lt.mpr
      constructor <;> nlinarith [Int.floor_le ((M:ℝ)*x),Int.floor_le ((M:ℝ)*y),
        Int.lt_floor_add_one ((M:ℝ)*x),Int.lt_floor_add_one ((M:ℝ)*y)]
    exact_mod_cast hh
  have hid : ⌊(M:ℝ)*y⌋ = ⌊(M:ℝ)*x⌋ := by
    by_contra h
    exact hi.not_ge (Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr h))
      (by rcases le_total 0 (⌊(M:ℝ)*y⌋ - ⌊(M:ℝ)*x⌋) with hz|hz
          · rw [abs_of_nonneg hz]; exact he.dvd
          · rw [abs_of_nonpos hz]; exact dvd_neg.mpr he.dvd))
  have hl₁ := Int.floor_le ((M:ℝ)*y)
  have hl₂ := Int.lt_floor_add_one ((M:ℝ)*y)
  rw [hid] at hl₁ hl₂
  rw [← abs_of_nonneg (Nat.cast_nonneg M : (0:ℝ) ≤ M),← abs_mul,mul_sub]
  exact abs_le.mpr ⟨by linarith [Int.floor_le ((M:ℝ)*x)],
    by linarith [Int.lt_floor_add_one ((M:ℝ)*x)]⟩

end BPSW.FibreSpace
end

/- Adapted from BPSW.DyadFibreCost in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.DyadFibreCost

set_option maxHeartbeats 850000 in
noncomputable def cost (N q U d : ℕ) (T : ℝ) : ℝ :=
  (3 : ℝ)^d * (N : ℝ)^d / (((q : ℝ)*U)^d * T)

set_option maxHeartbeats 850000 in
private theorem power {N q U d : ℕ} {T : ℝ} (hN : 1 ≤ N) (hq : 1 ≤ q) (hu : 1 ≤ U)
    (ht : 0 < T) (hN' : (N : ℝ) ≤ T^3) (hl : N^4 < (2*q*U)^5)
    (hd : (N : ℝ)^(8*d) ≤ T^33) (hs : (6 : ℝ)^(40*d) ≤ T) :
    (cost N q U d T)^40 ≤ 1/(N : ℝ)^2 := by
  let B : ℝ := N
  let A : ℝ := (q : ℝ)*U
  have hB₀ : 0 < B := by unfold B; exact_mod_cast (show 0 < N from hN)
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast (show 0 < q from hq)
  have hU₀ : (0 : ℝ) < U := by exact_mod_cast (show 0 < U from hu)
  have hA₀ : 0 < A := mul_pos hq₀ hU₀
  have hlR : B^4 ≤ (2*A)^5 := by
    have h : (N : ℝ)^4 < (2*(q : ℝ)*U)^5 := by exact_mod_cast hl
    simpa only [B, A, mul_assoc] using h.le
  have hlarge : B^(32*d) ≤ (2*A)^(40*d) := calc
    _ = (B^4)^(8*d) := by rw [← pow_mul]; congr 1; omega
    _ ≤ ((2*A)^5)^(8*d) := pow_le_pow_left₀ (pow_nonneg hB₀.le _) hlR _
    _ = _ := by rw [← pow_mul]; congr 1; omega
  have hnum : (3 : ℝ)^(40*d)*B^(40*d) ≤ ((6 : ℝ)^(40*d)*B^(8*d))*A^(40*d) := calc
    _ = ((3 : ℝ)^(40*d)*B^(8*d))*B^(32*d) := by
      rw [mul_assoc, ← pow_add]
      congr 2
      omega
    _ ≤ ((3 : ℝ)^(40*d)*B^(8*d))*(2*A)^(40*d) :=
      mul_le_mul_of_nonneg_left hlarge (by positivity)
    _ = _ := by
      rw [mul_pow (2 : ℝ) A, show (6 : ℝ) = 3*2 by norm_num, mul_pow (3 : ℝ) 2]
      ring
  calc
    _ = ((3 : ℝ)^(40*d)*B^(40*d))/(A^(40*d)*T^40) := by
      change ((3 : ℝ)^d*B^d/(A^d*T))^40 = _
      rw [div_pow, mul_pow, mul_pow]
      simp only [← pow_mul, mul_comm d 40]
    _ ≤ ((6 : ℝ)^(40*d)*B^(8*d))/T^40 := by
      apply (div_le_div_iff₀ (by positivity) (pow_pos ht _)).2
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hnum (pow_nonneg ht.le 40)
    _ ≤ (T*T^33)/T^40 := div_le_div_of_nonneg_right
      (mul_le_mul hs hd (by positivity) ht.le) (pow_nonneg ht.le _)
    _ = 1/T^6 := by
      rw [show T*T^33 = T^34 from (pow_succ' T 33).symm, show T^40 = T^34*T^6 by rw [← pow_add],
        ← div_div, div_self (pow_ne_zero _ ht.ne')]
    _ ≤ _ := one_div_le_one_div_of_le (pow_pos hB₀ _) (by
      rw [show T^6 = (T^3)^2 by rw [← pow_mul]]
      exact pow_le_pow_left₀ hB₀.le hN' _)

set_option maxHeartbeats 850000 in
theorem bound {N q U d S : ℕ} {T : ℝ} (hN : 1 ≤ N) (hq : 1 ≤ q) (hu : 1 ≤ U)
    (ht : 0 < T) (hN' : (N : ℝ) ≤ T^3) (hl : N^4 < (2*q*U)^5)
    (hd : (N : ℝ)^(8*d) ≤ T^33) (hs : (6 : ℝ)^(40*d) ≤ T)
    (hc : (S : ℝ) ≤ 1+N*cost N q U d T) :
    S^20 ≤ 2^20*N^19 := by
  let B : ℝ := N
  let x := cost N q U d T
  have hB : 1 ≤ B := by unfold B; exact_mod_cast hN
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hx₀ : 0 ≤ x := by unfold x cost; positivity
  have hx : x^20 ≤ 1/B := by
    apply (pow_le_pow_iff_left₀ (pow_nonneg hx₀ _) (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp
    rw [← pow_mul, one_div_pow]
    exact power hN hq hu ht hN' hl hd hs
  have hBx : (B*x)^20 ≤ B^19 := calc
    _ = B^20*x^20 := mul_pow _ _ _
    _ ≤ B^20*(1/B) := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = _ := by
      rw [mul_one_div, show B^20 = B^19*B from pow_succ B 19, mul_div_cancel_right₀ _ hB₀.ne']
  let Y := max 1 (B*x)
  have hY : Y^20 ≤ B^19 := by
    rcases le_total (1 : ℝ) (B*x) with h | h
    · simpa only [Y, max_eq_right h] using hBx
    · rw [show Y = 1 from max_eq_left h, one_pow]
      exact one_le_pow₀ hB
  have hSY : (S : ℝ) ≤ 2*Y := hc.trans (by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _))
  have hSR : (S : ℝ)^20 ≤ (2 : ℝ)^20*B^19 := calc
    _ ≤ (2*Y)^20 := pow_le_pow_left₀ (Nat.cast_nonneg _) hSY _
    _ = (2 : ℝ)^20*Y^20 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hY (by positivity)
  unfold B at hSR
  exact_mod_cast hSR

end BPSW.DyadFibreCost
end

/- Adapted from BPSW.FibreSpan in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.FibreSpan

open BPSW.DyadPhase BPSW.DyadFibreCost
variable {N q U d L m n : ℕ} {t : ℝ}

set_option maxHeartbeats 850000 in
theorem distance (hN : 1 ≤ N) (hq : 1 ≤ q) (hU : 1 ≤ U) (hL : 32 ≤ L)
    (hd : 1 ≤ d) (ht : 0 < |t|) (hx : |t| * (q:ℝ)^d < (N:ℝ)^d)
    (hn : N < n) (hm : m ≤ 2*N) (hnm : n ≤ m)
    (he : ⌊(↑(L*U^d:ℕ):ℝ)*coeff q t n d⌋ ≡ ⌊(↑(L*U^d:ℕ):ℝ)*coeff q t m d⌋
      [ZMOD (↑(L*U^d:ℕ):ℤ)]) :
    (m:ℝ) - n ≤ N * cost N q U d |t| := by
  have hl : 4 ≤ L*U^d := (by omega : 4 ≤ L).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hi := FibreSpace.close hl (FibreSpace.small hd hn hx) (FibreSpace.small hd (hn.trans_le hnm) hx) he
  rw [Nat.cast_mul,Nat.cast_pow] at hi
  have hp : 2*Real.pi*n ≤ (L:ℝ)*N := by
    have h₁ : (n:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast (hnm.trans hm)
    have h₂ : (32:ℝ) ≤ L := by exact_mod_cast hL
    exact (mul_le_mul (by linarith [Real.pi_le_four] : 2*Real.pi ≤ 8) h₁ (by positivity)
      (by norm_num)).trans (by nlinarith)
  have hc : (m:ℝ)^d ≤ 3^d*(N:ℝ)^d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show m ≤ 3*N by omega)) _
  have he' := (FibreSpace.spacing hd (by omega : 0 < n) hnm q t).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul hp hc (by positivity) (by positivity)) (abs_nonneg _))
  rw [cost,← mul_div_assoc,le_div_iff₀ (by positivity),mul_pow]
  calc
    _ = ((m:ℝ)-n) * (|t| * (q:ℝ)^d) * (U:ℝ)^d := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right he' (by positivity : 0 ≤ (U:ℝ)^d)).trans (by
      have hh := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (N:ℝ)*(3^d*(N:ℝ)^d))
      linarith only [hh])

set_option maxHeartbeats 850000 in
theorem card {S : Finset ℕ}
    (hN : 1 ≤ N) (hq : 1 ≤ q) (hU : 1 ≤ U) (hL : 32 ≤ L)
    (hd : 1 ≤ d) (ht : 0 < |t|) (hx : |t| * (q:ℝ)^d < (N:ℝ)^d)
    (hs : S ⊆ Finset.Ioc N (2*N))
    (he : ∀ n ∈ S, ∀ m ∈ S,
      ⌊(↑(L*U^d:ℕ):ℝ)*coeff q t n d⌋ ≡ ⌊(↑(L*U^d:ℕ):ℝ)*coeff q t m d⌋
      [ZMOD (↑(L*U^d:ℕ):ℤ)]) :
    (S.card:ℝ) ≤ 1 + N * cost N q U d |t| := by
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,Finset.card_empty,Nat.cast_zero]
    unfold cost
    positivity
  let a := S.min' h
  let b := S.max' h
  have ha := S.min'_mem h
  have hb := S.max'_mem h
  have hh : a ≤ b := S.min'_le b hb
  have ht' := distance hN hq hU hL hd ht hx (Finset.mem_Ioc.mp (hs ha)).1
    (Finset.mem_Ioc.mp (hs hb)).2 hh (he a ha b hb)
  have hc : S ⊆ Finset.Icc a b :=
    fun n hn => Finset.mem_Icc.mpr ⟨S.min'_le n hn,S.le_max' n hn⟩
  refine (Nat.cast_le.mpr (Finset.card_le_card hc)).trans ?_
  rw [Nat.card_Icc,Nat.cast_sub (by omega : a ≤ b+1),Nat.cast_add,Nat.cast_one]
  change (b:ℝ)-a ≤ _ at ht'
  linarith

end BPSW.FibreSpan
end

/- Adapted from BPSW.DyadDigit in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.DyadDigit

set_option maxHeartbeats 850000 in
theorem exists_index {N q k : ℕ} {T : ℝ} (hN : 6^200 ≤ N) (hq : 1 ≤ q)
    (hqN : q^40 ≤ N) (ht : 0 ≤ T) (ht' : (N : ℝ) ≤ T^3)
    (hk : T^6 ≤ (N : ℝ)^k) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ k ∧ T*(q : ℝ)^d < (N : ℝ)^d ∧
      (N : ℝ)^(8*d) ≤ T^33 ∧ (6 : ℝ)^(40*d) ≤ T := by
  classical
  let B : ℝ := N
  let Q : ℝ := q
  have hN₂ : 2 ≤ N := (by decide : 2 ≤ (6 : ℕ)^200).trans hN
  have hB : 1 < B := by unfold B; exact_mod_cast (show 1 < N by omega)
  have hB₀ : 0 < B := zero_lt_one.trans hB
  have hQ : 1 ≤ Q := by unfold Q; exact_mod_cast hq
  have hQ₀ : 0 ≤ Q := zero_le_one.trans hQ
  have hqB : Q^40 ≤ B := by unfold Q B; exact_mod_cast hqN
  have hT : 1 < T := by
    apply (pow_lt_pow_iff_left₀ (by norm_num) ht (by decide : (3 : ℕ) ≠ 0)).mp
    rw [one_pow]
    exact hB.trans_le ht'
  have hk₀ : 1 ≤ k := by
    by_contra! h
    have hz : k = 0 := by omega
    rw [hz, pow_zero] at hk
    have hh := pow_lt_pow_left₀ hT (by norm_num) (by decide : (6 : ℕ) ≠ 0)
    exact (not_lt_of_ge hk) (by simpa only [one_pow] using hh)
  have hfreq : T*Q^k < B^k := by
    apply (pow_lt_pow_iff_left₀ (mul_nonneg ht (pow_nonneg hQ₀ _)) (pow_nonneg hB₀.le _)
      (by decide : (120 : ℕ) ≠ 0)).mp
    calc
      _ = (T^6)^20*(Q^40)^(3*k) := by
        rw [mul_pow, ← pow_mul T 6 20, ← pow_mul Q k 120, ← pow_mul Q 40 (3*k)]
        congr 2
        omega
      _ ≤ (B^k)^20*B^(3*k) :=
        mul_le_mul (pow_le_pow_left₀ (pow_nonneg ht _) hk _)
          (pow_le_pow_left₀ (pow_nonneg hQ₀ _) hqB _) (by positivity) (by positivity)
      _ = B^(23*k) := by rw [← pow_mul, ← pow_add]; congr 1; omega
      _ < B^(k*120) := pow_lt_pow_right₀ hB (by omega)
      _ = _ := pow_mul _ _ _
  let P (d : ℕ) := 1 ≤ d ∧ T*Q^d < B^d
  have he : ∃ d, P d := ⟨k, hk₀, hfreq⟩
  let d := Nat.find he
  obtain ⟨hd, hdP⟩ : P d := Nat.find_spec he
  have hprev : B^(d-1) ≤ T*Q^(d-1) := by
    by_cases h : d=1
    · simpa only [h, Nat.sub_self, pow_zero, mul_one] using hT.le
    · apply le_of_not_gt
      intro h'
      exact (Nat.find_min he (show d-1 < d by omega)) ⟨by omega, h'⟩
  have h40 : B^(40*(d-1)) ≤ T^40*B^(d-1) := calc
    _ = (B^(d-1))^40 := by rw [← pow_mul, mul_comm 40 (d-1)]
    _ ≤ (T*Q^(d-1))^40 := pow_le_pow_left₀ (pow_nonneg hB₀.le _) hprev _
    _ = T^40*(Q^40)^(d-1) := by
      rw [mul_pow, ← pow_mul Q (d-1) 40, ← pow_mul Q 40 (d-1), mul_comm 40 (d-1)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hQ₀ _) hqB _) (pow_nonneg ht _)
  have h39 : B^(39*(d-1)) ≤ T^40 := by
    apply (mul_le_mul_iff_right₀ (pow_pos hB₀ (d-1))).mp
    rw [← pow_add, show (d-1)+39*(d-1) = 40*(d-1) by omega]
    simpa only [mul_comm (T^40) (B^(d-1))] using h40
  have h39d : B^(39*d) ≤ T^157 := calc
    _ = B^(39*(d-1))*B^39 := by rw [← pow_add]; congr 1; omega
    _ ≤ T^40*(T^3)^39 := mul_le_mul h39 (pow_le_pow_left₀ hB₀.le ht' _)
      (by positivity) (by positivity)
    _ = _ := by rw [← pow_mul, ← pow_add]
  have h8d : B^(8*d) ≤ T^33 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (39 : ℕ) ≠ 0)).mp
    calc
      _ = (B^(39*d))^8 := by rw [← pow_mul, ← pow_mul]; congr 1; omega
      _ ≤ (T^157)^8 := pow_le_pow_left₀ (pow_nonneg hB₀.le _) h39d _
      _ ≤ _ := by
        rw [← pow_mul, ← pow_mul]
        exact pow_le_pow_right₀ hT.le (by decide : 157*8 ≤ 33*39)
  have h6 : (6 : ℝ)^(40*d) ≤ T := by
    have hN' : (6 : ℝ)^200 ≤ B := by unfold B; exact_mod_cast hN
    apply (pow_le_pow_iff_left₀ (by positivity) ht (by decide : (40 : ℕ) ≠ 0)).mp
    calc
      _ = ((6 : ℝ)^200)^(8*d) := by rw [← pow_mul, ← pow_mul]; congr 1; omega
      _ ≤ B^(8*d) := pow_le_pow_left₀ (by positivity) hN' _
      _ ≤ T^33 := h8d
      _ ≤ _ := pow_le_pow_right₀ hT.le (by decide : 33 ≤ 40)
  exact ⟨d, hd, Nat.find_min' he (show P k from ⟨hk₀, hfreq⟩), hdP, h8d, h6⟩

end BPSW.DyadDigit
end

/- Adapted from BPSW.FibreCount in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.FibreCount

open BPSW.DyadPhase
variable {N q U k j L : ℕ} {t : ℝ} {S : Finset ℕ}

set_option maxHeartbeats 850000 in
def Same (L U k : ℕ) (x y : ℕ → ℝ) : Prop :=
  ∀ d ∈ Finset.Ioc 0 k, ⌊(↑(L*U^d:ℕ):ℝ)*x d⌋ ≡ ⌊(↑(L*U^d:ℕ):ℝ)*y d⌋
    [ZMOD (↑(L*U^d:ℕ):ℤ)]

set_option maxHeartbeats 850000 in
theorem bound (hN : 6^200 ≤ N) (hq : 1 ≤ q) (hU : 1 ≤ U) (hL : 32 ≤ L)
    (hqN : q^40 ≤ N) (hT : (N:ℝ) ≤ |t|^3) (hk : |t|^6 ≤ (N:ℝ)^k)
    (hl : N^4 < (2*q*U)^5) (hj : N = 2^j)
    (hs : S ⊆ Finset.Ioc N (2*N))
    (he : ∀ n ∈ S, ∀ m ∈ S, Same L U k (coeff q t n) (coeff q t m)) :
    S.card ≤ 2^(1+j-j/20) := by
  obtain ⟨d,h₁,h₂,h₃,h₄,h₅⟩ := DyadDigit.exists_index hN hq hqN (abs_nonneg t) hT hk
  have hn : 1 ≤ N := (by decide : 1 ≤ (6:ℕ)^200).trans hN
  have ht : 0 < |t| := (by positivity : 0 < (6:ℝ)^(40*d)).trans_le h₅
  have hc := FibreSpan.card hn hq hU hL h₁ ht h₃ hs
    (fun n ha m hb => he n ha m hb d (Finset.mem_Ioc.mpr ⟨h₁,h₂⟩))
  have hp := DyadFibreCost.bound hn hq hU ht hT hl h₄ h₅ hc
  apply (Nat.pow_le_pow_iff_left (by decide : (20:ℕ) ≠ 0)).mp
  refine hp.trans ?_
  rw [hj,← pow_mul,← pow_add,← pow_mul]
  exact pow_le_pow_right₀ (by decide) (by omega)

end BPSW.FibreCount
end

/- Adapted from BPSW.MomentGrid in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MomentGrid

open BPSW.ArcNode BPSW.ArcSmooth
variable {k r : ℕ}

set_option maxHeartbeats 850000 in
def size (k r d : ℕ) := 2^(2*k) * (2^r)^d

set_option maxHeartbeats 850000 in
instance sizeNZ (k r d : ℕ) : NeZero (size k r d) := ⟨by unfold size; positivity⟩

set_option maxHeartbeats 850000 in
abbrev Grid (k r : ℕ) := (i : Fin k) → ZMod (size k r (i.val+1))
set_option maxHeartbeats 850000 in
abbrev Vec (k : ℕ) := Fin k → ℤ

set_option maxHeartbeats 850000 in
noncomputable def char (x : Grid k r) (y : Vec k) :=
  ∏ i : Fin k, ZMod.stdAddChar (x i * (y i:ZMod (size k r (i.val+1))))

set_option maxHeartbeats 850000 in
def p (k : ℕ) (n : ℤ) : Vec k := fun i => n^(i.val+1)

set_option maxHeartbeats 850000 in
noncomputable def value (x : Grid k r) :=
  ∑ n ∈ Finset.Ioc 0 (2^r:ℕ), char x (p k n)

set_option maxHeartbeats 850000 in
noncomputable def node (k r : ℕ) (c : ℕ → ℝ) : Grid k r :=
  fun i => ↑⌊(size k r (i.val+1):ℝ)*c (i.val+1)⌋

set_option maxHeartbeats 850000 in
noncomputable def rounded (k r : ℕ) (c : ℕ → ℝ) (d : ℕ) :=
  (⌊(size k r d:ℝ)*c d⌋:ℝ)/(size k r d:ℝ)

set_option maxHeartbeats 850000 in
theorem norm_char (x : Grid k r) (y : Vec k) : ‖char x y‖ = 1 := by
  simp only [char,norm_prod,ArcOrtho.norm_char,Finset.prod_const_one]

set_option maxHeartbeats 850000 in
theorem add (x : Grid k r) (y z : Vec k) : char x (y+z) = char x y * char x z := by
  simp only [char,Pi.add_apply,Int.cast_add,mul_add,AddChar.map_add_eq_mul,Finset.prod_mul_distrib]

set_option maxHeartbeats 850000 in
theorem same {c c' : ℕ → ℝ} (he : node k r c = node k r c') :
    FibreCount.Same (2^(2*k)) (2^r) k c c' := by
  intro d hd
  obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hd
  let i : Fin k := ⟨d-1,by omega⟩
  have hh := congrFun he i
  have hi : i.val+1 = d := by unfold i; simp; omega
  unfold node at hh
  have h := (ZMod.intCast_eq_intCast_iff' _ _ (size k r (i.val+1))).mp hh
  rw [hi] at h
  exact h

set_option maxHeartbeats 850000 in
private theorem as_sum (c : ℕ → ℝ) (n : ℕ) :
    DyadPhase.phase k c n = ∑ i : Fin k, c (i.val+1) * (n:ℝ)^(i.val+1) := by
  refine Finset.sum_bij' (fun d hd => (⟨d-1,by have := Finset.mem_Ioc.mp hd; omega⟩:Fin k))
    (fun i _ => i.val+1) (fun _ _ => Finset.mem_univ _)
    (fun i _ => Finset.mem_Ioc.mpr ⟨by omega,by omega⟩) ?_ ?_ ?_
  · intro d hd
    exact Nat.sub_add_cancel (Finset.mem_Ioc.mp hd).1
  · intro i _
    exact Fin.ext (by simp)
  intro d hd
  simp [Nat.sub_add_cancel (show 1 ≤ d from (Finset.mem_Ioc.mp hd).1)]

set_option maxHeartbeats 850000 in
theorem eval (c : ℕ → ℝ) : value (node k r c) = DyadPhase.total k (2^r) (rounded k r c) := by
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [as_sum,e,Complex.ofReal_sum,Finset.mul_sum,Complex.exp_sum]
  unfold char
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold node p
  rw [ArcWave.eq_exp,rounded]
  congr 1
  push_cast
  ring

end BPSW.MomentGrid
end

/- Adapted from BPSW.MomentMass in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MomentMass

open BPSW.MomentGrid
variable {k r b Z : ℕ}

set_option maxHeartbeats 850000 in
def K (k : ℕ) := ∑ i : Fin k, (i.val+1)
set_option maxHeartbeats 850000 in
def Km (k : ℕ) := ∑ i : Fin k, (k-(i.val+1))

set_option maxHeartbeats 850000 in
theorem degrees (k : ℕ) : K k + Km k = k^2 := by
  unfold K Km
  rw [← Finset.sum_add_distrib]
  have e (i : Fin k) : i.val+1+(k-(i.val+1)) = k := by omega
  simp only [e,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,sq]

set_option maxHeartbeats 850000 in
abbrev Rows (b Z : ℕ) := Fin b → Fin Z

set_option maxHeartbeats 850000 in
def row (k : ℕ) (a l : ℤ) (x : Rows b Z) : Vec k :=
  ∑ i, p k (a + l * (x i).val)

set_option maxHeartbeats 850000 in
noncomputable def diffs (k b Z : ℕ) (a l : ℤ) : Finset (Vec k) :=
  Finset.univ.image fun z : Rows b Z × Rows b Z => row k a l z.1 - row k a l z.2

set_option maxHeartbeats 850000 in
noncomputable def F (Z : ℕ) (a l : ℤ) (x : Grid k r) : ℂ :=
  ∑ n : Fin Z, char x (p k (a+l*n.val))

set_option maxHeartbeats 850000 in
noncomputable def fourier (w : Grid k r → ℝ) (y : Vec k) :=
  ∑ x, (w x:ℂ) * char x y

set_option maxHeartbeats 850000 in
noncomputable def mass (w : Grid k r → ℝ) (b Z : ℕ) (a l : ℤ) :=
  ∑ y ∈ diffs k b Z a l, ‖fourier w y‖

set_option maxHeartbeats 850000 in
noncomputable def H (w : Grid k r → ℝ) (b Z : ℕ) (a l : ℤ) (t : ℕ) :=
  ∑ x : Grid k r, w x * (if (Z:ℝ) / 2^t ≤ ‖F Z a l x‖ then ‖F Z a l x‖^(2*b) else 0)

set_option maxHeartbeats 850000 in
theorem F_top (x : Grid k r) : F (2^r) 1 1 x = value x := by
  refine Finset.sum_bij' (fun n _ => n.val+1)
    (fun n hn => (⟨n-1,by have := Finset.mem_Ioc.mp hn; omega⟩:Fin (2^r)))
    (fun n _ => Finset.mem_Ioc.mpr ⟨by omega,n.isLt⟩) (fun _ _ => Finset.mem_univ _)
    (fun n _ => Fin.ext (by simp)) (fun n hn => Nat.sub_add_cancel (Finset.mem_Ioc.mp hn).1) ?_
  intro n _
  simp [add_comm]

set_option maxHeartbeats 850000 in
theorem card (k r : ℕ) :
    Fintype.card (Grid k r) = 2^(2*k*k)*(2^r)^K k := by
  unfold Grid
  rw [Fintype.card_pi]
  simp only [ZMod.card,size,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,Finset.prod_pow_eq_pow_sum,← pow_mul,K,Finset.mul_sum]

set_option maxHeartbeats 850000 in
private theorem range_row (x : Rows b (2^r)) (i : Fin k) :
    0 ≤ row k 1 1 x i ∧ row k 1 1 x i ≤ (b:ℤ)*((2:ℤ)^r)^(i.val+1) := by
  simp only [row,Finset.sum_apply,p,one_mul]
  constructor
  · exact Finset.sum_nonneg fun _ _ => by positivity
  calc
    _ ≤ ∑ _j : Fin b, ((2:ℤ)^r)^(i.val+1) := by
      refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (by positivity) ?_ _
      have h : (x j).val + 1 ≤ 2^r := (x j).isLt
      rw [add_comm]
      exact_mod_cast h
    _ = _ := by simp

set_option maxHeartbeats 850000 in
theorem fourier_zero (hb : b < 2^(2*k)) {y : Vec k}
    (hy : y ∈ diffs k b (2^r) 1 1) (hne : y ≠ 0) :
    fourier (fun _ : Grid k r => 1) y = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  change y i ≠ 0 at hi
  have hr : |y i| < (size k r (i.val+1):ℤ) := by
    obtain ⟨⟨u,v⟩,_,rfl⟩ := Finset.mem_image.mp hy
    have hu := range_row u i
    have hv := range_row v i
    have h : (b:ℤ)*((2:ℤ)^r)^(i.val+1) < (size k r (i.val+1):ℤ) := by
      unfold size
      push_cast
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hb) (by positivity)
    rw [Pi.sub_apply]
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have hn : (y i:ZMod (size k r (i.val+1))) ≠ 0 := by
    intro hz
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    apply hr.not_ge
    apply Int.le_of_dvd (abs_pos.mpr hi)
    rcases abs_choice (y i) with h | h
    · rwa [h]
    · rwa [h,dvd_neg]
  simp only [fourier,Complex.ofReal_one,one_mul,char]
  rw [← Fintype.prod_sum (fun j : Fin k => fun x : ZMod (size k r (j.val+1)) =>
    ZMod.stdAddChar (x * (y j:ZMod (size k r (j.val+1)))))]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simpa only [if_neg hn,Nat.cast_zero] using
    AddChar.sum_mulShift (y i:ZMod (size k r (i.val+1))) (ZMod.isPrimitive_stdAddChar _)

set_option maxHeartbeats 850000 in
theorem mass_top (hb : b < 2^(2*k)) :
    mass (fun _ : Grid k r => 1) b (2^r) 1 1 ≤ (Fintype.card (Grid k r) : ℝ) := by
  unfold mass
  rw [Finset.sum_eq_single (0 : Vec k)]
  · simp [fourier,char]
  · exact fun y hy h => by rw [fourier_zero hb hy h,norm_zero]
  · intro hn
    exact (hn (Finset.mem_image.mpr ⟨(fun _ => ⟨0,by positivity⟩,fun _ => ⟨0,by positivity⟩),
      Finset.mem_univ _,sub_self _⟩)).elim

end BPSW.MomentMass
end

/- Adapted from BPSW.MarkNewton in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators

namespace BPSW.MarkNewton

set_option maxHeartbeats 850000 in
def c : List ℤ → ℕ → ℤ
  | [], 0 => 1
  | [], _+1 => 0
  | _::_, 0 => 1
  | a::l, d+1 => c l (d+1) - a*c l d

set_option maxHeartbeats 850000 in
theorem zero (l : List ℤ) : c l 0 = 1 := by cases l <;> rfl

set_option maxHeartbeats 850000 in
theorem above_length {l : List ℤ} {d : ℕ} (h : l.length < d) : c l d = 0 := by
  induction l generalizing d with
  | nil =>
    cases d with
    | zero => simp at h
    | succ d => rfl
  | cons a l ih =>
    cases d with
    | zero => simp at h
    | succ d =>
      simp only [List.length_cons] at h
      rw [c, ih (by omega : l.length < d+1), ih (by omega : l.length < d), mul_zero, sub_zero]

set_option maxHeartbeats 850000 in
def coeff {k : ℕ} (y : Fin k → ℤ) (d : ℕ) : ℤ := c (List.ofFn y) d

set_option maxHeartbeats 850000 in
def power {k : ℕ} (y : Fin k → ℤ) (d : ℕ) : ℤ := ∑ i, y i ^ d

set_option maxHeartbeats 850000 in
private def listPower (l : List ℤ) (d : ℕ) : ℤ := (l.map (fun a => a^d)).sum

set_option maxHeartbeats 850000 in
private theorem listPower_cons (a : ℤ) (l : List ℤ) (d : ℕ) :
    listPower (a::l) d = a^d + listPower l d := rfl

set_option maxHeartbeats 850000 in
private theorem listPower_ofFn {k : ℕ} (y : Fin k → ℤ) (d : ℕ) :
    listPower (List.ofFn y) d = power y d := by
  simp only [listPower, List.map_ofFn, List.sum_ofFn, Function.comp_def, power]

set_option maxHeartbeats 850000 in
private def convolution (l : List ℤ) (d : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (d+1), listPower l (j+1)*c l (d-j)

set_option maxHeartbeats 850000 in
private theorem row_cons (a : ℤ) (l : List ℤ) (f : ℕ → ℤ) (d : ℕ) :
    (∑ j ∈ Finset.range (d+2), f j*c (a::l) (d+1-j)) =
    (∑ j ∈ Finset.range (d+2), f j*c l (d+1-j)) -
      a*(∑ j ∈ Finset.range (d+1), f j*c l (d-j)) := by
  have he : (∑ j ∈ Finset.range (d+1), f j*c (a::l) (d+1-j)) =
      (∑ j ∈ Finset.range (d+1), f j*c l (d+1-j)) -
        a*(∑ j ∈ Finset.range (d+1), f j*c l (d-j)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    simp only [show d+1-j = (d-j)+1 by omega, c]
    ring
  simp only [Finset.sum_range_succ (fun j => f j*c (a::l) (d+1-j)) (d+1),
    Finset.sum_range_succ (fun j => f j*c l (d+1-j)) (d+1), Nat.sub_self, zero, mul_one, he]
  ring

set_option maxHeartbeats 850000 in
private theorem geometric (a : ℤ) (l : List ℤ) (d : ℕ) :
    (∑ j ∈ Finset.range (d+2), a^(j+1)*c l (d+1-j)) =
      a*(∑ j ∈ Finset.range (d+1), a^(j+1)*c l (d-j)) + a*c l (d+1) := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.zero_add, pow_one, Nat.sub_zero]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show d+1-(j+1) = d-j by omega, pow_succ]
  ring

set_option maxHeartbeats 850000 in
private theorem convolution_cons (a : ℤ) (l : List ℤ) (d : ℕ) :
    convolution (a::l) (d+1) = convolution l (d+1) - a*convolution l d + a*c l (d+1) := by
  unfold convolution
  rw [row_cons a l (fun j => listPower (a::l) (j+1)) d]
  simp only [listPower_cons, add_mul, Finset.sum_add_distrib]
  rw [geometric]
  ring

set_option maxHeartbeats 850000 in
private theorem newton_list (l : List ℤ) (d : ℕ) :
    (↑(d+1 : ℕ) : ℤ)*c l (d+1) + convolution l d = 0 := by
  induction l generalizing d with
  | nil => simp [c, convolution, listPower]
  | cons a l ih =>
    cases d with
    | zero =>
      have h := ih 0
      simp only [convolution, Finset.sum_range_one, Nat.zero_add, Nat.sub_zero, Nat.cast_one,
        c, zero, one_mul, mul_one, listPower_cons, pow_one] at h ⊢
      calc
        _ = c l 1 + listPower l 1 := by ring
        _ = _ := h
    | succ d =>
      rw [convolution_cons]
      calc
        _ = ((↑((d+1)+1 : ℕ) : ℤ)*c l ((d+1)+1) + convolution l (d+1)) -
            a*((↑(d+1 : ℕ) : ℤ)*c l (d+1) + convolution l d) := by
          simp only [c, Nat.cast_add, Nat.cast_one]
          ring
        _ = _ := by rw [ih (d+1), ih d, mul_zero, sub_zero]

set_option maxHeartbeats 850000 in
theorem newton {k : ℕ} (y : Fin k → ℤ) (d : ℕ) :
    (↑(d+1 : ℕ) : ℤ)*coeff y (d+1) +
      (∑ j ∈ Finset.range d, power y (j+1)*coeff y (d-j)) + power y (d+1) = 0 := by
  have h := newton_list (List.ofFn y) d
  unfold convolution at h
  rw [Finset.sum_range_succ] at h
  simpa only [Nat.sub_self, zero, mul_one, listPower_ofFn, coeff, add_assoc] using h

set_option maxHeartbeats 850000 in
private theorem eval_list (l : List ℤ) (z : ℤ) :
    (l.map (fun a => z-a)).prod =
      ∑ d ∈ Finset.range (l.length+1), c l d*z^(l.length-d) := by
  induction l with
  | nil => simp [c]
  | cons a l ih =>
    let n := l.length
    change (z-a)*(l.map (fun b => z-b)).prod =
      ∑ d ∈ Finset.range (n+2), c (a::l) d*z^(n+1-d)
    rw [ih]
    have hsplit : (∑ d ∈ Finset.range (n+2), c (a::l) d*z^(n+1-d)) =
        (∑ j ∈ Finset.range (n+1), (c l (j+1)-a*c l j)*z^(n-j)) + z^(n+1) := by
      rw [Finset.sum_range_succ']
      simp only [c, Nat.succ_sub_succ_eq_sub, Nat.sub_zero, one_mul]
    have hmain : (∑ j ∈ Finset.range (n+1), c l (j+1)*z^(n-j)) + z^(n+1) =
        z*(∑ j ∈ Finset.range (n+1), c l j*z^(n-j)) := calc
      _ = ∑ j ∈ Finset.range (n+2), c l j*z^(n+1-j) := by
        rw [Finset.sum_range_succ' (fun j => c l j*z^(n+1-j)) (n+1)]
        simp only [zero, Nat.sub_zero, one_mul, Nat.succ_sub_succ_eq_sub]
      _ = ∑ j ∈ Finset.range (n+1), c l j*z^(n+1-j) := by
        rw [Finset.sum_range_succ, above_length (show l.length < n+1 from Nat.lt_succ_self _),
          zero_mul, add_zero]
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        rw [show n+1-j = (n-j)+1 by omega, pow_succ]
        ring
    rw [hsplit]
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc]
    rw [← Finset.mul_sum]
    change z*(∑ j ∈ Finset.range (n+1), c l j*z^(n-j)) -
      a*(∑ j ∈ Finset.range (n+1), c l j*z^(n-j)) = _
    rw [← hmain]
    ring

set_option maxHeartbeats 850000 in
theorem eval {k : ℕ} (y : Fin k → ℤ) (z : ℤ) :
    (∏ i, (z-y i)) = ∑ d ∈ Finset.range (k+1), coeff y d*z^(k-d) := by
  simpa only [List.map_ofFn, List.prod_ofFn, List.length_ofFn, Function.comp_def, coeff]
    using eval_list (List.ofFn y) z

end BPSW.MarkNewton
end

/- Adapted from BPSW.MarkCancel in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators

namespace BPSW.MarkCancel

set_option maxHeartbeats 850000 in
private theorem abs_dvd {m : ℕ} {a : ℤ} :
    (2 : ℤ)^m ∣ a ↔ (2 : ℕ)^m ∣ a.natAbs := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    (Int.dvd_natAbs.symm.trans Int.natCast_dvd_natCast :
      (↑((2 : ℕ)^m) : ℤ) ∣ a ↔ (2 : ℕ)^m ∣ a.natAbs)

set_option maxHeartbeats 850000 in
theorem cancel {x y : ℤ} {m h : ℕ} (hxy : (2 : ℤ)^m ∣ x*y)
    (hx : ¬(2 : ℤ)^h ∣ x) : (2 : ℤ)^(m-h) ∣ y := by
  by_cases hy : y = 0
  · simp [hy]
  have hx₀ : x.natAbs ≠ 0 := fun hz => hx (by simp [Int.natAbs_eq_zero.mp hz])
  have hy₀ : y.natAbs ≠ 0 := fun hz => hy (Int.natAbs_eq_zero.mp hz)
  have hvx : x.natAbs.factorization 2 < h := by
    apply lt_of_not_ge
    intro hv
    exact hx (abs_dvd.mpr ((Nat.prime_two.pow_dvd_iff_le_factorization hx₀).mpr hv))
  have hxyN : (2 : ℕ)^m ∣ x.natAbs*y.natAbs := by
    simpa only [Int.natAbs_mul] using abs_dvd.mp hxy
  have hvxy := (Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero hx₀ hy₀)).mp hxyN
  rw [Nat.factorization_mul hx₀ hy₀, Finsupp.add_apply] at hvxy
  exact abs_dvd.mpr ((Nat.prime_two.pow_dvd_iff_le_factorization hy₀).mpr (by omega))

set_option maxHeartbeats 850000 in
private theorem cancel_finset {α : Type*} (F : Finset α) (f : α → ℤ) (y : ℤ) {m h : ℕ}
    (hd : (2 : ℤ)^m ∣ (∏ i ∈ F, f i)*y)
    (hu : ∀ i ∈ F, ¬(2 : ℤ)^h ∣ f i) :
    (2 : ℤ)^(m-h*F.card) ∣ y := by
  classical
  induction F using Finset.induction_on generalizing m with
  | empty => simpa only [Finset.prod_empty, one_mul, Finset.card_empty, mul_zero, Nat.sub_zero] using hd
  | @insert i F hi ih =>
    have hm : (2 : ℤ)^(m-h) ∣ (∏ j ∈ F, f j)*y :=
      cancel (by simpa only [Finset.prod_insert hi, mul_assoc] using hd)
        (hu i (Finset.mem_insert_self _ _))
    rw [Finset.card_insert_of_notMem hi, Nat.mul_succ, Nat.add_comm (h*F.card) h, ← Nat.sub_sub]
    exact ih hm (fun j hj => hu j (Finset.mem_insert_of_mem hj))

set_option maxHeartbeats 850000 in
theorem root {k m h : ℕ} {y : Fin k → ℤ} (hk : 1 ≤ k)
    (hy : ∀ i j, i ≠ j → ¬(2 : ℤ)^h ∣ y i-y j) (z : ℤ)
    (hp : (2 : ℤ)^m ∣ ∏ i, (z-y i)) :
    ∃ i, (2 : ℤ)^(m-h*(k-1)) ∣ z-y i := by
  classical
  have hchoose : ∃ i : Fin k, ∀ j, j ≠ i → ¬(2 : ℤ)^h ∣ z-y j := by
    by_cases h : ∃ i : Fin k, (2 : ℤ)^h ∣ z-y i
    · obtain ⟨i, hi⟩ := h
      refine ⟨i, fun j hji hj => hy i j hji.symm ?_⟩
      rw [show y i-y j = (z-y j)-(z-y i) by ring]
      exact dvd_sub hj hi
    · exact ⟨⟨0,hk⟩, fun j _ hj => h ⟨j,hj⟩⟩
  obtain ⟨i, hi⟩ := hchoose
  have hp' : (2 : ℤ)^m ∣ (∏ j ∈ Finset.univ.erase i, (z-y j))*(z-y i) := by
    rw [Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    exact hp
  have hd := cancel_finset (Finset.univ.erase i) (fun j => z-y j) (z-y i) hp'
    (fun j hj => hi j (Finset.mem_erase.mp hj).1)
  exact ⟨i, by simpa only [Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin] using hd⟩

end BPSW.MarkCancel
end

/- Adapted from BPSW.MarkShift in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MarkShift

open BPSW.MarkNewton
variable {k b s : ℕ}

set_option maxHeartbeats 850000 in
theorem translate (x : Fin b → ℤ) (A : ℤ) (d : ℕ) :
    power (fun i => x i - A) d =
    ∑ j ∈ Finset.range (d+1), power x j * (-A)^(d-j) * (d.choose j : ℤ) := by
  simp only [power,sub_eq_add_neg,add_pow,Finset.sum_mul]
  rw [Finset.sum_comm]

set_option maxHeartbeats 850000 in
private theorem trans_eq (x y : Fin k → ℤ) (u v u' v' : Fin s → ℤ)
    (he : ∀ j, 1 ≤ j → j ≤ k →
      (power u j - power v j) - power x j = (power u' j - power v' j) - power y j)
    (A : ℤ) {d : ℕ} (hd : d ≤ k) :
    (power (fun i => u i-A) d - power (fun i => v i-A) d) - power (fun i => x i-A) d =
    (power (fun i => u' i-A) d - power (fun i => v' i-A) d) - power (fun i => y i-A) d := by
  simp only [translate,← Finset.sum_sub_distrib,← sub_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := Finset.mem_range.mp hj
  by_cases hj0 : j = 0
  · simp [hj0,power]
  rw [he j (by omega) (by omega)]

set_option maxHeartbeats 850000 in
def affine (a l : ℤ) (x : Fin b → ℤ) := fun i => a+l*x i

set_option maxHeartbeats 850000 in
private theorem scale (x : Fin b → ℤ) (A l : ℤ) (d : ℕ) :
    power (fun i => affine A l x i-A) d = l^d * power x d := by
  simp only [affine,power,add_sub_cancel_left,mul_pow,Finset.mul_sum]

set_option maxHeartbeats 850000 in
private theorem center (x : Fin b → ℤ) (a l c : ℤ) (d : ℕ) :
    power (fun i => affine a l x i-(a+l*c)) d =
    l^d * power (fun i => x i-c) d := by
  simp only [affine,power,add_sub_add_left_eq_sub,← mul_sub,mul_pow,Finset.mul_sum]

set_option maxHeartbeats 850000 in
theorem match_power {a l c P : ℤ} (hl : l ≠ 0) (x y : Fin k → ℤ) (u v u' v' : Fin s → ℤ)
    (he : ∀ j, 1 ≤ j → j ≤ k →
      (power (affine (a+l*c) (l*P) u) j - power (affine (a+l*c) (l*P) v) j) -
        power (affine a l x) j =
      (power (affine (a+l*c) (l*P) u') j - power (affine (a+l*c) (l*P) v') j) -
        power (affine a l y) j)
    (d : ℕ) (hd : d ≤ k) :
    power (fun i => x i-c) d ≡ power (fun i => y i-c) d [ZMOD P^d] := by
  have hh := trans_eq _ _ _ _ _ _ he (a+l*c) hd
  rw [center,center,scale,scale,scale,scale,mul_pow] at hh
  apply Int.modEq_iff_dvd.mpr
  use (power u' d-power v' d)-(power u d-power v d)
  apply mul_left_cancel₀ (pow_ne_zero d hl)
  linear_combination hh

end BPSW.MarkShift
end

/- Adapted from BPSW.MomentChild in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MomentChild

open BPSW.MomentGrid BPSW.MomentMass BPSW.MarkNewton BPSW.MarkShift
variable {k s b Z P W : ℕ} {a l : ℤ}

set_option maxHeartbeats 850000 in
def zoom (hz : Z = P*W) (c : Fin P) (n : Fin W) : Fin Z :=
  ⟨c.val+P*n.val, by
    have h := Nat.mul_le_mul_left P n.isLt
    rw [Nat.mul_succ] at h
    omega⟩

set_option maxHeartbeats 850000 in
private theorem join (hz : Z = P*W) (c : Fin P) (x : Rows k Z) (u : Rows s W) :
    row k a l (Fin.append x (fun i => zoom hz c (u i))) =
      row k a l x + row k (a+l*c.val) (l*P) u := by
  unfold row
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold zoom
  push_cast
  ring_nf

set_option maxHeartbeats 850000 in
theorem include_child (hz : Z = P*W) (c : Fin P) (x y : Rows k Z) {η : Vec k}
    (hη : η ∈ diffs k s W (a+l*c.val) (l*P)) :
    row k a l x - row k a l y + η ∈ diffs k (k+s) Z a l := by
  obtain ⟨⟨u,v⟩,_,rfl⟩ := Finset.mem_image.mp hη
  refine Finset.mem_image.mpr ⟨(Fin.append x (fun i => zoom hz c (u i)),
    Fin.append y (fun i => zoom hz c (v i))),Finset.mem_univ _,?_⟩
  simp only [join]
  abel

set_option maxHeartbeats 850000 in
def castRow (x : Rows b Z) := fun i => ((x i).val:ℤ)

set_option maxHeartbeats 850000 in
def moved (c : ℤ) (x : Rows b Z) := fun i => castRow x i - c

set_option maxHeartbeats 850000 in
theorem power_eq (x : Rows b Z) (i : Fin k) :
    row k a l x i = power (affine a l (castRow x)) (i.val+1) := by
  simp only [row,Finset.sum_apply,p,power,affine,castRow]

set_option maxHeartbeats 850000 in
theorem relation (hl : l ≠ 0) (c : Fin P) {y y' : Rows k Z} {η η' : Vec k}
    (hu : η ∈ diffs k s W (a+l*c.val) (l*P))
    (hu' : η' ∈ diffs k s W (a+l*c.val) (l*P))
    (he : η - row k a l y = η' - row k a l y') (d : ℕ) (hd : d ≤ k) :
    power (moved c.val y) d ≡ power (moved c.val y') d [ZMOD (P:ℤ)^d] := by
  obtain ⟨⟨u,v⟩,_,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨⟨u',v'⟩,_,rfl⟩ := Finset.mem_image.mp hu'
  refine match_power (a:=a) hl (castRow y) (castRow y') (castRow u) (castRow v)
    (castRow u') (castRow v') ?_ d hd
  intro j hj hjk
  let i : Fin k := ⟨j-1,by omega⟩
  have ht := congrFun he i
  simp only [Pi.sub_apply,power_eq,show i.val+1 = j from Nat.sub_add_cancel hj] at ht
  exact ht

end BPSW.MomentChild
end

/- Adapted from BPSW.MomentSquare in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MomentSquare

open BPSW.MomentGrid BPSW.MomentMass
open scoped ComplexConjugate
variable {k r b Z : ℕ}

set_option maxHeartbeats 850000 in
noncomputable def block (T : Finset (Rows b Z)) (a l : ℤ) (x : Grid k r) : ℂ :=
  ∑ u ∈ T, char x (row k a l u)

set_option maxHeartbeats 850000 in
noncomputable def next (w : Grid k r → ℝ) (T : Finset (Rows b Z)) (a l : ℤ) :=
  fun x => w x * ‖block T a l x‖^2

set_option maxHeartbeats 850000 in
theorem sub (x : Grid k r) (y z : Vec k) :
    char x (y-z) = char x y * conj (char x z) := by
  simp only [char,Pi.sub_apply,Int.cast_sub,mul_sub]
  simp only [sub_eq_add_neg,AddChar.map_add_eq_mul,
    AddChar.map_neg_eq_inv,AddChar.inv_apply_eq_conj,Finset.prod_mul_distrib,map_prod]

set_option maxHeartbeats 850000 in
theorem sum_char {ι : Type} (x : Grid k r) (y : ι → Vec k) (s : Finset ι) :
    char x (∑ i ∈ s, y i) = ∏ i ∈ s, char x (y i) := by
  induction s using Finset.induction_on with
  | empty => simp [char]
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,MomentGrid.add,ih]

set_option maxHeartbeats 850000 in
theorem expansion (x : Grid k r) (a l : ℤ) :
    F Z a l x ^ b = block (Finset.univ : Finset (Rows b Z)) a l x := by
  unfold F block
  rw [Fintype.sum_pow]
  exact Finset.sum_congr rfl fun u _ => (sum_char x _ _).symm

set_option maxHeartbeats 850000 in
theorem square (T : Finset (Rows b Z)) (a l : ℤ) (x : Grid k r) :
    (↑(‖block T a l x‖^2):ℂ) =
    ∑ uv ∈ T ×ˢ T, char x (row k a l uv.1 - row k a l uv.2) := by
  rw [Complex.ofReal_pow,← Complex.mul_conj',Finset.sum_product]
  simp only [block,map_sum,Finset.sum_mul,Finset.mul_sum,sub]
  exact Finset.sum_comm

set_option maxHeartbeats 850000 in
theorem shift (w : Grid k r → ℝ) (T : Finset (Rows b Z)) (a l : ℤ) (y : Vec k) :
    MomentMass.fourier (next w T a l) y =
    ∑ uv ∈ T ×ˢ T, MomentMass.fourier w (row k a l uv.1 - row k a l uv.2 + y) := by
  unfold MomentMass.fourier next
  rw [Finset.sum_comm (s:=T ×ˢ T)]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Complex.ofReal_mul,square,Finset.mul_sum,Finset.sum_mul,MomentGrid.add,mul_assoc]

set_option maxHeartbeats 850000 in
theorem terminal {w : Grid k r → ℝ} (hw : ∀ x, 0 ≤ w x) (b Z : ℕ) (a l : ℤ) (t : ℕ) :
    H w b Z a l t ≤ (Z:ℝ)^(2*b) * mass w b Z a l := by
  let T := (Finset.univ : Finset (Rows b Z))
  have hall : H w b Z a l t ≤ ∑ x, next w T a l x := by
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hw x)
    change (if _ then _ else _) ≤ ‖block Finset.univ a l x‖^2
    rw [← expansion (b:=b) (Z:=Z),norm_pow,← pow_mul,mul_comm b]
    split
    · exact le_rfl
    · positivity
  have he : (↑(∑ x, next w T a l x):ℂ) = MomentMass.fourier (next w T a l) 0 := by
    simp [MomentMass.fourier,char]
  refine hall.trans ?_
  nth_rw 1 [← Real.norm_of_nonneg (show 0 ≤ ∑ x, next w T a l x from
    Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _))]
  rw [← Complex.norm_real,he,shift]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _uv ∈ T ×ˢ T, mass w b Z a l := by
      refine Finset.sum_le_sum fun uv _ => ?_
      rw [add_zero]
      exact Finset.single_le_sum (f:=fun y => ‖MomentMass.fourier w y‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_image.mpr ⟨uv,Finset.mem_univ _,rfl⟩)
    _ = _ := by
      simp only [T,Finset.sum_const,Finset.card_product,Finset.card_univ,Rows,
        Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,
        show 2*b = b+b by omega,pow_add]

end BPSW.MomentSquare
end

/- Adapted from BPSW.MarkCode in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators
open BPSW.MarkNewton

namespace BPSW.MarkCode

set_option maxHeartbeats 850000 in
def code {k : ℕ} (v h : ℕ) (y : Fin k → ℤ) (i : Fin k) : ℤ :=
  (coeff y (i.val+1) % (2 : ℤ)^(v*k)) / (2 : ℤ)^(v*(i.val+1)-h)

set_option maxHeartbeats 850000 in
theorem range {k : ℕ} (v h : ℕ) (y : Fin k → ℤ) (i : Fin k) :
    0 ≤ code v h y i ∧ code v h y i < (2 : ℤ)^(v*(k-(i.val+1))+h) := by
  let d := i.val+1
  let Q : ℤ := 2^(v*k)
  let M : ℤ := 2^(v*d-h)
  have hQ : 0 < Q := by unfold Q; positivity
  have hM : 0 < M := by unfold M; positivity
  have hd : d ≤ k := i.isLt
  have hprod : v*k = v*d+v*(k-d) := by
    rw [← Nat.mul_add, show d+(k-d)=k by omega]
  have hexp : v*k ≤ (v*(k-d)+h)+(v*d-h) := by omega
  change 0 ≤ (coeff y d % Q)/M ∧ (coeff y d % Q)/M < (2 : ℤ)^(v*(k-d)+h)
  refine ⟨Int.ediv_nonneg (Int.emod_nonneg _ hQ.ne') hM.le, (Int.ediv_lt_iff_lt_mul hM).2 ?_⟩
  refine (Int.emod_lt_of_pos _ hQ).trans_le ?_
  unfold Q M
  rw [← pow_add]
  exact pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hexp

set_option maxHeartbeats 850000 in
private theorem sum_modEq {α : Type*} (F : Finset α) {f g : α → ℤ} {Q : ℤ}
    (h : ∀ j ∈ F, f j ≡ g j [ZMOD Q]) :
    (∑ j ∈ F, f j) ≡ (∑ j ∈ F, g j) [ZMOD Q] := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert j F hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

set_option maxHeartbeats 850000 in
private theorem quotient_modEq {Q M a b : ℤ} (hMQ : M ∣ Q)
    (hc : (a % Q)/M = (b % Q)/M) (hm : a ≡ b [ZMOD M]) :
    a ≡ b [ZMOD Q] := by
  have hsmall : a % Q ≡ b % Q [ZMOD M] :=
    ((Int.mod_modEq a Q).of_dvd hMQ).trans (hm.trans ((Int.mod_modEq b Q).of_dvd hMQ).symm)
  change a % Q = b % Q
  have ha := Int.emod_add_ediv_mul (a % Q) M
  have hb := Int.emod_add_ediv_mul (b % Q) M
  rw [hsmall.eq, hc] at ha
  exact ha.symm.trans hb

set_option maxHeartbeats 850000 in
private theorem newton_pair {k d : ℕ} {y y' : Fin k → ℤ} {Q : ℤ}
    (hc : ∀ j ≤ d, coeff y j ≡ coeff y' j [ZMOD Q])
    (hp : ∀ j ≤ d, power y j ≡ power y' j [ZMOD Q]) :
    (↑(d+1 : ℕ) : ℤ)*coeff y (d+1) + power y (d+1) ≡
      (↑(d+1 : ℕ) : ℤ)*coeff y' (d+1) + power y' (d+1) [ZMOD Q] := by
  have he (w : Fin k → ℤ) : (↑(d+1 : ℕ) : ℤ)*coeff w (d+1) + power w (d+1) =
      -(∑ j ∈ Finset.range d, power w (j+1)*coeff w (d-j)) := by
    linarith only [newton w d]
  rw [he y, he y']
  apply Int.ModEq.neg
  exact sum_modEq (Finset.range d) fun j hj =>
    (hp (j+1) (Finset.mem_range.mp hj)).mul (hc (d-j) (Nat.sub_le d j))

set_option maxHeartbeats 850000 in
theorem coeff_modEq {k v h : ℕ} {y y' : Fin k → ℤ} (hk : k < 2^h)
    (hc : code v h y = code v h y')
    (hp : ∀ d : ℕ, 1 ≤ d → d ≤ k → power y d ≡ power y' d [ZMOD (2 : ℤ)^(v*d)])
    {d : ℕ} (hd : d ≤ k) :
    coeff y d ≡ coeff y' d [ZMOD (2 : ℤ)^(v*k)] := by
  have both (e : ℕ) : e ≤ k →
      (coeff y e ≡ coeff y' e [ZMOD (2 : ℤ)^(v*k)]) ∧
      (power y e ≡ power y' e [ZMOD (2 : ℤ)^(v*k)]) := by
    induction e using Nat.strong_induction_on with
    | ind e ih =>
      intro he
      cases e with
      | zero => simp [coeff, MarkNewton.zero, power]
      | succ d =>
        have hPair := newton_pair (d := d) (y := y) (y' := y') (Q := (2 : ℤ)^(v*k))
          (fun j hj => (ih j (by omega) (by omega)).1)
          (fun j hj => (ih j (by omega) (by omega)).2)
        have hmodulus : (2 : ℤ)^(v*(d+1)) ∣ (2 : ℤ)^(v*k) :=
          pow_dvd_pow _ (Nat.mul_le_mul_left v he)
        have hpow := hp (d+1) (by omega) he
        have hmul := hpow.add_right_cancel (hPair.of_dvd hmodulus)
        have hsub : (2 : ℤ)^(v*(d+1)) ∣ (↑(d+1 : ℕ) : ℤ)*(coeff y' (d+1)-coeff y (d+1)) := by
          rw [mul_sub]
          exact hmul.dvd
        have hndvd : ¬(2 : ℤ)^h ∣ (↑(d+1 : ℕ) : ℤ) := by
          intro hdiv
          have hNat : (2 : ℕ)^h ∣ d+1 := by exact_mod_cast hdiv
          exact (not_le_of_gt (show d+1 < 2^h from he.trans_lt hk)) (Nat.le_of_dvd (by omega) hNat)
        have hsmall : coeff y (d+1) ≡ coeff y' (d+1) [ZMOD (2 : ℤ)^(v*(d+1)-h)] :=
          Int.modEq_iff_dvd.mpr (MarkCancel.cancel hsub hndvd)
        let i : Fin k := ⟨d, by omega⟩
        have hCode : (coeff y (d+1) % (2 : ℤ)^(v*k))/(2 : ℤ)^(v*(d+1)-h) =
            (coeff y' (d+1) % (2 : ℤ)^(v*k))/(2 : ℤ)^(v*(d+1)-h) := congrFun hc i
        have hCoeff : coeff y (d+1) ≡ coeff y' (d+1) [ZMOD (2 : ℤ)^(v*k)] :=
          quotient_modEq ((pow_dvd_pow _ (Nat.sub_le _ _)).trans hmodulus) hCode hsmall
        exact ⟨hCoeff, (hCoeff.mul_left _).add_left_cancel hPair⟩
  exact (both d hd).1

set_option maxHeartbeats 850000 in
theorem dvd_product {k v h : ℕ} {y y' : Fin k → ℤ} (hk : k < 2^h)
    (hc : code v h y = code v h y')
    (hp : ∀ d : ℕ, 1 ≤ d → d ≤ k → power y d ≡ power y' d [ZMOD (2 : ℤ)^(v*d)])
    (i₀ : Fin k) : (2 : ℤ)^(v*k) ∣ ∏ i, (y' i₀-y i) := by
  let z := y' i₀
  have h : (∏ i, (z-y i)) ≡ (∏ i, (z-y' i)) [ZMOD (2 : ℤ)^(v*k)] := by
    rw [eval, eval]
    exact sum_modEq (Finset.range (k+1)) fun d hd =>
      (coeff_modEq hk hc hp (by have := Finset.mem_range.mp hd; omega)).mul_right (z^(k-d))
  have hzero : (∏ i : Fin k, (z-y' i)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i₀) (show z-y' i₀ = 0 from sub_self _)
  rw [hzero] at h
  exact Int.modEq_zero_iff_dvd.mp h

end BPSW.MarkCode
end

/- Adapted from BPSW.MarkLift in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators
open BPSW.MarkNewton BPSW.MarkCode

namespace BPSW.MarkLift

set_option maxHeartbeats 850000 in
private theorem card_Ico_pow (s : ℕ) :
    (Finset.Ico (0 : ℤ) ((2 : ℤ)^s)).card = 2^s := by
  rw [Int.card_Ico, sub_zero, show (2 : ℤ)^s = (↑((2 : ℕ)^s) : ℤ) by norm_cast,
    Int.toNat_natCast]

set_option maxHeartbeats 850000 in
private theorem residue_bound {S : Finset ℤ} {A a : ℤ} {m s : ℕ}
    (hS : ∀ z ∈ S, A ≤ z ∧ z < A+(2 : ℤ)^m ∧ a ≡ z [ZMOD (2 : ℤ)^(m-s)]) :
    S.card ≤ 2^s := by
  let Q : ℤ := 2^m
  let M : ℤ := 2^(m-s)
  let f (z : ℤ) := (z-A)/M
  have hM : 0 < M := by unfold M; positivity
  have hbound : Q ≤ (2 : ℤ)^s*M := by
    unfold Q M
    rw [← pow_add]
    exact pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (by omega)
  have hc : S.card ≤ (Finset.Ico (0 : ℤ) ((2 : ℤ)^s)).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro z hz
      have ⟨hl, hh, _⟩ := hS z hz
      have hlt : z-A < Q := by unfold Q; omega
      exact Finset.mem_Ico.mpr
        ⟨Int.ediv_nonneg (sub_nonneg.mpr hl) hM.le, (Int.ediv_lt_iff_lt_mul hM).2 (hlt.trans_le hbound)⟩
    · intro z hz w hw he
      have hzw : z-A ≡ w-A [ZMOD M] :=
        (((hS z hz).2.2.symm.trans (hS w hw).2.2).sub_right A)
      have hz' := Int.emod_add_ediv_mul (z-A) M
      have hw' := Int.emod_add_ediv_mul (w-A) M
      change (z-A)/M = (w-A)/M at he
      rw [hzw.eq, he] at hz'
      have hsub := hz'.symm.trans hw'
      omega
  exact hc.trans_eq (card_Ico_pow s)

set_option maxHeartbeats 850000 in
private theorem fibre {k m h : ℕ} (hk : 1 ≤ k) (A : ℤ) (F : Finset (Fin k → ℤ))
    (y₀ : Fin k → ℤ)
    (hs : ∀ i j, i ≠ j → ¬(2 : ℤ)^h ∣ y₀ i-y₀ j)
    (hr : ∀ y ∈ F, ∀ i, A ≤ y i ∧ y i < A+(2 : ℤ)^m)
    (hp : ∀ y ∈ F, ∀ i, (2 : ℤ)^m ∣ ∏ j, (y i-y₀ j)) :
    F.card ≤ (k*2^(h*(k-1)))^k := by
  classical
  let s := h*(k-1)
  let I := Finset.Ico A (A+(2 : ℤ)^m)
  let R (i : Fin k) := I.filter fun z => y₀ i ≡ z [ZMOD (2 : ℤ)^(m-s)]
  let S := Finset.univ.biUnion R
  have hR (i : Fin k) : (R i).card ≤ 2^s := by
    apply residue_bound (A := A) (a := y₀ i) (m := m)
    intro z hz
    obtain ⟨hzI, hzM⟩ := Finset.mem_filter.mp hz
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hzI
    exact ⟨hl, hu, hzM⟩
  have hS : S.card ≤ k*2^s :=
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => hR i)).trans_eq (by simp)
  have hsub : F ⊆ Fintype.piFinset (fun _ : Fin k => S) := by
    intro y hy
    refine Fintype.mem_piFinset.mpr fun i => ?_
    obtain ⟨j, hj⟩ := MarkCancel.root hk hs (y i) (hp y hy i)
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr (hr y hy i), Int.modEq_iff_dvd.mpr hj⟩⟩
  calc
    _ ≤ (Fintype.piFinset (fun _ : Fin k => S)).card := Finset.card_le_card hsub
    _ = S.card^k := by rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := Nat.pow_le_pow_left hS _

set_option maxHeartbeats 850000 in
private theorem card_codes {k : ℕ} (v h : ℕ) (Y : Finset (Fin k → ℤ)) :
    (Y.image (code v h)).card ≤ 2^(v*(∑ i : Fin k, (k-(i.val+1)))+h*k) := by
  classical
  let caps (i : Fin k) := v*(k-(i.val+1))+h
  let V (i : Fin k) := Finset.Ico (0 : ℤ) ((2 : ℤ)^(caps i))
  have hsub : Y.image (code v h) ⊆ Fintype.piFinset V := by
    intro w hw
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hw
    exact Fintype.mem_piFinset.mpr fun i => Finset.mem_Ico.mpr (MarkCode.range v h y i)
  calc
    _ ≤ (Fintype.piFinset V).card := Finset.card_le_card hsub
    _ = ∏ i : Fin k, 2^(caps i) := by
      rw [Fintype.card_piFinset]
      exact Finset.prod_congr rfl fun i _ => card_Ico_pow (caps i)
    _ = _ := by
      rw [Finset.prod_pow_eq_pow_sum]
      simp only [caps, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
        Nat.cast_id, Finset.card_univ, Fintype.card_fin, mul_comm k h]

set_option maxHeartbeats 850000 in
theorem bound {k v h : ℕ} (hk : 1 ≤ k) (hk' : k < 2^h) (A : ℤ)
    (Y : Finset (Fin k → ℤ))
    (hr : ∀ y ∈ Y, ∀ i, A ≤ y i ∧ y i < A+(2 : ℤ)^(v*k))
    (hs : ∀ y ∈ Y, ∀ i j, i ≠ j → ¬(2 : ℤ)^h ∣ y i-y j)
    (hp : ∀ y ∈ Y, ∀ z ∈ Y, ∀ d, 1 ≤ d → d ≤ k →
      power y d ≡ power z d [ZMOD (2 : ℤ)^(v*d)]) :
    Y.card ≤ 2^(v*(∑ i : Fin k, (k-(i.val+1))))*k^k*2^(h*k^2) := by
  classical
  let f := code (k := k) v h
  let L : ℕ := (k*2^(h*(k-1)))^k
  have hF (w : Fin k → ℤ) (hw : w ∈ Y.image f) : (Y.filter fun y => f y = w).card ≤ L := by
    obtain ⟨y₀, hy₀, hyCode⟩ := Finset.mem_image.mp hw
    refine fibre (m := v*k) hk A (Y.filter fun y => f y = w) y₀ (hs y₀ hy₀)
      (fun y hy => hr y (Finset.mem_filter.mp hy).1) ?_
    intro y hy i
    exact MarkCode.dvd_product hk' (hyCode.trans (Finset.mem_filter.mp hy).2.symm)
      (hp y₀ hy₀ y (Finset.mem_filter.mp hy).1) i
  have hExp : h*k + (h*(k-1))*k = h*k^2 := calc
    _ = h*((1+(k-1))*k) := by ring
    _ = _ := by rw [show 1+(k-1)=k by omega, pow_two]
  calc
    _ = ∑ w ∈ Y.image f, (Y.filter fun y => f y = w).card := Finset.card_eq_sum_card_image f Y
    _ ≤ ∑ _w ∈ Y.image f, L := Finset.sum_le_sum hF
    _ = (Y.image f).card*L := by simp
    _ ≤ 2^(v*(∑ i : Fin k, (k-(i.val+1)))+h*k)*L := Nat.mul_le_mul_right _ (card_codes v h Y)
    _ = _ := by
      unfold L
      rw [pow_add, mul_pow, ← pow_mul, ← hExp, pow_add]
      ring

end BPSW.MarkLift
end

/- Adapted from BPSW.MarkRepeat in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MarkRepeat

set_option maxHeartbeats 850000 in
def Good {k Z : ℕ} (B : ℕ) (u : Fin k → Fin Z) : Prop :=
  ∀ i j, i ≠ j → (u i).val % B ≠ (u j).val % B

set_option maxHeartbeats 850000 in
private def collision {k Z : ℕ} (B : ℕ) (i j : Fin k) : Finset (Fin k → Fin Z) :=
  Finset.univ.filter fun u => (u i).val % B = (u j).val % B

set_option maxHeartbeats 850000 in
private def refill {B Z : ℕ} (hB : 0 < B) (hZ : B ∣ Z) (x : Fin Z) (t : Fin B) : Fin Z :=
  ⟨B*(x.val/B)+t.val, by
    have hx : x.val/B < Z/B := (Nat.div_lt_iff_lt_mul hB).2
      (by simpa only [Nat.div_mul_cancel hZ] using x.isLt)
    calc
      _ < B*(x.val/B)+B := Nat.add_lt_add_left t.isLt _
      _ = B*(x.val/B+1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ B*(Z/B) := Nat.mul_le_mul_left _ hx
      _ = Z := Nat.mul_div_cancel' hZ⟩

set_option maxHeartbeats 850000 in
private theorem refill_mod {B Z : ℕ} (hB : 0 < B) (hZ : B ∣ Z) (x : Fin Z) (t : Fin B) :
    (refill hB hZ x t).val % B = t.val := by
  change (B*(x.val/B)+t.val) % B = t.val
  rw [Nat.add_comm (B*(x.val/B)), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.isLt]

set_option maxHeartbeats 850000 in
private theorem refill_div {B Z : ℕ} (hB : 0 < B) (hZ : B ∣ Z) (x : Fin Z) (t : Fin B) :
    (refill hB hZ x t).val / B = x.val/B := by
  change (B*(x.val/B)+t.val) / B = x.val/B
  rw [Nat.mul_add_div hB, Nat.div_eq_of_lt t.isLt, Nat.add_zero]

set_option maxHeartbeats 850000 in
private theorem collision_bound {k Z B : ℕ} (hB : 0 < B) (hZ : B ∣ Z) {i j : Fin k}
    (hij : i ≠ j) : B*(collision (Z := Z) B i j).card ≤ Z^k := by
  let F := collision (Z := Z) B i j
  let f (x : ↥F × Fin B) : Fin k → Fin Z :=
    Function.update x.1.val j (refill hB hZ (x.1.val j) x.2)
  have hf : Function.Injective f := by
    intro x y he
    have hnew : refill hB hZ (x.1.val j) x.2 = refill hB hZ (y.1.val j) y.2 := by
      simpa only [f, Function.update_self] using congrFun he j
    have hout (r : Fin k) (hr : r ≠ j) : x.1.val r = y.1.val r := by
      simpa only [f, Function.update_of_ne hr] using congrFun he r
    have hmod : (x.1.val j).val % B = (y.1.val j).val % B :=
      ((Finset.mem_filter.mp x.1.property).2.symm.trans
        (congrArg (fun a : Fin Z => a.val % B) (hout i hij))).trans
        (Finset.mem_filter.mp y.1.property).2
    have hdiv : (x.1.val j).val/B = (y.1.val j).val/B := by
      simpa only [refill_div] using congrArg (fun a : Fin Z => a.val/B) hnew
    have hj : x.1.val j = y.1.val j := by
      apply Fin.ext
      have ex := Nat.mod_add_div (x.1.val j).val B
      have ey := Nat.mod_add_div (y.1.val j).val B
      rw [hmod, hdiv] at ex
      exact ex.symm.trans ey
    apply Prod.ext
    · apply Subtype.ext
      funext r
      by_cases hr : r=j
      · simpa only [hr] using hj
      · exact hout r hr
    · apply Fin.ext
      simpa only [refill_mod] using congrArg (fun a : Fin Z => a.val % B) hnew
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Fintype.card_fun, F,
    Nat.mul_comm B] using Fintype.card_le_of_injective f hf

set_option maxHeartbeats 850000 in
theorem bound {k Z B : ℕ} (hB : 0 < B) (hZ : B ∣ Z) :
    B * (Finset.univ.filter fun u : Fin k → Fin Z => ¬ Good B u).card ≤ k^2 * Z^k := by
  let P := (Finset.univ : Finset (Fin k × Fin k)).filter fun p => p.1 ≠ p.2
  let C (p : Fin k × Fin k) := collision (Z := Z) B p.1 p.2
  let Bad := (Finset.univ : Finset (Fin k → Fin Z)).filter fun u => ¬ Good B u
  have hsub : Bad ⊆ P.biUnion C := by
    intro x hx
    by_contra ht
    apply (Finset.mem_filter.mp hx).2
    intro i j hij he
    exact ht (Finset.mem_biUnion.mpr ⟨(i,j),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩)
  have hP : P.card ≤ k^2 := by
    simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, pow_two] using
      Finset.card_le_card (Finset.subset_univ P)
  calc
    _ ≤ B*(P.biUnion C).card := Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
    _ ≤ B*(∑ p ∈ P, (C p).card) := Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ p ∈ P, B*(C p).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _p ∈ P, Z^k := Finset.sum_le_sum fun p hp => collision_bound hB hZ (Finset.mem_filter.mp hp).2
    _ = P.card*Z^k := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hP

set_option maxHeartbeats 850000 in
theorem sep {k Z h : ℕ} {u : Fin k → Fin Z} (hu : Good (2^h) u) (c : ℤ)
    (i j : Fin k) (hij : i ≠ j) :
    ¬(2 : ℤ)^h ∣ ((u i).val-c)-((u j).val-c) := by
  intro hd
  apply hu i j hij
  change (u i).val ≡ (u j).val [MOD (2 : ℕ)^h]
  apply Int.natCast_modEq_iff.mp
  rw [Int.modEq_iff_dvd, Nat.cast_pow, Nat.cast_ofNat,
    show (↑(u j).val : ℤ)-(u i).val = -(((u i).val-c)-((u j).val-c)) by ring]
  exact Int.dvd_neg.mpr hd

end BPSW.MarkRepeat
end

/- Adapted from BPSW.MomentFibre in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MomentFibre

open BPSW.MomentGrid BPSW.MomentMass BPSW.MomentChild BPSW.MomentSquare
variable {k r s v h Z W : ℕ} {a l : ℤ}

set_option maxHeartbeats 850000 in
noncomputable def T (k Z h : ℕ) :=
  Finset.univ.filter fun u : Rows k Z => MarkRepeat.Good (2^h) u

set_option maxHeartbeats 850000 in
def price (k v h : ℕ) := 2^(v*Km k)*k^k*2^(h*k^2)

set_option maxHeartbeats 850000 in
def dest (a l : ℤ) (x : Rows k Z) (p : Rows k Z × Vec k) :=
  row k a l x - row k a l p.1 + p.2

set_option maxHeartbeats 850000 in
private theorem eq_of_dest (x : Rows k Z) {p q : Rows k Z × Vec k}
    (he : dest a l x p = dest a l x q) :
    p.2 - row k a l p.1 = q.2 - row k a l q.1 := by
  apply add_left_cancel (a:=row k a l x)
  convert he using 1 <;> unfold dest <;> abel

set_option maxHeartbeats 850000 in
theorem card (hk : 1 ≤ k) (hb : k < 2^h) (hZ : Z ≤ 2^(v*k)) (hl : l ≠ 0)
    (c : Fin (2^v)) (x : Rows k Z) (S : Finset (Rows k Z × Vec k))
    (hm : ∀ p ∈ S, p ∈ T k Z h ×ˢ diffs k s W (a+l*c.val) (l*↑(2^v:ℕ)))
    (he : ∀ p ∈ S, ∀ q ∈ S, dest a l x p = dest a l x q) :
    S.card ≤ price k v h := by
  let f := fun p : Rows k Z × Vec k => moved c.val p.1
  have inj : Set.InjOn f S := by
    intro p hp q hq hf
    have hy : p.1 = q.1 := by
      funext i
      have hh := congrFun hf i
      simp only [f,moved,castRow,sub_left_inj,Int.ofNat_inj] at hh
      exact Fin.ext hh
    have hh := eq_of_dest x (he p hp q hq)
    rw [hy] at hh
    exact Prod.ext hy (sub_left_inj.mp hh)
  rw [← Finset.card_image_of_injOn inj]
  refine MarkLift.bound (v:=v) hk hb (-(c.val:ℤ)) _ ?_ ?_ ?_
  · intro y hy i
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hy
    have hi : ((p.1 i).val:ℤ) < (2:ℤ)^(v*k) := by exact_mod_cast (p.1 i).isLt.trans_le hZ
    unfold f moved castRow
    omega
  · intro y hy
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
    exact MarkRepeat.sep (Finset.mem_filter.mp (Finset.mem_product.mp (hm p hp)).1).2 c.val
  intro y hy z hz d _ hd
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
  have ht := relation hl c (Finset.mem_product.mp (hm p hp)).2
    (Finset.mem_product.mp (hm q hq)).2 (eq_of_dest x (he p hp q hq)) d hd
  simpa only [Nat.cast_pow,Nat.cast_ofNat,← pow_mul] using ht

set_option maxHeartbeats 850000 in
theorem one (hk : 1 ≤ k) (hb : k < 2^h) (hZ : Z ≤ 2^(v*k)) (hl : l ≠ 0)
    (hz : Z = 2^v*W) (c : Fin (2^v)) (x : Rows k Z) (g : Vec k → ℝ) (hg : ∀ y, 0 ≤ g y) :
    (∑ p ∈ T k Z h ×ˢ diffs k s W (a+l*c.val) (l*↑(2^v:ℕ)), g (dest a l x p)) ≤
    (price k v h:ℝ) * ∑ η ∈ diffs k (k+s) Z a l, g η := by
  let U := T k Z h ×ˢ diffs k s W (a+l*c.val) (l*↑(2^v:ℕ))
  have maps (p) (hp : p ∈ U) : dest a l x p ∈ diffs k (k+s) Z a l :=
    include_child hz c x p.1 (Finset.mem_product.mp hp).2
  rw [← Finset.sum_fiberwise_of_maps_to maps (fun p => g (dest a l x p)),Finset.mul_sum]
  refine Finset.sum_le_sum fun η _ => ?_
  let V := U.filter fun p => dest a l x p = η
  have hc : V.card ≤ price k v h :=
    card hk hb hZ hl c x V (s:=s) (W:=W) (a:=a) (fun _ hp => (Finset.mem_filter.mp hp).1)
      (fun _ hp _ hq => (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
  calc
    _ = ∑ _p ∈ V, g η := Finset.sum_congr rfl fun p hp => congrArg g (Finset.mem_filter.mp hp).2
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hg _)

set_option maxHeartbeats 850000 in
theorem mass_step (hk : 1 ≤ k) (hb : k < 2^h) (hZ : Z ≤ 2^(v*k)) (hl : l ≠ 0)
    (hz : Z = 2^v*W) (c : Fin (2^v)) (w : Grid k r → ℝ) (s : ℕ) (a : ℤ) :
    mass (MomentSquare.next w (T k Z h) a l) s W (a+l*c.val) (l*↑(2^v:ℕ)) ≤
    (Z:ℝ)^k * price k v h * mass w (k+s) Z a l := by
  let U := T k Z h
  let D := diffs k s W (a+l*c.val) (l*↑(2^v:ℕ))
  let g := fun η => ‖MomentMass.fourier w η‖
  have hc : U.card ≤ Z^k := by
    simpa only [Rows,Fintype.card_fun,Fintype.card_fin] using Finset.card_le_univ U
  have hpos : 0 ≤ mass w (k+s) Z a l := Finset.sum_nonneg fun _ _ => norm_nonneg _
  calc
    _ ≤ ∑ η ∈ D, ∑ uv ∈ U ×ˢ U, g (row k a l uv.1 - row k a l uv.2 + η) := by
      refine Finset.sum_le_sum fun η _ => ?_
      rw [shift]
      exact norm_sum_le _ _
    _ = ∑ x ∈ U, ∑ p ∈ U ×ˢ D, g (dest a l x p) := by
      rw [Finset.sum_comm,Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_product]
      rfl
    _ ≤ ∑ _x ∈ U, (price k v h:ℝ) * mass w (k+s) Z a l :=
      Finset.sum_le_sum fun x _ => one (a:=a) hk hb hZ hl hz c x g (fun _ => norm_nonneg _)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

end BPSW.MomentFibre
end

/- Adapted from BPSW.MomentClass in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MomentClass

open BPSW.MomentGrid BPSW.MomentMass
variable {k r s P Z W t : ℕ}

set_option maxHeartbeats 850000 in
theorem split_F (hz : Z = P*W) (a l : ℤ) (x : Grid k r) :
    F Z a l x = ∑ c : Fin P, F W (a+l*c.val) (l*P) x := by
  rw [mul_comm] at hz
  subst Z
  unfold F
  rw [← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun n _ => ?_
  change char x (p k (a + l * (↑(c.val+P*n.val):ℤ))) = _
  push_cast
  ring_nf

set_option maxHeartbeats 850000 in
theorem jensen (hp : 0 < P) (y : Fin P → ℝ) (hy : ∀ i, 0 ≤ y i) (n : ℕ) :
    (P:ℝ) * (∑ i, y i)^n ≤ (P:ℝ)^n * ∑ i, y i ^ n := by
  have hp' : (0:ℝ) < P := by exact_mod_cast hp
  have he : (∑ _i : Fin P, (P:ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ hp'.ne']
  have h := (convexOn_pow n).map_sum_le (p:=y)
    (fun _ _ => inv_nonneg.mpr hp'.le) he (fun i _ => hy i)
  simp only [smul_eq_mul,inv_mul_eq_div,← Finset.sum_div,div_pow] at h
  rw [div_le_div_iff₀ (by positivity) hp'] at h
  simpa only [mul_comm] using h

set_option maxHeartbeats 850000 in
theorem transfer (hp : 0 < P) (hz : Z = P*W) (hs : 1 ≤ s) (a l : ℤ) (x : Grid k r)
    (hh : (Z:ℝ)/2^t ≤ ‖F Z a l x‖) :
    (P:ℝ) * ‖F Z a l x‖^(2*s) ≤ (2:ℝ)^(2*s)*P^(2*s) *
      ∑ c : Fin P, if (W:ℝ) / 2^(t+1) ≤ ‖F W (a+l*c.val) (l*P) x‖ then
        ‖F W (a+l*c.val) (l*P) x‖^(2*s) else 0 := by
  let f (c : Fin P) := F W (a+l*c.val) (l*P) x
  let z := (W:ℝ)/2^(t+1)
  let y (c : Fin P) := if z ≤ ‖f c‖ then ‖f c‖ else 0
  have hy (i) : 0 ≤ y i := by unfold y; split <;> positivity
  have h1 : ‖F Z a l x‖ ≤ (∑ i, y i) + (P:ℝ)*z := by
    rw [split_F hz]
    refine (norm_sum_le _ _).trans ?_
    have ht : ∀ i, ‖f i‖ ≤ y i + z := by
      intro i
      unfold y
      split
      · exact le_add_of_nonneg_right (by unfold z; positivity)
      · rename_i h
        rw [zero_add]
        exact le_of_not_ge h
    simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => ht i)
  have he : (Z:ℝ)/2^t = 2 * P * z := by
    rw [hz,Nat.cast_mul]
    unfold z
    rw [pow_succ]
    ring
  have h2 : ‖F Z a l x‖ ≤ 2 * ∑ i, y i := by linarith
  calc
    _ ≤ (P:ℝ) * (2 * ∑ i, y i)^(2*s) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 _) (by positivity)
    _ = (2:ℝ)^(2*s) * (P * (∑ i, y i)^(2*s)) := by rw [mul_pow]; ring
    _ ≤ (2:ℝ)^(2*s) * (P^(2*s) * ∑ i, y i^(2*s)) :=
      mul_le_mul_of_nonneg_left (jensen hp y hy _) (by positivity)
    _ = _ := by
      rw [← mul_assoc]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold y f z
      split
      · rfl
      · exact zero_pow (by omega)

end BPSW.MomentClass
end

/- Adapted from BPSW.MomentStep in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MomentStep

open BPSW.MomentGrid BPSW.MomentMass BPSW.MomentSquare BPSW.MomentFibre
variable {k r s P Z W t h : ℕ}

set_option maxHeartbeats 850000 in
theorem kept (hd : 2^h ∣ Z) (hb : 2*k^2*2^(t*k) ≤ 2^h) (a l : ℤ)
    (x : Grid k r) (hh : (Z:ℝ)/2^t ≤ ‖F Z a l x‖) :
    ‖F Z a l x‖^k ≤ 2 * ‖block (T k Z h) a l x‖ := by
  let D := Finset.univ.filter fun u : Rows k Z => ¬ MarkRepeat.Good (2^h) u
  have he : F Z a l x ^ k = block (T k Z h) a l x + block D a l x := by
    rw [expansion]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hc : 2 * D.card * 2^(t*k) ≤ Z^k := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^h by positivity)
    calc
      _ = 2 * (2^h * D.card) * 2^(t*k) := by ring
      _ ≤ 2 * (k^2 * Z^k) * 2^(t*k) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (MarkRepeat.bound (by positivity) hd))
      _ = 2 * k^2 * 2^(t*k) * Z^k := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hb
  have hd' : 2 * ‖block D a l x‖ ≤ ‖F Z a l x‖^k := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hh k)
    rw [div_pow,← pow_mul,le_div_iff₀ (by positivity)]
    have hu : ‖block D a l x‖ ≤ (D.card:ℝ) := by
      unfold block
      refine (norm_sum_le _ _).trans ?_
      simp [MomentGrid.norm_char]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity))
      (by positivity)).trans (by exact_mod_cast hc)
  have ht := norm_add_le (block (T k Z h) a l x) (block D a l x)
  rw [← he,norm_pow] at ht
  linarith

set_option maxHeartbeats 850000 in
theorem step (hp : 0 < P) (hz : Z = P*W) (hs : 1 ≤ s)
    (hd : 2^h ∣ Z) (hb : 2*k^2*2^(t*k) ≤ 2^h) (a l : ℤ)
    {w : Grid k r → ℝ} (hw : ∀ x, 0 ≤ w x) :
    (P:ℝ) * H w (k+s) Z a l t ≤ 2^(2+2*s) * (P:ℝ)^(2*s) *
      ∑ c : Fin P, H (MomentSquare.next w (T k Z h) a l) s W (a+l*c.val) (l*P) (t+1) := by
  unfold H
  rw [Finset.sum_comm (s:=Finset.univ (α:=Fin P)),Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have hwx := hw x
  simp only [MomentSquare.next,← Finset.mul_sum]
  split_ifs with hh
  · have h1 := pow_le_pow_left₀ (by positivity) (kept hd hb a l x hh) 2
    have h2 := MomentClass.transfer hp hz hs a l x hh
    have h3 := mul_le_mul_of_nonneg_left
      (mul_le_mul h1 h2 (by positivity) (by positivity)) hwx
    rw [show 2*(k+s) = k*2+2*s by ring,pow_add,pow_mul,pow_add 2 2]
    convert h3 using 1 <;> ring
  · simp only [mul_zero]
    have hn : ∀ c : Fin P, 0 ≤ (if (W:ℝ)/2^(t+1) ≤ ‖F W (a+l*c.val) (l*P) x‖ then
        ‖F W (a+l*c.val) (l*P) x‖^(2*s) else 0) := by
      intro c
      split <;> positivity
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun c _ => hn c))

end BPSW.MomentStep
end

/- Adapted from BPSW.MarkBudget in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.MarkBudget

set_option maxHeartbeats 850000 in
private theorem scale {k : ℕ} (hk : 2 ≤ k) : 2*k^2 ≤ 2^(2*k) := by
  have hk₁ : k-1+1 = k := by omega
  have hp : k ≤ 2^(k-1) := by
    have hh : k-1 < (2 : ℕ)^(k-1) := Nat.lt_two_pow_self
    omega
  calc
    _ ≤ 2*(2^(k-1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)
    _ = 2^(1+(k-1)*2) := by rw [← pow_mul, pow_add, pow_one]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

set_option maxHeartbeats 850000 in
theorem threshold {k j : ℕ} (hk : 2^20 ≤ k) (hj : j < k^2) :
    2*k^2*2^((k+1+j)*k) ≤ 2^(k^4) := by
  have hk₂ : 2 ≤ k := (by decide : 2 ≤ (2 : ℕ)^20).trans hk
  have h₂ : 2*k ≤ k^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hk₂
  have h₃ : 2*k^2 ≤ k^3 := by
    rw [show k^3 = k*k^2 from pow_succ' k 2]
    exact Nat.mul_le_mul_right _ hk₂
  have h₄ : 2*k^3 ≤ k^4 := by
    rw [show k^4 = k*k^3 from pow_succ' k 3]
    exact Nat.mul_le_mul_right _ hk₂
  have he : 2*k+(k+1+j)*k ≤ k^4 := calc
    _ ≤ 2*k+(k+k^2)*k := Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    _ = 2*k+k^2+k^3 := by ring
    _ ≤ _ := by nlinarith only [h₂, h₃, h₄]
  calc
    _ ≤ 2^(2*k)*2^((k+1+j)*k) := Nat.mul_le_mul_right _ (scale hk₂)
    _ = 2^(2*k+(k+1+j)*k) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) he

set_option maxHeartbeats 850000 in
theorem distinct {k : ℕ} (hk : 2^20 ≤ k) : k < 2^(k^4) := by
  have hk₁ : 1 ≤ k := (by decide : 1 ≤ (2 : ℕ)^20).trans hk
  have hp : k ≤ k^4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hk₁ (by decide : 1 ≤ 4)
  exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) hp)

set_option maxHeartbeats 850000 in
theorem step {k s : ℕ} (hk : 2^20 ≤ k) (hs : s ≤ (k^2+1)*k) :
    2+2*s+2*k^2+k^4*k^2 ≤ 2*k^6 := by
  have hk₄ : 4 ≤ k := (by decide : 4 ≤ (2 : ℕ)^20).trans hk
  have hk₃ : 3 ≤ k := (by decide : 3 ≤ 4).trans hk₄
  have hk₁ : 1 ≤ k := by omega
  have hs' : s ≤ k^3+k := hs.trans_eq (by ring)
  have ha : 2*k+2 ≤ k^2 := calc
    _ ≤ 4*k := by omega
    _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ hk₄
  have hb : 3*k^2 ≤ k^3 := by
    rw [show k^3 = k*k^2 from pow_succ' k 2]
    exact Nat.mul_le_mul_right _ hk₃
  have hc : 3*k^3 ≤ k^4 := by
    rw [show k^4 = k*k^3 from pow_succ' k 3]
    exact Nat.mul_le_mul_right _ hk₃
  have hlocal : 2+2*s+2*k^2 ≤ k^6 :=
    (show 2+2*s+2*k^2 ≤ k^4 by nlinarith only [hs', ha, hb, hc]).trans
      (Nat.pow_le_pow_right hk₁ (by decide))
  rw [← pow_add]
  exact (Nat.add_le_add_right hlocal _).trans_eq (by ring)

set_option maxHeartbeats 850000 in
theorem total {k : ℕ} (hk : 2^20 ≤ k) : k^6+2*k^6*k^2 ≤ k^9 := by
  have hk₃ : 3 ≤ k := (by decide : 3 ≤ (2 : ℕ)^20).trans hk
  have hk₁ : 1 ≤ k := by omega
  have hk₂ : 1 ≤ k^2 := Nat.one_le_pow _ _ hk₁
  have he : 1+2*k^2 ≤ k^3 := calc
    _ ≤ 3*k^2 := by omega
    _ ≤ _ := by
      rw [show k^3 = k*k^2 from pow_succ' k 2]
      exact Nat.mul_le_mul_right _ hk₃
  calc
    _ = k^6*(1+2*k^2) := by ring
    _ ≤ k^6*k^3 := Nat.mul_le_mul_left _ he
    _ = _ := (pow_add _ _ _).symm

end BPSW.MarkBudget
end

/- Adapted from BPSW.MomentInduction in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MomentInduction

open BPSW.MomentGrid BPSW.MomentMass BPSW.MomentSquare BPSW.MomentFibre
variable {k r n b s t C v u : ℕ}

set_option maxHeartbeats 850000 in
def AtLevel (k r n b t C : ℕ) : Prop :=
  ∀ (a l : ℤ), l ≠ 0 → ∀ w : Grid k r → ℝ, (∀ x, 0 ≤ w x) →
    2^(n*K k) * H w b (2^n) a l t ≤
      2^(C + n*(2*b)) * mass w b (2^n) a l

set_option maxHeartbeats 850000 in
theorem stop (hn : n < k^4) (hc : k^6 ≤ C) : AtLevel k r n b t C := by
  intro a l _ w hw
  have he : n * K k ≤ C := calc
    _ ≤ k^4 * k^2 := Nat.mul_le_mul hn.le ((Nat.le_add_right _ _).trans_eq (degrees k))
    _ ≤ _ := by rwa [← pow_add]
  refine (mul_le_mul_of_nonneg_left (terminal hw b (2^n) a l t) (by positivity)).trans ?_
  rw [← mul_assoc,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,← pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
    (Nat.add_le_add_right he _)) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

set_option maxHeartbeats 850000 in
def fee (k v : ℕ) := v*Km k + k^2 + k^4*k^2

set_option maxHeartbeats 850000 in
private theorem price_le (k v : ℕ) : (price k v (k^4):ℝ) ≤ 2^(fee k v) := by
  have hu : k^k ≤ (2:ℕ)^(k^2) := by
    rw [sq,pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have hh : price k v (k^4) ≤ 2^(fee k v) := by
    unfold price fee
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)
  exact_mod_cast hh

set_option maxHeartbeats 850000 in
theorem cost (hk : 2^20 ≤ k) (hs : s ≤ (k^2+1)*k)
    (he : n = v+u) (hv : v*k ≤ n+k) :
    v*K k + ((2+2*s+v*(2*s)) + ((C+u*(2*s)) + (n*k + fee k v))) ≤
      C + 2*k^6 + n*(2*(k+s)) := by
  have hl := MarkBudget.step hk hs
  have ht := Nat.mul_le_mul_right k hv
  have ha := congrArg (v * ·) (degrees k)
  unfold fee
  subst n
  nlinarith only [hl,ht,ha]

set_option maxHeartbeats 850000 in
private theorem mean {P : ℕ} (hP : 0 < P) {A M E H₀ : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M)
    (f : Fin P → ℝ) (hh : P * H₀ ≤ A * ∑ i, f i)
    (hf : ∀ i, M * f i ≤ E) : M * H₀ ≤ A * E := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < P by positivity)
  calc
    _ = M * (P * H₀) := by ring
    _ ≤ M * (A * ∑ i, f i) := mul_le_mul_of_nonneg_left hh hM
    _ = A * ∑ i, M * f i := by rw [← Finset.mul_sum]; ring
    _ ≤ A * ∑ _i : Fin P, E :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hf i)) hA
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

set_option maxHeartbeats 850000 in
theorem prev (hk : 2^20 ≤ k) (hs : 1 ≤ s) (hs' : s ≤ (k^2+1)*k)
    (ht : 2*k^2*2^(t*k) ≤ 2^(k^4)) (hn : k^4 ≤ n) (he : n = v+u)
    (hv : n ≤ v*k) (hv' : v*k ≤ n+k) (ih : AtLevel k r u s (t+1) C) :
    AtLevel k r n (k+s) t (C+2*k^6) := by
  intro a l hl w hw
  let w' := MomentSquare.next w (T k (2^n) (k^4)) a l
  let D := mass w (k+s) (2^n) a l
  have hd : 0 ≤ D := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let f := fun c : Fin (2^v) => H w' s (2^u) (a+l*c.val) (l*↑(2^v:ℕ)) (t+1)
  have hz : (2:ℕ)^n = 2^v * 2^u := by rw [he,pow_add]
  have h1 : (↑(2^v:ℕ):ℝ) * H w (k+s) (2^n) a l t ≤
      2^(2+2*s+v*(2*s)) * ∑ c, f c := by
    have hh := MomentStep.step (by positivity) hz hs (pow_dvd_pow _ hn) ht a l hw
    rw [Nat.cast_pow (α:=ℝ) 2 v,Nat.cast_ofNat,← pow_mul,← pow_add] at hh
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact hh
  have h2 (c : Fin (2^v)) :
      2^(u*K k) * f c ≤ 2^((C+u*(2*s))+(n*k+fee k v)) * D := by
    have hp : l*↑(2^v:ℕ) ≠ 0 := mul_ne_zero hl (by positivity)
    have hw' (x) : 0 ≤ w' x := mul_nonneg (hw x) (sq_nonneg _)
    refine (ih _ _ hp _ hw').trans ?_
    have hf := mass_step (by omega : 1 ≤ k) (MarkBudget.distinct hk)
      (Nat.pow_le_pow_right (by decide) hv) hl hz c w s a
    rw [pow_add (2:ℝ) (C+u*(2*s)) _,mul_assoc]
    refine mul_le_mul_of_nonneg_left (hf.trans ?_) (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ hd
    rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul,pow_add]
    exact mul_le_mul_of_nonneg_left (price_le k v) (by positivity)
  have h3 := mean (by positivity) (by positivity) (by positivity) f h1 h2
  rw [← mul_assoc,← pow_add] at h3
  calc
    _ = 2^(v*K k) * (2^(u*K k) * H w (k+s) (2^n) a l t) := by
      rw [← mul_assoc,← pow_add,← add_mul,← he]
    _ ≤ _ := (mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ 2^(v*K k) by positivity)).trans (by
      rw [← mul_assoc,← pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
        (cost hk hs' he hv')) hd)

end BPSW.MomentInduction
end

/- Adapted from BPSW.MomentRound in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MomentRound

open BPSW.MomentGrid BPSW.DyadPhase
variable {k r n : ℕ}

set_option maxHeartbeats 850000 in
theorem phase_error (c : ℕ → ℝ) (hn : n ≤ 2^r) :
    |phase k c n - phase k (rounded k r c) n| ≤ (k:ℝ)*(1/(2:ℝ)^(2*k)) := by
  rw [phase,phase,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g:=fun _ => 1/(2:ℝ)^(2*k)) ?_).trans_eq ?_)
  · intro j _
    let M := size k r j
    have hm : 0 < (M:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    have h₁ : 0 ≤ c j - rounded k r c j := by
      rw [sub_nonneg,rounded]
      exact (div_le_iff₀ hm).mpr ((Int.floor_le _).trans_eq (mul_comm _ _))
    have h₂ : c j - rounded k r c j ≤ 1/(M:ℝ) := by
      rw [rounded,sub_le_iff_le_add,← add_div,le_div_iff₀ hm]
      linarith only [Int.lt_floor_add_one ((M:ℝ)*c j)]
    rw [← sub_mul,abs_mul,abs_of_nonneg h₁,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^j)]
    refine (mul_le_mul h₂ (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hn) j)
      (by positivity) (by positivity)).trans_eq ?_
    unfold M size
    push_cast
    field_simp
  rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]

set_option maxHeartbeats 850000 in
theorem large (c : ℕ → ℝ) (hk : 16*k ≤ 2^k)
    (h : (↑((2:ℕ)^r):ℝ)*(1/(2:ℝ)^k) < ‖total k (2^r) c‖) :
    (2:ℝ)^r / (2:ℝ)^(k+1) ≤ ‖value (node k r c)‖ := by
  have hp : (16:ℝ)*k ≤ (2:ℝ)^k := by exact_mod_cast hk
  have he : ‖total k (2^r) c - value (node k r c)‖ ≤ (2:ℝ)^r/(2:ℝ)^(k+1) := by
    rw [MomentGrid.eval,total,total,← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n hn =>
      (ArcLipschitz.phase _ _).trans (mul_le_mul_of_nonneg_left
        (phase_error c (Finset.mem_Ioc.mp hn).2) (by norm_num))).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero,Nat.cast_pow,Nat.cast_ofNat,
      two_mul,pow_add,pow_succ]
    field_simp
    linarith
  have hu := norm_add_le (total k (2^r) c - value (node k r c)) (value (node k r c))
  rw [sub_add_cancel] at hu
  rw [Nat.cast_pow,Nat.cast_ofNat,mul_one_div] at h
  have hh : (2:ℝ)^r / (2:ℝ)^k = 2*((2:ℝ)^r/(2:ℝ)^(k+1)) := by rw [pow_succ]; field_simp
  linarith only [hu,hh,h,he]

end BPSW.MomentRound
end

/- Adapted from BPSW.RareLimit in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.RareLimit

open Filter

set_option maxHeartbeats 850000 in
theorem eventual (C k : ℕ) :
    ∀ᶠ b : ℕ in atTop, (C*(Nat.log 2 b+1))^k ≤ b := by
  obtain ⟨l,hl⟩ := eventually_atTop.1 (SieveDyadic.dominates ((2*(C:ℝ))^k) k)
  filter_upwards [eventually_ge_atTop (2^(l+1))] with b hb
  let L := Nat.log 2 b
  have hp : l+1 ≤ L := Nat.le_log_of_pow_le (by decide : 1 < 2) hb
  have hn : (2*C)^k * L^k ≤ 2^L := by exact_mod_cast hl L (by omega)
  have h0 : 0 < b := (by positivity : 0 < (2:ℕ)^(l+1)).trans_le hb
  refine le_trans ?_ (hn.trans (Nat.pow_log_le_self _ h0.ne'))
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by change C*(L+1) ≤ _; nlinarith) k

set_option maxHeartbeats 850000 in
theorem size {b d D E A V : ℕ} (hd : 0 < d) (hb : (D*d)^20 ≤ b)
    (he : E^20 ≤ b^19) (ha : A ≤ 2^E) (hv : 2^(b/d) ≤ V) : A^D ≤ V := by
  have hh : (D*d*E)^20 ≤ b^20 := by
    rw [mul_pow]
    exact (Nat.mul_le_mul hb he).trans_eq (by ring)
  have hh' : D*d*E ≤ b := le_of_not_gt fun h =>
    (not_lt_of_ge hh) (Nat.pow_lt_pow_left h (by decide))
  have hi : E*D ≤ b/d :=
    (Nat.le_div_iff_mul_le hd).mpr ((by ring : E*D*d = D*d*E).trans_le hh')
  refine (Nat.pow_le_pow_left ha D).trans ?_
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by decide) hi).trans hv

end BPSW.RareLimit
end

