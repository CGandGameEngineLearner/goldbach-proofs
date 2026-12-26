import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band23
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Permutation
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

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


/- Upstream section RarePower. -/
section
open scoped BigOperators Classical

namespace FiveCycle.RarePower

open FiveCycle.SignalPhase

variable {A : Finset ℕ} {Y X J : ℕ}

set_option maxHeartbeats 850000 in
def address (f : Fin J → ↥A) := ∏ j, (f j).val
set_option maxHeartbeats 850000 in
noncomputable def wt (w : ℕ → ℂ) (f : Fin J → ↥A) := ∏ j, w (f j).val
set_option maxHeartbeats 850000 in
noncomputable def fiber (A : Finset ℕ) (J n : ℕ) :=
  Finset.univ.filter (fun f : Fin J → ↥A => address f = n)
set_option maxHeartbeats 850000 in
noncomputable def coef (A : Finset ℕ) (J : ℕ) (w : ℕ → ℂ) (n : ℕ) :=
  ∑ f ∈ fiber A J n, wt w f

set_option maxHeartbeats 850000 in
theorem phase (ha : ∀ a ∈ A, 0 < a) (hY : 0 < Y) (P : ℕ) (k : ℤ)
    (f : Fin J → ↥A) :
    (∏ j, rot P Y k (f j).val) = rot P (Y^J) k (address f) := by
  have he (E : Finset (Fin J)) :
      (∏ j ∈ E, rot P Y k (f j).val) = rot P (Y^E.card) k (∏ j ∈ E, (f j).val) := by
    induction E using Finset.induction_on with
    | empty => simp [rot,ArcNode.e]
    | @insert j E hj ih =>
      rw [Finset.prod_insert hj,Finset.card_insert_of_notMem hj,pow_succ',
        Finset.prod_insert hj,ih,SignalPhase.mul hY (by positivity) (ha _ (f j).property)
          (Finset.prod_pos fun i _ => ha _ (f i).property)]
  simpa only [Finset.card_univ,Fintype.card_fin,address] using he Finset.univ

set_option maxHeartbeats 850000 in
theorem maps (ha : ∀ a ∈ A, 0 < a ∧ a ≤ 2*Y) (hx : (2*Y)^J ≤ X)
    (f : Fin J → ↥A) (_ : f ∈ Finset.univ) : address f ∈ Finset.Icc 1 X := by
  refine Finset.mem_Icc.mpr ⟨Finset.prod_pos fun i _ => (ha _ (f i).property).1,?_⟩
  refine le_trans (Finset.prod_le_prod' (s := Finset.univ)
    (fun i _ => (ha _ (f i).property).2)) ?_
  simpa using hx

set_option maxHeartbeats 850000 in
theorem expand (ha : ∀ a ∈ A, 0 < a ∧ a ≤ 2*Y) (hY : 0 < Y) (hx : (2*Y)^J ≤ X)
    (w : ℕ → ℂ) (P : ℕ) (k : ℤ) :
    (∑ a ∈ A, w a * rot P Y k a)^J =
      ∑ n ∈ Finset.Icc 1 X, coef A J w n * rot P (Y^J) k n := by
  have hs : (∑ a : ↥A, w a.val * rot P Y k a.val) =
      ∑ a ∈ A, w a * rot P Y k a := Finset.sum_attach A (fun a => w a * rot P Y k a)
  have he := Fintype.prod_sum (fun (_ : Fin J) (a : ↥A) => w a.val * rot P Y k a.val)
  simp only [hs,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Finset.prod_mul_distrib,phase (fun a h => (ha a h).1) hY] at he
  rw [he]
  change (∑ f : Fin J → ↥A, wt w f * rot P (Y^J) k (address f)) = _
  rw [← Finset.sum_fiberwise_of_maps_to (maps ha hx)
    (fun f => wt w f * rot P (Y^J) k (address f))]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [coef,Finset.sum_mul]
  exact Finset.sum_congr rfl fun f hf => by rw [(Finset.mem_filter.mp hf).2]

end FiveCycle.RarePower
end

/- Upstream section RareFiber. -/
section
open scoped BigOperators Classical

namespace FiveCycle.RareFiber

open FiveCycle.RarePower

variable {A : Finset ℕ} {Y X J R : ℕ} {w : ℕ → ℂ}

set_option maxHeartbeats 850000 in
theorem mass (ha : A.card ≤ Y) (hY : 0 < Y) (hw : ∀ a ∈ A, ‖w a‖ = 1/(Y:ℝ)) (J : ℕ) :
    (∑ f : Fin J → ↥A, ‖wt w f‖^2) ≤ 1/(Y:ℝ)^J := by
  have he (f : Fin J → ↥A) : ‖wt w f‖ = 1/(Y:ℝ)^J := by
    unfold wt
    rw [norm_prod]
    simp only [hw _ (Subtype.property _),Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,div_pow,one_pow]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_coe,nsmul_eq_mul,Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr ha : (A.card:ℝ) ≤ Y) J)
    (sq_nonneg _)).trans_eq ?_
  field_simp

set_option maxHeartbeats 850000 in
theorem bound (ha : A.card ≤ Y) (hY : 0 < Y) (hw : ∀ a ∈ A, ‖w a‖ = 1/(Y:ℝ))
    (h : ∀ a ∈ A, 0 < a ∧ a ≤ 2*Y) (hx : (2*Y)^J ≤ X)
    (hc : ∀ n : ℕ, (fiber A J n).card ≤ R) :
    (∑ n ∈ Finset.Icc 1 X, ‖coef A J w n‖^2) ≤ (R:ℝ) * (1/(Y:ℝ)^J) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mass ha hY hw J) (Nat.cast_nonneg R))
  rw [← Finset.sum_fiberwise_of_maps_to (maps h hx) (fun f => ‖wt w f‖^2),
    Finset.mul_sum]
  exact Finset.sum_le_sum fun n _ => (ArcCauchy.single (fiber A J n) (wt w)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc n)) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end FiveCycle.RareFiber
end

/- Upstream section SignalLine. -/
section
open scoped BigOperators

namespace FiveCycle.SignalLine

set_option maxHeartbeats 850000 in
theorem weighted {θ : ℝ} (hθ : |θ| ≤ 1/2) (m : ℕ) :
    2*|θ| * ‖∑ k ∈ ArcGrid.freq m, ArcNode.e (θ*(k:ℝ))‖ ≤ 1 := by
  have hindex : (∑ k ∈ ArcGrid.freq m, ArcNode.e (θ*(k:ℝ))) =
      ∑ j ∈ Finset.range (2*m+1), ArcNode.e (θ*((j:ℝ)-(m:ℝ))) := by
    symm
    refine Finset.sum_bij (fun j _ => (j:ℤ)-(m:ℤ)) ?_ ?_ ?_ ?_
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i _ j _ hej
      omega
    · intro k hk
      obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hk
      have hn : 0 ≤ k+(m:ℤ) := by omega
      refine ⟨(k+(m:ℤ)).toNat, Finset.mem_range.mpr ?_, ?_⟩
      · omega
      · rw [Int.toNat_of_nonneg hn]
        omega
    · intro j _
      simp only [Int.cast_sub, Int.cast_natCast]
  have hphase (j : ℕ) :
      ArcNode.e (θ*((j:ℝ)-(m:ℝ))) =
        ArcNode.e (-(θ*(m:ℝ))) *
          Complex.exp (2*(Real.pi:ℂ)*Complex.I*(θ:ℂ)*(j:ℂ)) := by
    rw [show θ*((j:ℝ)-(m:ℝ)) = -(θ*(m:ℝ)) + θ*(j:ℝ) by ring, ArcSmooth.e_add]
    simp only [ArcNode.e, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]
  rw [hindex]
  simp_rw [hphase]
  rw [← Finset.mul_sum, norm_mul, ArcSmooth.norm_e, one_mul]
  exact ArcSin.weighted hθ (2*m+1)

end FiveCycle.SignalLine
end

/- Upstream section SignalSpacing. -/
section
open scoped BigOperators

namespace FiveCycle.SignalSpacing

set_option maxHeartbeats 850000 in
theorem angle {X n r : ℕ} {P : ℝ}
    (hn : n ∈ Finset.Icc 1 X) (hr : r ∈ Finset.Icc 1 X)
    (hP : 0 < P) (hPX : 2*Real.log X ≤ P) :
    |(Real.log n - Real.log r)/P| ≤ 1/2 := by
  obtain ⟨hn₁, hnX⟩ := Finset.mem_Icc.mp hn
  obtain ⟨hr₁, hrX⟩ := Finset.mem_Icc.mp hr
  have hn₁' : (1:ℝ) ≤ n := by exact_mod_cast hn₁
  have hr₁' : (1:ℝ) ≤ r := by exact_mod_cast hr₁
  have hn₀ := Real.log_nonneg hn₁'
  have hr₀ := Real.log_nonneg hr₁'
  have hnX' := Real.log_le_log (zero_lt_one.trans_le hn₁')
    (show (n:ℝ) ≤ X by exact_mod_cast hnX)
  have hrX' := Real.log_le_log (zero_lt_one.trans_le hr₁')
    (show (r:ℝ) ≤ X by exact_mod_cast hrX)
  rw [abs_div, abs_of_pos hP]
  apply (div_le_iff₀ hP).mpr
  exact abs_le.mpr ⟨by linarith only [hn₀, hrX', hPX], by linarith only [hr₀, hnX', hPX]⟩

set_option maxHeartbeats 850000 in
private theorem log_order {a b X : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbX : b ≤ X) :
    b-a ≤ X*(Real.log b-Real.log a) := by
  have hb := ha.trans_le hab
  have hlog := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at hlog
  have hd : 1-a/b ≤ Real.log b - Real.log a := by linarith only [hlog]
  calc
    b-a = b*(1-a/b) := by
      rw [mul_sub, mul_one, ← mul_div_assoc, mul_comm b a, mul_div_cancel_right₀ _ hb.ne']
    _ ≤ b*(Real.log b-Real.log a) := mul_le_mul_of_nonneg_left hd hb.le
    _ ≤ _ := mul_le_mul_of_nonneg_right hbX (sub_nonneg.mpr (Real.log_le_log ha hab))

set_option maxHeartbeats 850000 in
theorem spacing {X n r : ℕ} (hn : n ∈ Finset.Icc 1 X) (hr : r ∈ Finset.Icc 1 X) :
    |(n:ℝ)-(r:ℝ)| ≤ (X:ℝ)*|Real.log n - Real.log r| := by
  obtain ⟨hn₁, hnX⟩ := Finset.mem_Icc.mp hn
  obtain ⟨hr₁, hrX⟩ := Finset.mem_Icc.mp hr
  have hnp : (0:ℝ) < n := by exact_mod_cast (show 0 < n from hn₁)
  have hrp : (0:ℝ) < r := by exact_mod_cast (show 0 < r from hr₁)
  rcases le_total (n:ℝ) (r:ℝ) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hnp h)),
      neg_sub, neg_sub]
    exact log_order hnp h (by exact_mod_cast hrX)
  · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hrp h))]
    exact log_order hrp h (by exact_mod_cast hnX)

set_option maxHeartbeats 850000 in
theorem bound {X n r : ℕ} {P : ℝ}
    (hn : n ∈ Finset.Icc 1 X) (hr : r ∈ Finset.Icc 1 X) (hne : n ≠ r)
    (hP : 0 < P) (hPX : 2*Real.log X ≤ P) (m : ℕ) :
    ‖∑ k ∈ ArcGrid.freq m, ArcNode.e (((Real.log n - Real.log r)/P)*(k:ℝ))‖ ≤
      P*(X:ℝ)/(2*|(n:ℝ)-(r:ℝ)|) := by
  let d := Real.log (n:ℝ) - Real.log (r:ℝ)
  let F : ℝ := ‖∑ k ∈ ArcGrid.freq m, ArcNode.e ((d/P)*(k:ℝ))‖
  have hF : 0 ≤ F := norm_nonneg _
  have hw : 2*|d/P| * F ≤ 1 := SignalLine.weighted (angle hn hr hP hPX) m
  rw [abs_div, abs_of_pos hP] at hw
  have hW : 2*|d| * F ≤ P := by
    have hh : (2*|d| * F)/P ≤ 1 := calc
      _ = 2*(|d|/P)*F := by ring
      _ ≤ _ := hw
    simpa only [one_mul] using (div_le_iff₀ hP).mp hh
  have hnr : |(n:ℝ)-(r:ℝ)| > 0 := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne))
  change F ≤ P*(X:ℝ)/(2*|(n:ℝ)-(r:ℝ)|)
  apply (le_div_iff₀ (mul_pos (by norm_num) hnr)).mpr
  calc
    _ = (2*F)*|(n:ℝ)-(r:ℝ)| := by ring
    _ ≤ (2*F)*((X:ℝ)*|d|) := mul_le_mul_of_nonneg_left (spacing hn hr) (by positivity)
    _ = (2*|d| * F)*(X:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hW (Nat.cast_nonneg _)

end FiveCycle.SignalSpacing
end

/- Upstream section SignalMean. -/
section
open scoped BigOperators Classical

namespace FiveCycle.SignalMean

open FiveCycle.SignalPhase FiveCycle.ArcGrid FiveCycle.ArcNode FiveCycle.ArcSmooth
open scoped ComplexConjugate

variable {α : Type} {E : Finset α} {n : α → ℕ} {P X H : ℕ}

set_option maxHeartbeats 850000 in
noncomputable def mat (H P m : ℕ) (u v : ℕ) :=
  ∑ k ∈ freq m, rot P H k u * conj (rot P H k v)

set_option maxHeartbeats 850000 in
theorem kernel {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hH : 0 < H) (P m : ℕ) :
    mat H P m u v = ∑ k ∈ freq m, e (((Real.log u - Real.log v)/P)*(k:ℝ)) := by
  have he (t : ℝ) : conj (e t) = e (-t) := by
    unfold e
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_neg]
    ring
  unfold mat rot
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [he,← e_add,Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity)]
  congr 1
  ring

set_option maxHeartbeats 850000 in
theorem row (hH : 0 < H) (hp : 0 < P) (hPX : 2*Real.log X ≤ (P:ℝ))
    (h : ∀ i ∈ E, n i ∈ Finset.Icc 1 X) (hi : Set.InjOn n E) (m : ℕ)
    (i : α) (hi' : i ∈ E) :
    (∑ j ∈ E, ‖mat H P m (n i) (n j)‖) ≤ 2*(m:ℝ)+1 + (P:ℝ)*X*(1+Real.log X) := by
  have ha := SignalHarmonic.bound (Finset.image_subset_iff.mpr h) (Finset.mem_image_of_mem n hi')
  rw [Finset.sum_image hi] at ha
  have he (j : α) (hj : j ∈ E) :
      ‖mat H P m (n i) (n j)‖ ≤ (if j = i then 2*(m:ℝ)+1 else 0) +
        ((P:ℝ)*X/2) * (1 / |(n i:ℝ) - n j|) := by
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp (h i hi')
    obtain ⟨hl',hu'⟩ := Finset.mem_Icc.mp (h j hj)
    rw [kernel hl hl' hH]
    by_cases hji : j = i
    · subst j
      have hh : (freq m).card = 2*m+1 := by rw [freq,Int.card_Icc]; omega
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_e,Finset.sum_const,nsmul_eq_mul,hh,mul_one,sub_self,abs_zero,
        div_zero,mul_zero,add_zero]
      push_cast
      exact le_rfl
    rw [if_neg hji,zero_add]
    refine (SignalSpacing.bound (h _ hi') (h _ hj) (fun hn => hji (hi hj hi' hn.symm))
      (Nat.cast_pos.mpr hp) hPX m).trans_eq ?_
    ring
  refine (Finset.sum_le_sum he).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq' E i,if_pos hi',← Finset.mul_sum]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left ha (by positivity :
    0 ≤ (P:ℝ)*X/2)).trans_eq (by ring))

set_option maxHeartbeats 850000 in
theorem bound (hH : 0 < H) (hp : 0 < P) (hPX : 2*Real.log X ≤ (P:ℝ))
    (h : ∀ i ∈ E, n i ∈ Finset.Icc 1 X) (hi : Set.InjOn n E) (m : ℕ) (c : α → ℂ) :
    (∑ k ∈ freq m, ‖∑ i ∈ E, c i * rot P H k (n i)‖^2) ≤
      (2*(m:ℝ)+1 + (P:ℝ)*X*(1+Real.log X)) * ∑ i ∈ E, ‖c i‖^2 := by
  let F (i : α) (k : ℤ) := rot P H k (n i)
  have he (i j : α) : mat H P m (n i) (n j) = conj (mat H P m (n j) (n i)) := by
    simp only [mat,map_sum,map_mul,starRingEnd_self_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs,← Complex.norm_real,SignalMatrix.energy E (freq m) c F]
  exact SignalMatrix.schur E c (fun i j => mat H P m (n i) (n j))
    (fun i _ j _ => by rw [he i j,Complex.norm_conj]) (row hH hp hPX h hi m)

end FiveCycle.SignalMean
end

/- Upstream section SignalDegree. -/
section
namespace FiveCycle.SignalDegree

set_option maxHeartbeats 850000 in
theorem bound {b y X Y J P m : ℕ} (hb : 32 ≤ b) (hX : X = 2^b) (hY : Y = 2^y)
    (hJ : J = b/(y+1)) (hP : P = 100*(b+1)) (hm : m = P*X*b^288) :
    (2*Y)^J ≤ X ∧ X = Y^J*2^(J+b % (y+1)) ∧
      2*Real.log X ≤ (P:ℝ) ∧
      2*(m:ℝ)+1+(P:ℝ)*(X:ℝ)*(1+Real.log X) ≤ 4*(m:ℝ) := by
  have hdiv : (y+1)*J ≤ b := by
    rw [hJ, Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have hsplit : b = y*J + (J+b % (y+1)) := calc
    b = b % (y+1)+(y+1)*(b/(y+1)) := (Nat.mod_add_div b (y+1)).symm
    _ = _ := by rw [← hJ]; ring
  have hpow : (2*Y)^J ≤ X := calc
    _ = (2:ℕ)^((y+1)*J) := by rw [hY, ← pow_succ', ← pow_mul]
    _ ≤ _ := by rw [hX]; exact Nat.pow_le_pow_right (by decide) hdiv
  have heq : X = Y^J*2^(J+b % (y+1)) := calc
    _ = (2:ℕ)^b := hX
    _ = (2:ℕ)^(y*J+(J+b % (y+1))) := congrArg (fun z : ℕ => 2^z) hsplit
    _ = _ := by rw [hY, pow_add, pow_mul]
  have hb₀ : 0 < b := by omega
  have hX₀ : 0 < X := by rw [hX]; positivity
  have hP₀ : 0 < P := by rw [hP]; positivity
  have hm₀ : 0 < m := by rw [hm]; positivity
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm₀)
  have hPR : (P:ℝ) = 100*((b:ℝ)+1) := by exact_mod_cast hP
  have hmR : (m:ℝ) = (P:ℝ)*(X:ℝ)*(b:ℝ)^288 := by exact_mod_cast hm
  have hb₂ : (2:ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
  have hb₁ : (1:ℝ) ≤ b := (by norm_num : (1:ℝ) ≤ 2).trans hb₂
  have hlog2 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  norm_num at hlog2
  have hlog : Real.log X ≤ (b:ℝ) := calc
    _ = (b:ℝ)*Real.log 2 := by rw [hX, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    _ ≤ (b:ℝ)*1 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
    _ = _ := mul_one _
  refine ⟨hpow, heq, by linarith only [hlog, hPR, hb₁], ?_⟩
  have hscale : 1+Real.log X ≤ (b:ℝ)^288 := calc
    _ ≤ 1+(b:ℝ) := add_le_add le_rfl hlog
    _ ≤ 2*(b:ℝ) := by linarith only [hb₁]
    _ ≤ (b:ℝ)^2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hb₂ (Nat.cast_nonneg _)
    _ ≤ _ := pow_le_pow_right₀ hb₁ (by decide)
  have hcost : (P:ℝ)*(X:ℝ)*(1+Real.log X) ≤ m := by
    rw [hmR]
    exact mul_le_mul_of_nonneg_left hscale (by positivity)
  linarith only [hcost, hm₁]

end FiveCycle.SignalDegree
end

/- Upstream section RareMean. -/
section
open scoped BigOperators Classical

namespace FiveCycle.RareMean

open FiveCycle.RarePower FiveCycle.SignalPhase FiveCycle.ArcGrid
variable {A : Finset ℕ} {Y X J R b y P m : ℕ} {w : ℕ → ℂ}

set_option maxHeartbeats 850000 in
theorem bound (ha : A.card ≤ Y) (hw : ∀ a ∈ A, ‖w a‖ = 1/(Y:ℝ))
    (h : ∀ a ∈ A, 0 < a ∧ a ≤ 2*Y) (hc : ∀ n : ℕ, (fiber A J n).card ≤ R)
    (hb : 32 ≤ b) (hX : X = 2^b) (hY : Y = 2^y)
    (hJ : J = b/(y+1)) (hP : P = 100*(b+1)) (hm : m = P*X*b^288) :
    (∑ k ∈ freq m, ‖(∑ a ∈ A, w a * rot P Y k a)^J‖^2) ≤
      4*(P:ℝ)*(b:ℝ)^288*R*2^(J+b % (y+1)) := by
  obtain ⟨hx,he,hpx,hr⟩ := SignalDegree.bound hb hX hY hJ hP hm
  have hp : 0 < P := by omega
  have hy : 0 < Y := by rw [hY]; positivity
  simp only [RarePower.expand h hy hx w P]
  have hs := SignalMean.bound (H := Y^J) (E := Finset.Icc 1 X)
    (n := fun n => n) (by positivity) hp hpx (fun _ hn => hn)
    (fun _ _ _ _ h => h) m (coef A J w)
  refine hs.trans ((mul_le_mul hr (RareFiber.bound ha hy hw h hx hc)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq ?_)
  rw [hm,he]
  push_cast
  field_simp

end FiveCycle.RareMean
end

/- Upstream section SignalMultiplicity. -/
section
open scoped BigOperators

namespace FiveCycle.SignalMultiplicity

set_option maxHeartbeats 650000 in
theorem bound {ι : Type*} [Fintype ι] {E : Finset (ι → ℕ)} {n : ℕ}
    (h : ∀ f ∈ E, (∀ i, (f i).Prime) ∧ (∏ i, f i) = n) :
    E.card ≤ (Fintype.card ι).factorial := by
  classical
  rcases E.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · simp
  let e := (Fintype.equivFin ι).symm
  let labels (f : ι → ℕ) := List.ofFn (fun j => f (e j))
  have hperm (f : ι → ℕ) (hf : f ∈ E) : (labels f).Perm n.primeFactorsList := by
    refine Nat.primeFactorsList_unique ?_ ?_
    · calc
        (labels f).prod = ∏ j, f (e j) := List.prod_ofFn
        _ = ∏ i, f i := e.prod_comp f
        _ = n := (h f hf).2
    · intro p hp
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
      exact (h f hf).1 (e j)
  have hinj : Function.Injective labels := by
    intro f g he
    have hg : (fun j => f (e j)) = fun j => g (e j) :=
      List.ofFn_injective he
    funext i
    obtain ⟨j, rfl⟩ := e.surjective i
    exact congrFun hg j
  calc
    _ ≤ (labels f₀).permutations.toFinset.card := by
      apply Finset.card_le_card_of_injOn labels _ hinj.injOn
      intro f hf
      exact List.mem_toFinset.mpr (List.mem_permutations.mpr ((hperm f hf).trans (hperm f₀ hf₀).symm))
    _ ≤ (labels f₀).permutations.length := List.toFinset_card_le _
    _ = _ := by simp only [List.length_permutations, labels, List.length_ofFn]

end FiveCycle.SignalMultiplicity
end

/- Upstream section SignalTuples. -/
section
open scoped BigOperators

namespace FiveCycle.SignalTuples

set_option maxHeartbeats 850000 in
theorem bound {A I : Finset ℕ} {P : ℕ → Finset ℕ} {y J n K : ℕ}
    (hA : A ⊆ PairTags.tags I P y) (hI : I.card = K)
    (hp : ∀ i ∈ I, ∀ p ∈ P i, p.Prime) :
    ((Finset.univ : Finset (Fin J → ↥A)).filter (fun f => ∏ i, (f i).val = n)).card ≤
      (K*J).factorial := by
  classical
  have hex (a : ↥A) : ∃ t : TagChoice.Tags I P, TagChoice.product t = a.val := by
    obtain ⟨t, _, he⟩ := Finset.mem_image.mp (hA a.property)
    exact ⟨t, he⟩
  choose labels hlabels using hex
  let encode (f : Fin J → ↥A) (i : Fin J × ↥I) : ℕ := (labels (f i.1) i.2).val
  have hrow (f : Fin J → ↥A) (i : Fin J) : (∏ j : ↥I, encode f (i,j)) = (f i).val :=
    hlabels (f i)
  have hprod (f : Fin J → ↥A) : (∏ i : Fin J × ↥I, encode f i) = ∏ i, (f i).val := by
    rw [Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun i _ => hrow f i
  have hinj : Function.Injective encode := by
    intro f g he
    funext i
    apply Subtype.ext
    rw [← hrow f i, ← hrow g i, he]
  let E := (Finset.univ : Finset (Fin J → ↥A)).filter (fun f => ∏ i, (f i).val = n)
  have hcount : (E.image encode).card ≤ (Fintype.card (Fin J × ↥I)).factorial := by
    apply SignalMultiplicity.bound (n := n)
    intro w hw
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hw
    refine ⟨?_, (hprod f).trans (Finset.mem_filter.mp hf).2⟩
    intro i
    exact hp i.2 i.2.property _ (labels (f i.1) i.2).property
  change E.card ≤ _
  rw [Finset.card_image_of_injective E hinj] at hcount
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, hI, Nat.mul_comm J K] using hcount

end FiveCycle.SignalTuples
end

/- Upstream section ArcTwoCosts. -/
section
namespace FiveCycle.ArcTwoCosts

set_option maxHeartbeats 850000 in
set_option maxRecDepth 8192 in
theorem bound {q b P : ℕ} (hb : 32 ≤ b) (hq : q ≤ b^64) :
    (q:ℝ)^2 * ((1/(b:ℝ)^352)^2 * ((P:ℝ)*6000*(b:ℝ)^300) +
      (q:ℝ)^2 * ((1/(b:ℝ)^240)^2 * ((P:ℝ)*(b:ℝ)^6))) ≤
      (P:ℝ)/(560*(b:ℝ)^202) := by
  let B : ℝ := b
  have hb32 : 32 ≤ B := by dsimp [B]; exact_mod_cast hb
  have hb1 : 1 ≤ B := (by norm_num : (1:ℝ) ≤ 32).trans hb32
  have hB : 0 < B := zero_lt_one.trans_le hb1
  have hq' : (q:ℝ) ≤ B^64 := by dsimp [B]; exact_mod_cast hq
  have hq2 := pow_le_pow_left₀ (Nat.cast_nonneg q) hq' 2
  have h5 : 560*6001 ≤ B^5 := calc
    _ ≤ (32:ℝ)^5 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) hb32 5
  have hsmall : 6000/B^74 + 1/B^16 ≤ (1:ℝ)/560 := calc
    _ ≤ 6000/B^5 + 1/B^5 := add_le_add
      (div_le_div_of_nonneg_left (by norm_num) (pow_pos hB _)
        (pow_le_pow_right₀ hb1 (by decide)))
      (div_le_div_of_nonneg_left (by norm_num) (pow_pos hB _)
        (pow_le_pow_right₀ hb1 (by decide)))
    _ = 6001/B^5 := by rw [← add_div]; norm_num
    _ ≤ _ := by
      apply (div_le_div_iff₀ (pow_pos hB _) (by norm_num)).mpr
      simpa only [one_mul, mul_comm (6001:ℝ) 560] using h5
  change
    (q:ℝ)^2 * ((1/B^352)^2 * ((P:ℝ)*6000*B^300) +
      (q:ℝ)^2 * ((1/B^240)^2 * ((P:ℝ)*B^6))) ≤ (P:ℝ)/(560*B^202)
  calc
    _ ≤ (B^64)^2 * ((1/B^352)^2 * ((P:ℝ)*6000*B^300) +
        (B^64)^2 * ((1/B^240)^2 * ((P:ℝ)*B^6))) :=
      mul_le_mul hq2 (add_le_add le_rfl (mul_le_mul_of_nonneg_right hq2 (by positivity)))
        (by positivity) (by positivity)
    _ = ((P:ℝ)/B^202) * (6000/B^74 + 1/B^16) := by
      simp only [div_pow, one_pow, ← pow_mul]
      field_simp [hB.ne']
      ring
    _ ≤ ((P:ℝ)/B^202) * (1/560) := mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = _ := by field_simp [hB.ne']

end FiveCycle.ArcTwoCosts
end

/- Upstream section SignalBound. -/
section
open scoped BigOperators Classical

namespace FiveCycle.SignalBound

variable {α : Type} {K : Finset ℤ}

set_option maxHeartbeats 850000 in
theorem weighted (K : Finset ℤ) (c f : ℤ → ℂ) {A C : ℝ}
    (hc : ∀ k ∈ K, ‖c k‖ ≤ A) (hf : ∑ k ∈ K, ‖f k‖^2 ≤ C) :
    (∑ k ∈ K, ‖c k * f k‖^2) ≤ A^2 * C := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hf (sq_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc k hk) _) (sq_nonneg _)

set_option maxHeartbeats 850000 in
noncomputable def rare (b : ℕ) (K : Finset ℤ) (C : ℤ → ℂ) :=
  K.filter fun k => 1/(b:ℝ)^352 < ‖C k‖

set_option maxHeartbeats 850000 in
set_option maxRecDepth 20000 in
theorem combine {b q P : ℕ} [NeZero q] (hb : 32 ≤ b) (hq : q ≤ b^64)
    (C F L : ZMod q → ℤ → ℂ) (R : ZMod q → ZMod q → ℤ → ℂ)
    (hc : ∀ z, ∀ k ∈ K, ‖C z k‖ ≤ 1)
    (hf : ∀ z, (∑ k ∈ K, ‖F z k‖^2) ≤ (P:ℝ)*6000*(b:ℝ)^300)
    (he : ∀ z k, F z k = ∑ x, L x k * R z x k)
    (hl : ∀ z x, ∀ k ∈ rare b K (C z), ‖L x k‖ ≤ 1/(b:ℝ)^240)
    (hr : ∀ z x, (∑ k ∈ rare b K (C z), ‖R z x k‖^2) ≤ (P:ℝ)*(b:ℝ)^6) :
    (∑ k ∈ K, ‖∑ z, C z k * F z k‖^2) ≤ (P:ℝ)/(560*(b:ℝ)^202) := by
  refine le_trans ?_ (ArcTwoCosts.bound (P := P) hb hq)
  have hcq : (q:ℝ)^2 = ((Finset.univ : Finset (ZMod q)).card:ℝ)^2 := by simp [ZMod.card]
  rw [hcq]
  refine ArcCauchy.bound Finset.univ K (fun z k => C z k * F z k) ?_
  intro z _
  let E := rare b K (C z)
  have hsub : E ⊆ K := Finset.filter_subset _ _
  rw [← Finset.sum_sdiff hsub]
  refine add_le_add (weighted _ _ _ ?_ ?_) ?_
  · intro k hk
    obtain ⟨hk', hn⟩ := Finset.mem_sdiff.mp hk
    exact le_of_not_gt fun h => hn (Finset.mem_filter.mpr ⟨hk',h⟩)
  · exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun _ _ _ => sq_nonneg _)).trans (hf z)
  · have hb' := ArcCauchy.bound Finset.univ E (fun x k => L x k * R z x k)
      (fun x _ => weighted E _ _ (hl z x) (hr z x))
    simp only [← he] at hb'
    have hw := weighted E (C z) (F z) (fun k hk => hc z k (hsub hk)) hb'
    simpa only [one_pow,one_mul] using hw

end FiveCycle.SignalBound
end

/- Upstream section RareCount. -/
section
open scoped BigOperators Classical

namespace FiveCycle.RareCount

open FiveCycle.RarePower FiveCycle.SignalPhase FiveCycle.ArcGrid FiveCycle.SignalBound
variable {A I : Finset ℕ} {Y X J R b y P m K : ℕ} {w : ℕ → ℂ}

set_option maxHeartbeats 850000 in
set_option maxRecDepth 20000 in
theorem markov (E : Finset ℤ) (f : ℤ → ℂ) (hb : 0 < b) (J : ℕ) :
    ((rare b E f).card:ℝ) ≤ (∑ k ∈ E, ‖(f k)^J‖^2) * (b:ℝ)^(704*J) := by
  let F := rare b E f
  have he (k : ℤ) (hk : k ∈ F) : 1 ≤ ‖f k ^ J‖^2 * (b:ℝ)^(704*J) := by
    have hh : 1/(b:ℝ)^352 < ‖f k‖ := (Finset.mem_filter.mp hk).2
    have ht := (div_lt_iff₀ (by positivity)).mp hh
    refine (one_le_pow₀ ht.le (n := J*2)).trans_eq ?_
    rw [mul_pow,norm_pow,← pow_mul,← pow_mul]
    ring
  have hs : F ⊆ E := Finset.filter_subset _ _
  rw [Finset.sum_mul]
  have hw := (Finset.sum_le_sum he).trans (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => by positivity))
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using hw

set_option maxHeartbeats 850000 in
theorem bound {G q : ℕ} [NeZero G] [NeZero q] {U : ℕ → Finset ℕ}
    (hA : A ⊆ PairTags.tags I U y) (hI : I.card = K) (hp : ∀ i ∈ I, ∀ p ∈ U i, p.Prime)
    (ha : ∀ a ∈ A, Y ≤ a ∧ a < 2*Y)
    (hb : 32 ≤ b) (hX : X = 2^b) (hY : Y = 2^y)
    (hJ : J = b/(y+1)) (hP : P = 100*(b+1)) (hm : m = P*X*b^288)
    (r : ℤ) (z : ZMod q) :
    (rare b (freq m) (short G r P Y A z)).card ≤
      4*P*b^(288+704*J)*(K*J).factorial*2^(J+b % (y+1)) := by
  let F := A.filter fun a : ℕ => (a:ZMod q) = z
  have hf : F ⊆ A := Finset.filter_subset _ _
  have sub : A ⊆ Finset.Ico Y (2*Y) := fun a hx => Finset.mem_Ico.mpr (ha a hx)
  have he := Finset.card_le_card (hf.trans sub)
  rw [Nat.card_Ico] at he
  have hy : 0 < Y := by rw [hY]; positivity
  let u := fun a => peak G r a / (Y:ℂ)
  have hu (a : ℕ) (_ : a ∈ F) : ‖u a‖ = 1/(Y:ℝ) := by
    unfold u
    rw [norm_div,peak,ArcOrtho.norm_char,Complex.norm_natCast]
  have hc : ∀ n : ℕ, (fiber F J n).card ≤ (K*J).factorial :=
    fun n => SignalTuples.bound (n := n) (J := J) (hf.trans hA) hI hp
  have hh := RareMean.bound (by omega : F.card ≤ Y) hu
    (fun a h => ⟨hy.trans_le (ha _ (hf h)).1,(ha _ (hf h)).2.le⟩) hc hb hX hY hJ hP hm
  have hs (k : ℤ) : (∑ a ∈ F, u a * rot P Y k a) = short G r P Y A z k := by
    simp only [short,u,F,div_mul_eq_mul_div,Finset.sum_div]
  simp only [hs] at hh
  have ht := (markov (freq m) (short G r P Y A z) (by omega : 0 < b) J).trans
    (mul_le_mul_of_nonneg_right hh (by positivity))
  apply Nat.cast_le (α := ℝ) |>.mp
  refine ht.trans_eq ?_
  push_cast
  rw [pow_add (b:ℝ)]
  ring

end FiveCycle.RareCount
end

/- Upstream section RareExponent. -/
section
namespace FiveCycle.RareExponent

set_option maxHeartbeats 850000 in
def E (b y K : ℕ) : ℕ :=
  let lam := Nat.log 2 b+1
  let kap := Nat.log 2 K+1
  let J := b/(y+1)
  9+289*lam+(704*lam+K*(lam+kap)+1)*J+b % (y+1)

set_option maxHeartbeats 850000 in
theorem bound {b y K J P : ℕ} (hJ : J = b/(y+1)) (hP : P = 100*(b+1)) :
    4*P*b^(288+704*J)*(K*J).factorial*2^(J+b % (y+1)) ≤ 2^E b y K := by
  let lam := Nat.log 2 b+1
  let kap := Nat.log 2 K+1
  have hb : b < (2:ℕ)^lam := Nat.lt_pow_succ_log_self (by decide) b
  have hK : K < (2:ℕ)^kap := Nat.lt_pow_succ_log_self (by decide) K
  have hJb : J ≤ b := by rw [hJ]; exact Nat.div_le_self _ _
  have hP' : 4*P ≤ (2:ℕ)^(9+lam) := calc
    _ = 400*(b+1) := by rw [hP]; ring
    _ ≤ (2:ℕ)^9 * (2:ℕ)^lam := Nat.mul_le_mul (by decide) hb
    _ = _ := (pow_add _ _ _).symm
  have hKJ : K*J ≤ (2:ℕ)^(lam+kap) := calc
    _ ≤ (2:ℕ)^kap * (2:ℕ)^lam := Nat.mul_le_mul hK.le (hJb.trans hb.le)
    _ = _ := by rw [← pow_add, Nat.add_comm kap lam]
  have hfac : (K*J).factorial ≤ (2:ℕ)^(K*(lam+kap)*J) := calc
    _ ≤ (K*J)^(K*J) := Nat.factorial_le_pow _
    _ ≤ ((2:ℕ)^(lam+kap))^(K*J) := Nat.pow_le_pow_left hKJ _
    _ = (2:ℕ)^((lam+kap)*(K*J)) := (pow_mul _ _ _).symm
    _ = _ := by congr 1; ring
  calc
    _ ≤ (2:ℕ)^(9+lam)*((2:ℕ)^lam)^(288+704*J)*(2:ℕ)^(K*(lam+kap)*J)*2^(J+b % (y+1)) :=
      Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.mul_le_mul hP' (Nat.pow_le_pow_left hb.le _)) hfac)
    _ = _ := by
      unfold E
      rw [← hJ]
      change _ = (2:ℕ)^(9+289*lam+(704*lam+K*(lam+kap)+1)*J+b % (y+1))
      simp only [← pow_mul, ← pow_add]
      congr 1
      ring

end FiveCycle.RareExponent
end

/- Upstream section MarkInterval. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.MasterCrt FiveCycle.ShortCount

namespace FiveCycle.MarkInterval

open FiveCycle.SlotPrice FiveCycle.MassClass FiveCycle.ShiftTriangle FiveCycle.MarkAvoid
open FiveCycle.MarkLoss FiveCycle.MarkModel FiveCycle.PrimeMask

variable {I S : Finset ℕ} {P : ℕ → Finset ℕ} {w z B L v : ℕ} {h : ℝ}

set_option maxHeartbeats 850000 in
noncomputable def fee (h : ℝ) (w z L : ℕ) (I : Finset ℕ) (P : ℕ → Finset ℕ) (S : Finset ℕ) :=
  2 * (h * V z + 1) * (∑ i ∈ I, E (P i)) +
    I.card * (h * (z:ℝ)^880 + C w * (w:ℝ)^880) / L +
    2 * (h+C w) * (∑ p ∈ S, (1:ℝ)/(p:ℝ)^2)

set_option maxHeartbeats 850000 in
theorem bound (hw : 1 < w) (hz : w ≤ z) (hl : z ≤ L) (hl' : w^2 ≤ L)
    (hb : L ≤ B) (hh : Real.log B ≤ h) (hs : S ⊆ mask 1 w)
    (hp : ∀ p ∈ S, 5 ≤ p) (hi : ∀ i ∈ I, P i ⊆ S)
    (hv : ∀ p ∈ S, ¬p ∣ v) (hv' : 0 < v) :
    (∑ u ∈ Finset.Ioc z B, |delta w (C w) u| * (1-Z I P (u*v-1))) ≤
      fee h w z L I P S * B := by
  have ht : ∀ i ∈ I, Primes (P i) := fun i h p h' => (PrimeMask.mem.mp (hs (hi i h h'))).1
  let D (u : ℕ) := |delta w (C w) u|
  let F (i u : ℕ) := if miss (P i) u v then D u else 0
  let G (p u : ℕ) := if u*v ≡ 1 [MOD p^2] then D u else 0
  have hu (u : ℕ) (hu : u ∈ Finset.Ioc z B) :
      D u * (1-Z I P (u*v-1)) ≤ (∑ i ∈ I, F i u) + (∑ p ∈ S, G p u) := by
    have hu' := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hu).1
    refine (mul_le_mul_of_nonneg_left (loss ht hi (Nat.mul_pos hu' hv')) (abs_nonneg _)).trans_eq ?_
    simp only [mul_add,Finset.mul_sum,mul_ite,mul_one,mul_zero,D,F,G]
  refine (Finset.sum_le_sum hu).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_comm,Finset.sum_comm (s := Finset.Ioc z B)]
  unfold fee
  rw [add_mul]
  refine add_le_add ?_ ?_
  · have hm (i : ℕ) (h' : i ∈ I) := MarkMissing.bound hw hz (hl.trans hb) hh
      ((hi i h').trans hs) (fun p h'' => hp p (hi i h' h'')) (fun p h'' => hv p (hi i h' h''))
    refine (Finset.sum_le_sum hm).trans ?_
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
      Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul]
    have hc : 0 ≤ C w := div_nonneg zero_le_one (SlotEuler.upper hw).1.le
    have hh' := (Real.log_nonneg (by exact_mod_cast (show 1 ≤ B by omega))).trans hh
    have hl0 : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    have hq := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb : (L:ℝ) ≤ B)
      (by positivity : 0 ≤ I.card * (h * (z:ℝ)^880 + C w * (w:ℝ)^880) / L)
    rw [div_mul_cancel₀ _ hl0.ne'] at hq
    linarith only [hq]
  · have hm (p : ℕ) (h' : p ∈ S) := MarkCostOne.square hw (hl.trans hb) hh
      (PrimeMask.mem.mp (hs h')).1 (hv p h')
      ((Nat.pow_le_pow_left (PrimeMask.mem.mp (hs h')).2.1 2).trans (hl'.trans hb))
    refine (Finset.sum_le_sum hm).trans_eq ?_
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by ring

end FiveCycle.MarkInterval
end

/- Upstream section MarkRow. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.MasterCrt FiveCycle.ShortCount

namespace FiveCycle.MarkRow

open FiveCycle.SlotPrice FiveCycle.ShiftTriangle FiveCycle.MarkLoss FiveCycle.MarkInterval FiveCycle.PrimeMask
open FiveCycle.FreezeBound FiveCycle.FreezeFixed FiveCycle.SlotReplace

variable {I S : Finset ℕ} {P : ℕ → Finset ℕ} {w z N L v p R n : ℕ} {e A η : ℝ}
variable {D G : Weight}

set_option maxHeartbeats 850000 in
theorem bound (hN : 2 ≤ N) (hR : 0 < R) (hw : 1 < w) (hz : w ≤ z)
    (hl : z ≤ L) (hl' : w^2 ≤ L) (hs : S ⊆ mask 1 w)
    (hp : ∀ q ∈ S, 5 ≤ q) (hi : ∀ i ∈ I, P i ⊆ S)
    (hf : fee (H N) w z L I P S ≤ η) (he : 0 ≤ η)
    (ha : 0 ≤ A) (hg : ∀ i ∈ Finset.Ioc N (2*N), |G i| ≤ A)
    (hd : ∀ u, |D u| ≤ |delta w (C w) u|) (hL : ∀ u, 1 ≤ u → u ≤ L → D u = 0)
    (hv : v ∈ Finset.Icc 1 (2*N)) :
    (∑ u ∈ Finset.Icc 1 (2*N/v),
      if N < u*v then (|G (u*v)| * (1-Z I P (u*v-1))) * |D u| * |beta N p R w n e v|
      else 0) ≤ A*η*(↑(2*N:ℕ):ℝ)*(major N R w n e v / v) := by
  have hv' := (Finset.mem_Icc.mp hv).1
  have hm := MarginBeta.point hN hR hv p w n e
  have hm' := (abs_nonneg _).trans hm
  have ht : ∀ i ∈ I, Primes (P i) := fun i h q h' => (PrimeMask.mem.mp (hs (hi i h h'))).1
  by_cases hvp : ∀ q ∈ S, ¬q ∣ v
  swap
  · push Not at hvp
    obtain ⟨q,hq,hqv⟩ := hvp
    obtain ⟨hq',hqw,_⟩ := PrimeMask.mem.mp (hs hq)
    have hx : ¬ Disjoint (MassRough.small w) v.primeFactors :=
      Finset.not_disjoint_iff.mpr ⟨q,Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hq'.pos,hqw⟩,hq'⟩,Nat.mem_primeFactors.mpr ⟨hq',hqv,by omega⟩⟩
    simp only [FreezeSupport.beta hv' hx,abs_zero,mul_zero,ite_self,Finset.sum_const_zero]
    positivity
  let B := 2*N/v
  by_cases hb : L ≤ B
  swap
  · rw [Finset.sum_eq_zero (fun u hu => by
      obtain ⟨hu',hu''⟩ := Finset.mem_Icc.mp hu
      simp [hL u hu' (hu''.trans (le_of_not_ge hb))])]
    positivity
  have hb' : B ≤ 2*N := Nat.div_le_self _ _
  have hb0 : 0 < B := by omega
  have hh : Real.log B ≤ H N := Real.log_le_log (by positivity) (Nat.cast_le.mpr hb')
  have hq : (B:ℝ) ≤ (↑(2*N:ℕ):ℝ)/v :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self (2*N) v)
  have hc := (MarkInterval.bound hw hz hl hl' hb hh hs hp hi hvp hv').trans
    (mul_le_mul hf hq (by positivity) he)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hc
    (show 0 ≤ A * major N R w n e v by positivity)).trans_eq (by ring))
  rw [Finset.mul_sum]
  have hsub : Finset.Ioc z B ⊆ Finset.Icc 1 B := by
    intro u hu
    exact Finset.mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hu).1,
      (Finset.mem_Ioc.mp hu).2⟩
  refine le_trans (le_of_eq (Finset.sum_subset hsub ?_).symm) (Finset.sum_le_sum ?_)
  · intro u hu h
    obtain ⟨hu',hu''⟩ := Finset.mem_Icc.mp hu
    have huL : u ≤ L := (le_of_not_gt fun h' => h (Finset.mem_Ioc.mpr ⟨h',hu''⟩) : u ≤ z).trans hl
    simp [hL u hu' huL]
  intro u hu
  have h0 := sub_nonneg.mpr (factor (z := u*v-1) ht).2
  split
  · next hx =>
    have hG := hg _ (Finset.mem_Ioc.mpr ⟨hx,(Nat.le_div_iff_mul_le hv').mp (Finset.mem_Ioc.mp hu).2⟩)
    refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hG h0) (hd u)
      (abs_nonneg _) (by positivity)) hm (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  · positivity

end FiveCycle.MarkRow
end

/- Upstream section MarkTriangle. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.MasterCrt FiveCycle.ShortCount

namespace FiveCycle.MarkTriangle

open FiveCycle.SlotPrice FiveCycle.ShiftTriangle FiveCycle.MarkLoss FiveCycle.MarkInterval FiveCycle.PrimeMask
open FiveCycle.FreezeBound FiveCycle.FreezeFixed FiveCycle.SlotReplace

variable {I S : Finset ℕ} {P : ℕ → Finset ℕ} {w z N L v p R n : ℕ} {e A η : ℝ}
variable {D G : Weight}

set_option maxHeartbeats 850000 in
theorem bound (hN : 2 ≤ N) (hR : 0 < R) (hw : 1 < w) (hz : w ≤ z)
    (hl : z ≤ L) (hl' : w^2 ≤ L) (hs : S ⊆ mask 1 w)
    (hp : ∀ q ∈ S, 5 ≤ q) (hi : ∀ i ∈ I, P i ⊆ S)
    (hf : fee (H N) w z L I P S ≤ η) (he : 0 ≤ η)
    (ha : 0 ≤ A) (hg : ∀ i ∈ Finset.Ioc N (2*N), |G i| ≤ A)
    (hd : ∀ u, |D u| ≤ |delta w (C w) u|) (hL : ∀ u, 1 ≤ u → u ≤ L → D u = 0)
    (hh : 6*(n:ℝ) ≤ H N) :
    tri N (fun i => |G i| * (1-Z I P (i-1))) (fun u => |D u|)
      (fun _ v => |beta N p R w n e v|) ≤ 2*A*η*budget n R e := by
  let F (u v : ℕ) := if N < u*v then
    (|G (u*v)| * (1-Z I P (u*v-1))) * |D u| * |beta N p R w n e v| else 0
  have hr := Finset.sum_le_sum (s := Finset.Icc 1 (2*N)) (fun v hv =>
    MarkRow.bound (p := p) (e := e) (n := n) hN hR hw hz hl hl' hs hp hi hf he ha hg hd hL hv)
  rw [← Finset.mul_sum] at hr
  rw [tri, TerminalRows.flip (2*N) F]
  have hn : 0 < N := by omega
  refine (mul_le_mul_of_nonneg_left (hr.trans
    (mul_le_mul_of_nonneg_left (mass w R e hN hh) (by positivity)))
    (by positivity : 0 ≤ 1/(N:ℝ))).trans_eq ?_
  push_cast
  field_simp

end FiveCycle.MarkTriangle
end

/- Upstream section MarkDominate. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.SlotReplace FiveCycle.ShiftTriangle

namespace FiveCycle.MarkDominate

open FiveCycle.StairGrid FiveCycle.StairError FiveCycle.StairTriangle FiveCycle.StairPartition FiveCycle.MarginCut

variable {N H Q b k q : ℕ} {F G M : ℕ → ℕ → ℝ}

set_option maxHeartbeats 850000 in
theorem band (hH : 0 < H) (hd : Q ∣ H) (hm : ∀ u v, |F u v - G u v| ≤ M u v) :
    |rectangles N H Q F - rectangles N H Q G| ≤ ∑ u ∈ Finset.Ioc H (2*H), full N M u := by
  rw [rectangles,rectangles,bands hd,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [← Finset.sum_sub_distrib]
  obtain ⟨hl,_,_,_⟩ := limits hH hd (Finset.mem_range.mp hj)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u hu => ?_)
  obtain ⟨hu',hu''⟩ := Finset.mem_Ioc.mp hu
  rw [piece,piece,full,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun v _ => hm u v).trans ?_)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc
    (Nat.div_le_div_left hu'.le (hH.trans_le hl)) (Nat.div_le_div_left hu'' ((hH.trans_le hl).trans hu')))
      (fun v _ _ => (abs_nonneg _).trans (hm u v))

set_option maxHeartbeats 850000 in
theorem bound {A D B : Weight} (hN : N = 2^(b-1)) (hk : 2*k+2 ≤ b/2) (hq : q ≤ k)
    (hm : ∀ u v, |F u v - G u v| ≤ term A D B u v) :
    |stair N b k (2^q) F - stair N b k (2^q) G| ≤
      tri N A (fun u => if u ∈ lost b k then 0 else D u) (fun _ => B) := by
  rw [stair,stair,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/(N:ℝ)),
    expand A D B hN hk,← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i hi => ?_)) (by positivity)
  have he := (StairBand.bounds hk hi).2.1
  have hqi := hq.trans ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he)
  rw [pow_succ']
  exact band (by positivity) (pow_dvd_pow 2 hqi) hm

end FiveCycle.MarkDominate
end

/- Upstream section MarkStair. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.MasterCrt FiveCycle.ShortCount

namespace FiveCycle.MarkStair

open FiveCycle.StairTriangle FiveCycle.MarginCut

open FiveCycle.SlotPrice FiveCycle.ShiftTriangle FiveCycle.MarkLoss FiveCycle.MarkInterval FiveCycle.PrimeMask
open FiveCycle.FreezeBound FiveCycle.FreezeFixed FiveCycle.SlotReplace

variable {I S : Finset ℕ} {P : ℕ → Finset ℕ} {w z N b k q p R n : ℕ} {e A η : ℝ}
variable {G : Weight}

set_option maxHeartbeats 850000 in
theorem bound (hn : N = 2^(b-1)) (hk : 2*k+2 ≤ b/2) (hq : q ≤ k) (hN : 2 ≤ N) (hR : 0 < R) (hw : 1 < w) (hz : w ≤ z)
    (hl : z ≤ 2^k) (hl' : w^2 ≤ 2^k) (hs : S ⊆ mask 1 w)
    (hp : ∀ q ∈ S, 5 ≤ q) (hi : ∀ i ∈ I, P i ⊆ S)
    (hf : MarkInterval.fee (H N) w z (2^k) I P S ≤ η) (he : 0 ≤ η)
    (ha : 0 ≤ A) (hg : ∀ i ∈ Finset.Ioc N (2*N), |G i| ≤ A)
    (hh : 6*(n:ℝ) ≤ H N) :
    let D' := delta w (C w)
    let β := beta N p R w n e
    |stair N b k (2^q) (term G D' β) -
      stair N b k (2^q) (term (fun i => G i * Z I P (i-1)) D' β)| ≤ 2*A*η*budget n R e := by
  let D' := delta w (C w)
  let β := beta N p R w n e
  let D₀ (u : ℕ) := if u ∈ lost b k then 0 else D' u
  have hd (u : ℕ) : |D₀ u| ≤ |D' u| := by
    unfold D₀
    split
    · rw [abs_zero]; exact abs_nonneg _
    · exact le_rfl
  have hL (u : ℕ) (hu : 1 ≤ u) (hu' : u ≤ 2^k) : D₀ u = 0 :=
    if_pos (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
      (Finset.mem_Icc.mpr ⟨hu,hu'⟩)))))
  have ht : ∀ i ∈ I, Primes (P i) := fun i h r h' => (PrimeMask.mem.mp (hs (hi i h h'))).1
  have hx : (fun u => |D₀ u|) = (fun u => if u ∈ lost b k then 0 else |D' u|) := by
    funext u
    unfold D₀
    split <;> simp
  have hr := MarkTriangle.bound (p := p) (e := e) hN hR hw hz hl hl' hs hp hi hf he ha hg hd hL hh
  rw [hx] at hr
  refine le_trans (MarkDominate.bound hn hk hq ?_) hr
  intro u v
  have h0 := sub_nonneg.mpr (factor (z := u*v-1) ht).2
  simp only [term]
  rw [← sub_mul,← sub_mul,show G (u*v) - G (u*v) * Z I P (u*v-1) =
    G (u*v) * (1-Z I P (u*v-1)) by ring,abs_mul,abs_mul,abs_mul,abs_of_nonneg h0]

end FiveCycle.MarkStair
end

/- Upstream section MarkFee. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.MasterCrt FiveCycle.ShortCount

namespace FiveCycle.MarkFee

open FiveCycle.SlotPrice FiveCycle.MassClass FiveCycle.MarkModel FiveCycle.MarkInterval
variable {I S : Finset ℕ} {P : ℕ → Finset ℕ} {w z L b d K : ℕ} {h ε : ℝ}

set_option maxHeartbeats 850000 in
theorem bound (he : 0 ≤ ε) (hw : 1 < w) (hz : w ≤ z) (hb : 1 ≤ b) (hh : 0 ≤ h)
    (hl : (b:ℝ)^2 * (z:ℝ)^880 ≤ (L:ℝ)) (ht : h * V z ≤ 7040*d)
    (hc : h + C w ≤ 197 * b) (hS : ∀ p ∈ S, b^2 < p)
    (hi : I.card ≤ K) (hp : ∑ i ∈ I, E (P i) ≤ ε) :
    fee h w z L I P S ≤ 2*(7040*(d:ℝ)+1)*ε + (197*K+394)/b := by
  have hw' : 0 ≤ C w := div_nonneg zero_le_one (SlotEuler.upper hw).1.le
  have hv := (SlotEuler.upper (hw.trans_le hz)).1
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hz' : (0:ℝ) < z := by exact_mod_cast (show 0 < z by omega)
  have hl' : (0:ℝ) < L := lt_of_lt_of_le (by positivity) hl
  have h1 : 2 * (h * V z + 1) * (∑ i ∈ I, E (P i)) ≤ 2*(7040*(d:ℝ)+1)*ε := by
    refine (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2*(h*V z+1))).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith only [ht]) he
  have h2 : I.card * (h * (z:ℝ)^880 + C w * (w:ℝ)^880) / L ≤ 197 * K / (b:ℝ) := by
    have hu : h * (z:ℝ)^880 + C w * (w:ℝ)^880 ≤ 197 * b * (z:ℝ)^880 := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
      rw [add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg w) (Nat.cast_le.mpr hz) _) hw')
    apply (div_le_div_iff₀ hl' hb').mpr
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.mpr hi) hu
      (by positivity) (Nat.cast_nonneg _)) hb'.le) ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hl
      (by positivity : 0 ≤ 197*(K:ℝ)))
    ring
  have h3 : 2 * (h+C w) * (∑ p ∈ S, (1:ℝ)/(p:ℝ)^2) ≤ 394/(b:ℝ) := by
    have hm := MarkTail.bound (Nat.one_le_pow 2 b hb) hS
    rw [Nat.cast_pow] at hm
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2))
      hm (by positivity) (by positivity)).trans_eq ?_
    field_simp
    ring
  rw [fee,add_div (197*(K:ℝ)),← add_assoc]
  exact add_le_add (add_le_add h1 h2) h3

end FiveCycle.MarkFee
end

/- Upstream section MarkScale. -/
section
open Filter FiveCycle.BoxDyadic

namespace FiveCycle.MarkScale

set_option maxHeartbeats 650000 in
theorem eventual {s d : ℕ} (hs : 100 ≤ s) (hd : 8 ≤ d) :
    ∀ᶠ m : ℕ in atTop,
      let b := bits s m
      let k := b / d
      let z : ℕ := 2 ^ (k / 1760)
      let w := SlotCut.W s m
      let h := Real.log (↑(2 * 2 ^ (b - 1) : ℕ) : ℝ)
      let L : ℕ := 2 ^ k
      1 < w ∧ w ≤ z ∧ w ^ 2 ≤ L ∧ z ≤ L ∧ z ^ 880 ≤ 2 ^ (k / 2) ∧
        h * MassClass.V z ≤ 7040 * (d : ℝ) ∧ h + SlotPrice.C w ≤ 197 * (b : ℝ) := by
  filter_upwards [MarginScales.eventual hs hd, SlotCut.lower hs 2,
    SlotCut.small hs (1760 * d), eventually_ge_atTop (3520 * d)] with m hmargin hw hsmall hm
  let b := bits s m
  let k := b / d
  let a := SlotCut.index s m
  let j := k / 1760
  let z : ℕ := 2 ^ j
  let w := SlotCut.W s m
  let h := Real.log (↑(2 * 2 ^ (b - 1) : ℕ) : ℝ)
  let L : ℕ := 2 ^ k
  change 1 < w ∧ w ≤ z ∧ w ^ 2 ≤ L ∧ z ≤ L ∧ z ^ 880 ≤ 2 ^ (k / 2) ∧
    h * MassClass.V z ≤ 7040 * (d : ℝ) ∧ h + SlotPrice.C w ≤ 197 * (b : ℝ)
  have hbk : b ≤ 2 * d * k := hmargin.2.2.2.2
  have hs0 : 0 < s := by omega
  have hd0 : 0 < d := by omega
  have hmb : m ≤ b := Nat.le_mul_of_pos_left _ (show 0 < 24*s*s by positivity)
  have hk : 3520 ≤ k := (Nat.le_div_iff_mul_le hd0).mpr (hm.trans hmb)
  have hb : 1 ≤ b := (show 0 < 3520*d by positivity).trans_le (hm.trans hmb)
  have hak : a * 1760 ≤ k := (Nat.le_div_iff_mul_le hd0).mpr (calc
    _ = a * (1760 * d) := by ring
    _ ≤ m := hsmall
    _ ≤ b := hmb)
  have haj : a ≤ j := (Nat.le_div_iff_mul_le (by decide : 0 < 1760)).mpr hak
  have hwa : w = 2 ^ a := rfl
  have hwz : w ≤ z := by
    rw [hwa]
    exact Nat.pow_le_pow_right (by decide) haj
  have hwL : w ^ 2 ≤ L := by
    rw [hwa, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hzL : z ≤ L := Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)
  have hz880 : z ^ 880 ≤ 2 ^ (k / 2) := by
    change ((2:ℕ) ^ j) ^ 880 ≤ 2 ^ (k / 2)
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    rw [Nat.mul_assoc, show 880 * 2 = 1760 by decide]
    exact Nat.div_mul_le_self _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith only [hh]
  have hlog : h = (b : ℝ) * Real.log 2 := by
    dsimp only [h]
    rw [mul_comm (2:ℕ), ← pow_succ, Nat.sub_add_cancel hb,
      Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlogz : Real.log (z : ℝ) = (j : ℝ) * Real.log 2 := by
    dsimp only [z]
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlogw : Real.log (w : ℝ) = (a : ℝ) * Real.log 2 := by
    rw [hwa, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hw1 : 1 < w := hw
  have hz1 : 1 < z := hw1.trans_le hwz
  have hV : 0 < MassClass.V z := (SlotEuler.upper hz1).1
  have hVlog : MassClass.V z * Real.log ((z : ℝ) + 1) ≤ 1 := by
    simpa only [Nat.totient_one, Nat.cast_one, mul_one, MassClass.V] using
      (PrimeMask.bound (m := 1) hz1.le (by decide : 0 < (1:ℕ)))
  have hkj : k ≤ 3520 * j := by
    have hj : 1 ≤ j := (Nat.le_div_iff_mul_le (by decide : 0 < 1760)).mpr
      (by simpa only [one_mul] using (show 1760 ≤ k from (by decide : 1760 ≤ 3520).trans hk))
    have hk' : k < (j + 1) * 1760 :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 1760)).mp (Nat.lt_succ_self j)
    calc
      k ≤ (j + 1) * 1760 := hk'.le
      _ ≤ (j + j) * 1760 := Nat.mul_le_mul_right _ (Nat.add_le_add_left hj j)
      _ = 3520 * j := by ring
  have hbj : b ≤ 7040 * d * j := calc
    b ≤ 2 * d * k := hbk
    _ ≤ (2 * d) * (3520 * j) := Nat.mul_le_mul_left _ hkj
    _ = _ := by ring
  have hlogz_le : Real.log (z : ℝ) ≤ Real.log ((z : ℝ) + 1) :=
    Real.log_le_log (by exact_mod_cast (show 0 < z by omega)) (by linarith)
  have hcost : h * MassClass.V z ≤ 7040 * (d : ℝ) := calc
    _ ≤ ((7040 * (d : ℝ)) * Real.log (z : ℝ)) * MassClass.V z := by
      apply mul_le_mul_of_nonneg_right _ hV.le
      rw [hlog, hlogz, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbj) hlog2.le
    _ ≤ ((7040 * (d : ℝ)) * Real.log ((z : ℝ) + 1)) * MassClass.V z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogz_le (by positivity)) hV.le
    _ = (7040 * (d : ℝ)) * (MassClass.V z * Real.log ((z : ℝ) + 1)) := by ring
    _ ≤ 7040 * (d : ℝ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hVlog
        (show 0 ≤ 7040 * (d : ℝ) by positivity)
  have hab : a ≤ b := calc
    a ≤ k := by omega
    _ ≤ b := Nat.div_le_self _ _
  have hlogwb : Real.log (w : ℝ) ≤ (b : ℝ) := by
    rw [hlogw]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hlog2_le).trans
      (Nat.cast_le.mpr hab)
  have hh : h ≤ (b : ℝ) := by
    rw [hlog]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) hlog2_le
  have hC : SlotPrice.C w ≤ 4 * (1 + 48 * Real.log (w : ℝ)) := (SlotEuler.upper hw1).2
  refine ⟨hw1, hwz, hwL, hzL, hz880, hcost, ?_⟩
  have hbR : (1:ℝ) ≤ b := by exact_mod_cast hb
  linarith only [hh, hlogwb, hC, hbR]

end FiveCycle.MarkScale
end

/- Upstream section MarkPower. -/
section
open Filter FiveCycle.BoxDyadic

namespace FiveCycle.MarkPower

theorem eventual {s d : ℕ} (hs : 100 ≤ s) (hd : 8 ≤ d) :
    ∀ᶠ m : ℕ in atTop,
      let b := bits s m
      let k := b / d
      let z : ℕ := 2 ^ (k / 1760)
      let L : ℕ := 2 ^ k
      (b : ℝ)^2 * (z : ℝ)^880 ≤ (L : ℝ) := by
  filter_upwards [MarkScale.eventual hs hd, MarginScales.eventual hs hd,
    eventually_ge_atTop ((2:ℕ) ^ (16*d))] with m hmark hmargin hm
  let b := bits s m
  let k := b / d
  let z : ℕ := 2 ^ (k / 1760)
  let L : ℕ := 2 ^ k
  change (b : ℝ)^2 * (z : ℝ)^880 ≤ (L : ℝ)
  have hs0 : 0 < s := by omega
  have hmb : m ≤ b := Nat.le_mul_of_pos_left _ (show 0 < 24*s*s by positivity)
  have hstair := StairScale.bounds hd hmargin.2.2.2.1 hmargin.2.2.2.2 (hm.trans hmb)
  have hb : (b^2)^2 ≤ L :=
    (Nat.pow_le_pow_left hstair.2.1 2).trans hstair.2.2.2
  have hz : (z^880)^2 ≤ L := calc
    _ ≤ ((2:ℕ) ^ (k / 2))^2 := Nat.pow_le_pow_left hmark.2.2.2.2.1 2
    _ ≤ L := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self k 2)
  have hb' : ((b : ℝ)^2)^2 ≤ (L : ℝ) := by exact_mod_cast hb
  have hz' : ((z : ℝ)^880)^2 ≤ (L : ℝ) := by exact_mod_cast hz
  apply (sq_le_sq₀ (by positivity) (Nat.cast_nonneg L)).mp
  rw [mul_pow]
  simpa only [pow_two (L : ℝ)] using
    (mul_le_mul hb' hz' (by positivity) (Nat.cast_nonneg L))

end FiveCycle.MarkPower
end

/- Upstream section MarkExchange. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.MasterCrt FiveCycle.ShortCount

namespace FiveCycle.MarkExchange

open FiveCycle.StairTriangle FiveCycle.BoxDyadic FiveCycle.SlotCut FiveCycle.MarkLoss FiveCycle.ShiftTriangle
open FiveCycle.MassBox FiveCycle.MassData FiveCycle.SlotCenter FiveCycle.FreezeBound FiveCycle.FreezeFixed

set_option maxHeartbeats 850000 in
def Eligible (s m K : ℕ) (ε : ℝ) (I : Finset ℕ) (P : ℕ → Finset ℕ) : Prop :=
  I.card ≤ K ∧ (∑ i ∈ I, MarkModel.E (P i)) ≤ ε ∧
  ∀ i ∈ I, ∀ q ∈ P i, q.Prime ∧ (bits s m)^2 < q ∧ q ≤ W s m

set_option maxHeartbeats 850000 in
noncomputable def value (s p R n : ℕ) (e : ℝ) (d m : ℕ) (I : Finset ℕ) (P : ℕ → Finset ℕ) :=
  stair (N s m) (bits s m) (bits s m/d) (2^StairExchange.q (bits s m))
    (term (fun i => (F s m i - center s m) * Z I P (i-1))
      (delta (W s m) (SlotPrice.C (W s m))) (beta (N s m) p R (W s m) n e))

variable {s d R : ℕ}

set_option maxHeartbeats 850000 in
theorem eventual (hs : 100 ≤ s) (hd : 8 ≤ d) (p n : ℕ) (e : ℝ) (hR : 0 < R) (K : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in atTop, ∀ I P, Eligible s m K ε I P →
      |StairExchange.value s p R n e d m - value s p R n e d m I P| ≤ center s m / 512 := by
  have hr := (SlotCenter.positive hs).2
  have hc : 0 ≤ budget n R e := mul_nonneg
    (zero_le_one.trans (FreezeHarmonic.C_ge_one n)) (FreezeSum.positive n R e)
  let A := 2 * ratio s * budget n R e
  have ha : 0 ≤ A := by unfold A; positivity
  let η := 1/512/(A+1)
  have he : 0 < η := by unfold η; positivity
  let ε := η/2 / (2*(7040*(d:ℝ)+1))
  have he' : 0 < ε := by unfold ε; positivity
  refine ⟨ε,he',?_⟩
  obtain ⟨b₀,hb₀⟩ := exists_nat_gt ((197*(K:ℝ)+394)/(η/2))
  filter_upwards [SlotCenter.eventual hs,MarginScales.eventual hs hd,
    (StairExchange.grows hs).eventually (StairScale.eventual hd),
    (StairExchange.grows hs).eventually (eventually_ge_atTop (b₀+2)),
    MarkScale.eventual hs hd,MarkPower.eventual hs hd,FreezeExchange.height hs n]
    with m h hs' hsc ht hm hpow hh
  intro I P hI
  obtain ⟨hN,hc',hf⟩ := h
  have hx := (SlotCenter.positive hs).1.trans_le hc'
  obtain ⟨_,_,hk,h1,h2⟩ := hs'
  have hq := (hsc h1 h2).1
  obtain ⟨hw,hz,hL,hl,_,hV,hC⟩ := hm
  let b := bits s m
  have hb : 2 ≤ b := by omega
  let S := (PrimeMask.mask 1 (W s m)).filter (fun q => b^2 < q)
  have hS (q : ℕ) (hq : q ∈ S) : b^2 < q := (Finset.mem_filter.mp hq).2
  have hp (q : ℕ) (hq : q ∈ S) : 5 ≤ q :=
    lt_of_le_of_lt (Nat.pow_le_pow_left hb 2) (hS q hq)
  have hi (i : ℕ) (hi : i ∈ I) : P i ⊆ S := by
    intro q hq'
    obtain ⟨hp',hl',hu⟩ := hI.2.2 i hi q hq'
    exact Finset.mem_filter.mpr ⟨PrimeMask.mem.mpr ⟨hp',hu,fun hd' => hp'.ne_one (Nat.dvd_one.mp hd')⟩,hl'⟩
  have h0 : 0 ≤ H (N s m) := (show 0 ≤ 6*(n:ℝ) by positivity).trans hh
  have hprice := MarkFee.bound he'.le hw hz (by omega : 1 ≤ b) h0 hpow hV hC hS hI.1 hI.2.1
  have hb' : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hu : (197*(K:ℝ)+394)/b ≤ η/2 := by
    rw [div_le_iff₀ hb',mul_comm (η/2)]
    exact (div_le_iff₀ (by positivity)).mp (hb₀.le.trans (Nat.cast_le.mpr (by omega : b₀ ≤ b)))
  have ht' : 2*(7040*(d:ℝ)+1)*ε + (197*K+394)/(b:ℝ) ≤ η := by
    rw [show 2*(7040*(d:ℝ)+1)*ε = η/2 from mul_div_cancel₀ _ (by positivity)]
    linarith only [hu]
  refine (MarkStair.bound (p := p) (e := e) (N := N s m) rfl hk hq hN hR hw hz hl hL
    (Finset.filter_subset _ _) hp hi (hprice.trans ht') he.le (by positivity) hf hh).trans ?_
  have hu' : A*η ≤ 1/512 := by
    refine le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) he.le) ?_
    exact le_of_eq (mul_div_cancel₀ _ (by positivity))
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hu' hx.le).trans_eq ?_)
  · unfold A; ring
  · ring

end FiveCycle.MarkExchange
end

/- Upstream section BandEligible. -/
section
open scoped BigOperators Classical
open Filter

namespace FiveCycle.BandEligible

open FiveCycle.BandGrid FiveCycle.BandFamily FiveCycle.BandSize FiveCycle.BoxDyadic FiveCycle.SlotCut

variable {K s b m : ℕ} {I : Finset ℕ} {P : ℕ → Finset ℕ} {ε : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 850000 in
theorem small (K : ℕ) (he : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ I P, Family K b I P → ∑ i ∈ I, MarkModel.E (P i) ≤ ε := by
  let δ := ε / ((K:ℝ)+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨t,ht⟩ := exists_nat_gt (200/δ^60)
  filter_upwards [grows K t] with b hb
  intro I P h
  have ht' : 200/δ^60 ≤ (2:ℝ)^(g K b) := ht.le.trans (by
    exact_mod_cast hb.trans Nat.lt_two_pow_self.le)
  have hu : 200/(2:ℝ)^(g K b) ≤ δ^60 := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ (by positivity)).mp ht'
  have hv (i : ℕ) (hi : i ∈ I) : MarkModel.E (P i) ≤ δ :=
    le_of_pow_le_pow_left₀ (by decide : (60:ℕ) ≠ 0) hd.le ((h.price i hi).trans hu)
  refine (Finset.sum_le_sum hv).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,h.card]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans_eq
    (mul_div_cancel₀ _ (by positivity))

set_option maxHeartbeats 850000 in
theorem eligible (hs : 100 ≤ s) (K : ℕ) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ I P, Family K (bits s m) I P →
      MarkExchange.Eligible s m K ε I P := by
  filter_upwards [(StairExchange.grows hs).eventually (small K he),
    (StairExchange.grows hs).eventually (grows K 32),
    (StairExchange.grows hs).eventually (eventually_ge_atTop 1)] with m h hg hb
  intro I P hf
  refine ⟨hf.card.le,h I P hf,?_⟩
  intro i hi' p hp
  obtain ⟨hx,hp'⟩ := Finset.mem_filter.mp (hf.band i hi' hp)
  obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hx
  have ht := (BandSize.lower (K := K) (b := bits s m) (C := 2) (by omega) i).2
  have hiK := Nat.le_of_lt_succ (Finset.mem_range.mp (hf.small hi'))
  have h8 := (limits hb (by omega : 1 ≤ g K (bits s m)) hiK).2.1
  have h4 : hi K (bits s m) i ≤ index s m := (SlotCut.root _ _ _).mpr
    ((Nat.pow_le_pow_right (by unfold hi; positivity) (by decide : 4 ≤ 8)).trans h8)
  exact ⟨hp',ht.trans_lt hl,hu.trans (Nat.pow_le_pow_right (by decide) h4)⟩

end FiveCycle.BandEligible
end

/- Upstream section TagSize. -/
section
open scoped BigOperators
open FiveCycle.BoxDyadic FiveCycle.BandGrid FiveCycle.BandFamily FiveCycle.TagChoice

namespace FiveCycle.TagSize

set_option maxHeartbeats 650000 in
theorem bound {s m K : ℕ} {I : Finset ℕ} {P : ℕ → Finset ℕ}
    (hb : 0 < bits s m) (hg : K + 3 ≤ g K (bits s m))
    (h : Family K (bits s m) I P) (f : Tags I P) :
    8 * product f ≤ SlotCut.W s m := by
  let b := bits s m
  let U := hi K b (60*K)
  have hU (i : ℕ) (hiI : i ∈ I) : hi K b i ≤ U := by
    have hiK := Nat.le_of_lt_succ (Finset.mem_range.mp (h.small hiI))
    change (2:ℕ)^(a K b i + g K b) ≤ 2^(a K b (60*K) + g K b)
    apply Nat.pow_le_pow_right (by decide)
    have hmul := Nat.mul_le_mul_right (g K b) (show 2*i+1 ≤ 2*(60*K)+1 by omega)
    unfold a
    omega
  have htag (i : ℕ) (hiI : i ∈ I) : extend f i ≤ (2:ℕ)^U := by
    have hp := h.band i hiI (extend_mem f i hiI)
    have he := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    exact he.trans (Nat.pow_le_pow_right (by decide) (hU i hiI))
  have hprod : product f ≤ (2:ℕ)^(K*U) := calc
    _ = ∏ i ∈ I, extend f i := (extend_prod f).symm
    _ ≤ ∏ _i ∈ I, (2:ℕ)^U := Finset.prod_le_prod' htag
    _ = _ := by rw [Finset.prod_const, h.card, ← pow_mul, mul_comm U K]
  have hindex : 3 + K*U ≤ SlotCut.index s m :=
    (SlotCut.root s m _).mpr (BandSize.upper hb hg (le_refl (60*K)))
  calc
    _ ≤ 8 * (2:ℕ)^(K*U) := Nat.mul_le_mul_left _ hprod
    _ = (2:ℕ)^(3+K*U) := by rw [pow_add, show (2:ℕ)^3 = 8 by decide]
    _ ≤ SlotCut.W s m := Nat.pow_le_pow_right (by decide) hindex

end FiveCycle.TagSize
end
