import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band31A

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


/- Upstream section MinorFibers. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorFibers

variable {α β Ω : Type} [Fintype Ω] {A : Finset α} {X : Finset β}
    {p : α → β} {c : α → ℝ} {C : ℝ}
open FiveCycle.MinorOrbit

set_option maxHeartbeats 850000 in
theorem weighted (hp : ∀ a ∈ A, p a ∈ X)
    (hc : ∀ x ∈ X, (∑ a ∈ A.filter (fun a => p a = x), c a) ≤ C)
    (g : β → ℝ) (hg : ∀ x ∈ X, 0 ≤ g x) :
    (∑ a ∈ A, c a*g (p a)) ≤ C*∑ x ∈ X, g x := by
  rw [← Finset.sum_fiberwise_of_maps_to hp, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hc x hx) (hg x hx))
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]

set_option maxHeartbeats 850000 in
theorem gated (hp : ∀ a ∈ A, p a ∈ X)
    (H : α → Ω → Prop)
    (hc : ∀ x ∈ X, ∀ w, (∑ a ∈ A.filter (fun a => p a = x),
      if H a w then c a else 0) ≤ C)
    (g : β → Ω → ℂ) :
    (∑ a ∈ A, c a * sqNorm (fun w => if H a w then g (p a) w else 0)) ≤
      C*∑ x ∈ X, sqNorm (g x) := by
  simp only [sqNorm,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_comm (s:=X)]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [← Finset.mul_sum _ _ C]
  refine le_trans (le_of_eq ?_) (weighted hp (fun x hx => hc x hx w)
    (fun x => ‖g x w‖^2) (fun _ _ => sq_nonneg _))
  exact Finset.sum_congr rfl fun a _ => by by_cases h : H a w <;> simp [h]

end FiveCycle.MinorFibers
end

/- Upstream section MinorPositive. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorPositive

open FiveCycle.MinorCase FiveCycle.MinorMidpoint FiveCycle.MinorModel FiveCycle.MinorTarget
open FiveCycle.MinorLabel FiveCycle.MinorNormal FiveCycle.MinorEnvironment FiveCycle.MinorOrbit
open FiveCycle.MinorNetwork FiveCycle.MinorInitialSupport FiveCycle.MinorSwapMean
open FiveCycle.MinorInfluence FiveCycle.MinorVectorDegree FiveCycle.MinorFreshSlotsCore

open FiveCycle.MinorActualDegree FiveCycle.MinorArrowReverse

open FiveCycle.MinorEdgeWeights FiveCycle.MinorGated

open FiveCycle.MinorEdgeSplit FiveCycle.MinorProjective FiveCycle.MinorDifference

open FiveCycle.MinorOneCode FiveCycle.MinorPairPrice

variable {d : Data} {t : Point} {k : Edge d → ℝ} {C R : ℝ}

set_option maxHeartbeats 850000 in
def Plain (d : Data) (t : Point) (k : Edge d → ℝ) (C : ℝ) :=
  ∀ x ∈ space d t, (∑ e ∈ (links d t).filter (fun e => source d.r e = x),
    k e * prob (incoming d e)) ≤ C

set_option maxHeartbeats 850000 in
abbrev Key (d : Data) := Site d × ℕ
set_option maxHeartbeats 850000 in
abbrev Mark (d : Data) := Edge d × ↥d.I

set_option maxHeartbeats 850000 in
noncomputable def keys (d : Data) (t : Point) : Finset (Key d) :=
  (space d t ×ˢ pool d.I d.P).filter fun z => z.2 ∈ rest d z.1
set_option maxHeartbeats 850000 in
noncomputable def marks (d : Data) (t : Point) : Finset (Mark d) :=
  links d t ×ˢ Finset.univ
set_option maxHeartbeats 850000 in
def key (d : Data) (z : Mark d) : Key d := (source d.r z.1, primeAt d z.1 z.2)
set_option maxHeartbeats 850000 in
noncomputable def feeAt (d : Data) (k : Edge d → ℝ) (z : Mark d) :=
  k z.1 * prob (higher d z.1 z.2)
set_option maxHeartbeats 850000 in
def Marked (d : Data) (t : Point) (k : Edge d → ℝ) (R : ℝ) :=
  ∀ y ∈ keys d t, ∀ w : Choice d, (∑ z ∈ (marks d t).filter (fun z => key d z = y),
    if showAt d z.1 z.2 w then feeAt d k z else 0) ≤ R

set_option maxHeartbeats 850000 in
theorem key_mem (z : Mark d) (hz : z ∈ marks d t) : key d z ∈ keys d t := by
  have he := (Finset.mem_product.mp hz).1
  have hp := in_rest he z.2
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(mem.mp he).2.1,
    (Finset.mem_sdiff.mp hp).1⟩,hp⟩

set_option maxHeartbeats 850000 in
theorem first_weight (hk : ∀ e ∈ links d t, 0 ≤ k e) (hc : Plain d t k C) (f : Family d) :
    weight (links d t) k (firstPart d f) ≤ C * MinorOrbit.size (graph d t) f := by
  have h := MinorFibers.weighted (p:=source d.r) (A:=links d t) (X:=space d t)
    (c:=fun e => k e * prob (incoming d e)) (fun _ he => (mem.mp he).2.1)
    (C:=C) (fun x hx => by
      refine le_trans (le_of_eq ?_) (hc x hx)
      exact Finset.sum_congr (by ext a; simp only [Finset.mem_filter]) fun _ _ => rfl)
    (fun x => sqNorm (f x)) (fun _ _ => squared _)
  refine le_trans (Finset.sum_le_sum fun e he => ?_) h
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (MinorCondition.first he f) (hk e he)

set_option maxHeartbeats 850000 in
private theorem sum_keys (d : Data) (t : Point) (f : Family d) :
    (∑ y ∈ keys d t, sqNorm (Q y.2 (f y.1))) =
      ∑ x ∈ space d t, MinorInfluence.cost (rest d x) (f x) := by
  rw [keys,Finset.sum_filter,Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hs : (pool d.I d.P).filter (fun p => p ∈ rest d x) = rest d x := by
    ext p
    simp only [rest,Finset.mem_filter,Finset.mem_sdiff]
    tauto
  rw [← Finset.sum_filter,hs]
  rfl

set_option maxHeartbeats 850000 in
theorem tail_weight (hk : ∀ e ∈ links d t, 0 ≤ k e) (hr : Marked d t k R)
    (hR : 0 ≤ R) {f : Family d} (hf : Good d t f) :
    weight (links d t) k (restPart d f) ≤ 8000*R*((8000*(d.b:ℝ))*MinorOrbit.size (graph d t) f) := by
  have h := MinorFibers.gated (p:=key d) (A:=marks d t) (X:=keys d t)
    (c:=feeAt d k) key_mem (fun z w => showAt d z.1 z.2 w) (C:=R) (fun x hx w => by
      refine le_trans (le_of_eq ?_) (hr x hx w)
      exact Finset.sum_congr (by ext a; simp only [Finset.mem_filter]) fun _ _ => rfl)
    (fun y => Q y.2 (f y.1))
  rw [sum_keys,marks,Finset.sum_product] at h
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 8000 by positivity)).trans ?_)
  · rw [MinorPairPrice.weight,Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    refine (mul_le_mul_of_nonneg_left (MinorCondition.tail_bound he f) (hk e he)).trans_eq ?_
    rw [mul_left_comm,Finset.mul_sum _ _ (k e)]
    simp only [key,feeAt,mul_assoc]
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hf.2 (by positivity)

end FiveCycle.MinorPositive
end

/- Upstream section MinorTwoForms. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorTwoForms

open FiveCycle.MinorCase FiveCycle.MinorMidpoint FiveCycle.MinorModel FiveCycle.MinorTarget
open FiveCycle.MinorLabel FiveCycle.MinorNormal FiveCycle.MinorEnvironment FiveCycle.MinorOrbit
open FiveCycle.MinorNetwork FiveCycle.MinorInitialSupport FiveCycle.MinorSwapMean
open FiveCycle.MinorInfluence FiveCycle.MinorVectorDegree FiveCycle.MinorFreshSlotsCore

open FiveCycle.MinorActualDegree FiveCycle.MinorArrowReverse

open FiveCycle.MinorEdgeWeights FiveCycle.MinorGated

open FiveCycle.MinorSix FiveCycle.MinorPairPrice FiveCycle.MinorEdgeSplit

variable {d : Data} {t : Point} {k : Edge d → ℝ} {u v F : ℝ} {a b : Edge d → Choice d → ℂ}

set_option maxHeartbeats 850000 in
theorem reverse_weight (hk : ∀ e, k (rev e) = k e) :
    weight (links d t) k (a ∘ rev) = weight (links d t) k a := by
  refine Finset.sum_bij' (fun e _ => rev e) (fun e _ => rev e)
    (fun _ h => reverse.mpr h) (fun _ h => reverse.mpr h)
    (fun _ _ => rev_rev _) (fun _ _ => rev_rev _) ?_
  intro e _
  simp only [Function.comp_apply,hk]

set_option maxHeartbeats 850000 in
theorem reverse_limits (hk : ∀ e, k (rev e) = k e)
    (h : Limits (links d t) k u v F a b) :
    Limits (links d t) k u v F (a ∘ rev) (b ∘ rev) := by
  rw [Limits,reverse_weight hk,reverse_weight hk]
  exact h

set_option maxHeartbeats 850000 in
def OneSide (d : Data) (t : Point) (f : Family d) :=
  Limits (links d t) (sharp d) ((d.b:ℝ)^62) 1
    (MinorOrbit.size (graph d t) f) (firstPart d f) (restPart d f) ∧
  Limits (links d t) (rough d) ((d.b:ℝ)^62) ((d.b:ℝ)^193)
    (MinorOrbit.size (graph d t) f) (firstPart d f) (restPart d f)

set_option maxHeartbeats 850000 in
def Gram (d : Data) :=
  ∀ t ∈ grid (res d), ∀ f g, Good d t f → Good d t g →
    ‖clean d t f g‖^2 * (d.b:ℝ)^56 ≤
      MinorOrbit.size (graph d t) f * MinorOrbit.size (graph d t) g

set_option maxHeartbeats 850000 in
def Rows (d : Data) :=
  ∀ t ∈ grid (res d), ∀ f, Good d t f → OneSide d t f

set_option maxHeartbeats 850000 in
theorem residual {f g : Family d} (hf : OneSide d t f) (hg : OneSide d t g) :
    ‖marked d t f g‖^2*(d.b:ℝ)^56 ≤
      MinorOrbit.size (graph d t) f * MinorOrbit.size (graph d t) g := by
  have hb : 2 ≤ d.b := le_trans (by decide) d.hb
  exact MinorSix.bound (by exact_mod_cast hb : (2:ℝ) ≤ d.b)
    (fun e _ => (MinorEdgeWeights.nonneg d e).1)
    (fun e _ => (MinorEdgeWeights.nonneg d e).2)
    (fun _ he => MinorEdgeWeights.major he)
    hf.1 (reverse_limits (exact_rev d) hg.1) hf.2 (reverse_limits (rough_rev d) hg.2)

set_option maxHeartbeats 850000 in
theorem step (hr : Rows d) (hg : Gram d) : Step d := by
  intro t ht j hj
  have h1 := good d t (show j+1 ≤ l d+1 from hj)
  have h2 := good d t (show j ≤ l d+1 by omega)
  exact ⟨_,_,MinorEdgeSplit.identity h1 h2,hg t ht _ _ h1 h2,
    residual (hr t ht _ h1) (hr t ht _ h2)⟩

end FiveCycle.MinorTwoForms
end

/- Upstream section MinorResidualPrice. -/
section
namespace FiveCycle.MinorResidualPrice

set_option maxRecDepth 8192 in
theorem low {b M : ℕ} (hb : 2^28 ≤ b) (hm : b < M^100)
    {A B F : ℝ} (hF : 0 ≤ F) (hA : A ≤ 1*F)
    (hB : B ≤ 8000*(2/(M:ℝ)^8000)*((8000*(b:ℝ))*F)) :
    A ≤ F*1 ∧ B*((b:ℝ)^62*1) ≤ F := by
  have hb' : (2:ℝ)^28 ≤ b := by exact_mod_cast hb
  have hb₁ : (1:ℝ) ≤ b := (by norm_num : (1:ℝ) ≤ (2:ℝ)^28).trans hb'
  have hconst : (128000000:ℝ) ≤ b := (by norm_num : (128000000:ℝ) ≤ (2:ℝ)^28).trans hb'
  have hM : 0 < M := Nat.pos_of_ne_zero (fun h => by subst M; simp at hm)
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hpow : (b:ℝ)^80 ≤ (M:ℝ)^8000 := calc
    _ ≤ ((M:ℝ)^100)^80 := pow_le_pow_left₀ (Nat.cast_nonneg b) (by exact_mod_cast hm.le) _
    _ = _ := (pow_mul (M:ℝ) 100 80).symm
  have hnum : 128000000*(b:ℝ)^63 ≤ (M:ℝ)^8000 := calc
    _ ≤ (b:ℝ)*(b:ℝ)^63 := mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = (b:ℝ)^64 := (pow_succ' (b:ℝ) 63).symm
    _ ≤ (b:ℝ)^80 := pow_le_pow_right₀ hb₁ (by decide)
    _ ≤ _ := hpow
  have hratio : 128000000*(b:ℝ)^63/(M:ℝ)^8000 ≤ 1 :=
    (div_le_iff₀ (pow_pos hM' _)).mpr (by simpa only [one_mul] using hnum)
  refine ⟨by simpa only [one_mul, mul_one] using hA, ?_⟩
  calc
    _ ≤ (8000*(2/(M:ℝ)^8000)*((8000*(b:ℝ))*F))*((b:ℝ)^62*1) :=
      mul_le_mul_of_nonneg_right hB (by positivity)
    _ = (128000000*(b:ℝ)^63/(M:ℝ)^8000)*F := by
      rw [pow_succ' (b:ℝ) 62]
      ring
    _ ≤ 1*F := mul_le_mul_of_nonneg_right hratio hF
    _ = _ := one_mul F

set_option maxRecDepth 8192 in
theorem high {b : ℕ} (hb : 2^28 ≤ b)
    {A B F : ℝ} (hF : 0 ≤ F) (hA : A ≤ (15*(b:ℝ)^192)*F)
    (hB : B ≤ 8000*(210/(b:ℝ)^258)*((8000*(b:ℝ))*F)) :
    A ≤ F*(b:ℝ)^193 ∧ B*((b:ℝ)^62*(b:ℝ)^193) ≤ F := by
  have hb' : (2:ℝ)^28 ≤ b := by exact_mod_cast hb
  have hb₀ : (0:ℝ) < b := (by positivity : (0:ℝ) < (2:ℝ)^28).trans_le hb'
  have hb₁₅ : (15:ℝ) ≤ b := (by norm_num : (15:ℝ) ≤ (2:ℝ)^28).trans hb'
  have hconst : (13440000000:ℝ) ≤ (b:ℝ)^2 := calc
    _ ≤ ((2:ℝ)^28)^2 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hb' _
  have hnum : 13440000000*(b:ℝ)^256 ≤ (b:ℝ)^258 := calc
    _ ≤ (b:ℝ)^2*(b:ℝ)^256 := mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = _ := (pow_add (b:ℝ) 2 256).symm
  have hratio : 13440000000*(b:ℝ)^256/(b:ℝ)^258 ≤ 1 :=
    (div_le_iff₀ (pow_pos hb₀ _)).mpr (by simpa only [one_mul] using hnum)
  constructor
  · calc
      _ ≤ (15*(b:ℝ)^192)*F := hA
      _ ≤ ((b:ℝ)*(b:ℝ)^192)*F := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hb₁₅ (by positivity)) hF
      _ = _ := by rw [← pow_succ', mul_comm]
  · calc
      _ ≤ (8000*(210/(b:ℝ)^258)*((8000*(b:ℝ))*F))*((b:ℝ)^62*(b:ℝ)^193) :=
        mul_le_mul_of_nonneg_right hB (by positivity)
      _ = (13440000000*(b:ℝ)^256/(b:ℝ)^258)*F := by
        rw [← pow_add (b:ℝ) 62 193, pow_succ' (b:ℝ) 255]
        ring
      _ ≤ 1*F := mul_le_mul_of_nonneg_right hratio hF
      _ = _ := one_mul F

end FiveCycle.MinorResidualPrice
end

/- Upstream section MinorPositiveClosure. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorPositiveClosure

open FiveCycle.MinorCase FiveCycle.MinorMidpoint FiveCycle.MinorModel FiveCycle.MinorTarget
open FiveCycle.MinorLabel FiveCycle.MinorNormal FiveCycle.MinorEnvironment FiveCycle.MinorOrbit
open FiveCycle.MinorNetwork FiveCycle.MinorInitialSupport FiveCycle.MinorSwapMean
open FiveCycle.MinorInfluence FiveCycle.MinorVectorDegree FiveCycle.MinorFreshSlotsCore

open FiveCycle.MinorActualDegree FiveCycle.MinorArrowReverse

open FiveCycle.MinorEdgeWeights FiveCycle.MinorGated

open FiveCycle.MinorEdgeSplit FiveCycle.MinorProjective FiveCycle.MinorDifference

open FiveCycle.MinorOneCode FiveCycle.MinorPairPrice

open FiveCycle.MinorPositive FiveCycle.MinorTwoForms

set_option maxHeartbeats 850000 in
structure Counts (d : Data) (t : Point) : Prop where
  base0 : Plain d t (sharp d) 1
  base1 : Plain d t (rough d) (15*(d.b:ℝ)^192)
  mark0 : Marked d t (sharp d) (2/(↑(width d.b+1:ℕ):ℝ)^8000)
  mark1 : Marked d t (rough d) (210/(d.b:ℝ)^258)

set_option maxHeartbeats 850000 in
theorem rows {d : Data} (h : ∀ t ∈ grid (res d), Counts d t) : Rows d := by
  intro t ht f hf
  have hk (e) (_ : e ∈ links d t) := (MinorEdgeWeights.nonneg d e).1
  have hl (e) (_ : e ∈ links d t) := (MinorEdgeWeights.nonneg d e).2
  have hm : d.b < (width d.b+1)^100 := by
    rw [MinorCase.size]
    exact (MinorPower.sizes (le_trans (by decide) d.hb : 2^14 ≤ d.b)).2.2.1
  have hs := MinorDecay.nonneg (graph d t) f
  have hc := h t ht
  exact ⟨MinorResidualPrice.low d.hb hm hs (first_weight hk hc.base0 f)
    (tail_weight hk hc.mark0 (div_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _)) hf),
    MinorResidualPrice.high d.hb hs (first_weight hl hc.base1 f)
    (tail_weight hl hc.mark1 (div_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _)) hf)⟩

end FiveCycle.MinorPositiveClosure
end

/- Upstream section MinorIncomingWeight. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorIncomingWeight

open MinorCase (Data)
open MinorMidpoint (Point)
open MinorNetwork (Edge)
open MinorEdgeWeights (links)
open MinorTarget (width)
open MinorArray (total)
open TagChoice (Tags product)

theorem prob_one {I : Finset ℕ} {P : ℕ → Finset ℕ} (f : Tags I P) :
    MinorProb.prob (m:=1) (fun _ => f) = 1/(MinorProb.V I P*(product f:ℝ)) := by
  simp only [MinorProb.prob, pow_one, total, Fin.prod_univ_one]

theorem prob_one_product {I : Finset ℕ} {P : ℕ → Finset ℕ} (f : Tags I P) :
    (∏ j : ↥I, (1/((f j).val:ℝ))/MarkHarmonic.mass (P j.val)) =
      MinorProb.prob (m:=1) (fun _ => f) := by
  rw [prob_one, Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_const_one,
    ← Nat.cast_prod, Finset.prod_coe_sort I (fun j : ℕ => MarkHarmonic.mass (P j))]
  change (1/(product f:ℝ))/MinorProb.V I P = _
  rw [div_div, mul_comm (product f:ℝ)]

theorem rate_bound {d : Data} {t : Point} {e : Edge d} (he : e ∈ links d t) :
    MinorGraph.rate d.i e.1.2.1 ≤
      (1/(↑(width d.b+1:ℕ):ℝ)^8000)/MinorProb.V d.I d.P := by
  have hlog : Nat.log 2 (total e.1.2.1.2) = d.i :=
    (Finset.mem_filter.mp (MinorEdgeWeights.mem.mp he).1).2.1
  have hΔ := (MinorPieces.size d.hf e.1.2.1.2).1
  have hnat : 2^d.i ≤ total e.1.2.1.2 := by
    rw [← hlog]
    exact Nat.pow_log_le_self _ hΔ.ne'
  have hreal : (↑(2^d.i:ℕ):ℝ)/(total e.1.2.1.2:ℝ) ≤ 1 := by
    apply (div_le_iff₀ (by exact_mod_cast hΔ)).mpr
    simpa only [one_mul] using (show (↑(2^d.i:ℕ):ℝ) ≤ total e.1.2.1.2 by exact_mod_cast hnat)
  have hV : 0 ≤ MinorProb.V d.I d.P := zero_le_one.trans (MinorVertex.one_le d.hf)
  calc
    _ = (↑(2^d.i:ℕ):ℝ)/(total e.1.2.1.2:ℝ) *
        ((1/(↑(width d.b+1:ℕ):ℝ)^8000)/MinorProb.V d.I d.P) := by
      rw [MinorGraph.rate, d.hf.card, div_div, div_mul_div_comm, mul_one, mul_assoc]
    _ ≤ 1*((1/(↑(width d.b+1:ℕ):ℝ)^8000)/MinorProb.V d.I d.P) :=
      mul_le_mul_of_nonneg_right hreal (div_nonneg (by positivity) hV)
    _ = _ := one_mul _

theorem bound {d : Data} {t : Point} {e : Edge d} (he : e ∈ links d t) :
    MinorGraph.rate d.i e.1.2.1 * MinorOneCode.prob (MinorEdgeSplit.incoming d e) ≤
      (1/(↑(width d.b+1:ℕ):ℝ)^8000)*MinorProb.prob (m:=1) (fun _ => d.r e.1.1.1) := by
  let f := d.r e.1.1.1
  let R : ℝ := 1/(↑(width d.b+1:ℕ):ℝ)^8000
  let V := MinorProb.V d.I d.P
  let p := MinorOneCode.prob (MinorEdgeSplit.incoming d e)
  have hp : 0 ≤ p := Finset.prod_nonneg fun _ _ => by positivity
  have hv : 0 ≤ V := zero_le_one.trans (MinorVertex.one_le d.hf)
  have hg : 1 ≤ BandGrid.g 8000 d.b := (by decide : 1 ≤ 244).trans d.hg
  have hprob : p ≤ 1/(product f:ℝ) := MinorFreshSlotsCore.weight d.hf hg f
  change MinorGraph.rate d.i e.1.2.1 * p ≤ R*MinorProb.prob (m:=1) (fun _ => f)
  calc
    _ ≤ (R/V)*p := mul_le_mul_of_nonneg_right (rate_bound he) hp
    _ ≤ (R/V)*(1/(product f:ℝ)) := mul_le_mul_of_nonneg_left hprob
      (div_nonneg (by unfold R; positivity) hv)
    _ = _ := by
      rw [prob_one, div_mul_div_comm R V 1 (product f:ℝ),
        ← mul_div_assoc R 1 (V*(product f:ℝ))]

end FiveCycle.MinorIncomingWeight
end

/- Upstream section MinorPlain. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorPlain

open FiveCycle.MinorCase FiveCycle.MinorMidpoint FiveCycle.MinorModel FiveCycle.MinorTarget
open FiveCycle.MinorLabel FiveCycle.MinorNormal FiveCycle.MinorEnvironment FiveCycle.MinorOrbit
open FiveCycle.MinorNetwork FiveCycle.MinorInitialSupport FiveCycle.MinorSwapMean
open FiveCycle.MinorInfluence FiveCycle.MinorVectorDegree FiveCycle.MinorFreshSlotsCore

open FiveCycle.MinorActualDegree FiveCycle.MinorArrowReverse

open FiveCycle.MinorEdgeWeights FiveCycle.MinorGated

open FiveCycle.MinorEdgeSplit FiveCycle.MinorProjective FiveCycle.MinorDifference

open FiveCycle.MinorOneCode FiveCycle.MinorPairPrice

open FiveCycle.MinorPlainInjection FiveCycle.MinorPositive
variable {d : Data} {t : Point}

set_option maxHeartbeats 850000 in
private theorem inject {α β : Type} (A : Finset α) (B : Finset β)
    (j : α → β) (f : α → ℝ) (g : β → ℝ) (hn : ∀ b ∈ B, 0 ≤ g b)
    (hj : ∀ a ∈ A, j a ∈ B) (hi : Set.InjOn j A) (h : ∀ a ∈ A, f a ≤ g (j a)) :
    ∑ a ∈ A, f a ≤ ∑ b ∈ B, g b := by
  refine (Finset.sum_le_sum h).trans ?_
  rw [← Finset.sum_image hi]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.image_subset_iff.mpr hj) (fun a ha _ => hn a ha)

set_option maxHeartbeats 850000 in
theorem sharp_bound (d : Data) (t : Point) : Plain d t (sharp d) 1 := by
  intro x _
  let A := (links d t).filter (fun e => source d.r e = x)
  let B := A.filter (fun e => e.1.2.2 = (e.1.1.2:ℤ)-e.1.1.1)
  have heq : (∑ e ∈ A, sharp d e * prob (incoming d e)) =
      ∑ e ∈ B, MinorGraph.rate d.i e.1.2.1 * prob (incoming d e) := by
    unfold B
    conv_rhs => rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun e _ => by
      unfold sharp
      by_cases h : e.1.2.2 = (e.1.1.2:ℤ)-e.1.1.1 <;> simp [h]
  rw [heq,← MinorPlainInjection.total d]
  refine inject _ _ (record d) _ _ (fun y _ => MinorPlainInjection.nonneg d y)
    (fun _ _ => Finset.mem_univ _) ?_ (fun _ he =>
      MinorIncomingWeight.bound (t:=t) (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1)
  intro a ha b hb hab
  obtain ⟨ha,hza⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb,hzb⟩ := Finset.mem_filter.mp hb
  obtain ⟨ha,hsa⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb,hsb⟩ := Finset.mem_filter.mp hb
  exact sharp_injective ha hb (hsa.trans hsb.symm) hab hza hzb

set_option maxHeartbeats 850000 in
theorem rough_bound (d : Data) (t : Point) :
    Plain d t (rough d) (15*(d.b:ℝ)^192) := by
  intro x _
  let Y := 2^d.y
  have hy : 0 < Y := by unfold Y; positivity
  let r : ℝ := 5*(d.b:ℝ)^192/(Y:ℝ)
  have hr : 0 ≤ r := by unfold r; positivity
  let A := (links d t).filter (fun e => source d.r e = x)
  let B : Finset (DrawTag d × ℤ) := Finset.univ ×ˢ MinorKernel.window Y
  let J (e : Edge d) := (record d e,e.1.2.2)
  let g (z : DrawTag d × ℤ) := chance d z.1 * r
  have sub (e) (he : e ∈ A) : J e ∈ B := by
    have h := (mem.mp (Finset.mem_filter.mp he).1).1
    have ht := (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
      (Finset.mem_product.mp (Finset.mem_product.mp ht).2).2⟩
  have hi : Set.InjOn J A := by
    intro a ha b hb hab
    obtain ⟨ha,hs⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb,hs'⟩ := Finset.mem_filter.mp hb
    exact MinorPlainInjection.injective ha hb (hs.trans hs'.symm)
      (congrArg Prod.fst hab) (congrArg (fun z : DrawTag d × ℤ => z.2) hab)
  refine le_trans (inject A B J _ g (fun _ _ =>
    mul_nonneg (MinorPlainInjection.nonneg _ _) hr) sub hi ?_) ?_
  · intro e he
    rw [rough,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (MinorIncomingWeight.bound (d:=d) (t:=t) (e:=e)
      (Finset.mem_filter.mp he).1) hr
  · have hcard : (MinorKernel.window Y).card ≤ 3*Y := by
      rw [MinorKernel.window,Int.card_Icc]
      omega
    unfold B g
    rw [Finset.sum_product,Finset.sum_comm]
    simp only [← Finset.sum_mul,MinorPlainInjection.total,one_mul,Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard :
      ((MinorKernel.window Y).card:ℝ) ≤ 3*Y) hr).trans_eq ?_
    unfold r
    field_simp
    ring

end FiveCycle.MinorPlain
end

/- Upstream section MinorDirection. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorDirection

open FiveCycle.MinorLine FiveCycle.MinorFrame FiveCycle.MinorCompanion

variable {z v w : Vec} {D p : ℕ} {t u : ℤ}

set_option maxHeartbeats 850000 in
theorem multiple (hz : primitive z) (hv : det z v = (D:ℤ)*t) (hw : det z w = (D:ℤ)*u) :
    ∃ m : ℤ, det v w = (D:ℤ)*m := by
  obtain ⟨a,ha,_⟩ := exists_companion z hz
  refine ⟨det v a*u-det w a*t,?_⟩
  unfold det at *
  linear_combination (v.1*a.2-v.2*a.1)*hw - (w.1*a.2-w.2*a.1)*hv - (v.1*w.2-v.2*w.1)*ha

set_option maxHeartbeats 850000 in
noncomputable def L (s r : ℝ) (x : Vec) := s*tau x r
variable {s r : ℝ}

set_option maxHeartbeats 850000 in
theorem cross (hD : 0 < D) (hv : det z v = (D:ℤ)*t) (hw : det z w = (D:ℤ)*u)
    {m : ℤ} (hm : det v w = (D:ℤ)*m) (s r : ℝ) :
    L s r z*m = L s r v*u-L s r w*t := by
  have he (i : Vec → ℤ) (h : i z*det v w = i v*det z w-i w*det z v) :
      (i z:ℝ)*m = (i v:ℝ)*u-(i w:ℝ)*t := by
    have h' : i z*m = i v*u-i w*t := by
      apply mul_left_cancel₀ (by positivity : (D:ℤ) ≠ 0)
      rw [hm,hv,hw] at h
      linear_combination h
    exact_mod_cast h'
  have h1 := he Prod.fst (by simp only [det]; ring)
  have h2 := he Prod.snd (by simp only [det]; ring)
  simp only [L,tau]
  linear_combination s*h1+s*r*h2

set_option maxHeartbeats 850000 in
theorem separation (hz : primitive z) (hv : det z v = (D:ℤ)*t) (hw : det z w = (D:ℤ)*u)
    (hp : p.Prime) (hn : ¬p ∣ D) (hd : (p:ℤ) ∣ det v w) (hne : det v w ≠ 0)
    (h1 : 1 < L s r z) (h2 : 1 < L s r v) (h3 : 1 < L s r w)
    (h4 : L s r v ≤ 2) (h5 : L s r w ≤ 2) :
    (p:ℝ) ≤ 4*|(t:ℝ)/L s r v-(u:ℝ)/L s r w| := by
  have hD : 0 < D := Nat.pos_of_ne_zero (fun hh => hn (hh.symm ▸ dvd_zero p))
  obtain ⟨m,hm⟩ := multiple hz hv hw
  have hmp : p ∣ m.natAbs := by
    rw [hm,Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at hd
    exact (hp.dvd_mul.mp hd).resolve_left hn
  have hm0 : m ≠ 0 := fun he => hne (by rw [hm,he,mul_zero])
  have hp' : (p:ℝ) ≤ |(m:ℝ)| := by
    have h := Nat.le_of_dvd (Int.natAbs_pos.mpr hm0) hmp
    have hh : (p:ℤ) ≤ |m| := by simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr h)
    exact_mod_cast hh
  have h0 := zero_lt_one.trans h1
  have hv' := zero_lt_one.trans h2
  have hw' := zero_lt_one.trans h3
  have hh : L s r v * L s r w * ((t:ℝ)/L s r v-(u:ℝ)/L s r w) = -(L s r z*m) := by
    rw [cross hD hv hw hm]
    field_simp
    ring
  have he := congrArg abs hh
  rw [abs_mul,abs_of_pos (mul_pos hv' hw'),abs_neg,abs_mul,abs_of_pos h0] at he
  refine hp'.trans ((le_mul_of_one_le_left (abs_nonneg _) h1.le).trans ?_)
  rw [← he]
  have h4' : L s r v * L s r w ≤ 4 :=
    (mul_le_mul h4 h5 hw'.le (by norm_num)).trans_eq (by norm_num)
  exact mul_le_mul_of_nonneg_right h4' (abs_nonneg _)

end FiveCycle.MinorDirection
end

/- Upstream section MinorSeparated. -/
section
open scoped Classical

namespace FiveCycle.MinorSeparated

private theorem interval_count (T : Finset ℝ) (p B : ℝ) (hp : 0 < p) :
    ∀ A : ℝ, A ≤ B →
      (∀ x ∈ T, A ≤ x ∧ x ≤ B) →
      (∀ x ∈ T, ∀ y ∈ T, x < y → p ≤ 4*(y-x)) →
      (T.card:ℝ)*p ≤ 4*(B-A)+p := by
  induction T using Finset.induction_on_min with
  | empty =>
    intro A hAB _ _
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    linarith only [hAB, hp]
  | insert i T hmin ih =>
    intro A hAB hbox hsep
    have hi : i ∈ insert i T := Finset.mem_insert_self _ _
    have hni : i ∉ T := fun h => (lt_irrefl i) (hmin i h)
    rw [Finset.card_insert_of_notMem hni, Nat.cast_add, Nat.cast_one]
    by_cases hT : T.Nonempty
    · have hnext (x : ℝ) (hx : x ∈ T) : i+p/4 ≤ x ∧ x ≤ B := by
        have hx' : x ∈ insert i T := Finset.mem_insert.mpr (Or.inr hx)
        have hgap := hsep i hi x hx' (hmin x hx)
        exact ⟨by linarith only [hgap], (hbox x hx').2⟩
      obtain ⟨x, hx⟩ := hT
      have hiB : i+p/4 ≤ B := (hnext x hx).1.trans (hnext x hx).2
      have htail := ih (i+p/4) hiB hnext
        (fun x hx y hy hxy => hsep x (Finset.mem_insert.mpr (Or.inr hx))
          y (Finset.mem_insert.mpr (Or.inr hy)) hxy)
      linarith only [htail, (hbox i hi).1]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.card_empty, Nat.cast_zero, zero_add, one_mul]
      linarith only [hAB]

theorem bound {α : Type*} (S : Finset α) (f : α → ℝ) (Y p : ℝ)
    (hY : 0 ≤ Y) (hp : 0 < p) (hbox : ∀ x ∈ S, |f x| ≤ Y)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → p ≤ 4*|f x-f y|) :
    (S.card:ℝ) ≤ 8*Y/p+1 := by
  have hinj : Set.InjOn f (S : Set α) := by
    intro x hx y hy hxy
    by_contra hn
    have hh := hsep x hx y hy hn
    rw [hxy, sub_self, abs_zero, mul_zero] at hh
    exact hp.not_ge hh
  have hbox' (x : ℝ) (hx : x ∈ S.image f) : -Y ≤ x ∧ x ≤ Y := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    exact abs_le.mp (hbox u hu)
  have hsep' (x : ℝ) (hx : x ∈ S.image f) (y : ℝ) (hy : y ∈ S.image f) (hxy : x < y) :
      p ≤ 4*(y-x) := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    have hh := hsep u hu v hv (fun hn => hxy.ne (congrArg f hn))
    rw [abs_of_nonpos (sub_nonpos.mpr hxy.le), neg_sub] at hh
    exact hh
  have hc := interval_count (S.image f) p Y hp (-Y) (by linarith only [hY]) hbox' hsep'
  rw [Finset.card_image_of_injOn hinj] at hc
  rw [show 8*Y/p+1 = (8*Y+p)/p by rw [add_div, div_self hp.ne']]
  exact (le_div_iff₀ hp).mpr (by linarith only [hc])

end FiveCycle.MinorSeparated
end

/- Upstream section MinorEdgeSpacing. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorEdgeSpacing

open FiveCycle.MinorCase FiveCycle.MinorMidpoint FiveCycle.MinorModel FiveCycle.MinorTarget
open FiveCycle.MinorLabel FiveCycle.MinorNormal FiveCycle.MinorEnvironment FiveCycle.MinorOrbit
open FiveCycle.MinorNetwork FiveCycle.MinorInitialSupport FiveCycle.MinorSwapMean
open FiveCycle.MinorInfluence FiveCycle.MinorVectorDegree FiveCycle.MinorFreshSlotsCore

open FiveCycle.MinorActualDegree FiveCycle.MinorArrowReverse

open FiveCycle.MinorEdgeWeights FiveCycle.MinorGated

open FiveCycle.MinorEdgeSplit FiveCycle.MinorProjective FiveCycle.MinorDifference

open FiveCycle.MinorOneCode FiveCycle.MinorPairPrice

open FiveCycle.MinorPositive FiveCycle.MinorLine FiveCycle.MinorFrame
open FiveCycle.MinorDirection FiveCycle.MinorUniqueEdge

set_option maxHeartbeats 850000 in
noncomputable def scaleY (d : Data) (t : Point) := center (res d) t.2.1
set_option maxHeartbeats 850000 in
noncomputable def angle (d : Data) (t : Point) := center (res d) t.2.2
set_option maxHeartbeats 850000 in
noncomputable def height (d : Data) (t : Point) := L (scaleY d t) (angle d t)
set_option maxHeartbeats 850000 in
noncomputable def dir (d : Data) (t : Point) (e : Edge d) :=
  (e.1.2.2:ℝ)/height d t e.2.2

variable {d : Data} {t : Point} {e e' : Edge d} {x : Site d} {i : ↥d.I}
    {p : ℕ} {w : Choice d}

set_option maxHeartbeats 850000 in
theorem short (hx : x ∈ space d t) : 1 < height d t x.2 ∧ height d t x.2 ≤ 2 := by
  have h : pass d t x := (Finset.mem_filter.mp hx).2
  exact ⟨h.1.2.2.1,h.1.2.2.2.1⟩

set_option maxHeartbeats 850000 in
theorem prim (hx : x ∈ space d t) : primitive x.2 := by
  have h : x ∈ MinorTemplate.base d.I d.P (width d.b+1) (Z d) := (Finset.mem_filter.mp hx).1
  exact (Finset.mem_filter.mp h).2.2

set_option maxHeartbeats 850000 in
theorem new_prime (he : e ∈ links d t) (hp : primeAt d e i = p) :
    p.Prime ∧ d.b^900 < p ∧ p < 2*2^d.y := by
  subst p
  have h := (mem.mp he).1
  have hg := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1).1
  have ha := (Finset.mem_product.mp (Finset.mem_filter.mp hg).1).1
  have hl := PairTags.bounds d.hf d.hg _ _ ha
  have hdiv : primeAt d e i ∣ e.1.1.1 :=
    by
      rw [← d.sec _ ha]
      exact Finset.dvd_prod_of_mem (fun j : ↥d.I => (d.r e.1.1.1 j).val) (Finset.mem_univ i)
  have hh := d.prime _ i.property _ (d.r e.1.1.1 i).property
  exact ⟨hh.1,hh.2,(Nat.le_of_dvd hl.1 hdiv).trans_lt hl.2.2.1⟩

set_option maxHeartbeats 850000 in
theorem no_dvd (he : e ∈ links d t) (hp : primeAt d e i = p) :
    ¬p ∣ MinorArray.total (source d.r e).1 := by
  have hn := (Finset.mem_sdiff.mp (in_rest he i)).2
  rw [hp] at hn
  have h := (mem.mp he).2.1
  have hx : source d.r e ∈ MinorTemplate.base d.I d.P (width d.b+1) (Z d) :=
    (Finset.mem_filter.mp h).1
  have hu := (Finset.mem_filter.mp hx).2.1
  rw [← MinorInitialSupport.prod d.hf (le_trans (by decide) d.hg) _ hu]
  intro hd
  obtain ⟨q,hq,hpq⟩ := ((new_prime he hp).1.prime.dvd_finsetProd_iff (fun q => q)).mp hd
  have hq' : q.Prime := by
    obtain ⟨⟨j,k⟩,_,rfl⟩ := Finset.mem_image.mp hq
    exact MinorTag.is_prime d.hf _ k
  exact hn (((Nat.dvd_prime hq').mp hpq).resolve_left (new_prime he hp).1.ne_one ▸ hq)

set_option maxHeartbeats 850000 in
theorem code_eq (he : e ∈ links d t) (hp : primeAt d e i = p) (hs : showAt d e i w)
    {j : ↥d.I} (hp' : primeAt d e' j = p) (hs' : showAt d e' j w) :
    code p e.2.2 = code p e'.2.2 := by
  have hh := (Finset.mem_sdiff.mp (in_rest he i)).1
  rw [hp] at hh
  exact (hs ⟨p,hh⟩ hp.symm).symm.trans (hs' ⟨p,hh⟩ hp'.symm)

set_option maxHeartbeats 850000 in
theorem label (he : e ∈ links d t) :
    det e.2.1 e.2.2 = (MinorArray.total e.1.2.1.2:ℤ)*e.1.2.2 :=
  (Finset.mem_filter.mp (mem.mp he).1).2.2.2

set_option maxHeartbeats 850000 in
theorem space_bound (he : e ∈ links d t) (he' : e' ∈ links d t)
    (hp : primeAt d e i = p) (hs : showAt d e i w)
    {j : ↥d.I} (hp' : primeAt d e' j = p) (hs' : showAt d e' j w)
    (hx : source d.r e = source d.r e') (hq : e.1.2.1.1 = e'.1.2.1.1)
    (ha : e.1.1.1 = e'.1.1.1) (hne : e ≠ e') :
    (p:ℝ) ≤ 4*|dir d t e - dir d t e'| := by
  obtain ⟨hD,_⟩ := recover he he' hx hq
  have hz : e.2.1 = e'.2.1 := congrArg Prod.snd hx
  have hv := (mem.mp he).2.2
  have hw := (mem.mp he').2.2
  have hpp := (new_prime he hp).1
  have hnd : ¬p ∣ MinorArray.total e.1.2.1.2 := by
    intro h
    apply no_dvd he hp
    rw [source,MinorArray.total_fill]
    exact dvd_mul_of_dvd_left h _
  have hd : (p:ℤ) ∣ det e.2.2 e'.2.2 :=
    (MinorProjective.eq_iff hpp (prim hv) (prim hw)).mp (code_eq he hp hs hp' hs')
  have hl : det e.2.1 e'.2.2 = (MinorArray.total e.1.2.1.2:ℤ)*e'.1.2.2 := by
    rw [hz,hD,label he']
  obtain ⟨h1,h2⟩ := short hv
  obtain ⟨h3,h4⟩ := short hw
  have hn : det e.2.2 e'.2.2 ≠ 0 := by
    intro h
    have hsame : e.2.2 = e'.2.2 := MinorUniqueEdgeGeometry.short_unique
      (prim hv) h1 h1 h2 h3 h4 (by change det e.2.2 e.2.2 = det e.2.2 e'.2.2; rw [h]; unfold det; ring)
    have heq : e.1.2.2 = e'.1.2.2 := by
      apply mul_left_cancel₀ (show (MinorArray.total e.1.2.1.2:ℤ) ≠ 0 from
        Nat.cast_ne_zero.mpr (fun h0 => hnd (by rw [h0]; exact dvd_zero _)))
      rw [← label he,← hl,hsame]
    exact hne (MinorUniqueEdge.unique he he' hx hq ha heq)
  exact separation (prim (mem.mp he).2.1) (label he) hl hpp hnd hd hn
    (short (mem.mp he).2.1).1 h1 h3 h2 h4

end FiveCycle.MinorEdgeSpacing
end

/- Upstream section MinorMarkedGrid. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorMarkedGrid

open FiveCycle.MinorPower FiveCycle.MinorCase FiveCycle.MinorMidpoint FiveCycle.MinorModel FiveCycle.MinorTarget
open FiveCycle.MinorLabel FiveCycle.MinorNormal FiveCycle.MinorEnvironment FiveCycle.MinorOrbit
open FiveCycle.MinorNetwork FiveCycle.MinorInitialSupport FiveCycle.MinorSwapMean
open FiveCycle.MinorInfluence FiveCycle.MinorVectorDegree FiveCycle.MinorFreshSlotsCore

open FiveCycle.MinorActualDegree FiveCycle.MinorArrowReverse

open FiveCycle.MinorEdgeWeights FiveCycle.MinorGated

open FiveCycle.MinorEdgeSplit FiveCycle.MinorProjective FiveCycle.MinorDifference

open FiveCycle.MinorOneCode FiveCycle.MinorPairPrice

open FiveCycle.MinorPositive FiveCycle.MinorLine FiveCycle.MinorFrame
open FiveCycle.MinorDirection FiveCycle.MinorUniqueEdge

open FiveCycle.MinorEdgeSpacing

variable {d : Data} {t : Point} {x y z : Site d}

set_option maxHeartbeats 850000 in
def s (d : Data) : ℕ := 2*res d
set_option maxHeartbeats 850000 in
def k (t : Point) : ℕ := 2*t.2.2+1

set_option maxHeartbeats 850000 in
theorem completion (d : Data) (t : Point) :
    ∃ u c : ℤ, u*(k t:ℤ)-(s d:ℤ)*c = 1 := by
  apply (MinorBezout.coprime_iff _ _).mp
  have hh : Nat.Coprime 2 (k t) := Nat.coprime_two_left.mpr ⟨_,rfl⟩
  exact Nat.coprime_mul_iff_left.mpr ⟨hh,hh.pow_left _⟩

set_option maxHeartbeats 850000 in
theorem lower (ht : t ∈ grid (res d)) (hx : x ∈ space d t) :
    (↑(2^n d.b:ℕ):ℤ) < dot (s d) (k t) x.2 := by
  have hs : 0 < s d := Nat.mul_pos (by decide) (MinorCenter.pos d)
  have hy := (MinorAxis.edge (MinorCenter.pos d) _).mp
    (Finset.mem_product.mp (Finset.mem_product.mp ht).2).1
  rw [← MinorCenter.center_eq (MinorCenter.pos d)] at hy
  have hl := MinorCenter.lower (zero_lt_one.trans hy.1).le hy.2 (MinorUniqueEdge.short hx).1
  have hh : ((2^n d.b:ℕ):ℝ) < (dot (s d) (k t) x.2:ℝ) := by
    rw [MinorCenter.dot_eq _ hs]
    have h1 : ((2^n d.b:ℕ):ℝ) < res d := by exact_mod_cast MinorRes.threshold d
    have h2 : 2*(res d:ℝ) ≤ s d := by unfold s; push_cast; exact le_rfl
    change 1/2 ≤ tau x.2 ((k t:ℝ)/(s d:ℝ)) at hl
    linarith only [h1,h2,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (s d))]
  exact_mod_cast hh

set_option maxHeartbeats 850000 in
theorem small (hx : x ∈ space d t) (hy : y ∈ space d t) (hz : z ∈ space d t) :
    |dot (s d) (k t) y.2-dot (s d) (k t) z.2| ≤ dot (s d) (k t) x.2 := by
  have hs : 0 < s d := Nat.mul_pos (by decide) (MinorCenter.pos d)
  have ha : 0 < scaleY d t := by
    unfold scaleY center
    have hr := MinorCenter.pos d
    positivity
  have hm : |height d t y.2-height d t z.2| ≤ height d t x.2 := by
    obtain ⟨h1,h2⟩ := MinorEdgeSpacing.short hy
    obtain ⟨h3,h4⟩ := MinorEdgeSpacing.short hz
    have h5 := (MinorEdgeSpacing.short hx).1
    exact abs_le.mpr ⟨by linarith only [h5,h1,h4],by linarith only [h5,h3,h2]⟩
  unfold height L at hm
  rw [← mul_sub,abs_mul,abs_of_pos ha] at hm
  have hh := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left hm ha)
    (Nat.cast_nonneg (s d) (α:=ℝ))

  have h : |(dot (s d) (k t) y.2:ℝ)-(dot (s d) (k t) z.2:ℝ)| ≤
      (dot (s d) (k t) x.2:ℝ) := by
    rw [MinorCenter.dot_eq _ hs,MinorCenter.dot_eq _ hs,MinorCenter.dot_eq _ hs]
    rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact hh
  exact_mod_cast h

end FiveCycle.MinorMarkedGrid
end

/- Upstream section GramShortReturn. -/
section
open scoped Classical

namespace FiveCycle.GramShortReturn

theorem boxes (ξ : ℤ) {G F : ℕ} (hG : 0 < G) (hF : 0 < F) :
    ∃ d : ℕ, 0 < d ∧ d ≤ F ∧ ∃ a : ℤ, (F:ℤ) * |(d:ℤ)*ξ-a*G| ≤ G := by
  let r (n : ℕ) := ((n:ℤ)*ξ) % (G:ℤ)
  let q (n : ℕ) := ((n:ℤ)*ξ) / (G:ℤ)
  let c (n : ℕ) := ((F:ℤ)*r n) / (G:ℤ)
  have hG' : 0 < (G:ℤ) := by exact_mod_cast hG
  have hF' : 0 < (F:ℤ) := by exact_mod_cast hF
  have hr (n : ℕ) : 0 ≤ r n ∧ r n < (G:ℤ) :=
    ⟨Int.emod_nonneg _ hG'.ne', Int.emod_lt_of_pos _ hG'⟩
  have hmaps : Set.MapsTo c (Finset.range (F+1)) (Finset.Ico (0:ℤ) (F:ℤ)) := by
    intro n _
    exact Finset.mem_Ico.mpr
      ⟨Int.ediv_nonneg (mul_nonneg hF'.le (hr n).1) hG'.le,
        Int.ediv_lt_of_lt_mul hG' (mul_lt_mul_of_pos_left (hr n).2 hF')⟩
  have hcard : (Finset.Ico (0:ℤ) (F:ℤ)).card < (Finset.range (F+1)).card := by
    simp [Int.card_Ico]
  obtain ⟨x, hx, y, hy, hne, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have bracket (n : ℕ) :
      c n*(G:ℤ) ≤ (F:ℤ)*r n ∧ (F:ℤ)*r n < (c n+1)*(G:ℤ) := by
    let v := (F:ℤ)*r n
    have hsum : v % (G:ℤ) + c n*(G:ℤ) = v := Int.emod_add_ediv_mul v G
    have hlo := Int.emod_nonneg v hG'.ne'
    have hhi := Int.emod_lt_of_pos v hG'
    change c n*(G:ℤ) ≤ v ∧ v < (c n+1)*(G:ℤ)
    constructor <;> nlinarith only [hsum, hlo, hhi]
  have bound (x y : ℕ) (hxy : x < y) (hy : y < F+1) (he : c x = c y) :
      ∃ d : ℕ, 0 < d ∧ d ≤ F ∧ ∃ a : ℤ, (F:ℤ)*|(d:ℤ)*ξ-a*G| ≤ G := by
    refine ⟨y-x, Nat.sub_pos_of_lt hxy, by omega, q y-q x, ?_⟩
    have hxq : r x + q x*(G:ℤ) = x*ξ := Int.emod_add_ediv_mul _ _
    have hyq : r y + q y*(G:ℤ) = y*ξ := Int.emod_add_ediv_mul _ _
    have hd : ((↑(y-x):ℤ)*ξ - (q y-q x)*G) = r y-r x := by
      rw [Nat.cast_sub hxy.le]
      linear_combination hxq - hyq
    obtain ⟨hx₁, hx₂⟩ := bracket x
    obtain ⟨hy₁, hy₂⟩ := bracket y
    rw [← he] at hy₁ hy₂
    rw [hd, ← abs_of_nonneg hF'.le, ← abs_mul]
    apply abs_le.mpr
    constructor <;> nlinarith only [hx₁, hx₂, hy₁, hy₂]
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · exact bound x y hxy (Finset.mem_range.mp hy) he
  · exact bound y x hyx (Finset.mem_range.mp hx) he.symm

theorem separated {ξ : ℤ} {G F d : ℕ} {a : ℤ} (hd : 0 < d)
    (hdF : d ≤ F) (ha : (F:ℤ)*|(d:ℤ)*ξ-a*G| ≤ G)
    (hmin : ∀ n : ℕ, 0 < n → n < d → ∀ b : ℤ, (G:ℤ) < (F:ℤ)*|(n:ℤ)*ξ-b*G|)
    (h k : ℤ) (hh : h ≠ 0) (hsize : 2*|h| ≤ (d:ℤ)) :
    (G:ℤ) ≤ 2*(d:ℤ)*|h*ξ-k*G| := by
  let r := (d:ℤ)*ξ-a*G
  let s := h*ξ-k*G
  have hd' : 0 < (d:ℤ) := by exact_mod_cast hd
  have hdF' : (d:ℤ) ≤ F := by exact_mod_cast hdF
  have hlim : 2 * |h| * |r| ≤ G :=
    (mul_le_mul_of_nonneg_right (hsize.trans hdF') (abs_nonneg r)).trans ha
  change (G:ℤ) ≤ 2*(d:ℤ)*|s|
  by_contra! hbad
  have heq : (d:ℤ)*s-h*r = (G:ℤ)*(h*a-(d:ℤ)*k) := by
    dsimp [r, s]
    ring
  have hsmall : |(d:ℤ)*s-h*r| < (G:ℤ) := by
    calc
      _ ≤ |(d:ℤ)*s|+|h*r| := abs_sub _ _
      _ = (d:ℤ)*|s| + |h| * |r| := by rw [abs_mul, abs_mul, abs_of_nonneg hd'.le]
      _ < _ := by nlinarith only [hlim, hbad]
  have hdvd : (G:ℤ) ∣ (d:ℤ)*s-h*r := ⟨_, heq⟩
  have hnabs : ((d:ℤ)*s-h*r).natAbs < G := by
    exact_mod_cast (show (↑(((d:ℤ)*s-h*r).natAbs):ℤ) < (G:ℤ) by
      rwa [Int.natCast_natAbs])
  have hz : (d:ℤ)*s-h*r = 0 :=
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by simpa only [Int.natAbs_natCast] using hnabs)
  have heq' : (d:ℤ)*|s| = |h| * |r| := by
    have h := congrArg abs (sub_eq_zero.mp hz)
    rwa [abs_mul, abs_mul, abs_of_nonneg hd'.le] at h
  have habs : |h| ≤ (d:ℤ) := by linarith only [abs_nonneg h, hsize]
  have his : (F:ℤ)*|s| ≤ G := by
    apply (Int.mul_le_mul_left hd').mp
    calc
      (d:ℤ)*((F:ℤ)*|s|) = (F:ℤ)*((d:ℤ)*|s|) := by ring
      _ = |h| * ((F:ℤ)*|r|) := by rw [heq']; ring
      _ ≤ |h| * G := mul_le_mul_of_nonneg_left ha (abs_nonneg h)
      _ ≤ (d:ℤ)*G := mul_le_mul_of_nonneg_right habs (Nat.cast_nonneg _)
  have hh₁ : 0 < h.natAbs := Int.natAbs_pos.mpr hh
  have hh₂ : h.natAbs < d := by
    have hh' : (0:ℤ) < |h| := abs_pos.mpr hh
    have hz' : |h| < (d:ℤ) := by linarith only [hh', hsize]
    rw [← Int.natCast_natAbs] at hz'
    exact_mod_cast hz'
  by_cases hh' : 0 ≤ h
  · have hc : (h.natAbs:ℤ) = h := by rw [Int.natCast_natAbs, abs_of_nonneg hh']
    exact (not_le_of_gt (hmin _ hh₁ hh₂ k)) (by simpa only [hc, s] using his)
  · have hc : (h.natAbs:ℤ) = -h := by
      rw [Int.natCast_natAbs, abs_of_neg (lt_of_not_ge hh')]
    have hs : (h.natAbs:ℤ)*ξ-(-k)*G = -s := by rw [hc]; dsimp [s]; ring
    exact (not_le_of_gt (hmin _ hh₁ hh₂ (-k))) (by simpa only [hs, abs_neg] using his)

theorem exists_min (ξ : ℤ) {G F : ℕ} (hG : 0 < G) (hF : 0 < F) :
    ∃ d : ℕ, 0 < d ∧ d ≤ F ∧
      (∃ a : ℤ, (F:ℤ)*|(d:ℤ)*ξ-a*G| ≤ G) ∧
      (∀ n : ℕ, 0 < n → n < d → ∀ a : ℤ, (G:ℤ) < (F:ℤ)*|(n:ℤ)*ξ-a*G|) ∧
      (∀ h k : ℤ, h ≠ 0 → 2*|h| ≤ (d:ℤ) → (G:ℤ) ≤ 2*(d:ℤ)*|h*ξ-k*G|) := by
  have hex : ∃ d : ℕ, 0 < d ∧ ∃ a : ℤ, (F:ℤ)*|(d:ℤ)*ξ-a*G| ≤ G := by
    obtain ⟨d, hd, _, ha⟩ := boxes ξ hG hF
    exact ⟨d, hd, ha⟩
  let d := Nat.find hex
  obtain ⟨hd, ha⟩ := Nat.find_spec hex
  have hle : d ≤ F := by
    obtain ⟨e, he, hel, ha'⟩ := boxes ξ hG hF
    exact (Nat.find_min' (m:=e) hex ⟨he, ha'⟩).trans hel
  have hmin (n : ℕ) (hn : 0 < n) (hlt : n < d) (a : ℤ) :
      (G:ℤ) < (F:ℤ)*|(n:ℤ)*ξ-a*G| := by
    refine lt_of_not_ge fun h => ?_
    exact Nat.find_min hex hlt ⟨hn, a, h⟩
  obtain ⟨a, ha⟩ := ha
  exact ⟨d, hd, hle, ⟨a, ha⟩, hmin, separated hd hle ha hmin⟩

end FiveCycle.GramShortReturn
end

/- Upstream section GramMinorArc. -/
section
namespace FiveCycle.GramMinorArc

theorem center_coprime {ξ a : ℤ} {G F d : ℕ} (hd : 0 < d)
    (ha : (F:ℤ)*|(d:ℤ)*ξ-a*G| ≤ G)
    (hmin : ∀ n : ℕ, 0 < n → n < d → ∀ b : ℤ, (G:ℤ) < (F:ℤ)*|(n:ℤ)*ξ-b*G|) :
    ((a % (d:ℤ)).toNat).Coprime d := by
  let c := (a % (d:ℤ)).toNat
  have hd' : 0 < (d:ℤ) := by exact_mod_cast hd
  have hc : (c:ℤ) = a % (d:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hd'.ne')
  by_contra hn
  let g := c.gcd d
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ hd
  have hg : 1 < g := by
    have hne : g ≠ 1 := hn
    omega
  have hgd : g ∣ d := Nat.gcd_dvd_right _ _
  have hgc : g ∣ c := Nat.gcd_dvd_left _ _
  have hga : (g:ℤ) ∣ a := by
    rw [← Int.emod_add_ediv_mul a (d:ℤ), ← hc]
    exact dvd_add (by exact_mod_cast hgc) (dvd_mul_of_dvd_right (by exact_mod_cast hgd) _)
  obtain ⟨b, hb⟩ := hga
  let n := d/g
  have hn₀ : 0 < n := Nat.div_pos (Nat.le_of_dvd hd hgd) hgpos
  have hnd : n < d := Nat.div_lt_self hd hg
  have hgn : (g:ℤ)*(n:ℤ) = d := by exact_mod_cast Nat.mul_div_cancel' hgd
  have hs : (g:ℤ)*((n:ℤ)*ξ-b*G) = (d:ℤ)*ξ-a*G := by
    rw [hb, ← hgn]
    ring
  have hgn₀ : (0:ℤ) ≤ g := Nat.cast_nonneg _
  have hgn₁ : (1:ℤ) ≤ g := by exact_mod_cast hgpos
  let A := (F:ℤ)*|(n:ℤ)*ξ-b*G|
  have hnA : 0 ≤ A := mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  have hAG : A ≤ (G:ℤ) := calc
    _ ≤ (g:ℤ)*A := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hgn₁ hnA
    _ = (F:ℤ)*|(g:ℤ)*((n:ℤ)*ξ-b*G)| := by
      rw [abs_mul, abs_of_nonneg hgn₀]
      unfold A
      ring
    _ ≤ _ := by rwa [hs]
  exact (not_le_of_gt (hmin n hn₀ hnd b)) hAG

theorem small_return_mem {G Q Y d : ℕ} (hG : 0 < G) (hQ : 0 < Q) (hQY : Q ≤ Y)
    (hd : 0 < d) (hdQ : d ≤ Q) (hdG : d ∣ G) (ξ : ZMod G) (a : ℤ)
    (ha : (↑(Y/Q:ℕ):ℤ)*|(d:ℤ)*(ξ.val:ℤ)-a*G| ≤ G)
    (hcop : ((a % (d:ℤ)).toNat).Coprime d) :
    ξ ∈ ArcNodes.major Q Q Y G := by
  letI : NeZero G := ⟨hG.ne'⟩
  let F := Y/Q
  let c := (a % (d:ℤ)).toNat
  let r := (ξ.val:ℤ)-a*(↑(G/d:ℕ):ℤ)
  have hF : 0 < F := Nat.div_pos hQY hQ
  have hY : 0 < Y := hQ.trans_le hQY
  have hd' : 0 < (d:ℤ) := by exact_mod_cast hd
  have hc : (c:ℤ) = a % (d:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hd'.ne')
  have hcd : c < d := by
    have h := Int.emod_lt_of_pos a hd'
    rw [← hc] at h
    exact_mod_cast h
  have hdiv : (d:ℤ)*(↑(G/d:ℕ):ℤ) = G := by exact_mod_cast Nat.mul_div_cancel' hdG
  have hYF : Y ≤ 2*Q*F := calc
    _ = Y % Q + Q*F := (Nat.mod_add_div _ _).symm
    _ ≤ Q*F + Q*F := Nat.add_le_add_right
      ((Nat.mod_lt _ hQ).le.trans (Nat.le_mul_of_pos_right _ hF)) _
    _ = _ := by ring
  have hr : (d:ℤ)*r = (d:ℤ)*(ξ.val:ℤ)-a*G := by
    unfold r
    linear_combination -a*hdiv
  have hF' : 0 ≤ (F:ℤ) := Nat.cast_nonneg _
  have hFd : (F:ℤ)*|r| ≤ (G:ℤ) := calc
    _ ≤ (F:ℤ)*((d:ℤ)*|r|) := by
      apply mul_le_mul_of_nonneg_left _ hF'
      have h : (1:ℤ) ≤ d := by exact_mod_cast hd
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h (abs_nonneg r)
    _ = (F:ℤ)*|(d:ℤ)*r| := by rw [abs_mul, abs_of_nonneg hd'.le]
    _ ≤ _ := by rwa [hr]
  have hrY : |r| * (Y:ℤ) ≤ 2*(G:ℤ)*Q := calc
    _ ≤ |r| * (2*(Q:ℤ)*F) := mul_le_mul_of_nonneg_left (by exact_mod_cast hYF) (abs_nonneg r)
    _ = (2*(Q:ℤ))*((F:ℤ)*|r|) := by ring
    _ ≤ (2*(Q:ℤ))*(G:ℤ) := mul_le_mul_of_nonneg_left hFd (mul_nonneg (by decide) (Nat.cast_nonneg _))
    _ = _ := by ring
  have hrNat : r.natAbs*Y ≤ 2*G*Q := by
    have h : (r.natAbs:ℤ)*(Y:ℤ) ≤ 2*(G:ℤ)*Q := by rwa [Int.natCast_natAbs]
    exact_mod_cast h
  have hrWidth : |r| ≤ (ArcNodes.width G Q Y:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (Nat.le_div_iff_mul_le hY).mpr hrNat
  have hcq : (c:ℤ)+a/(d:ℤ)*(d:ℤ) = a := by
    rw [hc]
    exact Int.emod_add_ediv_mul _ _
  have hcZ : (↑(G/d*c:ℕ):ℤ) + (a/(d:ℤ))*(G:ℤ) = a*(↑(G/d:ℕ):ℤ) := by
    rw [Nat.cast_mul]
    linear_combination (↑(G/d:ℕ):ℤ)*hcq - (a/(d:ℤ))*hdiv
  have hcG : (↑(G/d*c:ℕ):ZMod G) = (a:ZMod G)*(↑(G/d:ℕ):ZMod G) := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, add_zero]
      using congrArg (fun z : ℤ => (z:ZMod G)) hcZ
  refine ArcNodes.mem_major.mpr ⟨d,c,r,hd,hdQ,hcd,hcop,hrWidth,?_⟩
  have hrG : (r:ZMod G) = ξ - (a:ZMod G)*(↑(G/d:ℕ):ZMod G) := by
    simp only [r, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hcG, hrG]
  ring

theorem bound {G Q Y : ℕ} (hQ : 0 < Q) (hQY : Q ≤ Y) (hG : 0 < G)
    (hfac : Q.factorial ∣ G) (ξ : ZMod G) (hξ : ξ ∉ ArcNodes.major Q Q Y G) :
    ∃ d : ℕ, Q < d ∧ d ≤ Y/Q ∧ ∀ h k : ℤ, h ≠ 0 → 2*|h| ≤ (d:ℤ) →
      (G:ℤ) ≤ 2*(d:ℤ)*|h*(ξ.val:ℤ)-k*G| := by
  obtain ⟨d, hd, hdF, ⟨a, ha⟩, hmin, hsep⟩ :=
    GramShortReturn.exists_min (ξ.val:ℤ) hG (Nat.div_pos hQY hQ)
  refine ⟨d, ?_, hdF, hsep⟩
  by_contra! hdQ
  exact hξ (small_return_mem hG hQ hQY hd hdQ ((Nat.dvd_factorial hd hdQ).trans hfac)
    ξ a ha (center_coprime hd ha hmin))

end FiveCycle.GramMinorArc
end

/- Upstream section GramShortVector. -/
section
open scoped BigOperators Classical

namespace FiveCycle.GramShortVector

open MinorCase (Data)
open MinorMidpoint (Point Site grid res space)
open MinorMarkedGrid (s k)
open MinorLine (Vec dot det)
open MinorFrame (primitive)
open MinorTarget (width)
open MinorArray (Pick total)
open MinorMenu (drop)

def L (d : Data) : ℕ := 2^((d.y+4)/5)
def D (d : Data) : ℕ := 2^((7*d.y+9)/10)

variable {d : Data} {t : Point} {x : Site d}

theorem lower_return (ht : t ∈ grid (res d)) (hx : x ∈ space d t)
    (q : Pick d.I (width d.b+1)) (w : Vec) (hw : det x.2 w = 1)
    {j : ℕ} (hj : 0 < j) (hL : j ≤ L d) (a : ℤ) :
    let S := dot (s d) (k t) x.2
    let T := (total (drop x.1 q):ℤ)*dot (s d) (k t) w
    S < (D d:ℤ)*|(j:ℤ)*T-a*S| := by
  dsimp only
  have hq : (q,j) ∈ (MinorMenu.data 8000 d.b d.y x.1).picks :=
    Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨hj,hL⟩⟩
  have hlegal := (MinorAngleTest.legal d x).fst (q,j) hq
  change 0 < j*total (drop x.1 q) ∧ j*total (drop x.1 q) ≤ 2^MinorPower.n d.b at hlegal
  have hlt : (↑(j*total (drop x.1 q):ℕ):ℤ) < dot (s d) (k t) x.2 :=
    lt_of_le_of_lt (by exact_mod_cast hlegal.2) (MinorMarkedGrid.lower ht hx)
  obtain ⟨u,c,huc⟩ := MinorMarkedGrid.completion d t
  have hpass : MinorAngular.check 8000 d.b d.y (s d) (k t) x.1 x.2 :=
    (Finset.mem_filter.mp hx).2.2
  have hreject : ¬ MinorLine.Bad x.2 (s d) (k t) (j*total (drop x.1 q)) 1 (D d) :=
    hpass.1 (q,j) hq
  by_contra! hgood
  apply hreject
  apply (MinorLine.linear huc hw hlegal.1 hlt 1 (D d)).mpr
  exact ⟨a, by simpa only [Nat.cast_mul, Nat.cast_one, one_mul, mul_assoc] using hgood⟩

theorem exists_short (ht : t ∈ grid (res d)) (hx : x ∈ space d t)
    (q : Pick d.I (width d.b+1)) (w : Vec) (hw : det x.2 w = 1) :
    let Δ := total (drop x.1 q)
    let S := dot (s d) (k t) x.2
    let T := (Δ:ℤ)*dot (s d) (k t) w
    ∃ v : Vec, primitive v ∧ |v.2| ≤ (L d:ℤ) ∧
      S < (D d:ℤ)*(S*v.1+T*v.2) ∧ (L d:ℤ)*(S*v.1+T*v.2) ≤ S := by
  let S := dot (s d) (k t) x.2
  let T := (total (drop x.1 q):ℤ)*dot (s d) (k t) w
  change ∃ v : Vec, primitive v ∧ |v.2| ≤ (L d:ℤ) ∧
    S < (D d:ℤ)*(S*v.1+T*v.2) ∧ (L d:ℤ)*(S*v.1+T*v.2) ≤ S
  have hS : 0 < S := lt_of_le_of_lt (Nat.cast_nonneg _) (MinorMarkedGrid.lower ht hx)
  have hGS : (S.toNat:ℤ) = S := Int.toNat_of_nonneg hS.le
  have hG : 0 < S.toNat := by exact_mod_cast (show (0:ℤ) < S.toNat by rwa [hGS])
  have hL : 0 < L d := pow_pos (by decide : 0 < (2:ℕ)) _
  obtain ⟨j, hj, hjL, ⟨a, ha⟩, hmin, _⟩ :=
    GramShortReturn.exists_min T hG hL
  have hcop := GramMinorArc.center_coprime hj ha hmin
  let c := (a % (j:ℤ)).toNat
  have hJ : 0 < (j:ℤ) := by exact_mod_cast hj
  have hc : (c:ℤ) = a % (j:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hJ.ne')
  have hcg : Int.gcd (a % (j:ℤ)) (j:ℤ) = 1 := by
    rw [← hc]
    exact hcop
  have hap : a.natAbs.Coprime j := by
    rw [Int.gcd_emod] at hcg
    simpa only [Int.gcd_def, Int.natAbs_natCast] using hcg
  let r := (j:ℤ)*T-a*S
  have hrL : (L d:ℤ)*|r| ≤ S := by
    rwa [hGS] at ha
  have hrD : S < (D d:ℤ)*|r| := lower_return ht hx q w hw hj hjL a
  have hv₂ : |(j:ℤ)| ≤ (L d:ℤ) := by
    rw [abs_of_nonneg hJ.le]
    exact_mod_cast hjL
  by_cases hr : 0 ≤ r
  · refine ⟨(-a,(j:ℤ)), ?_, hv₂, ?_⟩
    · simpa only [primitive, Int.natAbs_neg, Int.natAbs_natCast] using hap
    · have he : S*(-a)+T*(j:ℤ) = r := by unfold r; ring
      rw [abs_of_nonneg hr] at hrL hrD
      exact ⟨by simpa only [he] using hrD, by simpa only [he] using hrL⟩
  · refine ⟨(a,-(j:ℤ)), ?_, by simpa only [abs_neg] using hv₂, ?_⟩
    · simpa only [primitive, Int.natAbs_neg, Int.natAbs_natCast] using hap
    · have he : S*a+T*(-(j:ℤ)) = -r := by unfold r; ring
      rw [abs_of_neg (lt_of_not_ge hr)] at hrL hrD
      exact ⟨by simpa only [he] using hrD, by simpa only [he] using hrL⟩

end FiveCycle.GramShortVector
end

/- Upstream section GramGridSize. -/
section
namespace FiveCycle.GramGridSize

open MinorCase (Data l)
open GramShortVector (L D)

private theorem b_large (d : Data) : 1 ≤ d.b := (by decide : 1 ≤ (2:ℕ)^28).trans d.hb

theorem parameters (d : Data) :
    l d+1 ≤ d.b ∧ d.y ≤ d.b ∧ 20 ≤ d.y ∧ L d * D d ≤ 2^d.y ∧
      d.b^65 ≤ L d ∧ d.b^64 ≤ 2^d.y := by
  obtain ⟨_, _, _, _, _, hn, _, _, _⟩ :=
    MinorPower.sizes ((by decide : (2:ℕ)^14 ≤ 2^28).trans d.hb)
  have hq : l d+1 ≤ d.b := by
    have hc := (MinorCase.len d).2
    omega
  have hyb : d.y ≤ d.b :=
    (Nat.le_of_add_right_le d.box.yhigh).trans
      ((Nat.le_self_pow (by decide : 4 ≠ 0) d.v).trans d.box.vlow)
  have hy20 : 20 ≤ d.y := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    exact (by decide : (2:ℕ)^20 ≤ 2^28).trans
      (d.hb.trans ((Nat.le_self_pow (by decide : 4500 ≠ 0) d.b).trans d.hY))
  have hLD : L d * D d ≤ 2^d.y := by
    rw [L, D, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hL : d.b^65 ≤ L d := by
    apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
    calc
      _ = d.b^325 := by rw [← pow_mul]
      _ ≤ d.b^4500 := Nat.pow_le_pow_right (b_large d) (by decide)
      _ ≤ 2^d.y := d.hY
      _ ≤ 2^(((d.y+4)/5)*5) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := by rw [pow_mul, L]
  exact ⟨hq, hyb, hy20, hLD, hL, (Nat.pow_le_pow_right (b_large d) (by decide : 64 ≤ 4500)).trans d.hY⟩

theorem log_bound (d : Data) {m : ℕ} (hlo : d.b^64 < m) (hhi : m ≤ 2^d.y/d.b^64) :
    1 + Real.log (m:ℝ) ≤ 2*(d.b:ℝ) := by
  have hm : 0 < m := (Nat.zero_le _).trans_lt hlo
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hM : (m:ℝ) ≤ (2:ℝ)^d.y := by
    exact_mod_cast hhi.trans (Nat.div_le_self (2^d.y) (d.b^64))
  have h := Real.log_le_log hmR hM
  rw [Real.log_pow] at h
  have hlog : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))
    norm_num at h ⊢
    exact h
  have hylog : (d.y:ℝ)*Real.log 2 ≤ d.y := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg d.y)
  have hyb : (d.y:ℝ) ≤ d.b := by exact_mod_cast (parameters d).2.1
  have hb : (1:ℝ) ≤ d.b := by exact_mod_cast b_large d
  linarith only [h, hylog, hyb, hb]

theorem minor_arc (d : Data) (ξ : ZMod (ArcTask.modulus d.b))
    (hξ : ξ ∉ MinorKernel.U d.b (2^d.y)) :
    ∃ m : ℕ, d.b^64 < m ∧ m ≤ 2^d.y/d.b^64 ∧
      ∀ h k : ℤ, h ≠ 0 → 2*|h| ≤ (m:ℤ) →
        (ArcTask.modulus d.b:ℤ) ≤ 2*(m:ℤ)*|h*(ξ.val:ℤ)-k*(ArcTask.modulus d.b:ℤ)| := by
  have hQ : 0 < d.b^64 := pow_pos (Nat.succ_le_iff.mp (b_large d)) _
  have hQY := (parameters d).2.2.2.2.2
  have hG : 0 < ArcTask.modulus d.b := Nat.pos_of_ne_zero (NeZero.ne _)
  have hfac : (d.b^64).factorial ∣ ArcTask.modulus d.b := by
    unfold ArcTask.modulus
    exact dvd_mul_left _ _
  exact GramMinorArc.bound hQ hQY hG hfac ξ hξ

end FiveCycle.GramGridSize
end

/- Upstream section GramPhysicalAxis. -/
section
open scoped Classical

namespace FiveCycle.GramPhysicalAxis

open MinorCase (Data)
open MinorMidpoint (Point Site grid res space)
open MinorMarkedGrid (s k)
open MinorLine (Vec det dot)
open MinorArray (Pick total)
open MinorTarget (width)
open MinorEdgeSpacing (height scaleY)
open GramBasis (num point)
open GramStrip (Base Axis)
open GramShortVector (L D)

private theorem axis_from_basis {b : Base} {z : Vec} (hz : z ∈ b.E)
    {w v r : Vec} (hw : det z w = 1) (hr : det v r = 1) :
    ∃ a : Axis b, a.W = point z w v.1 ((b.Δ:ℤ)*v.2) ∧ num b.Δ z a.W = v.2 := by
  let W := point z w v.1 ((b.Δ:ℤ)*v.2)
  let V := point z w r.1 ((b.Δ:ℤ)*r.2)
  have he : det W V = (b.Δ:ℤ) := calc
    _ = (b.Δ:ℤ)*det z w*det v r := by simp only [W, V, point, det]; ring
    _ = _ := by rw [hw, hr, mul_one, mul_one]
  have hdiv (x : Vec) (hx : x ∈ GramStrip.cols b) := (GramStrip.mem.mp hx).2.2 z hz
  let a : Axis b :=
    ⟨W,V,he,fun x hx => GramBasis.in_lattice (hdiv x hx) w v,
      fun x hx => GramBasis.in_lattice (hdiv x hx) w r⟩
  have hnum : det z W = (b.Δ:ℤ)*v.2 := calc
    _ = (b.Δ:ℤ)*v.2*det z w := by simp only [W, point, det]; ring
    _ = _ := by rw [hw, mul_one]
  refine ⟨a,rfl,?_⟩
  change num b.Δ z W = v.2
  rw [num, hnum, Int.mul_ediv_cancel_left _ (by exact_mod_cast b.hΔ.ne')]

private theorem height_eq (d : Data) (t : Point) (z : Vec) :
    height d t z = scaleY d t * ((dot (s d) (k t) z:ℝ)/(s d:ℝ)) := by
  have hs : 0 < s d := Nat.mul_pos (by decide) (MinorCenter.pos d)
  have hs' : 0 < (s d:ℝ) := by exact_mod_cast hs
  change scaleY d t * MinorMidpoint.tau z ((k t:ℝ)/(s d:ℝ)) = _
  rw [MinorCenter.dot_eq _ hs, mul_div_cancel_left₀ _ hs'.ne']

theorem exists_axis {d : Data} {t : Point} {x : Site d}
    (ht : t ∈ grid (res d)) (hx : x ∈ space d t)
    (q : Pick d.I (width d.b+1)) (b : Base)
    (hΔ : b.Δ = total (MinorMenu.drop x.1 q)) (hY : b.Y = 2^d.y)
    (hH : b.H = height d t) (hxe : x.2 ∈ b.E) :
    ∃ (a : Axis b) (α : ℝ), 0 < α ∧ α ≤ 1 ∧ (d.b:ℝ)^65 ≤ b.Y*α ∧
      α*(d.b:ℝ)^65 ≤ 1 ∧ b.H a.W = α*b.H x.2 ∧ |(num b.Δ x.2 a.W:ℝ)| ≤ b.Y*α := by
  obtain ⟨w, hw, _⟩ := MinorCompanion.exists_companion x.2 (MinorEdgeSpacing.prim hx)
  obtain ⟨v, hv, hv₂, hvlo, hvhi⟩ := GramShortVector.exists_short ht hx q w hw
  obtain ⟨r, hr, _⟩ := MinorCompanion.exists_companion v hv
  obtain ⟨a, haW, hanum⟩ := axis_from_basis hxe hw hr
  let S := dot (s d) (k t) x.2
  let T := (b.Δ:ℤ)*dot (s d) (k t) w
  let U := S*v.1+T*v.2
  let α := (U:ℝ)/(S:ℝ)
  have hs : 0 < S := (Nat.cast_nonneg _).trans_lt (MinorMarkedGrid.lower ht hx)
  have hs' : 0 < (S:ℝ) := by exact_mod_cast hs
  have hlo : (S:ℝ) < (D d:ℝ)*(U:ℝ) := by
    exact_mod_cast (show S < (D d:ℤ)*U by simpa only [U, S, T, hΔ] using hvlo)
  have hhi : (L d:ℝ)*(U:ℝ) ≤ S := by
    exact_mod_cast (show (L d:ℤ)*U ≤ S by simpa only [U, S, T, hΔ] using hvhi)
  have hαD : (1:ℝ) < (D d:ℝ)*α := by
    dsimp only [α]
    rw [← mul_div_assoc, lt_div_iff₀ hs', one_mul]
    exact hlo
  have hαL : (L d:ℝ)*α ≤ 1 := by
    dsimp only [α]
    rw [← mul_div_assoc, div_le_iff₀ hs', one_mul]
    exact hhi
  have ha : 0 < α := by
    by_contra! hn
    exact (not_le_of_gt hαD) ((mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hn).trans zero_le_one)
  have hL₁ : (1:ℝ) ≤ L d := by
    exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) : 1 ≤ L d)
  have ha₁ : α ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right hL₁ ha.le
    rw [one_mul] at hh
    exact hh.trans hαL
  obtain ⟨_, _, _, hLD, hL, _⟩ := GramGridSize.parameters d
  have hLD' : (L d:ℝ)*(D d:ℝ) ≤ b.Y := by rw [hY]; exact_mod_cast hLD
  have hL' : (d.b:ℝ)^65 ≤ L d := by exact_mod_cast hL
  have hLY : (L d:ℝ) ≤ b.Y*α := calc
    _ = (L d:ℝ)*1 := (mul_one _).symm
    _ ≤ (L d:ℝ)*((D d:ℝ)*α) := mul_le_mul_of_nonneg_left hαD.le (Nat.cast_nonneg _)
    _ = ((L d:ℝ)*(D d:ℝ))*α := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hLD' ha.le
  refine ⟨a,α,ha,ha₁,hL'.trans hLY,?_,?_,?_⟩
  · rw [mul_comm α]
    exact (mul_le_mul_of_nonneg_right hL' ha.le).trans hαL
  · have hdot : dot (s d) (k t) a.W = U := by
      rw [haW]
      simp only [dot, point, U, S, T]
      ring
    rw [hH, height_eq, height_eq, hdot]
    change scaleY d t * ((U:ℝ)/(s d:ℝ)) = α * (scaleY d t * ((S:ℝ)/(s d:ℝ)))
    dsimp only [α]
    have hp : 0 < s d := Nat.mul_pos (by decide) (MinorCenter.pos d)
    have hp' : 0 < (s d:ℝ) := by exact_mod_cast hp
    field_simp [hs'.ne', hp'.ne']
  · rw [hanum]
    exact (by exact_mod_cast hv₂ : |(v.2:ℝ)| ≤ (L d:ℝ)).trans hLY

end FiveCycle.GramPhysicalAxis
end
