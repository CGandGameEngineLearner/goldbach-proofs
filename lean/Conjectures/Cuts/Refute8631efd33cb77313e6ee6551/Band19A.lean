import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band18
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp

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


/- Upstream section MinorMask. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorMask

open FiveCycle.MinorCount FiveCycle.MinorKernel FiveCycle.MinorCell FiveCycle.MinorLayer FiveCycle.PairOverlap
variable {b N k v y L V : ℕ} {S T A : Finset ℕ} {D B : ℕ → ℝ}

set_option maxHeartbeats 850000 in
abbrev Mask := ℕ → ℕ → Pair → ℝ

set_option maxHeartbeats 850000 in
noncomputable def coeff (S T : Finset ℕ) (D B : ℕ → ℝ) (f : Mask) : Coeff :=
  fun a c z => ∑ p ∈ layer a c S T D B z, (wt D B p:ℂ) * (f a c p:ℂ)

set_option maxHeartbeats 850000 in
noncomputable def combine (b : ℕ) (f : ℕ → Mask) : Mask :=
  fun a c p => ∑ i ∈ Finset.range b, f i a c p

set_option maxHeartbeats 850000 in
def Cheap (b Y L V : ℕ) (A S T : Finset ℕ) (D B : ℕ → ℝ) (f : Mask) : Prop :=
  ∀ ac ∈ good A, ∀ z ∈ window Y,
    (∑ p ∈ layer ac.1 ac.2 S T D B z, |1 - f ac.1 ac.2 p|) ≤
      2*(L:ℝ)*V/Y/b^216

set_option maxHeartbeats 850000 in
def Cover (b Y L V : ℕ) (A S T : Finset ℕ) (D B : ℕ → ℝ) : Prop :=
  ∃ f : ℕ → Mask, Cheap b Y L V A S T D B (combine b f) ∧
    ∀ i ∈ Finset.range b, ‖MinorLayer.sum b Y A (coeff S T D B (f i))‖ ≤
      238*(L:ℝ)*V*Y/b^16

set_option maxHeartbeats 850000 in
theorem weight (h : Box b N k v y L V S T D B) {a c : ℕ} {z : ℤ} {p : Pair}
    (hp : p ∈ layer a c S T D B z) : |wt D B p| ≤ (b:ℝ)^8 := by
  obtain ⟨h1,h2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
  obtain ⟨hu,hn⟩ := Finset.mem_product.mp h1
  obtain ⟨hr,hs⟩ := Finset.mem_product.mp h2
  unfold wt
  rw [abs_mul,show (8:ℕ) = 4+4 by decide,pow_add]
  exact mul_le_mul (h.size _ hu _ hn) (h.size _ hr _ hs) (abs_nonneg _) (by positivity)

set_option maxHeartbeats 850000 in
theorem loss (h : Box b N k v y L V S T D B) (hb : 1 ≤ b)
    (ha : ∀ a ∈ A, 2^y ≤ a ∧ a < 2*2^y) {f : Mask}
    (hf : Cheap b (2^y) L V A S T D B f) :
    ‖MinorLayer.sum b (2^y) A (raw S T D B) -
      MinorLayer.sum b (2^y) A (coeff S T D B f)‖ ≤
        32*(L:ℝ)*V*(↑(2^y:ℕ):ℝ)/b^16 := by
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  let Y : ℝ := ↑(2^y:ℕ)
  have hY : 0 < Y := by unfold Y; positivity
  refine (MinorLayer.loss (E:=(b:ℝ)^8 * (2*(L:ℝ)*V/Y/b^216)) hb
    (by positivity) (MinorKernel.modulus h) ha (by positivity) ?_).trans_eq ?_
  · intro ac hac z hz
    unfold raw coeff
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left (hf ac hac z hz) (by positivity)))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp' => ?_
    rw [← mul_one_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,← Complex.ofReal_one,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (weight h hp') (abs_nonneg _)
  · change Y^2 * (16*(b:ℝ)^192 * (b^8*(2*L*V/Y/b^216))) = 32*L*V*Y/b^16
    field_simp
    ring

set_option maxHeartbeats 850000 in
theorem add (S T A : Finset ℕ) (D B : ℕ → ℝ) (b Y : ℕ) (f : ℕ → Mask) :
    MinorLayer.sum b Y A (coeff S T D B (combine b f)) =
    ∑ i ∈ Finset.range b, MinorLayer.sum b Y A (coeff S T D B (f i)) := by
  unfold MinorLayer.sum coeff combine
  rw [Finset.sum_comm (s:=Finset.range b)]
  refine Finset.sum_congr rfl fun ac _ => ?_
  rw [Finset.sum_comm (s:=Finset.range b)]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Complex.ofReal_sum,Finset.mul_sum]
  exact Finset.sum_comm

set_option maxHeartbeats 850000 in
theorem fee {X t : ℝ} (h : 32 ≤ t) (hx : 0 ≤ X) :
    32*X/t^16 + t*(238*X/t^16) ≤ X/t^10/4 := by
  have ht : 0 < t := by linarith
  have hh : 128 + t * 952 ≤ t^6 := by
    have hu : 1024 ≤ t^2 := by nlinarith
    have hp : t^3 ≤ t^6 := pow_le_pow_right₀ (by linarith) (by decide)
    nlinarith [mul_le_mul_of_nonneg_right hu ht.le]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hh hx]

set_option maxHeartbeats 850000 in
theorem minor (h : Box b N k v y L V S T D B) (hb : 32 ≤ b)
    (ha : ∀ a ∈ A, 2^y ≤ a ∧ a < 2*2^y) (hc : Cover b (2^y) L V A S T D B) :
    ArcTask.minor b N (2^y) A S T D B := by
  obtain ⟨f,hf,hs⟩ := hc
  let Y := (2:ℕ)^y
  let g := MinorLayer.sum b Y A (coeff S T D B (combine b f))
  have hg : ‖g‖ ≤ (b:ℝ) * (238*L*V*Y/b^16) := by
    unfold g
    rw [add]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hs).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  change ‖ArcSums.total (Finset.univ \ U b Y) Y (good A) S T D B‖ ≤ _
  rw [total_eq]
  refine (norm_le_norm_sub_add _ g).trans ((add_le_add (loss h (by omega) ha hf) hg).trans ?_)
  have hl : (L:ℝ)*V ≤ N := by exact_mod_cast h.high
  refine le_trans ?_ (show ((L:ℝ)*V*Y)/b^10/4 ≤ (N:ℝ)*Y/b^10/4 by gcongr)
  simpa only [mul_assoc] using fee (t:=(b:ℝ)) (X:=(L:ℝ)*V*Y)
    (by exact_mod_cast hb) (by positivity)

end FiveCycle.MinorMask
end

/- Upstream section MinorEnd. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorEnd

open FiveCycle.MinorCount FiveCycle.MinorCell FiveCycle.MinorProbe
variable {b N k v y L V a c : ℕ} {S T : Finset ℕ} {D B : ℕ → ℝ} {z : ℤ}

set_option maxHeartbeats 850000 in
abbrev EndTest := ℕ → ℕ → Prop

set_option maxHeartbeats 850000 in
def Price (E : Finset Pair) (x s : Pair → ℕ) (W : ℕ) (C : ℝ) : Prop :=
  ∀ j A Q : ℕ, 0 < j → j ≤ W → 0 < Q →
    (∑ p ∈ E, if Bad j A Q (x p) (s p) then (1:ℝ) else 0) ≤ C * (4*A/Q)

set_option maxHeartbeats 850000 in
def Allowed (b W : ℕ) (f : EndTest) : Prop :=
  ∀ E x s C, 0 ≤ C → Price E x s W C →
    (∑ p ∈ E, if f (x p) (s p) then (0:ℝ) else 1) ≤ C/(b:ℝ)^218

set_option maxHeartbeats 850000 in
theorem swap (a c : ℕ) (S T : Finset ℕ) (D B : ℕ → ℝ) (z : ℤ)
    (F : Pair → ℝ) :
    (∑ p ∈ layer a c S T D B z, F p.swap) =
      ∑ p ∈ layer c a S T D B (-z), F p := by
  have he (a c : ℕ) (z : ℤ) (p : Pair) (hp : p ∈ layer a c S T D B z) :
      p.swap ∈ layer c a S T D B (-z) := by
    obtain ⟨h0,h1,h2⟩ := Finset.mem_filter.mp hp
    obtain ⟨h3,h4⟩ := Finset.mem_product.mp h0
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h4,h3⟩,?_,?_⟩
    · simpa only [wt,Prod.fst_swap,Prod.snd_swap,mul_comm] using h1
    rw [← h2]
    simp only [det,ArcGate.t,Prod.fst_swap,Prod.snd_swap,neg_sub]
  exact Finset.sum_bij' (fun p _ => p.swap) (fun p _ => p.swap)
    (he a c z) (fun p hp => by simpa only [neg_neg] using he c a (-z) p hp)
    (fun p _ => rfl) (fun p _ => rfl) (fun p _ => rfl)

set_option maxHeartbeats 850000 in
theorem left (h : Box b N k v y L V S T D B)
    (ha : 1 < a) (ha' : a < 2*2^y) (ha0 : 2^y ≤ a) (hc : 0 < c) (hc' : c < 2*2^y)
    (hac : a.Coprime c) (hz : |z| ≤ (↑(2^y:ℕ):ℤ)) (Δ : ℕ) :
    Price (layer a c S T D B z) (fun p => Δ*c*p.1.1) (fun p => p.2.2)
      (2^v) (2*(L:ℝ)*V/↑(2^y:ℕ)) := by
  intro j A Q hj hj' hQ
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,div_mul_div_comm,
    le_div_iff₀ (by positivity)]
  have he := MinorProbeCount.card (A:=A) h ha ha' ha0 hc hc' hac hz hj hj' hQ Δ
  refine le_trans (b:=(8:ℝ)*L*V*A) ?_ (by exact le_of_eq (by ring))
  exact_mod_cast he

set_option maxHeartbeats 850000 in
theorem right (h : Box b N k v y L V S T D B)
    (ha : 0 < a) (ha' : a < 2*2^y) (hc : 1 < c) (hc' : c < 2*2^y) (hc0 : 2^y ≤ c)
    (hac : a.Coprime c) (hz : |z| ≤ (↑(2^y:ℕ):ℤ)) (Δ : ℕ) :
    Price (layer a c S T D B z) (fun p => Δ*a*p.2.1) (fun p => p.1.2)
      (2^v) (2*(L:ℝ)*V/↑(2^y:ℕ)) := by
  intro j A Q hj hj' hQ
  have hl := left h hc hc' hc0 ha ha' hac.symm (z:=-z) (by rwa [abs_neg]) Δ j A Q hj hj' hQ
  exact (swap a c S T D B z (fun p => if Bad j A Q (Δ*a*p.1.1) p.2.2 then 1 else 0)).le.trans hl

set_option maxHeartbeats 850000 in
theorem apply_end {E : Finset Pair} {x s u n : Pair → ℕ} {C : ℝ} {f g : EndTest}
    (hC : 0 ≤ C) (hf : Allowed b v f) (hg : Allowed b v g)
    (hl : Price E x s v C) (hr : Price E u n v C) :
    (∑ p ∈ E, if f (x p) (s p) ∧ g (u p) (n p) then (0:ℝ) else 1) ≤
      2 * (C/(b:ℝ)^218) := by
  rw [two_mul]
  refine le_trans ?_ (add_le_add (hf _ _ _ _ hC hl) (hg _ _ _ _ hC hr))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ => by split_ifs <;> simp_all

end FiveCycle.MinorEnd
end

/- Upstream section MinorAverage. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorAverage

open FiveCycle.MinorCount FiveCycle.MinorEnd
variable {ι : Type} [Fintype ι] {b : ℕ}

set_option maxHeartbeats 850000 in
set_option maxRecDepth 20000 in
noncomputable def kept (μ : ι → ℝ) (accept : ι → Prop) (pass : ι → Pair → Prop)
    (p : Pair) : ℝ := ∑ i, if accept i ∧ pass i p then μ i else 0

set_option maxHeartbeats 850000 in
set_option maxRecDepth 20000 in
theorem loss {μ : ι → ℝ} {accept : ι → Prop} {pass : ι → Pair → Prop}
    {E : Finset Pair} {C : ℝ} (hb : 2 ≤ b) (hC : (E.card:ℝ) ≤ C)
    (hμ : ∀ i, 0 ≤ μ i) (h1 : ∑ i, μ i = 1)
    (hbad : (∑ i, if accept i then 0 else μ i) ≤ 1/(b:ℝ)^218)
    (hend : ∀ i, accept i → (∑ p ∈ E, if pass i p then (0:ℝ) else 1) ≤
      2 * (C/(b:ℝ)^218)) :
    (∑ p ∈ E, |1-kept μ accept pass p|) ≤ C/(b:ℝ)^216 := by
  have hc : 0 ≤ C := (Nat.cast_nonneg _).trans hC
  have he (p : Pair) : |1-kept μ accept pass p| =
      ∑ i, if accept i ∧ pass i p then 0 else μ i := by
    have hh : kept μ accept pass p + (∑ i, if accept i ∧ pass i p then 0 else μ i) = 1 := by
      unfold kept
      rw [← Finset.sum_add_distrib,← h1]
      exact Finset.sum_congr rfl fun i _ => by split <;> simp
    rw [show 1-kept μ accept pass p = _ from sub_eq_of_eq_add' hh.symm,
      abs_of_nonneg (Finset.sum_nonneg fun i _ => by split; exact le_rfl; exact hμ i)]
  simp_rw [he]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ i, ((if accept i then 0 else μ i)*C + μ i*(2*(C/(b:ℝ)^218))) := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : accept i
      · simp only [hi,true_and,ite_true,zero_mul,zero_add]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (hend i hi) (hμ i))
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun p _ => by split <;> simp
      simp only [hi,false_and,ite_false,Finset.sum_const,nsmul_eq_mul]
      rw [mul_comm (μ i) C]
      exact (mul_le_mul_of_nonneg_right hC (hμ i)).trans
        (le_add_of_nonneg_right (mul_nonneg (hμ i) (by positivity)))
    _ ≤ (1/(b:ℝ)^218)*C + 2*(C/(b:ℝ)^218) := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,h1,one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hbad hc) le_rfl
    _ ≤ _ := by
      have hp : (0:ℝ) < b := by positivity
      have hh : 2 ≤ (b:ℝ) := by exact_mod_cast hb
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right (show (3:ℝ) ≤ (b:ℝ)^2 by nlinarith) hc]

set_option maxHeartbeats 850000 in
set_option maxRecDepth 20000 in
theorem budget {J m : ℕ} (hj : 3*J ≤ b) (hm : m ≤ b) (hb : 2 ≤ b) :
    (J:ℝ)*(m^2+2*m)/(b:ℝ)^222 ≤ 1/(b:ℝ)^218 := by
  have hj' : 3*(J:ℝ) ≤ b := by exact_mod_cast hj
  have hm' : (m:ℝ) ≤ b := by exact_mod_cast hm
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have ht : (m:ℝ)^2+2*m ≤ 3*(b:ℝ)^2 := by nlinarith
  have hp : (0:ℝ) < b := by positivity
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg J),
    mul_le_mul_of_nonneg_right hj' (sq_nonneg (b:ℝ)),
    pow_le_pow_right₀ (show (1:ℝ) ≤ b by linarith) (by decide : 3 ≤ 4)]

end FiveCycle.MinorAverage
end

/- Upstream section MinorFill. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorFill

open FiveCycle.MinorArray FiveCycle.MinorEnd FiveCycle.MinorCount FiveCycle.MinorCell FiveCycle.TagChoice
open FiveCycle.PairTags FiveCycle.BandFamily
variable {J b N k v y L V m : ℕ} {I S T : Finset ℕ} {P : ℕ → Finset ℕ} {D B : ℕ → ℝ}

set_option maxHeartbeats 850000 in
abbrev Tests (I : Finset ℕ) (P : ℕ → Finset ℕ) (m : ℕ) := Arr I P m → EndTest

set_option maxHeartbeats 850000 in
def pass (F : Tests I P (m+1)) (q : Pick I (m+1)) (X : Arr I P m)
    (f g : Tags I P) (p : Pair) : Prop :=
  F (fill q X g) (total X * product g * p.1.1) p.2.2 ∧
  F (fill q X f) (total X * product f * p.2.1) p.1.2

set_option maxHeartbeats 850000 in
def Safe (F : Tests I P m) (b W : ℕ) :=
  ∀ X, MinorArray.Unique X → Allowed b W (F X)

set_option maxHeartbeats 850000 in
theorem select (ha : (tags I P y).Nonempty) :
    ∃ r : ℕ → Tags I P, ∀ a ∈ tags I P y, product (r a) = a := by
  obtain ⟨z,hz⟩ := ha
  obtain ⟨g,_,_⟩ := Finset.mem_image.mp hz
  have he (a : ℕ) : ∃ f : Tags I P, a ∈ tags I P y → product f = a := by
    by_cases h : a ∈ tags I P y
    · obtain ⟨f,_,hf⟩ := Finset.mem_image.mp h
      exact ⟨f,fun _ => hf⟩
    exact ⟨g,fun h' => (h h').elim⟩
  choose r hr using he
  exact ⟨r,hr⟩

set_option maxHeartbeats 850000 in
theorem valid (h : Box b N k v y L V S T D B) {F : Tests I P (m+1)}
    (hF : Safe F b (2^v)) (q : Pick I (m+1)) (X : Arr I P m) (f g : Tags I P)
    (hf : MinorArray.Unique (fill q X f)) (hg : MinorArray.Unique (fill q X g))
    (hf' : 1 < product f) (hg' : 1 < product g)
    (ha : 2^y ≤ product f ∧ product f < 2*2^y)
    (hc : 2^y ≤ product g ∧ product g < 2*2^y) (hac : (product f).Coprime (product g))
    {z : ℤ} (hz : |z| ≤ (↑(2^y:ℕ):ℤ)) :
    (∑ p ∈ layer (product f) (product g) S T D B z,
      if pass F q X f g p then (0:ℝ) else 1) ≤ 2*((2*(L:ℝ)*V/↑(2^y:ℕ))/(b:ℝ)^218) := by
  refine le_trans ?_ (apply_end (by positivity) (hF _ hg) (hF _ hf)
    (left h hf' ha.2 ha.1 (by omega) hc.2 hac hz (total X))
    (right h (by omega) ha.2 hg' hc.2 hc.1 hac hz (total X)))
  refine Finset.sum_le_sum fun p _ => ?_
  unfold pass
  split_ifs <;> exact le_rfl

set_option maxHeartbeats 850000 in
theorem large (h : Box b N k v y L V S T D B) (hb : 1 ≤ b) : 1 < 2^y := by
  have hy : 0 < y := by
    have hh := h.ylow
    by_contra! hz
    rw [show y = 0 by omega] at hh
    simp at hh
    omega
  exact one_lt_pow₀ (by decide : 1 < (2:ℕ)) hy.ne'

end FiveCycle.MinorFill
end

/- Upstream section MinorPad. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorPad

open FiveCycle.MinorArray FiveCycle.MinorEnd FiveCycle.MinorCount FiveCycle.MinorCell FiveCycle.TagChoice
open FiveCycle.PairTags FiveCycle.BandFamily FiveCycle.MinorFill FiveCycle.MinorAverage
open FiveCycle.MinorProb (prob Valid)
variable {J b N k v y L V m : ℕ} {I S T : Finset ℕ} {P : ℕ → Finset ℕ} {D B : ℕ → ℝ}

set_option maxHeartbeats 850000 in
abbrev Draw (I : Finset ℕ) (P : ℕ → Finset ℕ) (m : ℕ) := Pick I (m+1) × Arr I P m

set_option maxHeartbeats 850000 in
noncomputable def μ (z : Draw I P m) := prob z.2 / (↑(m+1:ℕ):ℝ)^I.card

set_option maxHeartbeats 850000 in
def accept (f g : Tags I P) (z : Draw I P m) := Valid z.2 f g

set_option maxHeartbeats 850000 in
def test (F : Tests I P (m+1)) (f g : Tags I P) (z : Draw I P m) := pass F z.1 z.2 f g

set_option maxHeartbeats 850000 in
theorem uniform (u : Arr I P m → ℝ) :
    (∑ z : Draw I P m, u z.2 / (↑(m+1:ℕ):ℝ)^I.card) = ∑ X, u X := by
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.sum_div]
  simp only [Pick,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Nat.cast_pow]
  exact mul_div_cancel₀ _ (by positivity)

set_option maxHeartbeats 850000 in
theorem mass (hf : Family J b I P) (m : ℕ) :
    (∑ z : Draw I P m, μ z) = 1 :=
  (uniform prob).trans (MinorProb.mass hf m)

set_option maxHeartbeats 850000 in
theorem failure (hf : Family J b I P) (hj : 3*J ≤ b) (hb : 2 ≤ b) (hm : m ≤ b)
    (hp : ∀ i ∈ I, ∀ p ∈ P i, b^222 ≤ p) (f g : Tags I P) :
    (∑ z : Draw I P m, if accept f g z then 0 else μ z) ≤ 1/(b:ℝ)^218 := by
  have he := uniform (m:=m) (fun X => if Valid X f g then 0 else prob X)
  have he' : (∑ z : Draw I P m, if accept f g z then 0 else μ z) =
      ∑ X : Arr I P m, if Valid X f g then 0 else prob X := by
    refine Eq.trans ?_ he
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold μ accept
    split <;> simp
  rw [he']
  refine (MinorProb.loss hf (one_le_pow₀ (by omega : 1 ≤ b)) hp f g).trans ?_
  rw [Nat.cast_pow]
  exact budget hj hm hb

set_option maxHeartbeats 850000 in
theorem cost (h : Box b N k v y L V S T D B) (hf : Family J b I P)
    (hj : 3*J ≤ b) (hb : 2 ≤ b) (hm : m ≤ b)
    (hp : ∀ i ∈ I, ∀ p ∈ P i, b^222 ≤ p) {F : Tests I P (m+1)}
    (hF : Safe F b (2^v)) (f g : Tags I P)
    (ha : 2^y ≤ product f ∧ product f < 2*2^y)
    (hc : 2^y ≤ product g ∧ product g < 2*2^y) (hac : (product f).Coprime (product g))
    {z : ℤ} (hz : |z| ≤ (↑(2^y:ℕ):ℤ)) :
    (∑ p ∈ layer (product f) (product g) S T D B z,
      |1 - kept μ (accept f g) (test F f g) p|) ≤ 2*(L:ℝ)*V/↑(2^y:ℕ)/(b:ℝ)^216 := by
  have hY := large h (by omega)
  have hA := hY.trans_le ha.1
  have hC := hY.trans_le hc.1
  refine MinorAverage.loss hb ?_ ?_ (mass hf m) (failure hf hj hb hm hp f g) ?_
  · rw [le_div_iff₀ (by positivity)]
    rw [mul_assoc (2:ℝ)]
    exact_mod_cast count h hA ha.2 ha.1 (by omega) hc.2 hac hz
  · intro w
    have hv : 0 ≤ MinorProb.V I P :=
      Finset.prod_nonneg fun i hi => zero_le_one.trans (hf.size i hi).1
    unfold μ prob
    positivity
  intro w hw
  obtain ⟨hu,h1,h2⟩ := hw
  exact valid h hF w.1 w.2 f g ((unique_fill _ _ _).mpr ⟨hu,h1⟩)
    ((unique_fill _ _ _).mpr ⟨hu,h2⟩) hA hC ha hc hac hz

end FiveCycle.MinorPad
end

/- Upstream section BandBudget. -/
section
open Filter

namespace FiveCycle.BandBudget

set_option maxHeartbeats 650000 in
private theorem eventually_pow (c k : ℕ) : ∀ᶠ n : ℕ in atTop, c * (n + 8)^k ≤ 2^n := by
  let C : ℕ := c * 9^k
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 2)).const_mul
    (C : ℝ)
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop (1:ℕ),
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn h
  change (C : ℝ) * ((n:ℝ)^k / 2^n) < 1 at h
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at h
  calc
    _ ≤ c * (9*n)^k := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k)
    _ = C * n^k := by
      change c * (9*n)^k = c * 9^k * n^k
      rw [mul_pow, mul_assoc]
    _ ≤ _ := by exact_mod_cast h.le

set_option maxHeartbeats 650000 in
theorem eventual (K : ℕ) : ∀ᶠ b : ℕ in atTop,
    2 * (BandGrid.g K b + 8)^K ≤ b ∧
      K * (BandGrid.g K b + 8) ≤ 2^(Nat.log 2 b / 100) := by
  obtain ⟨t, ht⟩ := eventually_atTop.1 ((eventually_pow 2 K).and (eventually_pow K 1))
  filter_upwards [BandGrid.grows K t, eventually_ge_atTop (1:ℕ)] with b htb hb
  let g := BandGrid.g K b
  let v := Nat.log 2 b
  have hg : g ≤ v / 100 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 100)).mpr
    calc
      _ ≤ g * (100 * (60*K + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ v := Nat.div_mul_le_self _ _
  have hg_exp : (2:ℕ)^g ≤ 2^(v / 100) := Nat.pow_le_pow_right (by decide) hg
  have hExp : (2:ℕ)^(v / 100) ≤ b :=
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.div_le_self v 100)).trans
      (Nat.pow_log_le_self 2 (show b ≠ 0 by omega))
  obtain ⟨hpow, hsum⟩ := ht g htb
  refine ⟨hpow.trans (hg_exp.trans hExp), ?_⟩
  exact (by simpa only [pow_one] using hsum : K * (g + 8) ≤ (2:ℕ)^g).trans hg_exp

end FiveCycle.BandBudget
end

/- Upstream section BandMass. -/
section
open scoped BigOperators
open FiveCycle.BandFamily FiveCycle.BandGrid FiveCycle.MarkHarmonic

namespace FiveCycle.BandMass

set_option maxHeartbeats 650000 in
theorem bounds {K b : ℕ} {I : Finset ℕ} {P : ℕ → Finset ℕ}
    (h : Family K b I P) (hprod : 2 * (g K b + 8)^K ≤ b)
    (hsum : K * (g K b + 8) ≤ 2^(Nat.log 2 b / 100)) :
    1 ≤ (∏ i ∈ I, mass (P i)) ∧
      (∏ i ∈ I, mass (P i)) ≤ (b : ℝ) * Real.log 2 ∧
      (∑ i ∈ I, mass (P i)) ≤ (2 : ℝ)^(Nat.log 2 b / 100) := by
  let B : ℝ := ((g K b + 8 : ℕ) : ℝ)
  have hm (i : ℕ) (hi : i ∈ I) : mass (P i) ≤ B := by
    simpa only [B, Nat.cast_add, Nat.cast_ofNat] using (h.size i hi).2
  have hprod' : 2 * B^K ≤ (b : ℝ) := by
    simpa only [B, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      (Nat.cast_le (α := ℝ)).mpr hprod
  have hsum' : (K : ℝ) * B ≤ (2 : ℝ)^(Nat.log 2 b / 100) := by
    simpa only [B, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      (Nat.cast_le (α := ℝ)).mpr hsum
  refine ⟨Finset.one_le_prod₀ (fun i hi => (h.size i hi).1), ?_, ?_⟩
  · calc
      _ ≤ ∏ _i ∈ I, B :=
        Finset.prod_le_prod₀ (fun i hi => zero_le_one.trans (h.size i hi).1) hm
      _ = B^K := by rw [Finset.prod_const, h.card]
      _ ≤ (b : ℝ) * (1/2) := by linarith only [hprod']
      _ ≤ (b : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left MarkRatio.log_two_limits.1 (Nat.cast_nonneg _)
  · calc
      _ ≤ ∑ _i ∈ I, B := Finset.sum_le_sum hm
      _ = (K : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul, h.card]
      _ ≤ _ := hsum'

end FiveCycle.BandMass
end

/- Upstream section MinorBand. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.BandGrid FiveCycle.BandFamily

namespace FiveCycle.MinorBand

set_option maxHeartbeats 850000 in
def R (J b : ℕ) (I : Finset ℕ) := ∑ i ∈ I, hi J b i

set_option maxHeartbeats 850000 in
theorem bounds {J b : ℕ} {I : Finset ℕ} {P : ℕ → Finset ℕ}
    (hb : 0 < b) (hg : 1 ≤ g J b) (h : Family J b I P) : (R J b I)^8 ≤ J^8*b := by
  by_cases hI : I.Nonempty
  · let S := I.image (hi J b)
    have hS : S.Nonempty := hI.image _
    let Q := S.max' hS
    have hQmem : Q ∈ I.image (hi J b) := Finset.max'_mem S hS
    obtain ⟨i, hiI, hiQ⟩ := Finset.mem_image.mp hQmem
    have hij := Nat.le_of_lt_succ (Finset.mem_range.mp (h.small hiI))
    have hQ : Q^8 ≤ b := by
      change hi J b i = Q at hiQ
      rw [← hiQ]
      exact (limits hb hg hij).2.1
    have hR : R J b I ≤ J*Q := calc
      _ ≤ ∑ _i ∈ I, Q := Finset.sum_le_sum fun r hr =>
        Finset.le_max' S _ (Finset.mem_image.mpr ⟨r, hr, rfl⟩)
      _ = _ := by simp [h.card]
    calc
      _ ≤ (J*Q)^8 := Nat.pow_le_pow_left hR _
      _ = J^8*Q^8 := mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ hQ
  · have he : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
    simp [R, he]

set_option maxHeartbeats 850000 in
theorem product (J : ℕ) : ∀ᶠ b : ℕ in atTop, ∀ I P, Family J b I P →
    (∏ i ∈ I, MarkHarmonic.mass (P i)) ≤ (b : ℝ) := by
  filter_upwards [BandBudget.eventual J] with b hb
  intro I P h
  exact (BandMass.bounds h hb.1 hb.2).2.1.trans
    (mul_le_of_le_one_right (Nat.cast_nonneg _) MarkRatio.log_two_limits.2)

set_option maxHeartbeats 850000 in
private theorem band_member {J b i p : ℕ} {I : Finset ℕ} {P : ℕ → Finset ℕ}
    (h : Family J b I P) (hiI : i ∈ I) (hp : p ∈ P i) :
    p.Prime ∧ (2 : ℕ)^(lo J b i) < p ∧ p ≤ (2 : ℕ)^(hi J b i) := by
  obtain ⟨hx, hprime⟩ := Finset.mem_filter.mp (h.band i hiI hp)
  exact ⟨hprime, Finset.mem_Ioc.mp hx⟩

set_option maxHeartbeats 850000 in
theorem prime_lower (J C : ℕ) : ∀ᶠ b : ℕ in atTop, ∀ I P, Family J b I P →
    ∀ i ∈ I, ∀ p ∈ P i, p.Prime ∧ b^C < p := by
  filter_upwards [BandGrid.grows J (10*C+4)] with b hb
  intro I P h i hiI p hp
  have hmem := band_member h hiI hp
  exact ⟨hmem.1, (BandSize.lower (K := J) (b := b) (C := C) hb i).2.trans_lt hmem.2.1⟩

set_option maxHeartbeats 850000 in
theorem tags_lower (J C : ℕ) (hJ : 1 ≤ J) : ∀ᶠ b : ℕ in atTop, ∀ I P, Family J b I P →
    ∀ y : ℕ, (PairTags.tags I P y).Nonempty → b^C ≤ 2^y := by
  filter_upwards [BandGrid.grows J (10*C+4)] with b hb
  intro I P h y hy
  obtain ⟨a, ha⟩ := hy
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ha
  have hlog := (Finset.mem_filter.mp hf).2
  have hI : I.Nonempty := Finset.card_pos.mp (by rw [h.card]; exact hJ)
  obtain ⟨i, hiI⟩ := hI
  let ix : ↥I := ⟨i, hiI⟩
  have hpos := TagChoice.positive (fun i hiI p hp => (band_member h hiI hp).1) f
  have hle : (f ix).val ≤ TagChoice.product f :=
    Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem (fun j => (f j).val) (Finset.mem_univ ix))
  have hlo : (2 : ℕ)^(lo J b i) ≤ TagChoice.product f :=
    (band_member h hiI (f ix).property).2.1.le.trans hle
  have hyLo := Nat.le_log_of_pow_le (by decide : 1 < 2) hlo
  rw [hlog] at hyLo
  exact (BandSize.lower (K := J) (b := b) (C := C) hb i).2.trans (Nat.pow_le_pow_right (by decide) hyLo)

end FiveCycle.MinorBand
end

/- Upstream section MinorPieces. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorPieces

open FiveCycle.MinorArray FiveCycle.MinorFill FiveCycle.MinorPad FiveCycle.MinorCell FiveCycle.MinorMask
open FiveCycle.MinorAverage FiveCycle.TagChoice FiveCycle.PairTags FiveCycle.BandFamily FiveCycle.BandGrid
variable {J b N k v y L V m : ℕ} {I S T : Finset ℕ} {P : ℕ → Finset ℕ} {D B : ℕ → ℝ}

set_option maxHeartbeats 850000 in
noncomputable def piece (F : Tests I P (m+1)) (r : ℕ → Tags I P) (i : ℕ) : Mask :=
  fun a c p => ∑ z : Draw I P m,
    if Nat.log 2 (total z.2) = i then
      if accept (r a) (r c) z ∧ test F (r a) (r c) z p then μ z else 0
    else 0

set_option maxHeartbeats 850000 in
theorem size (hf : Family J b I P) (X : Arr I P m) :
    0 < total X ∧ total X ≤ 2^(m * MinorBand.R J b I) := by
  have he (f : Tags I P) : product f ≤ 2^(MinorBand.R J b I) := by
    rw [← extend_prod,MinorBand.R,← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod' fun i hi' =>
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hf.band i hi' (extend_mem f i hi'))).1).2
  have hp (f : Tags I P) : 0 < product f :=
    TagChoice.positive (fun i hi' p hp' => (Finset.mem_filter.mp (hf.band i hi' hp')).2) f
  refine ⟨Finset.prod_pos fun i _ => hp (X i),?_⟩
  refine (Finset.prod_le_prod' (fun i _ => he (X i))).trans_eq ?_
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul,mul_comm]

set_option maxHeartbeats 850000 in
theorem split (hf : Family J b I P) (hm : m*MinorBand.R J b I < b)
    (F : Tests I P (m+1)) (r : ℕ → Tags I P) (a c : ℕ) (p : MinorCount.Pair) :
    combine b (piece F r) a c p =
      kept μ (accept (r a) (r c)) (test F (r a) (r c)) p := by
  unfold combine piece kept
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hi : Nat.log 2 (total z.2) < b := Nat.log_lt_of_lt_pow
    (size hf z.2).1.ne' ((size hf z.2).2.trans_lt (Nat.pow_lt_pow_right (by decide) hm))
  rw [Finset.sum_ite_eq,if_pos (Finset.mem_range.mpr hi)]

set_option maxHeartbeats 850000 in
theorem cheap (h : Box b N k v y L V S T D B) (hf : Family J b I P)
    (hj : 3*J ≤ b) (hb : 2 ≤ b) (hm : m ≤ b) (ht : m*MinorBand.R J b I < b)
    (hp : ∀ i ∈ I, ∀ p ∈ P i, b^222 ≤ p) {F : Tests I P (m+1)}
    (hF : Safe F b (2^v)) (hg : 244 ≤ g J b) {r : ℕ → Tags I P}
    (hr : ∀ a ∈ tags I P y, product (r a) = a) :
    Cheap b (2^y) L V (tags I P y) S T D B (combine b (piece F r)) := by
  intro ac hac z hz
  obtain ⟨hac',hcop⟩ := Finset.mem_filter.mp hac
  obtain ⟨h0,h1⟩ := Finset.mem_product.mp hac'
  have ha := PairTags.bounds hf hg y _ h0
  have hc := PairTags.bounds hf hg y _ h1
  have hh := cost h hf hj hb hm hp hF (r ac.1) (r ac.2)
    (by rw [hr _ h0]; exact ⟨ha.2.1,ha.2.2.1⟩)
    (by rw [hr _ h1]; exact ⟨hc.2.1,hc.2.2.1⟩)
    (by rwa [hr _ h0,hr _ h1]) (abs_le.mpr (Finset.mem_Icc.mp hz))
  rw [hr _ h0,hr _ h1] at hh
  simp only [split hf ht]
  exact hh

end FiveCycle.MinorPieces
end

/- Upstream section MinorPlace. -/
section
open scoped Classical
open FiveCycle.BandFamily FiveCycle.MinorArray FiveCycle.MinorRoot FiveCycle.MinorFrame FiveCycle.MinorVertex

namespace FiveCycle.MinorPlace

set_option maxHeartbeats 850000 in
abbrev Place (I : Finset ℕ) (P : ℕ → Finset ℕ) (m : ℕ) :=
  Arr I P m × MinorLine.Vec

set_option maxHeartbeats 850000 in
noncomputable def clip (Z : ℕ) : Finset MinorLine.Vec :=
  Finset.Icc (-(Z:ℤ)) (Z:ℤ) ×ˢ Finset.Icc (-(Z:ℤ)) (Z:ℤ)

variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {m : ℕ}

set_option maxHeartbeats 850000 in
def encode (g : Root) (x : Vertex I P m) : Place I P m :=
  (x.1, back g ((pos x).1,(pos x).2))

set_option maxHeartbeats 850000 in
def decode (g : Root) (a : Place I P m) : Vertex I P m :=
  (a.1, (act g a.2).1.toNat / total a.1, (act g a.2).2.toNat)

set_option maxHeartbeats 850000 in
noncomputable def places (I : Finset ℕ) (P : ℕ → Finset ℕ) (m U L V Z : ℕ) (g : Root) :
    Finset (Place I P m) :=
  (Finset.univ ×ˢ clip Z).filter fun a =>
    MinorArray.Unique a.1 ∧ primitive a.2 ∧
      (U:ℤ) ≤ (act g a.2).1 ∧ (act g a.2).1 ≤ ↑(16*U:ℕ) ∧
      (V:ℤ) < (act g a.2).2 ∧ (act g a.2).2 ≤ ↑(2*V:ℕ) ∧
      ↑(total a.1 * L:ℕ) < (act g a.2).1 ∧ (act g a.2).1 ≤ ↑(total a.1 * (2*L):ℕ) ∧
      (total a.1:ℤ) ∣ (act g a.2).1

variable {J b U L V Z : ℕ} {g : Root}

set_option maxHeartbeats 850000 in
theorem decode_encode (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    (hf : Family J b I P) (x : Vertex I P m) : decode g (encode g x) = x := by
  simp only [decode, encode, act_back hU hV hg, pos, Int.toNat_natCast,
    Nat.mul_div_cancel_left x.2.1 (MinorPieces.size hf x.1).1]

set_option maxHeartbeats 850000 in
theorem encode_mem (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    (hf : Family J b I P) {x : Vertex I P m} (hx : x ∈ vertices I P m U L V)
    (hclip : (encode g x).2 ∈ clip Z) : encode g x ∈ places I P m U L V Z g := by
  obtain ⟨hb, hu, hc, hlow, hhigh⟩ := Finset.mem_filter.mp hx
  obtain ⟨huL, hsV⟩ := Finset.mem_product.mp (Finset.mem_product.mp hb).2
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp huL
  obtain ⟨hslo, hshi⟩ := Finset.mem_Ioc.mp hsV
  have he : act g (encode g x).2 = (((pos x).1 : ℤ), ((pos x).2 : ℤ)) := act_back hU hV hg _
  have hprim : primitive (encode g x).2 := by
    apply (primitive_act hU hV hg _).mp
    rw [he]
    simpa only [primitive, Int.natAbs_natCast] using hc
  have hl : total x.1*L < (pos x).1 :=
    Nat.mul_lt_mul_of_pos_left hlo (MinorPieces.size hf x.1).1
  have hh : (pos x).1 ≤ total x.1*(2*L) := Nat.mul_le_mul_left _ hhi
  have hd : total x.1 ∣ (pos x).1 := dvd_mul_right _ _
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hclip⟩, ?_⟩
  rw [he]
  exact ⟨hu, hprim, Int.ofNat_le.mpr hlow, Int.ofNat_le.mpr hhigh,
    Int.ofNat_lt.mpr hslo, Int.ofNat_le.mpr hshi, Int.ofNat_lt.mpr hl,
    Int.ofNat_le.mpr hh, Int.natCast_dvd_natCast.mpr hd⟩

set_option maxHeartbeats 850000 in
private theorem decode_pos {a : Place I P m} (ha : a ∈ places I P m U L V Z g) :
    (((pos (decode g a)).1 : ℤ), ((pos (decode g a)).2 : ℤ)) = act g a.2 := by
  obtain ⟨_, _, _, hu, _, hv, _, _, _, hdvd⟩ := Finset.mem_filter.mp ha
  let z := act g a.2
  have h₁ : (z.1.toNat : ℤ) = z.1 := Int.toNat_of_nonneg ((Int.natCast_nonneg U).trans hu)
  have h₂ : (z.2.toNat : ℤ) = z.2 := Int.toNat_of_nonneg ((Int.natCast_nonneg V).trans hv.le)
  have hd : total a.1 ∣ z.1.toNat := by
    apply Int.natCast_dvd_natCast.mp
    rw [h₁]
    exact hdvd
  apply Prod.ext
  · change ((total a.1*(z.1.toNat/total a.1):ℕ):ℤ) = z.1
    rw [Nat.mul_div_cancel' hd, h₁]
  · exact h₂

set_option maxHeartbeats 850000 in
theorem decode_mem (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    (hf : Family J b I P) {a : Place I P m} (ha : a ∈ places I P m U L V Z g) :
    decode g a ∈ vertices I P m U L V := by
  obtain ⟨_, hu, hp, hlow, hhigh, hslo, hshi, hlonglo, hlonghi, _⟩ := Finset.mem_filter.mp ha
  let x := decode g a
  have he := decode_pos ha
  have he₁ : ((pos x).1 : ℤ) = (act g a.2).1 := congrArg Prod.fst he
  have he₂ : ((pos x).2 : ℤ) = (act g a.2).2 := congrArg Prod.snd he
  have hp' : primitive (((pos x).1 : ℤ), ((pos x).2 : ℤ)) := by
    rw [he]
    exact (primitive_act hU hV hg _).mpr hp
  have hc : (pos x).1.Coprime (pos x).2 := by
    simpa only [primitive, Int.natAbs_natCast] using hp'
  have hu₁ : U ≤ (pos x).1 := by
    exact_mod_cast (show (U:ℤ) ≤ ((pos x).1:ℤ) by rwa [he₁])
  have hu₂ : (pos x).1 ≤ 16*U := by
    exact_mod_cast (show ((pos x).1:ℤ) ≤ ↑(16*U:ℕ) by rwa [he₁])
  have hs₁ : V < x.2.2 := by
    exact_mod_cast (show (V:ℤ) < ((pos x).2:ℤ) by rwa [he₂])
  have hs₂ : x.2.2 ≤ 2*V := by
    exact_mod_cast (show ((pos x).2:ℤ) ≤ ↑(2*V:ℕ) by rwa [he₂])
  have hl₁ : total a.1*L < total a.1*x.2.1 := by
    exact_mod_cast (show ↑(total a.1*L:ℕ) < ((pos x).1:ℤ) by rwa [he₁])
  have hl₂ : total a.1*x.2.1 ≤ total a.1*(2*L) := by
    exact_mod_cast (show ((pos x).1:ℤ) ≤ ↑(total a.1*(2*L):ℕ) by rwa [he₁])
  have hl : L < x.2.1 := Nat.lt_of_mul_lt_mul_left hl₁
  have hh : x.2.1 ≤ 2*L := Nat.le_of_mul_le_mul_left hl₂ (MinorPieces.size hf a.1).1
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
      ⟨Finset.mem_Ioc.mpr ⟨hl, hh⟩, Finset.mem_Ioc.mpr ⟨hs₁, hs₂⟩⟩⟩,
      hu, hc, hu₁, hu₂⟩

set_option maxHeartbeats 850000 in
theorem encode_decode (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V)
    {a : Place I P m} (ha : a ∈ places I P m U L V Z g) :
    encode g (decode g a) = a := by
  refine Prod.ext rfl ?_
  exact (congrArg (back g) (decode_pos ha)).trans (back_act hU hV hg a.2)

end FiveCycle.MinorPlace
end

/- Upstream section GramStrip. -/
section
open scoped BigOperators Classical

namespace FiveCycle.GramStrip

open MinorLine GramBasis

set_option maxHeartbeats 850000 in
structure Base where
  E : Finset Vec
  Δ : ℕ
  Y : ℕ
  Z : ℕ
  H : Vec → ℝ
  hΔ : 0 < Δ
  linear : ∀ u v i j, H (point u v i j) = i*H u+j*H v
  clip : ∀ x ∈ E, x ∈ MinorPlace.clip Z
  short : ∀ x ∈ E, 1 < H x ∧ H x ≤ 2
  dvd : ∀ x ∈ E, ∀ y ∈ E, (Δ:ℤ) ∣ det x y

set_option maxHeartbeats 850000 in
noncomputable def cols (b : Base) := (MinorPlace.clip b.Z).filter fun z =>
  (1 < b.H z ∧ b.H z ≤ 2) ∧ ∀ x ∈ b.E, (b.Δ:ℤ) ∣ det x z

set_option maxHeartbeats 850000 in
structure Axis (b : Base) where
  W : Vec
  V : Vec
  eq : det W V = (b.Δ:ℤ)
  left : ∀ z ∈ cols b, (b.Δ:ℤ) ∣ det W z
  right : ∀ z ∈ cols b, (b.Δ:ℤ) ∣ det V z

variable {b : Base} {x y z : Vec}

set_option maxHeartbeats 850000 in
theorem mem : z ∈ cols b ↔ z ∈ MinorPlace.clip b.Z ∧
    (1 < b.H z ∧ b.H z ≤ 2) ∧ ∀ x ∈ b.E, (b.Δ:ℤ) ∣ det x z := Finset.mem_filter

set_option maxHeartbeats 850000 in
theorem reverse {D : ℕ} (h : (D:ℤ) ∣ det x y) : (D:ℤ) ∣ det y x := by
  rw [show det y x = -det x y by unfold det; ring]
  exact dvd_neg.mpr h

set_option maxHeartbeats 850000 in
theorem extend (b : Base) : b.E ⊆ cols b := fun z hz =>
  mem.mpr ⟨b.clip z hz,b.short z hz,fun x hx => b.dvd x hx z hz⟩

set_option maxHeartbeats 850000 in
def col (a : Axis b) (z : Vec) := num b.Δ a.W z
set_option maxHeartbeats 850000 in
def idx (a : Axis b) (z : Vec) := num b.Δ z a.V
set_option maxHeartbeats 850000 in
def slope (a : Axis b) (x y : Vec) := col a y-col a x
set_option maxHeartbeats 850000 in
def pt (a : Axis b) (i j : ℤ) := point a.W a.V i j

set_option maxHeartbeats 850000 in
theorem recover (a : Axis b) (hz : z ∈ cols b) : pt a (idx a z) (col a z) = z :=
  reconstruct b.hΔ a.eq (reverse (a.right z hz)) (a.left z hz)

set_option maxHeartbeats 850000 in
theorem affine (a : Axis b) (hx : x ∈ b.E) (i j : ℤ) :
    num b.Δ x (pt a i j) = -col a x*i+j*num b.Δ x a.V := by
  have h := extend b hx
  rw [pt,point_num b.hΔ (reverse (a.left x h)) (reverse (a.right x h)),
    neg_num b.hΔ (a.left x h),mul_comm i]
  rfl

set_option maxHeartbeats 850000 in
theorem key (a : Axis b) (i j : ℤ) : idx a (pt a i j) = i ∧ col a (pt a i j) = j :=
  ⟨first_point b.hΔ a.eq i j,second_point b.hΔ a.eq i j⟩

set_option maxHeartbeats 850000 in
theorem unique (a : Axis b) (hx : x ∈ cols b) (hy : y ∈ cols b)
    (hi : idx a x = idx a y) (hj : col a x = col a y) : x = y :=
  (recover a hx).symm.trans (by rw [hi,hj,recover a hy])

end FiveCycle.GramStrip
end

/- Upstream section GramProjection. -/
section
open scoped BigOperators Classical

namespace FiveCycle.GramProjection

open MinorLine GramBasis GramStrip
variable {b : Base} {x y z : Vec}

variable {α : ℝ}

set_option maxHeartbeats 850000 in
theorem identity (a : Axis b) (hx : x ∈ b.E) (hz : z ∈ cols b) :
    b.H x * col a z - col a x * b.H z = b.H a.W * num b.Δ x z := by
  have he (u : Vec) (hu : u ∈ cols b) :
      b.H u = idx a u*b.H a.W+col a u*b.H a.V := by
    rw [← b.linear]
    exact congrArg b.H (recover a hu).symm
  have ht : num b.Δ x z = -col a x*idx a z+col a z*idx a x :=
    (congrArg (num b.Δ x) (recover a hz).symm).trans (affine a hx _ _)
  rw [ht,he x (extend b hx),he z hz]
  push_cast
  ring

set_option maxHeartbeats 850000 in
theorem bound (a : Axis b) (hx : x ∈ b.E) (hz : z ∈ cols b)
    (ha : 0 < α) (hw : b.H a.W = α*b.H x) (ht : |(num b.Δ x a.W:ℝ)| ≤ b.Y*α) :
    |(col a z:ℝ)| ≤ α*|(num b.Δ x z:ℝ)|+2*(b.Y:ℝ)*α := by
  have h1 := (b.short x hx).1
  have hp := zero_lt_one.trans h1
  have hj : |(col a x:ℝ)| ≤ b.Y*α := by
    rw [neg_num b.hΔ (a.left x (extend b hx)),Int.cast_neg,abs_neg] at ht
    exact ht
  obtain ⟨hz1,hz2⟩ := (GramStrip.mem.mp hz).2.1
  have he := identity a hx hz
  rw [hw,sub_eq_iff_eq_add] at he
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp,← abs_mul,he,abs_of_pos hp]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos ha,abs_of_pos hp,abs_mul,
    abs_of_pos (zero_lt_one.trans hz1),mul_add,mul_left_comm (b.H x) α]
  apply add_le_add
  · exact le_of_eq (mul_assoc _ _ _)
  · calc
      _ ≤ b.Y*α*2 := mul_le_mul hj hz2 (zero_lt_one.trans hz1).le (by positivity)
      _ = 2*(b.Y:ℝ)*α := by ring
      _ ≤ _ := le_mul_of_one_le_left (by positivity) h1.le

end FiveCycle.GramProjection
end

/- Upstream section GramConvex. -/
section
open scoped BigOperators

namespace FiveCycle.GramConvex

def Between (E : Finset ℤ) : Prop :=
  ∀ a ∈ E, ∀ b ∈ E, ∀ n : ℤ, a ≤ n → n ≤ b → n ∈ E

theorem sum_range {E : Finset ℤ} (hE : Between E) (f : ℤ → ℂ) :
    ∃ a : ℤ, (∑ i ∈ E, f i) = ∑ k ∈ Finset.range E.card, f (a+(k:ℤ)) := by
  by_cases h : E.Nonempty
  · let a := E.min' h
    let b := E.max' h
    have he : E = Finset.Icc a b := by
      ext n
      rw [Finset.mem_Icc]
      exact ⟨fun hn => ⟨Finset.min'_le E _ hn, Finset.le_max' E _ hn⟩,
        fun hn => hE a (Finset.min'_mem E h) b (Finset.max'_mem E h) n hn.1 hn.2⟩
    refine ⟨a, ?_⟩
    rw [he, Int.card_Icc, Int.Icc_eq_finset_map, Finset.sum_map]
    simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
  · refine ⟨0, ?_⟩
    simp only [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty,
      Finset.range_zero, Finset.sum_empty]

theorem int_abs (m c : ℤ) {Z a n b : ℤ} (han : a ≤ n) (hnb : n ≤ b)
    (ha : |m*a+c| ≤ Z) (hb : |m*b+c| ≤ Z) : |m*n+c| ≤ Z := by
  rw [abs_le] at ha hb ⊢
  by_cases hm : 0 ≤ m
  · exact ⟨ha.1.trans (add_le_add_left (mul_le_mul_of_nonneg_left han hm) c),
      (add_le_add_left (mul_le_mul_of_nonneg_left hnb hm) c).trans hb.2⟩
  · have hm' : m ≤ 0 := (lt_of_not_ge hm).le
    exact ⟨hb.1.trans (add_le_add_left (mul_le_mul_of_nonpos_left hnb hm') c),
      (add_le_add_left (mul_le_mul_of_nonpos_left han hm') c).trans ha.2⟩

theorem real_Ioc (m c : ℝ) {a n b : ℤ} (han : a ≤ n) (hnb : n ≤ b)
    (ha : 1 < m*(a:ℝ)+c ∧ m*(a:ℝ)+c ≤ 2) (hb : 1 < m*(b:ℝ)+c ∧ m*(b:ℝ)+c ≤ 2) :
    1 < m*(n:ℝ)+c ∧ m*(n:ℝ)+c ≤ 2 := by
  have han' : (a:ℝ) ≤ n := by exact_mod_cast han
  have hnb' : (n:ℝ) ≤ b := by exact_mod_cast hnb
  by_cases hm : 0 ≤ m
  · exact ⟨ha.1.trans_le (add_le_add_left (mul_le_mul_of_nonneg_left han' hm) c),
      (add_le_add_left (mul_le_mul_of_nonneg_left hnb' hm) c).trans hb.2⟩
  · have hm' : m ≤ 0 := (lt_of_not_ge hm).le
    exact ⟨hb.1.trans_le (add_le_add_left (mul_le_mul_of_nonpos_left hnb' hm') c),
      (add_le_add_left (mul_le_mul_of_nonpos_left han' hm') c).trans ha.2⟩

end FiveCycle.GramConvex
end

/- Upstream section GramCuts. -/
section
open scoped BigOperators Classical

namespace FiveCycle.GramCuts

open MinorLine GramBasis GramStrip
variable {b : Base} {x y z : Vec}

set_option maxHeartbeats 850000 in
def close (b : Base) (x z : Vec) := |num b.Δ x z| ≤ (b.Y:ℤ)
set_option maxHeartbeats 850000 in
noncomputable def both (b : Base) (x y : Vec) :=
  (cols b).filter fun z => close b x z ∧ close b y z

set_option maxHeartbeats 850000 in
noncomputable def slice (a : Axis b) (x y : Vec) (j : ℤ) :=
  (both b x y).filter fun z => col a z = j

set_option maxHeartbeats 850000 in
noncomputable def keys (a : Axis b) (x y : Vec) (j : ℤ) :=
  (slice a x y j).image (idx a)

variable {a : Axis b} {i j : ℤ}

set_option maxHeartbeats 850000 in
theorem mem_slice : z ∈ slice a x y j ↔
    (z ∈ cols b ∧ close b x z ∧ close b y z) ∧ col a z = j := by
  simp only [slice,both,Finset.mem_filter]

set_option maxHeartbeats 850000 in
theorem mem_keys : i ∈ keys a x y j ↔ pt a i j ∈ cols b ∧
    close b x (pt a i j) ∧ close b y (pt a i j) := by
  constructor
  · intro hi
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨h,hj⟩ := mem_slice.mp hz
    rw [← hj,recover a h.1]
    exact h
  · intro h
    exact Finset.mem_image.mpr ⟨_,mem_slice.mpr ⟨h,(key a i j).2⟩,(key a i j).1⟩

set_option maxHeartbeats 850000 in
private theorem along (a : Axis b) (hx : x ∈ b.E) (j : ℤ) {l n r : ℤ}
    (hl : l ≤ n) (hr : n ≤ r) (h1 : close b x (pt a l j))
    (h2 : close b x (pt a r j)) : close b x (pt a n j) := by
  simp only [close,affine a hx] at h1 h2 ⊢
  exact GramConvex.int_abs _ _ hl hr h1 h2

set_option maxHeartbeats 850000 in
private theorem inside (a : Axis b) (j : ℤ) {l n r : ℤ}
    (hl : l ≤ n) (hr : n ≤ r) (h1 : pt a l j ∈ cols b)
    (h2 : pt a r j ∈ cols b) : pt a n j ∈ cols b := by
  obtain ⟨hc,hs,_⟩ := GramStrip.mem.mp h1
  obtain ⟨hc',hs',_⟩ := GramStrip.mem.mp h2
  apply GramStrip.mem.mpr
  refine ⟨?_,?_,?_⟩
  · simp only [MinorPlace.clip,Finset.mem_product,Finset.mem_Icc,← abs_le,pt,point] at hc hc' ⊢
    rw [mul_comm l a.W.1,mul_comm l a.W.2] at hc
    rw [mul_comm r a.W.1,mul_comm r a.W.2] at hc'
    rw [mul_comm n a.W.1,mul_comm n a.W.2]
    exact ⟨GramConvex.int_abs _ _ hl hr hc.1 hc'.1,GramConvex.int_abs _ _ hl hr hc.2 hc'.2⟩
  · simp only [pt,b.linear] at hs hs' ⊢
    rw [mul_comm (l:ℝ) (b.H a.W)] at hs
    rw [mul_comm (r:ℝ) (b.H a.W)] at hs'
    rw [mul_comm (n:ℝ) (b.H a.W)]
    exact GramConvex.real_Ioc _ _ hl hr hs hs'
  · intro u hu
    obtain ⟨p,hp⟩ := GramStrip.reverse (a.left u (extend b hu))
    obtain ⟨q,hq⟩ := GramStrip.reverse (a.right u (extend b hu))
    use n*p+j*q
    simp only [pt,point,det] at hp hq ⊢
    linear_combination n*hp+j*hq

set_option maxHeartbeats 850000 in
theorem between (a : Axis b) (hx : x ∈ b.E) (hy : y ∈ b.E) (j : ℤ) :
    GramConvex.Between (keys a x y j) := by
  intro l hl r hr n h1 h2
  obtain ⟨hc,hs,ht⟩ := mem_keys.mp hl
  obtain ⟨hc',hs',ht'⟩ := mem_keys.mp hr
  exact mem_keys.mpr ⟨inside a j h1 h2 hc hc',along a hx j h1 h2 hs hs',
    along a hy j h1 h2 ht ht'⟩

end FiveCycle.GramCuts
end

/- Upstream section GramProgression. -/
section
open scoped BigOperators Classical

namespace FiveCycle.GramProgression

variable {G : ℕ} [NeZero G]

set_option maxHeartbeats 850000 in
noncomputable def phase (ξ : ZMod G) (h : ℤ) := ZMod.stdAddChar (ξ*(h:ZMod G))
set_option maxHeartbeats 850000 in
def rem (ξ : ZMod G) (h : ℤ) := (ξ*(h:ZMod G)).valMinAbs
set_option maxHeartbeats 850000 in
def bin (d : ℕ) (ξ : ZMod G) (h : ℤ) := 2*d*(rem ξ h).natAbs / G
set_option maxHeartbeats 850000 in
noncomputable def fee (d : ℕ) (A : ℝ) (j : ℕ) := if j = 0 then A else (d:ℝ)/j

set_option maxHeartbeats 850000 in
theorem norm_phase (ξ : ZMod G) (h : ℤ) : ‖phase ξ h‖ = 1 := ArcOrtho.norm_char _

set_option maxHeartbeats 850000 in
theorem norm_sum (ξ : ZMod G) (h a : ℤ) (M : ℕ) :
    ‖∑ j ∈ Finset.range M, phase ξ (a+h*j)‖ =
    ‖∑ j ∈ Finset.range M,
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*(((rem ξ h:ℝ)/G:ℝ):ℂ)*(j:ℂ))‖ := by
  have he (j : ℕ) : phase ξ (a+h*j) = phase ξ a *
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*(((rem ξ h:ℝ)/G:ℝ):ℂ)*(j:ℂ)) := by
    unfold phase
    rw [Int.cast_add,mul_add,AddChar.map_add_eq_mul]
    congr 1
    have hj : ξ*((↑(h*j:ℤ)):ZMod G) = (↑(rem ξ h*j:ℤ):ZMod G) := by
      rw [Int.cast_mul,← mul_assoc,Int.cast_mul,rem,ZMod.coe_valMinAbs]
    rw [hj,ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  simp_rw [he]
  rw [← Finset.mul_sum,norm_mul,norm_phase,one_mul]

set_option maxHeartbeats 850000 in
theorem weighted (ξ : ZMod G) (h a : ℤ) (M : ℕ) :
    2*((rem ξ h).natAbs:ℝ)*‖∑ j ∈ Finset.range M, phase ξ (a+h*j)‖ ≤ (G:ℝ) := by
  have hG : 0 < (G:ℝ) := by exact_mod_cast NeZero.pos G
  have he : |(rem ξ h:ℝ)/G| = ((rem ξ h).natAbs:ℝ)/G := by
    rw [abs_div, abs_of_pos hG,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
  have ht : |(rem ξ h:ℝ)/G| ≤ 1/2 := by
    rw [he,div_le_div_iff₀ hG (by norm_num : (0:ℝ)<2),one_mul]
    exact_mod_cast Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mp
      (ZMod.natAbs_valMinAbs_le (ξ*(h:ZMod G)))
  have hh := ArcSin.weighted ht M
  rw [he,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hG,one_mul] at hh
  rw [norm_sum]
  exact hh

set_option maxHeartbeats 850000 in
theorem bound {A : ℝ} {M : ℕ} (hM : (M:ℝ) ≤ A) (d : ℕ) (ξ : ZMod G) (h a : ℤ) :
    ‖∑ j ∈ Finset.range M, phase ξ (a+h*j)‖ ≤ fee d A (bin d ξ h) := by
  unfold fee
  split
  · rw [norm_sum]
    exact (ArcSin.length _ _).trans hM
  next hj =>
    have hG : 0 < (G:ℝ) := by exact_mod_cast NeZero.pos G
    have hb : (bin d ξ h:ℝ)*G ≤ 2*(d:ℝ)*(rem ξ h).natAbs := by
      exact_mod_cast Nat.div_mul_le_self (2*d*(rem ξ h).natAbs) G
    apply (le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj))).mpr
    apply le_of_mul_le_mul_right _ hG
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans ?_
    rw [show 2*(d:ℝ)*(rem ξ h).natAbs = (d:ℝ)*(2*(rem ξ h).natAbs) by ring,
        mul_left_comm,mul_comm _ (2*_:ℝ)]
    exact mul_le_mul_of_nonneg_left (weighted ξ h a M) (Nat.cast_nonneg _)

end FiveCycle.GramProgression
end

/- Upstream section GramSlicePhase. -/
section
open scoped BigOperators Classical

namespace FiveCycle.GramSlicePhase

open MinorLine GramBasis GramStrip
variable {b : Base} {x y z : Vec}

open FiveCycle.GramProgression FiveCycle.GramCuts
open scoped ComplexConjugate
variable {G : ℕ} [NeZero G]

set_option maxHeartbeats 850000 in
noncomputable def K (b : Base) (ξ : ZMod G) (x y : Vec) :=
  if close b x y then phase ξ (num b.Δ x y) else 0

set_option maxHeartbeats 850000 in
noncomputable def corr (b : Base) (ξ : ZMod G) (x y : Vec) :=
  ∑ z ∈ cols b, K b ξ x z * conj (K b ξ y z)

set_option maxHeartbeats 850000 in
noncomputable def piece (a : Axis b) (ξ : ZMod G) (x y : Vec) (j : ℤ) :=
  ∑ z ∈ slice a x y j, phase ξ (num b.Δ x z-num b.Δ y z)

set_option maxHeartbeats 850000 in
theorem corr_eq (b : Base) (ξ : ZMod G) (x y : Vec) :
    corr b ξ x y = ∑ z ∈ both b x y, phase ξ (num b.Δ x z-num b.Δ y z) := by
  rw [corr,both,Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hx : close b x z
  · by_cases hy : close b y z
    · simp only [K,if_pos hx,if_pos hy,if_pos (And.intro hx hy),phase,Int.cast_sub,mul_sub]
      rw [sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_inv,AddChar.inv_apply_eq_conj]
    · simp [K,hy]
  · simp [K,hx]

set_option maxHeartbeats 850000 in
theorem split_sum (a : Axis b) (ξ : ZMod G) (x y : Vec) :
    corr b ξ x y = ∑ j ∈ (both b x y).image (col a), piece a ξ x y j := by
  have hm : Set.MapsTo (col a) (both b x y) ((both b x y).image (col a)) :=
    fun _ h => Finset.mem_image_of_mem _ h
  rw [corr_eq]
  exact (Finset.sum_fiberwise_of_maps_to hm (fun z =>
    phase ξ (num b.Δ x z-num b.Δ y z))).symm

set_option maxHeartbeats 850000 in
theorem progression (a : Axis b) (ξ : ZMod G) (hx : x ∈ b.E) (hy : y ∈ b.E) (j : ℤ) :
    ∃ c : ℤ, piece a ξ x y j =
      ∑ i ∈ Finset.range (keys a x y j).card, phase ξ (c+GramStrip.slope a x y*i) := by
  let C := j*num b.Δ x a.V-j*num b.Δ y a.V
  let f (i : ℤ) := phase ξ (C+GramStrip.slope a x y*i)
  have hf : piece a ξ x y j = ∑ i ∈ keys a x y j, f i := by
    refine Finset.sum_bij' (fun z _ => idx a z) (fun i _ => pt a i j) ?_ ?_ ?_ ?_ ?_
    · exact fun _ h => Finset.mem_image_of_mem _ h
    · exact fun i hi => mem_slice.mpr ⟨mem_keys.mp hi,(key a i j).2⟩
    · intro z hz
      obtain ⟨h,hj⟩ := mem_slice.mp hz
      rw [← hj,recover a h.1]
    · exact fun i _ => (key a i j).1
    · intro z hz
      obtain ⟨h,hj⟩ := mem_slice.mp hz
      have he : z = pt a (idx a z) j := by rw [← hj,recover a h.1]
      unfold f
      apply congrArg (phase ξ)
      conv_lhs => rw [he,affine a hx,affine a hy]
      unfold C GramStrip.slope
      ring
  obtain ⟨l,hl⟩ := GramConvex.sum_range (between a hx hy j) f
  refine ⟨C+GramStrip.slope a x y*l,?_⟩
  rw [hf,hl]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold f
  apply congrArg (phase ξ)
  ring

end FiveCycle.GramSlicePhase
end

/- Upstream section GramIntervals. -/
section
open scoped BigOperators Classical

namespace FiveCycle.GramIntervals

theorem card_diameter (E : Finset ℤ) {R : ℝ} (hR : 0 ≤ R)
    (hdiam : ∀ x ∈ E, ∀ y ∈ E, |(x:ℝ)-y| ≤ R) :
    (E.card:ℝ) ≤ R+1 := by
  by_cases he : E.Nonempty
  · let a := E.min' he
    let b := E.max' he
    have ha : a ∈ E := Finset.min'_mem E he
    have hb : b ∈ E := Finset.max'_mem E he
    have hab : a ≤ b := Finset.min'_le E _ hb
    have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
    have hba := hdiam b hb a ha
    rw [abs_of_nonneg (sub_nonneg.mpr hab')] at hba
    have hsub : E ⊆ Finset.Icc a b := fun z hz =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le E _ hz, Finset.le_max' E _ hz⟩
    have hcard : ((Finset.Icc a b).card:ℤ) = b+1-a :=
      Int.card_Icc_of_le a b (by omega)
    calc
      _ ≤ ((Finset.Icc a b).card:ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (b:ℝ)+1-a := by exact_mod_cast hcard
      _ ≤ _ := by linarith only [hba]
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty, Nat.cast_zero]
    linarith only [hR]

theorem bound {d : ℕ} (hd : 2 ≤ d) {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B)
    (E : Finset ℤ) (hdiam : ∀ x ∈ E, ∀ y ∈ E, |(x:ℝ)-y| ≤ R) (f : ℤ → ℝ)
    (h : ∀ T : Finset ℤ, T ⊆ E → (∀ x ∈ T, ∀ y ∈ T, 2*|x-y| ≤ (d:ℤ)) →
      (∑ x ∈ T, f x) ≤ B) :
    (∑ x ∈ E, f x) ≤ (1+2*R/(d:ℝ))*B := by
  have hd₀ : 0 < d := by omega
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd₀
  by_cases he : E.Nonempty
  · let a := E.min' he
    let b := E.max' he
    let n (x : ℤ) := (x-a).toNat
    let key (x : ℤ) := 2*n x/d
    let K := Finset.range (key b+1)
    have ha : a ∈ E := Finset.min'_mem E he
    have hb : b ∈ E := Finset.max'_mem E he
    have hn (x : ℤ) (hx : x ∈ E) : (n x:ℤ) = x-a :=
      Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.min'_le E _ hx))
    have hm : Set.MapsTo key E K := by
      intro x hx
      apply Finset.mem_range.mpr
      apply Nat.lt_succ_of_le
      apply Nat.div_le_div_right
      apply Nat.mul_le_mul_left
      have hxb := Finset.le_max' E _ hx
      have hl : (n x:ℤ) ≤ (n b:ℤ) := by rw [hn x hx, hn b hb]; omega
      exact_mod_cast hl
    have hwindow (x : ℤ) : key x*d ≤ 2*n x ∧ 2*n x < key x*d+d := by
      refine ⟨Nat.div_mul_le_self _ _, ?_⟩
      have hr := Nat.mod_lt (2*n x) hd₀
      have hs := Nat.mod_add_div (2*n x) d
      change (2*n x) % d + d*key x = 2*n x at hs
      rw [Nat.mul_comm d (key x)] at hs
      omega
    have hw (x : ℤ) (hx : x ∈ E) :
        (key x:ℤ)*(d:ℤ) ≤ 2*(x-a) ∧ 2*(x-a) < (key x:ℤ)*(d:ℤ)+d := by
      rw [← hn x hx]
      exact_mod_cast hwindow x
    have hsmall (k : ℕ) (x y : ℤ) (hx : x ∈ E.filter fun z => key z = k)
        (hy : y ∈ E.filter fun z => key z = k) : 2*|x-y| ≤ (d:ℤ) := by
      obtain ⟨hx, hkx⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy, hky⟩ := Finset.mem_filter.mp hy
      have hxw := hw x hx
      have hyw := hw y hy
      rw [hkx] at hxw
      rw [hky] at hyw
      rw [← abs_of_nonneg (show (0:ℤ) ≤ 2 by decide), ← abs_mul, abs_le]
      omega
    have hnb : (n b:ℝ) ≤ R := by
      have heq : (n b:ℝ) = (b:ℝ)-a := by exact_mod_cast hn b hb
      have hab : (a:ℝ) ≤ b := by exact_mod_cast Finset.min'_le E _ hb
      simpa only [heq, abs_of_nonneg (sub_nonneg.mpr hab)] using hdiam b hb a ha
    have hkey : (key b:ℝ) ≤ 2*R/(d:ℝ) := by
      apply (le_div_iff₀ hdR).mpr
      have hh : (key b:ℝ)*(d:ℝ) ≤ 2*(n b:ℝ) := by exact_mod_cast (hwindow b).1
      exact hh.trans (mul_le_mul_of_nonneg_left hnb zero_le_two)
    have hcard : (K.card:ℝ) ≤ 1+2*R/(d:ℝ) := by
      rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
      linarith only [hkey]
    calc
      _ = ∑ k ∈ K, ∑ x ∈ E.filter (fun x => key x = k), f x :=
        (Finset.sum_fiberwise_of_maps_to hm f).symm
      _ ≤ ∑ _k ∈ K, B := Finset.sum_le_sum fun k _ =>
        h _ (Finset.filter_subset _ _) fun x hx y hy => hsmall k x y hx hy
      _ = (K.card:ℝ)*B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hB
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty]
    exact mul_nonneg (add_nonneg zero_le_one (div_nonneg (mul_nonneg zero_le_two hR) hdR.le)) hB

end FiveCycle.GramIntervals
end

/- Upstream section GramLayerSize. -/
section
open scoped Classical

namespace FiveCycle.GramLayerSize

open GramStrip (Base Axis cols pt col idx)
open MinorLine (Vec)

variable {b : Base} {α : ℝ}

theorem keys (a : Axis b) (ha : 0 < α) (hu : α ≤ 1) (hw : α ≤ b.H a.W)
    (j : ℤ) (E : Finset ℤ) (hE : ∀ i ∈ E, pt a i j ∈ cols b) :
    (E.card:ℝ) ≤ 2/α := by
  have hf (i : ℤ) : b.H (pt a i j) = (i:ℝ)*b.H a.W+(j:ℝ)*b.H a.V :=
    b.linear a.W a.V i j
  have hdiam (i : ℤ) (hi : i ∈ E) (k : ℤ) (hk : k ∈ E) :
      |(i:ℝ)-k| ≤ 1/α := by
    obtain ⟨hi₁, hi₂⟩ := (GramStrip.mem.mp (hE i hi)).2.1
    obtain ⟨hk₁, hk₂⟩ := (GramStrip.mem.mp (hE k hk)).2.1
    have hshort : |b.H (pt a i j)-b.H (pt a k j)| ≤ 1 :=
      abs_le.mpr ⟨by linarith only [hi₁, hk₂], by linarith only [hi₂, hk₁]⟩
    have he : b.H (pt a i j)-b.H (pt a k j) = ((i:ℝ)-k)*b.H a.W := by
      rw [hf, hf]
      ring
    rw [he, abs_mul, abs_of_pos (ha.trans_le hw)] at hshort
    exact (le_div_iff₀ ha).mpr
      ((mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans hshort)
  calc
    _ ≤ 1/α+1 := GramIntervals.card_diameter E (div_nonneg zero_le_one ha.le) hdiam
    _ ≤ 2/α := by
      apply (le_div_iff₀ ha).mpr
      rw [add_mul, div_mul_cancel₀ _ ha.ne', one_mul]
      linarith only [hu]

theorem card (a : Axis b) (ha : 0 < α) (hu : α ≤ 1) (hw : α ≤ b.H a.W)
    (E : Finset Vec) (hE : E ⊆ cols b) (h : ∀ z ∈ E, ∀ w ∈ E, col a z = col a w) :
    (E.card:ℝ) ≤ 2/α := by
  by_cases he : E.Nonempty
  · obtain ⟨z₀, hz₀⟩ := he
    have hinj : Set.InjOn (idx a) E := fun z hz w hw' hi =>
      GramStrip.unique a (hE hz) (hE hw') hi (h z hz w hw')
    rw [← Finset.card_image_of_injOn hinj]
    apply keys a ha hu hw (col a z₀) (E.image (idx a))
    intro i hi
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
    rw [← h z hz z₀ hz₀, GramStrip.recover a (hE hz)]
    exact hE hz
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty, Nat.cast_zero]
    exact div_nonneg zero_le_two ha.le

end FiveCycle.GramLayerSize
end
