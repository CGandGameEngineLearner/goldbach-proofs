import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band19A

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


/- Upstream section GramBuckets. -/
section
open scoped BigOperators Classical

namespace FiveCycle.GramBuckets

open FiveCycle.GramProgression
variable {G d : ℕ} [NeZero G] {ξ : ZMod G}

set_option maxHeartbeats 850000 in
def Separate (ξ : ZMod G) (d : ℕ) :=
  ∀ h k : ℤ, h ≠ 0 → 2*|h| ≤ (d:ℤ) → (G:ℤ) ≤ 2*(d:ℤ)*|h*(ξ.val:ℤ)-k*G|

set_option maxHeartbeats 850000 in
def slot (d : ℕ) (ξ : ZMod G) (h : ℤ) :=
  (decide (0 ≤ rem ξ h), bin d ξ h)

set_option maxHeartbeats 850000 in
theorem bin_le (d : ℕ) (ξ : ZMod G) (h : ℤ) : bin d ξ h ≤ d := by
  have hG := NeZero.pos G
  have hh : (rem ξ h).natAbs*2 ≤ G :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp (ZMod.natAbs_valMinAbs_le _)
  rw [← Nat.lt_succ_iff,bin,Nat.div_lt_iff_lt_mul hG]
  rw [Nat.succ_mul d G]
  rw [show 2*d*(rem ξ h).natAbs = d*((rem ξ h).natAbs*2) by ring]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left d hh) (Nat.lt_add_of_pos_right hG)

set_option maxHeartbeats 850000 in
private theorem limits (d : ℕ) (ξ : ZMod G) (h : ℤ) :
    (bin d ξ h:ℤ)*G ≤ 2*d*|rem ξ h| ∧ 2*d*|rem ξ h| < ((bin d ξ h:ℤ)+1)*G := by
  rw [← Int.natCast_natAbs]
  have h₁ : bin d ξ h * G ≤ 2*d*(rem ξ h).natAbs := Nat.div_mul_le_self _ _
  have h₂ : 2*d*(rem ξ h).natAbs < (bin d ξ h+1)*G :=
    (Nat.div_lt_iff_lt_mul (NeZero.pos G)).mp (Nat.lt_succ_self _)
  exact_mod_cast And.intro h₁ h₂

set_option maxHeartbeats 850000 in
theorem inj (hs : Separate ξ d) (E : Finset ℤ)
    (he : ∀ x ∈ E, ∀ y ∈ E, 2*|x-y| ≤ (d:ℤ)) :
    Set.InjOn (slot d ξ) E := by
  intro x hx y hy h
  obtain ⟨hsg,hj⟩ := Prod.mk.inj h
  change decide (0 ≤ rem ξ x) = decide (0 ≤ rem ξ y) at hsg
  change bin d ξ x = bin d ξ y at hj
  have hd : (G:ℤ) ∣ (x-y)*(ξ.val:ℤ) - (rem ξ x-rem ξ y) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub, Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,rem,
      ZMod.coe_valMinAbs]
    ring
  obtain ⟨k,hk⟩ := hd
  by_contra hn
  have hsep := hs (x-y) k (sub_ne_zero.mpr hn) (he x hx y hy)
  rw [show (x-y)*(ξ.val:ℤ)-k*G = rem ξ x-rem ξ y by linear_combination hk] at hsep
  have hx' := limits d ξ x
  have hy' := limits d ξ y
  rw [hj] at hx'
  have hh : (0 ≤ rem ξ x ↔ 0 ≤ rem ξ y) := by simpa only [decide_eq_decide] using hsg
  suffices 2*(d:ℤ)*|rem ξ x-rem ξ y| < G from hsep.not_gt this
  rw [← abs_of_nonneg (show 0 ≤ 2*(d:ℤ) by positivity), ← abs_mul, abs_lt]
  by_cases hx0 : 0 ≤ rem ξ x
  · rw [abs_of_nonneg hx0] at hx'
    rw [abs_of_nonneg (hh.mp hx0)] at hy'
    constructor <;> linarith only [hx'.1,hx'.2,hy'.1,hy'.2]
  · rw [abs_of_neg (lt_of_not_ge hx0)] at hx'
    rw [abs_of_neg (lt_of_not_ge (mt hh.mpr hx0))] at hy'
    constructor <;> linarith only [hx'.1,hx'.2,hy'.1,hy'.2]

end FiveCycle.GramBuckets
end

/- Upstream section GramBucketSum. -/
section
abbrev ivanovHarmonicGramBucketSum := harmonic

open scoped BigOperators Classical

namespace FiveCycle.GramBucketSum

open FiveCycle.GramProgression FiveCycle.GramBuckets
variable {G d : ℕ} [NeZero G] {ξ : ZMod G} {A R : ℝ}

set_option maxHeartbeats 850000 in
theorem nonneg (hA : 0 ≤ A) (d j : ℕ) : 0 ≤ fee d A j := by
  unfold fee
  split
  · exact hA
  · positivity

set_option maxHeartbeats 850000 in
theorem total (A : ℝ) (d : ℕ) :
    (∑ j ∈ Finset.Icc 0 d, fee d A j) ≤ A+(d:ℝ)*(1+Real.log d) := by
  have he : Finset.Icc 0 d = insert 0 (Finset.Icc 1 d) := by
    ext n
    simp only [Finset.mem_Icc,Finset.mem_insert]
    omega
  rw [he,Finset.sum_insert (by simp),show fee d A 0 = A by simp [fee]]
  apply add_le_add_right
  calc
    _ = (d:ℝ) * ∑ j ∈ Finset.Icc 1 d, 1/(j:ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [fee,if_neg (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1),← mul_div_assoc,mul_one]
    _ = (d:ℝ) * (ivanovHarmonicGramBucketSum d:ℝ) := by
      rw [ivanovHarmonicGramBucketSum, harmonic_eq_sum_Icc,Rat.cast_sum]
      simp only [one_div,Rat.cast_inv,Rat.cast_natCast]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log d) (Nat.cast_nonneg d)

set_option maxHeartbeats 850000 in
theorem block (hs : Separate ξ d) (hA : 0 ≤ A) (E : Finset ℤ)
    (he : ∀ x ∈ E, ∀ y ∈ E, 2*|x-y| ≤ (d:ℤ)) :
    (∑ h ∈ E, fee d A (bin d ξ h)) ≤ 2*(A+(d:ℝ)*(1+Real.log d)) := by
  let B := (Finset.univ : Finset Bool) ×ˢ Finset.Icc 0 d
  let f (u : Bool × ℕ) := fee d A u.2
  have hsub : E.image (slot d ξ) ⊆ B :=
    Finset.image_subset_iff.mpr fun h _ =>
      Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_Icc.mpr ⟨Nat.zero_le _,bin_le d ξ h⟩⟩
  change (∑ h ∈ E, f (slot d ξ h)) ≤ _
  rw [← Finset.sum_image (inj hs E he)]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => nonneg hA _ _)).trans ?_
  unfold B
  rw [Finset.sum_product]
  change (∑ _ : Bool, ∑ j ∈ Finset.Icc 0 d, fee d A j) ≤ _
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,
    Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (total _ _) (by norm_num)

set_option maxHeartbeats 850000 in
theorem bound (hs : Separate ξ d) (hd : 2 ≤ d) (hA : 0 ≤ A) (hR : 0 ≤ R)
    (E : Finset ℤ) (he : ∀ x ∈ E, ∀ y ∈ E, |(x:ℝ)-y| ≤ R) :
    (∑ h ∈ E, fee d A (bin d ξ h)) ≤
      (1+2*R/(d:ℝ))*(2*(A+(d:ℝ)*(1+Real.log d))) := by
  have hl := Real.log_nonneg (show 1 ≤ (d:ℝ) by exact_mod_cast (by omega : 1 ≤ d))
  exact GramIntervals.bound hd hR (by positivity) E he _ (fun T _ hT => block hs hA T hT)

end FiveCycle.GramBucketSum
end

/- Upstream section GramLayerCost. -/
section
open scoped BigOperators Classical

namespace FiveCycle.GramLayerCost

open FiveCycle.GramProgression FiveCycle.GramBuckets
variable {G d : ℕ} [NeZero G] {ξ : ZMod G} {A R B : ℝ}

set_option maxHeartbeats 850000 in
theorem layers {α : Type} (E : Finset α) (j : α → ℤ) (f : α → ℂ)
    (hs : Separate ξ d) (hd : 2 ≤ d) (hA : 0 ≤ A) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hdiam : ∀ x ∈ E, ∀ y ∈ E, |(j x:ℝ)-j y| ≤ R)
    (hcard : ∀ t ∈ E.image j, ((E.filter fun x => j x = t).card:ℝ) ≤ A)
    (hf : ∀ x ∈ E, ‖f x‖ ≤ B * fee d A (bin d ξ (j x))) :
    (∑ x ∈ E, ‖f x‖) ≤ A*B*((1+2*R/(d:ℝ))*(2*(A+(d:ℝ)*(1+Real.log d)))) := by
  have he : ∀ a ∈ E.image j, ∀ b ∈ E.image j, |(a:ℝ)-b| ≤ R := by
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    exact hdiam x hx y hy
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (GramBucketSum.bound hs hd hA hR _ he)
    (mul_nonneg hA hB))
  have hm : Set.MapsTo j E (E.image j) := fun _ hx => Finset.mem_image_of_mem _ hx
  rw [← Finset.sum_fiberwise_of_maps_to hm (fun x => ‖f x‖),Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht => ?_
  rw [mul_assoc]
  have hn := mul_nonneg hB (GramBucketSum.nonneg hA d (bin d ξ t))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hcard t ht) hn)
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun x hx => ?_
  obtain ⟨hx,hj⟩ := Finset.mem_filter.mp hx
  rw [← hj]
  exact hf x hx

set_option maxHeartbeats 850000 in
theorem row {α : Type} (E : Finset α) (j : α → ℤ) (f : α → ℂ)
    (hs : Separate ξ d) (hd : 2 ≤ d) (hA : 0 ≤ A) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hdiam : ∀ x ∈ E, ∀ y ∈ E, |(j x:ℝ)-j y| ≤ R)
    (hcard : ∀ t ∈ E.image j, ((E.filter fun x => j x = t).card:ℝ) ≤ A)
    (hf : ∀ x ∈ E, ∃ (S : Finset ℤ) (g : ℤ → ℂ), (S.card:ℝ) ≤ B ∧ f x = ∑ k ∈ S, g k ∧
      ∀ k ∈ S, ∃ (a : ℤ) (M : ℕ), (M:ℝ) ≤ A ∧
        g k = ∑ i ∈ Finset.range M, phase ξ (a+j x*i)) :
    (∑ x ∈ E, ‖f x‖) ≤ A*B*((1+2*R/(d:ℝ))*(2*(A+(d:ℝ)*(1+Real.log d)))) := by
  refine layers E j f hs hd hA hR hB hdiam hcard ?_
  intro x hx
  obtain ⟨S,g,hS,hf,hg⟩ := hf x hx
  rw [hf]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hS (GramBucketSum.nonneg hA d (bin d ξ (j x))))
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun k hk => ?_
  obtain ⟨a,M,hm,hg⟩ := hg k hk
  rw [hg]
  exact GramProgression.bound hm d ξ (j x) a

end FiveCycle.GramLayerCost
end

/- Upstream section GramStripPrice. -/
section
open scoped BigOperators Classical

namespace FiveCycle.GramStripPrice

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3000 in
theorem bound {b Y α m h : ℝ} (hb : 1 ≤ b) (hY : 0 < Y) (ha : 0 < α)
    (hlo : b^65 ≤ Y*α) (hhi : α*b^65 ≤ 1) (hm : b^64 ≤ m)
    (hm' : m*b^64 ≤ Y) (hh : h ≤ 2*b) :
    (2/α)*(8*Y*α)*((1+2*(100*b*Y*α)/m)*(2*(2/α+m*h))) ≤
      2^15*Y^2/b^63 := by
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hm64 : 0 < b ^ (64 : ℕ) := pow_pos hb' _
  have hm0 : 0 < m := hm64.trans_le hm
  have h₁ : (2/α)*b^63 ≤ 2*Y := by
    rw [div_mul_eq_mul_div,div_le_iff₀ ha,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ hb (by decide : 63 ≤ 65)).trans hlo) (by norm_num)
  have h₂ : m*h*b^63 ≤ 2*Y := calc
    _ ≤ m*(2*b)*b^63 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh hm0.le) (pow_nonneg hb'.le _)
    _ = 2*(m*b^64) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm' (by norm_num)
  have h₃ : 400*Y*b^64/m ≤ 400*Y := by
    rw [div_le_iff₀ hm0]
    exact mul_le_mul_of_nonneg_left hm (by positivity)
  have h₄ : 200*b*Y*α*h*b^63 ≤ 400*Y := calc
    _ ≤ 200*b*Y*α*(2*b)*b^63 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh (by positivity)) (pow_nonneg hb'.le _)
    _ = 400*Y*(α*b^65) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hhi
  have hl : (2/α)*b^63 + m*h*b^63 + 400*Y*b^64/m + 200*b*Y*α*h*b^63 ≤ 1024*Y := by
    linarith only [h₁,h₂,h₃,h₄,hY]
  apply (le_div_iff₀ (pow_pos hb' _)).mpr
  calc
    _ = 32*Y*((2/α)*b^63 + m*h*b^63 + 400*Y*b^64/m + 200*b*Y*α*h*b^63) := by
      field_simp
      ring
    _ ≤ 32*Y*(1024*Y) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := by ring

end FiveCycle.GramStripPrice
end

/- Upstream section GramStripRow. -/
section
open scoped BigOperators Classical

namespace FiveCycle.GramStripRow

open MinorLine GramBasis GramStrip
variable {b : Base} {x y z : Vec}

open GramCuts GramSlicePhase

variable {α N : ℝ} {G m : ℕ} [NeZero G] {ξ : ZMod G}

set_option maxHeartbeats 850000 in
theorem columns (a : Axis b) (hx : x ∈ b.E) (y : Vec) (ha : 0 < α)
    (hY : 1 ≤ b.Y*α) (hw : b.H a.W = α*b.H x) (ht : |(num b.Δ x a.W:ℝ)| ≤ b.Y*α) :
    (((both b x y).image (col a)).card:ℝ) ≤ 8*b.Y*α := by
  have he (j) (hj : j ∈ (both b x y).image (col a)) : |(j:ℝ)| ≤ 3*b.Y*α := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hc,h1,_⟩ := Finset.mem_filter.mp hz
    have h : |(num b.Δ x z:ℝ)| ≤ b.Y := by exact_mod_cast (show |num b.Δ x z| ≤ (b.Y:ℤ) from h1)
    refine (GramProjection.bound a hx hc ha hw ht).trans ?_
    linarith only [mul_le_mul_of_nonneg_left h ha.le]
  refine (GramIntervals.card_diameter _ (show 0 ≤ 6*b.Y*α by positivity) ?_).trans ?_
  · intro i hi j hj
    exact (abs_sub _ _).trans (by linarith only [he i hi,he j hj])
  · linarith only [hY]

set_option maxHeartbeats 850000 in
theorem diameter (a : Axis b) (hx : x ∈ b.E) (ha : 0 < α) (hN : 1 ≤ N)
    (hw : b.H a.W = α*b.H x) (ht : |(num b.Δ x a.W:ℝ)| ≤ b.Y*α)
    (hp : ∀ z ∈ b.E, |(num b.Δ x z:ℝ)| ≤ 40*N*b.Y) :
    ∀ y ∈ b.E, ∀ z ∈ b.E,
      |(GramStrip.slope a x y:ℝ)-GramStrip.slope a x z| ≤ 100*N*b.Y*α := by
  have he (z) (hz : z ∈ b.E) : |(col a z:ℝ)| ≤ 50*N*b.Y*α := by
    refine (GramProjection.bound a hx (extend b hz) ha hw ht).trans ?_
    have h := le_mul_of_one_le_left (show 0 ≤ (b.Y:ℝ)*α by positivity) hN
    linarith only [h,mul_le_mul_of_nonneg_left (hp z hz) ha.le,show 0 ≤ (b.Y:ℝ)*α by positivity]
  intro y hy z hz
  simp only [GramStrip.slope,Int.cast_sub,sub_sub_sub_cancel_right]
  exact (abs_sub _ _).trans (by linarith only [he y hy,he z hz])

set_option maxHeartbeats 850000 in
theorem row (a : Axis b) (hx : x ∈ b.E) (ha : 0 < α) (hu : α ≤ 1)
    (hN : 1 ≤ N) (hlo : N^65 ≤ b.Y*α) (hhi : α*N^65 ≤ 1)
    (hw : b.H a.W = α*b.H x) (ht : |(num b.Δ x a.W:ℝ)| ≤ b.Y*α)
    (hp : ∀ z ∈ b.E, |(num b.Δ x z:ℝ)| ≤ 40*N*b.Y)
    (hs : GramBuckets.Separate ξ m) (hm : 2 ≤ m)
    (hm1 : N^64 ≤ m) (hm2 : (m:ℝ)*N^64 ≤ b.Y) (hh : 1+Real.log m ≤ 2*N) :
    (∑ y ∈ b.E, ‖corr b ξ x y‖) ≤ 2^15*(b.Y:ℝ)^2/N^63 := by
  have hY := (one_le_pow₀ hN (n:=65)).trans hlo
  have hY' : 0 < (b.Y:ℝ) :=
    pos_of_mul_pos_left (zero_lt_one.trans_le hY) ha.le
  have hwa : α ≤ b.H a.W := (le_mul_of_one_le_right ha.le (b.short x hx).1.le).trans_eq hw.symm
  have hn := zero_lt_one.trans_le hN
  refine le_trans ?_ (GramStripPrice.bound hN hY' ha hlo hhi hm1 hm2 hh)
  refine GramLayerCost.row b.E (GramStrip.slope a x) (corr b ξ x) hs hm (by positivity)
    (by positivity) (by positivity) (diameter a hx ha hN hw ht hp) ?_ ?_
  · intro t _
    refine GramLayerSize.card a ha hu hwa _ (fun _ hz => extend b (Finset.mem_filter.mp hz).1) ?_
    intro z hz v hv
    have h1 := (Finset.mem_filter.mp hz).2
    have h2 := (Finset.mem_filter.mp hv).2
    exact sub_left_inj.mp (show col a z-col a x = col a v-col a x from h1.trans h2.symm)
  · intro y hy
    refine ⟨_,piece a ξ x y,columns a hx y ha hY hw ht,split_sum a ξ x y,?_⟩
    intro j _
    obtain ⟨c,hc⟩ := progression a ξ hx hy j
    exact ⟨c,(keys a x y j).card,GramLayerSize.keys a ha hu hwa j _
      (fun _ h => (mem_keys.mp h).1),hc⟩

end FiveCycle.GramStripRow
end

/- Upstream section SignalMatrix. -/
section
open scoped BigOperators Classical

namespace FiveCycle.SignalMatrix

open FiveCycle.ArcForm
open scoped ComplexConjugate

set_option maxHeartbeats 850000 in
theorem schur {α : Type} (E : Finset α) (c : α → ℂ) (H : α → α → ℂ) {R : ℝ}
    (hs : ∀ i ∈ E, ∀ j ∈ E, ‖H i j‖ = ‖H j i‖)
    (hr : ∀ i ∈ E, (∑ j ∈ E, ‖H i j‖) ≤ R) :
    ‖quad E c H‖ ≤ R * ∑ i ∈ E, ‖c i‖^2 := by
  let W (i j : α) := ‖H i j‖ * ‖c i‖^2
  have hw : (∑ i ∈ E, ∑ j ∈ E, W i j) ≤ R * ∑ i ∈ E, ‖c i‖^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    unfold W
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hr i hi) (sq_nonneg _)
  have he (i : α) (hi : i ∈ E) (j : α) (hj : j ∈ E) :
      ‖c i * conj (c j) * H i j‖ ≤ (W i j + W j i)/2 := by
    unfold W
    rw [norm_mul,norm_mul,Complex.norm_conj,hs i hi j hj]
    linarith only [mul_nonneg (norm_nonneg (H j i)) (sq_nonneg (‖c i‖ - ‖c j‖))]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum (he i hi))).trans ?_)
  simp only [← Finset.sum_div,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => W j i)]
  linarith only [hw]

set_option maxHeartbeats 850000 in
theorem energy {α β : Type} (E : Finset α) (K : Finset β) (c : α → ℂ) (F : α → β → ℂ) :
    (↑(∑ k ∈ K, ‖∑ i ∈ E, c i * F i k‖ ^ 2 : ℝ):ℂ) =
    quad E c (fun i j => ∑ k ∈ K, F i k * conj (F j k)) := by
  simp only [Complex.ofReal_sum,Complex.ofReal_pow,← Complex.mul_conj',map_sum,map_mul,
    quad,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

end FiveCycle.SignalMatrix
end

/- Upstream section GramScalar. -/
section
open scoped BigOperators ComplexConjugate

namespace FiveCycle.GramScalar

theorem bound {α : Type} (S T : Finset α) (hs : S ⊆ T) (K : α → α → ℂ) {R : ℝ}
    (hr : ∀ x ∈ S, (∑ y ∈ S, ‖∑ z ∈ T, K x z * conj (K y z)‖) ≤ R)
    (u v : α → ℂ) :
    ‖∑ x ∈ S, ∑ y ∈ S, conj (u x)*K x y*v y‖^2 ≤
      R*(∑ x ∈ S, ‖u x‖^2)*(∑ y ∈ S, ‖v y‖^2) := by
  let W (y : α) := ∑ x ∈ S, conj (u x)*K x y
  let H (x y : α) := ∑ z ∈ T, K x z * conj (K y z)
  have hsym (x y : α) : ‖H x y‖ = ‖H y x‖ := by
    have hconj : H x y = conj (H y x) := by
      simp only [H, map_sum, map_mul, Complex.conj_conj]
      exact Finset.sum_congr rfl fun z _ => mul_comm _ _
    rw [hconj, Complex.norm_conj]
  have hE : (∑ y ∈ T, ‖W y‖^2) ≤ R*(∑ x ∈ S, ‖u x‖^2) := by
    have hnonneg : 0 ≤ ∑ y ∈ T, ‖W y‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc
      _ = ‖ArcForm.quad S (fun x => conj (u x)) H‖ := by
        rw [← SignalMatrix.energy S T (fun x => conj (u x)) K]
        change _ = ‖((∑ y ∈ T, ‖W y‖^2 : ℝ):ℂ)‖
        rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
      _ ≤ _ := by
        simpa only [Complex.norm_conj] using
          SignalMatrix.schur S (fun x => conj (u x)) H (fun x _ y _ => hsym x y) hr
  have hsum : (∑ x ∈ S, ∑ y ∈ S, conj (u x)*K x y*v y) = ∑ y ∈ S, W y*v y := by
    simp only [W, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hsum]
  calc
    _ ≤ (∑ y ∈ S, ‖W y‖*‖v y‖)^2 := by
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      simpa only [norm_mul] using norm_sum_le S (fun y => W y*v y)
    _ ≤ (∑ y ∈ S, ‖W y‖^2)*(∑ y ∈ S, ‖v y‖^2) :=
      Finset.sum_mul_sq_le_sq_mul_sq S (fun y => ‖W y‖) (fun y => ‖v y‖)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans hE)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end FiveCycle.GramScalar
end

/- Upstream section MinorFlat. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorFlat

open FiveCycle.MinorArray FiveCycle.MinorPad FiveCycle.MinorCount FiveCycle.MinorKernel FiveCycle.MinorMask
open FiveCycle.MinorFill FiveCycle.TagChoice FiveCycle.PairOverlap
variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {m : ℕ}

set_option maxHeartbeats 850000 in
abbrev Edge (I : Finset ℕ) (P : ℕ → Finset ℕ) (m : ℕ) := (ℕ × ℕ) × Pair × Draw I P m

set_option maxHeartbeats 850000 in
def grid (S T : Finset ℕ) := (S ×ˢ T) ×ˢ (S ×ˢ T)
set_option maxHeartbeats 850000 in
def z (e : Edge I P m) := det e.1.1 e.1.2 e.2.1

set_option maxHeartbeats 850000 in
def Live (F : Tests I P (m+1)) (r : ℕ → Tags I P) (Y i : ℕ) (e : Edge I P m) :=
  z e ∈ window Y ∧ Nat.log 2 (total e.2.2.2) = i ∧
  accept (r e.1.1) (r e.1.2) e.2.2 ∧ test F (r e.1.1) (r e.1.2) e.2.2 e.2.1

set_option maxHeartbeats 850000 in
noncomputable def edges (F : Tests I P (m+1)) (r : ℕ → Tags I P)
    (Y i : ℕ) (A S T : Finset ℕ) : Finset (Edge I P m) :=
  (good A ×ˢ (grid S T ×ˢ Finset.univ)).filter (Live F r Y i)

set_option maxHeartbeats 850000 in
noncomputable def phase (b Y : ℕ) (e : Edge I P m) :=
  κ b Y (z e-e.1.2+e.1.1)

set_option maxHeartbeats 850000 in
theorem raw (b Y a c : ℕ) (S T : Finset ℕ) (D B : ℕ → ℝ) (f : Mask) :
    (∑ l ∈ window Y, κ b Y (l-c+a)*coeff S T D B f a c l) =
    ∑ p ∈ grid S T, if det a c p ∈ window Y then
      κ b Y (det a c p-c+a)*((wt D B p:ℂ)*(f a c p:ℂ)) else 0 := by
  simp only [coeff,layer,Finset.sum_filter,Finset.mul_sum,grid]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hw : wt D B p = 0
  · simp [hw]
  split
  next hz =>
    rw [Finset.sum_eq_single_of_mem (det a c p) hz]
    · simp [hw]
    intro l _ hl
    simp [hl.symm]
  next hz =>
    exact Finset.sum_eq_zero fun l hl => by
      have hh : det a c p ≠ l := fun he => hz (he.symm ▸ hl)
      simp [hh]

set_option maxHeartbeats 850000 in
theorem flat (b Y i : ℕ) (A S T : Finset ℕ) (D B : ℕ → ℝ)
    (F : Tests I P (m+1)) (r : ℕ → Tags I P) :
    MinorLayer.sum b Y A (coeff S T D B (MinorPieces.piece F r i)) =
      ∑ e ∈ edges F r Y i A S T, phase b Y e*((wt D B e.2.1:ℂ)*(μ e.2.2:ℂ)) := by
  rw [MinorLayer.sum,edges,Finset.sum_filter,Finset.sum_product]
  refine Finset.sum_congr rfl fun ac _ => ?_
  rw [raw,Finset.sum_product]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hz : det ac.1 ac.2 p ∈ window Y
  · rw [if_pos hz]
    simp only [MinorPieces.piece,Complex.ofReal_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hi : Nat.log 2 (total d.2) = i
    · by_cases ht : accept (r ac.1) (r ac.2) d ∧ test F (r ac.1) (r ac.2) d p
      · simp [Live,phase,z,hz,hi,ht.1,ht.2]
      simp only [Live,phase,z,hz,hi,true_and,if_true,if_neg ht,Complex.ofReal_zero,mul_zero]
    simp [Live,z,hi]
  simp [Live,z,hz]

end FiveCycle.MinorFlat
end

/- Upstream section MinorPush. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorPush

open FiveCycle.MinorAction
open scoped ComplexConjugate
variable {α β : Type} (R : Finset β) (s t : β → α) (a : β → ℂ)

set_option maxHeartbeats 850000 in
noncomputable def kernel (x y : α) : ℂ :=
  ∑ e ∈ R, if s e = x ∧ t e = y then a e else 0

set_option maxHeartbeats 850000 in
theorem expand (E : Finset α) (w : ℝ) (f g : α → ℂ) :
    form E w f (act E (kernel R s t a) g) =
      ∑ e ∈ R, if s e ∈ E ∧ t e ∈ E then (w:ℂ)*conj (f (s e))*a e*g (t e) else 0 := by
  simp only [form,act,kernel,Finset.sum_mul,Finset.mul_sum]
  simp_rw [Finset.sum_comm (t:=R)]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hs : s e ∈ E
  · rw [Finset.sum_eq_single_of_mem (s e) hs]
    · by_cases ht : t e ∈ E
      · rw [Finset.sum_eq_single_of_mem (t e) ht]
        · simp [hs,ht]; ring
        intro y _ hne
        simp [Ne.symm hne]
      rw [if_neg (fun h => ht h.2)]
      exact Finset.sum_eq_zero fun y hy => by
        have hn : t e ≠ y := by rintro rfl; contradiction
        simp [hn]
    intro x _ hne
    simp [Ne.symm hne]
  rw [if_neg (fun h => hs h.1)]
  exact Finset.sum_eq_zero fun x hx => by
    have hn : s e ≠ x := by rintro rfl; contradiction
    simp [hn]

set_option maxHeartbeats 850000 in
theorem adjoint (E : Finset α) (r : β → β) (hr : ∀ e ∈ R, r e ∈ R)
    (hi : ∀ e ∈ R, r (r e) = e)
    (hs : ∀ e ∈ R, s (r e) = t e) (ht : ∀ e ∈ R, t (r e) = s e)
    (ha : ∀ e ∈ R, conj (a e) = a (r e)) : MinorAction.Symm E (kernel R s t a) := by
  intro x _ y _
  rw [kernel,kernel,map_sum]
  refine Finset.sum_bij' (fun e _ => r e) (fun e _ => r e) hr hr hi hi ?_
  intro e he
  simp only [hs e he,ht e he,and_comm]
  split <;> first | exact ha e he | exact map_zero _

set_option maxHeartbeats 850000 in
theorem edge {x y : α} (hk : kernel R s t a x y ≠ 0) : ∃ e ∈ R, s e = x ∧ t e = y := by
  obtain ⟨e,he,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  exact ⟨e,he,by by_contra hh; simp [hh] at hne⟩

end FiveCycle.MinorPush
end

/- Upstream section MinorGraph. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorGraph

open FiveCycle.MinorVertex FiveCycle.MinorArray FiveCycle.MinorCount FiveCycle.MinorFlat FiveCycle.TagChoice
open FiveCycle.MinorFill FiveCycle.MinorPad FiveCycle.MinorCell FiveCycle.BandFamily FiveCycle.PairTags
open scoped ComplexConjugate
variable {J b N k v y i m U Y L V : ℕ} {I S T A : Finset ℕ} {P : ℕ → Finset ℕ}
  {D B : ℕ → ℝ} {F : Tests I P (m+1)} {r : ℕ → Tags I P}

set_option maxHeartbeats 850000 in
def left (r : ℕ → Tags I P) (e : Edge I P m) : Vertex I P (m+1) :=
  (fill e.2.2.1 e.2.2.2 (r e.1.2),e.2.1.1.1,e.2.1.2.2)

set_option maxHeartbeats 850000 in
def rev (e : Edge I P m) : Edge I P m := (e.1.swap,e.2.1.swap,e.2.2)

set_option maxHeartbeats 850000 in
def right (r : ℕ → Tags I P) (e : Edge I P m) := left r (rev e)

set_option maxHeartbeats 850000 in
noncomputable def rate (i : ℕ) (d : Draw I P m) : ℝ :=
  ↑(2^i:ℕ) / ((total d.2:ℝ) * (↑(m+1:ℕ):ℝ)^I.card * MinorProb.V I P)

set_option maxHeartbeats 850000 in
noncomputable def scalar (b Y i : ℕ) (e : Edge I P m) : ℂ := rate i e.2.2 * phase b Y e

set_option maxHeartbeats 850000 in
noncomputable def K (F : Tests I P (m+1)) (r : ℕ → Tags I P)
    (b Y i : ℕ) (A S T : Finset ℕ) :=
  MinorPush.kernel (edges F r Y i A S T) (left r) (right r) (scalar b Y i)

set_option maxHeartbeats 850000 in
theorem reverse_z (e : Edge I P m) : z (rev e) = -z e := by
  simp only [rev,z,Prod.fst_swap,Prod.snd_swap,det,ArcGate.t,neg_sub]

set_option maxHeartbeats 850000 in
theorem reverse_mem (e : Edge I P m) (he : e ∈ edges F r Y i A S T) :
    rev e ∈ edges F r Y i A S T := by
  obtain ⟨hm,hz,hi,⟨hu,hf,hg⟩,hl,hr⟩ := Finset.mem_filter.mp he
  obtain ⟨hac,hp⟩ := Finset.mem_product.mp hm
  obtain ⟨ha,hc⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hac).1
  obtain ⟨hpp,_⟩ := Finset.mem_product.mp hp
  obtain ⟨hp0,hp1⟩ := Finset.mem_product.mp hpp
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,Finset.mem_product.mpr ⟨?_,
    Finset.mem_univ _⟩⟩,?_,hi,⟨hu,hg,hf⟩,hr,hl⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc,ha⟩,
      (Finset.mem_filter.mp hac).2.symm⟩
  · exact Finset.mem_product.mpr ⟨hp1,hp0⟩
  rw [reverse_z]
  exact Finset.mem_Icc.mpr (abs_le.mp (by rw [abs_neg]; exact abs_le.mpr (Finset.mem_Icc.mp hz)))

set_option maxHeartbeats 850000 in
theorem phase_rev (b Y : ℕ) (e : Edge I P m) :
    conj (phase b Y e) = phase b Y (rev e) := by
  rw [phase,phase,← MinorKernel.adjoint,reverse_z]
  congr 1
  simp only [rev,Prod.fst_swap,Prod.snd_swap]
  ring

set_option maxHeartbeats 850000 in
theorem symm (F : Tests I P (m+1)) (r : ℕ → Tags I P)
    (b Y i : ℕ) (A S T : Finset ℕ) (E : Finset (Vertex I P (m+1))) :
    MinorAction.Symm E (K F r b Y i A S T) := by
  refine MinorPush.adjoint _ _ _ _ E rev reverse_mem (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro e _
  rw [scalar,scalar,map_mul,Complex.conj_ofReal,phase_rev]
  rfl

end FiveCycle.MinorGraph
end

/- Upstream section MinorFilter. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorFilter

open FiveCycle.MinorEnd FiveCycle.MinorCount

set_option maxHeartbeats 850000 in
structure Menu (ι κ τ : Type) where
  picks : Finset κ
  first : κ → ℕ
  den : ℕ
  pairs : ι → Finset (ℕ × ℕ)
  top : ι → τ → ℕ
  wt : τ → ℝ
  scale : ι → ℕ

set_option maxHeartbeats 850000 in
abbrev Probe := ℕ → ℕ → Prop
set_option maxHeartbeats 850000 in
def probe (x s : ℕ) : Probe := fun j Q => MinorProbe.Bad j 1 Q x s

variable {ι κ τ : Type} [Fintype ι] [Fintype τ] (A : Menu ι κ τ)
set_option maxHeartbeats 850000 in
def shift (i : ι) (t : τ) (p : ℕ × ℕ) := (p.2-p.1)*A.top i t

set_option maxHeartbeats 850000 in
noncomputable def omegaSum (i : ι) (f : Probe) : ℝ :=
  ∑ t, A.wt t * ∑ p ∈ A.pairs i, if f (shift A i t p) (A.scale i) then (1:ℝ) else 0

set_option maxHeartbeats 850000 in
def OK (f : Probe) : Prop :=
  (∀ q ∈ A.picks, ¬ f (A.first q) A.den) ∧ ∀ i, omegaSum A i f ≤ 1

set_option maxHeartbeats 850000 in
noncomputable def bill (f : Probe) : ℝ :=
  (∑ q ∈ A.picks, if f (A.first q) A.den then (1:ℝ) else 0) + ∑ i, omegaSum A i f

set_option maxHeartbeats 850000 in
structure Legal (W : ℕ) : Prop where
  fst : ∀ q ∈ A.picks, 0 < A.first q ∧ A.first q ≤ W
  pos : 0 < A.den
  snd : ∀ i t, ∀ p ∈ A.pairs i, 0 < shift A i t p ∧ shift A i t p ≤ W
  size : ∀ i, 0 < A.scale i
  nonneg : ∀ t, 0 ≤ A.wt t
  mass : (∑ t, A.wt t) = 1

set_option maxHeartbeats 850000 in
noncomputable def price : ℝ := (A.picks.card:ℝ)*(4/A.den) +
  ∑ i, ((A.pairs i).card:ℝ)*(4/A.scale i)

variable {W : ℕ}

set_option maxHeartbeats 850000 in
theorem reject (h : Legal A W) (f : Probe) :
    (if OK A f then (0:ℝ) else 1) ≤ bill A f := by
  have hn (i : ι) : 0 ≤ omegaSum A i f := Finset.sum_nonneg fun t _ =>
    mul_nonneg (h.nonneg t) (Finset.sum_nonneg fun p _ => by split <;> simp)
  have h1 (q : κ) : 0 ≤ (if f (A.first q) A.den then (1:ℝ) else 0) := by split <;> simp
  have h2 := Finset.sum_nonneg (s:=A.picks) (fun q _ => h1 q)
  have h3 := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => hn i)
  unfold bill
  split
  · exact add_nonneg h2 h3
  next hbad =>
    unfold OK at hbad
    by_cases hp : ∀ q ∈ A.picks, ¬ f (A.first q) A.den
    · have hnot : ¬ ∀ i, omegaSum A i f ≤ 1 := fun hh => hbad ⟨hp,hh⟩
      push Not at hnot
      obtain ⟨i,hi⟩ := hnot
      exact hi.le.trans ((Finset.single_le_sum (fun j _ => hn j)
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left h2))
    push Not at hp
    obtain ⟨q,hq,hf⟩ := hp
    have hh := Finset.single_le_sum (fun t _ => h1 t) hq
    rw [if_pos hf] at hh
    exact hh.trans (le_add_of_nonneg_right h3)

set_option maxHeartbeats 850000 in
private theorem menu_charge {E : Finset Pair} {x s : Pair → ℕ} {C : ℝ}
    (hp : Price E x s W C) {α : Type} (S : Finset α) (j : α → ℕ)
    (hj : ∀ a ∈ S, 0 < j a ∧ j a ≤ W) {Q : ℕ} (hQ : 0 < Q) :
    (∑ p ∈ E, ∑ a ∈ S, if probe (x p) (s p) (j a) Q then (1:ℝ) else 0) ≤
      C * ((S.card:ℝ)*(4/Q)) := by
  rw [Finset.sum_comm]
  refine le_trans (b:=∑ _a ∈ S, C * (4/(Q:ℝ))) (Finset.sum_le_sum fun a ha => ?_) ?_
  · have hh := hp (j a) 1 Q (hj a ha).1 (hj a ha).2 hQ
    rw [Nat.cast_one,mul_one] at hh
    refine le_trans ?_ hh
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases h : MinorProbe.Bad (j a) 1 Q (x p) (s p) <;> simp [probe,h]
  rw [Finset.sum_const,nsmul_eq_mul,mul_left_comm]

set_option maxHeartbeats 850000 in
theorem charge (h : Legal A W) {E : Finset Pair} {x s : Pair → ℕ} {C : ℝ}
    (hp : Price E x s W C) :
    (∑ p ∈ E, bill A (probe (x p) (s p))) ≤ C * price A := by
  unfold bill price
  rw [Finset.sum_add_distrib,mul_add,Finset.mul_sum]
  refine add_le_add (menu_charge hp _ _ h.fst h.pos) ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold omegaSum
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ t, A.wt t * (C * (((A.pairs i).card:ℝ)*(4/A.scale i))) := by
      refine Finset.sum_le_sum fun t _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (menu_charge hp _ _ (h.snd i t) (h.size i)) (h.nonneg t)
    _ = _ := by rw [← Finset.sum_mul,h.mass,one_mul]

set_option maxHeartbeats 850000 in
theorem allowed (h : Legal A W) {b : ℕ} (he : price A ≤ 1/(b:ℝ)^218) :
    Allowed b W (fun x s => OK A (probe x s)) := by
  intro E x s C hc hp
  refine (Finset.sum_le_sum (s:=E) (fun p _ => reject A h (probe (x p) (s p)))).trans ?_
  exact (charge A h hp).trans ((mul_le_mul_of_nonneg_left he hc).trans_eq
    (by rw [← mul_div_assoc,mul_one]))

end FiveCycle.MinorFilter
end

/- Upstream section MinorTrial. -/
section
open scoped BigOperators Classical
open Filter FiveCycle.BandGrid FiveCycle.BandFamily FiveCycle.TagChoice

namespace FiveCycle.MinorTrial

variable {I : Finset ℕ} {P : ℕ → Finset ℕ}

set_option maxHeartbeats 850000 in
def low (i : ↥I) (f : Tags I P) := ∏ j : ↥I with j.val < i.val, (f j).val

set_option maxHeartbeats 850000 in
def lowerSet (I : Finset ℕ) (P : ℕ → Finset ℕ) (i : ↥I) :=
  Finset.univ.image (low (P := P) i)

set_option maxHeartbeats 850000 in
private def exponents (J b : ℕ) (i : ↥I) : ℕ :=
  ∑ j : ↥I with j.val < i.val, hi J b j.val

set_option maxHeartbeats 850000 in
private theorem card_le {J b : ℕ} (h : Family J b I P) (i : ↥I) :
    (lowerSet I P i).card ≤ 2^exponents J b i := by
  have hs : lowerSet I P i ⊆ Finset.Icc 1 (2^exponents J b i) := by
    intro N hN
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hN
    have hm (j : ↥I) := Finset.mem_filter.mp (h.band j j.property (f j).property)
    refine Finset.mem_Icc.mpr ⟨Finset.prod_pos fun j _ => (hm j).2.pos, ?_⟩
    rw [exponents, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod' fun j _ => (Finset.mem_Ioc.mp (hm j).1).2
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_le_card hs

set_option maxHeartbeats 850000 in
private theorem exponent_budget {J b : ℕ} (h : Family J b I P)
    (hg : 10*(40*J)+4 ≤ g J b) (i : ↥I) :
    20 * (J*(Nat.log 2 b+1) + exponents J b i) ≤ lo J b i.val := by
  have hJ : 0 < J := h.card ▸ Finset.card_pos.mpr ⟨i.val, i.property⟩
  have hc : ((Finset.univ : Finset ↥I).filter (fun j => j.val < i.val)).card ≤ J :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp [h.card])
  have hgrowth : 40*J ≤ 2^g J b := (show 40*J ≤ g J b by omega).trans Nat.lt_two_pow_self.le
  have hsum : (40*J)*exponents J b i ≤ J*lo J b i.val := calc
    _ = ∑ j : ↥I with j.val < i.val, (40*J)*hi J b j.val := by rw [exponents, Finset.mul_sum]
    _ ≤ ∑ _j : ↥I with _j.val < i.val, lo J b i.val := Finset.sum_le_sum fun j hj =>
      (Nat.mul_le_mul_right _ hgrowth).trans (BandGrid.gap (Finset.mem_filter.mp hj).2)
    _ = ((Finset.univ : Finset ↥I).filter (fun j => j.val < i.val)).card * lo J b i.val := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hc
  have hlow : 40*exponents J b i ≤ lo J b i.val := by
    apply Nat.le_of_mul_le_mul_left _ hJ
    simpa only [← mul_assoc, mul_comm J 40] using hsum
  have hbase := (BandSize.lower (K := J) (b := b) (C := 40*J) hg i.val).1
  rw [mul_assoc] at hbase
  omega

set_option maxHeartbeats 850000 in
private theorem choices_le {J b : ℕ} (h : Family J b I P)
    (hg : 10*(40*J)+4 ≤ g J b) (i : ↥I) :
    (b^J*(lowerSet I P i).card)^20 ≤ 2^lo J b i.val := by
  have hr : b^J ≤ (2:ℕ)^(J*(Nat.log 2 b+1)) := by
    rw [mul_comm J, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) b).le _
  calc
    _ ≤ ((2:ℕ)^(J*(Nat.log 2 b+1)) * 2^exponents J b i)^20 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul hr (card_le h i)) _
    _ = (2:ℕ)^(20*(J*(Nat.log 2 b+1) + exponents J b i)) := by rw [← pow_add, ← pow_mul, mul_comm 20]
    _ ≤ (2:ℕ)^lo J b i.val := Nat.pow_le_pow_right (by decide) (exponent_budget h hg i)

set_option maxHeartbeats 850000 in
theorem bound (J : ℕ) : ∀ᶠ b : ℕ in atTop, ∀ I P, Family J b I P →
    ∀ i : ↥I, ∀ p ∈ P i, (b^J*(lowerSet I P i).card)^20 ≤ p := by
  filter_upwards [BandGrid.grows J (10*(40*J)+4)] with b hg
  intro I P h i p hp
  exact (choices_le h hg i).trans (Finset.mem_Ioc.mp (Finset.mem_filter.mp
    (h.band i i.property hp)).1).1.le

set_option maxHeartbeats 850000 in
theorem card_bound (J : ℕ) : ∀ᶠ b : ℕ in atTop, ∀ I P, Family J b I P →
    ∀ i : ↥I, (lowerSet I P i).card^20 ≤ 2^lo J b i.val := by
  filter_upwards [BandGrid.grows J (10*(40*J)+4), eventually_gt_atTop (0 : ℕ)] with b hg hb
  intro I P h i
  have hc : (lowerSet I P i).card ≤ b^J*(lowerSet I P i).card :=
    Nat.le_mul_of_pos_left _ (Nat.pow_pos hb)
  exact (Nat.pow_le_pow_left hc _).trans (choices_le h hg i)

end FiveCycle.MinorTrial
end

/- Upstream section MinorMenu. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorMenu

open FiveCycle.MinorFilter FiveCycle.MinorArray FiveCycle.TagChoice FiveCycle.BandFamily FiveCycle.BandGrid
variable {J b m y v : ℕ} {I : Finset ℕ} {P : ℕ → Finset ℕ}

set_option maxHeartbeats 850000 in
def drop (A : Arr I P (m+1)) (q : Pick I (m+1)) : Arr I P m :=
  fun j i => A ((q i).succAbove j) i

set_option maxHeartbeats 850000 in
def trial (A : Arr I P (m+1)) (i : ↥I) : Finset ℕ :=
  (Finset.univ ×ˢ MinorTrial.lowerSet I P i).image
    (fun z => total (drop A z.1) * z.2)

set_option maxHeartbeats 850000 in
def high (i : ↥I) (f : Tags I P) := ∏ j : ↥I with i.val < j.val, (f j).val

set_option maxHeartbeats 850000 in
noncomputable def data (J b y : ℕ) (A : Arr I P (m+1)) :
    Menu ↥I (Pick I (m+1) × ℕ) (Arr I P 1) where
  picks := Finset.univ ×ˢ Finset.Icc 1 (2^((y+4)/5))
  first := fun z => z.2 * total (drop A z.1)
  den := 2^((7*y+9)/10)
  pairs := fun i => (trial A i ×ˢ trial A i).filter fun z => z.1 < z.2
  top := fun i X => high i (X 0)
  wt := MinorProb.prob
  scale := fun i => 2^lo J b i.val

set_option maxHeartbeats 850000 in
theorem partial_size (h : Family J b I P) (f : Tags I P) (S : Finset ↥I) :
    0 < (∏ i ∈ S, (f i).val) ∧ (∏ i ∈ S, (f i).val) ≤ 2^MinorBand.R J b I := by
  have ht := MinorPieces.size h (m:=1) (fun _ => f)
  simp only [total,Fin.prod_univ_one,one_mul] at ht
  refine ⟨Finset.prod_pos fun i _ =>
    (Finset.mem_filter.mp (h.band i i.property (f i).property)).2.pos,?_⟩
  exact (Nat.le_of_dvd ht.1 (Finset.prod_dvd_prod_of_subset _ _ (fun i => (f i).val) (Finset.subset_univ S))).trans ht.2

set_option maxHeartbeats 850000 in
theorem band_size (h : Family J b I P) (hy : (PairTags.tags I P y).Nonempty) :
    y ≤ MinorBand.R J b I := by
  obtain ⟨a,ha⟩ := hy
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp ha
  have ht := partial_size h f Finset.univ
  rw [← (show Nat.log 2 (product f) = y from (Finset.mem_filter.mp hf).2)]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    ((Nat.pow_log_le_self _ ht.1.ne').trans ht.2)

set_option maxHeartbeats 850000 in
theorem range_trial (h : Family J b I P) (A : Arr I P (m+1)) (i : ↥I) {j : ℕ}
    (hj : j ∈ trial A i) : j ≤ 2^((m+1)*MinorBand.R J b I) := by
  obtain ⟨⟨q,a⟩,hh,rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨f,_,he⟩ := Finset.mem_image.mp (Finset.mem_product.mp hh).2
  change MinorTrial.low i f = a at he
  subst a
  rw [add_mul,one_mul,pow_add]
  exact Nat.mul_le_mul (MinorPieces.size h _).2 (partial_size h f _).2

set_option maxHeartbeats 850000 in
theorem legal (h : Family J b I P) (hy : (PairTags.tags I P y).Nonempty)
    (hv : (m+2)*MinorBand.R J b I ≤ v) (A : Arr I P (m+1)) :
    Legal (data J b y A) (2^v) := by
  let R := MinorBand.R J b I
  refine ⟨?_,by change 0 < 2^((7*y+9)/10); positivity,?_,
    fun i => by change 0 < 2^lo J b i.val; positivity,?_,MinorProb.mass h 1⟩
  · intro z hz
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hz).2
    have hh := MinorPieces.size h (drop A z.1)
    have hy' := band_size h hy
    refine ⟨Nat.mul_pos hl hh.1,(Nat.mul_le_mul hu hh.2).trans ?_⟩
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    rw [add_mul] at hv
    omega
  · intro i t p hp
    obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hp
    have hh := range_trial h A i (Finset.mem_product.mp hm).2
    have hh' : 0 < high i (t 0) ∧ high i (t 0) ≤ 2^R := partial_size h (t 0) _
    refine ⟨Nat.mul_pos (Nat.sub_pos_of_lt hl) hh'.1,
      (Nat.mul_le_mul ((Nat.sub_le _ _).trans hh) hh'.2).trans ?_⟩
    rw [← pow_add,← Nat.succ_mul]
    exact Nat.pow_le_pow_right (by decide) hv
  intro t
  have hv' : 0 ≤ MinorProb.V I P :=
    Finset.prod_nonneg fun i hi' => zero_le_one.trans (h.size i hi').1
  change 0 ≤ MinorProb.prob t
  unfold MinorProb.prob
  positivity

end FiveCycle.MinorMenu
end

/- Upstream section MinorNumbers. -/
section
open Filter FiveCycle.BandGrid FiveCycle.BandFamily

namespace FiveCycle.MinorNumbers

set_option maxHeartbeats 850000 in
private theorem first {b J y : ℕ} (h : b^(2*(J+230)) ≤ 2^y) :
    b^J * 2^((y+4)/5) * b^230 ≤ 2 * 2^((7*y+9)/10) := by
  apply (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp
  have hb : (b^(J+230))^2 ≤ 2^y := by
    rwa [← pow_mul, mul_comm (J+230) 2]
  have hy : y+2*((y+4)/5) ≤ 2*(1+(7*y+9)/10) := by omega
  calc
    _ = (b^(J+230))^2 * ((2:ℕ)^((y+4)/5))^2 := by rw [← mul_pow, pow_add]; ac_rfl
    _ ≤ (2:ℕ)^y * ((2:ℕ)^((y+4)/5))^2 := Nat.mul_le_mul_right _ hb
    _ = (2:ℕ)^(y + 2*((y+4)/5)) := by rw [← pow_mul, mul_comm ((y+4)/5) 2, ← pow_add]
    _ ≤ (2:ℕ)^(2*(1+(7*y+9)/10)) := Nat.pow_le_pow_right (by decide) hy
    _ = _ := by rw [mul_comm 2 (1+(7*y+9)/10), pow_mul, pow_add, pow_one]

set_option maxHeartbeats 850000 in
private theorem second {b J L c : ℕ} (hb : b^(4*J+460) ≤ 2^L) (hc : c^20 ≤ 2^L) :
    (b^J*c)^2*b^230 ≤ 2^L := by
  have hc' : c^4 ≤ 2^L := by
    by_cases hz : 0 < c
    · exact (Nat.pow_le_pow_right hz (by decide : 4 ≤ 20)).trans hc
    · have hzero : c = 0 := by omega
      simp [hzero]
  have hb' : (b^J * b^J * b^230)^2 ≤ 2^L := by
    rw [← pow_add, ← pow_add, ← pow_mul, show (J+J+230)*2 = 4*J+460 by omega]
    exact hb
  apply (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp
  calc
    _ = (b^J * b^J * b^230)^2 * c^4 := by ring
    _ ≤ (2:ℕ)^L * (2:ℕ)^L := Nat.mul_le_mul hb' hc'
    _ = _ := (pow_two _).symm

set_option maxHeartbeats 850000 in
theorem eventual (J : ℕ) (hJ : 1 ≤ J) : ∀ᶠ b : ℕ in atTop, ∀ I P, Family J b I P →
    ∀ y, (PairTags.tags I P y).Nonempty →
      (b^J * 2^((y+4)/5) * b^230 ≤ 2 * 2^((7*y+9)/10)) ∧
        ∀ i : ↥I, (b^J*(MinorTrial.lowerSet I P i).card)^2 * b^230 ≤ 2^lo J b i.val := by
  filter_upwards [MinorBand.tags_lower J (2*(J+230)) hJ, MinorTrial.card_bound J,
    BandGrid.grows J (10*(4*J+460)+4)] with b htags hcard hg
  intro I P h y hy
  refine ⟨first (htags I P h y hy), fun i => ?_⟩
  exact second (BandSize.lower (K := J) (b := b) (C := 4*J+460) hg i.val).2 (hcard I P h i)

end FiveCycle.MinorNumbers
end

/- Upstream section MinorPrice. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorPrice

open FiveCycle.MinorFilter FiveCycle.MinorMenu FiveCycle.MinorArray FiveCycle.TagChoice FiveCycle.BandFamily FiveCycle.BandGrid
variable {J b m y : ℕ} {I : Finset ℕ} {P : ℕ → Finset ℕ}

set_option maxHeartbeats 850000 in
private theorem frac {a d k : ℕ} (hd : 0 < d) (hb : 1 ≤ b) (h : a*b^230 ≤ k*d) :
    (a:ℝ)*(4/d) ≤ 4*k/(b:ℝ)^230 := by
  have hh : (a:ℝ)*b^230 ≤ (k:ℝ)*d := by exact_mod_cast h
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hh]

set_option maxHeartbeats 850000 in
theorem price_le {ι κ τ : Type} [Fintype ι] (A : Menu ι κ τ)
    (hb : 8+4*Fintype.card ι ≤ b) (hd : 0 < A.den) (hs : ∀ i, 0 < A.scale i)
    (hf : A.picks.card*b^230 ≤ 2*A.den)
    (hp : ∀ i, (A.pairs i).card*b^230 ≤ A.scale i) :
    price A ≤ 1/(b:ℝ)^218 := by
  have hb' : 1 ≤ b := by omega
  calc
    _ ≤ 4*(↑(2:ℕ):ℝ)/b^230 + ∑ _i : ι, 4*(↑(1:ℕ):ℝ)/b^230 := add_le_add (frac hd hb' hf) (Finset.sum_le_sum fun i _ =>
        frac (hs i) hb' (by simpa only [one_mul] using hp i))
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_div_assoc,← add_div,
        div_le_div_iff₀ (by positivity) (by positivity),Nat.cast_ofNat,Nat.cast_one]
      have ht : 8 + 4*(Fintype.card ι:ℝ) ≤ b := by exact_mod_cast hb
      have hh := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (b:ℝ)^218)
      have he := pow_le_pow_right₀ (by exact_mod_cast hb' : (1:ℝ) ≤ b) (by decide : 219 ≤ 230)
      rw [show 219 = 218+1 by rfl,pow_succ] at he
      linarith only [he,hh]

set_option maxHeartbeats 850000 in
theorem cost (h : Family J b I P) (hb : 8+4*J ≤ b) (hm : m+1 ≤ b)
    (hf : b^J * 2^((y+4)/5) * b^230 ≤ 2 * 2^((7*y+9)/10))
    (hp : ∀ i : ↥I, (b^J*(MinorTrial.lowerSet I P i).card)^2 * b^230 ≤ 2^lo J b i.val)
    (A : Arr I P (m+1)) :
    price (data J b y A) ≤ 1/(b:ℝ)^218 := by
  have hc : Fintype.card (Pick I (m+1)) ≤ b^J := by
    simp only [Pick,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,h.card]
    exact Nat.pow_le_pow_left hm _
  refine price_le _ (by rwa [Fintype.card_coe,h.card])
    (by change 0 < 2^((7*y+9)/10); positivity)
    (fun i => by change 0 < 2^lo J b i.val; positivity) ?_ ?_
  · refine le_trans ?_ hf
    simp only [data,Finset.card_product,Finset.card_univ,Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
  intro i
  have ht : (trial A i).card ≤ b^J*(MinorTrial.lowerSet I P i).card := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product,Finset.card_univ]
    exact Nat.mul_le_mul_right _ hc
  refine le_trans (Nat.mul_le_mul_right _ ?_) (hp i)
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product,sq]
  exact Nat.mul_le_mul ht ht

end FiveCycle.MinorPrice
end

/- Upstream section WideStep. -/
section
namespace FiveCycle.WideStep

set_option maxHeartbeats 650000 in
noncomputable def f (z : ℂ) (x : ℝ) : ℂ := Complex.exp (-z * ↑(Real.log x))

set_option maxHeartbeats 650000 in
noncomputable def scale (M : ℝ) : ℝ := Real.exp (-(1/2)*Real.log M)

set_option maxHeartbeats 650000 in
theorem norm {z : ℂ} {M x : ℝ} (hz : 1/2 < z.re) (hM : 1 ≤ M) (hx : M ≤ x) :
    ‖f z x‖ ≤ scale M := by
  have hM₀ : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (hM.trans hx)
  rw [f, scale, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  exact Real.exp_le_exp.mpr (calc
    _ ≤ -(1/2)*Real.log x := mul_le_mul_of_nonneg_right (neg_le_neg hz.le) hlog
    _ ≤ _ := mul_le_mul_of_nonpos_left (Real.log_le_log hM₀ hx) (by norm_num))

set_option maxHeartbeats 650000 in
private theorem diff (z : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (f z) (-z * f z x / (x : ℂ)) x := by
  have he : -z * f z x / (x : ℂ) = f z x * (-z * (↑(x⁻¹) : ℂ)) := by
    rw [Complex.ofReal_inv, div_eq_mul_inv]
    ring
  rw [he]
  exact (((Real.hasDerivAt_log hx.ne').ofReal_comp).const_mul (-z)).cexp

set_option maxHeartbeats 650000 in
private theorem diff_norm {z : ℂ} {M x : ℝ} (hz : 1/2 < z.re) (hM : 1 ≤ M) (h : M ≤ x) :
    ‖deriv (f z) x‖ ≤ ‖z‖ * scale M / M := by
  have hM₀ : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hx : 0 < x := hM₀.trans_le h
  rw [(diff z hx).deriv, norm_div, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg hx.le]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (norm hz hM h) (norm_nonneg _))
    hx.le).trans (div_le_div_of_nonneg_left (by unfold scale; positivity) hM₀ h)

set_option maxHeartbeats 650000 in
private theorem reg_diff (z : ℂ) (y : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u : ℝ => (u : ℂ)*f z u + (u : ℂ)*((z-1)*f z y))
      ((z-1)*(f z y-f z x)) x := by
  have hi : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 x := by
    simpa only [Complex.ofReal_one] using (hasDerivAt_id' x).ofReal_comp
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have he : (z-1)*(f z y-f z x) =
      (1*f z x + (x : ℂ)*(-z*f z x/(x : ℂ))) + 1*((z-1)*f z y) := by
    field_simp [hxC]
    ring
  rw [he]
  exact (hi.mul (diff z hx)).add (hi.mul_const ((z-1)*f z y))

set_option maxHeartbeats 650000 in
theorem bounds {z : ℂ} {M n : ℝ} (hz : 1/2 < z.re) (hM : 1 ≤ M) (hn : M ≤ n) :
    ‖f z n - f z (n+1)‖ ≤ ‖z‖ * scale M / M ∧
    ‖(↑(n+1) : ℂ)*f z (n+1) - (n : ℂ)*f z n + (z-1)*f z (n+1)‖ ≤
      ‖z-1‖*(‖z‖*scale M/M) := by
  let L : ℝ := ‖z‖*scale M/M
  have hL : 0 ≤ L := by unfold L scale; positivity
  have hs : Convex ℝ (Set.Icc n (n+1)) := convex_Icc _ _
  have hnle : n ≤ n+1 := by linarith
  have hleft : n ∈ Set.Icc n (n+1) := ⟨le_rfl, hnle⟩
  have hright : n+1 ∈ Set.Icc n (n+1) := ⟨hnle, le_rfl⟩
  have hx₀ (x : ℝ) (hx : x ∈ Set.Icc n (n+1)) : 0 < x :=
    (zero_lt_one.trans_le hM).trans_le (hn.trans hx.1)
  have hLip (x : ℝ) (hx : x ∈ Set.Icc n (n+1)) : ‖f z (n+1)-f z x‖ ≤ L := by
    have h := hs.norm_image_sub_le_of_norm_deriv_le
      (fun u hu => (diff z (hx₀ u hu)).differentiableAt)
      (fun u hu => diff_norm hz hM (hn.trans hu.1)) hx hright
    refine h.trans (mul_le_of_le_one_right hL ?_)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hx.2)]
    linarith only [hx.1]
  constructor
  · rw [norm_sub_rev]
    exact hLip n hleft
  · let g (x : ℝ) : ℂ := (x : ℂ)*f z x + (x : ℂ)*((z-1)*f z (n+1))
    have hg (x : ℝ) (hx : x ∈ Set.Icc n (n+1)) :
        HasDerivAt g ((z-1)*(f z (n+1)-f z x)) x :=
      reg_diff z (n+1) (hx₀ x hx)
    have hinc : ‖g (n+1)-g n‖ ≤ ‖z-1‖*L := by
      have h := hs.norm_image_sub_le_of_norm_deriv_le
        (fun x hx => (hg x hx).differentiableAt)
        (fun x hx => by
          rw [(hg x hx).deriv, norm_mul]
          exact mul_le_mul_of_nonneg_left (hLip x hx) (norm_nonneg _))
        hleft hright
      simpa only [show n+1-n = 1 by ring, norm_one, mul_one] using h
    convert hinc using 1
    congr 1
    unfold g
    push_cast
    ring

end FiveCycle.WideStep
end

/- Upstream section TwistSeries. -/
section
open scoped BigOperators Classical

namespace FiveCycle.TwistSeries

open scoped  ArithmeticFunction
open LSeries DirichletCharacter FiveCycle.SieveTwist FiveCycle.SieveZero

set_option maxHeartbeats 850000 in
noncomputable def spin (t : ℝ) (n : ℕ) :=
  Complex.exp (-(↑(Real.log n):ℂ) * (t*Complex.I))

set_option maxHeartbeats 850000 in
noncomputable def value (f : ℂ → ℂ) (a t : ℝ) :=
  a * (logDeriv f (center a+t*Complex.I)).re

set_option maxHeartbeats 850000 in
theorem norm_spin (t : ℝ) (n : ℕ) : ‖spin t n‖ = 1 := by
  simp only [spin,Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.neg_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,neg_zero,
    zero_mul,sub_zero,Real.exp_zero]

set_option maxHeartbeats 850000 in
theorem twice (t : ℝ) (n : ℕ) : spin (2*t) n = spin t n ^ 2 := by
  unfold spin
  rw [sq,← Complex.exp_add]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 850000 in
theorem term_shift (f : ℕ → ℂ) (a t : ℝ) (n : ℕ) :
    term f (center a+t*Complex.I) n = term f (center a) n * spin t n := by
  by_cases hn : n = 0
  · simp [hn]
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  rw [term_of_ne_zero hn,term_of_ne_zero hn,Complex.cpow_def_of_ne_zero hn',
    Complex.cpow_def_of_ne_zero hn',← Complex.natCast_log,spin, mul_add,
    Complex.exp_add,neg_mul,Complex.exp_neg]
  ring

set_option maxHeartbeats 850000 in
theorem series {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    HasSum (fun n : ℕ => mass a n * (χ (n : ZMod q) * spin t n).re)
      (-value (LFunction χ) a t) := by
  have hs : 1 < (center a+t*Complex.I).re := by simp [center,ha]
  have h := (LSeriesSummable_twist_vonMangoldt χ hs).hasSum
  change HasSum _ (LSeries ((fun n : ℕ => (χ n : ℂ)) * (fun n : ℕ => (Λ n : ℂ))) (center a+t*Complex.I)) at h
  rw [LSeries_twist_vonMangoldt_eq χ hs, ← deriv_LFunction_eq_deriv_LSeries χ hs,
    ← LFunction_eq_LSeries χ hs,neg_div,← logDeriv_apply] at h
  have hh := (Complex.hasSum_re h).mul_left a
  rw [Complex.neg_re,mul_neg] at hh
  refine hh.congr_fun ?_
  intro n
  by_cases hn : n = 0
  · simp [hn,mass]
  have he := FiveCycle.SieveTaylor.log_term ((fun n : ℕ => (χ n : ℂ)) * (fun n : ℕ => (Λ n : ℂ))) (1+a) 0 (Nat.pos_of_ne_zero hn)
  rw [Function.iterate_zero_apply, Complex.ofReal_add, Complex.ofReal_one] at he
  rw [term_shift]
  unfold center mass
  rw [he,Pi.mul_apply]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

end FiveCycle.TwistSeries
end

/- Upstream section BalanceWave. -/
section
open scoped BigOperators Classical

namespace FiveCycle.BalanceWave

open scoped  ArithmeticFunction
open LSeries DirichletCharacter FiveCycle.MasterCrt FiveCycle.ShortJoin
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {z : ℂ}

set_option maxHeartbeats 850000 in
noncomputable def wave (χ : DirichletCharacter ℂ q) (z : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else χ n * Complex.exp (-z * ↑(Real.log n))

omit [NeZero q] in
set_option maxHeartbeats 850000 in
private theorem eqn (g : ℕ → ℝ) (n : ℕ) :
    term (fun n => χ n * (g n:ℂ)) z n = (g n:ℂ) * wave χ z n := by
  by_cases hn : n = 0
  · simp [hn,wave]
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  rw [term_of_ne_zero hn,wave,if_neg hn,Complex.cpow_def_of_ne_zero hn',
    ← Complex.natCast_log,neg_mul,Complex.exp_neg,mul_comm z]
  ring

set_option maxHeartbeats 850000 in
theorem basic (hz : 1 < z.re) : HasSum (wave χ z) (LFunction χ z) := by
  rw [LFunction_eq_LSeries χ hz]
  refine (χ.LSeriesSummable_of_one_lt_re hz).hasSum.congr_fun ?_
  intro n
  simpa only [Complex.ofReal_one,mul_one,one_mul] using (eqn χ (z:=z) (fun _ => 1) n).symm

set_option maxHeartbeats 850000 in
theorem mangoldt (hz : 1 < z.re) :
    HasSum (fun n => (Λ n:ℂ) * wave χ z n) (-logDeriv (LFunction χ) z) := by
  have h := (LSeriesSummable_twist_vonMangoldt χ hz).hasSum
  change HasSum _ (LSeries ((fun n : ℕ => (χ n : ℂ)) * (fun n : ℕ => (Λ n : ℂ))) z) at h
  rw [LSeries_twist_vonMangoldt_eq χ hz,← deriv_LFunction_eq_deriv_LSeries χ hz,
    ← LFunction_eq_LSeries χ hz,neg_div,← logDeriv_apply] at h
  exact h.congr_fun (fun n => (eqn χ (z:=z) Λ n).symm)

set_option maxHeartbeats 850000 in
theorem multiple {d : ℕ} (hd : 0 < d) (hz : 1 < z.re) :
    HasSum (fun n : ℕ => if d ∣ n then wave χ z n else 0)
      (wave χ z d * LFunction χ z) := by
  have hi : Function.Injective (fun n : ℕ => d*n) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h
  refine (hi.hasSum_iff (fun n hn => if_neg (show ¬d ∣ n from fun ⟨k,hk⟩ => hn ⟨k,hk.symm⟩))).mp ?_
  refine ((basic χ hz).mul_left (wave χ z d)).congr_fun ?_
  intro n
  rw [Function.comp_apply,if_pos (dvd_mul_right d n)]
  by_cases hn : n = 0
  · simp [hn,wave]
  rw [wave,wave,wave,if_neg hd.ne',if_neg hn,if_neg (mul_ne_zero hd.ne' hn),
    Nat.cast_mul,map_mul,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
    Complex.ofReal_add,mul_add,Complex.exp_add]
  ring

set_option maxHeartbeats 850000 in
noncomputable def poly (A : Family) (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
  ∑ F ∈ A, (-1:ℂ)^F.card * wave χ z (modulus F)

set_option maxHeartbeats 850000 in
theorem finite {A : Family} (hp : ∀ F ∈ A, Primes F) (hz : 1 < z.re) :
    HasSum (fun n => (eval A (ShortCount.test Nat.primeFactors n):ℂ) * wave χ z n)
      (poly A χ z * LFunction χ z) := by
  let f (F : Finset ℕ) (n : ℕ) := (-1:ℂ)^F.card *
    (if modulus F ∣ n then wave χ z n else 0)
  have he (F : Finset ℕ) (hF : F ∈ A) :
      HasSum (f F) ((-1:ℂ)^F.card * wave χ z (modulus F) * LFunction χ z) := by
    have hd : 0 < modulus F := Finset.prod_pos fun p h => (hp F hF p h).pos
    rw [mul_assoc]
    exact (multiple χ hd hz).mul_left _
  rw [poly,Finset.sum_mul]
  refine (hasSum_sum he).congr_fun ?_
  intro n
  by_cases hn : n = 0
  · simp [f,hn,wave]
  rw [eval,Complex.ofReal_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun F hF => ?_
  have h := Nat.prod_primeFactors_dvd_iff (n:=modulus F) hn
  rw [show (modulus F).primeFactors = F from Nat.primeFactors_prod (hp F hF)] at h
  change modulus F ∣ n ↔ F ⊆ n.primeFactors at h
  simp only [Finset.prod_neg,ShortCount.indicator,← h]
  by_cases hd : modulus F ∣ n <;> simp [f,hd]

end FiveCycle.BalanceWave
end

/- Upstream section WideDiff. -/
section
open scoped BigOperators Classical

namespace FiveCycle.WideDiff

open DirichletCharacter FiveCycle.BalanceWave FiveCycle.WideStep
variable {q M n : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {z : ℂ}

set_option maxHeartbeats 850000 in
private theorem sum_range_eq_sum_zmod {M : ℕ} [NeZero M] (w : ZMod M → ℂ) :
    (∑ i ∈ Finset.range M, w (i : ZMod M)) = ∑ z : ZMod M, w z := by
  let e : Fin M ≃ ZMod M :=
    { toFun := fun i => (i.val : ZMod M)
      invFun := fun z => ⟨z.val, z.val_lt⟩
      left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := ZMod.natCast_zmod_val }
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv e (fun i => w (i.val : ZMod M)) w (fun _ => rfl)

set_option maxHeartbeats 850000 in
private theorem partial_of_nontrivial {m : ℕ} [NeZero m]
    (f : DirichletCharacter ℂ m) (hf : f ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, f (n : ZMod m)‖ ≤ (m : ℝ) := by
  refine PeriodRemainder.partial_le (fun n => f (n : ZMod m)) m (NeZero.pos m) ?_ ?_
    (fun n => f.norm_le_one _) N
  · intro n
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  · rw [sum_range_eq_sum_zmod f]
    exact MulChar.sum_eq_zero_of_ne_one hf

set_option maxHeartbeats 850000 in
noncomputable def g (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
  if χ = 1 then z-1 else 1

set_option maxHeartbeats 850000 in
noncomputable def B (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  if χ = 1 then 0 else ∑ i ∈ Finset.Ioc 0 n, χ i

set_option maxHeartbeats 850000 in
noncomputable def S (χ : DirichletCharacter ℂ q) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ Finset.Ioc 0 n, wave χ z i

set_option maxHeartbeats 850000 in
noncomputable def Q (χ : DirichletCharacter ℂ q) (n : ℕ) (z : ℂ) : ℂ :=
  g χ z * S χ n z + if χ = 1 then (n:ℂ)*f z n else 0

set_option maxHeartbeats 850000 in
noncomputable def R (χ : DirichletCharacter ℂ q) (n : ℕ) (z : ℂ) : ℂ :=
  Q χ n z - g χ z * B χ n * f z n

set_option maxHeartbeats 850000 in
theorem partial_bound (χ : DirichletCharacter ℂ q) (n : ℕ) : ‖B χ n‖ ≤ 2*(q:ℝ) := by
  by_cases h : χ = 1
  · rw [B,if_pos h,norm_zero]
    positivity
  rw [B,if_neg h]
  exact SieveInterval.shift (fun i => χ (i : ZMod q)) (partial_of_nontrivial χ h) (Nat.zero_le n)

omit [NeZero q] in
set_option maxHeartbeats 850000 in
theorem diff (χ : DirichletCharacter ℂ q) (n : ℕ) : Differentiable ℂ (Q χ n) := by
  have hs : Differentiable ℂ (S χ n) := by
    unfold S
    refine Differentiable.fun_sum fun i hi => ?_
    have h := (Finset.mem_Ioc.mp hi).1
    simp only [wave,if_neg h.ne']
    fun_prop
  by_cases h : χ = 1
  · unfold Q g
    simp only [if_pos h]
    unfold f
    fun_prop
  unfold Q g
  simp only [if_neg h,one_mul,add_zero]
  exact hs

set_option maxHeartbeats 850000 in
theorem step (hχ : χ.IsPrimitive) (hz : 1/2 < z.re) (hM : 1 ≤ M) (hn : M ≤ n) :
    ‖R χ (n+1) z - R χ n z‖ ≤ 2*(q:ℝ) * ‖g χ z‖ * (‖z‖ * scale M / M) := by
  obtain ⟨hl,hu⟩ := WideStep.bounds hz (Nat.one_le_cast.mpr hM) (Nat.cast_le.mpr hn)
  have he : S χ (n+1) z = S χ n z + χ (↑(n+1 : ℕ)) * f z (↑(n+1 : ℕ)) := by
    rw [S,S,Finset.sum_Ioc_succ_top (Nat.zero_le n)]
    simp [wave,f]
  by_cases h : χ = 1
  · have hq : q = 1 := hχ.symm.trans (eq_one_iff_conductor_eq_one.mp h)
    subst q
    have hc : χ (↑(n+1 : ℕ)) = 1 := by rw [Subsingleton.eq_one (↑(n+1 : ℕ) : ZMod 1),map_one]
    rw [hc,one_mul] at he
    have hid : R χ (n+1) z - R χ n z =
        (↑((n:ℝ)+1):ℂ)*f z (n+1) - (n:ℂ)*f z n + (z-1)*f z (n+1) := by
      simp only [R,Q,B,g,if_pos h,he]
      push_cast
      ring
    rw [hid,g,if_pos h,Nat.cast_one,mul_one]
    refine hu.trans ?_
    have hp : 0 ≤ scale M := (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (z-1)]) (by positivity)
  have hid : R χ (n+1) z - R χ n z = B χ n * (f z n - f z (n+1)) := by
    simp only [R,Q,B,g,if_neg h,he,Finset.sum_Ioc_succ_top (Nat.zero_le n)]
    push_cast
    ring
  rw [hid,norm_mul,g,if_neg h,norm_one,mul_one]
  exact mul_le_mul (partial_bound χ n) hl (norm_nonneg _) (by positivity)

end FiveCycle.WideDiff
end
