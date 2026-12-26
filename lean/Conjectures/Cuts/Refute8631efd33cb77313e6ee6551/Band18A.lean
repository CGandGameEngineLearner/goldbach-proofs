import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band17
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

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


/- Upstream section ArcFourier. -/
section
open scoped BigOperators

namespace FiveCycle.ArcFourier

set_option maxHeartbeats 850000 in
private def diff (x : ℕ × ℕ) : ℤ := (x.1:ℤ)-(x.2:ℤ)

set_option maxHeartbeats 850000 in
private def pairs (m : ℕ) : Finset (ℕ × ℕ) := Finset.range m ×ˢ Finset.range m

set_option maxHeartbeats 850000 in
private theorem card_fiber (m : ℕ) (k : ℤ) :
    ((pairs m).filter (fun x => diff x = k)).card = m-k.natAbs := by
  let F := (pairs m).filter (fun x => diff x = k)
  let A := max 0 (-k)
  let B := min (m:ℤ) ((m:ℤ)-k)
  have hmem (x : ℕ × ℕ) (hx : x ∈ F) : x.1 < m ∧ x.2 < m ∧ diff x = k := by
    obtain ⟨hx', he⟩ := Finset.mem_filter.mp hx
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hx'
    exact ⟨Finset.mem_range.mp h₁, Finset.mem_range.mp h₂, he⟩
  have hc : F.card = (Finset.Ico A B).card := by
    refine Finset.card_bij (fun x _ => (x.2:ℤ)) ?_ ?_ ?_
    · intro x hx
      obtain ⟨h₁, h₂, he⟩ := hmem x hx
      unfold diff at he
      refine Finset.mem_Ico.mpr ⟨max_le_iff.mpr ⟨by omega, by omega⟩,
        lt_min_iff.mpr ⟨by omega, by omega⟩⟩
    · intro x hx y hy he
      have h₁ := (hmem x hx).2.2
      have h₂ := (hmem y hy).2.2
      unfold diff at h₁ h₂
      exact Prod.ext (by omega) (by omega)
    · intro y hy
      obtain ⟨hyA, hyB⟩ := Finset.mem_Ico.mp hy
      have hy0 : 0 ≤ y := (le_max_left 0 (-k)).trans hyA
      have hyk : 0 ≤ y+k := by
        have hle := (le_max_right 0 (-k)).trans hyA
        omega
      have hym : y < (m:ℤ) := hyB.trans_le (min_le_left _ _)
      have hykm : y+k < (m:ℤ) := by
        have hlt := hyB.trans_le (min_le_right _ _)
        omega
      refine ⟨((y+k).toNat,y.toNat), Finset.mem_filter.mpr ⟨?_, ?_⟩, Int.toNat_of_nonneg hy0⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      · change (↑((y+k).toNat):ℤ) - (↑(y.toNat):ℤ) = k
        rw [Int.toNat_of_nonneg hyk, Int.toNat_of_nonneg hy0]
        ring
  change F.card = _
  rw [hc, Int.card_Ico]
  change (min (m:ℤ) ((m:ℤ)-k) - max 0 (-k)).toNat = m-k.natAbs
  by_cases hk : 0 ≤ k
  · rw [min_eq_right (by omega : (m:ℤ)-k ≤ m), max_eq_left (by omega : -k ≤ 0)]
    have hk' : (k.natAbs:ℤ) = k := by rw [Int.natCast_natAbs, abs_of_nonneg hk]
    omega
  · rw [min_eq_left (by omega : (m:ℤ) ≤ (m:ℤ)-k), max_eq_right (by omega : 0 ≤ -k)]
    have hk' : (k.natAbs:ℤ) = -k := by rw [Int.natCast_natAbs, abs_of_nonpos (by omega)]
    omega

set_option maxHeartbeats 850000 in
theorem expand (m : ℕ) (θ : ℝ) :
    (ArcFejer.L m θ : ℂ) =
      ∑ k ∈ Finset.Icc (-(m:ℤ)) (m:ℤ),
        (↑(((m:ℝ)-|(k:ℝ)|)/(m:ℝ)) : ℂ) * ArcNode.e (θ*(k:ℝ)) := by
  let A := Finset.Icc (-(m:ℤ)) (m:ℤ)
  let f (k : ℤ) := ArcNode.e (θ*(k:ℝ))
  have hmap (x : ℕ × ℕ) (hx : x ∈ pairs m) : diff x ∈ A := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hx
    have h₁' := Finset.mem_range.mp h₁
    have h₂' := Finset.mem_range.mp h₂
    exact Finset.mem_Icc.mpr ⟨by unfold diff; omega, by unfold diff; omega⟩
  have hsum : (∑ j ∈ Finset.range m, ∑ j' ∈ Finset.range m,
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*(θ:ℂ)*((j:ℂ)-(j':ℂ)))) =
      ∑ x ∈ pairs m, f (diff x) := by
    rw [pairs, Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
    simp only [f, diff, ArcNode.e, Complex.ofReal_mul, Int.cast_sub, Int.cast_natCast,
      Complex.ofReal_sub, Complex.ofReal_natCast]
    congr 1
    ring
  rw [ArcFejer.expand, hsum, ← Finset.sum_fiberwise_of_maps_to' hmap f, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkAbs : |k| ≤ (m:ℤ) := abs_le.mpr (Finset.mem_Icc.mp hk)
  have hkNat : k.natAbs ≤ m := Int.ofNat_le.mp (by simpa only [Int.natCast_natAbs] using hkAbs)
  have hCard : (((pairs m).filter (fun x => diff x = k)).card : ℝ) = (m:ℝ)-|(k:ℝ)| := calc
    _ = (m:ℝ)-(k.natAbs:ℝ) := by rw [card_fiber, Nat.cast_sub hkNat]
    _ = _ := by rw [← Int.cast_natCast k.natAbs, Int.natCast_natAbs, Int.cast_abs]
  rw [Finset.sum_const, nsmul_eq_mul,
    ← Complex.ofReal_natCast ((pairs m).filter (fun x => diff x = k)).card, hCard, Complex.ofReal_div,
    Complex.ofReal_natCast]
  change (↑((m:ℝ)-|(k:ℝ)|) * f k) / (m:ℂ) = _ / (m:ℂ) * f k
  ring

end FiveCycle.ArcFourier
end

/- Upstream section ArcSmooth. -/
section
open scoped BigOperators Classical

namespace FiveCycle.ArcSmooth

open FiveCycle.ArcGrid FiveCycle.ArcNode
variable {M m : ℕ} [NeZero M] {P : ℝ}

set_option maxHeartbeats 850000 in
noncomputable def pt (P : ℝ) (j : ZMod M) : ℝ := P * ((j.val:ℝ) / M - 1/2)
set_option maxHeartbeats 850000 in
noncomputable def L (m : ℕ) (P z : ℝ) (j : ZMod M) : ℝ :=
  ArcFejer.L m ((z - pt P j) / P)
set_option maxHeartbeats 850000 in
noncomputable def prob (m : ℕ) (P z : ℝ) (j : ZMod M) := L m P z j / (M:ℝ)
set_option maxHeartbeats 850000 in
noncomputable def slope (m : ℕ) (k : ℤ) := ((m:ℝ)-|(k:ℝ)|)/(m:ℝ)
set_option maxHeartbeats 850000 in
noncomputable def amp (m : ℕ) (P z : ℝ) (k : ℤ) :=
  (slope m k:ℂ) * e ((z/P + 1/2)*(k:ℝ))

set_option maxHeartbeats 850000 in
theorem norm_e (t : ℝ) : ‖e t‖ = 1 := by
  rw [e,Complex.norm_exp]
  simp

set_option maxHeartbeats 850000 in
theorem e_add (x y : ℝ) : e (x+y) = e x * e y := by
  rw [e,e,e,Complex.ofReal_add,mul_add,Complex.exp_add]

set_option maxHeartbeats 850000 in
theorem wave_eq (k : ℤ) (j : ZMod M) :
    wave k j = e (-(j.val:ℝ)/M * k) := by
  have he : j * -(k:ZMod M) = (↑(↑j.val:ℤ):ZMod M) * (↑(-k):ZMod M) := by
    simp
  rw [wave,he,ArcWave.eq_exp,e]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 850000 in
theorem expand (m : ℕ) (hP : 0 < P) (z : ℝ) (j : ZMod M) :
    (L m P z j : ℂ) = poly m (amp m P z) j := by
  rw [L,ArcFourier.expand,poly]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [amp,wave_eq,mul_assoc,← e_add]
  unfold slope
  congr 2
  unfold pt
  field_simp
  ring

set_option maxHeartbeats 850000 in
theorem mass (hm : 0 < m) (h : 2*m < M) (hP : 0 < P) (z : ℝ) :
    (∑ j : ZMod M, prob m P z j) = 1 := by
  apply Complex.ofReal_injective
  simp only [prob,← Finset.sum_div,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_natCast,expand m hP z,Complex.ofReal_one]
  rw [average h]
  simp [amp,slope,e,hm.ne']

end FiveCycle.ArcSmooth
end

/- Upstream section ArcRow. -/
section
open scoped Classical

namespace FiveCycle.ArcRow

set_option maxHeartbeats 650000 in
theorem bound {M : ℕ} [NeZero M] (j : ZMod M) {P X : ℝ}
    (hP : 0 < P) (hX : 0 < X) (hPM : P*X ≤ (M:ℝ)) :
    ((Finset.univ.filter (fun i : ZMod M => |ArcSmooth.pt P j - ArcSmooth.pt P i| ≤ 3/X)).card : ℝ)
      ≤ 7*(M:ℝ)/(P*X) := by
  let S := Finset.univ.filter (fun i : ZMod M => |ArcSmooth.pt P j - ArcSmooth.pt P i| ≤ 3/X)
  let R : ℝ := 3*(M:ℝ)/(P*X)
  let r := ⌊R⌋₊
  let d (i : ZMod M) : ℤ := (j.val:ℤ)-(i.val:ℤ)
  have hPX : 0 < P*X := mul_pos hP hX
  have hM : 0 < (M:ℝ) := hPX.trans_le hPM
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have he (i : ZMod M) : ArcSmooth.pt P j - ArcSmooth.pt P i = P*(d i:ℝ)/(M:ℝ) := by
    simp only [ArcSmooth.pt, d, Int.cast_sub, Int.cast_natCast]
    ring
  have hmap (i : ZMod M) (hi : i ∈ S) : d i ∈ Finset.Icc (-(r:ℤ)) (r:ℤ) := by
    have hg := (Finset.mem_filter.mp hi).2
    rw [he, abs_div, abs_mul, abs_of_pos hP, abs_of_pos hM] at hg
    have hwide : |(d i:ℝ)| ≤ R := by
      apply (le_div_iff₀ hPX).mpr
      have hh := (div_le_div_iff₀ hM hX).mp hg
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hh
    have hnat : (d i).natAbs ≤ r := (Nat.le_floor_iff hR).mpr (by
      rw [← Int.cast_natCast (d i).natAbs, Int.natCast_natAbs, Int.cast_abs]
      exact hwide)
    apply Finset.mem_Icc.mpr
    apply abs_le.mp
    simpa only [Int.natCast_natAbs] using Int.ofNat_le.mpr hnat
  have hinj : Set.InjOn d (S : Set (ZMod M)) := by
    intro i _ i' _ hh
    apply ZMod.val_injective M
    unfold d at hh
    omega
  have hcard : S.card ≤ 2*r+1 := calc
    _ ≤ (Finset.Icc (-(r:ℤ)) (r:ℤ)).card := Finset.card_le_card_of_injOn d hmap hinj
    _ = _ := by rw [Int.card_Icc]; omega
  have hOne : 1 ≤ (M:ℝ)/(P*X) := (le_div_iff₀ hPX).mpr (by simpa only [one_mul] using hPM)
  have hr : (r:ℝ) ≤ R := Nat.floor_le hR
  change (S.card:ℝ) ≤ _
  calc
    _ ≤ 2*(r:ℝ)+1 := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
        (Nat.cast_le (α := ℝ)).mpr hcard
    _ ≤ 2*R+(M:ℝ)/(P*X) := by linarith only [hr, hOne]
    _ = _ := by unfold R; ring

end FiveCycle.ArcRow
end

/- Upstream section ArcLipschitz. -/
section
namespace FiveCycle.ArcLipschitz

set_option maxHeartbeats 650000 in
private theorem phase_eq (a : ℝ) :
    ArcNode.e a = Complex.exp (Complex.I * (↑(2*Real.pi*a : ℝ) : ℂ)) := by
  unfold ArcNode.e
  congr 1
  push_cast
  ring

set_option maxHeartbeats 650000 in
theorem phase (a b : ℝ) : ‖ArcNode.e a - ArcNode.e b‖ ≤ 8*|a-b| := by
  have he : ArcNode.e a = ArcNode.e b * ArcNode.e (a-b) := by
    unfold ArcNode.e
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hb : ‖ArcNode.e b‖ = 1 := by rw [phase_eq, Complex.norm_exp_I_mul_ofReal]
  calc
    _ = ‖ArcNode.e (a-b) - 1‖ := by
      rw [he, show ArcNode.e b * ArcNode.e (a-b) - ArcNode.e b =
        ArcNode.e b * (ArcNode.e (a-b) - 1) by ring, norm_mul, hb, one_mul]
    _ ≤ |2*Real.pi*(a-b)| := by
      rw [phase_eq, ← Real.norm_eq_abs]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = (2*Real.pi)*|a-b| := by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [Real.pi_lt_four]) (abs_nonneg _)

set_option maxHeartbeats 650000 in
private theorem exp_four : Real.exp 4 ≤ 64 := calc
  _ = (Real.exp 1)^4 := by simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 4
  _ ≤ (11/4:ℝ)^4 := pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_one_lt_d9.le.trans (by norm_num)) _
  _ ≤ _ := by norm_num

set_option maxHeartbeats 650000 in
private theorem upper_ordered {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 4) :
    Real.exp b - Real.exp a ≤ 64*(b-a) := by
  have he : Real.exp b * Real.exp (a-b) = Real.exp a := by
    rw [← Real.exp_add, show b+(a-b) = a by ring]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a-b)) (Real.exp_pos b).le
  rw [he] at h
  have hB := (Real.exp_le_exp.mpr hb).trans exp_four
  have hdiff : Real.exp b - Real.exp a ≤ Real.exp b * (b-a) := by nlinarith only [h]
  exact hdiff.trans (mul_le_mul_of_nonneg_right hB (sub_nonneg.mpr hab))

set_option maxHeartbeats 650000 in
theorem exp_upper {a b : ℝ} (ha : a ≤ 4) (hb : b ≤ 4) :
    |Real.exp a - Real.exp b| ≤ 64*|a-b| := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hab)), abs_of_nonpos (sub_nonpos.mpr hab)]
    linarith only [upper_ordered hab hb]
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)), abs_of_nonneg (sub_nonneg.mpr hba)]
    exact upper_ordered hba ha

set_option maxHeartbeats 650000 in
private theorem lower_ordered {a b : ℝ} (hab : a ≤ b) (ha : -1 ≤ a) :
    b-a ≤ 3*(Real.exp b - Real.exp a) := by
  have he : Real.exp a * Real.exp (b-a) = Real.exp b := by
    rw [← Real.exp_add, show a+(b-a) = b by ring]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b-a)) (Real.exp_pos a).le
  rw [he] at h
  have hdiff : Real.exp a * (b-a) ≤ Real.exp b - Real.exp a := by nlinarith only [h]
  have hmin : (1/3:ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) Real.exp_one_lt_three.le
  have hA := hmin.trans (Real.exp_le_exp.mpr ha)
  have he' := (mul_le_mul_of_nonneg_right hA (sub_nonneg.mpr hab)).trans hdiff
  linarith only [he']

set_option maxHeartbeats 650000 in
theorem exp_lower {a b : ℝ} (ha : -1 ≤ a) (hb : -1 ≤ b) :
    |a-b| ≤ 3*|Real.exp a - Real.exp b| := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hab))]
    linarith only [lower_ordered hab ha]
  · rw [abs_of_nonneg (sub_nonneg.mpr hba), abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba))]
    exact lower_ordered hba hb

end FiveCycle.ArcLipschitz
end

/- Upstream section ArcClip. -/
section
open scoped BigOperators Classical

namespace FiveCycle.ArcClip

open FiveCycle.ArcNode FiveCycle.ArcLipschitz FiveCycle.ArcSmooth

set_option maxHeartbeats 850000 in
def inside (x : ℝ) := -1 ≤ x ∧ x ≤ 4

set_option maxHeartbeats 850000 in
noncomputable def arg (X x y : ℝ) := X * (Real.exp x - Real.exp y)
set_option maxHeartbeats 850000 in
noncomputable def clip (X lam a b : ℝ) :=
  if inside a ∧ inside b then K lam (arg X a b) else 0
set_option maxHeartbeats 850000 in
noncomputable def edge (d : ℝ) : ℝ := if d = 0 then 1 else 0
set_option maxHeartbeats 850000 in
noncomputable def band (w : ℝ) : ℝ := if |w| ≤ 1 then 1 else 0

variable {X x y a b w d : ℝ}

set_option maxHeartbeats 850000 in
theorem move (hx : x ≤ 3) (hy : y ≤ 3) (ha : inside a) (hb : inside b) (hX : 0 ≤ X) :
    |arg X x y - arg X a b| ≤ 64*X * (|x-a| + |y-b|) := by
  have he : arg X x y - arg X a b =
      X * ((Real.exp x - Real.exp a) - (Real.exp y - Real.exp b)) := by unfold arg; ring
  rw [he,abs_mul,abs_of_nonneg hX]
  exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
    (exp_upper (by linarith : x ≤ 4) ha.2) (exp_upper (by linarith : y ≤ 4) hb.2))) hX).trans_eq
      (by ring)

set_option maxHeartbeats 850000 in
noncomputable def gap (w : ℝ) := abs (|w| - 1)
set_option maxHeartbeats 850000 in
noncomputable def rate (w lam : ℝ) := 1 / gap w + 8 * |lam| * band w

set_option maxHeartbeats 850000 in
theorem rate_nonneg (w lam : ℝ) : 0 ≤ rate w lam := by
  unfold rate gap band
  split <;> positivity

set_option maxHeartbeats 850000 in
private theorem jump (lam : ℝ) (hd : gap w ≤ d) :
    1 ≤ edge (gap w) + rate w lam * d := by
  have hn : 0 ≤ gap w := abs_nonneg _
  by_cases hz : gap w = 0
  · rw [edge,if_pos hz]
    exact le_add_of_nonneg_right (mul_nonneg (rate_nonneg _ _) (hn.trans hd))
  have hp := lt_of_le_of_ne hn (Ne.symm hz)
  have he : 1 / gap w ≤ rate w lam := by
    unfold rate band
    exact le_add_of_nonneg_right (by split <;> positivity)
  rw [edge,if_neg hz,zero_add]
  exact le_trans (le_of_eq (div_mul_cancel₀ (1:ℝ) hz).symm)
    (mul_le_mul he hd hn (rate_nonneg _ _))

set_option maxHeartbeats 850000 in
theorem point (hx : 0 ≤ x ∧ x ≤ 3) (hy : 0 ≤ y ∧ y ≤ 3) (hX : 1 ≤ X) (lam : ℝ)
    (hw : w = arg X x y) :
    ‖K lam w - clip X lam a b‖ ≤ edge (gap w) +
      (rate w lam * (64 * X)) * (|x-a| + |y-b|) := by
  rw [mul_assoc (rate w lam)]
  have he : 0 ≤ edge (gap w) := by unfold edge; split <;> norm_num
  have hn := add_nonneg he (mul_nonneg (rate_nonneg w lam)
    (show 0 ≤ 64*X*(|x-a| + |y-b|) by
      have : 0 ≤ X := by linarith
      positivity))
  by_cases hi : inside a ∧ inside b
  · rw [clip,if_pos hi]
    have hm := move hx.2 hy.2 hi.1 hi.2 (by linarith : 0 ≤ X)
    rw [← hw] at hm
    have hh := (abs_abs_sub_abs_le_abs_sub w (arg X a b)).trans hm
    rw [abs_le] at hh
    by_cases hw' : |w| ≤ 1 <;> by_cases hu : |arg X a b| ≤ 1
    · rw [K,K,if_pos hw',if_pos hu]
      refine (ArcLipschitz.phase _ _).trans ?_
      rw [← mul_sub,abs_mul,← mul_assoc]
      have h' : 8 * |lam| ≤ rate w lam := by
        rw [rate,band,if_pos hw',mul_one]
        exact le_add_of_nonneg_left (by unfold gap; positivity)
      exact le_add_of_nonneg_of_le he
        (mul_le_mul h' hm (abs_nonneg _) (rate_nonneg _ _))
    · rw [K,K,if_pos hw',if_neg hu,sub_zero,norm_e]
      exact jump lam (by unfold gap; rw [abs_le]; constructor <;> linarith)
    · rw [K,K,if_neg hw',if_pos hu,zero_sub,norm_neg,norm_e]
      exact jump lam (by unfold gap; rw [abs_le]; constructor <;> linarith)
    · rw [K,K,if_neg hw',if_neg hu,sub_zero,norm_zero]
      exact hn
  rw [clip,if_neg hi,sub_zero,K]
  split
  · rename_i h
    rw [norm_e]
    have h1 : 1 ≤ |x-a| + |y-b| := by
      unfold inside at hi
      by_contra! h'
      have h2 := abs_lt.mp (show |x-a| < 1 by linarith [abs_nonneg (y-b)])
      have h3 := abs_lt.mp (show |y-b| < 1 by linarith [abs_nonneg (x-a)])
      exact hi ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
    refine jump lam (le_trans ?_ (one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ 64*X) h1))
    unfold gap
    rw [abs_le]
    constructor <;> linarith [abs_nonneg w]
  · rw [norm_zero]
    exact hn

end FiveCycle.ArcClip
end

/- Upstream section ArcSpectrum. -/
section
open scoped BigOperators Classical

namespace FiveCycle.ArcSpectrum

open FiveCycle.ArcGrid FiveCycle.ArcSmooth FiveCycle.ArcNode
variable {α : Type} {M m : ℕ} [NeZero M] {P : ℝ}

set_option maxHeartbeats 850000 in
noncomputable def smooth (m : ℕ) (P : ℝ) (E : Finset α) (f : α → ℂ) (z : α → ℝ)
    (j : ZMod M) := ∑ x ∈ E, f x * (L m P (z x) j : ℂ)

set_option maxHeartbeats 850000 in
noncomputable def signal (P : ℝ) (E : Finset α) (f : α → ℂ) (z : α → ℝ)
    (k : ℤ) := ∑ x ∈ E, f x * e (z x / P * k)

set_option maxHeartbeats 850000 in
noncomputable def spectrum (m : ℕ) (P : ℝ) (E : Finset α) (f : α → ℂ) (z : α → ℝ)
    (k : ℤ) := ((slope m k:ℂ) * e ((1/2:ℝ)*k)) * signal P E f z k

set_option maxHeartbeats 850000 in
theorem synthesis (m : ℕ) (hP : 0 < P) (E : Finset α) (f : α → ℂ) (z : α → ℝ)
    (j : ZMod M) : smooth m P E f z j = poly m (spectrum m P E f z) j := by
  simp only [smooth,expand m hP,poly,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [spectrum,signal,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [amp,add_mul,e_add]
  ring

set_option maxHeartbeats 850000 in
theorem energy (h : 2*m < M) (hP : 0 < P) (E : Finset α) (f : α → ℂ) (z : α → ℝ) :
    (∑ j : ZMod M, ‖smooth m P E f z j‖^2) / (M:ℝ) =
      ∑ k ∈ freq m, slope m k ^ 2 * ‖signal P E f z k‖ ^ 2 := by
  simp only [synthesis m hP,parseval h,spectrum,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    norm_e,mul_one,mul_pow,sq_abs]

set_option maxHeartbeats 850000 in
theorem bound (hm : 0 < m) (h : 2*m < M) (hP : 0 < P) (E : Finset α)
    (f : α → ℂ) (z : α → ℝ) :
    (∑ j : ZMod M, ‖smooth m P E f z j‖^2) / (M:ℝ) ≤
      ∑ k ∈ freq m, ‖signal P E f z k‖ ^ 2 := by
  rw [energy h hP]
  refine Finset.sum_le_sum fun k hk => mul_le_of_le_one_left (sq_nonneg _) ?_
  have h1 : |(k:ℝ)| ≤ m := by
    exact_mod_cast (abs_le.mpr (Finset.mem_Icc.mp hk) : |k| ≤ (m:ℤ))
  have hs : 0 ≤ slope m k := div_nonneg (sub_nonneg.mpr h1) (Nat.cast_nonneg _)
  have he : slope m k ≤ 1 :=
    (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr (by rw [one_mul]; exact sub_le_self _ (abs_nonneg _))
  exact pow_le_one₀ hs he

end FiveCycle.ArcSpectrum
end

/- Upstream section ArcTransport. -/
section
open scoped BigOperators Classical

namespace FiveCycle.ArcTransport

open scoped ComplexConjugate
variable {ι : Type} {I : Finset ι} {p q d e : ι → ℝ} {μ B C : ℝ}

set_option maxHeartbeats 850000 in
theorem cost (hp : ∑ i ∈ I, p i = 1) (hq : ∑ i ∈ I, q i = 1)
    (hd : ∑ i ∈ I, d i * p i ≤ μ) (he : ∑ i ∈ I, e i * q i ≤ μ)
    (hc : 0 ≤ C) (B : ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, p i * q j * (B + C * (d i + e j))) ≤ B + 2*μ*C := by
  have hh (i : ι) :
      ∑ j ∈ I, p i * q j * (B + C * (d i + e j)) =
        p i * B + d i * p i * C + p i * ((∑ j ∈ I, e j * q j)*C) := by
    calc
      _ = ∑ j ∈ I, ((p i * B + d i * p i * C) * q j + p i * (e j * q j * C)) := by
        exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,hq,mul_one,← Finset.mul_sum,← Finset.sum_mul]
  simp only [hh,Finset.sum_add_distrib,← Finset.sum_mul,hp,one_mul]
  linarith only [mul_le_mul_of_nonneg_right hd hc,mul_le_mul_of_nonneg_right he hc]

set_option maxHeartbeats 850000 in
noncomputable def avg (I : Finset ι) (p q : ι → ℝ) (H : ι → ι → ℂ) :=
  ∑ i ∈ I, ∑ j ∈ I, (↑(p i * q j):ℂ) * H i j

set_option maxHeartbeats 850000 in
theorem pair (hp0 : ∀ i ∈ I, 0 ≤ p i) (hq0 : ∀ i ∈ I, 0 ≤ q i)
    (hp : ∑ i ∈ I, p i = 1) (hq : ∑ i ∈ I, q i = 1)
    (hd : ∑ i ∈ I, d i * p i ≤ μ) (he : ∑ i ∈ I, e i * q i ≤ μ)
    (hc : 0 ≤ C) (u : ℂ) (H : ι → ι → ℂ)
    (hu : ∀ i ∈ I, ∀ j ∈ I, ‖u - H i j‖ ≤ B + C * (d i + e j)) :
    ‖u - avg I p q H‖ ≤ B + 2*μ*C := by
  have hu' : u = ∑ i ∈ I, ∑ j ∈ I, (↑(p i * q j):ℂ) * u := by
    simp only [← Finset.sum_mul,← Complex.ofReal_sum,← Finset.mul_sum,hq,mul_one,hp,
      Complex.ofReal_one,one_mul]
  have hdiff : u - avg I p q H =
      ∑ i ∈ I, ∑ j ∈ I, (↑(p i * q j):ℂ) * (u - H i j) := by
    simp only [mul_sub,Finset.sum_sub_distrib,avg,← hu']
  rw [hdiff]
  refine le_trans ?_ (cost hp hq hd he hc B)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_))
  have h := mul_nonneg (hp0 i hi) (hq0 j hj)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h]
  exact mul_le_mul_of_nonneg_left (hu i hi j hj) h

end FiveCycle.ArcTransport
end

/- Upstream section ArcForm. -/
section
open scoped BigOperators Classical

namespace FiveCycle.ArcForm

open FiveCycle.ArcTransport
open scoped ComplexConjugate
variable {ι α : Type}

set_option maxHeartbeats 850000 in
noncomputable def quad (E : Finset α) (f : α → ℂ) (H : α → α → ℂ) :=
  ∑ x ∈ E, ∑ y ∈ E, f x * conj (f y) * H x y

set_option maxHeartbeats 850000 in
noncomputable def spread (E : Finset α) (f : α → ℂ) (p : α → ι → ℝ) (i : ι) :=
  ∑ x ∈ E, f x * (p x i:ℂ)

set_option maxHeartbeats 850000 in
theorem reindex (E : Finset α) (I : Finset ι) (f : α → ℂ)
    (p : α → ι → ℝ) (H : ι → ι → ℂ) :
    quad I (spread E f p) H = quad E f (fun x y => avg I (p x) (p y) H) := by
  let R (i j : ι) (x y : α) := f x * conj (f y) * ((↑(p x i * p y j):ℂ) * H i j)
  have he (i j : ι) : spread E f p i * conj (spread E f p j) * H i j =
      ∑ x ∈ E, ∑ y ∈ E, R i j x y := by
    rw [spread,spread,map_sum,Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [R,map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
    ring
  simp only [quad,he,avg,Finset.mul_sum]
  change (∑ i ∈ I, ∑ j ∈ I, ∑ x ∈ E, ∑ y ∈ E, R i j x y) =
      ∑ x ∈ E, ∑ y ∈ E, ∑ i ∈ I, ∑ j ∈ I, R i j x y
  rw [← Finset.sum_product',Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_product I I (fun t => R t.1 t.2 x y)

set_option maxHeartbeats 850000 in
theorem transfer (E : Finset α) (I : Finset ι) (f : α → ℂ)
    (p : α → ι → ℝ) (H : ι → ι → ℂ) (K : α → α → ℂ) (w : α → α → ℝ)
    (h : ∀ x ∈ E, ∀ y ∈ E, ‖K x y - avg I (p x) (p y) H‖ ≤ w x y) :
    ‖quad E f K - quad I (spread E f p) H‖ ≤
      ∑ x ∈ E, ∑ y ∈ E, w x y * (‖f x‖ * ‖f y‖) := by
  rw [reindex]
  simp only [quad,← Finset.sum_sub_distrib,← mul_sub]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun y hy => ?_))
  rw [norm_mul,norm_mul,Complex.norm_conj,mul_comm]
  exact mul_le_mul_of_nonneg_right (h x hx y hy) (by positivity)

end FiveCycle.ArcForm
end

/- Upstream section ArcRowBound. -/
section
open scoped BigOperators Classical ComplexConjugate

namespace FiveCycle.ArcRowBound

set_option maxHeartbeats 850000 in
theorem clip_norm {X : ℝ} (hX : 0 < X) (lam a b : ℝ) :
    ‖ArcClip.clip X lam a b‖ ≤ if |a-b| ≤ 3/X then 1 else 0 := by
  unfold ArcClip.clip ArcNode.K
  split
  · rename_i hi
    split
    · rename_i he
      have hExp : |Real.exp a - Real.exp b| ≤ 1/X := by
        apply (le_div_iff₀ hX).mpr
        rw [ArcClip.arg, abs_mul, abs_of_pos hX] at he
        simpa only [mul_comm] using he
      have hab : |a-b| ≤ 3/X := calc
        _ ≤ 3*|Real.exp a - Real.exp b| := ArcLipschitz.exp_lower hi.1.1 hi.2.1
        _ ≤ 3*(1/X) := mul_le_mul_of_nonneg_left hExp (by norm_num)
        _ = _ := by ring
      rw [if_pos hab, ArcSmooth.norm_e]
    · rw [norm_zero]
      split <;> norm_num
  · rw [norm_zero]
    split <;> norm_num

set_option maxHeartbeats 850000 in
theorem bound {M : ℕ} [NeZero M] {P X : ℝ}
    (hP : 0 < P) (hX : 0 < X) (hPM : P*X ≤ (M:ℝ))
    (lam : ℝ) (g : ZMod M → ℂ) :
    ‖ArcForm.quad Finset.univ g (fun i j => ArcClip.clip X lam (ArcSmooth.pt P i) (ArcSmooth.pt P j))‖ ≤
      (7*(M:ℝ)/(P*X)) * ∑ i, ‖g i‖^2 := by
  let E : Finset (ZMod M) := Finset.univ
  let H (i j : ZMod M) := ArcClip.clip X lam (ArcSmooth.pt P i) (ArcSmooth.pt P j)
  let near (i j : ZMod M) : Prop := |ArcSmooth.pt P i - ArcSmooth.pt P j| ≤ 3/X
  let w (i j : ZMod M) : ℝ := if near i j then ‖g i‖^2 else 0
  let C := 7*(M:ℝ)/(P*X)
  have hsym (i j : ZMod M) : near i j ↔ near j i := by
    unfold near
    rw [abs_sub_comm (ArcSmooth.pt P i) (ArcSmooth.pt P j)]
  have hclip (i j : ZMod M) : ‖H i j‖ ≤ if near i j then 1 else 0 :=
    clip_norm hX lam (ArcSmooth.pt P i) (ArcSmooth.pt P j)
  have hpoint (i j : ZMod M) :
      ‖g i * conj (g j) * H i j‖ ≤ (1/2)*(w i j + w j i) := by
    rw [norm_mul, norm_mul, Complex.norm_conj]
    by_cases h : near i j
    · have h' := (hsym i j).mp h
      have hc : ‖H i j‖ ≤ 1 := by simpa only [if_pos h] using hclip i j
      simp only [w, if_pos h, if_pos h']
      calc
        _ ≤ (‖g i‖*‖g j‖)*1 :=
          mul_le_mul_of_nonneg_left hc (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ ≤ _ := by nlinarith only [sq_nonneg (‖g i‖ - ‖g j‖)]
    · have h' : ¬ near j i := fun hi => h ((hsym i j).mpr hi)
      have hc : ‖H i j‖ ≤ 0 := by simpa only [if_neg h] using hclip i j
      simp only [w, if_neg h, if_neg h', add_zero, mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hc
  have hrow (i : ZMod M) : (∑ j ∈ E, w i j) ≤ C*‖g i‖^2 := by
    unfold w
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (ArcRow.bound i hP hX hPM) (sq_nonneg _)
  have hsum : (∑ i ∈ E, ∑ j ∈ E, w i j) ≤ C*∑ i ∈ E, ‖g i‖^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hrow i
  have hswap : (∑ i ∈ E, ∑ j ∈ E, w j i) = ∑ i ∈ E, ∑ j ∈ E, w i j :=
    Finset.sum_comm
  change ‖ArcForm.quad E g H‖ ≤ C*∑ i ∈ E, ‖g i‖^2
  unfold ArcForm.quad
  calc
    _ ≤ ∑ i ∈ E, ∑ j ∈ E, (1/2)*(w i j + w j i) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hpoint i j))
    _ = (1/2) * ((∑ i ∈ E, ∑ j ∈ E, w i j) + (∑ i ∈ E, ∑ j ∈ E, w j i)) := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = ∑ i ∈ E, ∑ j ∈ E, w i j := by rw [hswap]; ring
    _ ≤ _ := hsum

end FiveCycle.ArcRowBound
end

/- Upstream section ArcSchur. -/
section
open scoped BigOperators Classical

namespace FiveCycle.ArcSchur

open FiveCycle.ArcGate FiveCycle.ArcSplit

variable {G : ℕ} [NeZero G] {Y a b : ℕ} {R : ℝ} {J : Finset ℕ}

set_option maxHeartbeats 850000 in
theorem bound (U : Finset (ZMod G)) (f : ℕ → ℝ)
    (hr : ∀ l ∈ J, (∑ r ∈ J, if |t a b (1+l) (1+r)| ≤ (Y:ℤ) then f l ^ 2 else 0) ≤ 3 * f l ^ 2)
    (hc : ∀ r ∈ J, (∑ l ∈ J, if |t a b (1+l) (1+r)| ≤ (Y:ℤ) then f r ^ 2 else 0) ≤ 3 * f r ^ 2)
    (hf : ∑ l ∈ J, (f l)^2 ≤ R) :
    ‖∑ l ∈ J, ∑ r ∈ J, entry U Y a b (1+l) (1+r) * (↑(f l) * ↑(f r))‖ ≤
      3 * ((U.card : ℝ) / G) * R := by
  let c := (U.card : ℝ) / G
  have hc' : 0 ≤ c := by unfold c; positivity
  let A (l r : ℕ) := if |t a b (1+l) (1+r)| ≤ (Y:ℤ) then f l ^ 2 else 0
  let B (l r : ℕ) := if |t a b (1+l) (1+r)| ≤ (Y:ℤ) then f r ^ 2 else 0
  have hh (l r : ℕ) : ‖entry U Y a b (1+l) (1+r) * (↑(f l) * ↑(f r))‖ ≤
      (c/2)*(A l r + B l r) := by
    by_cases h : |t a b (1+l) (1+r)| ≤ (Y:ℤ)
    · rw [norm_mul,← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs]
      have h' : |f l * f r| ≤ ((f l)^2+(f r)^2)/2 :=
        abs_le.mpr ⟨by linarith only [sq_nonneg (f l+f r)],by linarith only [sq_nonneg (f l-f r)]⟩
      refine (mul_le_mul (norm_entry _ _ _ _ _ _) h' (abs_nonneg _) hc').trans_eq ?_
      simp only [A,B,if_pos h,c]
      ring
    simp [entry,A,B,h]
  have ha : (∑ l ∈ J, ∑ r ∈ J, A l r) ≤ 3 * R := by
    refine (Finset.sum_le_sum hr).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hf (by norm_num)
  have hb : (∑ l ∈ J, ∑ r ∈ J, B l r) ≤ 3 * R := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum hc).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hf (by norm_num)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => hh l r)).trans ?_)
  simp only [← Finset.mul_sum,Finset.sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add ha hb) (by positivity : 0 ≤ c/2)).trans_eq
    (by unfold c; ring)

end FiveCycle.ArcSchur
end

/- Upstream section ArcShift. -/
section
open scoped BigOperators Classical

namespace FiveCycle.ArcShift

variable {α : Type} {E : Finset α} {n : α → ℤ} {J : Finset ℤ} {f : α → ℝ} {w : ℤ → ℝ}

set_option maxHeartbeats 850000 in
private theorem row {F : Finset α} {u : α → ℤ} (hw : ∀ t, 0 ≤ w t)
    (hu : ∀ x ∈ F, u x ∈ J) (hi : Set.InjOn u F) :
    (∑ x ∈ F, w (u x)) ≤ ∑ t ∈ J, w t := by
  rw [← Finset.sum_image hi]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hu) fun t _ _ => hw t

set_option maxHeartbeats 850000 in
theorem bound (hw : ∀ t, 0 ≤ w t) (hJ : ∀ x ∈ E, ∀ y ∈ E, n x - n y ∈ J)
    (hi : ∀ x ∈ E, ∀ y ∈ E, f x ≠ 0 → f y ≠ 0 → n x = n y → x = y) :
    (∑ x ∈ E, ∑ y ∈ E, w (n x - n y) * (f x * f y)) ≤
      (∑ t ∈ J, w t) * (∑ x ∈ E, f x ^ 2) := by
  let F := E.filter fun x => f x ≠ 0
  let R := ∑ t ∈ J, w t
  have he (x : α) (hx : x ∈ F) : x ∈ E ∧ f x ≠ 0 := Finset.mem_filter.mp hx
  have hinj : Set.InjOn n F := fun x hx y hy => hi x (he x hx).1 y (he y hy).1
    (he x hx).2 (he y hy).2
  have hl (x : α) (hx : x ∈ F) : (∑ y ∈ F, w (n x - n y)) ≤ R :=
    row hw (fun y hy => hJ x (he x hx).1 y (he y hy).1)
      (fun a ha b hb hab => hinj ha hb (by omega))
  have hr (y : α) (hy : y ∈ F) : (∑ x ∈ F, w (n x - n y)) ≤ R :=
    row hw (fun x hx => hJ x (he x hx).1 y (he y hy).1)
      (fun a ha b hb hab => hinj ha hb (by omega))
  have hL : (∑ x ∈ F, ∑ y ∈ F, w (n x - n y) * f x ^ 2) ≤ R * ∑ x ∈ F, f x ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hl x hx) (sq_nonneg _)
  have hR : (∑ x ∈ F, ∑ y ∈ F, w (n x - n y) * f y ^ 2) ≤ R * ∑ y ∈ F, f y ^ 2 := by
    rw [Finset.sum_comm,Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hr y hy) (sq_nonneg _)
  have hs : (∑ x ∈ E, ∑ y ∈ E, w (n x - n y) * (f x * f y)) =
      ∑ x ∈ F, ∑ y ∈ F, w (n x - n y) * (f x * f y) := by
    unfold F
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : f x = 0
    · simp [hx]
    rw [if_pos hx]
    exact Finset.sum_congr rfl fun y _ => by by_cases hy : f y = 0 <;> simp [hy]
  have hss : (∑ x ∈ E, f x ^ 2) = ∑ x ∈ F, f x ^ 2 := by
    unfold F
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ => by by_cases hx : f x = 0 <;> simp [hx]
  rw [hs,hss]
  suffices hh : 2 * (∑ x ∈ F, ∑ y ∈ F, w (n x - n y) * (f x * f y)) ≤
      R * (∑ x ∈ F, f x ^ 2) + R * (∑ x ∈ F, f x ^ 2) by
    change _ ≤ R * _
    linarith only [hh]
  refine le_trans ?_ (add_le_add hL hR)
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  linarith only [mul_nonneg (hw (n x - n y)) (sq_nonneg (f x - f y))]

end FiveCycle.ArcShift
end

/- Upstream section ArcPack. -/
section
open scoped BigOperators Classical

namespace FiveCycle.ArcPack

open FiveCycle.ArcBox FiveCycle.PairFiber
variable {S T : Finset ℕ} {X : ℕ}

set_option maxHeartbeats 850000 in
def n (p : ℕ × ℕ) : ℤ := ↑(p.1 * (1+p.2) : ℕ)
set_option maxHeartbeats 850000 in
noncomputable def f (S T : Finset ℕ) (D B : ℕ → ℝ) (p : ℕ × ℕ) :=
  F S T D B 1 p.2
set_option maxHeartbeats 850000 in
noncomputable def raw (D B : ℕ → ℝ) (x : Triple) := D x.2.1 * B x.2.2

set_option maxHeartbeats 850000 in
theorem fold (A : Finset ℕ) (D B : ℕ → ℝ) (g : ℤ → ℝ)
    (h : ∀ u ∈ S, ∀ v ∈ T, 1 < u*v ∧ u*v ≤ X) :
    (∑ x ∈ box A S T, g (num x) * raw D B x) =
      ∑ p ∈ A ×ˢ Finset.Icc 1 X, g (n p) * f S T D B p := by
  simp only [box,Finset.sum_product,raw,n,f,F,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm (s := Finset.Icc 1 X)]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.sum_comm (s := Finset.Icc 1 X)]
  refine Finset.sum_congr rfl fun v hv => ?_
  obtain ⟨hl,hh⟩ := h u hu v hv
  have ht : u*v-1 ∈ Finset.Icc 1 X := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  rw [Finset.sum_eq_single_of_mem _ ht]
  · simp only [num,base,one_mul,show 1+(u*v-1)=u*v by omega,ite_true]
  intro l _ hn
  simp only [one_mul,if_neg (by omega : u*v ≠ 1+l),mul_zero]

set_option maxHeartbeats 850000 in
theorem double (A : Finset ℕ) (D B : ℕ → ℝ) (w : ℤ → ℝ)
    (h : ∀ u ∈ S, ∀ v ∈ T, 1 < u*v ∧ u*v ≤ X) :
    (∑ x ∈ box A S T, ∑ y ∈ box A S T, w ((num x:ℤ) - num y) * (raw D B x * raw D B y)) =
    ∑ p ∈ A ×ˢ Finset.Icc 1 X, ∑ q ∈ A ×ˢ Finset.Icc 1 X,
      w (n p - n q) * (f S T D B p * f S T D B q) := by
  let g (t : ℤ) := ∑ y ∈ box A S T, w (t - num y) * raw D B y
  refine Eq.trans ?_ ((fold A D B g h).trans ?_)
  · refine Finset.sum_congr rfl fun x _ => ?_
    unfold g
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold g
  rw [fold A D B (fun t => w (n p - t)) h, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ => by ring

end FiveCycle.ArcPack
end

/- Upstream section ArcUnique. -/
section
open scoped BigOperators Classical

namespace FiveCycle.ArcUnique

open FiveCycle.ArcBox FiveCycle.ArcPack FiveCycle.PairFiber
variable {A S T : Finset ℕ} {D B : ℕ → ℝ} {J : Finset ℤ} {X : ℕ}

set_option maxHeartbeats 850000 in
private theorem cop {a : ℕ} {p : ℕ × ℕ}
    (h : ∀ u ∈ S, ∀ v ∈ T, D u * B v ≠ 0 → a.Coprime (u*v))
    (hf : f S T D B p ≠ 0) : a.Coprime (1+p.2) := by
  by_contra hn
  apply hf
  unfold f F
  refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
  split
  · rename_i he
    rw [one_mul] at he
    exact Classical.byContradiction fun hx => hn (he ▸ h u hu v hv hx)
  · rfl

set_option maxHeartbeats 850000 in
theorem recover (ha : ∀ a ∈ A, 0 < a)
    (hc : ∀ a ∈ A, ∀ u ∈ S, ∀ v ∈ T, D u * B v ≠ 0 → a.Coprime (u*v))
    (p : ℕ × ℕ) (hp : p ∈ A ×ˢ Finset.Icc 1 X)
    (q : ℕ × ℕ) (hq : q ∈ A ×ˢ Finset.Icc 1 X)
    (hf : f S T D B p ≠ 0) (hg : f S T D B q ≠ 0) (he : n p = n q) : p = q := by
  have hp' := (Finset.mem_product.mp hp).1
  have hq' := (Finset.mem_product.mp hq).1
  have h := Int.ofNat_inj.mp he
  change p.1*(1+p.2) = q.1*(1+q.2) at h
  have hd : p.1 ∣ q.1 :=
    (cop (hc _ hp') hg).dvd_of_dvd_mul_right (by rw [← h]; exact dvd_mul_right _ _)
  have hd' : q.1 ∣ p.1 :=
    (cop (hc _ hq') hf).dvd_of_dvd_mul_right (by rw [h]; exact dvd_mul_right _ _)
  have h' := Nat.dvd_antisymm hd hd'
  rw [← h'] at h
  exact Prod.ext h' (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left (ha _ hp') h))

set_option maxHeartbeats 850000 in
theorem bound (ha : ∀ a ∈ A, 0 < a)
    (hc : ∀ a ∈ A, ∀ u ∈ S, ∀ v ∈ T, D u * B v ≠ 0 → a.Coprime (u*v))
    (h : ∀ u ∈ S, ∀ v ∈ T, 1 < u*v ∧ u*v ≤ X)
    (w : ℤ → ℝ) (hw : ∀ t, 0 ≤ w t)
    (hJ : ∀ p ∈ A ×ˢ Finset.Icc 1 X, ∀ q ∈ A ×ˢ Finset.Icc 1 X, n p - n q ∈ J) :
    (∑ x ∈ box A S T, ∑ y ∈ box A S T, w ((num x:ℤ) - num y) * (raw D B x * raw D B y)) ≤
      (∑ t ∈ J, w t) * (A.card * ∑ l ∈ Finset.Icc 1 X, (F S T D B 1 l)^2) := by
  rw [ArcPack.double A D B w h]
  refine (ArcShift.bound hw hJ (recover ha hc)).trans_eq ?_
  simp only [Finset.sum_product,f,Finset.sum_const,nsmul_eq_mul]

end FiveCycle.ArcUnique
end

/- Upstream section ArcFold. -/
section
open scoped BigOperators Classical

namespace FiveCycle.ArcFold

open FiveCycle.PairFiber

variable {S T : Finset ℕ} {X : ℕ}

set_option maxHeartbeats 850000 in
theorem sum (D B : ℕ → ℝ) (g : ℕ → ℂ) (h : ∀ u ∈ S, ∀ v ∈ T, 1 < u*v ∧ u*v ≤ X) :
    (∑ u ∈ S, ∑ v ∈ T, g (u*v) * ↑(D u * B v)) =
      ∑ l ∈ Finset.Icc 1 X, g (1+l) * ↑(F S T D B 1 l) := by
  simp only [F,Complex.ofReal_sum,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.Icc 1 X)]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.sum_comm (s := Finset.Icc 1 X)]
  refine Finset.sum_congr rfl fun v hv => ?_
  obtain ⟨hl,hh⟩ := h u hu v hv
  have ht : u*v-1 ∈ Finset.Icc 1 X := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  rw [Finset.sum_eq_single_of_mem _ ht]
  · simp only [one_mul,show 1+(u*v-1)=u*v by omega,ite_true]
  intro l _ hn
  simp only [one_mul,if_neg (by omega : u*v ≠ 1+l),Complex.ofReal_zero,mul_zero]

set_option maxHeartbeats 850000 in
theorem value {G : ℕ} [NeZero G] (U : Finset (ZMod G)) (Y a b : ℕ) (D B : ℕ → ℝ)
    (h : ∀ u ∈ S, ∀ v ∈ T, 1 < u*v ∧ u*v ≤ X) :
    ArcSplit.value U Y S T D B a b =
      ∑ l ∈ Finset.Icc 1 X, ∑ r ∈ Finset.Icc 1 X, ArcSplit.entry U Y a b (1+l) (1+r) *
        (↑(F S T D B 1 l) * ↑(F S T D B 1 r)) := by
  let E := ArcSplit.entry U Y a b
  let H (M : ℕ) := ∑ r ∈ S, ∑ s ∈ T, E M (r*s) * ↑(D r*B s)
  refine Eq.trans ?_ ((sum D B H h).trans ?_)
  · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    unfold H
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Complex.ofReal_mul,mul_comm (↑(D u * B v):ℂ),← mul_assoc]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold H
  rw [sum D B (E (1+l)) h,Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ => by rw [mul_assoc,mul_comm (↑(F S T D B 1 r):ℂ)]

end FiveCycle.ArcFold
end

/- Upstream section ArcDegree. -/
section
open scoped BigOperators

namespace FiveCycle.ArcDegree

set_option maxHeartbeats 650000 in
private theorem card_affine (J : Finset ℕ) (c : ℤ) {a Y : ℕ}
    (hY : 0 < Y) (ha : Y ≤ a) :
    (J.filter (fun l : ℕ => |c-(a:ℤ)*(l:ℤ)| ≤ (Y:ℤ))).card ≤ 3 := by
  let S := J.filter (fun l : ℕ => |c-(a:ℤ)*(l:ℤ)| ≤ (Y:ℤ))
  change S.card ≤ 3
  by_cases hn : S.Nonempty
  · let m := S.min' hn
    have hm : m ∈ S := Finset.min'_mem S hn
    have hmGate := (Finset.mem_filter.mp hm).2
    rw [abs_le] at hmGate
    have hS : S ⊆ Finset.Icc m (m+2) := by
      intro l hl
      have hlGate := (Finset.mem_filter.mp hl).2
      rw [abs_le] at hlGate
      refine Finset.mem_Icc.mpr ⟨Finset.min'_le S l hl, ?_⟩
      by_contra hle
      have hgap : (3:ℤ) ≤ (l:ℤ) - m := by omega
      have had : (a:ℤ)*((l:ℤ)-m) ≤ 2*(Y:ℤ) := calc
        _ = (c-(a:ℤ)*m) - (c-(a:ℤ)*l) := by ring
        _ ≤ (Y:ℤ) - (-(Y:ℤ)) := sub_le_sub hmGate.2 hlGate.1
        _ = _ := by ring
      have hmul := mul_le_mul_of_nonneg_left hgap (Int.natCast_nonneg a)
      have ha' : (Y:ℤ) ≤ a := Int.ofNat_le.mpr ha
      have hY' : (0:ℤ) < Y := by exact_mod_cast hY
      linarith only [hmul.trans had, ha', hY']
    refine (Finset.card_le_card hS).trans ?_
    rw [Nat.card_Icc]
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty]
    decide

set_option maxHeartbeats 650000 in
theorem card_right (J : Finset ℕ) (M : ℕ) {a b Y : ℕ} (hY : 0 < Y) (ha : Y ≤ a) :
    (J.filter (fun l => |ArcGate.t a b M (1+l)| ≤ (Y:ℤ))).card ≤ 3 := by
  have he (l : ℕ) : ArcGate.t a b M (1+l) = ((b:ℤ)*M-a) - (a:ℤ)*l := by
    unfold ArcGate.t
    push_cast
    ring
  simpa only [he] using card_affine J ((b:ℤ)*M-a) hY ha

set_option maxHeartbeats 650000 in
theorem card_left (J : Finset ℕ) (M : ℕ) {a b Y : ℕ} (hY : 0 < Y) (hb : Y ≤ b) :
    (J.filter (fun l => |ArcGate.t a b (1+l) M| ≤ (Y:ℤ))).card ≤ 3 := by
  have he (l : ℕ) : ArcGate.t a b (1+l) M = -ArcGate.t b a M (1+l) := by
    unfold ArcGate.t
    ring
  simpa only [he, abs_neg] using card_right J M (a := b) (b := a) hY hb

set_option maxHeartbeats 650000 in
private theorem sum_const_if {J : Finset ℕ} {P : ℕ → Prop} [DecidablePred P] {x : ℝ}
    (hx : 0 ≤ x) (hcard : (J.filter P).card ≤ 3) :
    (∑ l ∈ J, if P l then x else 0) ≤ 3*x := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hx

set_option maxHeartbeats 650000 in
theorem sum_right (J : Finset ℕ) (M : ℕ) (f : ℕ → ℝ) {a b Y : ℕ}
    (hY : 0 < Y) (ha : Y ≤ a) (hf : 0 ≤ f M) :
    (∑ l ∈ J, if |ArcGate.t a b M (1+l)| ≤ (Y:ℤ) then f M else 0) ≤ 3*f M :=
  sum_const_if hf (card_right J M hY ha)

set_option maxHeartbeats 650000 in
theorem sum_left (J : Finset ℕ) (M : ℕ) (f : ℕ → ℝ) {a b Y : ℕ}
    (hY : 0 < Y) (hb : Y ≤ b) (hf : 0 ≤ f M) :
    (∑ l ∈ J, if |ArcGate.t a b (1+l) M| ≤ (Y:ℤ) then f M else 0) ≤ 3*f M :=
  sum_const_if hf (card_left J M hY hb)

end FiveCycle.ArcDegree
end

/- Upstream section ArcBad. -/
section
open scoped BigOperators Classical

namespace FiveCycle.ArcBad

open FiveCycle.ArcSplit FiveCycle.PairFiber FiveCycle.ArcSums
variable {G : ℕ} [NeZero G] {Y L X : ℕ} {R : ℝ} {S T A : Finset ℕ} {D B : ℕ → ℝ}

set_option maxHeartbeats 850000 in
theorem bound (U : Finset (ZMod G)) (hY : 0 < Y) (hL : 1 ≤ L)
    (ha : ∀ a ∈ A, Y ≤ a ∧ a ≤ 2*Y ∧ ∀ p : ℕ, p.Prime → p ∣ a → L < p)
    (h : ∀ u ∈ S, ∀ v ∈ T, 1 < u*v ∧ u*v ≤ X)
    (hf : ∑ l ∈ Finset.Icc 1 X, (F S T D B 1 l)^2 ≤ R) :
    ‖total U Y (bad A) S T D B‖ ≤ 4*(Y:ℝ)^2/L * (3 * ((U.card : ℝ) / G) * R) := by
  have hr : 0 ≤ R := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hf
  have hc := PairCount.bound hL (Y := Y) (A := A) fun a h' =>
    ⟨hY.trans_le (ha a h').1,(ha a h').2⟩
  let J := Finset.Icc 1 X
  let f := F S T D B 1
  have hh (x : ℕ × ℕ) (hx : x ∈ bad A) :
      ‖value U Y S T D B x.1 x.2‖ ≤ 3 * ((U.card : ℝ) / G) * R := by
    obtain ⟨hl,hu⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
    rw [ArcFold.value U Y x.1 x.2 D B h]
    refine ArcSchur.bound U f ?_ ?_ hf
    · exact fun l _ => ArcDegree.sum_right J (1+l) (fun _ => (f l)^2) hY (ha _ hl).1 (sq_nonneg _)
    · exact fun r _ => ArcDegree.sum_left J (1+r) (fun _ => (f r)^2) hY (ha _ hu).1 (sq_nonneg _)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hh).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

end FiveCycle.ArcBad
end

/- Upstream section ArcCost. -/
section
open scoped BigOperators Classical

namespace FiveCycle.ArcCost

variable {b N Y : ℕ} {c : ℝ}

set_option maxHeartbeats 850000 in
theorem price (hb : 32 ≤ b) (hY : 0 < Y) (hh : Real.log (↑(2*N:ℕ):ℝ) ≤ b)
    (hc : c ≤ 5*(b:ℝ)^192/Y) :
    4*(Y:ℝ)^2/↑(b^224:ℕ) *
      (3 * c * (((b:ℝ)^4)^2 * (2*(↑(2*N:ℕ):ℝ)*(1+Real.log (↑(2*N:ℕ):ℝ))^4))) ≤
        (N:ℝ)*Y/(b:ℝ)^10 / 8 := by
  have hb' : (32:ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0:ℝ) < b := by linarith
  have hx : 0 ≤ Real.log (↑(2*N:ℕ):ℝ) := by
    by_cases h : N = 0
    · simp [h]
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*N by omega))
  have hl := pow_le_pow_left₀ (by positivity : 0 ≤ 1+Real.log (↑(2*N:ℕ):ℝ))
    (show 1+Real.log (↑(2*N:ℕ):ℝ) ≤ 2*(b:ℝ) by linarith) 4
  have hp : (30720:ℝ) ≤ (b:ℝ)^10 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 32) hb' 10
    exact le_trans (by norm_num) h
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 3))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (by positivity)) (by positivity))
    (by positivity) (by positivity)) (by positivity)) ?_
  push_cast
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hp
    (by positivity : 0 ≤ (N:ℝ)*Y/(8*(b:ℝ)^20))).trans_eq ?_)
  · field_simp
    ring
  · field_simp

end FiveCycle.ArcCost
end

/- Upstream section ArcEstimate. -/
section
open scoped BigOperators Classical

namespace FiveCycle.ArcEstimate

open FiveCycle.ArcSums FiveCycle.PairFiber FiveCycle.PairOverlap
variable {G : ℕ} [NeZero G] {Y H V k N b : ℕ} {S T A : Finset ℕ} {D B : ℕ → ℝ}

set_option maxHeartbeats 850000 in
theorem bound (U : Finset (ZMod G)) (hb : 32 ≤ b) (hN : 2*N = 2^b)
    (hY : 0 < Y) (hk : 2 ≤ k) (hG : 2*Y < G)
    (ha : ∀ a ∈ A, Y ≤ a ∧ a < 2*Y ∧ ∀ p : ℕ, p.Prime → p ∣ a → b^224 < p)
    (hs : S ⊆ Finset.Icc 1 (2*H)) (ht : T ⊆ Finset.Icc 1 (2*V))
    (hv : H*V ≤ N) (hx : 2^(2*k)*H ≤ V ∨ 2^(2*k)*V ≤ H)
    (hd : ∀ u ∈ S, ∀ v ∈ T, |D u * B v| ≤ (b:ℝ)^4)
    (hu : ∀ u ∈ S, ∀ v ∈ T, 1 < u*v ∧ u*v ≤ 2*N)
    (hc : (U.card:ℝ)/G ≤ 5*(b:ℝ)^192/Y)
    (hmaj : ‖total U Y (A ×ˢ A) S T D B‖ ≤ (N:ℝ)*Y/(b:ℝ)^10 / 8)
    (hmin : ‖total (Finset.univ \ U) Y (good A) S T D B‖ ≤ (N:ℝ)*Y/(b:ℝ)^10 / 4) :
    PairEnergy.main A S T D B ≤ (N:ℝ)*Y/(b:ℝ)^10 / 2 := by
  have hh : Real.log (↑(2*N:ℕ):ℝ) ≤ b := by
    rw [hN,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) MarkRatio.log_two_limits.2
  have ha' (a : ℕ) (h : a ∈ A) := And.intro (ha a h).1 (And.intro (ha a h).2.1.le (ha a h).2.2)
  have he : ‖total U Y (bad A) S T D B‖ ≤ (N:ℝ)*Y/(b:ℝ)^10 / 8 := by
    refine le_trans (ArcBad.bound U hY (Nat.one_le_pow _ _ (by omega)) ha' hu ?_)
      (ArcCost.price hb hY hh hc)
    have h' := PairShort.bound (by decide : 0 < (1:ℕ)) (Nat.one_le_pow _ _ (by decide)) hk hv hx
    rw [Nat.div_one] at h'
    rcases h' with h|h
    · exact PairFiber.bound hd hs (by positivity) h 1
    · simp_rw [PairFiber.swap S T D B 1]
      exact PairFiber.bound (fun v hv' u hu' => by rw [mul_comm]; exact hd u hu' v hv')
        ht (by positivity) h 1
  refine (ArcSums.bound U (fun a h => ⟨(ha a h).1,(ha a h).2.1⟩)
    (fun u h v h' => (hu u h v h').1.le) hG).trans ?_
  linarith only [hmaj,hmin,he]

end FiveCycle.ArcEstimate
end

/- Upstream section ArcWeight. -/
section
open scoped BigOperators Classical

namespace FiveCycle.ArcWeight

open FiveCycle.ArcBox FiveCycle.ArcPack FiveCycle.PairFiber FiveCycle.ArcNode
variable {A S T : Finset ℕ} {D B : ℕ → ℝ} {Y b X L R : ℕ}

set_option maxHeartbeats 850000 in
theorem mass (hb : 1 ≤ b) (hx : X = 2^b) (hL : X ≤ 4*L)
    (hs : S ⊆ Finset.Icc 1 R)
    (hd : ∀ u ∈ S, ∀ v ∈ T, |D u * B v| ≤ (b:ℝ)^4) (hr : R^2 ≤ X) :
    (∑ l ∈ Finset.Icc 1 X, (F S T D B 1 l)^2) ≤ 128*(L:ℝ)*(b:ℝ)^12 := by
  have hh : Real.log (X:ℝ) ≤ b := by
    rw [hx,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) MarkRatio.log_two_limits.2
  have hn : (1:ℝ) ≤ X := by exact_mod_cast (hx.symm ▸ (Nat.one_le_pow b 2 (by decide)) : 1 ≤ X)
  have hc : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hL' : (X:ℝ) ≤ 4*(L:ℝ) := by exact_mod_cast hL
  have hl := pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg hn))
    (show 1+Real.log (X:ℝ) ≤ 2*(b:ℝ) by linarith) 4
  refine (PairFiber.bound hd hs (by positivity) hr 1).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left hL' (by norm_num : (0:ℝ) ≤ 2)) hl (by positivity)
    (by positivity)) (by positivity : 0 ≤ ((b:ℝ)^4)^2)).trans_eq ?_
  ring

set_option maxHeartbeats 850000 in
noncomputable def interval (Y L : ℕ) := Finset.Icc (-↑(16*Y*L:ℕ):ℤ) (↑(16*Y*L:ℕ):ℤ)

set_option maxHeartbeats 850000 in
private theorem loc (hx : 0 < X) (hL : X ≤ 4*L) (ha : ∀ a ∈ A, Y ≤ a ∧ a < 2*Y)
    (p : ℕ × ℕ) (hp : p ∈ A ×ˢ Finset.Icc 1 X) : 0 ≤ n p ∧ n p ≤ (↑(16*Y*L:ℕ):ℤ) := by
  obtain ⟨hl,hr⟩ := Finset.mem_product.mp hp
  refine ⟨Int.natCast_nonneg _,Int.ofNat_le.mpr ?_⟩
  have := (Finset.mem_Icc.mp hr).2
  exact (Nat.mul_le_mul (ha _ hl).2.le (show 1+p.2 ≤ 8*L by omega)).trans_eq (by ring)

set_option maxHeartbeats 850000 in
theorem bound {G q : ℕ} [NeZero G] [NeZero q] (c : ℕ) (r : ℤ)
    (hb : 1 ≤ b) (hx : X = 2^b) (hL : X ≤ 4*L) (hY : 0 < Y)
    (ha : ∀ a ∈ A, Y ≤ a ∧ a < 2*Y)
    (hc : ∀ a ∈ A, ∀ u ∈ S, ∀ v ∈ T, D u * B v ≠ 0 → a.Coprime (u*v))
    (h : ∀ u ∈ S, ∀ v ∈ T, 1 < u*v ∧ u*v ≤ X)
    (hs : S ⊆ Finset.Icc 1 R ∨ T ⊆ Finset.Icc 1 R)
    (hd : ∀ u ∈ S, ∀ v ∈ T, |D u * B v| ≤ (b:ℝ)^4) (hr : R^2 ≤ X)
    (w : ℤ → ℝ) (hw : ∀ t, 0 ≤ w t) :
    (∑ x ∈ box A S T, ∑ y ∈ box A S T, w ((num x:ℤ) - num y) *
      (‖coeff G q c r D B x‖ * ‖coeff G q c r D B y‖)) ≤
      (∑ t ∈ interval Y L, w t) * (128*(L:ℝ)*Y*(b:ℝ)^12) := by
  let d := fun u => |D u|
  let a := fun v => |B v|
  have h0 : 0 < X := hx.symm ▸ (by positivity : 0 < (2:ℕ)^b)
  have he (x : Triple) : ‖coeff G q c r D B x‖ = raw d a x := by
    rw [norm_coeff,abs_mul]; rfl
  have hA : (A.card:ℝ) ≤ Y := by
    have sub : A ⊆ Finset.Ico Y (2*Y) := fun x hx' => Finset.mem_Ico.mpr (ha x hx')
    have he' := Finset.card_le_card sub
    rw [Nat.card_Ico] at he'
    exact_mod_cast (show A.card ≤ Y by omega)
  have hm : (∑ l ∈ Finset.Icc 1 X, (F S T d a 1 l)^2) ≤ 128*(L:ℝ)*(b:ℝ)^12 := by
    rcases hs with hs|ht
    · exact mass hb hx hL hs (fun u hu v hv => by simpa [d,a,abs_mul] using hd u hu v hv) hr
    simp_rw [PairFiber.swap S T d a 1]
    exact mass hb hx hL ht (fun v hv u hu => by
      rw [mul_comm]; simpa [d,a,abs_mul] using hd u hu v hv) hr
  simp only [he]
  refine le_trans (ArcUnique.bound (D := d) (B := a) (fun x hx' => hY.trans_le (ha x hx').1)
    ?_ h w hw (J := interval Y L) ?_) ?_
  · exact fun z hz u hu v hv hn => hc z hz u hu v hv
      (fun he' => hn (by unfold d a; rw [← abs_mul,he',abs_zero]))
  · intro p hp q' hq'
    obtain ⟨h1,h2⟩ := loc h0 hL ha p hp
    obtain ⟨h3,h4⟩ := loc h0 hL ha q' hq'
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  · exact mul_le_mul_of_nonneg_left ((mul_le_mul hA hm
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq (by ring))
        (Finset.sum_nonneg fun _ _ => hw _)

end FiveCycle.ArcWeight
end

/- Upstream section ArcDistance. -/
section
abbrev ivanovHarmonicArcDistance := harmonic

open scoped BigOperators Classical

namespace FiveCycle.ArcDistance

set_option maxHeartbeats 650000 in
noncomputable def dist (Y : ℕ) (t : ℤ) : ℝ := abs (|(t:ℝ)| - Y)

set_option maxHeartbeats 650000 in
private def gap (Y : ℕ) (t : ℤ) : ℕ := ((t.natAbs:ℤ)-(Y:ℤ)).natAbs

set_option maxHeartbeats 650000 in
private theorem int_gap (Y : ℕ) (t : ℤ) : (gap Y t : ℤ) = abs (|t| - (Y:ℤ)) := by
  rw [gap, Int.natCast_natAbs, Int.natCast_natAbs]

set_option maxHeartbeats 650000 in
private theorem cast_gap (Y : ℕ) (t : ℤ) : (gap Y t : ℝ) = dist Y t := by
  rw [← Int.cast_natCast (gap Y t), int_gap, Int.cast_abs, Int.cast_sub, Int.cast_abs,
    Int.cast_natCast, dist]

set_option maxHeartbeats 650000 in
private theorem pair_card_le (a b : ℤ) : ({a,b} : Finset ℤ).card ≤ 2 := calc
  _ ≤ ({b} : Finset ℤ).card+1 := Finset.card_insert_le _ _
  _ = _ := by simp

set_option maxHeartbeats 650000 in
private theorem card_fiber (S : Finset ℤ) (Y k : ℕ) :
    (S.filter (fun t => gap Y t = k)).card ≤ 4 := by
  let P : Finset ℤ := {(Y:ℤ)+(k:ℤ), (Y:ℤ)-(k:ℤ)}
  let T := P ∪ P.image (fun z => -z)
  have hc : P.card ≤ 2 := pair_card_le _ _
  have hs : S.filter (fun t => gap Y t = k) ⊆ T := by
    intro t ht
    have hg := congrArg (fun n : ℕ => (n:ℤ)) (Finset.mem_filter.mp ht).2
    rw [int_gap] at hg
    have hp : |t| ∈ P := by
      simp only [P, Finset.mem_insert, Finset.mem_singleton]
      rcases abs_choice (|t|-(Y:ℤ)) with h | h <;> omega
    rcases abs_choice t with h | h
    · exact Finset.mem_union_left _ (h ▸ hp)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨|t|, hp, by rw [h, neg_neg]⟩)
  calc
    _ ≤ T.card := Finset.card_le_card hs
    _ ≤ P.card + (P.image (fun z => -z)).card := Finset.card_union_le _ _
    _ ≤ P.card + P.card := Nat.add_le_add_left Finset.card_image_le _
    _ ≤ 4 := Nat.add_le_add hc hc

set_option maxHeartbeats 650000 in
theorem harmonic {Y J : ℕ} (hYJ : Y ≤ J) :
    (∑ t ∈ Finset.Icc (-(J:ℤ)) (J:ℤ), 1 / dist Y t) ≤ 4*(1+Real.log (J:ℝ)) := by
  let I := Finset.Icc (-(J:ℤ)) (J:ℤ)
  let S := I.filter (fun t => gap Y t ≠ 0)
  let A := Finset.Icc 1 J
  let w (k : ℕ) : ℝ := 1/(k:ℝ)
  have he : (∑ t ∈ I, 1/dist Y t) = ∑ t ∈ S, w (gap Y t) := by
    dsimp only [S]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← cast_gap]
    by_cases h : gap Y t = 0 <;> simp [w,h]
  have hm (t : ℤ) (ht : t ∈ S) : gap Y t ∈ A := by
    obtain ⟨htI, hne⟩ := Finset.mem_filter.mp ht
    have htJ := abs_le.mpr (Finset.mem_Icc.mp htI)
    have hty : abs (|t| - (Y:ℤ)) ≤ (J:ℤ) := by
      rw [abs_le]
      have hYJ' : (Y:ℤ) ≤ J := Int.ofNat_le.mpr hYJ
      have h₀ := abs_nonneg t
      omega
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hne,
      Int.ofNat_le.mp (by simpa only [int_gap] using hty)⟩
  have hh : (∑ k ∈ A, w k) ≤ 1 + Real.log (J:ℝ) := calc
    _ = (ivanovHarmonicArcDistance J : ℝ) := by
      rw [ivanovHarmonicArcDistance, harmonic_eq_sum_Icc, Rat.cast_sum]
      simp only [A, w, one_div, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ _ := harmonic_le_one_add_log J
  change (∑ t ∈ I, 1/dist Y t) ≤ _
  rw [he, ← Finset.sum_fiberwise_of_maps_to' hm w]
  calc
    _ ≤ ∑ k ∈ A, 4*w k := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_fiber S Y k)
        (div_nonneg zero_le_one (Nat.cast_nonneg k))
    _ = 4*(∑ k ∈ A, w k) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by norm_num)

set_option maxHeartbeats 650000 in
theorem zeros (Y J : ℕ) :
    (∑ t ∈ Finset.Icc (-(J:ℤ)) (J:ℤ), if dist Y t = 0 then (1:ℝ) else 0) ≤ 2 := by
  let I := Finset.Icc (-(J:ℤ)) (J:ℤ)
  let S := I.filter (fun t => dist Y t = 0)
  have hs : S ⊆ ({(Y:ℤ), -(Y:ℤ)} : Finset ℤ) := by
    intro t ht
    have hz := (Finset.mem_filter.mp ht).2
    have hGap : gap Y t = 0 := by
      rw [← cast_gap] at hz
      exact_mod_cast hz
    have hZ := int_gap Y t
    rw [hGap, Nat.cast_zero] at hZ
    have hAbs : |t| = (Y:ℤ) := sub_eq_zero.mp (abs_eq_zero.mp hZ.symm)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases abs_choice t with he | he <;> omega
  have hc := (Finset.card_le_card hs).trans (pair_card_le (Y:ℤ) (-(Y:ℤ)))
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hc

set_option maxHeartbeats 650000 in
theorem inside {Y J : ℕ} (hY : 1 ≤ Y) :
    (∑ t ∈ Finset.Icc (-(J:ℤ)) (J:ℤ), if |(t:ℝ)| ≤ Y then (1:ℝ) else 0) ≤ 3*(Y:ℝ) := by
  let I := Finset.Icc (-(J:ℤ)) (J:ℤ)
  let S := I.filter (fun t : ℤ => |(t:ℝ)| ≤ (Y:ℝ))
  have hs : S ⊆ Finset.Icc (-(Y:ℤ)) (Y:ℤ) := by
    intro t ht
    have hz := (Finset.mem_filter.mp ht).2
    have hZ : |t| ≤ (Y:ℤ) := by exact_mod_cast hz
    exact Finset.mem_Icc.mpr (abs_le.mp hZ)
  have hc : S.card ≤ 3*Y := calc
    _ ≤ (Finset.Icc (-(Y:ℤ)) (Y:ℤ)).card := Finset.card_le_card hs
    _ = 2*Y+1 := by rw [Int.card_Icc]; omega
    _ ≤ _ := by omega
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  change (S.card:ℝ) ≤ 3*(Y:ℝ)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hc

end FiveCycle.ArcDistance
end

/- Upstream section ArcFee. -/
section
open scoped BigOperators Classical

namespace FiveCycle.ArcFee

open FiveCycle.ArcClip
variable {Y J : ℕ} {X μ : ℝ}

set_option maxHeartbeats 850000 in
noncomputable def fee (Y : ℕ) (X μ lam : ℝ) (t : ℤ) :=
  edge (gap ((t:ℝ)/Y)) + 2*μ*(rate ((t:ℝ)/Y) lam * (64 * X))

set_option maxHeartbeats 850000 in
theorem nonneg (Y : ℕ) (hx : 0 ≤ X) (hm : 0 ≤ μ) (lam : ℝ) (t : ℤ) :
    0 ≤ fee Y X μ lam t := add_nonneg (by unfold edge; split <;> norm_num)
    (mul_nonneg (by positivity) (mul_nonneg (rate_nonneg _ _) (by positivity)))

set_option maxHeartbeats 850000 in
theorem exact_fee (hY : 0 < Y) (X μ lam : ℝ) (t : ℤ) :
    fee Y X μ lam t = (if ArcDistance.dist Y t = 0 then (1:ℝ) else 0) +
      (128*X*μ) * ((Y:ℝ)*(1/ArcDistance.dist Y t) +
        (8*|lam|)*(if |(t:ℝ)| ≤ Y then (1:ℝ) else 0)) := by
  have hp : (0:ℝ) < Y := Nat.cast_pos.mpr hY
  have he : gap ((t:ℝ)/Y) = ArcDistance.dist Y t / Y := by
    unfold gap ArcDistance.dist
    rw [abs_div,abs_of_pos hp]
    rw [show |(t:ℝ)| /(Y:ℝ)-1 = (|(t:ℝ)| -Y)/Y by field_simp,abs_div,abs_of_pos hp]
  have hz : gap ((t:ℝ)/Y) = 0 ↔ ArcDistance.dist Y t = 0 := by
    rw [he,div_eq_zero_iff]
    exact or_iff_left hp.ne'
  have hu : |(t:ℝ)/Y| ≤ 1 ↔ |(t:ℝ)| ≤ Y := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
  have hr : 1/gap ((t:ℝ)/Y) = (Y:ℝ)*(1/ArcDistance.dist Y t) := by
    rw [he,one_div,inv_div,one_div,div_eq_mul_inv]
  simp only [fee,rate,band,edge,hz,hu,hr]
  ring

set_option maxHeartbeats 850000 in
theorem bound (hY : 0 < Y) (hJ : Y ≤ J) (hx : 0 ≤ X) (hm : 0 ≤ μ) (lam : ℝ) :
    (∑ t ∈ Finset.Icc (-(J:ℤ)) (J:ℤ), fee Y X μ lam t) ≤
      2 + X*Y*μ * (512*(1+Real.log (J:ℝ)) + 3072*|lam|) := by
  simp only [exact_fee hY,Finset.sum_add_distrib,← Finset.mul_sum]
  have hi := ArcDistance.inside (J := J) hY
  refine (add_le_add (ArcDistance.zeros Y J)
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (ArcDistance.harmonic hJ) (Nat.cast_nonneg Y))
      (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 8*|lam|)))
        (by positivity : 0 ≤ 128*X*μ))).trans_eq ?_
  ring

end FiveCycle.ArcFee
end
