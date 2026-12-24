import Conjectures.Cuts.Refute6c680ab9592b8aa72db0d867.Part017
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

/- Adapted from BPSW.ArcFourier in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators

namespace BPSW.ArcFourier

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

end BPSW.ArcFourier
end

/- Adapted from BPSW.ArcSmooth in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.ArcSmooth

open BPSW.ArcGrid BPSW.ArcNode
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

end BPSW.ArcSmooth
end

/- Adapted from BPSW.ArcRow in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped Classical

namespace BPSW.ArcRow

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

end BPSW.ArcRow
end

/- Adapted from BPSW.ArcLipschitz in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.ArcLipschitz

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

end BPSW.ArcLipschitz
end

/- Adapted from BPSW.ArcClip in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.ArcClip

open BPSW.ArcNode BPSW.ArcLipschitz BPSW.ArcSmooth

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

end BPSW.ArcClip
end

/- Adapted from BPSW.ArcSpectrum in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.ArcSpectrum

open BPSW.ArcGrid BPSW.ArcSmooth BPSW.ArcNode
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

end BPSW.ArcSpectrum
end

/- Adapted from BPSW.ArcTransport in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.ArcTransport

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

end BPSW.ArcTransport
end

/- Adapted from BPSW.ArcForm in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.ArcForm

open BPSW.ArcTransport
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

end BPSW.ArcForm
end

/- Adapted from BPSW.ArcRowBound in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical ComplexConjugate

namespace BPSW.ArcRowBound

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

end BPSW.ArcRowBound
end

/- Adapted from BPSW.ArcSchur in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.ArcSchur

open BPSW.ArcGate BPSW.ArcSplit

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

end BPSW.ArcSchur
end

/- Adapted from BPSW.ArcShift in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.ArcShift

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

end BPSW.ArcShift
end

/- Adapted from BPSW.ArcPack in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.ArcPack

open BPSW.ArcBox BPSW.PairFiber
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

end BPSW.ArcPack
end

/- Adapted from BPSW.ArcUnique in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.ArcUnique

open BPSW.ArcBox BPSW.ArcPack BPSW.PairFiber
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

end BPSW.ArcUnique
end

/- Adapted from BPSW.ArcFold in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.ArcFold

open BPSW.PairFiber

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

end BPSW.ArcFold
end

/- Adapted from BPSW.ArcDegree in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators

namespace BPSW.ArcDegree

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

end BPSW.ArcDegree
end

/- Adapted from BPSW.ArcBad in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.ArcBad

open BPSW.ArcSplit BPSW.PairFiber BPSW.ArcSums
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

end BPSW.ArcBad
end

/- Adapted from BPSW.ArcCost in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.ArcCost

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

end BPSW.ArcCost
end

/- Adapted from BPSW.ArcEstimate in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.ArcEstimate

open BPSW.ArcSums BPSW.PairFiber BPSW.PairOverlap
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

end BPSW.ArcEstimate
end

/- Adapted from BPSW.ArcWeight in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.ArcWeight

open BPSW.ArcBox BPSW.ArcPack BPSW.PairFiber BPSW.ArcNode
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

end BPSW.ArcWeight
end

/- Adapted from BPSW.ArcDistance in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
abbrev ivanovHarmonicArcDistance := harmonic

open scoped BigOperators Classical

namespace BPSW.ArcDistance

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

end BPSW.ArcDistance
end

/- Adapted from BPSW.ArcFee in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.ArcFee

open BPSW.ArcClip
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

end BPSW.ArcFee
end

/- Adapted from BPSW.ArcPeriod in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators

namespace BPSW.ArcPeriod

set_option maxHeartbeats 650000 in
theorem add_one (m : ℕ) (θ : ℝ) : ArcFejer.L m (θ+1) = ArcFejer.L m θ := by
  let k := 2*(Real.pi:ℂ)*Complex.I
  have he (j : ℕ) : Complex.exp (k*((θ+1:ℝ):ℂ)*(j:ℂ)) =
      Complex.exp (k*(θ:ℂ)*(j:ℂ)) := by
    rw [Complex.ofReal_add, Complex.ofReal_one,
      show k*((θ:ℂ)+1)*(j:ℂ) = k*(θ:ℂ)*(j:ℂ) + (j:ℂ)*k by ring,
      Complex.exp_add]
    change Complex.exp (k*(θ:ℂ)*(j:ℂ)) *
      Complex.exp ((j:ℂ)*(2*(Real.pi:ℂ)*Complex.I)) = _
    rw [Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  unfold ArcFejer.L
  change ‖∑ j ∈ Finset.range m, Complex.exp (k*((θ+1:ℝ):ℂ)*(j:ℂ))‖^2 / (m:ℝ) =
    ‖∑ j ∈ Finset.range m, Complex.exp (k*(θ:ℂ)*(j:ℂ))‖^2 / (m:ℝ)
  simp only [he]

set_option maxHeartbeats 650000 in
theorem sub_one (m : ℕ) (θ : ℝ) : ArcFejer.L m (θ-1) = ArcFejer.L m θ := by
  simpa only [sub_add_cancel] using (add_one m (θ-1)).symm

set_option maxHeartbeats 650000 in
private theorem shifted_bound (m : ℕ) {θ φ : ℝ}
    (h : |θ| ≤ 2*|φ|) (hφ : |φ| ≤ 1/2) (he : ArcFejer.L m θ = ArcFejer.L m φ) :
    |θ|^2 * ArcFejer.L m θ ≤ 1/(m:ℝ) := calc
  _ = |θ|^2 * ArcFejer.L m φ := by rw [he]
  _ ≤ (2*|φ|)^2 * ArcFejer.L m φ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h 2) (ArcFejer.nonneg m φ)
  _ = 4*|φ|^2 * ArcFejer.L m φ := by ring
  _ ≤ _ := ArcFejer.weighted m hφ

set_option maxHeartbeats 650000 in
theorem weighted (m : ℕ) {θ : ℝ} (hθ : |θ| ≤ 2/3) :
    |θ|^2 * ArcFejer.L m θ ≤ 1/(m:ℝ) := by
  by_cases hhalf : |θ| ≤ 1/2
  · have hself : |θ| ≤ 2*|θ| := by linarith only [abs_nonneg θ]
    exact shifted_bound m hself hhalf rfl
  have hbig : 1/2 < |θ| := lt_of_not_ge hhalf
  by_cases hsign : 0 ≤ θ
  · rw [abs_of_nonneg hsign] at hbig hθ
    have hφ : |θ-1| = 1-θ := by
      rw [abs_of_nonpos (by linarith only [hθ])]
      ring
    refine shifted_bound m (φ := θ-1) ?_ ?_ (sub_one m θ).symm
    · rw [abs_of_nonneg hsign, hφ]
      linarith only [hθ]
    · rw [hφ]
      linarith only [hbig]
  · have hn := le_of_not_ge hsign
    rw [abs_of_nonpos hn] at hbig hθ
    have hφ : |θ+1| = θ+1 := abs_of_nonneg (by linarith only [hθ])
    refine shifted_bound m (φ := θ+1) ?_ ?_ (add_one m θ).symm
    · rw [abs_of_nonpos hn, hφ]
      linarith only [hθ]
    · rw [hφ]
      linarith only [hbig]

end BPSW.ArcPeriod
end

/- Adapted from BPSW.ArcHarmonic in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.ArcHarmonic

set_option maxHeartbeats 650000 in
private theorem compare {M : ℕ} (S : Finset (ZMod M))
    (d : ZMod M → ℕ) (w : ZMod M → ℝ)
    (hd : ∀ j ∈ S, d j ∈ Finset.Icc 1 M) (hi : Set.InjOn d (S : Set (ZMod M)))
    (hw : ∀ j ∈ S, w j ≤ 1/(d j : ℝ)) :
    (∑ j ∈ S, w j) ≤ 1 + Real.log (M:ℝ) := by
  have hh : (∑ n ∈ Finset.Icc 1 M, (1:ℝ)/(n:ℝ)) = (harmonic M : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    simp only [one_div, Rat.cast_inv, Rat.cast_natCast]
  have hs : S.image d ⊆ Finset.Icc 1 M := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    exact hd j hj
  calc
    _ ≤ ∑ j ∈ S, (1:ℝ)/(d j : ℝ) := Finset.sum_le_sum hw
    _ = ∑ n ∈ S.image d, (1:ℝ)/(n:ℝ) := by rw [Finset.sum_image hi]
    _ ≤ ∑ n ∈ Finset.Icc 1 M, (1:ℝ)/(n:ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => div_nonneg zero_le_one (Nat.cast_nonneg n))
    _ = _ := hh
    _ ≤ _ := harmonic_le_one_add_log M

set_option maxHeartbeats 650000 in
theorem bound {M : ℕ} [NeZero M] (a : ℝ) (ha0 : 0 ≤ a) (haM : a < (M:ℝ)) :
    (∑ j : ZMod M, (1:ℝ)/(1+|a-(j.val:ℝ)|)) ≤ 2*(1+Real.log (M:ℝ)) := by
  let k := ⌊a⌋₊
  let S : Finset (ZMod M) := Finset.univ.filter (fun j => (j.val:ℝ) ≤ a)
  let T : Finset (ZMod M) := Finset.univ.filter (fun j => a < (j.val:ℝ))
  let w (j : ZMod M) : ℝ := 1/(1+|a-(j.val:ℝ)|)
  have hk : (k:ℝ) ≤ a := Nat.floor_le ha0
  have hkM : k < M := by exact_mod_cast hk.trans_lt haM
  have hak : a < (k:ℝ)+1 := Nat.lt_floor_add_one a
  have hSl (j : ZMod M) (hj : j ∈ S) : (j.val:ℝ) ≤ a := (Finset.mem_filter.mp hj).2
  have hTl (j : ZMod M) (hj : j ∈ T) : a < (j.val:ℝ) := (Finset.mem_filter.mp hj).2
  have hSn (j : ZMod M) (hj : j ∈ S) : j.val ≤ k := (Nat.le_floor_iff ha0).mpr (hSl j hj)
  have hTn (j : ZMod M) (hj : j ∈ T) : k < j.val := by exact_mod_cast hk.trans_lt (hTl j hj)
  have hS : (∑ j ∈ S, w j) ≤ 1 + Real.log (M:ℝ) := by
    refine compare S (fun j => k-j.val+1) w ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j hj j' hj' he
      apply ZMod.val_injective M
      have h₁ := hSn j hj
      have h₂ := hSn j' hj'
      change k-j.val+1 = k-j'.val+1 at he
      omega
    · intro j hj
      have h₁ := hSn j hj
      have hj' := hSl j hj
      unfold w
      rw [abs_of_nonneg (sub_nonneg.mpr hj')]
      apply one_div_le_one_div_of_le (by exact_mod_cast (show 0 < k-j.val+1 by omega))
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub h₁]
      linarith only [hk]
  have hT : (∑ j ∈ T, w j) ≤ 1 + Real.log (M:ℝ) := by
    refine compare T (fun j => j.val-k) w ?_ ?_ ?_
    · intro j hj
      have h₁ := hTn j hj
      have h₂ := ZMod.val_lt j
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j hj j' hj' he
      apply ZMod.val_injective M
      have h₁ := hTn j hj
      have h₂ := hTn j' hj'
      change j.val-k = j'.val-k at he
      omega
    · intro j hj
      have h₁ := hTn j hj
      have hj' := hTl j hj
      unfold w
      rw [abs_of_nonpos (sub_nonpos.mpr hj'.le)]
      apply one_div_le_one_div_of_le (by exact_mod_cast (show 0 < j.val-k by omega))
      rw [Nat.cast_sub h₁.le]
      linarith only [hak]
  have he : (∑ j ∈ S, w j) + (∑ j ∈ T, w j) = ∑ j : ZMod M, w j := by
    simpa only [S, T, not_le] using
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ZMod M => (j.val:ℝ) ≤ a) w
  change (∑ j : ZMod M, w j) ≤ _
  rw [← he]
  linarith only [hS, hT]

end BPSW.ArcHarmonic
end

/- Adapted from BPSW.ArcMoment in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.ArcMoment

open BPSW.ArcSmooth
variable {M m : ℕ} [NeZero M] {P z : ℝ}

set_option maxHeartbeats 850000 in
private theorem estimate {t : ℝ} (hm : 0 < m) (ht : |t| ≤ 2/3) :
    |t| * ArcFejer.L m t * (1 + |t| * (4*(m:ℝ))) ≤ 5 := by
  let l := ArcFejer.L m t
  have hn := ArcFejer.nonneg m t
  have hh : |t|^2 * l * (m:ℝ) ≤ 1 :=
    (le_div_iff₀ (Nat.cast_pos.mpr hm)).mp (ArcPeriod.weighted m ht)
  have he : |t| * l ≤ 1 := by
    rcases le_total (|t| * (m:ℝ)) 1 with h|h
    · exact (mul_le_mul_of_nonneg_left (ArcFejer.le_length m t) (abs_nonneg _)).trans h
    have hu := mul_le_mul_of_nonneg_left h (mul_nonneg (abs_nonneg t) hn)
    unfold l at *
    nlinarith only [hu,hh]
  unfold l at *
  linarith only [hh,he]

set_option maxHeartbeats 850000 in
theorem point (hm : 0 < m) (hM : M = 4*m) (hp : 18 ≤ P) (hz : 0 ≤ z) (hz' : z ≤ 3)
    (j : ZMod M) :
    |z - pt P j| * prob m P z j ≤
      (5*P/(M:ℝ)) * (1 / (1 + |(z/P+1/2)*(M:ℝ) - (j.val:ℝ)|)) := by
  have hP : 0 < P := by linarith
  have hpos : (0:ℝ) < M := Nat.cast_pos.mpr (NeZero.pos _)
  let t := (z - pt P j)/P
  have ht : t = z/P + 1/2 - j.val/(M:ℝ) := by
    unfold t pt
    field_simp
    ring
  have h1 : (j.val:ℝ)/M < 1 := (div_lt_one hpos).mpr (by exact_mod_cast j.val_lt)
  have h2 : z/P ≤ 1/6 := (div_le_iff₀ hP).mpr (by linarith)
  have h3 : |t| ≤ 2/3 := by
    rw [ht,abs_le]
    constructor <;> linarith [div_nonneg hz hP.le,div_nonneg (Nat.cast_nonneg j.val) hpos.le]
  have ha : |(z/P+1/2)*(M:ℝ) - (j.val:ℝ)| = |t| * (4*(m:ℝ)) := by
    rw [show (z/P+1/2)*(M:ℝ) - (j.val:ℝ) = t*M by
      rw [ht,sub_mul,div_mul_cancel₀ _ hpos.ne'],abs_mul,abs_of_pos hpos,
        show (M:ℝ) = 4*(m:ℝ) by exact_mod_cast hM]
  have hb : |z - pt P j| = |t| * P := by
    unfold t
    rw [abs_div,abs_of_pos hP,div_mul_cancel₀ _ hP.ne']
  rw [ha,hb,prob,L]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    ((le_div_iff₀ (by positivity : 0 < 1+|t| *(4*(m:ℝ)))).mpr (estimate hm h3))
    (by positivity : 0 ≤ P/(M:ℝ)) |>.trans_eq ?_)
  · change |t| * P * (ArcFejer.L m t / _) = _
    ring
  · ring

set_option maxHeartbeats 850000 in
theorem bound (hm : 0 < m) (hM : M = 4*m) (hp : 18 ≤ P) (hz : 0 ≤ z) (hz' : z ≤ 3) :
    (∑ j : ZMod M, |z - pt P j| * prob m P z j) ≤ 5*P/(M:ℝ) * (2*(1+Real.log M)) := by
  have hP : 0 < P := by linarith
  have hpos : (0:ℝ) < M := Nat.cast_pos.mpr (NeZero.pos _)
  have he : z/P < 1/2 := (div_lt_iff₀ hP).mpr (by linarith)
  have ha : (z/P+1/2)*(M:ℝ) < M := mul_lt_of_lt_one_left hpos (by linarith)
  refine (Finset.sum_le_sum (fun j _ => point hm hM hp hz hz' j)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (ArcHarmonic.bound _ (by positivity) ha) (by positivity)

end BPSW.ArcMoment
end

/- Adapted from BPSW.ArcError in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.ArcError

open BPSW.ArcBox BPSW.ArcNode BPSW.ArcSmooth BPSW.ArcClip

set_option maxHeartbeats 850000 in
noncomputable def mu (P : ℝ) (M : ℕ) := 5*P/(M:ℝ) * (2*(1+Real.log M))
variable {Y L M m : ℕ} [NeZero M] {P : ℝ}

set_option maxHeartbeats 850000 in
theorem position (hY : 0 < Y) (hL : 0 < L) (x y : Triple) (hx : 0 < num x) (hy : 0 < num y) :
    (((num x:ℤ) - num y:ℤ):ℝ) / Y =
      arg L (logPt Y L x) (logPt Y L y) := by
  unfold arg logPt
  rw [Real.exp_log (by positivity),Real.exp_log (by positivity)]
  push_cast
  field_simp

set_option maxHeartbeats 850000 in
theorem single (hY : 0 < Y) (hL : 0 < L) (hm : 0 < m) (hM : M = 4*m) (hp : 18 ≤ P)
    (x y : Triple) (hx : 0 < num x) (hy : 0 < num y)
    (hu : 0 ≤ logPt Y L x ∧ logPt Y L x ≤ 3) (hv : 0 ≤ logPt Y L y ∧ logPt Y L y ≤ 3)
    (lam : ℝ) :
    ‖K lam (arg L (logPt Y L x) (logPt Y L y)) -
      ArcTransport.avg (Finset.univ : Finset (ZMod M)) (prob m P (logPt Y L x))
        (prob m P (logPt Y L y)) (fun i j => clip L lam (pt P i) (pt P j))‖ ≤
      ArcFee.fee Y L (mu P M) lam ((num x:ℤ)-num y) := by
  have hP : 0 < P := by linarith
  have hM' : 2*m < M := by omega
  have hh (z : ℝ) (j : ZMod M) : 0 ≤ prob m P z j :=
    div_nonneg (ArcFejer.nonneg _ _) (Nat.cast_nonneg _)
  have he := position hY hL x y hx hy
  rw [← he]
  exact ArcTransport.pair (fun j _ => hh _ j) (fun j _ => hh _ j)
    (mass hm hM' hP _) (mass hm hM' hP _)
    (ArcMoment.bound hm hM hp hu.1 hu.2) (ArcMoment.bound hm hM hp hv.1 hv.2)
    (mul_nonneg (rate_nonneg _ _) (by positivity)) _ _
    (fun _ _ _ _ => point hu hv (by exact_mod_cast hL : (1:ℝ) ≤ L) lam he)

end BPSW.ArcError
end

/- Adapted from BPSW.ArcData in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.ArcData

open BPSW.ArcBox BPSW.ArcNode

set_option maxHeartbeats 850000 in
structure Cell (b X Y L : ℕ) (A S T : Finset ℕ) (D B : ℕ → ℝ) : Prop where
  hb : 1 ≤ b
  hx : X = 2^b
  hl : 0 < L
  hL : X ≤ 4*L
  hY : 0 < Y
  ha : ∀ a ∈ A, Y ≤ a ∧ a < 2*Y
  hc : ∀ a ∈ A, ∀ u ∈ S, ∀ v ∈ T, D u * B v ≠ 0 → a.Coprime (u*v)
  hu : ∀ u ∈ S, ∀ v ∈ T, 1 < u*v ∧ u*v ≤ X
  lo : ∀ u ∈ S, ∀ v ∈ T, L ≤ u*v
  short : ∃ R : ℕ, R^2 ≤ X ∧ (S ⊆ Finset.Icc 1 R ∨ T ⊆ Finset.Icc 1 R)
  hd : ∀ u ∈ S, ∀ v ∈ T, |D u * B v| ≤ (b:ℝ)^4

variable {b X Y L : ℕ} {S T A : Finset ℕ} {D B : ℕ → ℝ}

set_option maxHeartbeats 850000 in
theorem log_bounds (hY : 0 < Y) (hL : 0 < L) (x : Triple)
    (h : Y*L ≤ num x) (h' : num x ≤ 8*(Y*L)) :
    0 < num x ∧ 0 ≤ logPt Y L x ∧ logPt Y L x ≤ 3 := by
  have hn := lt_of_lt_of_le (Nat.mul_pos hY hL) h
  have hp : (0:ℝ) < Y*(L:ℝ) := by positivity
  have h1 : (Y:ℝ)*L ≤ num x := by exact_mod_cast h
  have h2 : (num x:ℝ) ≤ 8*((Y:ℝ)*L) := by exact_mod_cast h'
  refine ⟨hn,Real.log_nonneg ((one_le_div hp).mpr h1),?_⟩
  apply (Real.log_le_iff_le_exp (by positivity : 0 < (num x:ℝ) / (Y * (L:ℝ)))).mpr
  refine ((div_le_iff₀ hp).mpr h2).trans ?_
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) Real.exp_one_gt_two.le 3
  rw [← Real.exp_nat_mul] at he
  norm_num at he
  exact he

set_option maxHeartbeats 850000 in
theorem valid (d : Cell b X Y L A S T D B) (x : Triple) (hx : x ∈ box A S T) :
    0 < num x ∧ 0 ≤ logPt Y L x ∧ logPt Y L x ≤ 3 := by
  obtain ⟨ha,hv⟩ := Finset.mem_product.mp hx
  obtain ⟨hu,hv'⟩ := Finset.mem_product.mp hv
  obtain ⟨hl,hh⟩ := d.ha _ ha
  exact log_bounds d.hY d.hl x (Nat.mul_le_mul hl (d.lo _ hu _ hv'))
    ((Nat.mul_le_mul hh.le ((d.hu _ hu _ hv').2.trans d.hL)).trans_eq (by ring))

end BPSW.ArcData
end

/- Adapted from BPSW.ArcMajorError in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.ArcMajorError

open BPSW.ArcBox BPSW.ArcNode BPSW.ArcError BPSW.ArcData BPSW.ArcClip
open BPSW.ArcSmooth BPSW.ArcForm

variable {b X Y L' M m : ℕ} [NeZero M] {S T A : Finset ℕ} {D B : ℕ → ℝ} {P : ℝ}

set_option maxHeartbeats 850000 in
noncomputable def smoothed (M m : ℕ) [NeZero M] (P : ℝ)
    (E : Finset Triple) (f : Triple → ℂ) (z : Triple → ℝ) (X lam : ℝ) :=
  quad (Finset.univ : Finset (ZMod M)) (spread E f (fun x => prob m P (z x)))
    (fun i j => clip X lam (pt P i) (pt P j))

set_option maxHeartbeats 850000 in
noncomputable def error (b Y L : ℕ) (μ lam : ℝ) :=
  (2 + (L:ℝ)*Y*μ * (512*(1+Real.log (↑(16*Y*L:ℕ):ℝ)) + 3072*|lam|)) *
    (128*(L:ℝ)*Y*(b:ℝ)^12)

set_option maxHeartbeats 850000 in
theorem bound {G q : ℕ} [NeZero G] [NeZero q] (c : ℕ) (r : ℤ)
    (d : Cell b X Y L' A S T D B) (hm : 0 < m) (hM : M = 4*m) (hp : 18 ≤ P)
    (lam : ℝ) :
    let E := box A S T
    let f := coeff G q c r D B
    let z := logPt Y L'
    ‖form E f z L' lam - smoothed M m P E f z L' lam‖ ≤ error b Y L' (mu P M) lam := by
  intro E f z
  have hp' : 0 < P := by linarith
  have hn : 0 ≤ mu P M := by
    have := Real.log_nonneg (show (1:ℝ) ≤ M by exact_mod_cast (NeZero.pos M))
    unfold mu
    positivity
  have hj : Y ≤ 16*Y*L' := by
    exact (show Y ≤ 16*Y by omega).trans (Nat.le_mul_of_pos_right _ d.hl)
  obtain ⟨R,hr,hs⟩ := d.short
  let w := ArcFee.fee Y L' (mu P M) lam
  have he := ArcWeight.bound (G := G) (q := q) c r d.hb d.hx d.hL d.hY d.ha d.hc
    d.hu hs d.hd hr w (ArcFee.nonneg Y (Nat.cast_nonneg _) hn lam)
  refine le_trans ?_ (he.trans (mul_le_mul_of_nonneg_right
    (ArcFee.bound d.hY hj (Nat.cast_nonneg L') hn lam) (by positivity)))
  exact ArcForm.transfer E Finset.univ f (fun x => prob m P (z x))
    (fun i j => clip L' lam (pt P i) (pt P j))
    (fun x y => K lam (arg L' (z x) (z y))) (fun x y => w ((num x:ℤ)-num y))
    (fun x hx y hy => single d.hY d.hl hm hM hp x y
      (valid d x hx).1 (valid d y hy).1 (valid d x hx).2 (valid d y hy).2 lam)

end BPSW.ArcMajorError
end

/- Adapted from BPSW.ArcSmoothed in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.ArcSmoothed

open BPSW.ArcBox BPSW.ArcSmooth BPSW.ArcSpectrum BPSW.ArcGrid BPSW.ArcMajorError
open BPSW.ArcNode BPSW.ArcData BPSW.ArcError

variable {M m : ℕ} [NeZero M] {P : ℝ}

set_option maxHeartbeats 850000 in
theorem energy (h : 2*m < M) (hm : 0 < m) (hP : 0 < P) (E : Finset Triple)
    (f : Triple → ℂ) (z : Triple → ℝ) {X : ℝ} (hX : 0 < X) (hPM : P*X ≤ M) (lam : ℝ) :
    ‖smoothed M m P E f z X lam‖ ≤ 7/(P*X) * ∑ k ∈ freq m, ‖signal P E f z k‖ ^ 2 := by
  let g : ZMod M → ℂ := ArcForm.spread E f (fun x => prob m P (z x))
  have he (j : ZMod M) : g j = smooth m P E f z j / (M:ℂ) := by
    simp only [g,ArcForm.spread,prob,Complex.ofReal_div,Complex.ofReal_natCast,smooth,
      Finset.sum_div,mul_div_assoc]
  have hpos : (0:ℝ) < M := Nat.cast_pos.mpr (NeZero.pos _)
  refine (ArcRowBound.bound hP hX hPM lam g).trans ?_
  simp only [he,norm_div,Complex.norm_natCast,div_pow,← Finset.sum_div]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (ArcSpectrum.bound hm h hP E f z) (by positivity : 0 ≤ 7/(P*X)))
  field_simp

set_option maxHeartbeats 850000 in
theorem bound {G q b X Y W : ℕ} [NeZero G] [NeZero q]
    {A S T : Finset ℕ} {D B : ℕ → ℝ} (c : ℕ) (r : ℤ)
    (d : Cell b X Y W A S T D B) (hm : 0 < m) (hM : M = 4*m) (hp : 18 ≤ P)
    (hPM : P*W ≤ (M:ℝ)) (hq : q ∣ G) :
    ‖node Y (box A S T) D B (ArcLift.addr G ((q,c),r))‖ ≤
      error b Y W (mu P M) ((Y:ℝ)*r/G) +
        7/(P*W) * ∑ k ∈ freq m,
          ‖signal P (box A S T) (coeff G q c r D B) (logPt Y W) k‖ ^ 2 := by
  rw [identity d.hY d.hl hq c r D B _ (fun x hx => (valid d x hx).1)]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add
    (ArcMajorError.bound c r d hm hM hp _)
    (energy (by omega : 2*m < M) hm (by linarith : 0 < P) _ _ _ (Nat.cast_pos.mpr d.hl) hPM _))

end BPSW.ArcSmoothed
end

/- Adapted from BPSW.ArcTotal in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.ArcTotal

variable {α β : Type} {I : Finset α} {J : Finset β} {G b W Y P : ℝ}

set_option maxHeartbeats 850000 in
theorem budget (F : α → β → ℂ) (S : α → β → ℝ)
    (hG : 0 < G) (hb : 0 < b) (hW : 0 < W) (hY : 0 < Y) (hp : 0 < P)
    (hcard : ((I.card:ℝ)*J.card)/G ≤ 5*b^192/Y)
    (h : ∀ i ∈ I, ∀ j ∈ J,
      ‖F i j‖ ≤ W*Y^2 / (80*b^202) + 7/(P*W) * S i j)
    (hs : (∑ i ∈ I, ∑ j ∈ J, S i j) ≤ G*P*W^2*Y/(112*b^10)) :
    ‖(∑ i ∈ I, ∑ j ∈ J, F i j) / (G:ℂ)‖ ≤ W*Y/b^10 / 8 := by
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hG]
  refine (div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum (h i hi)))) hG.le).trans ?_
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
  have h1 := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ W*Y^2/(80*b^202))
  have h2 := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 7/(P*W)/G)
  refine le_trans (le_of_eq ?_) ((add_le_add h1 h2).trans_eq ?_)
  · ring
  · field_simp
    ring

open BPSW.ArcNodes

set_option maxHeartbeats 850000 in
theorem card {b G Y : ℕ} (hG : 0 < G) (hb : 1 ≤ b) (hYG : Y ≤ G)
    (hfac : (b^64).factorial ∣ G) (hcut : 4*(b^64)^2*b^64 < Y) :
    (((centers (b^64)).card:ℝ)*(offsets (width G (b^64) Y)).card)/G ≤
      5*(b:ℝ)^192/Y := by
  have he : (major (b^64) (b^64) Y G).card =
      (centers (b^64)).card * (offsets (width G (b^64) Y)).card := by
    exact (Finset.card_image_of_injOn (ArcLift.injOn hG hfac hcut)).trans (Finset.card_product _ _)
  have hp := Nat.one_le_pow 64 b hb
  have hh := ArcNodes.bound (show 0 < Y by omega) hp hp hYG
  rw [he,Nat.cast_mul] at hh
  refine hh.trans_eq ?_
  push_cast
  ring

end BPSW.ArcTotal
end

/- Adapted from BPSW.ArcBudget in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.ArcBudget

open BPSW.ArcMajorError

set_option maxRecDepth 4096 in
set_option maxHeartbeats 850000 in
theorem numeric {b Y L μ a : ℝ} (hb : 32 ≤ b) (hY : 40960*b^214 ≤ Y)
    (hL : 0 ≤ L) (hm : 0 ≤ μ) (hc : L*μ ≤ 16 / b^287) (ha : a ≤ 8192*b^64) :
    (2 + L*Y*μ * a) * (128*L*Y*b^12) ≤ L*Y^2 / (80*b^202) := by
  have hb' : 0 < b := by linarith
  have hy : 0 ≤ Y := le_trans (by positivity) hY
  have hp : 2684354560 ≤ b^9 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 32) hb 9)
  have he : 2 * (128*L*Y*b^12) ≤ L*Y^2 / (160*b^202) := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hY
      (by positivity : 0 ≤ L*Y)).trans_eq (by ring))
    ring
  have hf : L*Y*μ*a * (128*L*Y*b^12) ≤ L*Y^2 / (160*b^202) := by
    rw [show L*Y*μ*a = L*μ*Y*a by ring]
    have hu := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ L*μ*Y)
    have hv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hy)
      (by positivity : 0 ≤ 8192*b^64)
    refine (mul_le_mul_of_nonneg_right (hu.trans hv) (by positivity : 0 ≤ 128*L*Y*b^12)).trans ?_
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hp
      (by positivity : 0 ≤ L*Y^2/(160*b^211))).trans_eq ?_)
    · field_simp
      ring
    · field_simp
  rw [add_mul]
  exact (add_le_add he hf).trans_eq (by ring)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 850000 in
theorem bound {b Y L : ℕ} {μ lam : ℝ} (hb : 32 ≤ b) (hY : 40960*b^214 ≤ Y)
    (hm : 0 ≤ μ) (hc : (L:ℝ)*μ ≤ 16 / (b:ℝ)^287)
    (hl : 1+Real.log (↑(16*Y*L:ℕ):ℝ) ≤ 4*(b:ℝ))
    (ha : |lam| ≤ 2*(b:ℝ)^64) :
    error b Y L μ lam ≤ (L:ℝ)*Y^2 / (80*(b:ℝ)^202) := by
  have h1 : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have h2 := pow_le_pow_right₀ h1 (show 1 ≤ 64 by decide)
  rw [pow_one] at h2
  exact numeric (b := b) (by exact_mod_cast hb) (by exact_mod_cast hY)
    (Nat.cast_nonneg L) hm hc (by linarith)

end BPSW.ArcBudget
end

/- Adapted from BPSW.ArcParameters in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.ArcParameters

set_option maxHeartbeats 850000 in
theorem scale_le {b : ℕ} (hb : 32 ≤ b) : 4*(100*(b+1)) ≤ 2^b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih =>
    rw [pow_succ]
    omega

set_option maxHeartbeats 850000 in
private theorem log_bound {b X Z : ℕ} (hb : 1 ≤ b) (hX : X = 2^b)
    (hZ : 0 < Z) (hle : Z ≤ X^3) : 1 + Real.log Z ≤ 4*(b:ℝ) := by
  have hpos : (0:ℝ) < Z := by exact_mod_cast hZ
  have hle' : (Z:ℝ) ≤ (X:ℝ)^3 := by exact_mod_cast hle
  have h := Real.log_le_log hpos hle'
  have hex : (X:ℝ) = (2:ℝ)^b := by exact_mod_cast hX
  rw [hex, Real.log_pow, Real.log_pow] at h
  have hlog2 : Real.log 2 ≤ 1 := by
    have ht := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    norm_num at ht
    exact ht
  have hc : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hm := mul_le_mul_of_nonneg_left hlog2 (show (0:ℝ) ≤ b by positivity)
  norm_num at h
  linarith only [h, hc, hm]

set_option maxHeartbeats 850000 in
theorem bound {b X P m M L Y : ℕ} (hb : 32 ≤ b) (hX : X = 2^b)
    (hbig : 8*b^288 ≤ X) (hP : P = 100*(b+1)) (hm : m = P*X*b^288) (hM : M = 4*m)
    (hL : 1 ≤ L) (hLX : L ≤ X) (hY : 1 ≤ Y) (hYX : Y ≤ X) :
    1 + Real.log M ≤ 5*(b:ℝ) ∧
    1 + Real.log (↑(16*Y*L:ℕ):ℝ) ≤ 4*(b:ℝ) ∧
    (L:ℝ) * ArcError.mu P M ≤ 16/(b:ℝ)^287 := by
  have hb₀ : 0 < b := by omega
  have hX₀ : 0 < X := by rw [hX]; positivity
  have hP₀ : 0 < P := by rw [hP]; positivity
  have hM₀ : 0 < M := by rw [hM, hm]; positivity
  have h4P : 4*P ≤ X := by rw [hP, hX]; exact scale_le hb
  have hbpow : b^288 ≤ X := by omega
  have hMle : M ≤ X^3 := calc
    M = (4*P)*X*b^288 := by rw [hM, hm]; ring
    _ ≤ X*X*X := Nat.mul_le_mul (Nat.mul_le_mul h4P le_rfl) hbpow
    _ = _ := by ring
  have h16 : 16 ≤ X := by
    rw [hX]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ b by omega)
  have hLYle : 16*Y*L ≤ X^3 := calc
    _ ≤ X*X*X := Nat.mul_le_mul (Nat.mul_le_mul h16 hYX) hLX
    _ = _ := by ring
  have hb₁ : 1 ≤ b := by omega
  have hbR : (0:ℝ) < b := by exact_mod_cast hb₀
  have hXR : (0:ℝ) < X := by exact_mod_cast hX₀
  have hPR : (0:ℝ) < P := by exact_mod_cast hP₀
  have hMR : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hlog : 1 + Real.log M ≤ 5*(b:ℝ) := by
    have := log_bound hb₁ hX hM₀ hMle
    linarith only [this, hbR]
  refine ⟨hlog, log_bound hb₁ hX (by positivity) hLYle, ?_⟩
  have hLdiv : (L:ℝ)/X ≤ 1 := (div_le_one hXR).mpr (by exact_mod_cast hLX)
  have hmR : (M:ℝ) = 4*(P:ℝ)*(X:ℝ)*(b:ℝ)^288 := by
    rw [hM, hm]
    push_cast
    ring
  have hden : 5*(P:ℝ)/M = (5/4)/((X:ℝ)*(b:ℝ)^288) := by
    rw [hmR]
    field_simp [hXR.ne', hPR.ne', hbR.ne']
  have hlog₀ : 0 ≤ 1 + Real.log M := by
    have := Real.log_nonneg hMR
    linarith
  calc
    (L:ℝ) * ArcError.mu P M =
        ((5/2)*((L:ℝ)/X) * (1 + Real.log M)) / (b:ℝ)^288 := by
      rw [ArcError.mu, hden]
      field_simp [hXR.ne', hbR.ne']
      ring
    _ ≤ ((5/2)*(1:ℝ) * (5*(b:ℝ))) / (b:ℝ)^288 := by
      refine div_le_div_of_nonneg_right (mul_le_mul ?_ hlog hlog₀ (by norm_num)) (by positivity)
      exact mul_le_mul_of_nonneg_left hLdiv (by norm_num)
    _ = (25/2) / (b:ℝ)^287 := by
      rw [show (b:ℝ)^288 = (b:ℝ)^287*(b:ℝ) from pow_succ _ _]
      field_simp [hbR.ne']
      ring
    _ ≤ 16 / (b:ℝ)^287 := div_le_div_of_nonneg_right (by norm_num) (by positivity)

end BPSW.ArcParameters
end

/- Adapted from BPSW.ArcModulus in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.ArcModulus

set_option maxHeartbeats 850000 in
theorem bounds {b y X Y Q G : ℕ} (hb : 32 ≤ b) (hy : y < b)
    (hX : X = 2^b) (hY : Y = 2^y) (hQ : Q = b^64) (hG : G = 2*X*Q.factorial)
    (ha : ∃ a ∈ Finset.Ico Y (2*Y), 1 < a ∧ ∀ p : ℕ, p.Prime → p ∣ a → b^224 < p) :
    Q.factorial ∣ G ∧ 2*Y < G ∧ 40960*b^214 ≤ Y ∧ 4*Q^2*Q < Y ∧ Y ∣ G := by
  obtain ⟨a, haY, ha₁, haP⟩ := ha
  have ha₂ := (Finset.mem_Ico.mp haY).2
  have hap := haP a.minFac (Nat.minFac_prime ha₁.ne') (Nat.minFac_dvd a)
  have hpa := Nat.le_of_dvd (show 0 < a by omega) (Nat.minFac_dvd a)
  have hband : b^224 < 2*Y := (hap.trans_le hpa).trans ha₂
  have hb₀ : 0 < b := by omega
  have hb₁₀ : 81920 ≤ b^10 := calc
    81920 ≤ (32:ℕ)^10 := by norm_num
    _ ≤ _ := Nat.pow_le_pow_left hb 10
  have hpow : 2*(40960*b^214) ≤ b^224 := calc
    2*(40960*b^214) = b^214*81920 := by ring
    _ ≤ b^214*b^10 := Nat.mul_le_mul_left _ hb₁₀
    _ = _ := (pow_add b 214 10).symm
  have hlow : 40960*b^214 ≤ Y := by omega
  have hpow' : b^192 ≤ b^214 := Nat.pow_le_pow_right hb₀ (by decide)
  have hbpow : 0 < b^214 := pow_pos hb₀ _
  have hcut : 4*Q^2*Q < Y := calc
    _ = 4*b^192 := by rw [hQ]; ring
    _ ≤ 4*b^214 := Nat.mul_le_mul_left 4 hpow'
    _ < 40960*b^214 := Nat.mul_lt_mul_of_pos_right (by decide) hbpow
    _ ≤ _ := hlow
  have hXY : Y < X := by
    rw [hY, hX]
    exact Nat.pow_lt_pow_right (by decide) hy
  have hGlo : 2*X ≤ G := by
    rw [hG]
    exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  have hYG : 2*Y < G := (Nat.mul_lt_mul_of_pos_left hXY (by decide)).trans_le hGlo
  have hYX : Y ∣ X := by
    rw [hY, hX]
    exact pow_dvd_pow _ hy.le
  refine ⟨?_, hYG, hlow, hcut, hYX.trans ?_⟩
  · rw [hG]
    exact dvd_mul_left _ _
  · rw [hG, Nat.mul_assoc]
    exact (dvd_mul_right X Q.factorial).trans (dvd_mul_left _ _)

set_option maxHeartbeats 850000 in
theorem offset {G Q Y : ℕ} [NeZero G] (hY : 0 < Y) {r : ℤ}
    (hr : r ∈ ArcNodes.offsets (ArcNodes.width G Q Y)) :
    |(Y:ℝ)*(r:ℝ)/(G:ℝ)| ≤ 2*(Q:ℝ) := by
  let R := ArcNodes.width G Q Y
  have hr' : -(R:ℤ) ≤ r ∧ r ≤ (R:ℤ) := Finset.mem_Icc.mp hr
  have hR : |(r:ℝ)| ≤ (R:ℝ) := abs_le.mpr
    ⟨by exact_mod_cast hr'.1, by exact_mod_cast hr'.2⟩
  have hwidth : (R:ℝ)*(Y:ℝ) ≤ 2*(G:ℝ)*(Q:ℝ) := by
    exact_mod_cast (show R*Y ≤ 2*G*Q from Nat.div_mul_le_self _ _)
  have hGR : (0:ℝ) < G := by exact_mod_cast NeZero.pos G
  have hYR : (0:ℝ) < Y := by exact_mod_cast hY
  rw [abs_div, abs_mul, abs_of_pos hYR, abs_of_pos hGR]
  apply (div_le_iff₀ hGR).mpr
  calc
    _ ≤ (Y:ℝ)*(R:ℝ) := mul_le_mul_of_nonneg_left hR hYR.le
    _ = (R:ℝ)*(Y:ℝ) := mul_comm _ _
    _ ≤ 2*(G:ℝ)*(Q:ℝ) := hwidth
    _ = _ := by ring

end BPSW.ArcModulus
end

/- Adapted from BPSW.ArcTarget in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.ArcTarget

open BPSW.ArcBox BPSW.ArcData BPSW.ArcError BPSW.ArcNodes BPSW.ArcSpectrum
open BPSW.ArcNode BPSW.ArcGrid BPSW.ArcSums

set_option maxHeartbeats 850000 in
noncomputable def power (G : ℕ) [NeZero G] (Y L P m : ℕ) (A S T : Finset ℕ)
    (D B : ℕ → ℝ) (z : ℕ × ℕ) (r : ℤ) : ℝ :=
  if h : z.1 = 0 then 0 else
    letI : NeZero z.1 := ⟨h⟩
    ∑ k ∈ freq m, ‖signal P (box A S T) (coeff G z.1 z.2 r D B) (logPt Y L) k‖ ^ 2

set_option maxHeartbeats 850000 in
def Goal (G : ℕ) [NeZero G] (b Y L P m : ℕ) (A S T : Finset ℕ) (D B : ℕ → ℝ) : Prop :=
  (∑ z ∈ centers (b^64), ∑ r ∈ offsets (width G (b^64) Y),
    power G Y L P m A S T D B z r) ≤ (G:ℝ)*P*(L:ℝ)^2*Y/(112*(b:ℝ)^10)

set_option maxHeartbeats 850000 in
theorem bound {G b X Y L P m : ℕ} [NeZero G]
    {A S T : Finset ℕ} {D B : ℕ → ℝ}
    (d : Cell b X Y L A S T D B) (hb : 32 ≤ b) (hbig : 8*b^288 ≤ X)
    (hP : P = 100*(b+1)) (hm : m = P*X*b^288)
    (hlx : L ≤ X) (hyx : Y ≤ X) (hy : 40960*b^214 ≤ Y)
    (hfac : (b^64).factorial ∣ G) (hcut : 4*(b^64)^2*b^64 < Y) (hg : Y ≤ G)
    (hs : Goal G b Y L P m A S T D B) :
    ‖total (major (b^64) (b^64) Y G) Y (A ×ˢ A) S T D B‖ ≤ (L:ℝ)*Y/(b:ℝ)^10 / 8 := by
  let M := 4*m
  have hp : 18 ≤ (P:ℝ) := by exact_mod_cast (show 18 ≤ P by omega)
  have hP' : 0 < P := by omega
  have hb' : 0 < b := d.hb
  have hx : 0 < X := d.hl.trans_le hlx
  have hm' : 0 < m := by rw [hm]; positivity
  have hM : 0 < M := by unfold M; positivity
  letI : NeZero M := ⟨hM.ne'⟩
  have hpm : (P:ℝ)*L ≤ M := by
    have hu := (Nat.mul_le_mul_left P hlx).trans (Nat.le_mul_of_pos_right _ (show 0 < b^288 by positivity))
    exact_mod_cast (show P*L ≤ M by omega)
  obtain ⟨_,hlog,hmu⟩ := ArcParameters.bound hb d.hx hbig hP hm (rfl : M = 4*m)
    d.hl hlx d.hY hyx
  have hn : 0 ≤ mu P M := by
    have := Real.log_nonneg (show (1:ℝ) ≤ M by exact_mod_cast hM)
    unfold mu
    positivity
  rw [ArcBox.rational hfac hcut]
  let F (z : ℕ × ℕ) (r : ℤ) := node Y (box A S T) D B (ArcLift.addr G (z,r))
  have hg' := NeZero.pos G
  have hl' := d.hl
  have hy' := d.hY
  refine ArcTotal.budget F (power G Y L P m A S T D B) (Nat.cast_pos.mpr hg')
    (Nat.cast_pos.mpr hb') (Nat.cast_pos.mpr d.hl) (Nat.cast_pos.mpr d.hY) (Nat.cast_pos.mpr hP')
    (ArcTotal.card hg' d.hb hg hfac hcut) ?_ hs
  rintro ⟨q,c⟩ hqc r hr
  obtain ⟨hq0,hq⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hqc).1).1
  change 1 ≤ q at hq0
  letI : NeZero q := ⟨by omega⟩
  have hdiv : q ∣ G := (Nat.dvd_factorial hq0 hq).trans hfac
  have ht := ArcModulus.offset d.hY hr
  rw [Nat.cast_pow] at ht
  simp only [power,NeZero.ne q,↓reduceDIte]
  exact (ArcSmoothed.bound c r d hm' (rfl : M = 4*m) hp hpm hdiv).trans
    (add_le_add (ArcBudget.bound hb hy hn hmu hlog ht) le_rfl)

end BPSW.ArcTarget
end

/- Adapted from BPSW.ArcCell in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.ArcCell

open BPSW.ArcSums BPSW.PairOverlap BPSW.ArcNodes

set_option maxHeartbeats 850000 in
def request (b N Y : ℕ) (A S T : Finset ℕ) (D B : ℕ → ℝ) : Prop :=
  ∃ G : ℕ, ∃ _ : NeZero G, 2*Y < G ∧ ∃ U : Finset (ZMod G),
    (U.card:ℝ)/G ≤ 5*(b:ℝ)^192/Y ∧
    ‖total U Y (A ×ˢ A) S T D B‖ ≤ (N:ℝ)*Y/(b:ℝ)^10 / 8 ∧
    ‖total (Finset.univ \ U) Y (good A) S T D B‖ ≤ (N:ℝ)*Y/(b:ℝ)^10 / 4

variable {G Y H V k N b : ℕ} {S T A : Finset ℕ} {D B : ℕ → ℝ}

set_option maxHeartbeats 850000 in
theorem standard [NeZero G] (hb : 1 ≤ b) (hY : 0 < Y) (hG : 2*Y < G)
    (h : let U := major (b^64) (b^64) Y G
         ‖total U Y (A ×ˢ A) S T D B‖ ≤ (N:ℝ)*Y/(b:ℝ)^10 / 8 ∧
         ‖total (Finset.univ \ U) Y (good A) S T D B‖ ≤ (N:ℝ)*Y/(b:ℝ)^10 / 4) :
    request b N Y A S T D B := by
  refine ⟨G,inferInstance,hG,major (b^64) (b^64) Y G,?_,h⟩
  have hp := Nat.one_le_pow 64 b hb
  refine (ArcNodes.bound hY hp hp (by omega : Y ≤ G)).trans_eq ?_
  push_cast
  ring

set_option maxHeartbeats 850000 in
theorem bound (hb : 32 ≤ b) (hN : 2*N = 2^b) (hY : 0 < Y) (hk : 2 ≤ k)
    (ha : ∀ a ∈ A, Y ≤ a ∧ a < 2*Y ∧ ∀ p : ℕ, p.Prime → p ∣ a → b^224 < p)
    (hs : S ⊆ Finset.Icc 1 (2*H)) (ht : T ⊆ Finset.Icc 1 (2*V))
    (hv : H*V ≤ N) (hx : 2^(2*k)*H ≤ V ∨ 2^(2*k)*V ≤ H)
    (hd : ∀ u ∈ S, ∀ v ∈ T, |D u * B v| ≤ (b:ℝ)^4)
    (hu : ∀ u ∈ S, ∀ v ∈ T, 1 < u*v ∧ u*v ≤ 2*N)
    (he : request b N Y A S T D B) :
    PairEnergy.main A S T D B ≤ (N:ℝ)*Y/(b:ℝ)^10 / 2 := by
  obtain ⟨G,hG,hg,U,hc,h1,h2⟩ := he
  exact ArcEstimate.bound U hb hN hY hk hg ha hs ht hv hx hd hu hc h1 h2

end BPSW.ArcCell
end

/- Adapted from BPSW.ArcTask in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.ArcTask

open BPSW.ArcData BPSW.ArcSums BPSW.ArcNodes BPSW.PairOverlap

set_option maxHeartbeats 850000 in
def modulus (b : ℕ) := 2*2^b*(b^64).factorial
set_option maxHeartbeats 850000 in
def period (b : ℕ) := 100*(b+1)
set_option maxHeartbeats 850000 in
def degree (b : ℕ) := period b * 2^b * b^288

set_option maxHeartbeats 850000 in
instance (b : ℕ) : NeZero (modulus b) :=
  ⟨by unfold modulus; have := Nat.factorial_pos (b^64); positivity⟩

set_option maxHeartbeats 850000 in
def minor (b N Y : ℕ) (A S T : Finset ℕ) (D B : ℕ → ℝ) : Prop :=
  ‖total (Finset.univ \ major (b^64) (b^64) Y (modulus b)) Y (good A) S T D B‖ ≤
    (N:ℝ)*Y/(b:ℝ)^10 / 4

set_option maxHeartbeats 850000 in
def request (b N Y L : ℕ) (A S T : Finset ℕ) (D B : ℕ → ℝ) : Prop :=
  ArcTarget.Goal (modulus b) b Y L (period b) (degree b) A S T D B ∧
  minor b N Y A S T D B

set_option maxHeartbeats 850000 in
theorem reduce {b N y L : ℕ} {A S T : Finset ℕ} {D B : ℕ → ℝ}
    (d : Cell b (2*N) (2^y) L A S T D B) (hb : 32 ≤ b) (hy : y < b)
    (hbig : 8*b^288 ≤ 2^b) (hL : L ≤ N)
    (hA : ∃ a ∈ A, 1 < a ∧ ∀ p : ℕ, p.Prime → p ∣ a → b^224 < p)
    (hs : request b N (2^y) L A S T D B) :
    ArcCell.request b N (2^y) A S T D B := by
  obtain ⟨a,ha,hl,hr⟩ := hA
  obtain ⟨hfac,hG,hY,hcut,_⟩ := ArcModulus.bounds hb hy (rfl : 2^b = 2^b)
    (rfl : 2^y = 2^y) (rfl : b^64 = b^64) (rfl : modulus b = 2*2^b*(b^64).factorial)
    ⟨a,Finset.mem_Ico.mpr (d.ha a ha),hl,hr⟩
  have hx := d.hx
  have he : 2^y ≤ 2*N := hx.symm ▸ Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hy.le
  refine ArcCell.standard d.hb d.hY hG ⟨?_,hs.2⟩
  have hm : degree b = period b*(2*N)*b^288 := by unfold degree; rw [hx]
  refine (ArcTarget.bound d hb (by rw [hx]; exact hbig) rfl hm (by omega) he
    hY hfac hcut (by omega) hs.1).trans ?_
  gcongr

end BPSW.ArcTask
end

/- Adapted from BPSW.MinorCell in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorCell

open BPSW.ArcSplit BPSW.ArcSums BPSW.PairTags BPSW.BandFamily
variable {G : ℕ} [NeZero G]

set_option maxHeartbeats 850000 in
def Rough (W : ℕ) (u : ℕ) : Prop :=
  ∀ d : ℕ, (∀ q : ℕ, q.Prime → q ∣ d → q ≤ W) → u.Coprime d

set_option maxHeartbeats 850000 in
structure Box (b N k v y L V : ℕ) (S T : Finset ℕ) (D B : ℕ → ℝ) : Prop where
  hx : 2*N = 2^b
  vlow : v^4 ≤ b
  vhigh : b < (v+1)^4
  ylow : b ≤ y^10
  yhigh : y+3 ≤ v
  vk : v ≤ k
  long : 2^(2*k)*V ≤ L
  short : 2^k ≤ V
  low : N ≤ 2*(L*V)
  high : L*V ≤ N
  left : S ⊆ Finset.Ioc L (2*L)
  right : T ⊆ Finset.Ioc V (2*V)
  inside : ∀ u ∈ S, ∀ n ∈ T, N < u*n ∧ u*n ≤ 2*N
  size : ∀ u ∈ S, ∀ n ∈ T, |D u * B n| ≤ (b:ℝ)^4
  roughL : ∀ u ∈ S, D u ≠ 0 → Rough (2^v) u
  roughR : ∀ n ∈ T, B n ≠ 0 → Rough (2^v) n

set_option maxHeartbeats 850000 in
def Test (J b k : ℕ) : Prop :=
  ∀ I P, Family J b I P → ∀ y, (tags I P y).Nonempty →
  ∀ N v L V S T D B, Box b N k v y L V S T D B →
    ArcTask.minor b N (2^y) (tags I P y) S T D B

set_option maxHeartbeats 850000 in
theorem swap_value (U : Finset (ZMod G)) (Y : ℕ) (S T : Finset ℕ)
    (D B : ℕ → ℝ) (a b : ℕ) :
    value U Y S T D B a b = value U Y T S B D a b := by
  unfold value
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun v _ => ?_
  rw [mul_comm u n,mul_comm v m,mul_comm (D u),mul_comm (D v)]

set_option maxHeartbeats 850000 in
theorem swap_total (U : Finset (ZMod G)) (Y : ℕ) (E : Finset (ℕ × ℕ))
    (S T : Finset ℕ) (D B : ℕ → ℝ) :
    total U Y E S T D B = total U Y E T S B D :=
  Finset.sum_congr rfl fun _ _ => swap_value _ _ _ _ _ _ _ _

set_option maxHeartbeats 850000 in
theorem orient {J b k N v y H V : ℕ} {I S T : Finset ℕ} {P : ℕ → Finset ℕ}
    {D B : ℕ → ℝ} (h : Test J b k) (hf : Family J b I P) (ha : (tags I P y).Nonempty)
    (hx : 2*N = 2^b) (hvl : v^4 ≤ b) (hvu : b < (v+1)^4)
    (hyl : b ≤ y^10) (hyu : y+3 ≤ v) (hvk : v ≤ k)
    (hh : 2^k ≤ H) (hv : 2^k ≤ V) (hs : 2^(2*k)*H ≤ V ∨ 2^(2*k)*V ≤ H)
    (hl : N ≤ 2*H*V) (hu : H*V ≤ N)
    (hS : S ⊆ Finset.Ioc H (2*H)) (hT : T ⊆ Finset.Ioc V (2*V))
    (hi : ∀ u ∈ S, ∀ n ∈ T, N < u*n ∧ u*n ≤ 2*N)
    (hd : ∀ u ∈ S, ∀ n ∈ T, |D u * B n| ≤ (b:ℝ)^4)
    (hd' : ∀ u ∈ S, D u ≠ 0 → Rough (2^v) u)
    (hb' : ∀ n ∈ T, B n ≠ 0 → Rough (2^v) n) :
    ArcTask.minor b N (2^y) (tags I P y) S T D B := by
  rw [mul_assoc] at hl
  rcases hs with hs | hs
  · unfold ArcTask.minor
    rw [swap_total]
    refine h I P hf y ha N v V H T S B D
      ⟨hx,hvl,hvu,hyl,hyu,hvk,hs,hh,by rwa [mul_comm V],by rwa [mul_comm V],
       hT,hS,?_,?_,hb',hd'⟩
    · intro n hn u hu'
      rw [mul_comm n]
      exact hi u hu' n hn
    · intro n hn u hu'
      rw [mul_comm (B n)]
      exact hd u hu' n hn
  exact h I P hf y ha N v H V S T D B
    ⟨hx,hvl,hvu,hyl,hyu,hvk,hs,hv,hl,hu,hS,hT,hi,hd,hd',hb'⟩

end BPSW.MinorCell
end

/- Adapted from BPSW.MinorDet in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorDet

open BPSW.MinorCell BPSW.ArcGate
variable {a b u v r s W : ℕ}

set_option maxHeartbeats 850000 in
theorem small (hu : Rough W u) (ha : 0 < a) (ha' : a ≤ W) : u.Coprime a :=
  hu a (fun _ _ hd => (Nat.le_of_dvd ha hd).trans ha')

set_option maxHeartbeats 850000 in
theorem nonzero (ha : 1 < a) (ha' : a ≤ W) (hc : a.Coprime b)
    (hu : Rough W u) (hv : Rough W v) (r s : ℕ) : t a b (u*v) (r*s) ≠ 0 := by
  intro he
  have h : b * (u*v) = a * (r*s) := by
    unfold t at he
    exact_mod_cast sub_eq_zero.mp he
  have hh := hc.dvd_of_dvd_mul_left (show a ∣ b*(u*v) by rw [h]; exact dvd_mul_right _ _)
  have hg := Nat.coprime_mul_iff_left.mpr
    ⟨small hu (by omega : 0 < a) ha',small hv (by omega : 0 < a) ha'⟩
  have h1 : (u*v).gcd a = 1 := hg
  rw [Nat.gcd_eq_right hh] at h1
  omega

set_option maxHeartbeats 850000 in
theorem coprime (hv : Rough W v) (ht : t a b (u*v) (r*s) ≠ 0)
    (ht' : |t a b (u*v) (r*s)| ≤ (W:ℤ)) : v.Coprime s := by
  let z := t a b (u*v) (r*s)
  have hz : z.natAbs ≤ W := by
    apply Int.ofNat_le.mp
    rw [Int.natCast_natAbs]
    exact ht'
  have h := small hv (Int.natAbs_pos.mpr ht) hz
  have hd : v.gcd s ∣ z.natAbs := by
    apply Int.natCast_dvd.mp
    unfold z t
    apply dvd_sub
    · exact dvd_mul_of_dvd_right (by exact_mod_cast
        (dvd_mul_of_dvd_right (Nat.gcd_dvd_left v s) u)) _
    · exact dvd_mul_of_dvd_right (by exact_mod_cast
        (dvd_mul_of_dvd_right (Nat.gcd_dvd_right v s) r)) _
  have h1 := Nat.dvd_gcd (Nat.gcd_dvd_left v s) hd
  rw [show v.gcd z.natAbs = 1 from h] at h1
  exact Nat.eq_one_of_dvd_one h1

set_option maxHeartbeats 850000 in
theorem cancel {u' r' : ℕ} (hc : (a*s).Coprime (b*v))
    (he : t a b (u*v) (r*s) = t a b (u'*v) (r'*s)) :
    u ≡ u' [MOD a*s] := by
  refine Nat.ModEq.cancel_left_of_coprime hc ?_
  apply Nat.modEq_iff_dvd.mpr
  use (r':ℤ) - r
  unfold t at he
  push_cast at he ⊢
  linear_combination -he

set_option maxHeartbeats 850000 in
theorem recover {L u' r' : ℕ} (ha : 0 < a) (hs : 0 < s)
    (hu : L < u) (hu' : L < u') (hc : (a*s).Coprime (b*v))
    (he : t a b (u*v) (r*s) = t a b (u'*v) (r'*s))
    (hd : (u-(L+1))/(a*s) = (u'-(L+1))/(a*s)) : u = u' ∧ r = r' := by
  have h := cancel hc he
  have hm : u-(L+1) ≡ u'-(L+1) [MOD a*s] := by
    rw [Nat.modEq_iff_dvd,Nat.cast_sub hu,Nat.cast_sub hu']
    ring_nf
    have hh := Nat.modEq_iff_dvd.mp h
    ring_nf at hh
    exact hh
  have heq : u-(L+1) = u'-(L+1) := by
    have ht := Nat.mod_add_div (u-(L+1)) (a*s)
    rw [hd,show (u-(L+1)) % (a*s) = (u'-(L+1)) % (a*s) from hm,Nat.mod_add_div] at ht
    exact ht.symm
  have h0 : u = u' := by omega
  subst u'
  unfold t at he
  have hr : a*(r*s) = a*(r'*s) := by exact_mod_cast sub_right_inj.mp he
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right hs (Nat.eq_of_mul_eq_mul_left ha hr)⟩

end BPSW.MinorDet
end

/- Adapted from BPSW.MinorCount in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorCount

open BPSW.MinorCell BPSW.ArcGate BPSW.MinorDet

set_option maxHeartbeats 850000 in
abbrev Point := ℕ × ℕ
set_option maxHeartbeats 850000 in
abbrev Pair := Point × Point

set_option maxHeartbeats 850000 in
def det (a b : ℕ) (p : Pair) : ℤ := t a b (p.1.1*p.1.2) (p.2.1*p.2.2)

set_option maxHeartbeats 850000 in
noncomputable def wt (D B : ℕ → ℝ) (p : Pair) :=
  (D p.1.1 * B p.1.2)*(D p.2.1 * B p.2.2)

set_option maxHeartbeats 850000 in
noncomputable def layer (a b : ℕ) (S T : Finset ℕ) (D B : ℕ → ℝ) (z : ℤ) :=
  ((S ×ˢ T) ×ˢ (S ×ˢ T)).filter fun p => wt D B p ≠ 0 ∧ det a b p = z

variable {b N k v y L V a c : ℕ} {S T : Finset ℕ} {D B : ℕ → ℝ} {z : ℤ}

set_option maxHeartbeats 850000 in
theorem limits (h : Box b N k v y L V S T D B) :
    8*2^y ≤ (2:ℕ)^v ∧ 2^v ≤ V ∧ 2^y*V ≤ L ∧ 0 < V := by
  have he : 8*2^y ≤ (2:ℕ)^v := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h.yhigh)
    rw [pow_add,mul_comm]
    exact le_rfl
  have hh : 2^y ≤ (2:ℕ)^(2*k) :=
    Nat.pow_le_pow_right (by decide) (by have := h.yhigh; have := h.vk; omega)
  exact ⟨he,(Nat.pow_le_pow_right (by decide) h.vk).trans h.short,
    (Nat.mul_le_mul_right V hh).trans h.long,(by positivity : 0 < (2:ℕ)^k).trans_le h.short⟩

set_option maxHeartbeats 850000 in
theorem reversible (h : Box b N k v y L V S T D B)
    (ha : 1 < a) (ha' : a < 2*2^y) (hc : 0 < c) (hc' : c < 2*2^y)
    (hac : a.Coprime c) (hz : |z| ≤ (↑(2^y:ℕ):ℤ)) {p : Pair}
    (hp : p ∈ layer a c S T D B z) :
    z ≠ 0 ∧ (a*p.2.2).Coprime (c*p.1.2) := by
  obtain ⟨hp0,hw,he⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp1,hp2⟩ := Finset.mem_product.mp hp0
  obtain ⟨hu,hn⟩ := Finset.mem_product.mp hp1
  obtain ⟨_,hs⟩ := Finset.mem_product.mp hp2
  simp only [wt,mul_ne_zero_iff] at hw
  have hu' := h.roughL _ hu hw.1.1
  have hn' := h.roughR _ hn hw.1.2
  have hs' := h.roughR _ hs hw.2.2
  have hh := (limits h).1
  have h0 := nonzero ha (by omega : a ≤ 2^v) hac hu' hn' p.2.1 p.2.2
  have ht : |t a c (p.1.1*p.1.2) (p.2.1*p.2.2)| ≤ (↑(2^v:ℕ):ℤ) := by
    unfold det at he
    rw [he]
    exact hz.trans (Int.ofNat_le.mpr (by omega))
  refine ⟨he ▸ (show det a c p ≠ 0 from h0),?_⟩
  rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right]
  exact ⟨⟨hac,(small hn' (by omega : 0 < a) (by omega)).symm⟩,
    small hs' hc (by omega),(coprime hn' h0 ht).symm⟩

set_option maxHeartbeats 850000 in
theorem count (h : Box b N k v y L V S T D B)
    (ha : 1 < a) (ha' : a < 2*2^y) (ha0 : 2^y ≤ a) (hc : 0 < c) (hc' : c < 2*2^y)
    (hac : a.Coprime c) (hz : |z| ≤ (↑(2^y:ℕ):ℤ)) :
    (layer a c S T D B z).card * 2^y ≤ 2*(L*V) := by
  let Y := (2:ℕ)^y
  let E := layer a c S T D B z
  let M := L/(Y*V)+1
  let f := fun p : Pair => (p.1.2,p.2.2,(p.1.1-(L+1))/(a*p.2.2))
  have ranges {p : Pair} (hp : p ∈ E) :
      p.1.1 ∈ Finset.Ioc L (2*L) ∧ p.1.2 ∈ Finset.Ioc V (2*V) ∧
      p.2.2 ∈ Finset.Ioc V (2*V) ∧ det a c p = z := by
    obtain ⟨hp0,_,he⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1,hp2⟩ := Finset.mem_product.mp hp0
    exact ⟨h.left (Finset.mem_product.mp hp1).1,h.right (Finset.mem_product.mp hp1).2,
      h.right (Finset.mem_product.mp hp2).2,he⟩
  obtain ⟨_,_,hL,hv⟩ := limits h
  have hY : 0 < Y := by unfold Y; positivity
  have hcap : E.card ≤ V * (V*M) := by
    let T' := Finset.Ioc V (2*V)
    have ht : T'.card = V := by unfold T'; rw [Nat.card_Ioc]; omega
    rw [← ht,← Finset.card_range M,← Finset.card_product,← Finset.card_product]
    apply Finset.card_le_card_of_injOn f
    · intro p hp
      obtain ⟨h0,h1,h2,_⟩ := ranges hp
      refine Finset.mem_product.mpr ⟨h1,Finset.mem_product.mpr ⟨h2,Finset.mem_range.mpr ?_⟩⟩
      have he := (Finset.mem_Ioc.mp h0).2
      have hf : Y*V ≤ a*p.2.2 := Nat.mul_le_mul ha0 (Finset.mem_Ioc.mp h2).1.le
      exact Nat.lt_succ_of_le ((Nat.div_le_div_right (by omega : p.1.1-(L+1) ≤ L)).trans
        (Nat.div_le_div_left hf (by positivity)))
    rintro ⟨⟨u,n⟩,r,s⟩ hp ⟨⟨u',n'⟩,r',s'⟩ hq hf
    simp only [f,Prod.mk.injEq] at hf
    obtain ⟨rfl,rfl,hd⟩ := hf
    obtain ⟨h0,_,h2,he⟩ := ranges hp
    obtain ⟨h0',_,_,he'⟩ := ranges hq
    have hs : V < s := (Finset.mem_Ioc.mp h2).1
    obtain ⟨rfl,rfl⟩ := recover (by omega : 0 < a) (hv.trans hs)
      (Finset.mem_Ioc.mp h0).1 (Finset.mem_Ioc.mp h0').1
      (reversible h ha ha' hc hc' hac hz hp).2 (r:=r) (r':=r') (he.trans he'.symm) hd
    rfl
  have hm : M*(Y*V) ≤ 2*L := by
    unfold M
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self L (Y*V)
    change Y*V ≤ L at hL
    omega
  calc
    _ ≤ V*(V*M)*Y := Nat.mul_le_mul_right _ hcap
    _ = V*(M*(Y*V)) := by ring
    _ ≤ V*(2*L) := Nat.mul_le_mul_left _ hm
    _ = _ := by ring

end BPSW.MinorCount
end

/- Adapted from BPSW.MinorProbeCount in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorProbeCount

open BPSW.MinorCount BPSW.MinorCell BPSW.MinorProbe
variable {b N k v y L V a c j A Q : ℕ} {S T : Finset ℕ} {D B : ℕ → ℝ} {z : ℤ}

set_option maxHeartbeats 850000 in
private theorem values (R : ℕ) :
    ((Finset.Icc (-(R:ℤ)) R).erase 0).card = 2*R := by
  rw [Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega,by omega⟩),Int.card_Icc]
  omega

set_option maxHeartbeats 850000 in
theorem card (h : Box b N k v y L V S T D B)
    (ha : 1 < a) (ha' : a < 2*2^y) (ha0 : 2^y ≤ a) (hc : 0 < c) (hc' : c < 2*2^y)
    (hac : a.Coprime c) (hz : |z| ≤ (↑(2^y:ℕ):ℤ)) (hj : 0 < j) (hj' : j ≤ 2^v)
    (hQ : 0 < Q) (Δ : ℕ) :
    ((layer a c S T D B z).filter
      (fun p => Bad j A Q (Δ*c*p.1.1) p.2.2)).card * (2^y*Q) ≤ 8*L*V*A := by
  let Y := (2:ℕ)^y
  let E := (layer a c S T D B z).filter (fun p => Bad j A Q (Δ*c*p.1.1) p.2.2)
  let M := L/(Y*V)+1
  let R := 2*V*A/Q
  let H := (Finset.Icc (-(R:ℤ)) R).erase 0
  let U := Finset.Ioc V (2*V)
  obtain ⟨_,_,hL,hv⟩ := limits h
  have data (p : Pair) (hp : p ∈ E) :
      p.1.1 ∈ Finset.Ioc L (2*L) ∧ p.1.2 ∈ U ∧ p.2.2 ∈ U ∧
      (a*p.2.2).Coprime (c*p.1.2) ∧ p.2.2.Coprime j ∧
      ∃ w ∈ H, (Δ:ℤ)*z*w ≡ (↑(j*p.1.2:ℕ):ℤ) [ZMOD (p.2.2:ℤ)] := by
    obtain ⟨hl,w,hw,hq,hw'⟩ := Finset.mem_filter.mp hp
    obtain ⟨h0,hw0,he⟩ := Finset.mem_filter.mp hl
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp h0
    have hu := (Finset.mem_product.mp h1).1
    have hn := (Finset.mem_product.mp h1).2
    have hs := (Finset.mem_product.mp h2).2
    have hR : w.natAbs ≤ R := by
      rw [show R = 2*V*A/Q from rfl,Nat.le_div_iff_mul_le hQ,mul_comm _ Q]
      exact hq.trans ((Nat.mul_le_mul_left A (Finset.mem_Ioc.mp (h.right hs)).2).trans_eq
        (mul_comm _ _))
    have hwH : w ∈ H := by
      refine Finset.mem_erase.mpr ⟨hw,Finset.mem_Icc.mpr (abs_le.mp ?_)⟩
      simpa only [Int.natCast_natAbs] using Int.ofNat_le.mpr hR
    simp only [wt,mul_ne_zero_iff] at hw0
    exact ⟨h.left hu,h.right hn,h.right hs,(reversible h ha ha' hc hc' hac hz hl).2,
      MinorDet.small (h.roughR _ hs hw0.2.2) hj hj',w,hwH,transfer he hw'⟩
  choose! w hw using fun p hp => (data p hp).2.2.2.2.2
  let f (p : Pair) := (p.2.2,w p,(p.1.1-(L+1))/(a*p.2.2))
  have hcap : E.card ≤ V * (2*R*M) := by
    have ht : U.card = V := by unfold U; rw [Nat.card_Ioc]; omega
    rw [← ht,← values R,← Finset.card_range M,← Finset.card_product,← Finset.card_product]
    apply Finset.card_le_card_of_injOn f
    · intro p hp
      obtain ⟨hu,_,hs,_⟩ := data p hp
      refine Finset.mem_product.mpr ⟨hs,Finset.mem_product.mpr
        ⟨(hw p hp).1,Finset.mem_range.mpr ?_⟩⟩
      have he := (Finset.mem_Ioc.mp hu).2
      have hf : Y*V ≤ a*p.2.2 := Nat.mul_le_mul ha0 (Finset.mem_Ioc.mp hs).1.le
      exact Nat.lt_succ_of_le ((Nat.div_le_div_right (by omega : p.1.1-(L+1) ≤ L)).trans
        (Nat.div_le_div_left hf (by unfold Y; positivity)))
    rintro ⟨⟨u,n⟩,r,s⟩ hp ⟨⟨u',n'⟩,r',s'⟩ hq hf
    simp only [f,Prod.mk.injEq] at hf
    obtain ⟨rfl,he,hd⟩ := hf
    obtain ⟨hu,hn,hs,hco,hj0,_⟩ := data _ hp
    obtain ⟨hu',hn',_⟩ := data _ hq
    have hs0 : V < s := (Finset.mem_Ioc.mp hs).1
    have h1 := (hw _ hp).2
    rw [he] at h1
    have hnn : n = n' := MinorProbe.unique hj0 hs0
      (Finset.mem_Ioc.mp hn) (Finset.mem_Ioc.mp hn') (h1.symm.trans (hw _ hq).2)
    subst n'
    have hdet := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2
    have hdet' := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.2
    obtain ⟨rfl,rfl⟩ := MinorDet.recover (by omega : 0 < a) (hv.trans hs0)
      (Finset.mem_Ioc.mp hu).1 (Finset.mem_Ioc.mp hu').1 hco
      (r:=r) (r':=r') (hdet.trans hdet'.symm) hd
    rfl
  have hm : M*(Y*V) ≤ 2*L := by
    unfold M
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self L (Y*V)
    change Y*V ≤ L at hL
    omega
  calc
    _ ≤ V*(2*R*M)*(Y*Q) := Nat.mul_le_mul_right _ hcap
    _ = 2*(R*Q)*(M*(Y*V)) := by ring
    _ ≤ 2*(2*V*A)*(2*L) := Nat.mul_le_mul (Nat.mul_le_mul_left _
      (Nat.div_mul_le_self _ _)) hm
    _ = _ := by ring

end BPSW.MinorProbeCount
end

/- Adapted from BPSW.MinorKernel in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorKernel

open BPSW.ArcOrtho BPSW.ArcNodes BPSW.ArcTask BPSW.MinorCell
open scoped ComplexConjugate
variable {b Y a c : ℕ}

set_option maxHeartbeats 850000 in
set_option maxRecDepth 20000 in
noncomputable def U (b Y : ℕ) := major (b^64) (b^64) Y (modulus b)

set_option maxHeartbeats 850000 in
set_option maxRecDepth 20000 in
noncomputable def κ (b Y : ℕ) (z : ℤ) :=
  kernel (Finset.univ \ U b Y) (z:ZMod (ArcTask.modulus b))

set_option maxHeartbeats 850000 in
set_option maxRecDepth 20000 in
noncomputable def window (Y : ℕ) := Finset.Icc (-(Y:ℤ)) (Y:ℤ)

set_option maxHeartbeats 850000 in
set_option maxRecDepth 20000 in
theorem norm_le (b Y : ℕ) (z : ℤ) : ‖κ b Y z‖ ≤ 1 := by
  refine (norm_bound _ _).trans ?_
  have h := Finset.card_le_univ (Finset.univ \ U b Y)
  rw [ZMod.card] at h
  exact div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)

set_option maxHeartbeats 850000 in
set_option maxRecDepth 20000 in
theorem adjoint (b Y : ℕ) (z : ℤ) : κ b Y (-z) = conj (κ b Y z) := by
  simp only [κ,kernel,Int.cast_neg,mul_neg,AddChar.map_neg_eq_inv,AddChar.inv_apply_eq_conj,
    map_div₀,map_sum,map_natCast]

set_option maxHeartbeats 850000 in
set_option maxRecDepth 20000 in
theorem bound (hb : 1 ≤ b) (hy : 0 < Y) (hG : 2*Y < ArcTask.modulus b)
    (ha : Y ≤ a ∧ a < 2*Y) (hc : Y ≤ c ∧ c < 2*Y)
    {z : ℤ} (hz : z ∈ window Y) :
    ‖κ b Y (z-c+a)‖ ≤ (if z = (c:ℤ)-a then (1:ℝ) else 0) + 5*(b:ℝ)^192/Y := by
  let G := ArcTask.modulus b
  let p := ((↑(z-c+a:ℤ)):ZMod (ArcTask.modulus b))
  have he : p = 0 ↔ z = (c:ℤ)-a := by
    constructor
    · intro he'
      have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he'
      have hlt : |z-(c:ℤ)+a| < (G:ℤ) := by
        obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hz
        unfold G
        rw [abs_lt]
        omega
      by_contra ht
      have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr
        (show z-c+a ≠ (0:ℤ) by omega)) (Int.natCast_dvd.mp hd)
      exact hlt.not_ge (by simpa only [Int.natCast_natAbs] using Int.ofNat_le.mpr hh)
    intro he'
    unfold p
    rw [show z-c+a = (0:ℤ) by omega,Int.cast_zero]
  have hh : κ b Y (z-c+a) = kernel Finset.univ p - kernel (U b Y) p := by
    rw [full,← ArcOrtho.split (U b Y) p,add_sub_cancel_left]
    rfl
  rw [hh]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_bound _ _).trans ?_))
  · simp only [full,he]
    split <;> simp
  have hp : 1 ≤ b^64 := one_le_pow₀ hb
  refine (ArcNodes.bound hy hp hp (by omega : Y ≤ ArcTask.modulus b)).trans_eq ?_
  push_cast
  ring

set_option maxHeartbeats 850000 in
set_option maxRecDepth 20000 in
theorem sum_bound (hb : 1 ≤ b) (hy : 0 < Y) (hG : 2*Y < ArcTask.modulus b)
    (ha : Y ≤ a ∧ a < 2*Y) (hc : Y ≤ c ∧ c < 2*Y) :
    (∑ z ∈ window Y, ‖κ b Y (z-c+a)‖) ≤ 16*(b:ℝ)^192 := by
  refine (Finset.sum_le_sum (fun _ hz => bound hb hy hG ha hc hz)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_const,nsmul_eq_mul]
  have h1 : (1:ℝ) ≤ Y := by exact_mod_cast hy
  have h2 : (1:ℝ) ≤ (b:ℝ)^192 := one_le_pow₀ (by exact_mod_cast hb)
  have he : (window Y).card = 2*Y+1 := by rw [window,Int.card_Icc]; omega
  have hu : ((window Y).card:ℝ) * (5*(b:ℝ)^192/Y) ≤ 15*(b:ℝ)^192 := by
    rw [he,← mul_div_assoc,div_le_iff₀ (by positivity)]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (b:ℝ)^192)]
  split <;> linarith

set_option maxHeartbeats 850000 in
set_option maxRecDepth 20000 in
theorem modulus {N k v y L V : ℕ} {S T : Finset ℕ} {D B : ℕ → ℝ}
    (h : Box b N k v y L V S T D B) : 2*2^y < ArcTask.modulus b := by
  obtain ⟨h0,h1,h2,h3⟩ := MinorCount.limits h
  have hl : 0 < L := (Nat.mul_pos (by positivity) h3).trans_le h2
  have hn := (Nat.le_mul_of_pos_left V hl).trans h.high
  unfold ArcTask.modulus
  rw [← h.hx]
  exact lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))

end BPSW.MinorKernel
end

/- Adapted from BPSW.MinorLayer in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorLayer

open BPSW.MinorCount BPSW.MinorKernel BPSW.MinorCell BPSW.ArcSums BPSW.PairOverlap
variable {b Y : ℕ} {S T A : Finset ℕ} {D B : ℕ → ℝ}

set_option maxHeartbeats 850000 in
abbrev Coeff := ℕ → ℕ → ℤ → ℂ

set_option maxHeartbeats 850000 in
noncomputable def raw (S T : Finset ℕ) (D B : ℕ → ℝ) : Coeff := fun a c z =>
  ∑ p ∈ layer a c S T D B z, (wt D B p:ℂ)

set_option maxHeartbeats 850000 in
noncomputable def sum (b Y : ℕ) (A : Finset ℕ) (f : Coeff) :=
  ∑ ac ∈ good A, ∑ z ∈ window Y, κ b Y (z-ac.2+ac.1) * f ac.1 ac.2 z

set_option maxHeartbeats 850000 in
theorem pair_eq (b Y a c : ℕ) (S T : Finset ℕ) (D B : ℕ → ℝ) :
    ArcSplit.value (Finset.univ \ U b Y) Y S T D B a c =
    ∑ z ∈ window Y, κ b Y (z-c+a) * raw S T D B a c z := by
  let E := (S ×ˢ T) ×ˢ (S ×ˢ T)
  let f (p : Pair) := ArcSplit.entry (Finset.univ \ U b Y) Y a c
    (p.1.1*p.1.2) (p.2.1*p.2.2) * (wt D B p:ℂ)
  have he : ArcSplit.value (Finset.univ \ U b Y) Y S T D B a c = ∑ p ∈ E, f p := by
    simp only [ArcSplit.value,f,E,Finset.sum_product,wt]
  rw [he]
  simp only [raw,layer,Finset.sum_filter,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hw : wt D B p = 0
  · simp [f,hw]
  by_cases hz : |det a c p| ≤ (Y:ℤ)
  · rw [Finset.sum_eq_single_of_mem (det a c p) (show det a c p ∈ window Y from Finset.mem_Icc.mpr (abs_le.mp hz))]
    · unfold det at hz
      simp [f,ArcSplit.entry,hz,ArcGate.phase,det,κ,hw]
    intro z _ hne
    simp [hne.symm]
  have hn : det a c p ∉ window Y := fun he => hz (abs_le.mpr (Finset.mem_Icc.mp he))
  have hz' : ¬ |ArcGate.t a c (p.1.1*p.1.2) (p.2.1*p.2.2)| ≤ (Y:ℤ) := hz
  rw [show f p = 0 by simp [f,ArcSplit.entry,hz']]
  symm
  exact Finset.sum_eq_zero fun z hz => by
    have hh : det a c p ≠ z := fun e => hn (e.symm ▸ hz)
    simp [hh]

set_option maxHeartbeats 850000 in
theorem total_eq (b Y : ℕ) (A S T : Finset ℕ) (D B : ℕ → ℝ) :
    total (Finset.univ \ U b Y) Y (good A) S T D B = sum b Y A (raw S T D B) :=
  Finset.sum_congr rfl fun _ _ => pair_eq _ _ _ _ _ _ _ _

set_option maxHeartbeats 850000 in
theorem loss {f g : Coeff} {E : ℝ} (hb : 1 ≤ b) (hy : 0 < Y)
    (hG : 2*Y < ArcTask.modulus b) (ha : ∀ a ∈ A, Y ≤ a ∧ a < 2*Y) (he : 0 ≤ E)
    (h : ∀ ac ∈ good A, ∀ z ∈ window Y, ‖f ac.1 ac.2 z - g ac.1 ac.2 z‖ ≤ E) :
    ‖sum b Y A f - sum b Y A g‖ ≤ (Y:ℝ)^2 * (16*(b:ℝ)^192 * E) := by
  have hc : A.card ≤ Y := by
    have hsub : A ⊆ Finset.Ico Y (2*Y) := fun a hh => Finset.mem_Ico.mpr (ha a hh)
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
  have hc' : (good A).card ≤ Y^2 := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product,sq]
    exact Nat.mul_le_mul hc hc
  unfold sum
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ac ∈ good A, 16*(b:ℝ)^192 * E := by
      refine Finset.sum_le_sum fun ac hac => ?_
      obtain ⟨hl,hr⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hac).1
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
        (sum_bound hb hy hG (ha _ hl) (ha _ hr)) he))
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun z hz => ?_
      rw [← mul_sub,norm_mul]
      exact mul_le_mul_of_nonneg_left (h ac hac z hz) (norm_nonneg _)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc') (by positivity)

end BPSW.MinorLayer
end

