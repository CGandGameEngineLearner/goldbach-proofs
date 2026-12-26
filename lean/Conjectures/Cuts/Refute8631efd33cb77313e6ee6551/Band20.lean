import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band20A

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


/- Upstream section MarkNewton. -/
section
open scoped BigOperators

namespace FiveCycle.MarkNewton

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

end FiveCycle.MarkNewton
end

/- Upstream section MarkCancel. -/
section
open scoped BigOperators

namespace FiveCycle.MarkCancel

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

end FiveCycle.MarkCancel
end

/- Upstream section MarkShift. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MarkShift

open FiveCycle.MarkNewton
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

end FiveCycle.MarkShift
end

/- Upstream section MomentChild. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MomentChild

open FiveCycle.MomentGrid FiveCycle.MomentMass FiveCycle.MarkNewton FiveCycle.MarkShift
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

end FiveCycle.MomentChild
end

/- Upstream section MomentSquare. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MomentSquare

open FiveCycle.MomentGrid FiveCycle.MomentMass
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

end FiveCycle.MomentSquare
end

/- Upstream section MarkCode. -/
section
open scoped BigOperators
open FiveCycle.MarkNewton

namespace FiveCycle.MarkCode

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

end FiveCycle.MarkCode
end

/- Upstream section MarkLift. -/
section
open scoped BigOperators
open FiveCycle.MarkNewton FiveCycle.MarkCode

namespace FiveCycle.MarkLift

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

end FiveCycle.MarkLift
end

/- Upstream section MarkRepeat. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MarkRepeat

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

end FiveCycle.MarkRepeat
end

/- Upstream section MomentFibre. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MomentFibre

open FiveCycle.MomentGrid FiveCycle.MomentMass FiveCycle.MomentChild FiveCycle.MomentSquare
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

end FiveCycle.MomentFibre
end

/- Upstream section MomentClass. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MomentClass

open FiveCycle.MomentGrid FiveCycle.MomentMass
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

end FiveCycle.MomentClass
end

/- Upstream section MomentStep. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MomentStep

open FiveCycle.MomentGrid FiveCycle.MomentMass FiveCycle.MomentSquare FiveCycle.MomentFibre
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

end FiveCycle.MomentStep
end

/- Upstream section MarkBudget. -/
section
namespace FiveCycle.MarkBudget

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

end FiveCycle.MarkBudget
end

/- Upstream section MomentInduction. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MomentInduction

open FiveCycle.MomentGrid FiveCycle.MomentMass FiveCycle.MomentSquare FiveCycle.MomentFibre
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

end FiveCycle.MomentInduction
end

/- Upstream section MomentRound. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MomentRound

open FiveCycle.MomentGrid FiveCycle.DyadPhase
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

end FiveCycle.MomentRound
end

/- Upstream section RareLimit. -/
section
open scoped BigOperators Classical

namespace FiveCycle.RareLimit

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

end FiveCycle.RareLimit
end
