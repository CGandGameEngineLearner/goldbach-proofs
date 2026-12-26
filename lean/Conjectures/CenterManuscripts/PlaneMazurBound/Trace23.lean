import Conjectures.CenterManuscripts.PlaneMazurBound.Data23
import Conjectures.CenterManuscripts.PlaneMazurBound.Encoded

namespace Plane23.Data
open Plane17 Plane17.Bi
noncomputable section

def squareB (x : Bi) := mul x x

def quartic (h d e x y : Bi) :=
  let p := mul h d
  let q := mul h e
  let a := add x (neg (mul (Bi.num 22) p))
  let b := add y (mul (Bi.num 32) q)
  let c := add (mul (mul (squareB d) b) (add b (neg (mul (Bi.num 69) q))))
    (mul (mul (mul (mul (Bi.num 5) d) e) a) b)
  let l := add c (neg (mul (mul (squareB e) a)
    (add (mul (Bi.num 4) a) (mul (Bi.num 506) p))))
  let r := add (add (squareB a) (mul (mul (Bi.num 57) p) a))
    (mul (Bi.num 1081) (squareB p))
  add (mul (mul (mul h (squareB d)) b) l)
    (neg (mul (mul (mul (squareB e) e) (squareB a)) r))

def lhs23 := quartic hh dd ee nx ny

/- To certify divisibility by the recurrence relation we evaluate both
polynomials at two powers of two. The quotient has a rectangular block
of signed digits. Adding a fixed offset to each digit makes it nonnegative.
The two masks and the coefficient bounds in certifyDiv allow exact recovery
of a polynomial identity, independently of how the quotient was found. -/
def bias23 : ℕ := stripe (stripe (2^321) 362 161) 61540 244
def other23 : ℕ :=
  let p := split (2^362 : ℕ) (2^61540) lhs23
  let q := split (2^362 : ℕ) (2^61540) rel
  bias23 + (p.2 - p.1) / (q.1 - q.2)

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 8192 in
theorem equation23 (s t : ℚ) (h : value s t rel = 0) : value s t lhs23 = 0 := by
  refine certifyDiv lhs23 rel 362 61540 (2^322-1) 161 244 bias23 other23
    ?_ ?_ ?_ ?_ s t h
  all_goals decide +kernel

end
end Plane23.Data

namespace Plane23
namespace Data
open Plane17 Plane17.Bi
open Plane17.Bi.Fr (Rep)

def curve23 (a b : ℚ) :=
  b^3 + 5*a*b^2 - 69*b^2 - 4*a^2*b - 506*a*b - a^4 - 57*a^3 - 1081*a^2

def formula23 (h d e x y : ℚ) :=
  let p := h*d
  let q := h*e
  let a := x - 22*p
  let b := y + 32*q
  h*d^2*b*(d^2*b*(b-69*q) + 5*d*e*a*b - e^2*a*(4*a+506*p)) -
    e^3*a^2*(a^2+57*p*a+1081*p^2)

private theorem eval23 (s t : ℚ) (h d e x y : Bi) :
    value s t (quartic h d e x y) =
    formula23 (value s t h) (value s t d) (value s t e) (value s t x) (value s t y) := by
  simp only [quartic, squareB, value, Nat.cast_ofNat, formula23, sub_eq_add_neg, pow_two]
  ring

set_option maxHeartbeats 2000000 in
private theorem clear23 (h d e x y : ℚ) (hd : h*d ≠ 0) (he : h*e ≠ 0)
    (hf : formula23 h d e (x*(h*d)) (y*(h*e)) = 0) :
    curve23 (x-22) (y+32) = 0 := by
  have hn := mul_ne_zero (pow_ne_zero 4 hd) (pow_ne_zero 3 (right_ne_zero_of_mul he))
  apply mul_left_cancel₀ hn
  rw [mul_zero]
  calc
    _ = formula23 h d e (x*(h*d)) (y*(h*e)) := by
      unfold formula23 curve23
      ring
    _ = 0 := hf

set_option maxHeartbeats 1000000 in
theorem planeCurve {s t x y : ℚ} (hx : Rep s t x tx) (hy : Rep s t y ty)
    (hc : value s t rel = 0) : curve23 (x-22) (y+32) = 0 := by
  have h := equation23 s t hc
  unfold lhs23 at h
  rw [eval23] at h
  have ex : value s t nx = x * (value s t hh * value s t dd) := hx.he
  have ey : value s t ny = y * (value s t hh * value s t ee) := hy.he
  rw [ex, ey] at h
  exact clear23 _ _ _ x y hx.hn hy.hn h

private theorem solve23 (x y : ℚ) (h : curve23 (x-22) (y+32) = 0) :
    (y+32)^2 * (y-37) = 0 ∧ x = 22 ∨
    ∃ v : ℚ, let z := 3 + (y+32)/(x-22)
             v^2 = (z^3-z+1)*(z^3-8*z^2+3*z-7) := by
  by_cases hx : x = 22
  · left
    refine ⟨?_, hx⟩
    calc
      _ = curve23 (x-22) (y+32) := by rw [hx]; unfold curve23; ring
      _ = 0 := h
  right
  let a := x-22
  let t := (y+32) / a
  have ha : a ≠ 0 := sub_ne_zero.mpr hx
  have ht : t*a = y+32 := div_mul_cancel₀ _ ha
  have hc : -a^2 + a*(t^3+5*t^2-4*t-57) - (69*t^2+506*t+1081) = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ha)
    rw [mul_zero]
    calc
      _ = curve23 a (t*a) := by unfold curve23; ring
      _ = 0 := by rw [ht]; exact h
  refine ⟨2*a-(t^3+5*t^2-4*t-57), ?_⟩
  change (2*a-(t^3+5*t^2-4*t-57))^2 =
    ((3+t)^3-(3+t)+1)*((3+t)^3-8*(3+t)^2+3*(3+t)-7)
  rw [← sub_eq_zero]
  calc
    _ = -4 * (-a^2 + a*(t^3+5*t^2-4*t-57) - (69*t^2+506*t+1081)) := by ring
    _ = 0 := by rw [hc, mul_zero]
end Data

def traceX (z : ℕ → ℚ) : ℚ :=
    (z 1 - z 5) / (z 1 - z 3) +
    (z 2 - z 10) / (z 2 - z 6) +
    (z 3 - z 8) / (z 3 - z 9) +
    (z 4 - z 3) / (z 4 - z 11) +
    (z 5 - z 2) / (z 5 - z 8) +
    (z 6 - z 7) / (z 6 - z 5) +
    (z 7 - z 11) / (z 7 - z 2) +
    (z 8 - z 6) / (z 8 - z 1) +
    (z 9 - z 1) / (z 9 - z 4) +
    (z 10 - z 4) / (z 10 - z 7) +
    (z 11 - z 9) / (z 11 - z 10)

def traceY (z : ℕ → ℚ) : ℚ :=
    (z 1 - z 3) / (z 1 - z 6) +
    (z 2 - z 6) / (z 2 - z 11) +
    (z 3 - z 9) / (z 3 - z 5) +
    (z 4 - z 11) / (z 4 - z 1) +
    (z 5 - z 8) / (z 5 - z 7) +
    (z 6 - z 5) / (z 6 - z 10) +
    (z 7 - z 2) / (z 7 - z 4) +
    (z 8 - z 1) / (z 8 - z 2) +
    (z 9 - z 4) / (z 9 - z 8) +
    (z 10 - z 7) / (z 10 - z 9) +
    (z 11 - z 10) / (z 11 - z 3)

def coord (z : ℕ → ℚ) : ℚ := 3 + (traceY z + 32)/(traceX z - 22)

open Plane17.Bi Data
open Plane17.Bi.Fr (Rep lit)


private theorem step {z : ℕ → ℚ} {C : ℚ} {i : ℕ} {a b : Fr}
    (h : z (i-1) * z i^2 * z (i+1) = C*(1-z i))
    (hp : z (i-1) ≠ 0) (hi : z i ≠ 0)
    (hc : Rep (z 3) (z 4) C cc)
    (ha : Rep (z 3) (z 4) (z (i-1)) a)
    (hb : Rep (z 3) (z 4) (z i) b) :
    Rep (z 3) (z 4) (z (i+1)) ((cc.times (z2.minus b)).over (a.times (b.times b))) := by
  have e : Rep (z 3) (z 4) 1 z2 := by simpa [z2] using Rep.literal (z 3) (z 4) 1
  have hne := mul_ne_zero hp (mul_ne_zero hi hi)
  apply ((hc.times (e.minus hb)).over (ha.times (hb.times hb)) hne).cast
  rw [div_eq_iff hne, mul_comm (z (i+1)), ← pow_two, h]

set_option maxHeartbeats 5000000 in
theorem model (z : ℕ → ℚ) (C : ℚ) (h1 : z 1 = 0) (h2 : z 2 = 1) (h12 : z 12 = z 11)
    (hd : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ 11 → z i ≠ z j)
    (hr : ∀ i : ℕ, 3 ≤ i → i ≤ 11 → z (i-1) * z i^2 * z (i+1) = C*(1-z i)) :
    (traceY z + 32)^2 * (traceY z - 37) = 0 ∧ traceX z = 22 ∨
    ∃ y : ℚ, y^2 = ((coord z)^3 - coord z + 1) *
      ((coord z)^3 - 8*(coord z)^2 + 3*coord z - 7) := by
  have nz (i : ℕ) (l : 1 < i) (u : i ≤ 11) : z i ≠ 0 := by
    rw [← h1]
    exact (hd 1 i le_rfl l u).symm
  have hz1 : Rep (z 3) (z 4) (z 1) z1 := by
    rw [h1]
    simpa [z1] using Rep.literal (z 3) (z 4) 0
  have hu : Rep (z 3) (z 4) 1 z2 := by simpa [z2] using Rep.literal (z 3) (z 4) 1
  have hz2 := hu.cast h2.symm
  have hz3 : Rep (z 3) (z 4) (z 3) z3 := by constructor <;> simp [z3, value]
  have hz4 : Rep (z 3) (z 4) (z 4) z4 := by constructor <;> simp [z4, value]
  have hn3 : 1 - z 3 ≠ 0 := by
    rw [← h2]
    exact sub_ne_zero.mpr (hd 2 3 (by decide) (by decide) (by decide))
  have ec : z 3 * z 3 * z 4 / (1 - z 3) = C := by
    rw [div_eq_iff hn3]
    have h := hr 3 (by decide) (by decide)
    change z 2 * z 3 ^ 2 * z 4 = _ at h
    rw [h2, one_mul, pow_two] at h
    exact h
  have hc := ccReduce ((((hz3.times hz3).times hz4).over (hu.minus hz3) hn3).cast ec)

  have hz5 : Rep (z 3) (z 4) (z 5) z5 := z5Reduce (step (hr 4 (by decide) (by decide))
    (nz 3 (by decide) (by decide)) (nz 4 (by decide) (by decide)) hc hz3 hz4)
  have hz6 : Rep (z 3) (z 4) (z 6) z6 := z6Reduce (step (hr 5 (by decide) (by decide))
    (nz 4 (by decide) (by decide)) (nz 5 (by decide) (by decide)) hc hz4 hz5)
  have hz7 : Rep (z 3) (z 4) (z 7) z7 := z7Reduce (step (hr 6 (by decide) (by decide))
    (nz 5 (by decide) (by decide)) (nz 6 (by decide) (by decide)) hc hz5 hz6)
  have hz8 : Rep (z 3) (z 4) (z 8) z8 := z8Reduce (step (hr 7 (by decide) (by decide))
    (nz 6 (by decide) (by decide)) (nz 7 (by decide) (by decide)) hc hz6 hz7)
  have hz9 : Rep (z 3) (z 4) (z 9) z9 := z9Reduce (step (hr 8 (by decide) (by decide))
    (nz 7 (by decide) (by decide)) (nz 8 (by decide) (by decide)) hc hz7 hz8)
  have hz10 : Rep (z 3) (z 4) (z 10) z10 := z10Reduce (step (hr 9 (by decide) (by decide))
    (nz 8 (by decide) (by decide)) (nz 9 (by decide) (by decide)) hc hz8 hz9)
  have hz11 : Rep (z 3) (z 4) (z 11) z11 := z11Reduce (step (hr 10 (by decide) (by decide))
    (nz 9 (by decide) (by decide)) (nz 10 (by decide) (by decide)) hc hz9 hz10)
  have hz12 : Rep (z 3) (z 4) (z 12) z12 := z12Reduce (step (hr 11 (by decide) (by decide))
    (nz 10 (by decide) (by decide)) (nz 11 (by decide) (by decide)) hc hz10 hz11)
  have hf := condition ((hz12.minus hz11).cast (sub_eq_zero.mpr h12))
  have x1 := (hz1.minus hz5).over (hz1.minus hz3)
    (sub_ne_zero.mpr (hd 1 3 (by decide) (by decide) (by decide)))
  have x2 := (hz2.minus hz10).over (hz2.minus hz6)
    (sub_ne_zero.mpr (hd 2 6 (by decide) (by decide) (by decide)))
  have x3 := (hz3.minus hz8).over (hz3.minus hz9)
    (sub_ne_zero.mpr (hd 3 9 (by decide) (by decide) (by decide)))
  have x4 := (hz4.minus hz3).over (hz4.minus hz11)
    (sub_ne_zero.mpr (hd 4 11 (by decide) (by decide) (by decide)))
  have x5 := (hz5.minus hz2).over (hz5.minus hz8)
    (sub_ne_zero.mpr (hd 5 8 (by decide) (by decide) (by decide)))
  have x6 := (hz6.minus hz7).over (hz6.minus hz5)
    (sub_ne_zero.mpr (hd 5 6 (by decide) (by decide) (by decide)).symm)
  have x7 := (hz7.minus hz11).over (hz7.minus hz2)
    (sub_ne_zero.mpr (hd 2 7 (by decide) (by decide) (by decide)).symm)
  have x8 := (hz8.minus hz6).over (hz8.minus hz1)
    (sub_ne_zero.mpr (hd 1 8 (by decide) (by decide) (by decide)).symm)
  have x9 := (hz9.minus hz1).over (hz9.minus hz4)
    (sub_ne_zero.mpr (hd 4 9 (by decide) (by decide) (by decide)).symm)
  have x10 := (hz10.minus hz4).over (hz10.minus hz7)
    (sub_ne_zero.mpr (hd 7 10 (by decide) (by decide) (by decide)).symm)
  have x11 := (hz11.minus hz9).over (hz11.minus hz10)
    (sub_ne_zero.mpr (hd 10 11 (by decide) (by decide) (by decide)).symm)
  have hx := txReduce ((((((((((x1.plus x2).plus x3).plus x4).plus x5).plus x6).plus x7).plus x8).plus x9).plus x10).plus x11)
  have y1 := (hz1.minus hz3).over (hz1.minus hz6)
    (sub_ne_zero.mpr (hd 1 6 (by decide) (by decide) (by decide)))
  have y2 := (hz2.minus hz6).over (hz2.minus hz11)
    (sub_ne_zero.mpr (hd 2 11 (by decide) (by decide) (by decide)))
  have y3 := (hz3.minus hz9).over (hz3.minus hz5)
    (sub_ne_zero.mpr (hd 3 5 (by decide) (by decide) (by decide)))
  have y4 := (hz4.minus hz11).over (hz4.minus hz1)
    (sub_ne_zero.mpr (hd 1 4 (by decide) (by decide) (by decide)).symm)
  have y5 := (hz5.minus hz8).over (hz5.minus hz7)
    (sub_ne_zero.mpr (hd 5 7 (by decide) (by decide) (by decide)))
  have y6 := (hz6.minus hz5).over (hz6.minus hz10)
    (sub_ne_zero.mpr (hd 6 10 (by decide) (by decide) (by decide)))
  have y7 := (hz7.minus hz2).over (hz7.minus hz4)
    (sub_ne_zero.mpr (hd 4 7 (by decide) (by decide) (by decide)).symm)
  have y8 := (hz8.minus hz1).over (hz8.minus hz2)
    (sub_ne_zero.mpr (hd 2 8 (by decide) (by decide) (by decide)).symm)
  have y9 := (hz9.minus hz4).over (hz9.minus hz8)
    (sub_ne_zero.mpr (hd 8 9 (by decide) (by decide) (by decide)).symm)
  have y10 := (hz10.minus hz7).over (hz10.minus hz9)
    (sub_ne_zero.mpr (hd 9 10 (by decide) (by decide) (by decide)).symm)
  have y11 := (hz11.minus hz10).over (hz11.minus hz3)
    (sub_ne_zero.mpr (hd 3 11 (by decide) (by decide) (by decide)).symm)
  have hy := tyReduce ((((((((((y1.plus y2).plus y3).plus y4).plus y5).plus y6).plus y7).plus y8).plus y9).plus y10).plus y11)
  exact solve23 (traceX z) (traceY z) (planeCurve hx hy hf)

end Plane23
