import Conjectures.CenterManuscripts.PlaneMazurBound.Relations19

namespace Plane19
namespace Data
open Plane17 Plane17.Bi
open Plane17.Bi.Fr (Rep)

set_option maxHeartbeats 1000000 in
private theorem ellipticAux (x y d e : ℚ) (hd : d ≠ 0) (he : e ≠ 0)
    (h : ((d*d)*d * (((y*e)*(y*e) + -(31*(y*e)*e)) + 822*(e*e)) +
       (x*d * (d*d)) * ((2*(y*e) + -(247*e))*e)) +
       ((x*d)*(x*d))*((27*d + -(x*d))*(e*e)) = 0) :
    (y-3*x+31)^2 + 8*(x-14)*(y-3*x+31) + 19*(y-3*x+31) = (x-14)^3 := by
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hd) (pow_ne_zero 2 he))
  rw [← sub_eq_zero]
  calc
    _ = ((d*d)*d * (((y*e)*(y*e) + -(31*(y*e)*e)) + 822*(e*e)) +
       (x*d * (d*d)) * ((2*(y*e) + -(247*e))*e)) +
       ((x*d)*(x*d))*((27*d + -(x*d))*(e*e)) := by ring
    _ = 0 := h

set_option maxHeartbeats 2000000 in
private theorem elliptic {s t x y : ℚ} (hx : Rep s t x tx) (hy : Rep s t y ty)
    (hc : value s t cond = 0) :
    (y-3*x+31)^2 + 8*(x-14)*(y-3*x+31) + 19*(y-3*x+31) = (x-14)^3 := by
  have h := mainIdentity s t
  change value s t lhs + -(value s t cond * value s t quo) = 0 at h
  rw [hc, zero_mul, neg_zero, add_zero] at h
  have ex : value s t qx = x * value s t dx := hx.he
  have ey : value s t qy = y * value s t dy := hy.he
  have e31 : value s t (Bi.num 31) = 31 := by simp [value]
  have e822 : value s t (Bi.num 822) = 822 := by simp [value]
  have e2 : value s t (Bi.num 2) = 2 := by simp [value]
  have e247 : value s t (Bi.num 247) = 247 := by simp [value]
  have e27 : value s t (Bi.num 27) = 27 := by simp [value]
  let V := value s t
  change ((V dx*V dx)*V dx * ((V qy*V qy + -(V (Bi.num 31)*V qy*V dy)) + V (Bi.num 822)*(V dy*V dy)) +
       (V qx * (V dx*V dx)) * ((V (Bi.num 2)*V qy + -(V (Bi.num 247)*V dy))*V dy)) +
       (V qx*V qx)*((V (Bi.num 27)*V dx + -(V qx))*(V dy*V dy)) = 0 at h
  unfold V at h
  rw [ex, ey, e31, e822, e2, e247, e27] at h
  exact ellipticAux x y (value s t dx) (value s t dy) hx.hn hy.hn h
end Data

def traceX (z : ℕ → ℚ) : ℚ :=

    (z 1 - z 4) / (z 1 - z 8) +
    (z 2 - z 8) / (z 2 - z 3) +
    (z 3 - z 7) / (z 3 - z 5) +
    (z 4 - z 3) / (z 4 - z 6) +
    (z 5 - z 1) / (z 5 - z 2) +
    (z 6 - z 5) / (z 6 - z 9) +
    (z 7 - z 9) / (z 7 - z 1) +
    (z 8 - z 6) / (z 8 - z 7) +
    (z 9 - z 2) / (z 9 - z 4)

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
theorem model (z : ℕ → ℚ) (C : ℚ) (h1 : z 1 = 0) (h2 : z 2 = 1) (h10 : z 10 = z 9)
    (hd : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ 9 → z i ≠ z j)
    (hr : ∀ i : ℕ, 3 ≤ i → i ≤ 9 → z (i-1) * z i^2 * z (i+1) = C*(1-z i)) :
    ∃ B : ℚ, B^2 + 8 * (traceX z - 14) * B + 19 * B = (traceX z - 14)^3 := by
  have nz (i : ℕ) (l : 1 < i) (u : i ≤ 9) : z i ≠ 0 := by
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
  have hf := condition ((hz10.minus hz9).cast (sub_eq_zero.mpr h10))
  have x1 := (hz1.minus hz4).over (hz1.minus hz8)
    (sub_ne_zero.mpr (hd 1 8 (by decide) (by decide) (by decide)))
  have x2 := (hz2.minus hz8).over (hz2.minus hz3)
    (sub_ne_zero.mpr (hd 2 3 (by decide) (by decide) (by decide)))
  have x3 := (hz3.minus hz7).over (hz3.minus hz5)
    (sub_ne_zero.mpr (hd 3 5 (by decide) (by decide) (by decide)))
  have x4 := (hz4.minus hz3).over (hz4.minus hz6)
    (sub_ne_zero.mpr (hd 4 6 (by decide) (by decide) (by decide)))
  have x5 := (hz5.minus hz1).over (hz5.minus hz2)
    (sub_ne_zero.mpr (hd 2 5 (by decide) (by decide) (by decide)).symm)
  have x6 := (hz6.minus hz5).over (hz6.minus hz9)
    (sub_ne_zero.mpr (hd 6 9 (by decide) (by decide) (by decide)))
  have x7 := (hz7.minus hz9).over (hz7.minus hz1)
    (sub_ne_zero.mpr (hd 1 7 (by decide) (by decide) (by decide)).symm)
  have x8 := (hz8.minus hz6).over (hz8.minus hz7)
    (sub_ne_zero.mpr (hd 7 8 (by decide) (by decide) (by decide)).symm)
  have x9 := (hz9.minus hz2).over (hz9.minus hz4)
    (sub_ne_zero.mpr (hd 4 9 (by decide) (by decide) (by decide)).symm)
  have hx := txReduce ((((((((x1.plus x2).plus x3).plus x4).plus x5).plus x6).plus x7).plus x8).plus x9)
  have y1 := (hz1.minus hz2).over (hz1.minus hz4)
    (sub_ne_zero.mpr (hd 1 4 (by decide) (by decide) (by decide)))
  have y2 := (hz2.minus hz4).over (hz2.minus hz8)
    (sub_ne_zero.mpr (hd 2 8 (by decide) (by decide) (by decide)))
  have y3 := (hz3.minus hz6).over (hz3.minus hz7)
    (sub_ne_zero.mpr (hd 3 7 (by decide) (by decide) (by decide)))
  have y4 := (hz4.minus hz8).over (hz4.minus hz3)
    (sub_ne_zero.mpr (hd 3 4 (by decide) (by decide) (by decide)).symm)
  have y5 := (hz5.minus hz9).over (hz5.minus hz1)
    (sub_ne_zero.mpr (hd 1 5 (by decide) (by decide) (by decide)).symm)
  have y6 := (hz6.minus hz7).over (hz6.minus hz5)
    (sub_ne_zero.mpr (hd 5 6 (by decide) (by decide) (by decide)).symm)
  have y7 := (hz7.minus hz5).over (hz7.minus hz9)
    (sub_ne_zero.mpr (hd 7 9 (by decide) (by decide) (by decide)))
  have y8 := (hz8.minus hz3).over (hz8.minus hz6)
    (sub_ne_zero.mpr (hd 6 8 (by decide) (by decide) (by decide)).symm)
  have y9 := (hz9.minus hz1).over (hz9.minus hz2)
    (sub_ne_zero.mpr (hd 2 9 (by decide) (by decide) (by decide)).symm)
  have hy := tyReduce ((((((((y1.plus y2).plus y3).plus y4).plus y5).plus y6).plus y7).plus y8).plus y9)
  exact ⟨_, elliptic hx hy hf⟩

end Plane19
