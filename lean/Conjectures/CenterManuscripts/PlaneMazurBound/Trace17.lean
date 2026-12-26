import Conjectures.CenterManuscripts.PlaneMazurBound.Engine

noncomputable section
namespace Plane17
namespace Bi
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem identity (s t : ℚ) :
    value s t (add lhs (neg (mul cond quo))) = 0 := by
  apply certify _ (2^200) (2^13000)
  all_goals decide +kernel
end Bi
end Plane17
namespace Plane17
namespace Bi
namespace Fr
private def z1 := lit 0
private def z2 := lit 1
private def z3 : Fr := ⟨u, Bi.num 1⟩
private def z4 : Fr := ⟨v, Bi.num 1⟩
private def tx : Fr := ⟨qx, dx⟩
private def ty : Fr := ⟨qy, dy⟩

private def z5 : Fr := ⟨body [
    [0, -1],
    [0, 1]], body [
    [],
    [-1, 1]]⟩
private def z6 : Fr := ⟨body [
    [],
    [0, -1],
    [1]], body [
    [1],
    [-2],
    [1]]⟩
private def z7 : Fr := ⟨body [
    [0, 1],
    [0, -3, 1],
    [0, 2, -1]], body [
    [0, 0, 1],
    [0, -2],
    [1]]⟩
private def z8 : Fr := ⟨body [
    [0, 0, 1],
    [0, -1, -1],
    [0, 0, 1],
    [1, -1]], body [
    [1],
    [-4, 2],
    [4, -4, 1]]⟩
private def z9 : Fr := ⟨body [
    [],
    [0, 1, 1],
    [0, -5, -1, 1],
    [0, 7, -3],
    [0, -2, 1]], body [
    [0, 0, 1],
    [0, 0, -2],
    [0, -2, 3],
    [0, 2, -2],
    [1, -2, 1]]⟩
private def cc : Fr := ⟨body [
    [],
    [0, 0, -1]], body [
    [-1, 1]]⟩

private def ccRaw : Fr := (((z3.times z3).times z4).over (z2.minus z3))
private def ccFactor : Bi := body [
    [-1]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem ccReduce {s t x : ℚ} (h : Rep s t x ccRaw) : Rep s t x cc := by
  apply h.simplify ccFactor
  all_goals
    apply certify _ (2^50) (2^1300)
    all_goals decide +kernel


private def z5Raw : Fr := ((cc.times (z2.minus z4)).over (z3.times (z4.times z4)))
private def z5Factor : Bi := body [
    [],
    [0, 1]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem z5Reduce {s t x : ℚ} (h : Rep s t x z5Raw) : Rep s t x z5 := by
  apply h.simplify z5Factor
  all_goals
    apply certify _ (2^50) (2^1300)
    all_goals decide +kernel


private def z6Raw : Fr := ((cc.times (z2.minus z5)).over (z4.times (z5.times z5)))
private def z6Factor : Bi := body [
    [],
    [],
    [0, 0, 1, -2, 1]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem z6Reduce {s t x : ℚ} (h : Rep s t x z6Raw) : Rep s t x z6 := by
  apply h.simplify z6Factor
  all_goals
    apply certify _ (2^50) (2^1300)
    all_goals decide +kernel


private def z7Raw : Fr := ((cc.times (z2.minus z6)).over (z5.times (z6.times z6)))
private def z7Factor : Bi := body [
    [],
    [],
    [0, 1, -1],
    [0, -3, 3],
    [0, 3, -3],
    [0, -1, 1]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem z7Reduce {s t x : ℚ} (h : Rep s t x z7Raw) : Rep s t x z7 := by
  apply h.simplify z7Factor
  all_goals
    apply certify _ (2^50) (2^1300)
    all_goals decide +kernel


private def z8Raw : Fr := ((cc.times (z2.minus z7)).over (z6.times (z7.times z7)))
private def z8Factor : Bi := body [
    [],
    [0, 0, 0, 0, 0, 1, -1],
    [0, 0, 0, 0, -3, 1, 2],
    [0, 0, 0, 3, 3, -5, -1],
    [0, 0, -1, -5, 3, 3],
    [0, 0, 2, 1, -3],
    [0, 0, -1, 1]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem z8Reduce {s t x : ℚ} (h : Rep s t x z8Raw) : Rep s t x z8 := by
  apply h.simplify z8Factor
  all_goals
    apply certify _ (2^50) (2^1300)
    all_goals decide +kernel


private def z9Raw : Fr := ((cc.times (z2.minus z8)).over (z7.times (z8.times z8)))
private def z9Factor : Bi := body [
    [0, 0, 0, -1, 1],
    [0, 0, 2, 5, -10, 3],
    [0, -1, -13, 2, 27, -18, 3],
    [0, 7, 26, -43, -8, 27, -10, 1],
    [0, -18, -7, 62, -43, 2, 5, -1],
    [0, 20, -28, -7, 26, -13, 2],
    [0, -8, 20, -18, 7, -1]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem z9Reduce {s t x : ℚ} (h : Rep s t x z9Raw) : Rep s t x z9 := by
  apply h.simplify z9Factor
  all_goals
    apply certify _ (2^50) (2^1300)
    all_goals decide +kernel


private def txRaw : Fr := ((((((((((z1.minus z5).over (z1.minus z2)).plus ((z2.minus z7).over (z2.minus z4))).plus ((z3.minus z2).over (z3.minus z6))).plus ((z4.minus z3).over (z4.minus z8))).plus ((z5.minus z8).over (z5.minus z7))).plus ((z6.minus z4).over (z6.minus z5))).plus ((z7.minus z1).over (z7.minus z3))).plus ((z8.minus z6).over (z8.minus z1))).minus (lit 8))
private def txFactor : Bi := body [
    [],
    [0, 0, 0, 0, 0, 0, 0, -1, 2, -1],
    [0, 0, 0, 0, 0, 1, 2, 3, -18, 14, -2],
    [0, 0, 0, 0, -3, -13, 1, 12, 56, -70, 18, -1],
    [0, 0, 0, 3, 36, 34, -82, -29, -84, 182, -66, 6],
    [0, 0, -1, -35, -156, 104, 261, -109, 126, -317, 144, -17],
    [0, 0, 10, 167, 290, -716, -86, 357, -276, 447, -224, 31],
    [0, 1, -39, -448, -90, 1603, -979, -132, 379, -523, 269, -41],
    [0, -12, 82, 823, -712, -1860, 2416, -856, -120, 448, -250, 41],
    [0, 61, -147, -1191, 1984, 818, -2928, 1915, -442, -210, 171, -31],
    [0, -172, 356, 1253, -3156, 1273, 1742, -2021, 830, -48, -74, 17],
    [0, 295, -765, -527, 3065, -2869, 341, 974, -666, 149, 9, -6],
    [0, -316, 1034, -642, -1340, 2346, -1318, 109, 204, -86, 8, 1],
    [0, 207, -812, 1082, -300, -642, 723, -301, 34, 12, -3],
    [0, -76, 342, -612, 530, -182, -50, 69, -24, 3],
    [0, 12, -60, 127, -148, 103, -43, 10, -1]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem txReduce {s t x : ℚ} (h : Rep s t x txRaw) : Rep s t x tx := by
  apply h.simplify txFactor
  all_goals
    apply certify _ (2^96) (2^5000)
    all_goals decide +kernel


private def tyRaw : Fr := ((((((((((z1.minus z2).over (z1.minus z4)).plus ((z2.minus z4).over (z2.minus z8))).plus ((z3.minus z6).over (z3.minus z5))).plus ((z4.minus z8).over (z4.minus z1))).plus ((z5.minus z7).over (z5.minus z3))).plus ((z6.minus z5).over (z6.minus z7))).plus ((z7.minus z3).over (z7.minus z6))).plus ((z8.minus z1).over (z8.minus z2))).minus (lit 7))
private def tyFactor : Bi := body [
    [],
    [],
    [],
    [0, 0, 0, 0, -1, 2, 0, -2, 1],
    [0, 0, 0, 2, 16, -48, 22, 31, -27, 3, 1],
    [0, 0, -1, -38, -87, 473, -417, -128, 283, -79, -10, 4],
    [0, 0, 20, 318, 8, -2477, 3439, -595, -1413, 776, -40, -42, 6],
    [0, 0, -183, -1512, 2308, 6973, -15889, 8400, 2693, -3689, 850, 96, -51, 4],
    [0, 0, 1010, 4307, -13633, -6405, 43595, -39333, 5645, 8469, -4123, 367, 125, -25, 1],
    [0, 1, -3738, -6508, 41956, -24936, -65751, 100548, -43931, -4420, 8925, -2214, 23, 49, -4],
    [0, -15, 9785, -263, -78315, 109251, 23583, -146219, 108935, -23119, -7287, 4223, -543, -22, 6],
    [0, 99, -18712, 25004, 85405, -207944, 107133, 97560, -140931, 60096, -5307, -3236, 880, -43, -4],
    [0, -378, 26820, -61907, -33605, 226911, -232497, 34703, 90089, -66219, 16833, -249, -565, 63, 1],
    [0, 923, -29621, 87856, -47959, -133764, 232193, -127540, -4515, 35328, -15096, 2150, 78, -33],
    [0, -1503, 25993, -85571, 96067, 13363, -125313, 112553, -35917, -4523, 6265, -1507, 85, 8],
    [0, 1649, -18441, 61288, -88132, 45536, 26501, -49904, 26943, -5024, -838, 472, -49, -1],
    [0, -1200, 10300, -33030, 52618, -42544, 10990, 9279, -9155, 3101, -313, -58, 12],
    [0, 552, -4144, 12846, -21442, 20651, -10877, 1896, 1099, -729, 157, -8, -1],
    [0, -144, 1024, -3136, 5404, -5723, 3789, -1491, 275, 16, -16, 2],
    [0, 16, -112, 344, -608, 681, -501, 242, -74, 13, -1]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem tyReduce {s t x : ℚ} (h : Rep s t x tyRaw) : Rep s t x ty := by
  apply h.simplify tyFactor
  all_goals
    apply certify _ (2^96) (2^5000)
    all_goals decide +kernel


private theorem condition {s t : ℚ} (h : Rep s t 0 (z9.minus z8)) :
    value s t cond = 0 := by
  have e : value s t (add (z9.minus z8).num (neg cond)) = 0 := by
    apply certify _ (2^40) (2^500)
    all_goals decide +kernel
  change value s t (z9.minus z8).num + -(value s t cond) = 0 at e
  rw [h.he, zero_mul, zero_add, neg_eq_zero] at e
  exact e

end Fr
end Bi
end Plane17
namespace Plane17
namespace Bi
namespace Fr

private theorem ellipticAux (x y d e : ℚ) (hd : d ≠ 0) (he : e ≠ 0)
    (h : ((d*d)*d * (((y*e)*(y*e) + (y*e)*e) + 14*(e*e)) +
       (x*d * (d*d)) * (((y*e) + e)*e)) +
       ((x*d)*(x*d))*((d + -(x*d))*(e*e)) = 0) :
    (4 * (2*y+x+1))^2 = (4*x-11)*((4*x-11)^2+30*(4*x-11)+289) := by
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hd) (pow_ne_zero 2 he))
  rw [← sub_eq_zero]
  calc
    _ = 64 * (((d*d)*d * (((y*e)*(y*e) + (y*e)*e) + 14*(e*e)) +
       (x*d * (d*d)) * (((y*e) + e)*e)) +
       ((x*d)*(x*d))*((d + -(x*d))*(e*e))) := by ring
    _ = 0 := by rw [h, mul_zero]

set_option maxHeartbeats 2000000 in
private theorem elliptic {s t x y : ℚ} (hx : Rep s t x tx) (hy : Rep s t y ty)
    (hc : value s t cond = 0) :
    (4 * (2*y+x+1))^2 = (4*x-11)*((4*x-11)^2+30*(4*x-11)+289) := by
  have h := identity s t
  change value s t lhs + -(value s t cond * value s t quo) = 0 at h
  rw [hc, zero_mul, neg_zero, add_zero] at h
  have ex : value s t qx = x * value s t dx := hx.he
  have ey : value s t qy = y * value s t dy := hy.he
  have e14 : value s t (Bi.num 14) = 14 := by simp [value]
  let V := value s t
  change ((V dx*V dx)*V dx * ((V qy*V qy + V qy*V dy) + V (Bi.num 14)*(V dy*V dy)) +
       (V qx * (V dx*V dx)) * ((V qy + V dy)*V dy)) +
       (V qx*V qx)*((V dx + -(V qx))*(V dy*V dy)) = 0 at h
  unfold V at h
  rw [ex, ey, e14] at h
  exact ellipticAux x y (value s t dx) (value s t dy) hx.hn hy.hn h
end Fr
end Bi

def traceX (z : ℕ → ℚ) :=
    (z 1 - z 5) / (z 1 - z 2) + (z 2 - z 7) / (z 2 - z 4) +
    (z 3 - z 2) / (z 3 - z 6) + (z 4 - z 3) / (z 4 - z 8) +
    (z 5 - z 8) / (z 5 - z 7) + (z 6 - z 4) / (z 6 - z 5) +
    (z 7 - z 1) / (z 7 - z 3) + (z 8 - z 6) / (z 8 - z 1)

open Bi Bi.Fr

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
theorem model (z : ℕ → ℚ) (C : ℚ) (h1 : z 1 = 0) (h2 : z 2 = 1) (h9 : z 9 = z 8)
    (hd : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ 8 → z i ≠ z j)
    (hr : ∀ i : ℕ, 3 ≤ i → i ≤ 8 → z (i-1) * z i^2 * z (i+1) = C*(1-z i)) :
    ∃ B : ℚ, B^2 = (4 * (traceX z - 8) - 11) *
      ((4 * (traceX z - 8) - 11)^2 + 30 * (4 * (traceX z - 8) - 11) + 289) := by
  have nz (i : ℕ) (l : 1 < i) (u : i ≤ 8) : z i ≠ 0 := by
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
  have hf := condition ((hz9.minus hz8).cast (sub_eq_zero.mpr h9))
  have x1 := (hz1.minus hz5).over (hz1.minus hz2)
    (sub_ne_zero.mpr (hd 1 2 (by decide) (by decide) (by decide)))
  have x2 := (hz2.minus hz7).over (hz2.minus hz4)
    (sub_ne_zero.mpr (hd 2 4 (by decide) (by decide) (by decide)))
  have x3 := (hz3.minus hz2).over (hz3.minus hz6)
    (sub_ne_zero.mpr (hd 3 6 (by decide) (by decide) (by decide)))
  have x4 := (hz4.minus hz3).over (hz4.minus hz8)
    (sub_ne_zero.mpr (hd 4 8 (by decide) (by decide) (by decide)))
  have x5 := (hz5.minus hz8).over (hz5.minus hz7)
    (sub_ne_zero.mpr (hd 5 7 (by decide) (by decide) (by decide)))
  have x6 := (hz6.minus hz4).over (hz6.minus hz5)
    (sub_ne_zero.mpr (hd 5 6 (by decide) (by decide) (by decide)).symm)
  have x7 := (hz7.minus hz1).over (hz7.minus hz3)
    (sub_ne_zero.mpr (hd 3 7 (by decide) (by decide) (by decide)).symm)
  have x8 := (hz8.minus hz6).over (hz8.minus hz1)
    (sub_ne_zero.mpr (hd 1 8 (by decide) (by decide) (by decide)).symm)
  have kx : Rep (z 3) (z 4) 8 (lit 8) := by simpa using Rep.literal (z 3) (z 4) 8
  have hx := txReduce ((((((((x1.plus x2).plus x3).plus x4).plus x5).plus x6).plus x7).plus x8).minus kx)
  have y1 := (hz1.minus hz2).over (hz1.minus hz4)
    (sub_ne_zero.mpr (hd 1 4 (by decide) (by decide) (by decide)))
  have y2 := (hz2.minus hz4).over (hz2.minus hz8)
    (sub_ne_zero.mpr (hd 2 8 (by decide) (by decide) (by decide)))
  have y3 := (hz3.minus hz6).over (hz3.minus hz5)
    (sub_ne_zero.mpr (hd 3 5 (by decide) (by decide) (by decide)))
  have y4 := (hz4.minus hz8).over (hz4.minus hz1)
    (sub_ne_zero.mpr (hd 1 4 (by decide) (by decide) (by decide)).symm)
  have y5 := (hz5.minus hz7).over (hz5.minus hz3)
    (sub_ne_zero.mpr (hd 3 5 (by decide) (by decide) (by decide)).symm)
  have y6 := (hz6.minus hz5).over (hz6.minus hz7)
    (sub_ne_zero.mpr (hd 6 7 (by decide) (by decide) (by decide)))
  have y7 := (hz7.minus hz3).over (hz7.minus hz6)
    (sub_ne_zero.mpr (hd 6 7 (by decide) (by decide) (by decide)).symm)
  have y8 := (hz8.minus hz1).over (hz8.minus hz2)
    (sub_ne_zero.mpr (hd 2 8 (by decide) (by decide) (by decide)).symm)
  have ky : Rep (z 3) (z 4) 7 (lit 7) := by simpa using Rep.literal (z 3) (z 4) 7
  have hy := tyReduce ((((((((y1.plus y2).plus y3).plus y4).plus y5).plus y6).plus y7).plus y8).minus ky)
  exact ⟨_, elliptic hx hy hf⟩

end Plane17

end
