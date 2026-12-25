import Conjectures.Collatz.BasinUnitDensity.Density12
import Conjectures.Collatz.BasinUnitDensity.Density13

/- Copyright 2026 Lech Mazur, licensed under Apache-2.0.
Adapted for version 4.36. Imports, grouping and proofs have changed.
See Density01 for the source, license and attribution notices. -/

-- Upstream module Erdos1135.Tao.Fourier.Lemma74ClaimStarPropagation
section
namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Point

theorem right_rightN (p : TaoSection7Point) (k : ℕ) :
    p.right.rightN k = p.rightN (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [rightN_succ, rightN_succ]
      exact congrArg right ih

theorem left_right (p : TaoSection7Point)
    (h : 1 < (p.right.j : ℕ)) :
    p.right.left h = p := by
  cases p with
  | mk j l =>
      apply ext'
      · apply Subtype.ext
        rfl
      · rfl

theorem right_left (p : TaoSection7Point) (h : 1 < (p.j : ℕ)) :
    (p.left h).right = p := by
  cases p with
  | mk j l =>
      apply ext'
      · apply Subtype.ext
        change ((j : ℕ) - 1) + 1 = (j : ℕ)
        have hj : 1 < (j : ℕ) := by simpa using h
        omega
      · rfl

end TaoSection7Point

namespace TaoSection7WeakBlackAdjacency

theorem propagate_left_rightN
    {epsilon : ℝ} {theta : TaoSection7Point → ℝ}
    (h : TaoSection7WeakBlackAdjacency epsilon theta)
    (p : TaoSection7Point) (m : ℕ)
    (hstart : TaoSection7WeakBlack theta (p.rightN m))
    (hlower : ∀ k < m,
      TaoSection7WeakBlack theta ((p.rightN k).down)) :
    TaoSection7WeakBlack theta p := by
  induction m generalizing p with
  | zero => simpa using hstart
  | succ m ih =>
      have hright : TaoSection7WeakBlack theta p.right := by
        apply ih p.right
        · simpa [TaoSection7Point.right_rightN] using hstart
        · intro k hk
          simpa [TaoSection7Point.right_rightN] using
            hlower (k + 1) (by omega)
      exact h.claim_ii p hright (by
        simpa using hlower 0 (by omega))

theorem propagate_right_rightN
    {epsilon : ℝ} {theta : TaoSection7Point → ℝ}
    (h : TaoSection7WeakBlackAdjacency epsilon theta)
    (p : TaoSection7Point) (m : ℕ)
    (hstart : TaoSection7WeakBlack theta p)
    (hlower : ∀ k < m,
      TaoSection7WeakBlack theta ((p.rightN (k + 1)).down)) :
    TaoSection7WeakBlack theta (p.rightN m) := by
  induction m with
  | zero => simpa using hstart
  | succ m ih =>
      have hprev : TaoSection7WeakBlack theta (p.rightN m) :=
        ih (fun k hk => hlower k (by omega))
      rw [TaoSection7Point.rightN_succ]
      let next := (p.rightN m).right
      have hj : 1 < (next.j : ℕ) := by
        dsimp [next]
        simp
      have hleftEq : next.left hj = p.rightN m := by
        simpa [next] using TaoSection7Point.left_right (p.rightN m) hj
      apply h.claim_iii next hj
      · rw [hleftEq]
        exact hprev
      · simpa [next, ← TaoSection7Point.rightN_succ] using
          hlower m (by omega)

theorem propagate_up_upN
    {epsilon : ℝ} {theta : TaoSection7Point → ℝ}
    (h : TaoSection7WeakBlackAdjacency epsilon theta)
    (p : TaoSection7Point) (m : ℕ)
    (hstart : TaoSection7WeakBlack theta p)
    (hright : ∀ k < m,
      TaoSection7WeakBlack theta ((p.upN (k + 1)).right)) :
    TaoSection7WeakBlack theta (p.upN m) := by
  induction m with
  | zero => simpa using hstart
  | succ m ih =>
      have hprev : TaoSection7WeakBlack theta (p.upN m) :=
        ih (fun k hk => hright k (by omega))
      apply h.claim_ii (p.upN (m + 1))
      · exact hright m (by omega)
      · simpa using hprev

end TaoSection7WeakBlackAdjacency

theorem taoSection7SourceTheta_weakBlack_of_black_southeast
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon E : ℝ}
    (a q : TaoSection7Point)
    (ha : taoSection7SourceBlackPoint n xi epsilon a)
    (hj : (a.j : ℕ) ≤ (q.j : ℕ)) (hl : q.l ≤ a.l)
    (hweight : taoSection7SoutheastWeight a q ≤ E)
    (henvelope : epsilon * Real.exp E ≤ (1 / 100 : ℝ)) :
    TaoSection7WeakBlack (taoSection7SourceTheta n xi) q := by
  have haTheta : |taoSection7SourceTheta n xi a| ≤ epsilon := by
    simpa [taoSection7SourceBlackPoint, taoSection7Black] using! ha
  unfold TaoSection7WeakBlack
  calc
    |taoSection7SourceTheta n xi q| ≤
        Real.exp (taoSection7SoutheastWeight a q) *
          |taoSection7SourceTheta n xi a| :=
      abs_taoSection7SourceTheta_southeast_le n xi a q hj hl
    _ ≤ Real.exp E * epsilon := by
      exact mul_le_mul (Real.exp_le_exp.mpr hweight) haTheta
        (abs_nonneg _) (Real.exp_pos _).le
    _ = epsilon * Real.exp E := by ring
    _ ≤ (1 / 100 : ℝ) := henvelope

theorem taoSection7Canonical_weakBlack_of_weight_le
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon E : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (p : TaoSection7CanonicalBlackPoint n xi epsilon)
    (q : TaoSection7Point)
    (hj :
      ((taoSection7CanonicalTopLeftWitness hxi hscalar p).topLeft.j : ℕ) ≤
        (q.j : ℕ))
    (hl : q.l ≤
      (taoSection7CanonicalTopLeftWitness hxi hscalar p).topLeft.l)
    (hweight :
      taoSection7SoutheastWeight
          (taoSection7CanonicalTopLeftWitness hxi hscalar p).topLeft q ≤
        taoSection7CanonicalTriangleSize hxi hscalar p + E)
    (henvelope : epsilon * Real.exp E ≤ (1 / 100 : ℝ)) :
    TaoSection7WeakBlack (taoSection7SourceTheta n xi) q := by
  let a := (taoSection7CanonicalTopLeftWitness hxi hscalar p).topLeft
  let s := taoSection7CanonicalTriangleSize hxi hscalar p
  have htransport := abs_taoSection7SourceTheta_southeast_le
    n xi a q hj hl
  have htop := taoSection7CanonicalTopLeft_abs_eq hxi hscalar p
  unfold TaoSection7WeakBlack
  calc
    |taoSection7SourceTheta n xi q| ≤
        Real.exp (taoSection7SoutheastWeight a q) *
          |taoSection7SourceTheta n xi a| := htransport
    _ = epsilon * Real.exp
        (-s + taoSection7SoutheastWeight a q) := by
      rw [htop]
      change Real.exp (taoSection7SoutheastWeight a q) *
          (epsilon * Real.exp (-s)) =
        epsilon * Real.exp (-s + taoSection7SoutheastWeight a q)
      rw [Real.exp_add]
      ring
    _ ≤ epsilon * Real.exp E := by
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith)) hscalar.epsilon_pos.le
    _ ≤ (1 / 100 : ℝ) := henvelope

theorem taoSection7Near_height_above_corner_le
    (Delta : TaoSection7Triangle) (q : TaoSection7Point) {rho : ℝ}
    (hrho : 0 ≤ rho) (hqNear : Delta.Near rho q) :
    q.lReal - Delta.topLeft.lReal ≤ rho := by
  rcases hqNear with ⟨r, hrMem, hdist⟩
  have hcoord := TaoSection7Point.abs_lReal_sub_le_of_distSq_le_sq
    q r hrho hdist
  have hqr : q.lReal - r.lReal ≤ rho :=
    (le_abs_self _).trans hcoord
  have hrl : r.lReal ≤ Delta.topLeft.lReal := by
    change ((r.l : ℤ) : ℝ) ≤ ((Delta.cornerL : ℤ) : ℝ)
    exact_mod_cast hrMem.2.1
  linarith

theorem taoSection7Near_corner_left_gap_le
    (Delta : TaoSection7Triangle) (q : TaoSection7Point) {rho : ℝ}
    (hrho : 0 ≤ rho) (hqNear : Delta.Near rho q) :
    Delta.topLeft.jReal - q.jReal ≤ rho := by
  rcases hqNear with ⟨r, hrMem, hdist⟩
  have hcoord := TaoSection7Point.abs_jReal_sub_le_of_distSq_le_sq
    q r hrho hdist
  have hrq : r.jReal - q.jReal ≤ rho := by
    have hneg : -(q.jReal - r.jReal) ≤ rho :=
      (neg_le_abs _).trans hcoord
    linarith
  have hrj : Delta.topLeft.jReal ≤ r.jReal := by
    change (((Delta.cornerJ : ℕ) : ℝ)) ≤ (((r.j : ℕ) : ℝ))
    exact_mod_cast hrMem.1
  linarith

theorem taoSection7Near_topRow_weight_le
    (Delta : TaoSection7Triangle) (q x : TaoSection7Point) {rho : ℝ}
    (hrho : 0 ≤ rho) (hqNear : Delta.Near rho q)
    (hxj : Delta.cornerJ ≤ x.j) (hxq : x.j ≤ q.j)
    (hxl : x.l = Delta.cornerL) :
    taoSection7SoutheastWeight Delta.topLeft x ≤
      Delta.size + Real.log 9 * rho := by
  rcases hqNear with ⟨r, hrMem, hdist⟩
  have hrj : Delta.cornerJ ≤ r.j := hrMem.1
  have hrl : r.l ≤ Delta.cornerL := hrMem.2.1
  have hrWeight :
      taoSection7SoutheastWeight Delta.topLeft r ≤ Delta.size :=
    (taoSection7Triangle_mem_iff_southeastWeight_le Delta r hrj hrl).1 hrMem
  have hcoord := TaoSection7Point.abs_jReal_sub_le_of_distSq_le_sq
    q r hrho hdist
  have hqr : q.jReal - r.jReal ≤ rho :=
    (le_abs_self _).trans hcoord
  have hxqr : x.jReal - r.jReal ≤ rho := by
    have hxqReal : x.jReal ≤ q.jReal := by
      change (((x.j : ℕ) : ℝ)) ≤ (((q.j : ℕ) : ℝ))
      exact_mod_cast hxq
    linarith
  have hlog9 : 0 ≤ Real.log (9 : ℝ) := (Real.log_pos (by norm_num)).le
  have hlog2 : 0 ≤ Real.log (2 : ℝ) := (Real.log_pos (by norm_num)).le
  have hxTerm :
      (x.jReal - r.jReal) * Real.log 9 ≤ rho * Real.log 9 :=
    mul_le_mul_of_nonneg_right hxqr hlog9
  have hrVertical :
      0 ≤ (Delta.topLeft.lReal - r.lReal) * Real.log 2 := by
    apply mul_nonneg
    · change 0 ≤ ((Delta.cornerL : ℤ) : ℝ) - ((r.l : ℤ) : ℝ)
      exact_mod_cast (sub_nonneg.mpr hrl)
    · exact hlog2
  have hxjNat : (Delta.topLeft.j : ℕ) ≤ (x.j : ℕ) := by
    exact_mod_cast hxj
  have hrjNat : (Delta.topLeft.j : ℕ) ≤ (r.j : ℕ) := by
    exact_mod_cast hrj
  have hxlLe : x.l ≤ Delta.topLeft.l := by
    simp [TaoSection7Triangle.topLeft, hxl]
  rw [taoSection7SoutheastWeight_eq_coordinates Delta.topLeft x hxjNat
    hxlLe]
  rw [taoSection7SoutheastWeight_eq_coordinates Delta.topLeft r hrjNat hrl]
    at hrWeight
  have hxlReal : x.lReal = Delta.topLeft.lReal := by
    change ((x.l : ℤ) : ℝ) = ((Delta.cornerL : ℤ) : ℝ)
    exact_mod_cast hxl
  rw [hxlReal]
  nlinarith

theorem taoSection7Near_rightColumn_weight_le
    (Delta : TaoSection7Triangle) (q x : TaoSection7Point) {rho : ℝ}
    (hrho : 0 ≤ rho) (hqNear : Delta.Near rho q)
    (hxj : x.j = Delta.cornerJ) (hqx : q.l ≤ x.l)
    (hxl : x.l ≤ Delta.cornerL) :
    taoSection7SoutheastWeight Delta.topLeft x ≤
      Delta.size + Real.log 2 * rho := by
  rcases hqNear with ⟨r, hrMem, hdist⟩
  have hrj : Delta.cornerJ ≤ r.j := hrMem.1
  have hrl : r.l ≤ Delta.cornerL := hrMem.2.1
  have hrWeight :
      taoSection7SoutheastWeight Delta.topLeft r ≤ Delta.size :=
    (taoSection7Triangle_mem_iff_southeastWeight_le Delta r hrj hrl).1 hrMem
  have hcoord := TaoSection7Point.abs_lReal_sub_le_of_distSq_le_sq
    q r hrho hdist
  have hrq : r.lReal - q.lReal ≤ rho := by
    have hneg : -(q.lReal - r.lReal) ≤ rho :=
      (neg_le_abs _).trans hcoord
    linarith
  have hrx : r.lReal - x.lReal ≤ rho := by
    have hqxReal : q.lReal ≤ x.lReal := by
      change ((q.l : ℤ) : ℝ) ≤ ((x.l : ℤ) : ℝ)
      exact_mod_cast hqx
    linarith
  have hlog9 : 0 ≤ Real.log (9 : ℝ) := (Real.log_pos (by norm_num)).le
  have hlog2 : 0 ≤ Real.log (2 : ℝ) := (Real.log_pos (by norm_num)).le
  have hxTerm :
      (r.lReal - x.lReal) * Real.log 2 ≤ rho * Real.log 2 :=
    mul_le_mul_of_nonneg_right hrx hlog2
  have hrHorizontal :
      0 ≤ (r.jReal - Delta.topLeft.jReal) * Real.log 9 := by
    apply mul_nonneg
    · apply sub_nonneg.mpr
      change (((Delta.cornerJ : ℕ) : ℝ)) ≤ (((r.j : ℕ) : ℝ))
      exact_mod_cast hrj
    · exact hlog9
  have hxjNat : (Delta.topLeft.j : ℕ) ≤ (x.j : ℕ) := by
    simp [TaoSection7Triangle.topLeft, hxj]
  have hrjNat : (Delta.topLeft.j : ℕ) ≤ (r.j : ℕ) := by
    exact_mod_cast hrj
  have hxlTop : x.l ≤ Delta.topLeft.l := by
    simpa [TaoSection7Triangle.topLeft] using hxl
  rw [taoSection7SoutheastWeight_eq_coordinates Delta.topLeft x hxjNat hxlTop]
  rw [taoSection7SoutheastWeight_eq_coordinates Delta.topLeft r hrjNat hrl]
    at hrWeight
  have hxjReal : x.jReal = Delta.topLeft.jReal := by
    simp [TaoSection7Point.jReal, TaoSection7Triangle.topLeft, hxj]
  rw [hxjReal]
  nlinarith

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Fourier.Lemma74CanonicalClaimStar
section
namespace Erdos1135

namespace Tao

noncomputable section

theorem taoSection7CanonicalClaimStar_case2
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (p : TaoSection7CanonicalBlackPoint n xi epsilon)
    (q : TaoSection7Point)
    (hqNear :
      (taoSection7CanonicalTriangle hxi hscalar p).Near
        (taoSection7TriangleSeparation epsilon) q)
    (hj :
      (taoSection7CanonicalTopLeftWitness hxi hscalar p).topLeft.j ≤ q.j)
    (hl :
      (taoSection7CanonicalTopLeftWitness hxi hscalar p).topLeft.l < q.l) :
    ¬ taoSection7SourceBlackInDomain n xi epsilon (n / 2) q := by
  intro hqBlack
  let w := taoSection7CanonicalTopLeftWitness hxi hscalar p
  let Delta := taoSection7CanonicalTriangle hxi hscalar p
  let rho := taoSection7TriangleSeparation epsilon
  let theta := taoSection7SourceTheta n xi
  let blue : TaoSection7Point := ⟨q.j, w.topLeft.l + 1⟩
  have hrho : 0 ≤ rho := by
    exact hscalar.separation_one.trans' (by norm_num)
  have hheight := taoSection7Near_height_above_corner_le
    Delta q hrho hqNear
  have hheight' : q.lReal - w.topLeft.lReal ≤ rho := by
    simpa [Delta, taoSection7CanonicalTriangle,
      TaoSection7TopLeftWitness.triangle] using! hheight
  have hblueL : blue.l ≤ q.l := by
    dsimp [blue, w]
    omega
  have hblueWeight :
      taoSection7SoutheastWeight q blue ≤ Real.log 2 * rho := by
    rw [taoSection7SoutheastWeight_eq_coordinates q blue (by simp [blue]) hblueL]
    have hblueJ : blue.jReal = q.jReal := by rfl
    have hblueGap : q.lReal - blue.lReal ≤ rho := by
      dsimp [blue, w, TaoSection7Point.lReal] at hheight' ⊢
      norm_num at hheight' ⊢
      linarith
    have hlog2 : 0 ≤ Real.log (2 : ℝ) := (Real.log_pos (by norm_num)).le
    rw [hblueJ]
    nlinarith [mul_le_mul_of_nonneg_right hblueGap hlog2]
  have hblueWeak : TaoSection7WeakBlack theta blue := by
    exact taoSection7SourceTheta_weakBlack_of_black_southeast
      q blue hqBlack.2 (by simp [blue]) hblueL hblueWeight hscalar.log_two_weak
  have hadj : TaoSection7WeakBlackAdjacency epsilon theta :=
    taoSection7SourceTheta_weakBlackAdjacency n xi epsilon
  let boundary := w.columnTopUp
  have hboundaryWeak : TaoSection7WeakBlack theta boundary := by
    rcases lt_trichotomy (q.j : ℕ) (p.1.j : ℕ) with hleft | heq | hright
    · let m := (p.1.j : ℕ) - (q.j : ℕ)
      have hm : (q.j : ℕ) + m = (p.1.j : ℕ) := by
        dsimp [m]
        omega
      have htarget : blue.rightN m = boundary := by
        apply TaoSection7Point.ext'
        · apply Subtype.ext
          calc
            ((blue.rightN m).j : ℕ) = (blue.j : ℕ) + m :=
              TaoSection7Point.rightN_j blue m
            _ = (boundary.j : ℕ) := by
              dsimp [blue, boundary, TaoSection7TopLeftWitness.columnTopUp]
              exact hm
        · simp [blue, boundary, TaoSection7TopLeftWitness.columnTopUp]
      rw [← htarget]
      apply hadj.propagate_right_rightN blue m hblueWeak
      intro k hk
      let x := (blue.rightN (k + 1)).down
      have hxLeft : w.topLeft.j ≤ x.j := by
        apply hj.trans
        change (q.j : ℕ) ≤ (x.j : ℕ)
        simp [x, blue]
      have hxRight : x.j ≤ p.1.j := by
        change (x.j : ℕ) ≤ (p.1.j : ℕ)
        simp [x, blue]
        dsimp [m] at hk
        omega
      have hxL : x.l = w.topLeft.l := by
        simp [x, blue]
      have hxBlack := w.horizontal_black x hxLeft hxRight hxL
      exact taoSection7Black_to_weak hscalar.epsilon_le_one_hundredth
        (taoSection7SourceBlackInDomain_geometryBlack hxBlack)
    · have hblueEq : blue = boundary := by
        apply TaoSection7Point.ext'
        · apply Subtype.ext
          exact heq
        · rfl
      simpa [hblueEq] using hblueWeak
    · let m := (q.j : ℕ) - (p.1.j : ℕ)
      have hm : (p.1.j : ℕ) + m = (q.j : ℕ) := by
        dsimp [m]
        omega
      have hstart : boundary.rightN m = blue := by
        apply TaoSection7Point.ext'
        · apply Subtype.ext
          calc
            ((boundary.rightN m).j : ℕ) = (boundary.j : ℕ) + m :=
              TaoSection7Point.rightN_j boundary m
            _ = (blue.j : ℕ) := by
              dsimp [boundary, blue, TaoSection7TopLeftWitness.columnTopUp]
              exact hm
        · simp [boundary, blue, TaoSection7TopLeftWitness.columnTopUp]
      apply hadj.propagate_left_rightN boundary m (by simpa [hstart] using hblueWeak)
      intro k hk
      let x := (boundary.rightN k).down
      have hxj : Delta.cornerJ ≤ x.j := by
        change w.topLeft.j ≤ x.j
        apply w.topLeft_j_le.trans
        change (p.1.j : ℕ) ≤ (x.j : ℕ)
        simp [x, boundary, TaoSection7TopLeftWitness.columnTopUp]
      have hxq : x.j ≤ q.j := by
        change (x.j : ℕ) ≤ (q.j : ℕ)
        simp [x, boundary, TaoSection7TopLeftWitness.columnTopUp]
        dsimp [m] at hk
        omega
      have hxL : x.l = Delta.cornerL := by
        simp [x, boundary, Delta, w, taoSection7CanonicalTriangle,
          TaoSection7TopLeftWitness.columnTopUp,
          TaoSection7TopLeftWitness.triangle]
      have hxWeight := taoSection7Near_topRow_weight_le
        Delta q x hrho hqNear hxj hxq hxL
      apply taoSection7Canonical_weakBlack_of_weight_le
        hxi hscalar p x
      · exact_mod_cast hxj
      · simpa [Delta, taoSection7CanonicalTriangle,
          TaoSection7TopLeftWitness.triangle] using le_of_eq hxL
      · simpa [Delta, taoSection7CanonicalTriangle,
          TaoSection7TopLeftWitness.triangle, mul_comm] using! hxWeight
      · simpa [mul_comm] using hscalar.log_nine_weak
  have hcolumnTopBlack :=
    taoSection7SourceBlackInDomain_geometryBlack w.columnTop_black
  have hboundaryGeom : TaoSection7Black epsilon theta boundary := by
    apply hadj.claim_i_down boundary hboundaryWeak
    have hdownEq : boundary.down = w.columnTop := by
      apply TaoSection7Point.ext'
      · rfl
      · simp [boundary, TaoSection7TopLeftWitness.columnTopUp,
          TaoSection7TopLeftWitness.columnTop]
    rw [hdownEq]
    exact hcolumnTopBlack
  have hboundaryRaw : taoSection7SourceBlackPoint n xi epsilon boundary :=
    (taoSection7SourceBlackPoint_iff_geometryBlack n xi epsilon boundary).2
      hboundaryGeom
  apply w.columnTopUp_white
  refine ⟨?_, hboundaryRaw⟩
  simpa [boundary, TaoSection7TopLeftWitness.columnTopUp,
    taoSection7SourcePointInDomain] using p.2.1

theorem taoSection7CanonicalClaimStar_case3
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (p : TaoSection7CanonicalBlackPoint n xi epsilon)
    (q : TaoSection7Point)
    (hqNear :
      (taoSection7CanonicalTriangle hxi hscalar p).Near
        (taoSection7TriangleSeparation epsilon) q)
    (hj : q.j <
      (taoSection7CanonicalTopLeftWitness hxi hscalar p).topLeft.j) :
    ¬ taoSection7SourceBlackInDomain n xi epsilon (n / 2) q := by
  intro hqBlack
  let w := taoSection7CanonicalTopLeftWitness hxi hscalar p
  let Delta := taoSection7CanonicalTriangle hxi hscalar p
  let rho := taoSection7TriangleSeparation epsilon
  let theta := taoSection7SourceTheta n xi
  have hrho : 0 ≤ rho := by
    exact hscalar.separation_one.trans' (by norm_num)
  rcases w.left_boundary_white with hOne | ⟨hjStar, hpredWhite⟩
  · have hqPos := q.j.pos
    have hjNat : (q.j : ℕ) < (w.topLeft.j : ℕ) := by
      exact_mod_cast (show q.j < w.topLeft.j by simpa [w] using hj)
    exact (by omega : False)
  let pred := w.topLeft.left hjStar
  have hpredRight : pred.right = w.topLeft := by
    exact TaoSection7Point.right_left w.topLeft hjStar
  let green : TaoSection7Point := ⟨pred.j, q.l⟩
  have hcornerGap := taoSection7Near_corner_left_gap_le
    Delta q hrho hqNear
  have hcornerGap' : w.topLeft.jReal - q.jReal ≤ rho := by
    simpa [Delta, taoSection7CanonicalTriangle,
      TaoSection7TopLeftWitness.triangle] using! hcornerGap
  have hqGreenJ : (q.j : ℕ) ≤ (green.j : ℕ) := by
    dsimp [green, pred, TaoSection7Point.left]
    have hjNat : (q.j : ℕ) < (w.topLeft.j : ℕ) := by exact_mod_cast hj
    omega
  have hgreenWeight :
      taoSection7SoutheastWeight q green ≤ Real.log 9 * rho := by
    rw [taoSection7SoutheastWeight_eq_coordinates q green hqGreenJ (by rfl)]
    have hgreenL : green.lReal = q.lReal := by rfl
    have hgreenGap : green.jReal - q.jReal ≤ rho := by
      dsimp [green, pred, TaoSection7Point.jReal, TaoSection7Point.left] at hcornerGap' ⊢
      simp at hcornerGap' ⊢
      linarith
    have hlog9 : 0 ≤ Real.log (9 : ℝ) := (Real.log_pos (by norm_num)).le
    rw [hgreenL]
    nlinarith [mul_le_mul_of_nonneg_right hgreenGap hlog9]
  have hgreenWeak : TaoSection7WeakBlack theta green :=
    taoSection7SourceTheta_weakBlack_of_black_southeast
      q green hqBlack.2 hqGreenJ (by rfl) hgreenWeight hscalar.log_nine_weak
  have hadj : TaoSection7WeakBlackAdjacency epsilon theta :=
    taoSection7SourceTheta_weakBlackAdjacency n xi epsilon
  have hpredWeak : TaoSection7WeakBlack theta pred := by
    by_cases hbelow : q.l < w.topLeft.l
    · let m := (w.topLeft.l - q.l).toNat
      have hmCast : (m : ℤ) = w.topLeft.l - q.l := by
        exact Int.toNat_of_nonneg (sub_nonneg.mpr hbelow.le)
      have htarget : green.upN m = pred := by
        apply TaoSection7Point.ext'
        · rfl
        · simp [green, pred, TaoSection7Point.upN, TaoSection7Point.left, hmCast]
      rw [← htarget]
      apply hadj.propagate_up_upN green m hgreenWeak
      intro k hk
      let x := (green.upN (k + 1)).right
      have hxjW : x.j = w.topLeft.j := by
        have h := congrArg (fun z : TaoSection7Point => z.j) hpredRight
        simpa [x, green] using! h
      have hxj : x.j = Delta.cornerJ := by
        simpa [Delta, w, taoSection7CanonicalTriangle,
          TaoSection7TopLeftWitness.triangle] using hxjW
      have hqx : q.l ≤ x.l := by
        dsimp [x, green, TaoSection7Point.upN]
        omega
      have hxl : x.l ≤ Delta.cornerL := by
        have hkLe : k + 1 ≤ m := by omega
        have hkCast : ((k + 1 : ℕ) : ℤ) ≤ (m : ℤ) := by
          exact_mod_cast hkLe
        rw [hmCast] at hkCast
        change x.l ≤ w.topLeft.l
        have hxL : x.l = q.l + ((k + 1 : ℕ) : ℤ) := by
          simp [x, green, TaoSection7Point.upN]
        rw [hxL]
        omega
      have hxWeight := taoSection7Near_rightColumn_weight_le
        Delta q x hrho hqNear hxj hqx hxl
      apply taoSection7Canonical_weakBlack_of_weight_le
        hxi hscalar p x
      · exact_mod_cast hxjW.symm.le
      · simpa [Delta, w, taoSection7CanonicalTriangle,
          TaoSection7TopLeftWitness.triangle] using hxl
      · simpa [Delta, taoSection7CanonicalTriangle,
          TaoSection7TopLeftWitness.triangle, mul_comm] using! hxWeight
      · simpa [mul_comm] using hscalar.log_two_weak
    · have htopLe : w.topLeft.l ≤ q.l := le_of_not_gt hbelow
      have hheight := taoSection7Near_height_above_corner_le
        Delta q hrho hqNear
      have hheight' : q.lReal - w.topLeft.lReal ≤ rho := by
        simpa [Delta, taoSection7CanonicalTriangle,
          TaoSection7TopLeftWitness.triangle] using! hheight
      have hqPredJ : (q.j : ℕ) ≤ (pred.j : ℕ) := by
        exact hqGreenJ
      have hpredWeight :
          taoSection7SoutheastWeight q pred ≤
            (Real.log 9 + Real.log 2) * rho := by
        rw [taoSection7SoutheastWeight_eq_coordinates q pred hqPredJ htopLe]
        have hhorizontal : pred.jReal - q.jReal ≤ rho := by
          dsimp [pred, TaoSection7Point.jReal, TaoSection7Point.left] at hcornerGap' ⊢
          simp at hcornerGap' ⊢
          linarith
        have hvertical : q.lReal - pred.lReal ≤ rho := by
          dsimp [pred]
          simpa using! hheight'
        have hlog9 : 0 ≤ Real.log (9 : ℝ) :=
          (Real.log_pos (by norm_num)).le
        have hlog2 : 0 ≤ Real.log (2 : ℝ) :=
          (Real.log_pos (by norm_num)).le
        nlinarith [mul_le_mul_of_nonneg_right hhorizontal hlog9,
          mul_le_mul_of_nonneg_right hvertical hlog2]
      exact taoSection7SourceTheta_weakBlack_of_black_southeast
        q pred hqBlack.2 hqPredJ htopLe hpredWeight hscalar.combined_weak
  have htopLeftGeom :=
    taoSection7SourceBlackInDomain_geometryBlack w.topLeft_black
  have hpredGeom : TaoSection7Black epsilon theta pred := by
    apply hadj.claim_i_right pred hpredWeak
    simpa [hpredRight] using htopLeftGeom
  have hpredRaw : taoSection7SourceBlackPoint n xi epsilon pred :=
    (taoSection7SourceBlackPoint_iff_geometryBlack n xi epsilon pred).2 hpredGeom
  apply hpredWhite
  refine ⟨?_, hpredRaw⟩
  unfold taoSection7SourcePointInDomain
  have htopLeSource : (w.topLeft.j : ℕ) ≤ (p.1.j : ℕ) := by
    exact_mod_cast w.topLeft_j_le
  have hpredJ : (pred.j : ℕ) = (w.topLeft.j : ℕ) - 1 := by
    rfl
  rw [hpredJ]
  exact (Nat.sub_le _ _).trans (htopLeSource.trans p.2.1)

theorem taoSection7CanonicalTriangle_claimStar
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (p : TaoSection7CanonicalBlackPoint n xi epsilon) :
    (taoSection7CanonicalTriangle hxi hscalar p).ClaimStar
      (taoSection7SourceBlackInDomain n xi epsilon (n / 2))
      (taoSection7TriangleSeparation epsilon) := by
  intro q hqOut hqNear
  let w := taoSection7CanonicalTopLeftWitness hxi hscalar p
  by_cases hj : w.topLeft.j ≤ q.j
  · by_cases hl : q.l ≤ w.topLeft.l
    · intro hqBlack
      have hwhite := taoSection7CanonicalClaimStar_case1
        hxi hscalar p q hqOut hqNear (by
          simpa [w, taoSection7CanonicalTriangle,
            TaoSection7TopLeftWitness.triangle] using hj) (by
          simpa [w, taoSection7CanonicalTriangle,
            TaoSection7TopLeftWitness.triangle] using hl)
      exact
        (taoSection7SourceWhitePoint_iff_not_geometryBlack n xi epsilon q).1
          hwhite (taoSection7SourceBlackInDomain_geometryBlack hqBlack)
    · exact taoSection7CanonicalClaimStar_case2 hxi hscalar p q hqNear hj
        (lt_of_not_ge hl)
  · exact taoSection7CanonicalClaimStar_case3 hxi hscalar p q hqNear
      (lt_of_not_ge hj)

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Fourier.Lemma74CanonicalSourceMem
section
namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Point

@[simp] theorem distSq_right_self (p : TaoSection7Point) :
    p.right.distSq p = 1 := by
  simp [distSq, jReal, lReal, right]

@[simp] theorem distSq_down_self (p : TaoSection7Point) :
    p.down.distSq p = 1 := by
  simp [distSq, jReal, lReal, down]

end TaoSection7Point

namespace TaoSection7Triangle.ClaimStar

theorem black_unitNeighbor_mem
    {black : TaoSection7Point → Prop} {rho : ℝ}
    {Delta : TaoSection7Triangle}
    (hstar : Delta.ClaimStar black rho) (hunit : (1 : ℝ) ≤ rho ^ 2)
    {p q : TaoSection7Point} (hq : Delta.Mem q) (hpblack : black p)
    (hdist : p.distSq q = 1) :
    Delta.Mem p := by
  exact hstar.black_near_mem hpblack ⟨q, hq, hdist.trans_le hunit⟩

theorem mem_of_nat_path
    {black : TaoSection7Point → Prop} {rho : ℝ}
    {Delta : TaoSection7Triangle}
    (hstar : Delta.ClaimStar black rho)
    (path : ℕ → TaoSection7Point) (m : ℕ)
    (hstart : Delta.Mem (path 0))
    (hstep : ∀ k < m,
      black (path (k + 1)) ∧
        (path (k + 1)).distSq (path k) ≤ rho ^ 2) :
    Delta.Mem (path m) := by
  induction m with
  | zero => simpa using hstart
  | succ m ih =>
      have hprev : Delta.Mem (path m) :=
        ih (fun k hk => hstep k (by omega))
      exact hstar.black_near_mem (hstep m (by omega)).1
        ⟨path m, hprev, (hstep m (by omega)).2⟩

end TaoSection7Triangle.ClaimStar

namespace TaoSection7TopLeftWitness

theorem source_mem_of_claimStar
    {black : TaoSection7Point → Prop} {p : TaoSection7Point}
    (w : TaoSection7TopLeftWitness black p) {size rho : ℝ}
    (hsize : 0 ≤ size) (hunit : (1 : ℝ) ≤ rho ^ 2)
    (hstar : (w.triangle size).ClaimStar black rho) :
    (w.triangle size).Mem p := by
  let H := taoSection7SoutheastH w.topLeft p
  let V := taoSection7SoutheastV w.topLeft p
  have hjNat : (w.topLeft.j : ℕ) ≤ (p.j : ℕ) := by
    exact_mod_cast w.topLeft_j_le
  have hVCast : (V : ℤ) = w.topLeft.l - p.l := by
    exact taoSection7SoutheastV_intCast w.topLeft p w.source_l_le_topLeft_l
  have htopMem : (w.triangle size).Mem w.topLeft :=
    w.triangle_topLeft_mem hsize
  have hrowBlack : ∀ k, k ≤ H → black (w.topLeft.rightN k) := by
    intro k hk
    apply w.horizontal_black
    · change (w.topLeft.j : ℕ) ≤ ((w.topLeft.rightN k).j : ℕ)
      simp
    · change ((w.topLeft.rightN k).j : ℕ) ≤ (p.j : ℕ)
      rw [TaoSection7Point.rightN_j]
      dsimp [H, taoSection7SoutheastH] at hk
      omega
    · simp
  have hrowMem : (w.triangle size).Mem (w.topLeft.rightN H) := by
    apply hstar.mem_of_nat_path (fun k => w.topLeft.rightN k) H
    · simpa using htopMem
    · intro k hk
      constructor
      · exact hrowBlack (k + 1) (by omega)
      · rw [TaoSection7Point.rightN_succ]
        simpa using hunit
  have hrowEnd : w.topLeft.rightN H = w.columnTop := by
    apply TaoSection7Point.ext'
    · apply Subtype.ext
      calc
        ((w.topLeft.rightN H).j : ℕ) = (w.topLeft.j : ℕ) + H :=
          TaoSection7Point.rightN_j w.topLeft H
        _ = (w.columnTop.j : ℕ) := by
          dsimp [H, taoSection7SoutheastH, columnTop]
          omega
    · simp [columnTop]
  have hcolumnTopMem : (w.triangle size).Mem w.columnTop := by
    rw [← hrowEnd]
    exact hrowMem
  have hcolumnBlack : ∀ k, k ≤ V → black (w.columnTop.downN k) := by
    intro k hk
    apply w.vertical_black
    · rfl
    · have hkInt : (k : ℤ) ≤ (V : ℤ) := by exact_mod_cast hk
      simp [columnTop, TaoSection7Point.downN]
      omega
    · simp [columnTop, TaoSection7Point.downN]
  have hsourcePathMem : (w.triangle size).Mem (w.columnTop.downN V) := by
    apply hstar.mem_of_nat_path (fun k => w.columnTop.downN k) V
    · simpa using hcolumnTopMem
    · intro k hk
      constructor
      · exact hcolumnBlack (k + 1) (by omega)
      · rw [TaoSection7Point.downN_succ]
        simpa using hunit
  have hsourceEnd : w.columnTop.downN V = p := by
    apply TaoSection7Point.ext'
    · rfl
    · simp [columnTop, TaoSection7Point.downN, hVCast]
  simpa only [hsourceEnd] using hsourcePathMem

end TaoSection7TopLeftWitness

theorem taoSection7CanonicalTriangle_source_mem
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (p : TaoSection7CanonicalBlackPoint n xi epsilon) :
    (taoSection7CanonicalTriangle hxi hscalar p).Mem p.1 := by
  let w := taoSection7CanonicalTopLeftWitness hxi hscalar p
  let size := taoSection7CanonicalTriangleSize hxi hscalar p
  let rho := taoSection7TriangleSeparation epsilon
  have hsize : 0 ≤ size := by
    simpa [size] using taoSection7CanonicalTriangleSize_nonneg hxi hscalar p
  have hunit : (1 : ℝ) ≤ rho ^ 2 := by
    have hrho : 1 ≤ rho := by simpa [rho] using hscalar.separation_one
    nlinarith [sq_nonneg rho]
  have hstar : (w.triangle size).ClaimStar
      (taoSection7SourceBlackInDomain n xi epsilon (n / 2)) rho := by
    simpa [w, size, rho, taoSection7CanonicalTriangle] using
      taoSection7CanonicalTriangle_claimStar hxi hscalar p
  change (w.triangle size).Mem p.1
  exact w.source_mem_of_claimStar hsize hunit hstar

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Fourier.Lemma74CanonicalCoherence
section
namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Triangle

theorem mem_northwest_of_mem
    {Delta : TaoSection7Triangle} {p q : TaoSection7Point}
    (hp : Delta.Mem p)
    (hjLeft : Delta.cornerJ ≤ q.j) (hjRight : q.j ≤ p.j)
    (hlLower : p.l ≤ q.l) (hlUpper : q.l ≤ Delta.cornerL) :
    Delta.Mem q := by
  have hpj : Delta.cornerJ ≤ p.j := hp.1
  have hpl : p.l ≤ Delta.cornerL := hp.2.1
  have hpWeight :
      taoSection7SoutheastWeight Delta.topLeft p ≤ Delta.size :=
    (taoSection7Triangle_mem_iff_southeastWeight_le
      Delta p hpj hpl).1 hp
  have hjReal : q.jReal ≤ p.jReal := by
    change (((q.j : ℕ) : ℝ)) ≤ (((p.j : ℕ) : ℝ))
    exact_mod_cast hjRight
  have hlReal : p.lReal ≤ q.lReal := by
    change ((p.l : ℤ) : ℝ) ≤ ((q.l : ℤ) : ℝ)
    exact_mod_cast hlLower
  have hlog9 : 0 ≤ Real.log (9 : ℝ) := (Real.log_pos (by norm_num)).le
  have hlog2 : 0 ≤ Real.log (2 : ℝ) := (Real.log_pos (by norm_num)).le
  have hjTerm :
      (q.jReal - Delta.topLeft.jReal) * Real.log 9 ≤
        (p.jReal - Delta.topLeft.jReal) * Real.log 9 :=
    mul_le_mul_of_nonneg_right (by linarith) hlog9
  have hlTerm :
      (Delta.topLeft.lReal - q.lReal) * Real.log 2 ≤
        (Delta.topLeft.lReal - p.lReal) * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by linarith) hlog2
  have hqjNat : (Delta.topLeft.j : ℕ) ≤ (q.j : ℕ) := by
    exact_mod_cast hjLeft
  have hpjNat : (Delta.topLeft.j : ℕ) ≤ (p.j : ℕ) := by
    exact_mod_cast hpj
  rw [taoSection7SoutheastWeight_eq_coordinates
      Delta.topLeft p hpjNat hpl] at hpWeight
  apply (taoSection7Triangle_mem_iff_southeastWeight_le
    Delta q hjLeft hlUpper).2
  rw [taoSection7SoutheastWeight_eq_coordinates
    Delta.topLeft q hqjNat hlUpper]
  linarith

theorem not_mem_above_corner
    (Delta : TaoSection7Triangle) (j : ℕ+) :
    ¬ Delta.Mem ⟨j, Delta.cornerL + 1⟩ := by
  intro h
  have := TaoSection7Triangle.mem_height_le h
  simp at this

end TaoSection7Triangle

theorem taoSection7CanonicalLStar_eq_of_mem
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (p q : TaoSection7CanonicalBlackPoint n xi epsilon)
    (hq : (taoSection7CanonicalTriangle hxi hscalar p).Mem q.1) :
    taoSection7CanonicalLStar hxi hscalar q =
      taoSection7CanonicalLStar hxi hscalar p := by
  let Delta := taoSection7CanonicalTriangle hxi hscalar p
  let Lp := taoSection7CanonicalLStar hxi hscalar p
  let rho := taoSection7TriangleSeparation epsilon
  let top : TaoSection7Point := ⟨q.1.j, Lp⟩
  let above : TaoSection7Point := ⟨q.1.j, Lp + 1⟩
  have hcornerL : Delta.cornerL = Lp := by rfl
  have hqLower : q.1.l ≤ Lp := by
    simpa [hcornerL] using! TaoSection7Triangle.mem_height_le hq
  have htopMem : Delta.Mem top := by
    apply TaoSection7Triangle.mem_northwest_of_mem hq
    · simpa [top] using hq.1
    · rfl
    · exact hqLower
    · exact hcornerL.symm.le
  have haboveOut : ¬ Delta.Mem above := by
    simpa [above, hcornerL] using
      TaoSection7Triangle.not_mem_above_corner Delta q.1.j
  have hunit : (1 : ℝ) ≤ rho ^ 2 := by
    have hrho : 1 ≤ rho := by simpa [rho] using hscalar.separation_one
    nlinarith [sq_nonneg rho]
  have hstar : Delta.ClaimStar
      (taoSection7SourceBlackInDomain n xi epsilon (n / 2)) rho := by
    simpa [Delta, rho] using
      taoSection7CanonicalTriangle_claimStar hxi hscalar p
  have haboveDist : above.distSq top = 1 := by
    simp [above, top, TaoSection7Point.distSq,
      TaoSection7Point.jReal, TaoSection7Point.lReal]
  have haboveNotDomain :
      ¬ taoSection7SourceBlackInDomain n xi epsilon (n / 2) above := by
    intro haboveBlack
    have haboveMem := hstar.black_unitNeighbor_mem hunit htopMem
      haboveBlack haboveDist
    exact haboveOut haboveMem
  have haboveDomain : taoSection7SourcePointInDomain (n / 2) above := by
    simpa [above, taoSection7SourcePointInDomain] using q.2.1
  have haboveWhite : taoSection7SourceWhitePoint n xi epsilon above := by
    apply (taoSection7SourceWhitePoint_iff_not_geometryBlack
      n xi epsilon above).2
    intro haboveGeom
    apply haboveNotDomain
    exact ⟨haboveDomain,
      (taoSection7SourceBlackPoint_iff_geometryBlack
        n xi epsilon above).2 haboveGeom⟩
  have hblackOn := taoSection7CanonicalTriangle_blackOn hxi hscalar p
  have hvertical : ∀ r : TaoSection7Point,
      r.j = q.1.j → q.1.l ≤ r.l → r.l ≤ Lp →
        taoSection7SourceBlackPoint n xi epsilon r := by
    intro r hrj hrl hru
    have hrMem : Delta.Mem r := by
      apply TaoSection7Triangle.mem_northwest_of_mem hq
      · simpa [hrj] using hq.1
      · simp [hrj]
      · exact hrl
      · simpa [hcornerL] using! hru
    exact (hblackOn r (by simpa [Delta] using hrMem)).2
  have hunique := taoSection7CanonicalLStar_unique
    hxi hscalar q Lp hqLower hvertical (by simpa [above] using haboveWhite)
  exact hunique.symm

theorem taoSection7CanonicalJStart_eq_of_mem
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (p q : TaoSection7CanonicalBlackPoint n xi epsilon)
    (hq : (taoSection7CanonicalTriangle hxi hscalar p).Mem q.1) :
    taoSection7CanonicalJStart hxi hscalar q =
      taoSection7CanonicalJStart hxi hscalar p := by
  let Delta := taoSection7CanonicalTriangle hxi hscalar p
  let Lp := taoSection7CanonicalLStar hxi hscalar p
  let Lq := taoSection7CanonicalLStar hxi hscalar q
  let a := taoSection7CanonicalJStart hxi hscalar p
  let black := taoSection7SourceBlackInDomain n xi epsilon (n / 2)
  have hL : Lq = Lp := by
    simpa [Lq, Lp] using taoSection7CanonicalLStar_eq_of_mem
      hxi hscalar p q hq
  have hcornerL : Delta.cornerL = Lp := by rfl
  have hcornerJNat : (Delta.cornerJ : ℕ) = a := by rfl
  have haPos : 1 ≤ a := by
    exact (taoSection7CanonicalJStart_spec hxi hscalar p).1
  have haEnd : a ≤ (q.1.j : ℕ) := by
    have hcorner := hq.1
    exact_mod_cast (show Delta.cornerJ ≤ q.1.j from hcorner)
  have hqLower : q.1.l ≤ Lp := by
    simpa [hcornerL] using! TaoSection7Triangle.mem_height_le hq
  have hsuffix : taoSection7BlackSuffix black q.1.j Lq a := by
    intro r hleft hright
    let x : TaoSection7Point := ⟨r, Lq⟩
    have hxMem : Delta.Mem x := by
      apply TaoSection7Triangle.mem_northwest_of_mem hq
      · change Delta.cornerJ ≤ r
        exact_mod_cast (show a ≤ (r : ℕ) from hleft)
      · exact hright
      · dsimp [x]
        rw [hL]
        exact hqLower
      · dsimp [x]
        rw [hL, hcornerL]
    have hblackOn := taoSection7CanonicalTriangle_blackOn hxi hscalar p
    exact hblackOn x (by simpa [Delta] using hxMem)
  have hboundary : a = 1 ∨
      ∃ h : 1 < a, ¬ black ⟨⟨a - 1, by omega⟩, Lq⟩ := by
    rcases taoSection7CanonicalJStart_boundary hxi hscalar p with hOne | hpred
    · exact Or.inl hOne
    · right
      rcases hpred with ⟨h, hnot⟩
      refine ⟨h, ?_⟩
      simpa [black, a, Lq, hL, Lp] using hnot
  have hqEnd := taoSection7CanonicalLStar_blackInDomain hxi hscalar q
  have hunique := taoSection7TerminalBlackRunStart_unique
    black q.1.j Lq hqEnd a haPos haEnd hsuffix hboundary
  have hcanon : a = taoSection7CanonicalJStart hxi hscalar q := by
    simpa [taoSection7CanonicalJStart, black, Lq] using hunique
  exact hcanon.symm

theorem taoSection7CanonicalJStar_eq_of_mem
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (p q : TaoSection7CanonicalBlackPoint n xi epsilon)
    (hq : (taoSection7CanonicalTriangle hxi hscalar p).Mem q.1) :
    taoSection7CanonicalJStar hxi hscalar q =
      taoSection7CanonicalJStar hxi hscalar p := by
  apply Subtype.ext
  exact taoSection7CanonicalJStart_eq_of_mem hxi hscalar p q hq

theorem taoSection7CanonicalTopLeft_eq_of_mem
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (p q : TaoSection7CanonicalBlackPoint n xi epsilon)
    (hq : (taoSection7CanonicalTriangle hxi hscalar p).Mem q.1) :
    (taoSection7CanonicalTopLeftWitness hxi hscalar q).topLeft =
      (taoSection7CanonicalTopLeftWitness hxi hscalar p).topLeft := by
  apply TaoSection7Point.ext'
  · simpa [taoSection7CanonicalTopLeftWitness] using
      taoSection7CanonicalJStar_eq_of_mem hxi hscalar p q hq
  · simpa [taoSection7CanonicalTopLeftWitness] using
      taoSection7CanonicalLStar_eq_of_mem hxi hscalar p q hq

theorem taoSection7CanonicalTriangle_eq_of_mem
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (p q : TaoSection7CanonicalBlackPoint n xi epsilon)
    (hq : (taoSection7CanonicalTriangle hxi hscalar p).Mem q.1) :
    taoSection7CanonicalTriangle hxi hscalar q =
      taoSection7CanonicalTriangle hxi hscalar p := by
  have htop := taoSection7CanonicalTopLeft_eq_of_mem hxi hscalar p q hq
  have hsize : taoSection7CanonicalTriangleSize hxi hscalar q =
      taoSection7CanonicalTriangleSize hxi hscalar p := by
    unfold taoSection7CanonicalTriangleSize
    rw [htop]
  unfold taoSection7CanonicalTriangle TaoSection7TopLeftWitness.triangle
  congr 1
  · exact congrArg (fun x : TaoSection7Point => x.j) htop
  · exact congrArg (fun x : TaoSection7Point => x.l) htop

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Fourier.Lemma74CanonicalFamily
section
namespace Erdos1135

namespace Tao

noncomputable section

def taoSection7CanonicalTriangleFamily
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon) :
    Set TaoSection7Triangle :=
  Set.range (taoSection7CanonicalTriangle hxi hscalar)

theorem taoSection7CanonicalTriangleFamily_eq_of_common_mem
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    {Delta Gamma : TaoSection7Triangle}
    (hDelta : Delta ∈ taoSection7CanonicalTriangleFamily hxi hscalar)
    (hGamma : Gamma ∈ taoSection7CanonicalTriangleFamily hxi hscalar)
    {r : TaoSection7Point} (hrDelta : Delta.Mem r) (hrGamma : Gamma.Mem r) :
    Delta = Gamma := by
  rcases hDelta with ⟨p, rfl⟩
  rcases hGamma with ⟨q, rfl⟩
  let s : TaoSection7CanonicalBlackPoint n xi epsilon :=
    ⟨r, taoSection7CanonicalTriangle_blackOn hxi hscalar p r hrDelta⟩
  have hsP := taoSection7CanonicalTriangle_eq_of_mem hxi hscalar p s (by
    simpa [s] using hrDelta)
  have hsQ := taoSection7CanonicalTriangle_eq_of_mem hxi hscalar q s (by
    simpa [s] using hrGamma)
  exact hsP.symm.trans hsQ

theorem taoSection7CanonicalTriangleFamily_pairwiseDisjoint
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon) :
    TaoSection7TriangleFamilyPairwiseDisjoint
      (taoSection7CanonicalTriangleFamily hxi hscalar) := by
  intro Delta Gamma hDelta hGamma hne r hrDelta hrGamma
  exact hne (taoSection7CanonicalTriangleFamily_eq_of_common_mem
    hxi hscalar hDelta hGamma hrDelta hrGamma)

theorem taoSection7CanonicalTriangleFamily_cover
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon) :
    TaoSection7TriangleFamilyCoverBlack
      (taoSection7SourceBlackInDomain n xi epsilon (n / 2))
      (taoSection7CanonicalTriangleFamily hxi hscalar) := by
  intro r
  constructor
  · intro hr
    let p : TaoSection7CanonicalBlackPoint n xi epsilon := ⟨r, hr⟩
    exact ⟨taoSection7CanonicalTriangle hxi hscalar p, ⟨p, rfl⟩,
      taoSection7CanonicalTriangle_source_mem hxi hscalar p⟩
  · rintro ⟨Delta, ⟨p, rfl⟩, hr⟩
    exact taoSection7CanonicalTriangle_blackOn hxi hscalar p r hr

theorem TaoSection7TriangleFamilyCoverBlack.blackOn
    {black : TaoSection7Point → Prop} {family : Set TaoSection7Triangle}
    (hcover : TaoSection7TriangleFamilyCoverBlack black family) :
    TaoSection7TriangleFamilyBlackOn black family := by
  intro Delta hDelta p hp
  exact (hcover p).2 ⟨Delta, hDelta, hp⟩

theorem taoSection7CanonicalTriangleFamily_claimStar
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon) :
    TaoSection7TriangleFamilyClaimStar
      (taoSection7SourceBlackInDomain n xi epsilon (n / 2))
      (taoSection7TriangleSeparation epsilon)
      (taoSection7CanonicalTriangleFamily hxi hscalar) := by
  rintro Delta ⟨p, rfl⟩
  exact taoSection7CanonicalTriangle_claimStar hxi hscalar p

theorem taoSection7CanonicalTriangleFamily_rightEdge
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon) :
    TaoSection7TriangleFamilyRightEdgeInStrip
      (taoSection7TriangleRightBound n epsilon)
      (taoSection7CanonicalTriangleFamily hxi hscalar) := by
  rintro Delta ⟨p, rfl⟩
  exact taoSection7CanonicalTriangle_rightEdge hxi hscalar p

theorem taoSection7CanonicalTriangleFamily_inStrip
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon) :
    TaoSection7TriangleFamilyInStrip
      (taoSection7TriangleRightBound n epsilon)
      (taoSection7CanonicalTriangleFamily hxi hscalar) := by
  rintro Delta ⟨p, rfl⟩ q hq
  change q.jReal ≤ taoSection7TriangleRightBound n epsilon
  exact (taoSection7CanonicalTriangle_member_jReal_le_rightEdge
    hxi hscalar p hq).trans
      (taoSection7CanonicalTriangle_rightEdge hxi hscalar p)

theorem taoSection7TriangleRightBound_le_natHalf
    {n : ℕ} {epsilon : ℝ}
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon) :
    taoSection7TriangleRightBound n epsilon ≤ ((n / 2 : ℕ) : ℝ) := by
  have hmod : n % 2 < 2 := Nat.mod_lt n (by omega)
  have hdecomp : n % 2 + 2 * (n / 2) = n := Nat.mod_add_div n 2
  have hnat : n ≤ 2 * (n / 2) + 1 := by omega
  have hcast : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast hnat
  unfold taoSection7TriangleRightBound
  have hrho := hscalar.separation_one
  linarith

theorem taoSection7CanonicalTriangleFamily_floorRightEdge
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon) :
    TaoSection7TriangleFamilyRightEdgeInStrip ((n / 2 : ℕ) : ℝ)
      (taoSection7CanonicalTriangleFamily hxi hscalar) := by
  intro Delta hDelta
  exact (taoSection7CanonicalTriangleFamily_rightEdge
    hxi hscalar hDelta).trans (taoSection7TriangleRightBound_le_natHalf hscalar)

theorem taoSection7CanonicalTriangleFamily_separated
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon) :
    TaoSection7TriangleFamilySeparatedBy
      (taoSection7TriangleSeparation epsilon)
      (taoSection7CanonicalTriangleFamily hxi hscalar) :=
  TaoSection7TriangleFamilySeparatedBy.of_claimStar
    (taoSection7CanonicalTriangleFamily_claimStar hxi hscalar)
    (taoSection7CanonicalTriangleFamily_cover hxi hscalar).blackOn
    (taoSection7CanonicalTriangleFamily_pairwiseDisjoint hxi hscalar)

structure TaoSection7CanonicalFamilyPacket
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon) : Prop where
  cover : TaoSection7TriangleFamilyCoverBlack
    (taoSection7SourceBlackInDomain n xi epsilon (n / 2))
    (taoSection7CanonicalTriangleFamily hxi hscalar)
  pairwiseDisjoint : TaoSection7TriangleFamilyPairwiseDisjoint
    (taoSection7CanonicalTriangleFamily hxi hscalar)
  claimStar : TaoSection7TriangleFamilyClaimStar
    (taoSection7SourceBlackInDomain n xi epsilon (n / 2))
    (taoSection7TriangleSeparation epsilon)
    (taoSection7CanonicalTriangleFamily hxi hscalar)
  rightEdge : TaoSection7TriangleFamilyRightEdgeInStrip
    (taoSection7TriangleRightBound n epsilon)
    (taoSection7CanonicalTriangleFamily hxi hscalar)
  inStrip : TaoSection7TriangleFamilyInStrip
    (taoSection7TriangleRightBound n epsilon)
    (taoSection7CanonicalTriangleFamily hxi hscalar)
  floorRightEdge : TaoSection7TriangleFamilyRightEdgeInStrip ((n / 2 : ℕ) : ℝ)
    (taoSection7CanonicalTriangleFamily hxi hscalar)
  separated : TaoSection7TriangleFamilySeparatedBy
    (taoSection7TriangleSeparation epsilon)
    (taoSection7CanonicalTriangleFamily hxi hscalar)

theorem taoSection7CanonicalFamilyPacket
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon) :
    TaoSection7CanonicalFamilyPacket hxi hscalar where
  cover := taoSection7CanonicalTriangleFamily_cover hxi hscalar
  pairwiseDisjoint := taoSection7CanonicalTriangleFamily_pairwiseDisjoint hxi hscalar
  claimStar := taoSection7CanonicalTriangleFamily_claimStar hxi hscalar
  rightEdge := taoSection7CanonicalTriangleFamily_rightEdge hxi hscalar
  inStrip := taoSection7CanonicalTriangleFamily_inStrip hxi hscalar
  floorRightEdge := taoSection7CanonicalTriangleFamily_floorRightEdge hxi hscalar
  separated := taoSection7CanonicalTriangleFamily_separated hxi hscalar

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Prop78Boundary
section
namespace Erdos1135

namespace Tao

theorem taoSection7QmBoundary_toPoint_sourceDomain
    {J m : ℕ} {p : TaoSection7RenewalPoint}
    (hboundary : taoSection7QmBoundary J m p) :
    taoSection7SourcePointInDomain J p.toPoint := by
  unfold taoSection7SourcePointInDomain taoSection7QmBoundary at *
  simp [TaoSection7RenewalPoint.toPoint]
  omega

noncomputable def taoSection7Prop78BoundaryThreshold (m : ℕ) : ℝ :=
  (m : ℝ) / (Real.log (m : ℝ)) ^ 2

noncomputable def taoSection7Prop78NearTop
    (m : ℕ) (Δ : TaoSection7Triangle) (p : TaoSection7Point) : Prop :=
  ((Δ.verticalDepth p : ℤ) : ℝ) ≤ taoSection7Prop78BoundaryThreshold m

noncomputable def taoSection7Prop78FarBelowTop
    (m : ℕ) (Δ : TaoSection7Triangle) (p : TaoSection7Point) : Prop :=
  taoSection7Prop78BoundaryThreshold m < ((Δ.verticalDepth p : ℤ) : ℝ)

theorem taoSection7Prop78NearTop_or_FarBelowTop
    (m : ℕ) (Δ : TaoSection7Triangle) (p : TaoSection7Point) :
    taoSection7Prop78NearTop m Δ p ∨
      taoSection7Prop78FarBelowTop m Δ p := by
  unfold taoSection7Prop78NearTop taoSection7Prop78FarBelowTop
  exact le_or_gt _ _

noncomputable def TaoSection7QmBoundaryNearTop
    (threshold : ℝ) (family : Set TaoSection7Triangle)
    (p : TaoSection7RenewalPoint) : Prop :=
  ∃ Δ ∈ family, Δ.Mem p.toPoint ∧
    ((Δ.verticalDepth p.toPoint : ℤ) : ℝ) ≤ threshold

noncomputable def TaoSection7QmBoundaryFarBelow
    (threshold : ℝ) (family : Set TaoSection7Triangle)
    (p : TaoSection7RenewalPoint) : Prop :=
  ∃ Δ ∈ family, Δ.Mem p.toPoint ∧
    threshold < ((Δ.verticalDepth p.toPoint : ℤ) : ℝ)

theorem taoSection7SourceTriangleCover_renewalPoint_of_qmBoundary_not_cutoffWhite
    {n J m : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    {family : Set TaoSection7Triangle}
    (hcover : TaoSection7TriangleFamilyCoverBlack
      (taoSection7SourceBlackInDomain n xi epsilon J) family)
    {p : TaoSection7RenewalPoint}
    (hboundary : taoSection7QmBoundary J m p)
    (hnotWhite : ¬ taoSection7SourceWhiteRenewal
      (taoSection7SourceWhiteWCutoff n xi epsilon J) p) :
    ∃ Δ ∈ family, Δ.Mem p.toPoint :=
  taoSection7SourceTriangleCover_renewalPoint_of_not_cutoffWhite hcover
    (taoSection7QmBoundary_toPoint_sourceDomain hboundary) hnotWhite

theorem taoSection7QmBoundary_partition_of_source_triangle_cover_concrete
    {n J m : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    {family : Set TaoSection7Triangle}
    (hcover : TaoSection7TriangleFamilyCoverBlack
      (taoSection7SourceBlackInDomain n xi epsilon J) family)
    {p : TaoSection7RenewalPoint}
    (hboundary : taoSection7QmBoundary J m p) :
    taoSection7SourceWhiteRenewal
        (taoSection7SourceWhiteWCutoff n xi epsilon J) p ∨
      TaoSection7QmBoundaryNearTop
        (taoSection7Prop78BoundaryThreshold m) family p ∨
        TaoSection7QmBoundaryFarBelow
          (taoSection7Prop78BoundaryThreshold m) family p := by
  classical
  by_cases hwhite :
      taoSection7SourceWhiteRenewal
        (taoSection7SourceWhiteWCutoff n xi epsilon J) p
  · exact Or.inl hwhite
  · right
    rcases taoSection7SourceTriangleCover_renewalPoint_of_qmBoundary_not_cutoffWhite
        hcover hboundary hwhite with ⟨Δ, hΔ, hpΔ⟩
    rcases taoSection7Prop78NearTop_or_FarBelowTop m Δ p.toPoint with hnear | hfar
    · left
      exact ⟨Δ, hΔ, hpΔ, hnear⟩
    · right
      exact ⟨Δ, hΔ, hpΔ, hfar⟩

theorem taoSection7QmBoundaryAtCutoff_partition_of_source_triangle_cover_concrete
    {n m : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    {family : Set TaoSection7Triangle}
    (hcover : TaoSection7TriangleFamilyCoverBlack
      (taoSection7SourceBlackInDomain n xi epsilon (n / 2)) family)
    {p : TaoSection7RenewalPoint}
    (hboundary : taoSection7QmBoundary (n / 2) m p) :
    taoSection7SourceActualW n xi epsilon p ∨
      TaoSection7QmBoundaryNearTop
        (taoSection7Prop78BoundaryThreshold m) family p ∨
        TaoSection7QmBoundaryFarBelow
          (taoSection7Prop78BoundaryThreshold m) family p := by
  simpa [taoSection7SourceActualW] using
    (taoSection7QmBoundary_partition_of_source_triangle_cover_concrete
    (n := n) (J := n / 2) (m := m) (xi := xi) (epsilon := epsilon)
    (family := family) hcover hboundary)

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Prop78Threshold
section
namespace Erdos1135

namespace Tao

structure TaoSection7Prop78Threshold
    (A : ℕ) (epsilon : ℝ) (C : ℕ) : Prop where
  lowerThreshold_le : taoSection7Prop78LowerThreshold ≤ C

theorem taoSection7Prop78LowerThreshold_le_of_threshold
    {A C : ℕ} {epsilon : ℝ}
    (hC : TaoSection7Prop78Threshold A epsilon C) :
    taoSection7Prop78LowerThreshold ≤ C :=
  hC.lowerThreshold_le

theorem taoSection7Prop78Threshold_to_lowerThreshold
    {A C m : ℕ} {epsilon : ℝ}
    (hC : TaoSection7Prop78Threshold A epsilon C)
    (hm_low : C ≤ m) :
    taoSection7Prop78LowerThreshold ≤ m :=
  le_trans (taoSection7Prop78LowerThreshold_le_of_threshold hC) hm_low

theorem taoSection7Prop78_boundary741
    {n A C m : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hC : TaoSection7Prop78Threshold A epsilon C)
    (hm_low : C ≤ m)
    (hm_hi : m ≤ n / 2)
    (hboundary741 : ∀ p : TaoSection7RenewalPoint,
      taoSection7QmBoundary (n / 2) m p →
        taoSection7SourceActualQ n xi epsilon p ≤
          ((m : ℝ) ^ A)⁻¹ *
            taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon) :
    ∀ p : TaoSection7RenewalPoint,
      taoSection7QmBoundary (n / 2) m p →
        taoSection7SourceActualQ n xi epsilon p ≤
          ((m : ℝ) ^ A)⁻¹ *
            taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon := by
  have _hm_local : taoSection7Prop78LowerThreshold ≤ m :=
    taoSection7Prop78Threshold_to_lowerThreshold hC hm_low
  have _hm_hi : m ≤ n / 2 := hm_hi
  intro p hp
  exact hboundary741 p hp

theorem taoSection7_prop78_monotonicity_740
    {n A C m : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon)
    (hC : TaoSection7Prop78Threshold A epsilon C)
    (hm_low : C ≤ m)
    (hm_hi : m ≤ n / 2)
    (hboundary741 : ∀ p : TaoSection7RenewalPoint,
      taoSection7QmBoundary (n / 2) m p →
        taoSection7SourceActualQ n xi epsilon p ≤
          ((m : ℝ) ^ A)⁻¹ *
            taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon) :
    taoSection7SourceActualQmAtCutoff n A m xi epsilon ≤
      taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon := by
  exact taoSection7SourceProp78Monotonicity
    (n := n) (A := A) (m := m) (xi := xi) (epsilon := epsilon)
    hepsilon
    (taoSection7Prop78Threshold_to_lowerThreshold hC hm_low)
    hm_hi
    (taoSection7Prop78_boundary741
      (n := n) (A := A) (C := C) (m := m)
      (xi := xi) (epsilon := epsilon)
      hC hm_low hm_hi hboundary741)

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Prop78CaseAssembly
section
namespace Erdos1135

namespace Tao

structure TaoSection7Prop78BoundaryCaseBounds
    (n A m : ℕ) (xi : ZMod (3 ^ n)) (epsilon : ℝ)
    (family : Set TaoSection7Triangle) : Prop where
  cutoffWhite :
    ∀ p : TaoSection7RenewalPoint,
      taoSection7QmBoundary (n / 2) m p →
        taoSection7SourceActualW n xi epsilon p →
          taoSection7SourceActualQ n xi epsilon p ≤
            ((m : ℝ) ^ A)⁻¹ *
              taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon
  nearTop :
    ∀ p : TaoSection7RenewalPoint,
      taoSection7QmBoundary (n / 2) m p →
        TaoSection7QmBoundaryNearTop
          (taoSection7Prop78BoundaryThreshold m) family p →
          taoSection7SourceActualQ n xi epsilon p ≤
            ((m : ℝ) ^ A)⁻¹ *
              taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon
  farBelow :
    ∀ p : TaoSection7RenewalPoint,
      taoSection7QmBoundary (n / 2) m p →
        TaoSection7QmBoundaryFarBelow
          (taoSection7Prop78BoundaryThreshold m) family p →
          taoSection7SourceActualQ n xi epsilon p ≤
            ((m : ℝ) ^ A)⁻¹ *
              taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon

theorem taoSection7Prop78_boundary741_of_caseBounds
    {n A m : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    {family : Set TaoSection7Triangle}
    (hcover : TaoSection7TriangleFamilyCoverBlack
      (taoSection7SourceBlackInDomain n xi epsilon (n / 2)) family)
    (hcases :
      TaoSection7Prop78BoundaryCaseBounds n A m xi epsilon family) :
    ∀ p : TaoSection7RenewalPoint,
      taoSection7QmBoundary (n / 2) m p →
        taoSection7SourceActualQ n xi epsilon p ≤
          ((m : ℝ) ^ A)⁻¹ *
            taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon := by
  intro p hp
  rcases taoSection7QmBoundaryAtCutoff_partition_of_source_triangle_cover_concrete
      (n := n) (m := m) (xi := xi) (epsilon := epsilon)
      (family := family) hcover hp with hwhite | hsplit
  · exact hcases.cutoffWhite p hp hwhite
  · rcases hsplit with hnear | hfar
    · exact hcases.nearTop p hp hnear
    · exact hcases.farBelow p hp hfar

theorem taoSection7_prop78_monotonicity_740_of_caseBounds
    {n A C m : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    {family : Set TaoSection7Triangle}
    (hepsilon : 0 ≤ epsilon)
    (hC : TaoSection7Prop78Threshold A epsilon C)
    (hm_low : C ≤ m)
    (hm_hi : m ≤ n / 2)
    (hcover : TaoSection7TriangleFamilyCoverBlack
      (taoSection7SourceBlackInDomain n xi epsilon (n / 2)) family)
    (hcases :
      TaoSection7Prop78BoundaryCaseBounds n A m xi epsilon family) :
    taoSection7SourceActualQmAtCutoff n A m xi epsilon ≤
      taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon := by
  exact taoSection7_prop78_monotonicity_740
    (n := n) (A := A) (C := C) (m := m) (xi := xi)
    (epsilon := epsilon) hepsilon hC hm_low hm_hi
    (taoSection7Prop78_boundary741_of_caseBounds
      (n := n) (A := A) (m := m) (xi := xi) (epsilon := epsilon)
      (family := family) hcover hcases)

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Prop78ActiveCover
section
namespace Erdos1135

namespace Tao

structure TaoSection7Prop78ActiveCoverData
    (n : ℕ) (xi : ZMod (3 ^ n)) (epsilon : ℝ) where
  family : Set TaoSection7Triangle
  cover :
    TaoSection7TriangleFamilyCoverBlack
      (taoSection7SourceBlackInDomain n xi epsilon (n / 2)) family
  pairwiseDisjoint :
    TaoSection7TriangleFamilyPairwiseDisjoint family
  rightEdge :
    TaoSection7TriangleFamilyRightEdgeInStrip ((n / 2 : ℕ) : ℝ) family
  separated :
    TaoSection7TriangleFamilySeparatedBy
      (taoSection7TriangleSeparation epsilon) family

namespace TaoSection7Prop78ActiveCoverData

noncomputable def of_canonical
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon) :
    TaoSection7Prop78ActiveCoverData n xi epsilon := by
  let packet := taoSection7CanonicalFamilyPacket hxi hscalar
  exact
    { family := taoSection7CanonicalTriangleFamily hxi hscalar
      cover := packet.cover
      pairwiseDisjoint := packet.pairwiseDisjoint
      rightEdge := packet.floorRightEdge
      separated := packet.separated }

end TaoSection7Prop78ActiveCoverData

theorem taoSection7_prop78_monotonicity_740_of_activeCover_caseBounds
    {n A C m : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon)
    (hC : TaoSection7Prop78Threshold A epsilon C)
    (hm_low : C ≤ m)
    (hm_hi : m ≤ n / 2)
    (hactive : TaoSection7Prop78ActiveCoverData n xi epsilon)
    (hcases :
      TaoSection7Prop78BoundaryCaseBounds
        n A m xi epsilon hactive.family) :
    taoSection7SourceActualQmAtCutoff n A m xi epsilon ≤
      taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon :=
  taoSection7_prop78_monotonicity_740_of_caseBounds
    (n := n) (A := A) (C := C) (m := m) (xi := xi)
    (epsilon := epsilon) (family := hactive.family)
    hepsilon hC hm_low hm_hi hactive.cover hcases

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Prop78Case1White
section
open scoped BigOperators

namespace Erdos1135

namespace Tao

theorem taoSection7QmBoundary_add_hold_tail_prev
    {J m : ℕ} {p h : TaoSection7RenewalPoint}
    (hp : taoSection7QmBoundary J m p) :
    taoSection7QmTail J (m - 1) (p + h) := by
  unfold taoSection7QmBoundary taoSection7QmTail at *
  simp only [TaoSection7RenewalPoint.add_j, PNat.add_coe] at *
  have hh : 1 ≤ (h.j : ℕ) := h.j.2
  omega

theorem taoSection7QDistanceToCutoff_add_hold_of_boundary
    {J m : ℕ} {p h : TaoSection7RenewalPoint}
    (hp : taoSection7QmBoundary J m p) :
    taoSection7QDistanceToCutoff J (p + h) =
      max (m - (h.j : ℕ)) 1 := by
  unfold taoSection7QDistanceToCutoff taoSection7QmBoundary at *
  simp only [TaoSection7RenewalPoint.add_j, PNat.add_coe] at *
  congr 1
  omega

theorem taoSection7QmWeightedValue_le_sourceQm
    {J A k : ℕ} {Q : TaoSection7Q} {p : TaoSection7RenewalPoint}
    (hbdd : BddAbove (taoSection7QmValueSet J A Q k))
    (hp : taoSection7QmTail J k p) :
    taoSection7QmWeightedValue J A Q p ≤
      taoSection7SourceQm J A Q k := by
  unfold taoSection7SourceQm
  exact le_csSup hbdd ⟨p, hp, rfl⟩

theorem taoSection7Case1InvPow_nonneg (A m : ℕ) (r : ℕ+) :
    0 ≤ taoSection7Case1InvPow A m r := by
  unfold taoSection7Case1InvPow
  positivity

theorem taoSection7Case1InvPow_le_one (A m : ℕ) (r : ℕ+) :
    taoSection7Case1InvPow A m r ≤ 1 := by
  unfold taoSection7Case1InvPow
  apply pow_le_one₀ (by positivity)
  exact inv_le_one_of_one_le₀ (by
    exact_mod_cast (le_max_right (m - (r : ℕ)) 1))

theorem taoSection7SourceActualQ_add_hold_le_case1InvPow_mul_qmPrev
    {n A m : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon)
    {p : TaoSection7RenewalPoint}
    (hp : taoSection7QmBoundary (n / 2) m p)
    (h : TaoSection7RenewalPoint) :
    taoSection7SourceActualQ n xi epsilon (p + h) ≤
      taoSection7Case1InvPow A m h.j *
        taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon := by
  have htail := taoSection7QmBoundary_add_hold_tail_prev hp (h := h)
  have hbdd := taoSection7QmValueSet_bddAbove_of_bounded01
    (J := n / 2) (A := A) (m := m - 1)
    (Q := taoSection7SourceActualQ n xi epsilon)
    (taoSection7SourceActualQ_bounded01
      (n := n) (xi := xi) hepsilon)
  have hw := taoSection7QmWeightedValue_le_sourceQm
    (J := n / 2) (A := A) (k := m - 1)
    (Q := taoSection7SourceActualQ n xi epsilon)
    hbdd htail
  unfold taoSection7QmWeightedValue at hw
  rw [taoSection7QDistanceToCutoff_add_hold_of_boundary hp] at hw
  have hw' :
      ((max (m - (h.j : ℕ)) 1 : ℕ) : ℝ) ^ A *
          taoSection7SourceActualQ n xi epsilon (p + h) ≤
        taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon := by
    simpa [taoSection7SourceActualQmAtCutoff,
      taoSection7SourceActualQm] using hw
  let d : ℕ := max (m - (h.j : ℕ)) 1
  have hd : 0 < (d : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
  have hdne : (d : ℝ) ^ A ≠ 0 := ne_of_gt (pow_pos hd A)
  have hwd :
      (d : ℝ) ^ A * taoSection7SourceActualQ n xi epsilon (p + h) ≤
        taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon := by
    simpa [d] using hw'
  change taoSection7SourceActualQ n xi epsilon (p + h) ≤
    (((d : ℝ)⁻¹) ^ A) *
      taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon
  calc
    taoSection7SourceActualQ n xi epsilon (p + h) =
        (((d : ℝ) ^ A)⁻¹) *
          ((d : ℝ) ^ A * taoSection7SourceActualQ n xi epsilon (p + h)) := by
      field_simp [hdne]
    _ ≤ (((d : ℝ) ^ A)⁻¹) *
        taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon := by
      exact mul_le_mul_of_nonneg_left hwd (by positivity)
    _ = (((d : ℝ)⁻¹) ^ A) *
        taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon := by
      rw [inv_pow]

theorem taoSection7HoldExpectationFull_case1InvPow_j_eq
    (A m : ℕ) :
    taoSection7HoldExpectationFull
        (fun h => taoSection7Case1InvPow A m h.j) =
      taoSection7Case1InvPowMoment A m := by
  have htransport := pmf_map_weighted_tsum_toReal_eq_of_bounded01
    taoSection7HoldPMF (fun h : TaoSection7RenewalPoint => h.j)
    (taoSection7Case1InvPow A m)
    (taoSection7Case1InvPow_nonneg A m)
    (taoSection7Case1InvPow_le_one A m)
  have hmap := taoSection7HoldPMF_map_j_eq_geom4PNat_checked
  unfold taoSection7HoldPMF_map_j_eq_geom4PNat at hmap
  rw [hmap] at htransport
  unfold taoSection7HoldExpectationFull taoSection7Case1InvPowMoment
  exact htransport.2.2.symm

theorem taoSection7HoldExpectationFull_shiftedActualQ_le_case1Moment_mul_qmPrev
    {n A m : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon)
    {p : TaoSection7RenewalPoint}
    (hp : taoSection7QmBoundary (n / 2) m p) :
    taoSection7HoldExpectationFull
        (fun h => taoSection7SourceActualQ n xi epsilon (p + h)) ≤
      taoSection7Case1InvPowMoment A m *
        taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon := by
  let B := taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon
  have hQ := taoSection7SourceActualQ_bounded01
    (n := n) (xi := xi) hepsilon
  have hsLeft : Summable fun h : TaoSection7RenewalPoint =>
      (taoSection7HoldPMF h).toReal *
        taoSection7SourceActualQ n xi epsilon (p + h) :=
    taoSection7HoldExpectationFull_summable_of_bounded01
      (fun h => (hQ (p + h)).1) (fun h => (hQ (p + h)).2)
  have htransport := pmf_map_weighted_tsum_toReal_eq_of_bounded01
    taoSection7HoldPMF (fun h : TaoSection7RenewalPoint => h.j)
    (taoSection7Case1InvPow A m)
    (taoSection7Case1InvPow_nonneg A m)
    (taoSection7Case1InvPow_le_one A m)
  have hsInv : Summable fun h : TaoSection7RenewalPoint =>
      (taoSection7HoldPMF h).toReal * taoSection7Case1InvPow A m h.j :=
    htransport.2.1
  have hsRight : Summable fun h : TaoSection7RenewalPoint =>
      (taoSection7HoldPMF h).toReal *
        (taoSection7Case1InvPow A m h.j * B) := by
    exact (hsInv.mul_right B).congr (fun h => by ring)
  have hpoint : ∀ h : TaoSection7RenewalPoint,
      (taoSection7HoldPMF h).toReal *
          taoSection7SourceActualQ n xi epsilon (p + h) ≤
        (taoSection7HoldPMF h).toReal *
          (taoSection7Case1InvPow A m h.j * B) := by
    intro h
    exact mul_le_mul_of_nonneg_left
      (taoSection7SourceActualQ_add_hold_le_case1InvPow_mul_qmPrev
        hepsilon hp h) ENNReal.toReal_nonneg
  unfold taoSection7HoldExpectationFull
  calc
    (∑' h : TaoSection7RenewalPoint,
      (taoSection7HoldPMF h).toReal *
        taoSection7SourceActualQ n xi epsilon (p + h)) ≤
        ∑' h : TaoSection7RenewalPoint,
          (taoSection7HoldPMF h).toReal *
            (taoSection7Case1InvPow A m h.j * B) :=
      hsLeft.tsum_le_tsum hpoint hsRight
    _ = (∑' h : TaoSection7RenewalPoint,
        (taoSection7HoldPMF h).toReal *
          taoSection7Case1InvPow A m h.j) * B := by
      calc
        _ = ∑' h : TaoSection7RenewalPoint,
            ((taoSection7HoldPMF h).toReal *
              taoSection7Case1InvPow A m h.j) * B := by
          apply tsum_congr
          intro h
          ring
        _ = _ := tsum_mul_right
    _ = taoSection7Case1InvPowMoment A m * B := by
      have hid := taoSection7HoldExpectationFull_case1InvPow_j_eq A m
      unfold taoSection7HoldExpectationFull at hid
      rw [hid]

theorem taoSection7Prop78_case1_cutoffWhite_of_halfContraction
    {n A m : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) (_hm : 2 ≤ m)
    {p : TaoSection7RenewalPoint}
    (hp : taoSection7QmBoundary (n / 2) m p)
    (hwhite : taoSection7SourceActualW n xi epsilon p)
    (hcontract :
      Real.exp (-(epsilon ^ 3)) * taoSection7Case1InvPowMoment A m ≤
        Real.exp (-(epsilon ^ 3 / 2)) * ((m : ℝ)⁻¹ ^ A)) :
    taoSection7SourceActualQ n xi epsilon p ≤
      Real.exp (-(epsilon ^ 3 / 2)) * ((m : ℝ) ^ A)⁻¹ *
        taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon := by
  have hB : 0 ≤ taoSection7SourceActualQmAtCutoff
      n A (m - 1) xi epsilon :=
    taoSection7SourceActualQmAtCutoff_nonneg hepsilon
  rw [taoSection7SourceActualQ_fullHoldQRecursion hepsilon p]
  unfold taoSection7FullHoldQRecursionRHS
  rw [show taoSection7QWhiteFactor epsilon
      (taoSection7SourceActualW n xi epsilon) p =
        Real.exp (-(epsilon ^ 3)) by
    simp [taoSection7QWhiteFactor, hwhite]]
  calc
    Real.exp (-(epsilon ^ 3)) *
        taoSection7HoldExpectationFull
          (fun h => taoSection7SourceActualQ n xi epsilon (p + h)) ≤
      Real.exp (-(epsilon ^ 3)) *
        (taoSection7Case1InvPowMoment A m *
          taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon) := by
      gcongr
      exact taoSection7HoldExpectationFull_shiftedActualQ_le_case1Moment_mul_qmPrev
        hepsilon hp
    _ = (Real.exp (-(epsilon ^ 3)) *
        taoSection7Case1InvPowMoment A m) *
          taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon := by ring
    _ ≤ (Real.exp (-(epsilon ^ 3 / 2)) * ((m : ℝ)⁻¹ ^ A)) *
        taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon :=
      mul_le_mul_of_nonneg_right hcontract hB
    _ = Real.exp (-(epsilon ^ 3 / 2)) * ((m : ℝ) ^ A)⁻¹ *
        taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon := by
      rw [inv_pow]

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.HoldListHorizontalMoment
section
open scoped BigOperators

namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Lemma77

private noncomputable def pmfENNExpectation
    {alpha : Type*} (p : PMF alpha) (F : alpha → ENNReal) : ENNReal :=
  ∑' x, p x * F x

private theorem pmfENNExpectation_map
    {alpha beta : Type*} (p : PMF alpha) (f : alpha → beta)
    (G : beta → ENNReal) :
    pmfENNExpectation (p.map f) G =
      pmfENNExpectation p (G ∘ f) := by
  classical
  unfold pmfENNExpectation
  calc
    (∑' y, (p.map f) y * G y) =
        ∑' y, (∑' x, if y = f x then p x else 0) * G y := by
      apply tsum_congr
      intro y
      rw [PMF.map_apply]
    _ = ∑' y, ∑' x, (if y = f x then p x else 0) * G y := by
      apply tsum_congr
      intro y
      rw [ENNReal.tsum_mul_right]
    _ = ∑' x, ∑' y, (if y = f x then p x else 0) * G y := by
      rw [tsum_comm]
    _ = ∑' x, p x * G (f x) := by
      apply tsum_congr
      intro x
      rw [tsum_eq_single (f x)]
      · simp
      · intro y hy
        simp [hy]
    _ = ∑' x, p x * (G ∘ f) x := by rfl

private theorem pmfENNExpectation_bind
    {alpha beta : Type*} (p : PMF alpha) (q : alpha → PMF beta)
    (G : beta → ENNReal) :
    pmfENNExpectation (p.bind q) G =
      ∑' x, p x * pmfENNExpectation (q x) G := by
  classical
  unfold pmfENNExpectation
  calc
    (∑' y, (p.bind q) y * G y) =
        ∑' y, (∑' x, p x * q x y) * G y := by
      apply tsum_congr
      intro y
      rw [PMF.bind_apply]
    _ = ∑' y, ∑' x, (p x * q x y) * G y := by
      apply tsum_congr
      intro y
      rw [ENNReal.tsum_mul_right]
    _ = ∑' x, ∑' y, (p x * q x y) * G y := by
      rw [tsum_comm]
    _ = ∑' x, p x * ∑' y, q x y * G y := by
      apply tsum_congr
      intro x
      calc
        (∑' y, (p x * q x y) * G y) =
            ∑' y, p x * (q x y * G y) := by
          apply tsum_congr
          intro y
          ac_rfl
        _ = p x * ∑' y, q x y * G y := ENNReal.tsum_mul_left

theorem taoSection7HoldPMF_horizontalExpMoment_ennreal
    {t : ℝ} (hadm : 3 * Real.exp t < 4) :
    (∑' h : TaoSection7RenewalPoint,
      taoSection7HoldPMF h *
        ENNReal.ofReal (Real.exp (t * ((h.j : ℕ) : ℝ)))) =
      ENNReal.ofReal (taoSection7Geom4ExpMoment t) := by
  let W : ℕ+ → ENNReal := fun r =>
    ENNReal.ofReal (Real.exp (t * ((r : ℕ) : ℝ)))
  have hmap := taoSection7HoldPMF_map_j_eq_geom4PNat_checked
  unfold taoSection7HoldPMF_map_j_eq_geom4PNat at hmap
  calc
    (∑' h : TaoSection7RenewalPoint,
        taoSection7HoldPMF h *
          ENNReal.ofReal (Real.exp (t * ((h.j : ℕ) : ℝ)))) =
        pmfENNExpectation taoSection7HoldPMF (W ∘ fun h => h.j) := by
      rfl
    _ = pmfENNExpectation (taoSection7HoldPMF.map fun h => h.j) W :=
      (pmfENNExpectation_map taoSection7HoldPMF (fun h => h.j) W).symm
    _ = pmfENNExpectation geom4PNat W := by rw [hmap]
    _ = ENNReal.ofReal (taoSection7Geom4ExpMoment t) := by
      unfold pmfENNExpectation taoSection7Geom4ExpMoment W
      rw [ENNReal.ofReal_tsum_of_nonneg]
      · apply tsum_congr
        intro r
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (PMF.apply_ne_top geom4PNat r)]
      · intro r
        exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
      · exact summable_geom4PNat_mul_exp hadm

set_option maxHeartbeats 1200000 in
private theorem horizontalExpWeight_cons
    (t : ℝ) (N : ℕ) (h : TaoSection7RenewalPoint)
    (hs : List TaoSection7RenewalPoint) :
    ENNReal.ofReal
        (Real.exp (t *
          (lemma77HoldPrefixHorizontalDelta (N + 1) (h :: hs) : ℝ))) =
      ENNReal.ofReal (Real.exp (t * ((h.j : ℕ) : ℝ))) *
        ENNReal.ofReal
          (Real.exp (t * (lemma77HoldPrefixHorizontalDelta N hs : ℝ))) := by
  rw [show
    (lemma77HoldPrefixHorizontalDelta (N + 1) (h :: hs) : ℝ) =
      ((h.j : ℕ) : ℝ) +
        (lemma77HoldPrefixHorizontalDelta N hs : ℝ) by
      simp [lemma77HoldPrefixHorizontalDelta]]
  rw [mul_add, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le]

set_option maxHeartbeats 1200000 in
theorem taoSection7HoldListPMF_horizontalExpMoment_ennreal
    (N : ℕ) {t : ℝ} (hadm : 3 * Real.exp t < 4) :
    (∑' hs : List TaoSection7RenewalPoint,
      taoSection7HoldListPMF N hs *
        ENNReal.ofReal
          (Real.exp
            (t * (lemma77HoldPrefixHorizontalDelta N hs : ℝ)))) =
      ENNReal.ofReal (taoSection7Geom4ExpMoment t) ^ N := by
  induction N with
  | zero =>
      rw [tsum_eq_single []]
      · simp [taoSection7HoldListPMF, lemma77HoldPrefixHorizontalDelta]
      · intro hs hne
        simp [taoSection7HoldListPMF, hne]
  | succ N ih =>
      let W : List TaoSection7RenewalPoint → ENNReal := fun hs =>
        ENNReal.ofReal
          (Real.exp
            (t * (lemma77HoldPrefixHorizontalDelta (N + 1) hs : ℝ)))
      let WT : List TaoSection7RenewalPoint → ENNReal := fun hs =>
        ENNReal.ofReal
          (Real.exp (t * (lemma77HoldPrefixHorizontalDelta N hs : ℝ)))
      calc
        (∑' hs : List TaoSection7RenewalPoint,
            taoSection7HoldListPMF (N + 1) hs * W hs) =
            pmfENNExpectation
              (taoSection7HoldPMF.bind fun h =>
                (taoSection7HoldListPMF N).map fun hs => h :: hs) W := by
          rfl
        _ = ∑' h, taoSection7HoldPMF h *
            pmfENNExpectation
              ((taoSection7HoldListPMF N).map fun hs => h :: hs) W :=
          pmfENNExpectation_bind _ _ _
        _ = ∑' h, taoSection7HoldPMF h *
            pmfENNExpectation (taoSection7HoldListPMF N)
              (W ∘ fun hs => h :: hs) := by
          apply tsum_congr
          intro h
          rw [pmfENNExpectation_map]
        _ = ∑' h, taoSection7HoldPMF h *
            (ENNReal.ofReal (Real.exp (t * ((h.j : ℕ) : ℝ))) *
              pmfENNExpectation (taoSection7HoldListPMF N) WT) := by
          apply tsum_congr
          intro h
          apply congrArg (fun z : ENNReal => taoSection7HoldPMF h * z)
          unfold pmfENNExpectation
          calc
            (∑' hs, taoSection7HoldListPMF N hs *
                (W ∘ fun hs => h :: hs) hs) =
                ∑' hs, taoSection7HoldListPMF N hs *
                  (ENNReal.ofReal (Real.exp (t * ((h.j : ℕ) : ℝ))) *
                    WT hs) := by
              apply tsum_congr
              intro hs
              dsimp only [Function.comp_apply, W, WT]
              rw [horizontalExpWeight_cons]
            _ = ENNReal.ofReal (Real.exp (t * ((h.j : ℕ) : ℝ))) *
                ∑' hs, taoSection7HoldListPMF N hs * WT hs := by
              calc
                (∑' hs, taoSection7HoldListPMF N hs *
                    (ENNReal.ofReal (Real.exp (t * ((h.j : ℕ) : ℝ))) *
                      WT hs)) =
                    ∑' hs, ENNReal.ofReal
                      (Real.exp (t * ((h.j : ℕ) : ℝ))) *
                        (taoSection7HoldListPMF N hs * WT hs) := by
                  apply tsum_congr
                  intro hs
                  ac_rfl
                _ = ENNReal.ofReal (Real.exp (t * ((h.j : ℕ) : ℝ))) *
                    ∑' hs, taoSection7HoldListPMF N hs * WT hs :=
                  ENNReal.tsum_mul_left
        _ = (∑' h, taoSection7HoldPMF h *
              ENNReal.ofReal (Real.exp (t * ((h.j : ℕ) : ℝ)))) *
            pmfENNExpectation (taoSection7HoldListPMF N) WT := by
          calc
            (∑' h, taoSection7HoldPMF h *
                (ENNReal.ofReal (Real.exp (t * ((h.j : ℕ) : ℝ))) *
                  pmfENNExpectation (taoSection7HoldListPMF N) WT)) =
                ∑' h, (taoSection7HoldPMF h *
                  ENNReal.ofReal (Real.exp (t * ((h.j : ℕ) : ℝ)))) *
                    pmfENNExpectation (taoSection7HoldListPMF N) WT := by
              apply tsum_congr
              intro h
              ac_rfl
            _ = (∑' h, taoSection7HoldPMF h *
                  ENNReal.ofReal (Real.exp (t * ((h.j : ℕ) : ℝ)))) *
                pmfENNExpectation (taoSection7HoldListPMF N) WT :=
              ENNReal.tsum_mul_right
        _ = ENNReal.ofReal (taoSection7Geom4ExpMoment t) *
            (ENNReal.ofReal (taoSection7Geom4ExpMoment t) ^ N) := by
          rw [taoSection7HoldPMF_horizontalExpMoment_ennreal hadm]
          rw [show pmfENNExpectation (taoSection7HoldListPMF N) WT =
              ENNReal.ofReal (taoSection7Geom4ExpMoment t) ^ N by
            simpa [pmfENNExpectation, WT] using ih]
        _ = ENNReal.ofReal (taoSection7Geom4ExpMoment t) ^ (N + 1) := by
          rw [pow_succ']

theorem taoSection7Geom4ExpMoment_nonneg (t : ℝ) :
    0 ≤ taoSection7Geom4ExpMoment t := by
  unfold taoSection7Geom4ExpMoment
  exact tsum_nonneg fun r =>
    mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le

theorem taoSection7HoldListPMF_horizontalExpMoment
    (N : ℕ) {t : ℝ} (hadm : 3 * Real.exp t < 4) :
    Summable (fun hs : List TaoSection7RenewalPoint =>
      (taoSection7HoldListPMF N hs).toReal *
        Real.exp
          (t * (lemma77HoldPrefixHorizontalDelta N hs : ℝ))) ∧
    (∑' hs : List TaoSection7RenewalPoint,
      (taoSection7HoldListPMF N hs).toReal *
        Real.exp
          (t * (lemma77HoldPrefixHorizontalDelta N hs : ℝ))) =
      taoSection7Geom4ExpMoment t ^ N := by
  let g : List TaoSection7RenewalPoint → ENNReal := fun hs =>
    taoSection7HoldListPMF N hs *
      ENNReal.ofReal
        (Real.exp (t * (lemma77HoldPrefixHorizontalDelta N hs : ℝ)))
  have hnative := taoSection7HoldListPMF_horizontalExpMoment_ennreal N hadm
  have hfinite : (∑' hs, g hs) ≠ ⊤ := by
    rw [show (∑' hs, g hs) =
      ENNReal.ofReal (taoSection7Geom4ExpMoment t) ^ N by
        simpa [g] using hnative]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hsumToReal : Summable fun hs => (g hs).toReal :=
    ENNReal.summable_toReal hfinite
  have hterm : ∀ hs,
      (taoSection7HoldListPMF N hs).toReal *
          Real.exp (t * (lemma77HoldPrefixHorizontalDelta N hs : ℝ)) =
        (g hs).toReal := by
    intro hs
    simp [g, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hsum := hsumToReal.congr fun hs => (hterm hs).symm
  refine ⟨hsum, ?_⟩
  calc
    (∑' hs : List TaoSection7RenewalPoint,
        (taoSection7HoldListPMF N hs).toReal *
          Real.exp
            (t * (lemma77HoldPrefixHorizontalDelta N hs : ℝ))) =
        ∑' hs, (g hs).toReal := tsum_congr hterm
    _ = (∑' hs, g hs).toReal := by
      rw [ENNReal.tsum_toReal_eq]
      intro hs
      exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top
    _ = (ENNReal.ofReal (taoSection7Geom4ExpMoment t) ^ N).toReal := by
      rw [show (∑' hs, g hs) =
        ENNReal.ofReal (taoSection7Geom4ExpMoment t) ^ N by
          simpa [g] using hnative]
    _ = taoSection7Geom4ExpMoment t ^ N := by
      rw [ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (taoSection7Geom4ExpMoment_nonneg t)]

end TaoSection7Lemma77

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.CanonicalFirstPassageExpMoment
section
open scoped BigOperators

namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Lemma77

open TaoSection7Case3SourceStoppingRun.Lemma79TailExpectation

def lemma77CanonicalStoppedEndpoint
    (start : TaoSection7RenewalPoint) (s : ℕ)
    (full : List TaoSection7RenewalPoint) : ℕ × ℤ :=
  lemma77EndpointOfPrefix start
    (full.take (lemma79VerticalFirstPassageCut start s full))

theorem lemma77CanonicalFirstPassageEndpointPMF_eq_holdList_map
    (start : TaoSection7RenewalPoint) (s : ℕ) :
    lemma77CanonicalFirstPassageEndpointPMF start s =
      (taoSection7HoldListPMF (s + 1)).map
        (lemma77CanonicalStoppedEndpoint start s) := by
  unfold lemma77CanonicalFirstPassageEndpointPMF
    lemma77CanonicalFirstPassagePrefixPMF
    lemma77CanonicalStoppedEndpoint
  rw [PMF.map_comp]
  rw [← taoSection7HoldSourcePrefixListPMF_map_holdPoint_eq (s + 1)]
  rw [PMF.map_comp]
  rfl

theorem lemma77HoldPrefixHorizontalDelta_take_le
    (K : ℕ) (full : List TaoSection7RenewalPoint) :
    lemma77HoldPrefixHorizontalDelta (full.take K).length (full.take K) ≤
      lemma77HoldPrefixHorizontalDelta full.length full := by
  induction full generalizing K with
  | nil => simp [lemma77HoldPrefixHorizontalDelta]
  | cons h hs ih =>
      cases K with
      | zero => simp [lemma77HoldPrefixHorizontalDelta]
      | succ K =>
          have htail := ih K
          simp [lemma77HoldPrefixHorizontalDelta] at htail ⊢
          omega

theorem lemma77CanonicalStoppedEndpoint_fst_le_fullHorizontalDelta
    (start : TaoSection7RenewalPoint) (s : ℕ)
    (full : List TaoSection7RenewalPoint) :
    (lemma77CanonicalStoppedEndpoint start s full).1 ≤
      lemma77HoldPrefixHorizontalDelta full.length full := by
  unfold lemma77CanonicalStoppedEndpoint lemma77EndpointOfPrefix
  rw [lemma77HoldPrefixIncrement_eq_horizontalDelta]
  exact lemma77HoldPrefixHorizontalDelta_take_le _ _

theorem lemma77CanonicalFirstPassageEndpointPMF_horizontalExpMoment_le
    (start : TaoSection7RenewalPoint) (s : ℕ) {t : ℝ}
    (ht : 0 ≤ t) (hadm : 3 * Real.exp t < 4) :
    Summable (fun x : ℕ × ℤ =>
      (lemma77CanonicalFirstPassageEndpointPMF start s x).toReal *
        Real.exp (t * (x.1 : ℝ))) ∧
    (∑' x : ℕ × ℤ,
      (lemma77CanonicalFirstPassageEndpointPMF start s x).toReal *
        Real.exp (t * (x.1 : ℝ))) ≤
      taoSection7Geom4ExpMoment t ^ (s + 1) := by
  let p := taoSection7HoldListPMF (s + 1)
  let f := lemma77CanonicalStoppedEndpoint start s
  let W : ℕ × ℤ → ℝ := fun x => Real.exp (t * (x.1 : ℝ))
  let fullWeight : List TaoSection7RenewalPoint → ℝ := fun full =>
    Real.exp
      (t * (lemma77HoldPrefixHorizontalDelta (s + 1) full : ℝ))
  have hmaster :=
    taoSection7HoldListPMF_horizontalExpMoment (s + 1) hadm
  have hpoint : ∀ full : List TaoSection7RenewalPoint,
      (p full).toReal * W (f full) ≤
        (p full).toReal * fullWeight full := by
    intro full
    by_cases hlen : full.length = s + 1
    · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ ht
      have hdelta :=
        lemma77CanonicalStoppedEndpoint_fst_le_fullHorizontalDelta
          start s full
      rw [hlen] at hdelta
      exact_mod_cast hdelta
    · have hzero : p full = 0 := by
        exact taoSection7HoldListPMF_apply_eq_zero_of_length_ne
          (s + 1) full hlen
      simp [hzero]
  have hmaster' : Summable fun full =>
      (p full).toReal * fullWeight full := by
    simpa [p, fullWeight] using hmaster.1
  have hstopped : Summable fun full =>
      (p full).toReal * W (f full) :=
    Summable.of_nonneg_of_le
      (fun full => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
      hpoint hmaster'
  have hstopped_le :
      (∑' full, (p full).toReal * W (f full)) ≤
        taoSection7Geom4ExpMoment t ^ (s + 1) := by
    calc
      (∑' full, (p full).toReal * W (f full)) ≤
          ∑' full, (p full).toReal * fullWeight full :=
        hstopped.tsum_le_tsum hpoint hmaster'
      _ = taoSection7Geom4ExpMoment t ^ (s + 1) := by
        simpa [p, fullWeight] using hmaster.2
  have hfinite :
      ((∑' full, p full * ENNReal.ofReal (W (f full))) : ENNReal) ≠ ⊤ := by
    have heq :
        (∑' full, p full * ENNReal.ofReal (W (f full))) =
          ∑' full, ENNReal.ofReal ((p full).toReal * W (f full)) := by
      apply tsum_congr
      intro full
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (PMF.apply_ne_top p full)]
    rw [heq]
    exact hstopped.tsum_ofReal_ne_top
  have htransport := pmf_map_weighted_tsum_toReal_eq_of_finite
    p f W (fun _ => (Real.exp_pos _).le) hfinite
  rw [lemma77CanonicalFirstPassageEndpointPMF_eq_holdList_map start s]
  have hsumEq :
      (∑' x, ((p.map f) x).toReal * W x) =
        ∑' full, (p full).toReal * W (f full) := htransport.2.2
  exact ⟨by simpa [p, f, W] using htransport.1,
    hsumEq.trans_le hstopped_le⟩

end TaoSection7Lemma77

end

end Tao

end Erdos1135
end
