import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part005
import Conjectures.Erdos.P99.Part014

/-!
Port of HAClinton/erdos99-lean (v1.2.0, commit 9b6fb00edb36e2997ea757fab97ef02ad00e53ec)
Copyright 2026 Hunter Clinton. Licensed under the Apache License, Version 2.0.
Includes files from factory-ahmet-demirbas/erdos99-reduction (commit 6ac62e9, Apache-2.0),
which adapts Naveen18888/Erdos-99-Partial (commit d2bab08, Apache-2.0) and a lemma by
sanchan in lefttosolve2/open-math-agents (Apache-2.0).
Statement matches google-deepmind/formal-conjectures ErdosProblems/99 (commit 9097e2f,
Apache-2.0) and the frozen Goldbach task L-erdos-p99.
Adaptations: bundled and split for file-size and file-count limits, comments stripped,
inline FC99 defs, scoped limit options, instance fields exposed directly, root-prefixed
declarations placed at root scope, add-prefixed continuation lines joined, module-local
helper names disambiguated. Mathematical content unchanged.
-/

section -- Reduction.Core01#s2
section ContactFaces
open scoped BigOperators Real
open EstablishedExternalResults Set
noncomputable section
open Classical
namespace Erdos99
def cVerts (X : Finset Plane) : Finset ℂ := X.image toC
def cUnitEdges (X : Finset Plane) : Finset (Sym2 ℂ) := unitPairs (cVerts X)
def hullSideEdges (X : Finset Plane) : Finset (Sym2 ℂ) :=
  (ccwHullSides X).image (fun p => s(toC p.1, toC p.2))
def augEdges (X : Finset Plane) : Finset (Sym2 ℂ) := cUnitEdges X ∪ hullSideEdges X
def boundedFaces (V : Finset ℂ) (E : Finset (Sym2 ℂ)) : Set (Set ℂ) :=
  {F ∈ faces V E | Bornology.IsBounded F}
def contactFaces (X : Finset Plane) : Set (Set ℂ) := boundedFaces (cVerts X) (cUnitEdges X)
def faceSize (X : Finset Plane) (F : Set ℂ) : ℕ := (bdryEdges (cUnitEdges X) F).card
def faceCount (X : Finset Plane) (k : ℕ) : ℕ := {F ∈ contactFaces X | faceSize X F = k}.ncard
def rhombusFaces (X : Finset Plane) : Set (Set ℂ) := {F ∈ contactFaces X | faceSize X F = 4}
def exceptionalFaces (X : Finset Plane) : Set (Set ℂ) := {F ∈ contactFaces X | 5 ≤ faceSize X F}
def numExceptional (X : Finset Plane) : ℕ := (exceptionalFaces X).ncard
def numPentagons (X : Finset Plane) : ℕ := faceCount X 5
def numHexagons (X : Finset Plane) : ℕ := faceCount X 6
def faceExcess (X : Finset Plane) : ℕ := ∑ᶠ F ∈ exceptionalFaces X, (faceSize X F - 4)
def augFaces (X : Finset Plane) : Set (Set ℂ) := boundedFaces (cVerts X) (augEdges X)
def IsCap (X : Finset Plane) (v w : Plane) (F : Set ℂ) : Prop :=
  F ∈ augFaces X ∧ s(toC v, toC w) ∈ bdryEdges (augEdges X) F
def returnLength (X : Finset Plane) (v w : Plane) : ℕ :=
  if dist v w = 1 then 1 else
    if h : ∃ F, IsCap X v w F then (bdryEdges (augEdges X) h.choose).card - 1 else 0
def hullReturns (X : Finset Plane) (j : ℕ) : ℕ :=
  ((ccwHullSides X).filter (fun p => returnLength X p.1 p.2 = j)).card
def numUnitHullSides (X : Finset Plane) : ℕ := (unitHullSides X).card
def returnExcess (X : Finset Plane) : ℕ := ∑ p ∈ ccwHullSides X, (returnLength X p.1 p.2 - 2)
def outerWalkLength (X : Finset Plane) : ℕ := ∑ p ∈ ccwHullSides X, returnLength X p.1 p.2
def lockingDefect (X : Finset Plane) : ℤ :=
  (numUnitHullSides X : ℤ) - faceExcess X - returnExcess X
lemma returnLength_of_dist_eq_one {X : Finset Plane} {v w : Plane} (h : dist v w = 1) :
    returnLength X v w = 1 := by
  simp [returnLength, h]
lemma hullReturns_one {X : Finset Plane}
    (h2 : ∀ p ∈ ccwHullSides X, dist p.1 p.2 ≠ 1 → 2 ≤ returnLength X p.1 p.2) :
    hullReturns X 1 = numUnitHullSides X := by
  unfold hullReturns numUnitHullSides unitHullSides
  congr 1
  refine Finset.filter_congr (fun p hp => ?_)
  constructor
  · intro h
    by_contra hd
    have := h2 p hp hd
    omega
  · intro h; exact returnLength_of_dist_eq_one h
lemma outerWalkLength_eq {X : Finset Plane}
    (h2 : ∀ p ∈ ccwHullSides X, dist p.1 p.2 ≠ 1 → 2 ≤ returnLength X p.1 p.2) :
    (outerWalkLength X : ℤ) =
      2 * (ccwHullSides X).card - numUnitHullSides X + returnExcess X := by
  have key : ∀ p ∈ ccwHullSides X, (returnLength X p.1 p.2 : ℤ) =
      2 - (if dist p.1 p.2 = 1 then 1 else 0) + ((returnLength X p.1 p.2 - 2 : ℕ) : ℤ) := by
    intro p hp
    by_cases hd : dist p.1 p.2 = 1
    · simp [returnLength_of_dist_eq_one hd, hd]
    · have := h2 p hp hd
      simp only [hd, if_false]
      push_cast [this]
      ring
  unfold outerWalkLength returnExcess numUnitHullSides unitHullSides
  push_cast
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.card_filter]
  push_cast
  simp [mul_comm]
end Erdos99
end
end ContactFaces
section RhombusFaces
open scoped BigOperators Real
open EstablishedExternalResults Set Complex
noncomputable section
open Classical
namespace Erdos99
lemma rhombus_normal {a b c d : ℂ} (hab : dist a b = 1) (hbc : dist b c = 1) (hcd : dist c d = 1)
    (hda : dist d a = 1) (hac : a ≠ c) (hbd : b ≠ d) :
    ∃ t : ℝ, t ≠ 0 ∧ b = (a + c) / 2 + (I * t) * ((a - c) / 2) ∧
      d = (a + c) / 2 - (I * t) * ((a - c) / 2) := by
  set m := (a + c) / 2
  set u := (a - c) / 2
  have hu : u ≠ 0 := by
    intro h; apply hac; have : a - c = 0 := by linear_combination 2 * h
    exact sub_eq_zero.1 this
  set ζb := (b - m) / u
  set ζd := (d - m) / u
  have eb : b = m + ζb * u := by simp [ζb]; field_simp; ring
  have ed : d = m + ζd * u := by simp [ζd]; field_simp; ring
  have ea : a = m + u := by simp [m, u]; ring
  have ec : c = m - u := by simp [m, u]; ring
  have nsq : ∀ x y : ℂ, dist x y = 1 → normSq (x - y) = 1 := by
    intro x y h
    rw [dist_eq] at h
    rw [← Complex.sq_norm, h]; norm_num
  have h1 := nsq _ _ hab
  have h2 := nsq _ _ hbc
  have h3 := nsq _ _ hcd
  have h4 := nsq _ _ hda
  rw [ea, eb] at h1
  rw [eb, ec] at h2
  rw [ec, ed] at h3
  rw [ed, ea] at h4
  have r1 : m + u - (m + ζb * u) = (1 - ζb) * u := by ring
  have r2 : m + ζb * u - (m - u) = (ζb + 1) * u := by ring
  have r3 : m - u - (m + ζd * u) = (-1 - ζd) * u := by ring
  have r4 : m + ζd * u - (m + u) = (ζd - 1) * u := by ring
  rw [r1, map_mul] at h1
  rw [r2, map_mul] at h2
  rw [r3, map_mul] at h3
  rw [r4, map_mul] at h4
  have hU : 0 < normSq u := normSq_pos.2 hu
  simp only [normSq_apply, sub_re, sub_im, one_re, one_im, add_re, add_im, neg_re,
    neg_im] at h1 h2 h3 h4
  set U := u.re * u.re + u.im * u.im
  have hU' : 0 < U := by simpa [normSq_apply] using hU
  have hbre : ζb.re = 0 := by
    have : 4 * ζb.re * U = 0 := by linear_combination h2 - h1
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have hdre : ζd.re = 0 := by
    have : 4 * ζd.re * U = 0 := by linear_combination h3 - h4
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have hsq : ζb.im ^ 2 = ζd.im ^ 2 := by
    rw [hbre] at h1; rw [hdre] at h4
    have : (ζb.im ^ 2 - ζd.im ^ 2) * U = 0 := by linear_combination h1 - h4
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have hne : ζb.im ≠ ζd.im := by
    intro h; apply hbd; rw [eb, ed]; congr 2; exact Complex.ext (by rw [hbre, hdre]) h
  have hdim : ζd.im = -ζb.im := by
    have : (ζb.im - ζd.im) * (ζb.im + ζd.im) = 0 := by linear_combination hsq
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (by linarith) hne
    · linarith
  refine ⟨ζb.im, fun h => hne (by rw [hdim, h]; simp), ?_, ?_⟩
  · rw [eb]; congr 2; apply Complex.ext <;> simp [hbre]
  · rw [ed]; rw [sub_eq_add_neg, ← neg_mul]; congr 2; apply Complex.ext <;> simp [hdre, hdim]
section Coord
variable (m u : ℂ) (t : ℝ)
def rX (z : ℂ) : ℝ := ((z - m) / u).re
def rY (z : ℂ) : ℝ := ((z - m) / u).im / t
def rN (z : ℂ) : ℝ := |rX m u z| + |rY m u t z|
variable {m u t}
lemma rhomb_decomp (hu : u ≠ 0) (ht : t ≠ 0) (z : ℂ) :
    z = m + (rX m u z : ℂ) * u + (rY m u t z : ℂ) * ((I * t) * u) := by
  have h : (z - m) / u = (rX m u z : ℂ) + (rY m u t z : ℂ) * (I * t) := by
    apply Complex.ext <;> simp [rX, rY, ht]
  have : z - m = ((rX m u z : ℂ) + (rY m u t z : ℂ) * (I * t)) * u := by
    rw [← h]; field_simp
  linear_combination this
lemma rX_comb (hu : u ≠ 0) (x y : ℝ) :
    rX m u (m + (x : ℂ) * u + (y : ℂ) * ((I * t) * u)) = x := by
  simp only [rX]
  have : (m + (x : ℂ) * u + (y : ℂ) * ((I * t) * u) - m) / u = x + y * (I * t) := by
    field_simp; ring
  rw [this]; simp
lemma rY_comb (hu : u ≠ 0) (ht : t ≠ 0) (x y : ℝ) :
    rY m u t (m + (x : ℂ) * u + (y : ℂ) * ((I * t) * u)) = y := by
  simp only [rY]
  have : (m + (x : ℂ) * u + (y : ℂ) * ((I * t) * u) - m) / u = x + y * (I * t) := by
    field_simp; ring
  rw [this]; simp [ht]
lemma continuous_rN : Continuous (rN m u t) := by
  unfold rN rX rY; fun_prop
lemma rX_affine (s r : ℝ) (hsr : s + r = 1) (z w : ℂ) :
    rX m u (s • z + r • w) = s * rX m u z + r * rX m u w := by
  simp only [rX, Complex.real_smul]
  have : ((s : ℂ) * z + (r : ℂ) * w - m) / u = (s : ℂ) * ((z - m) / u) + (r : ℂ) * ((w - m) / u) := by
    have : (m : ℂ) = (s : ℂ) * m + (r : ℂ) * m := by
      rw [← add_mul, ← ofReal_add, hsr, ofReal_one, one_mul]
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    conv_lhs => rw [this]
    ring
  rw [this]; simp
lemma rY_affine (s r : ℝ) (hsr : s + r = 1) (z w : ℂ) :
    rY m u t (s • z + r • w) = s * rY m u t z + r * rY m u t w := by
  simp only [rY, Complex.real_smul]
  have : ((s : ℂ) * z + (r : ℂ) * w - m) / u = (s : ℂ) * ((z - m) / u) + (r : ℂ) * ((w - m) / u) := by
    have : (m : ℂ) = (s : ℂ) * m + (r : ℂ) * m := by
      rw [← add_mul, ← ofReal_add, hsr, ofReal_one, one_mul]
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    conv_lhs => rw [this]
    ring
  rw [this]; simp; ring
end Coord
section Region
variable {m u : ℂ} {t : ℝ}
def rPt (m u : ℂ) (t x y : ℝ) : ℂ := m + (x : ℂ) * u + (y : ℂ) * ((I * t) * u)
lemma rN_rPt (hu : u ≠ 0) (ht : t ≠ 0) (x y : ℝ) : rN m u t (rPt m u t x y) = |x| + |y| := by
  simp only [rN, rPt, rX_comb hu, rY_comb hu ht]
lemma rPt_eq (hu : u ≠ 0) (ht : t ≠ 0) (z : ℂ) : rPt m u t (rX m u z) (rY m u t z) = z :=
  (rhomb_decomp hu ht z).symm
lemma rPt_comb (s r : ℝ) (hsr : s + r = 1) (x y x' y' : ℝ) :
    s • rPt m u t x y + r • rPt m u t x' y' = rPt m u t (s * x + r * x') (s * y + r * y') := by
  simp only [rPt, Complex.real_smul]
  have : (m : ℂ) = (s : ℂ) * m + (r : ℂ) * m := by
    rw [← add_mul, ← ofReal_add, hsr, ofReal_one, one_mul]
  conv_rhs => rw [this]
  push_cast; ring
lemma rN_le_one_convex : Convex ℝ {z : ℂ | rN m u t z ≤ 1} := by
  intro z hz w hw s r hs hr hsr
  simp only [Set.mem_setOf_eq, rN] at hz hw ⊢
  rw [rX_affine s r hsr, rY_affine s r hsr]
  have h1 := abs_add_le (s * rX m u z) (r * rX m u w)
  have h2 := abs_add_le (s * rY m u t z) (r * rY m u t w)
  rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg hr] at h1 h2
  nlinarith
lemma convexHull_rhombus (hu : u ≠ 0) (ht : t ≠ 0) :
    convexHull ℝ ({rPt m u t 1 0, rPt m u t 0 1, rPt m u t (-1) 0, rPt m u t 0 (-1)} : Set ℂ) =
      {z : ℂ | rN m u t z ≤ 1} := by
  apply le_antisymm
  · refine convexHull_min ?_ rN_le_one_convex
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp [rN_rPt hu ht]
  · intro z hz
    simp only [Set.mem_setOf_eq] at hz
    set x := rX m u z
    set y := rY m u t z
    have hz' : |x| + |y| ≤ 1 := hz
    set q := (1 - |x| - |y|) / 4
    have hq : 0 ≤ q := by simp only [q]; linarith
    set w : Fin 4 → ℝ := ![max x 0 + q, max y 0 + q, max (-x) 0 + q, max (-y) 0 + q]
    set p : Fin 4 → ℂ := ![rPt m u t 1 0, rPt m u t 0 1, rPt m u t (-1) 0, rPt m u t 0 (-1)]
    have hw0 : ∀ i ∈ Finset.univ, 0 ≤ w i := by
      intro i _
      fin_cases i <;> simp [w] <;> positivity
    have hax : max x 0 - max (-x) 0 = x := by
      rcases le_total 0 x with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have hay : max y 0 - max (-y) 0 = y := by
      rcases le_total 0 y with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have habs : ∀ v : ℝ, max v 0 + max (-v) 0 = |v| := by
      intro v
      rcases le_total 0 v with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
      · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
    have hw1 : ∑ i ∈ Finset.univ, w i = 1 := by
      simp only [w, Fin.sum_univ_four]
      simp
      have := habs x; have := habs y
      simp only [q]; linarith
    have hp : ∀ i ∈ Finset.univ, p i ∈
        ({rPt m u t 1 0, rPt m u t 0 1, rPt m u t (-1) 0, rPt m u t 0 (-1)} : Set ℂ) := by
      intro i _
      fin_cases i <;> simp [p]
    have hmem := (convex_convexHull ℝ _).sum_mem hw0 hw1 (fun i hi => subset_convexHull ℝ _ (hp i hi))
    convert hmem using 1
    rw [← rPt_eq hu ht z]
    simp only [w, p, Fin.sum_univ_four, rPt, Complex.real_smul]
    simp
    have e1 : (x : ℂ) = ((max x 0 : ℝ) : ℂ) - ((max (-x) 0 : ℝ) : ℂ) := by
      rw [← ofReal_sub, hax]
    have e2 : (y : ℂ) = ((max y 0 : ℝ) : ℂ) - ((max (-y) 0 : ℝ) : ℂ) := by
      rw [← ofReal_sub, hay]
    have e3 : ((max x 0 : ℝ) : ℂ) + ((max y 0 : ℝ) : ℂ) + ((max (-x) 0 : ℝ) : ℂ) +
        ((max (-y) 0 : ℝ) : ℂ) + 4 * (q : ℂ) = 1 := by
      have := habs x; have := habs y
      have h4 : max x 0 + max y 0 + max (-x) 0 + max (-y) 0 + 4 * q = 1 := by
        simp only [q]; linarith
      exact_mod_cast h4
    rw [e1, e2]
    linear_combination (-m) * e3
lemma rX_scale (s : ℝ) (z : ℂ) : rX m u (m + (s : ℂ) * (z - m)) = s * rX m u z := by
  simp only [rX]
  rw [show m + (s : ℂ) * (z - m) - m = (s : ℂ) * (z - m) by ring, mul_div_assoc]
  simp
lemma rY_scale (s : ℝ) (z : ℂ) : rY m u t (m + (s : ℂ) * (z - m)) = s * rY m u t z := by
  simp only [rY]
  rw [show m + (s : ℂ) * (z - m) - m = (s : ℂ) * (z - m) by ring, mul_div_assoc]
  simp; ring
lemma rN_scale (s : ℝ) (z : ℂ) : rN m u t (m + (s : ℂ) * (z - m)) = |s| * rN m u t z := by
  simp only [rN, rX_scale, rY_scale, abs_mul]; ring
lemma interior_rN_le :
    interior {z : ℂ | rN m u t z ≤ 1} = {z : ℂ | rN m u t z < 1} := by
  apply le_antisymm
  · intro z hz
    simp only [Set.mem_setOf_eq]
    by_contra hge
    push_neg at hge
    have hc : Continuous fun ε : ℝ => m + ((1 + ε : ℝ) : ℂ) * (z - m) := by fun_prop
    have h0 : m + ((1 + (0 : ℝ) : ℝ) : ℂ) * (z - m) = z := by push_cast; ring
    have hz' : m + ((1 + (0 : ℝ) : ℝ) : ℂ) * (z - m) ∈ interior {z : ℂ | rN m u t z ≤ 1} := by
      rw [h0]; exact hz
    have hev := (hc.tendsto 0).eventually (mem_interior_iff_mem_nhds.1 hz')
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hmem := hball (y := δ / 2) (by rw [Real.dist_eq]; rw [abs_of_pos (by linarith)]; linarith)
    simp only [rN_scale] at hmem
    rw [abs_of_pos (by linarith)] at hmem
    nlinarith
  · exact interior_maximal (fun z (hz : rN m u t z < 1) => (hz.le : rN m u t z ≤ 1))
      (isOpen_lt continuous_rN continuous_const)
lemma closure_rN_lt :
    closure {z : ℂ | rN m u t z < 1} = {z : ℂ | rN m u t z ≤ 1} := by
  apply le_antisymm
  · exact closure_minimal (fun z (hz : rN m u t z < 1) => (hz.le : rN m u t z ≤ 1))
      (isClosed_le continuous_rN continuous_const)
  · intro z hz
    simp only [Set.mem_setOf_eq] at hz
    have hc : Continuous fun s : ℝ => m + (s : ℂ) * (z - m) := by fun_prop
    have ht : Filter.Tendsto (fun s : ℝ => m + (s : ℂ) * (z - m)) (nhdsWithin 1 (Set.Iio 1))
        (nhds z) := by
      have := hc.tendsto 1
      simp only [ofReal_one, one_mul, add_sub_cancel] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with s hs
    simp only [rN_scale]
    have : |s| < 1 := abs_lt.2 ⟨hs.1, hs.2⟩
    have h0 : 0 ≤ rN m u t z := by unfold rN; positivity
    nlinarith [abs_nonneg s]
lemma rN_side (hu : u ≠ 0) (ht : t ≠ 0) {x y x' y' : ℝ} (hxy : |x| + |y| = 1)
    (hxy' : |x'| + |y'| = 1) (hs : 0 ≤ x * x') (hs' : 0 ≤ y * y') {z : ℂ}
    (hz : z ∈ segment ℝ (rPt m u t x y) (rPt m u t x' y')) : rN m u t z = 1 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  rw [rPt_comb a b hab, rN_rPt hu ht]
  have e1 : |a * x + b * x'| = a * |x| + b * |x'| := by
    rcases le_total 0 x with h | h
    · have : 0 ≤ x' ∨ x = 0 := by
        rcases eq_or_lt_of_le h with h0 | h0
        · exact Or.inr h0.symm
        · exact Or.inl (nonneg_of_mul_nonneg_right hs h0)
      rcases this with h' | h0
      · rw [abs_of_nonneg h, abs_of_nonneg h', abs_of_nonneg (by positivity)]
      · subst h0; simp [abs_mul, abs_of_nonneg hb]
    · have : x' ≤ 0 ∨ x = 0 := by
        rcases eq_or_lt_of_le h with h0 | h0
        · exact Or.inr h0
        · left; nlinarith
      rcases this with h' | h0
      · rw [abs_of_nonpos h, abs_of_nonpos h', abs_of_nonpos (by nlinarith)]; ring
      · subst h0; simp [abs_mul, abs_of_nonneg hb]
  have e2 : |a * y + b * y'| = a * |y| + b * |y'| := by
    rcases le_total 0 y with h | h
    · have : 0 ≤ y' ∨ y = 0 := by
        rcases eq_or_lt_of_le h with h0 | h0
        · exact Or.inr h0.symm
        · exact Or.inl (nonneg_of_mul_nonneg_right hs' h0)
      rcases this with h' | h0
      · rw [abs_of_nonneg h, abs_of_nonneg h', abs_of_nonneg (by positivity)]
      · subst h0; simp [abs_mul, abs_of_nonneg hb]
    · have : y' ≤ 0 ∨ y = 0 := by
        rcases eq_or_lt_of_le h with h0 | h0
        · exact Or.inr h0
        · left; nlinarith
      rcases this with h' | h0
      · rw [abs_of_nonpos h, abs_of_nonpos h', abs_of_nonpos (by nlinarith)]; ring
      · subst h0; simp [abs_mul, abs_of_nonneg hb]
  rw [e1, e2]
  linear_combination a * hxy + b * hxy' + hab
lemma mem_side_of_rN_eq (hu : u ≠ 0) (ht : t ≠ 0) {z : ℂ} (hz : rN m u t z = 1) :
    z ∈ segment ℝ (rPt m u t 1 0) (rPt m u t 0 1) ∨ z ∈ segment ℝ (rPt m u t 0 1) (rPt m u t (-1) 0) ∨
      z ∈ segment ℝ (rPt m u t (-1) 0) (rPt m u t 0 (-1)) ∨
        z ∈ segment ℝ (rPt m u t 0 (-1)) (rPt m u t 1 0) := by
  rw [← rPt_eq hu ht z]
  set x := rX m u z
  set y := rY m u t z
  have h : |x| + |y| = 1 := hz
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · left
    rw [abs_of_nonneg hx, abs_of_nonneg hy] at h
    refine ⟨x, y, hx, hy, h, ?_⟩
    rw [rPt_comb x y h]; congr 1 <;> ring
  · right; right; right
    rw [abs_of_nonneg hx, abs_of_nonpos hy] at h
    refine ⟨-y, x, by linarith, hx, by linarith, ?_⟩
    rw [rPt_comb (-y) x (by linarith)]; congr 1 <;> ring
  · right; left
    rw [abs_of_nonpos hx, abs_of_nonneg hy] at h
    refine ⟨y, -x, hy, by linarith, by linarith, ?_⟩
    rw [rPt_comb y (-x) (by linarith)]; congr 1 <;> ring
  · right; right; left
    rw [abs_of_nonpos hx, abs_of_nonpos hy] at h
    refine ⟨-x, -y, by linarith, by linarith, by linarith, ?_⟩
    rw [rPt_comb (-x) (-y) (by linarith)]; congr 1 <;> ring
lemma dist_rPt_sq (x y x' y' : ℝ) :
    dist (rPt m u t x y) (rPt m u t x' y') ^ 2 = normSq u * ((x - x') ^ 2 + t ^ 2 * (y - y') ^ 2) := by
  rw [dist_eq, ← normSq_eq_norm_sq]
  have : rPt m u t x y - rPt m u t x' y' = (((x - x' : ℝ) : ℂ) + ((t * (y - y') : ℝ) : ℂ) * I) * u := by
    simp only [rPt]; push_cast; ring
  rw [this, map_mul, normSq_add_mul_I]; ring
lemma exists_vertex_near (hu : u ≠ 0) (ht : t ≠ 0) (hunit : normSq u * (1 + t ^ 2) = 1) {z : ℂ}
    (hz : rN m u t z ≤ 1) :
    ∃ v ∈ ({rPt m u t 1 0, rPt m u t 0 1, rPt m u t (-1) 0, rPt m u t 0 (-1)} : Set ℂ),
      dist z v < 1 := by
  rw [← rPt_eq hu ht z]
  set x := rX m u z
  set y := rY m u t z
  have h : |x| + |y| ≤ 1 := hz
  have hU : 0 < normSq u := normSq_pos.2 hu
  set σ : ℝ := if 0 ≤ x then 1 else -1
  set τ : ℝ := if 0 ≤ y then 1 else -1
  have hσ : (x - σ) ^ 2 = (|x| - 1) ^ 2 := by
    simp only [σ]; split_ifs with hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg (not_le.1 hx)]; ring
  have hτ : (y - τ) ^ 2 = (|y| - 1) ^ 2 := by
    simp only [τ]; split_ifs with hy
    · rw [abs_of_nonneg hy]
    · rw [abs_of_neg (not_le.1 hy)]; ring
  have d1 := dist_rPt_sq (m := m) (u := u) (t := t) x y σ 0
  have d2 := dist_rPt_sq (m := m) (u := u) (t := t) x y 0 τ
  rw [hσ] at d1; rw [hτ] at d2
  have hx1 : |x| ≤ 1 := by linarith [abs_nonneg y]
  have hy1 : |y| ≤ 1 := by linarith [abs_nonneg x]
  have hsum : dist (rPt m u t x y) (rPt m u t σ 0) ^ 2 + dist (rPt m u t x y) (rPt m u t 0 τ) ^ 2
      ≤ 1 := by
    rw [d1, d2]
    have a1 : (|x| - 1) ^ 2 + x ^ 2 ≤ 1 := by
      rw [← sq_abs x]; nlinarith [abs_nonneg x]
    have a2 : y ^ 2 + (|y| - 1) ^ 2 ≤ 1 := by
      rw [← sq_abs y]; nlinarith [abs_nonneg y]
    have : normSq u * ((|x| - 1) ^ 2 + t ^ 2 * (y - 0) ^ 2) +
        normSq u * ((x - 0) ^ 2 + t ^ 2 * (|y| - 1) ^ 2) =
        normSq u * (((|x| - 1) ^ 2 + x ^ 2) + t ^ 2 * (y ^ 2 + (|y| - 1) ^ 2)) := by ring
    rw [this]
    calc _ ≤ normSq u * (1 + t ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hU.le
          nlinarith [mul_le_mul_of_nonneg_left a2 (sq_nonneg t)]
      _ = 1 := hunit
  have hσm : rPt m u t σ 0 ∈ ({rPt m u t 1 0, rPt m u t 0 1, rPt m u t (-1) 0,
      rPt m u t 0 (-1)} : Set ℂ) := by
    simp only [σ]; split_ifs <;> simp
  have hτm : rPt m u t 0 τ ∈ ({rPt m u t 1 0, rPt m u t 0 1, rPt m u t (-1) 0,
      rPt m u t 0 (-1)} : Set ℂ) := by
    simp only [τ]; split_ifs <;> simp
  by_contra hno
  push_neg at hno
  have e1 := hno _ hσm
  have e2 := hno _ hτm
  have s1 : 1 ≤ dist (rPt m u t x y) (rPt m u t σ 0) ^ 2 := by nlinarith
  have s2 : 1 ≤ dist (rPt m u t x y) (rPt m u t 0 τ) ^ 2 := by nlinarith
  linarith
end Region
section RhombusFace
variable {m u : ℂ} {t : ℝ}
def rVerts (m u : ℂ) (t : ℝ) : Finset ℂ :=
  {rPt m u t 1 0, rPt m u t 0 1, rPt m u t (-1) 0, rPt m u t 0 (-1)}
def rSides (m u : ℂ) (t : ℝ) : Finset (Sym2 ℂ) :=
  {s(rPt m u t 1 0, rPt m u t 0 1), s(rPt m u t 0 1, rPt m u t (-1) 0),
    s(rPt m u t (-1) 0, rPt m u t 0 (-1)), s(rPt m u t 0 (-1), rPt m u t 1 0)}
lemma rN_of_mem_rSides (hu : u ≠ 0) (ht : t ≠ 0) {σ : Sym2 ℂ} (hσ : σ ∈ rSides m u t) {z : ℂ}
    (hz : z ∈ edgeSeg σ) : rN m u t z = 1 := by
  simp only [rSides, Finset.mem_insert, Finset.mem_singleton] at hσ
  rcases hσ with rfl | rfl | rfl | rfl <;> rw [edgeSeg_mk] at hz <;>
    exact rN_side hu ht (by simp) (by simp) (by norm_num) (by norm_num) hz
lemma rN_of_mem_rVerts (hu : u ≠ 0) (ht : t ≠ 0) {v : ℂ} (hv : v ∈ rVerts m u t) :
    rN m u t v = 1 := by
  simp only [rVerts, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> simp [rN_rPt hu ht]
lemma mem_rVerts_of_mem_rSides {σ : Sym2 ℂ} (hσ : σ ∈ rSides m u t) {w : ℂ} (hw : w ∈ σ) :
    w ∈ rVerts m u t := by
  simp only [rSides, Finset.mem_insert, Finset.mem_singleton] at hσ
  rcases hσ with rfl | rfl | rfl | rfl <;> rcases Sym2.mem_iff.1 hw with rfl | rfl <;>
    simp [rVerts]
lemma exists_side_of_rN_eq (hu : u ≠ 0) (ht : t ≠ 0) {z : ℂ} (hz : rN m u t z = 1) :
    ∃ σ ∈ rSides m u t, z ∈ edgeSeg σ := by
  rcases mem_side_of_rN_eq hu ht hz with h | h | h | h
  · exact ⟨s(rPt m u t 1 0, rPt m u t 0 1), by simp [rSides], by rw [edgeSeg_mk]; exact h⟩
  · exact ⟨s(rPt m u t 0 1, rPt m u t (-1) 0), by simp [rSides], by rw [edgeSeg_mk]; exact h⟩
  · exact ⟨s(rPt m u t (-1) 0, rPt m u t 0 (-1)), by simp [rSides], by rw [edgeSeg_mk]; exact h⟩
  · exact ⟨s(rPt m u t 0 (-1), rPt m u t 1 0), by simp [rSides], by rw [edgeSeg_mk]; exact h⟩
lemma dist_rPt_eq_one (hunit : normSq u * (1 + t ^ 2) = 1) {x y x' y' : ℝ}
    (h : (x - x') ^ 2 + t ^ 2 * (y - y') ^ 2 = 1 + t ^ 2) :
    dist (rPt m u t x y) (rPt m u t x' y') = 1 := by
  have e := dist_rPt_sq (m := m) (u := u) (t := t) x y x' y'
  rw [h, hunit] at e
  have := dist_nonneg (x := rPt m u t x y) (y := rPt m u t x' y')
  nlinarith
lemma rSides_subset (hunit : normSq u * (1 + t ^ 2) = 1) {V : Finset ℂ}
    (hV : rVerts m u t ⊆ V) : rSides m u t ⊆ unitPairs V := by
  have mem : ∀ v ∈ rVerts m u t, v ∈ V := fun v hv => hV hv
  intro σ hσ
  simp only [rSides, Finset.mem_insert, Finset.mem_singleton] at hσ
  rcases hσ with rfl | rfl | rfl | rfl <;> rw [mem_unitPairs] <;>
    refine ⟨mem _ (by simp [rVerts]), mem _ (by simp [rVerts]), dist_rPt_eq_one hunit (by ring)⟩
lemma side_of_unit_vertices (hdiag1 : dist (rPt m u t 1 0) (rPt m u t (-1) 0) ≠ 1)
    (hdiag2 : dist (rPt m u t 0 1) (rPt m u t 0 (-1)) ≠ 1) {p q : ℂ} (hp : p ∈ rVerts m u t)
    (hq : q ∈ rVerts m u t) (hpq : dist p q = 1) : s(p, q) ∈ rSides m u t := by
  have hdiag1' : dist (rPt m u t (-1) 0) (rPt m u t 1 0) ≠ 1 := by rwa [dist_comm]
  have hdiag2' : dist (rPt m u t 0 (-1)) (rPt m u t 0 1) ≠ 1 := by rwa [dist_comm]
  have h01 : s(rPt m u t 1 0, rPt m u t 0 1) ∈ rSides m u t := by simp only [rSides, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have h12 : s(rPt m u t 0 1, rPt m u t (-1) 0) ∈ rSides m u t := by simp only [rSides, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have h23 : s(rPt m u t (-1) 0, rPt m u t 0 (-1)) ∈ rSides m u t := by simp only [rSides, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have h30 : s(rPt m u t 0 (-1), rPt m u t 1 0) ∈ rSides m u t := by simp only [rSides, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  simp only [rVerts, Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
  · exact absurd hpq (by rw [dist_self]; norm_num)
  · exact h01
  · exact absurd hpq hdiag1
  · rw [Sym2.eq_swap]; exact h30
  · rw [Sym2.eq_swap]; exact h01
  · exact absurd hpq (by rw [dist_self]; norm_num)
  · exact h12
  · exact absurd hpq hdiag2
  · exact absurd hpq hdiag1'
  · rw [Sym2.eq_swap]; exact h12
  · exact absurd hpq (by rw [dist_self]; norm_num)
  · exact h23
  · exact h30
  · exact absurd hpq hdiag2'
  · rw [Sym2.eq_swap]; exact h23
  · exact absurd hpq (by rw [dist_self]; norm_num)
variable {V : Finset ℂ}
lemma rhomb_no_vertex (hsep : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → 1 ≤ dist x y) (hu : u ≠ 0) (ht : t ≠ 0)
    (hunit : normSq u * (1 + t ^ 2) = 1) (hV : rVerts m u t ⊆ V) {z : ℂ} (hz : z ∈ V) :
    ¬ rN m u t z < 1 := by
  intro hlt
  obtain ⟨v, hv, hd⟩ := exists_vertex_near hu ht hunit hlt.le
  have hv' : v ∈ rVerts m u t := by simpa [rVerts] using hv
  have hne : z ≠ v := by
    rintro rfl; rw [rN_of_mem_rVerts hu ht hv'] at hlt; exact lt_irrefl _ hlt
  exact absurd (hsep z hz v (hV hv') hne) (not_le.2 hd)
lemma eq_of_lineMap_eq {p q : ℂ} (hpq : p ≠ q) {θ : ℝ} (h : p + θ • (q - p) = q) : θ = 1 := by
  have h1 : ((1 - θ : ℝ) : ℂ) * (q - p) = 0 := by
    rw [Complex.real_smul] at h; push_cast; linear_combination -h
  rcases mul_eq_zero.1 h1 with h2 | h2
  · have := ofReal_eq_zero.1 h2; linarith
  · exact absurd (sub_eq_zero.1 h2).symm hpq
lemma eq_zero_of_lineMap_eq {p q : ℂ} (hpq : p ≠ q) {θ : ℝ} (h : p + θ • (q - p) = p) : θ = 0 := by
  have h1 : ((θ : ℝ) : ℂ) * (q - p) = 0 := by
    rw [Complex.real_smul] at h; linear_combination h
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact ofReal_eq_zero.1 h2
  · exact absurd (sub_eq_zero.1 h2).symm hpq
lemma rhomb_no_edge (hP : IsPlaneGraph V (unitPairs V))
    (hsep : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → 1 ≤ dist x y) (hu : u ≠ 0) (ht : t ≠ 0)
    (hunit : normSq u * (1 + t ^ 2) = 1) (hV : rVerts m u t ⊆ V)
    (hdiag1 : dist (rPt m u t 1 0) (rPt m u t (-1) 0) ≠ 1)
    (hdiag2 : dist (rPt m u t 0 1) (rPt m u t 0 (-1)) ≠ 1)
    {e : Sym2 ℂ} (he : e ∈ unitPairs V) {z : ℂ} (hz : z ∈ edgeSeg e) : ¬ rN m u t z < 1 := by
  induction e using Sym2.ind with
  | _ p q =>
  obtain ⟨hp, hq, hpq1⟩ := mem_unitPairs.1 he
  have hpq : p ≠ q := by rintro rfl; simp at hpq1
  intro hlt
  by_cases hside : s(p, q) ∈ rSides m u t
  · rw [rN_of_mem_rSides hu ht hside hz] at hlt; exact lt_irrefl _ hlt
  have hseg : ∀ θ ∈ Set.Icc (0 : ℝ) 1, p + θ • (q - p) ∈ edgeSeg s(p, q) := by
    intro θ hθ
    rw [edgeSeg_mk, segment_eq_image']
    exact ⟨θ, hθ, rfl⟩
  rw [edgeSeg_mk, segment_eq_image'] at hz
  obtain ⟨l, ⟨hl0, hl1⟩, rfl⟩ := hz
  set g : ℝ → ℝ := fun θ => rN m u t (p + θ • (q - p)) with hgdef
  have hg : Continuous g := continuous_rN.comp (by fun_prop)
  have g0 : 1 ≤ g 0 := by
    simp only [hgdef, zero_smul, add_zero]
    exact not_lt.1 (rhomb_no_vertex hsep hu ht hunit hV hp)
  have g1 : 1 ≤ g 1 := by
    simp only [hgdef, one_smul, add_sub_cancel]
    exact not_lt.1 (rhomb_no_vertex hsep hu ht hunit hV hq)
  have glt : g l < 1 := hlt
  obtain ⟨θ1, ⟨h10, h1l⟩, hg1⟩ := intermediate_value_Icc' hl0 hg.continuousOn ⟨glt.le, g0⟩
  obtain ⟨θ2, ⟨h2l, h21⟩, hg2⟩ := intermediate_value_Icc hl1 hg.continuousOn ⟨glt.le, g1⟩
  have h1l' : θ1 < l := lt_of_le_of_ne h1l (by rintro rfl; rw [hg1] at glt; exact lt_irrefl _ glt)
  have h2l' : l < θ2 := lt_of_le_of_ne h2l (by rintro rfl; rw [hg2] at glt; exact lt_irrefl _ glt)
  have key : ∀ θ ∈ Set.Icc (0 : ℝ) 1, g θ = 1 →
      (p + θ • (q - p) = p ∨ p + θ • (q - p) = q) ∧ p + θ • (q - p) ∈ rVerts m u t := by
    intro θ hθ hgθ
    obtain ⟨σ, hσ, hsσ⟩ := exists_side_of_rN_eq hu ht hgθ
    have hσE := rSides_subset hunit hV hσ
    have hne : s(p, q) ≠ σ := fun h => hside (h ▸ hσ)
    have h1 := hP.inter _ he _ hσE hne _ (hseg θ hθ) hsσ
    have h2 := hP.inter _ hσE _ he hne.symm _ hsσ (hseg θ hθ)
    exact ⟨Sym2.mem_iff.1 h1, mem_rVerts_of_mem_rSides hσ h2⟩
  obtain ⟨k1, v1⟩ := key θ1 ⟨h10, by linarith⟩ hg1
  obtain ⟨k2, v2⟩ := key θ2 ⟨by linarith, h21⟩ hg2
  have e1 : p + θ1 • (q - p) = p := by
    rcases k1 with h | h
    · exact h
    · have := eq_of_lineMap_eq hpq h; linarith
  have e2 : p + θ2 • (q - p) = q := by
    rcases k2 with h | h
    · have := eq_zero_of_lineMap_eq hpq h; linarith
    · exact h
  rw [e1] at v1; rw [e2] at v2
  exact hside (side_of_unit_vertices hdiag1 hdiag2 v1 v2 hpq1)
lemma rhomb_not_mem_drawing (hP : IsPlaneGraph V (unitPairs V))
    (hsep : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → 1 ≤ dist x y) (hu : u ≠ 0) (ht : t ≠ 0)
    (hunit : normSq u * (1 + t ^ 2) = 1) (hV : rVerts m u t ⊆ V)
    (hdiag1 : dist (rPt m u t 1 0) (rPt m u t (-1) 0) ≠ 1)
    (hdiag2 : dist (rPt m u t 0 1) (rPt m u t 0 (-1)) ≠ 1) {z : ℂ} (hz : rN m u t z < 1) :
    z ∉ drawing V (unitPairs V) := by
  rintro (hzV | hzE)
  · exact rhomb_no_vertex hsep hu ht hunit hV hzV hz
  · obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 hzE
    exact rhomb_no_edge hP hsep hu ht hunit hV hdiag1 hdiag2 he hze hz
lemma rhomb_side_mem_drawing (hu : u ≠ 0) (ht : t ≠ 0) (hunit : normSq u * (1 + t ^ 2) = 1)
    (hV : rVerts m u t ⊆ V) {z : ℂ} (hz : rN m u t z = 1) : z ∈ drawing V (unitPairs V) := by
  obtain ⟨σ, hσ, hzσ⟩ := exists_side_of_rN_eq hu ht hz
  exact Or.inr (Set.mem_iUnion₂.2 ⟨σ, rSides_subset hunit hV hσ, hzσ⟩)
lemma rhomb_mem_faces (hP : IsPlaneGraph V (unitPairs V))
    (hsep : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → 1 ≤ dist x y) (hu : u ≠ 0) (ht : t ≠ 0)
    (hunit : normSq u * (1 + t ^ 2) = 1) (hV : rVerts m u t ⊆ V)
    (hdiag1 : dist (rPt m u t 1 0) (rPt m u t (-1) 0) ≠ 1)
    (hdiag2 : dist (rPt m u t 0 1) (rPt m u t 0 (-1)) ≠ 1) :
    {z : ℂ | rN m u t z < 1} ∈ faces V (unitPairs V) := by
  set G := {z : ℂ | rN m u t z < 1}
  have hmG : m ∈ G := by
    show rN m u t m < 1
    have := rN_scale (m := m) (u := u) (t := t) 0 m
    simp only [ofReal_zero, zero_mul, add_zero, abs_zero] at this
    rw [this]; norm_num
  have hGD : G ⊆ (drawing V (unitPairs V))ᶜ := fun z hz =>
    rhomb_not_mem_drawing hP hsep hu ht hunit hV hdiag1 hdiag2 hz
  rw [mem_faces_iff]
  refine ⟨m, hGD hmG, le_antisymm ?_ ?_⟩
  · have hconv : Convex ℝ G := by
      have := (rN_le_one_convex (m := m) (u := u) (t := t)).interior
      rwa [interior_rN_le] at this
    exact hconv.isPreconnected.subset_connectedComponentIn hmG hGD
  · have hO1 : IsOpen {z : ℂ | rN m u t z < 1} := isOpen_lt continuous_rN continuous_const
    have hO2 : IsOpen {z : ℂ | 1 < rN m u t z} := isOpen_lt continuous_const continuous_rN
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hO1 hO2 ?_ ?_ ⟨m, mem_connectedComponentIn (hGD hmG), hmG⟩
    · rw [Set.disjoint_left]
      intro z (h1 : rN m u t z < 1) (h2 : 1 < rN m u t z)
      linarith
    · intro z hz
      have hzD := connectedComponentIn_subset _ _ hz
      rcases lt_trichotomy (rN m u t z) 1 with h | h | h
      · exact Or.inl h
      · exact absurd (rhomb_side_mem_drawing hu ht hunit hV h) hzD
      · exact Or.inr h
lemma rhomb_bdryEdges (hP : IsPlaneGraph V (unitPairs V))
    (hsep : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → 1 ≤ dist x y) (hu : u ≠ 0) (ht : t ≠ 0)
    (hunit : normSq u * (1 + t ^ 2) = 1) (hV : rVerts m u t ⊆ V)
    (hdiag1 : dist (rPt m u t 1 0) (rPt m u t (-1) 0) ≠ 1)
    (hdiag2 : dist (rPt m u t 0 1) (rPt m u t 0 (-1)) ≠ 1) :
    bdryEdges (unitPairs V) {z : ℂ | rN m u t z < 1} = rSides m u t := by
  ext σ
  simp only [bdryEdges, Finset.mem_filter, closure_rN_lt]
  constructor
  · rintro ⟨hσE, z, hzo, hzc⟩
    have hzs : z ∈ edgeSeg σ := by
      induction σ using Sym2.ind with
      | _ p q => exact openSegment_subset_segment ℝ p q hzo
    have hz1 : rN m u t z = 1 := by
      rcases lt_or_eq_of_le (show rN m u t z ≤ 1 from hzc) with h | h
      · exact absurd h (rhomb_no_edge hP hsep hu ht hunit hV hdiag1 hdiag2 hσE hzs)
      · exact h
    obtain ⟨σ', hσ', hzσ'⟩ := exists_side_of_rN_eq hu ht hz1
    by_contra hne
    have hne' : σ ≠ σ' := fun h => hne (h ▸ hσ')
    have hzσ := hP.inter _ hσE _ (rSides_subset hunit hV hσ') hne' _ hzs hzσ'
    induction σ using Sym2.ind with
    | _ p q =>
    have hpq : p ≠ q := by
      rintro rfl; exact (mem_unitPairs.1 hσE).2.2 |> fun h => by simp at h
    rcases Sym2.mem_iff.1 hzσ with rfl | rfl
    · exact hpq (left_mem_openSegment_iff.1 hzo)
    · exact hpq (right_mem_openSegment_iff.1 hzo)
  · intro hσ
    refine ⟨rSides_subset hunit hV hσ, ?_⟩
    induction σ using Sym2.ind with
    | _ p q =>
    refine ⟨(1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q, ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
      rfl⟩, ?_⟩
    show rN m u t _ ≤ 1
    rw [rN_of_mem_rSides hu ht hσ (by rw [edgeSeg_mk]; exact ⟨1 / 2, 1 / 2, by norm_num,
      by norm_num, by norm_num, rfl⟩)]
end RhombusFace
lemma exists_rPt_of_cycle {a b c d : ℂ} (hab : dist a b = 1) (hbc : dist b c = 1)
    (hcd : dist c d = 1) (hda : dist d a = 1) (hac : a ≠ c) (hbd : b ≠ d) :
    ∃ m u : ℂ, ∃ t : ℝ, u ≠ 0 ∧ t ≠ 0 ∧ normSq u * (1 + t ^ 2) = 1 ∧
      a = rPt m u t 1 0 ∧ b = rPt m u t 0 1 ∧ c = rPt m u t (-1) 0 ∧ d = rPt m u t 0 (-1) := by
  obtain ⟨t, ht, hb, hd⟩ := rhombus_normal hab hbc hcd hda hac hbd
  have hu : (a - c) / 2 ≠ 0 := by
    intro h; apply hac; have : a - c = 0 := by linear_combination 2 * h
    exact sub_eq_zero.1 this
  have ea : a = rPt ((a + c) / 2) ((a - c) / 2) t 1 0 := by simp [rPt]; ring
  have eb : b = rPt ((a + c) / 2) ((a - c) / 2) t 0 1 := by rw [hb]; simp [rPt]
  have ec : c = rPt ((a + c) / 2) ((a - c) / 2) t (-1) 0 := by simp [rPt]; ring
  have ed : d = rPt ((a + c) / 2) ((a - c) / 2) t 0 (-1) := by rw [hd]; simp [rPt]; ring
  refine ⟨(a + c) / 2, (a - c) / 2, t, hu, ht, ?_, ea, eb, ec, ed⟩
  have h := dist_rPt_sq (m := (a + c) / 2) (u := (a - c) / 2) (t := t) 1 0 0 1
  rw [← ea, ← eb, hab] at h
  linarith
lemma isCompact_drawing (V : Finset ℂ) (E : Finset (Sym2 ℂ)) : IsCompact (drawing V E) := by
  refine V.finite_toSet.isCompact.union (E.finite_toSet.isCompact_biUnion fun e _ => ?_)
  induction e using Sym2.ind with
  | _ a b => rw [edgeSeg_mk, segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
lemma exists_not_mem_of_isBounded {S : Set ℂ} (h : Bornology.IsBounded S) : ∃ p, p ∉ S := by
  obtain ⟨r, hr⟩ := h.subset_closedBall 0
  refine ⟨((|r| + 1 : ℝ) : ℂ), fun hp => ?_⟩
  have := hr hp
  rw [Metric.mem_closedBall, dist_zero_right, norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)] at this
  linarith [le_abs_self r]
theorem unit_rhombus_face {V : Finset ℂ} (hP : IsPlaneGraph V (unitPairs V))
    (hsep : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → 1 ≤ dist x y) {a b c d : ℂ}
    (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (hd : d ∈ V)
    (hab : dist a b = 1) (hbc : dist b c = 1) (hcd : dist c d = 1) (hda : dist d a = 1)
    (hac : dist a c ≠ 1) (hbd : dist b d ≠ 1) (hac' : a ≠ c) (hbd' : b ≠ d) :
    interior (convexHull ℝ ({a, b, c, d} : Set ℂ)) ∈ faces V (unitPairs V) ∧
      bdryEdges (unitPairs V) (interior (convexHull ℝ ({a, b, c, d} : Set ℂ))) =
        {s(a, b), s(b, c), s(c, d), s(d, a)} ∧
      Bornology.IsBounded (interior (convexHull ℝ ({a, b, c, d} : Set ℂ))) := by
  obtain ⟨m, u, t, hu, ht, hunit, rfl, rfl, rfl, rfl⟩ :=
    exists_rPt_of_cycle hab hbc hcd hda hac' hbd'
  have hV : rVerts m u t ⊆ V := by
    intro v hv
    simp only [rVerts, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  have hG : interior (convexHull ℝ ({rPt m u t 1 0, rPt m u t 0 1, rPt m u t (-1) 0,
      rPt m u t 0 (-1)} : Set ℂ)) = {z : ℂ | rN m u t z < 1} := by
    rw [convexHull_rhombus hu ht, interior_rN_le]
  rw [hG]
  refine ⟨rhomb_mem_faces hP hsep hu ht hunit hV hac hbd,
    rhomb_bdryEdges hP hsep hu ht hunit hV hac hbd, ?_⟩
  rw [← interior_rN_le, ← convexHull_rhombus hu ht]
  exact ((Set.toFinite _).isCompact_convexHull (𝕜 := ℝ) |>.isBounded).subset interior_subset
lemma eq_of_bdryEdges_cycle4_bounded {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : IsPlaneGraph V E)
    {f f' : Set ℂ} (hf : f ∈ faces V E) (hf' : f' ∈ faces V E) (hb : Bornology.IsBounded f)
    (hb' : Bornology.IsBounded f') {a b c d : ℂ} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hB : bdryEdges E f = {s(a, b), s(b, c), s(c, d), s(d, a)})
    (hB' : bdryEdges E f' = {s(a, b), s(b, c), s(c, d), s(d, a)}) : f = f' := by
  obtain ⟨p, hp⟩ := exists_not_mem_of_isBounded
    (((isCompact_drawing V E).isBounded.union hb).union hb')
  simp only [Set.mem_union, not_or] at hp
  exact eq_of_bdryEdges_cycle4 hP hf hf' hp.1.1 hp.1.2 hp.2 hab hac had hbc hbd hcd hB hB'
lemma not_forest_bdryEdges_of_bounded {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : IsPlaneGraph V E)
    {f : Set ℂ} (hf : f ∈ faces V E) (hb : Bornology.IsBounded f) : ¬ IsForestE (bdryEdges E f) := by
  obtain ⟨p, hp⟩ := exists_not_mem_of_isBounded ((isCompact_drawing V E).isBounded.union hb)
  simp only [Set.mem_union, not_or] at hp
  exact not_forest_bdryEdges hP hf hp.1 hp.2
section Transport
variable {X : Finset Plane}
lemma mem_cVerts {z : ℂ} : z ∈ cVerts X ↔ toC.symm z ∈ X := by
  unfold cVerts
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · intro h; exact ⟨_, h, by simp⟩
lemma cVerts_sep (hX : IsSeparated X) : ∀ x ∈ cVerts X, ∀ y ∈ cVerts X, x ≠ y → 1 ≤ dist x y := by
  intro x' hx' y' hy' hxy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
  rw [dist_toC]; exact hX x hx y hy (fun h => hxy (by rw [h]))
lemma cVerts_tri (htri : ¬ HasUnitTriangle X) :
    ∀ x ∈ cVerts X, ∀ y ∈ cVerts X, ∀ z ∈ cVerts X, dist x y = 1 → dist y z = 1 → dist z x ≠ 1 := by
  intro x' hx' y' hy' z' hz' h1 h2 h3
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hz'
  rw [dist_toC] at h1 h2 h3
  exact htri ⟨x, hx, y, hy, z, hz, h1, h2, by rw [dist_comm]; exact h3⟩
lemma cUnitEdges_isPlaneGraph (hX : IsSeparated X) : IsPlaneGraph (cVerts X) (cUnitEdges X) :=
  isPlaneGraph_unitPairs (cVerts_sep hX)
theorem four_le_faceSize (hX : IsSeparated X) (htri : ¬ HasUnitTriangle X) {F : Set ℂ}
    (hF : F ∈ contactFaces X) : 4 ≤ faceSize X F :=
  (cycle_of_not_forest (Finset.filter_subset _ _) (cVerts_tri htri)
    (not_forest_bdryEdges_of_bounded (cUnitEdges_isPlaneGraph hX) hF.1 hF.2)).1
lemma rhombi_data (hX : IsSeparated X) (htri : ¬ HasUnitTriangle X) {R : Finset Plane}
    (hR : R ∈ rhombi X) : ∃ a b c d : ℂ, toC '' (R : Set Plane) = {a, b, c, d} ∧
      a ∈ cVerts X ∧ b ∈ cVerts X ∧ c ∈ cVerts X ∧ d ∈ cVerts X ∧
      dist a b = 1 ∧ dist b c = 1 ∧ dist c d = 1 ∧ dist d a = 1 ∧ dist a c ≠ 1 ∧ dist b d ≠ 1 ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  obtain ⟨hP, a, b, c, d, rfl, h1, h2, h3, h4⟩ := Finset.mem_filter.1 hR
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.1 hP
  have mem : ∀ x ∈ ({a, b, c, d} : Finset Plane), toC x ∈ cVerts X := fun x hx =>
    Finset.mem_image_of_mem _ (hsub hx)
  have hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true,
        Finset.insert_eq_of_mem] at hcard <;>
      exact absurd hcard (ne_of_lt (lt_of_le_of_lt Finset.card_le_three (by norm_num)))
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hne
  have hdg := rhombus_diagonals_gt_one hX htri hR h1 h2 h3 h4
  refine ⟨toC a, toC b, toC c, toC d, by simp [Set.image_insert_eq], mem _ (by simp),
    mem _ (by simp), mem _ (by simp), mem _ (by simp), by rw [dist_toC]; exact h1,
    by rw [dist_toC]; exact h2, by rw [dist_toC]; exact h3, by rw [dist_toC]; exact h4,
    by rw [dist_toC]; exact hdg.1.ne', by rw [dist_toC]; exact hdg.2.ne',
    fun h => hab (toC.injective h), fun h => hac (toC.injective h),
    fun h => had (toC.injective h), fun h => hbc (toC.injective h),
    fun h => hbd (toC.injective h), fun h => hcd (toC.injective h)⟩
end Transport
lemma card_cycle4 {a b c d : ℂ} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) :
    ({s(a, b), s(b, c), s(c, d), s(d, a)} : Finset (Sym2 ℂ)).card = 4 := by
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
  all_goals simp [hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm]
lemma verts_cycle4 (a b c d : ℂ) :
    {v : ℂ | ∃ e ∈ ({s(a, b), s(b, c), s(c, d), s(d, a)} : Finset (Sym2 ℂ)), v ∈ e} =
      ({a, b, c, d} : Set ℂ) := by
  ext v
  simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_setOf_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨e, he, hv⟩
    rcases he with rfl | rfl | rfl | rfl <;> rcases Sym2.mem_iff.1 hv with rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨_, Or.inl rfl, Sym2.mem_mk_left _ _⟩
    · exact ⟨_, Or.inr (Or.inl rfl), Sym2.mem_mk_left _ _⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), Sym2.mem_mk_left _ _⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), Sym2.mem_mk_left _ _⟩
def cInterior (R : Finset Plane) : Set ℂ := interior (convexHull ℝ (toC '' (R : Set Plane)))
section Transport2
variable {X : Finset Plane}
theorem rhombus_mem_rhombusFaces (hX : IsSeparated X) (htri : ¬ HasUnitTriangle X)
    {R : Finset Plane} (hR : R ∈ rhombi X) :
    cInterior R ∈ rhombusFaces X ∧
      toC '' (R : Set Plane) = {v | ∃ e ∈ bdryEdges (cUnitEdges X) (cInterior R), v ∈ e} := by
  obtain ⟨a, b, c, d, hRabcd, ha, hb, hc, hd, h1, h2, h3, h4, hac1, hbd1, hab, hac, had, hbc, hbd,
    hcd⟩ := rhombi_data hX htri hR
  obtain ⟨hface, hbdry, hbdd⟩ := unit_rhombus_face (cUnitEdges_isPlaneGraph hX) (cVerts_sep hX)
    ha hb hc hd h1 h2 h3 h4 hac1 hbd1 hac hbd
  have e : cInterior R = interior (convexHull ℝ ({a, b, c, d} : Set ℂ)) := by
    rw [cInterior, hRabcd]
  rw [e]
  refine ⟨⟨⟨hface, hbdd⟩, ?_⟩, ?_⟩
  · show (bdryEdges (cUnitEdges X) _).card = 4
    unfold cUnitEdges
    rw [hbdry, card_cycle4 hab hac had hbc hbd hcd]
  · unfold cUnitEdges
    rw [hbdry, verts_cycle4, hRabcd]
theorem mem_rhombusFaces_iff (hX : IsSeparated X) (htri : ¬ HasUnitTriangle X) {F : Set ℂ} :
    F ∈ rhombusFaces X ↔ ∃ R ∈ rhombi X, F = cInterior R := by
  constructor
  · rintro ⟨hF, h4⟩
    have hP := cUnitEdges_isPlaneGraph hX
    obtain ⟨-, hcyc⟩ := cycle_of_not_forest (Finset.filter_subset _ _) (cVerts_tri htri)
      (not_forest_bdryEdges_of_bounded hP hF.1 hF.2)
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hB⟩ := hcyc h4
    have hE : ∀ e ∈ ({s(a, b), s(b, c), s(c, d), s(d, a)} : Finset (Sym2 ℂ)),
        e ∈ unitPairs (cVerts X) := by
      intro e he; rw [← hB] at he; exact (Finset.mem_filter.1 he).1
    obtain ⟨ha, hb, h1⟩ := mem_unitPairs.1 (hE s(a, b) (by simp))
    obtain ⟨-, hc, h2⟩ := mem_unitPairs.1 (hE s(b, c) (by simp))
    obtain ⟨-, hd, h3⟩ := mem_unitPairs.1 (hE s(c, d) (by simp))
    obtain ⟨-, -, h4'⟩ := mem_unitPairs.1 (hE s(d, a) (by simp))
    have htr := cVerts_tri htri
    have hac1 : dist a c ≠ 1 := fun h => htr a ha b hb c hc h1 h2 (by rw [dist_comm]; exact h)
    have hbd1 : dist b d ≠ 1 := fun h => htr b hb c hc d hd h2 h3 (by rw [dist_comm]; exact h)
    obtain ⟨hface, hbdry, hbdd⟩ := unit_rhombus_face hP (cVerts_sep hX)
      ha hb hc hd h1 h2 h3 h4' hac1 hbd1 hac hbd
    have hFG := eq_of_bdryEdges_cycle4_bounded hP hF.1 hface hF.2 hbdd hab hac had hbc hbd hcd
      hB hbdry
    set R : Finset Plane := ({a, b, c, d} : Finset ℂ).image toC.symm with hRdef
    have hmem : ∀ z ∈ ({a, b, c, d} : Finset ℂ), toC.symm z ∈ X := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> exact mem_cVerts.1 (by assumption)
    have hRim : toC '' (R : Set Plane) = ({a, b, c, d} : Set ℂ) := by
      rw [hRdef, Finset.coe_image, Set.image_image]
      simp
    refine ⟨R, ?_, by rw [hFG, cInterior, hRim]⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨?_, ?_⟩, toC.symm a, toC.symm b,
      toC.symm c, toC.symm d, by simp [hRdef, Finset.image_insert], ?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
      exact hmem z hz
    · rw [hRdef, Finset.card_image_of_injective _ toC.symm.injective]
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
    all_goals rw [LinearIsometryEquiv.dist_map]; assumption
  · rintro ⟨R, hR, rfl⟩
    exact (rhombus_mem_rhombusFaces hX htri hR).1
theorem ncard_rhombusFaces (hX : IsSeparated X) (htri : ¬ HasUnitTriangle X) :
    (rhombusFaces X).ncard = (rhombi X).card := by
  have himg : rhombusFaces X = cInterior '' ((rhombi X : Finset (Finset Plane)) : Set _) := by
    ext F
    rw [mem_rhombusFaces_iff hX htri]
    simp only [Set.mem_image, Finset.mem_coe]
    exact ⟨fun ⟨R, hR, h⟩ => ⟨R, hR, h.symm⟩, fun ⟨R, hR, h⟩ => ⟨R, hR, h.symm⟩⟩
  rw [himg, Set.InjOn.ncard_image, Set.ncard_coe_finset]
  intro R hR R' hR' h
  have e1 := (rhombus_mem_rhombusFaces hX htri hR).2
  have e2 := (rhombus_mem_rhombusFaces hX htri hR').2
  rw [h, ← e2] at e1
  exact Finset.coe_injective (Set.image_injective.2 toC.injective e1)
end Transport2
end Erdos99
end
end RhombusFaces
section TriLattice
open scoped BigOperators Real
open Filter
noncomputable section
open Classical
open MeasureTheory
namespace Erdos99
theorem minDiam_sq_le (n : ℕ) (hn : 1 ≤ n) :
    minDiam n ^ 2 ≤ 4 * aStar * (n + deficitK * minDiam n) / π := by
  unfold minDiam
  split_ifs with h
  · have hW := Classical.choose_spec h
    have hd := hW.2.density
    rw [hW.1] at hd
    have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    rw [le_div_iff₀ Real.pi_pos]
    unfold aStar
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos two_pos h3)] at hd
    linarith
  · have ha : 0 < aStar := by unfold aStar; positivity
    have h0 : (0 : ℝ) ≤ 4 * aStar * n / π := by positivity
    have hK : (0 : ℝ) ≤ deficitK * Real.sqrt (4 * aStar * n / π) := by
      unfold deficitK; positivity
    have hπ := Real.pi_pos
    rw [Real.sq_sqrt h0, div_le_div_iff₀ hπ hπ]
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) ha.le) hK) hπ.le]
end Erdos99
end
end TriLattice
section TrackCross
open scoped BigOperators Real
noncomputable section
open Classical
namespace Erdos99
def cen (R : Finset Plane) : Plane := (1 / 4 : ℝ) • ∑ x ∈ R, x
lemma RhombusData.cen_eq {X R : Finset Plane} {a b c d : Plane} (h : RhombusData X R a b c d) :
    cen R = (1 / 2 : ℝ) • (mid s(a, b) + mid s(c, d)) := by
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := h.distinct
  rw [cen, h.eq, mid_mk, mid_mk, Finset.sum_insert (by simp [d1, d2, d3]),
    Finset.sum_insert (by simp [d4, d5]), Finset.sum_insert (by simp [d6]), Finset.sum_singleton]
  module
def ConeLe (u Δ : Plane) : Prop := |inner ℝ Δ u| * √3 ≤ inner ℝ Δ (rot u)
def ConeLt (u Δ : Plane) : Prop := |inner ℝ Δ u| * √3 < inner ℝ Δ (rot u)
lemma ConeLe.zero (u : Plane) : ConeLe u 0 := by simp [ConeLe]
lemma ConeLt.le {u Δ : Plane} (h : ConeLt u Δ) : ConeLe u Δ := le_of_lt h
lemma ConeLe.add {u Δ₁ Δ₂ : Plane} (h1 : ConeLe u Δ₁) (h2 : ConeLe u Δ₂) : ConeLe u (Δ₁ + Δ₂) := by
  unfold ConeLe at *
  rw [inner_add_left, inner_add_left]
  have := abs_add_le (inner ℝ Δ₁ u) (inner ℝ Δ₂ u)
  have h3 : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  nlinarith
lemma ConeLt.add_le {u Δ₁ Δ₂ : Plane} (h1 : ConeLt u Δ₁) (h2 : ConeLe u Δ₂) :
    ConeLt u (Δ₁ + Δ₂) := by
  unfold ConeLe ConeLt at *
  rw [inner_add_left, inner_add_left]
  have := abs_add_le (inner ℝ Δ₁ u) (inner ℝ Δ₂ u)
  have h3 : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  nlinarith
lemma ConeLt.smul {u Δ : Plane} (h : ConeLt u Δ) {r : ℝ} (hr : 0 < r) : ConeLt u (r • Δ) := by
  unfold ConeLt at *
  rw [inner_smul_left, inner_smul_left, abs_mul]
  simp only [conj_trivial, abs_of_pos hr]
  rw [mul_assoc]; exact mul_lt_mul_of_pos_left h hr
lemma abs_inner_normalize_lt {u Δ : Plane} (hu : ‖u‖ = 1)
    (h : |inner ℝ Δ u| * √3 < |inner ℝ Δ (rot u)|) :
    Δ ≠ 0 ∧ |inner ℝ (‖Δ‖⁻¹ • Δ) u| < 1 / 2 := by
  have hΔ : Δ ≠ 0 := by rintro rfl; simp at h
  refine ⟨hΔ, ?_⟩
  have hn : 0 < ‖Δ‖ := norm_pos_iff.2 hΔ
  have e := inner_sq_add_inner_rot_sq u Δ
  rw [hu] at e
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  have hsq : 3 * inner ℝ Δ u ^ 2 < inner ℝ Δ (rot u) ^ 2 := by
    have := mul_self_lt_mul_self (by positivity) h
    rw [← sq_abs (inner ℝ Δ (rot u)), ← sq_abs (inner ℝ Δ u)]; nlinarith
  rw [inner_smul_left, abs_mul]
  simp only [conj_trivial, abs_inv, abs_norm]
  rw [inv_mul_lt_iff₀ hn]
  have h4 : inner ℝ Δ u ^ 2 < (1 / 2 * ‖Δ‖) ^ 2 := by nlinarith
  rw [mul_comm]; exact abs_lt.2 (abs_lt_of_sq_lt_sq' h4 (by positivity))
section
variable {X : Finset Plane} (hX : IsSeparated X) (htri : ¬ HasUnitTriangle X)
  {T : Finset (Sym2 Plane)} (hT : T ∈ tracks X) {u : Plane} (hu : ‖u‖ = 1)
  (hdir : ∀ e ∈ T, DirOf u e)
include hX htri hT hu hdir
omit hT in
lemma step_coneLt {e f : Sym2 Plane} (he : e ∈ T) (o : OppositeSides X e f)
    (hlt : ht u e < ht u f) : ConeLt u (mid f - mid e) := by
  obtain ⟨a, b, c, d, h, rfl, rfl⟩ := oppositeSides_data hX htri o
  obtain ⟨g, i, n⟩ := h.step (hdir _ he)
  have hm : mid s(c, d) - mid s(a, b) = d - a := by
    rw [mid_mk, mid_mk, h.c_eq]; module
  rw [hm]
  have hp : 0 < inner ℝ (d - a) (rot u) := by linarith
  have e := inner_sq_add_inner_rot_sq u (d - a)
  rw [hu, n] at e
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  have hq : inner ℝ (d - a) u ^ 2 < 1 / 4 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (inner ℝ (d - a) u)]
  unfold ConeLt
  have hsq : (|inner ℝ (d - a) u| * √3) ^ 2 < inner ℝ (d - a) (rot u) ^ 2 := by
    rw [mul_pow, sq_abs, h3]; nlinarith
  exact (abs_lt_of_sq_lt_sq' hsq hp.le).2
lemma iterate_coneLe {m : Sym2 Plane} (hm : m ∈ T) (i j : ℕ) (hij : i ≤ j) :
    ConeLe u (mid ((upE X u)^[j] m) - mid ((upE X u)^[i] m)) := by
  induction j, hij using Nat.le_induction with
  | base => rw [sub_self]; exact ConeLe.zero u
  | succ j hij ih =>
    rw [Function.iterate_succ_apply']
    set x := (upE X u)^[j] m
    have hx : x ∈ T := iterate_upE_mem (u := u) hT hm j
    by_cases h : upE X u x = x
    · rw [h]; exact ih
    · obtain ⟨o, hlt⟩ := upE_spec h
      have hs := step_coneLt hX htri hu hdir hx o hlt
      have : mid (upE X u x) - mid ((upE X u)^[i] m) =
          (mid (upE X u x) - mid x) + (mid x - mid ((upE X u)^[i] m)) := by abel
      rw [this]; exact (hs.add_le ih).le
lemma cross_data {R : Finset Plane} (hR : R ∈ rhombi X) (hc : Crosses T R) :
    ∃ e ∈ T, ∃ f ∈ T, OppositeSides X e f ∧ ht u e < ht u f ∧
      (∀ z, z ∈ R ↔ (z ∈ e ∨ z ∈ f)) ∧ cen R = (1 / 2 : ℝ) • (mid e + mid f) := by
  obtain ⟨a, b, c, d, h⟩ := exists_rhombusData hX htri hR
  have key : ∀ {a b c d : Plane}, RhombusData X R a b c d → T = trackOf X s(a, b) →
      ∃ e ∈ T, ∃ f ∈ T, OppositeSides X e f ∧ ht u e < ht u f ∧
        (∀ z, z ∈ R ↔ (z ∈ e ∨ z ∈ f)) ∧ cen R = (1 / 2 : ℝ) • (mid e + mid f) := by
    intro a b c d h hTab
    have hab : s(a, b) ∈ T := hTab ▸ mem_trackOf_self h.rhombusEdge_ab
    have hcd : s(c, d) ∈ T := opp_mem_track hT hab h.opp
    have hmem : ∀ z, z ∈ R ↔ (z ∈ s(a, b) ∨ z ∈ s(c, d)) := fun z => by
      rw [h.eq]; simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.mem_iff]; tauto
    have hgap := step_sq_gap hX htri hu (hdir _ hab) h.opp
    rcases lt_or_gt_of_ne (show ht u s(a, b) ≠ ht u s(c, d) from fun he => by
      rw [he, sub_self] at hgap; norm_num at hgap) with hlt | hlt
    · exact ⟨_, hab, _, hcd, h.opp, hlt, hmem, h.cen_eq⟩
    · exact ⟨_, hcd, _, hab, oppositeSides_symm h.opp, hlt, fun z => (hmem z).trans or_comm,
        by rw [h.cen_eq, add_comm]⟩
  rcases h.crosses hT hc with hTab | hTbc
  · exact key h hTab
  · exact key h.rotate hTbc
lemma cen_sub_cone {R₁ R₂ : Finset Plane} (hR₁ : R₁ ∈ rhombi X) (hR₂ : R₂ ∈ rhombi X)
    (hc₁ : Crosses T R₁) (hc₂ : Crosses T R₂) (hne : R₁ ≠ R₂) :
    |inner ℝ (cen R₂ - cen R₁) u| * √3 < |inner ℝ (cen R₂ - cen R₁) (rot u)| := by
  obtain ⟨e1, he1, f1, hf1, o1, l1, m1, c1⟩ := cross_data hX htri hT hu hdir hR₁ hc₁
  obtain ⟨e2, he2, f2, hf2, o2, l2, m2, c2⟩ := cross_data hX htri hT hu hdir hR₂ hc₂
  obtain ⟨m, hm, hmin⟩ := T.exists_min_image (ht u) ⟨e1, he1⟩
  obtain ⟨k1, rfl⟩ := mem_range_iterate hX htri hT hu hdir hm hmin he1
  obtain ⟨k2, rfl⟩ := mem_range_iterate hX htri hT hu hdir hm hmin he2
  have hf1' : f1 = (upE X u)^[k1 + 1] m := by
    rw [Function.iterate_succ_apply', upE_eq hX htri hu hdir he1 o1 l1]
  have hf2' : f2 = (upE X u)^[k2 + 1] m := by
    rw [Function.iterate_succ_apply', upE_eq hX htri hu hdir he2 o2 l2]
  have hk : k1 ≠ k2 := by
    rintro rfl
    apply hne
    have : f1 = f2 := by rw [hf1', hf2']
    subst this
    ext z; rw [m1, m2]
  have gen : ∀ {Ra Rb : Finset Plane} {ka kb : ℕ} {fa fb : Sym2 Plane}, ka < kb →
      fa = (upE X u)^[ka + 1] m → fb = (upE X u)^[kb + 1] m →
      OppositeSides X ((upE X u)^[ka] m) fa → ht u ((upE X u)^[ka] m) < ht u fa →
      OppositeSides X ((upE X u)^[kb] m) fb → ht u ((upE X u)^[kb] m) < ht u fb →
      cen Ra = (1 / 2 : ℝ) • (mid ((upE X u)^[ka] m) + mid fa) →
      cen Rb = (1 / 2 : ℝ) • (mid ((upE X u)^[kb] m) + mid fb) →
      ConeLt u (cen Rb - cen Ra) := by
    intro Ra Rb ka kb fa fb hlt hfa hfb oa la ob lb ca cb
    have sa := step_coneLt hX htri hu hdir (iterate_upE_mem (u := u) hT hm ka) oa la
    have sb := step_coneLt hX htri hu hdir (iterate_upE_mem (u := u) hT hm kb) ob lb
    have mid_le := iterate_coneLe hX htri hT hu hdir hm (ka + 1) kb hlt
    rw [← hfa] at mid_le
    have : cen Rb - cen Ra = (1 / 2 : ℝ) • (mid fa - mid ((upE X u)^[ka] m)) +
        ((mid ((upE X u)^[kb] m) - mid fa) +
          (1 / 2 : ℝ) • (mid fb - mid ((upE X u)^[kb] m))) := by
      rw [ca, cb]; module
    rw [this]
    exact (sa.smul (by norm_num)).add_le (mid_le.add (sb.smul (by norm_num)).le)
  rcases lt_or_gt_of_ne hk with h | h
  · have := gen h hf1' hf2' o1 l1 o2 l2 c1 c2
    unfold ConeLt at this
    exact lt_of_lt_of_le this (le_abs_self _)
  · have := gen h hf2' hf1' o2 l2 o1 l1 c2 c1
    unfold ConeLt at this
    rw [← neg_sub, inner_neg_left, inner_neg_left, abs_neg, abs_neg]
    exact lt_of_lt_of_le this (le_abs_self _)
end
theorem tracks_cross_at_most_once_of_separated {X : Finset Plane} (hX : IsSeparated X)
    (htri : ¬ HasUnitTriangle X) {T T' : Finset (Sym2 Plane)} (hT : T ∈ tracks X)
    (hT' : T' ∈ tracks X) (hne : T ≠ T') :
    ((rhombi X).filter (fun R => Crosses T R ∧ Crosses T' R)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro R₁ h₁ R₂ h₂
  obtain ⟨hR₁, c₁, c₁'⟩ := Finset.mem_filter.1 h₁
  obtain ⟨hR₂, c₂, c₂'⟩ := Finset.mem_filter.1 h₂
  by_contra hR
  obtain ⟨e0, he0, hu0⟩ := exists_rep_of_mem_tracks hT
  obtain ⟨f0, hf0, hw0⟩ := exists_rep_of_mem_tracks hT'
  have hu : ‖dv e0‖ = 1 := norm_dv_of_mem_unitEdges hu0
  have hw : ‖dv f0‖ = 1 := norm_dv_of_mem_unitEdges hw0
  have hdirT : ∀ e ∈ T, DirOf (dv e0) e := fun e he => by
    rw [eq_trackOf_of_mem hT he0] at he; exact sameDir_of_mem_trackOf he
  have hdirT' : ∀ e ∈ T', DirOf (dv f0) e := fun e he => by
    rw [eq_trackOf_of_mem hT' hf0] at he; exact sameDir_of_mem_trackOf he
  have hadj : (crossingGraph X).Adj T T' := ⟨hne, hT, hT', R₁, hR₁, c₁, c₁'⟩
  have huw := abs_inner_lt_of_adj hX htri hadj he0 hf0
  obtain ⟨hΔ, h1⟩ := abs_inner_normalize_lt hu (cen_sub_cone hX htri hT hu hdirT hR₁ hR₂ c₁ c₂ hR)
  obtain ⟨-, h2⟩ := abs_inner_normalize_lt hw (cen_sub_cone hX htri hT' hw hdirT' hR₁ hR₂ c₁' c₂' hR)
  have hn : ‖‖cen R₂ - cen R₁‖⁻¹ • (cen R₂ - cen R₁)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hΔ)]
  exact no_three_spread_unit_vectors _ _ _ hn hu hw h1 huw h2
lemma sum_card_tracks (X : Finset Plane) : ∑ T ∈ tracks X, T.card = (rhombusEdges X).card := by
  rw [← Finset.card_biUnion]
  · congr 1
    ext e
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨T, hT, he⟩
      obtain ⟨e0, -, rfl⟩ := Finset.mem_image.1 hT
      exact (mem_trackOf.1 he).1
    · intro he
      exact ⟨trackOf X e, Finset.mem_image_of_mem _ he, mem_trackOf_self he⟩
  · intro T hT T' hT' hne
    show Disjoint T T'
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact hne ((eq_trackOf_of_mem hT h1).trans (eq_trackOf_of_mem hT' h2).symm)
lemma sum_trackLength {X : Finset Plane} (hX : IsSeparated X) (htri : ¬ HasUnitTriangle X) :
    ∑ T ∈ tracks X, trackLength X T = 2 * (rhombi X).card := by
  unfold trackLength
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun R hR => ?_
  rw [← Finset.card_filter]
  obtain ⟨T, hT, T', hT', hne, hiff⟩ := rhombus_two_tracks_of_separated hX htri hR
  have : (tracks X).filter (fun T'' => Crosses T'' R) = {T, T'} := by
    ext T''
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; exact (hiff T'' h1).1 h2
    · rintro (rfl | rfl)
      · exact ⟨hT, (hiff _ hT).2 (Or.inl rfl)⟩
      · exact ⟨hT', (hiff _ hT').2 (Or.inr rfl)⟩
  rw [this, Finset.card_pair hne]
theorem card_tracks_add_two_mul_card_rhombi_le {X : Finset Plane} (hX : IsSeparated X)
    (htri : ¬ HasUnitTriangle X) :
    (tracks X).card + 2 * (rhombi X).card ≤ (unitEdges X).card := by
  have h1 : ∑ T ∈ tracks X, (trackLength X T + 1) ≤ ∑ T ∈ tracks X, T.card :=
    Finset.sum_le_sum fun T hT => trackLength_add_one_le_card hX htri hT
  rw [Finset.sum_add_distrib, sum_trackLength hX htri, sum_card_tracks, Finset.sum_const,
    smul_eq_mul, mul_one] at h1
  have h2 : (rhombusEdges X).card ≤ (unitEdges X).card := Finset.card_le_card (Finset.filter_subset _ _)
  omega
end Erdos99
end
end TrackCross
section Release
open scoped BigOperators Real
noncomputable section
open Classical
namespace Erdos99
lemma affineSpan_eq_top_of_not_collinear {s : Set Plane} (h : ¬ Collinear ℝ s) :
    affineSpan ℝ s = ⊤ := by
  by_contra hne
  apply h
  rw [collinear_iff_finrank_le_one]
  have hs : s.Nonempty := by
    by_contra he; rw [Set.not_nonempty_iff_eq_empty] at he; subst he; exact h (collinear_empty _ _)
  have hv : vectorSpan ℝ s ≠ ⊤ := by
    intro hv; apply hne
    rw [← AffineSubspace.direction_eq_top_iff_of_nonempty ((affineSpan_nonempty ℝ).2 hs),
      direction_affineSpan, hv]
  have := Submodule.finrank_lt hv
  simp at this
  omega
lemma exists_support_vector {X : Finset Plane} (hcol : ¬ Collinear ℝ (X : Set Plane)) {x : Plane}
    (hfr : x ∈ frontier (convexHull ℝ (X : Set Plane))) :
    ∃ ν : Plane, ν ≠ 0 ∧ ∀ y ∈ X, inner ℝ ν y ≤ inner ℝ ν x := by
  set K := convexHull ℝ (X : Set Plane)
  have hint : (interior K).Nonempty :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.2 (affineSpan_eq_top_of_not_collinear hcol)
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point (convex_convexHull ℝ _).interior
    isOpen_interior hfr.2
  set ν := (InnerProductSpace.toDual ℝ Plane).symm f
  have hν : ∀ y, inner ℝ ν y = f y := fun y => InnerProductSpace.toDual_symm_apply
  refine ⟨ν, ?_, fun y hy => ?_⟩
  · intro h0
    obtain ⟨a, ha⟩ := hint
    have := hf a ha
    rw [← hν, ← hν, h0, inner_zero_left, inner_zero_left] at this
    exact lt_irrefl _ this
  · have hyK : y ∈ closure (interior K) := by
      rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hint]
      exact subset_closure (subset_convexHull ℝ _ hy)
    have hcl : closure (interior K) ⊆ {a | f a ≤ f x} :=
      closure_minimal (fun a ha => (hf a ha).le) (isClosed_le f.continuous continuous_const)
    rw [hν, hν]; exact hcl hyK
end Erdos99
end
end Release
section Pinned
open scoped BigOperators Real
noncomputable section
open Classical Module
namespace Erdos99
end Erdos99
end
end Pinned
section Polytope
open scoped BigOperators
noncomputable section
open Classical
namespace Erdos99
abbrev Space3 := EuclideanSpace ℝ (Fin 3)
variable {ι : Type*}
end Erdos99
end
end Polytope
end

section -- SkeletonChain.StrictStress
namespace E99.StrictStress
open Set Metric EuclideanGeometry Filter
open scoped InnerProductSpace Topology
theorem farkas {ι V : Type*} [AddCommGroup V] [Module ℝ V] (s : Finset ι)
    (a : ι → V →ₗ[ℝ] ℝ) (b : V →ₗ[ℝ] ℝ)
    (h : ∀ v : V, (∀ e ∈ s, 0 ≤ a e v) → 0 ≤ b v) :
    ∃ c : ι → ℝ, (∀ e ∈ s, 0 ≤ c e) ∧ ∀ v : V, b v = ∑ e ∈ s, c e * a e v := by
  classical
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    refine ⟨fun _ => 0, fun _ _ => le_rfl, fun v => ?_⟩
    have h1 := h v (by simp)
    have h2 := h (-v) (by simp)
    rw [map_neg] at h2
    rw [Finset.sum_empty]
    linarith
  | insert i t hi ih =>
    by_cases hcase : ∀ v : V, (∀ e ∈ t, 0 ≤ a e v) → 0 ≤ b v
    · obtain ⟨c, hc0, hc⟩ := ih a b hcase
      refine ⟨fun e => if e = i then 0 else c e, fun e he => ?_, fun v => ?_⟩
      · by_cases hei : e = i
        · simp [hei]
        · simp only [if_neg hei]
          exact hc0 e ((Finset.mem_insert.mp he).resolve_left hei)
      · rw [Finset.sum_insert hi]
        dsimp only
        rw [if_pos rfl, zero_mul, zero_add, hc v]
        refine Finset.sum_congr rfl fun e he => ?_
        rw [if_neg (fun h' : e = i => hi (h' ▸ he))]
    · obtain ⟨x, hx, hbx⟩ : ∃ x : V, (∀ e ∈ t, 0 ≤ a e x) ∧ b x < 0 := by
        by_contra hne
        exact hcase fun v hv => by
          by_contra hb
          exact hne ⟨v, hv, not_le.mp hb⟩
      have hα : a i x < 0 := by
        by_contra hcon
        have := h x ((Finset.forall_mem_insert _ _ _).mpr ⟨not_lt.mp hcon, hx⟩)
        linarith
      have hα0 : a i x ≠ 0 := ne_of_lt hα
      have hred : ∀ v : V, (∀ e ∈ t, 0 ≤ (a e - (a e x / a i x) • a i) v) →
          0 ≤ (b - (b x / a i x) • a i) v := by
        intro v hv
        have hy : ∀ e ∈ insert i t, 0 ≤ a e (v - (a i v / a i x) • x) := by
          refine (Finset.forall_mem_insert _ _ _).mpr ⟨?_, fun e he => ?_⟩
          · have h0 : a i (v - (a i v / a i x) • x) = 0 := by
              rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hα0, sub_self]
            exact le_of_eq h0.symm
          · have h1 := hv e he
            rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h1
            rw [map_sub, map_smul, smul_eq_mul]
            have e1 : a e v - a i v / a i x * a e x = a e v - a e x / a i x * a i v := by ring
            rw [e1]
            exact h1
        have key := h _ hy
        rw [map_sub, map_smul, smul_eq_mul] at key
        rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        have e2 : b v - b x / a i x * a i v = b v - a i v / a i x * b x := by ring
        rw [e2]
        exact key
      obtain ⟨c, hc0, hc⟩ := ih _ _ hred
      refine ⟨fun e => if e = i then (b x - ∑ f ∈ t, c f * a f x) / a i x else c e,
        fun e he => ?_, fun v => ?_⟩
      · by_cases hei : e = i
        · simp only [if_pos hei]
          refine div_nonneg_of_nonpos ?_ (le_of_lt hα)
          have : 0 ≤ ∑ f ∈ t, c f * a f x :=
            Finset.sum_nonneg fun f hf => mul_nonneg (hc0 f hf) (hx f hf)
          linarith
        · simp only [if_neg hei]
          exact hc0 e ((Finset.mem_insert.mp he).resolve_left hei)
      · have hv := hc v
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hv
        have e1 : ∑ e ∈ t, c e * (a e v - a e x / a i x * a i v)
            = ∑ e ∈ t, c e * a e v - (∑ e ∈ t, c e * a e x) / a i x * a i v := by
          rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          ring
        rw [e1] at hv
        rw [Finset.sum_insert hi]
        dsimp only
        rw [if_pos rfl]
        have e3 : ∑ e ∈ t, (if e = i then (b x - ∑ f ∈ t, c f * a f x) / a i x else c e) * a e v
            = ∑ e ∈ t, c e * a e v := by
          refine Finset.sum_congr rfl fun e he => ?_
          rw [if_neg (fun h' : e = i => hi (h' ▸ he))]
        rw [e3]
        linear_combination hv
theorem stiemke_pointwise {ι V : Type*} [AddCommGroup V] [Module ℝ V] (s : Finset ι)
    (a : ι → V →ₗ[ℝ] ℝ)
    (h : ∀ v : V, (∀ e ∈ s, 0 ≤ a e v) → ∀ e ∈ s, a e v = 0) :
    ∃ μ : ι → ℝ, (∀ e ∈ s, 0 < μ e) ∧ ∀ v : V, ∑ e ∈ s, μ e * a e v = 0 := by
  classical
  have key : ∀ e ∈ s, ∃ c : ι → ℝ, (∀ f ∈ s, 0 ≤ c f) ∧
      ∀ v : V, -(a e v) = ∑ f ∈ s, c f * a f v := by
    intro e he
    obtain ⟨c, hc0, hc⟩ := farkas s a (-(a e)) (fun v hv => by
      rw [LinearMap.neg_apply, h v hv e he, neg_zero])
    exact ⟨c, hc0, fun v => by rw [← hc v, LinearMap.neg_apply]⟩
  choose! c hc0 hc using key
  refine ⟨fun f => 1 + ∑ e ∈ s, c e f, fun f hf => ?_, fun v => ?_⟩
  · have : 0 ≤ ∑ e ∈ s, c e f := Finset.sum_nonneg fun e he => hc0 e he f hf
    linarith
  · have h1 : ∑ f ∈ s, (1 + ∑ e ∈ s, c e f) * a f v
        = ∑ f ∈ s, a f v + ∑ e ∈ s, ∑ f ∈ s, c e f * a f v := by
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [add_mul, one_mul, Finset.sum_mul]
    have h2 : ∑ e ∈ s, ∑ f ∈ s, c e f * a f v = ∑ e ∈ s, -(a e v) :=
      Finset.sum_congr rfl fun e he => (hc e he v).symm
    rw [h1, h2, Finset.sum_neg_distrib, add_neg_cancel]
theorem stiemke {ι V : Type*} [AddCommGroup V] [Module ℝ V] (s : Finset ι)
    (a : ι → V →ₗ[ℝ] ℝ) :
    (¬ ∃ v : V, (∀ e ∈ s, 0 ≤ a e v) ∧ ∃ e ∈ s, 0 < a e v) ↔
      ∃ μ : ι → ℝ, (∀ e ∈ s, 0 < μ e) ∧ ∑ e ∈ s, μ e • a e = 0 := by
  constructor
  · intro h
    obtain ⟨μ, hμ, hsum⟩ := stiemke_pointwise s a (fun v hv e he => by
      by_contra hne
      exact h ⟨v, hv, e, he, lt_of_le_of_ne (hv e he) (Ne.symm hne)⟩)
    refine ⟨μ, hμ, LinearMap.ext fun v => ?_⟩
    rw [LinearMap.sum_apply, LinearMap.zero_apply, ← hsum v]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [LinearMap.smul_apply, smul_eq_mul]
  · rintro ⟨μ, hμ, hsum⟩ ⟨v, hv, e₀, he₀, hpos⟩
    have h0 : ∑ e ∈ s, μ e * a e v = 0 := by
      have := LinearMap.congr_fun hsum v
      rw [LinearMap.sum_apply, LinearMap.zero_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [LinearMap.smul_apply, smul_eq_mul]
    have h1 : 0 < ∑ e ∈ s, μ e * a e v :=
      Finset.sum_pos' (fun e he => mul_nonneg (le_of_lt (hμ e he)) (hv e he))
        ⟨e₀, he₀, mul_pos (hμ e₀ he₀) hpos⟩
    linarith
open E99.ContactMinimal
noncomputable def edgeFun (p q : R2d) : (R2d → R2d) →ₗ[ℝ] ℝ where
  toFun v := ⟪p - q, v p - v q⟫_ℝ
  map_add' v w := by
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, inner_add_right]
  map_smul' c v := by
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, real_inner_smul_right, RingHom.id_apply,
      smul_eq_mul]
lemma edgeFun_apply (p q : R2d) (v : R2d → R2d) : edgeFun p q v = ⟪p - q, v p - v q⟫_ℝ := rfl
lemma edgeFun_swap (p q : R2d) (v : R2d → R2d) : edgeFun q p v = edgeFun p q v := by
  rw [edgeFun_apply, edgeFun_apply, ← neg_sub p q, ← neg_sub (v p) (v q), inner_neg_neg]
def diamFields (A : Finset R2d) : Submodule ℝ (R2d → R2d) :=
  { carrier := {v | ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set R2d) → v p = v q}, add_mem' := by
      intro v w hv hw p hp q hq h
      rw [Pi.add_apply, Pi.add_apply, hv p hp q hq h, hw p hp q hq h]
    zero_mem' := fun _ _ _ _ _ => rfl
    smul_mem' := by
      intro c v hv p hp q hq h
      rw [Pi.smul_apply, Pi.smul_apply, hv p hp q hq h] }
noncomputable def force (A : Finset R2d) (μ : R2d → R2d → ℝ) (p : R2d) : R2d :=
  ∑ q ∈ A.filter (fun q => dist p q = 1), μ p q • (p - q)
def IsStrictStress (A : Finset R2d) (μ : R2d → R2d → ℝ) : Prop :=
  (∀ p q, μ p q = μ q p) ∧ (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 < μ p q) ∧
    ∀ v : R2d → R2d, (∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set R2d) → v p = v q) →
      ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1),
        μ z.1 z.2 * ⟪z.1 - z.2, v z.1 - v z.2⟫_ℝ = 0
theorem exists_isStrictStress {n : ℕ} {A : Finset R2d} (hA : IsContactMinimal n A) :
    ∃ μ : R2d → R2d → ℝ, IsStrictStress A μ := by
  have hmemU : ∀ z : R2d × R2d, z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1) ↔
      z.1 ∈ A ∧ z.2 ∈ A ∧ dist z.1 z.2 = 1 := by
    intro z
    rw [Finset.mem_filter, Finset.mem_product, and_assoc]
  obtain ⟨μ₀, hμ₀, hsum⟩ := stiemke_pointwise ((A ×ˢ A).filter (fun z => dist z.1 z.2 = 1))
    (fun z => (edgeFun z.1 z.2).domRestrict (diamFields A)) (by
      intro v hv z hz
      have hstar := perturbation hA v.1
        (fun p hp q hq hpq => by
          have h0 := hv (p, q) ((hmemU _).mpr ⟨hp, hq, hpq⟩)
          rw [LinearMap.domRestrict_apply, edgeFun_apply] at h0
          exact h0)
        (fun p hp q hq hpq => v.2 p hp q hq hpq)
      obtain ⟨h1, h2, h3⟩ := (hmemU z).mp hz
      rw [LinearMap.domRestrict_apply, edgeFun_apply, hstar z.1 h1 z.2 h2 h3, sub_self,
        inner_zero_right])
  refine ⟨fun p q => μ₀ (p, q) + μ₀ (q, p), fun p q => add_comm _ _,
    fun p hp q hq hpq => ?_, fun v hv => ?_⟩
  · have h1 := hμ₀ (p, q) ((hmemU _).mpr ⟨hp, hq, hpq⟩)
    have h2 := hμ₀ (q, p) ((hmemU _).mpr ⟨hq, hp, by rw [dist_comm]; exact hpq⟩)
    exact add_pos h1 h2
  · have h1 := hsum ⟨v, hv⟩
    simp only [LinearMap.domRestrict_apply, edgeFun_apply] at h1
    have h2 : ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1),
          μ₀ z.swap * ⟪z.1 - z.2, v z.1 - v z.2⟫_ℝ
        = ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1),
          μ₀ z * ⟪z.1 - z.2, v z.1 - v z.2⟫_ℝ := by
      refine Finset.sum_equiv (Equiv.prodComm R2d R2d) (fun z => ?_) (fun z _ => ?_)
      · rw [hmemU, hmemU]
        show _ ↔ z.2 ∈ A ∧ z.1 ∈ A ∧ dist z.2 z.1 = 1
        rw [dist_comm z.2 z.1]
        tauto
      · show _ = μ₀ z.swap * ⟪z.2 - z.1, v z.2 - v z.1⟫_ℝ
        rw [← neg_sub z.1 z.2, ← neg_sub (v z.1) (v z.2), inner_neg_neg]
    have h3 : ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1),
          (μ₀ (z.1, z.2) + μ₀ (z.2, z.1)) * ⟪z.1 - z.2, v z.1 - v z.2⟫_ℝ
        = ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1),
            μ₀ z * ⟪z.1 - z.2, v z.1 - v z.2⟫_ℝ
          + ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1),
            μ₀ z.swap * ⟪z.1 - z.2, v z.1 - v z.2⟫_ℝ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => add_mul _ _ _
    show ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1),
      (μ₀ (z.1, z.2) + μ₀ (z.2, z.1)) * ⟪z.1 - z.2, v z.1 - v z.2⟫_ℝ = 0
    rw [h3, h2, h1, add_zero]
theorem sum_unit_pairs_eq (A : Finset R2d) (μ : R2d → R2d → ℝ) (hμ : ∀ p q, μ p q = μ q p)
    (v : R2d → R2d) :
    ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1),
        μ z.1 z.2 * ⟪z.1 - z.2, v z.1 - v z.2⟫_ℝ
      = 2 * ∑ p ∈ A, ⟪force A μ p, v p⟫_ℝ := by
  have hswap : ∀ g : R2d → R2d → ℝ,
      ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1), g z.1 z.2
        = ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1), g z.2 z.1 := by
    intro g
    refine Finset.sum_equiv (Equiv.prodComm R2d R2d) (fun z => ?_) (fun z _ => rfl)
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_product]
    show _ ↔ (z.2 ∈ A ∧ z.1 ∈ A) ∧ dist z.2 z.1 = 1
    rw [dist_comm z.2 z.1]
    tauto
  have h1 : ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1),
        μ z.1 z.2 * ⟪z.1 - z.2, v z.1 - v z.2⟫_ℝ
      = ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1), μ z.1 z.2 * ⟪z.1 - z.2, v z.1⟫_ℝ
        - ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1),
          μ z.1 z.2 * ⟪z.1 - z.2, v z.2⟫_ℝ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [inner_sub_right, mul_sub]
  have h2 : ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1),
        μ z.1 z.2 * ⟪z.1 - z.2, v z.2⟫_ℝ
      = -∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1),
          μ z.1 z.2 * ⟪z.1 - z.2, v z.1⟫_ℝ := by
    have h := hswap (fun p q => μ p q * ⟪p - q, v q⟫_ℝ)
    rw [h, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hμ z.2 z.1, ← neg_sub z.1 z.2, inner_neg_left, mul_neg]
  have h3 : ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1),
        μ z.1 z.2 * ⟪z.1 - z.2, v z.1⟫_ℝ
      = ∑ p ∈ A, ⟪force A μ p, v p⟫_ℝ := by
    rw [Finset.sum_finset_product ((A ×ˢ A).filter (fun z => dist z.1 z.2 = 1)) A
      (fun p => A.filter (fun q => dist p q = 1)) (fun z => by
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter, and_assoc])]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [force, sum_inner]
    exact Finset.sum_congr rfl fun q _ => (real_inner_smul_left _ _ _).symm
  rw [h1, h2, h3]
  ring
theorem IsStrictStress.sum_force_inner {A : Finset R2d} {μ : R2d → R2d → ℝ}
    (h : IsStrictStress A μ) (v : R2d → R2d)
    (hv : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set R2d) → v p = v q) :
    ∑ p ∈ A, ⟪force A μ p, v p⟫_ℝ = 0 := by
  have h1 := h.2.2 v hv
  rw [sum_unit_pairs_eq A μ h.1 v] at h1
  linarith
theorem IsStrictStress.sum_force_eq_zero {A : Finset R2d} {μ : R2d → R2d → ℝ}
    (h : IsStrictStress A μ) {S : Finset R2d} (hSA : S ⊆ A)
    (hS : ∀ p ∈ S, ∀ q ∈ A, dist p q = diam (A : Set R2d) → q ∈ S) :
    ∑ p ∈ S, force A μ p = 0 := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : R2d, F = ∑ p ∈ S, force A μ p := ⟨_, rfl⟩
  rw [← hF]
  have h1 := h.sum_force_inner (fun p => if p ∈ S then F else 0) (by
    intro p hp q hq hpq
    have hiff : p ∈ S ↔ q ∈ S :=
      ⟨fun hpS => hS p hpS q hq hpq,
        fun hqS => hS q hqS p hp (by rw [dist_comm]; exact hpq)⟩
    by_cases hpS : p ∈ S
    · rw [if_pos hpS, if_pos (hiff.mp hpS)]
    · rw [if_neg hpS, if_neg (fun hqS => hpS (hiff.mpr hqS))])
  have h2 : ∑ p ∈ A, ⟪force A μ p, if p ∈ S then F else 0⟫_ℝ = ∑ p ∈ S, ⟪force A μ p, F⟫_ℝ := by
    refine (Finset.sum_subset hSA ?_).symm.trans ?_
    · intro p _ hpS
      rw [if_neg hpS, inner_zero_right]
    · exact Finset.sum_congr rfl fun p hpS => by rw [if_pos hpS]
  rw [h2, ← sum_inner, ← hF] at h1
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp h1
theorem IsStrictStress.force_eq_zero {A : Finset R2d} {μ : R2d → R2d → ℝ}
    (h : IsStrictStress A μ) {p : R2d} (hp : p ∈ A)
    (hpd : ∀ q ∈ A, dist p q ≠ diam (A : Set R2d)) : force A μ p = 0 := by
  have h1 := h.sum_force_eq_zero (S := {p}) (Finset.singleton_subset_iff.mpr hp) (by
    intro x hx q hq hxq
    rw [Finset.mem_singleton] at hx
    rw [hx] at hxq
    exact absurd hxq (hpd q hq))
  rw [Finset.sum_singleton] at h1
  exact h1
theorem strict_stress {n : ℕ} {A : Finset R2d} (hA : IsContactMinimal n A) :
    ∃ μ : R2d → R2d → ℝ, (∀ p q, μ p q = μ q p) ∧
      (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 < μ p q) ∧
      (∀ v : R2d → R2d, (∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set R2d) → v p = v q) →
        ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1),
          μ z.1 z.2 * ⟪z.1 - z.2, v z.1 - v z.2⟫_ℝ = 0) ∧
      (∀ S : Finset R2d, S ⊆ A →
        (∀ p ∈ S, ∀ q ∈ A, dist p q = diam (A : Set R2d) → q ∈ S) →
        ∑ p ∈ S, ∑ q ∈ A.filter (fun q => dist p q = 1), μ p q • (p - q) = 0) ∧
      (∀ p ∈ A, (∀ q ∈ A, dist p q ≠ diam (A : Set R2d)) →
        ∑ q ∈ A.filter (fun q => dist p q = 1), μ p q • (p - q) = 0) := by
  obtain ⟨μ, hμ⟩ := exists_isStrictStress hA
  exact ⟨μ, hμ.1, hμ.2.1, hμ.2.2, fun S hSA hS => hμ.sum_force_eq_zero hSA hS,
    fun p hp hpd => hμ.force_eq_zero hp hpd⟩
theorem finrank_le_of_common_kernel {ι V V' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] [FiniteDimensional ℝ V'] (s : Finset ι)
    (a : ι → V →ₗ[ℝ] ℝ) (g : V →ₗ[ℝ] V')
    (hg : ∀ v : V, (∀ e ∈ s, a e v = 0) → g v = 0 → v = 0) :
    Module.finrank ℝ V ≤ Module.finrank ℝ V' + s.card := by
  have hinj : Function.Injective ((LinearMap.pi fun e : ↥s => a e.1).prod g) := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    have h1 : (LinearMap.pi fun e : ↥s => a e.1) v = 0 := congrArg Prod.fst hv
    exact hg v (fun e he => congrFun h1 ⟨e, he⟩) (congrArg Prod.snd hv)
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
  omega
theorem finrank_add_one_le_of_relation {ι V V' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] [FiniteDimensional ℝ V'] (s : Finset ι)
    (a : ι → V →ₗ[ℝ] ℝ) (μ : ι → ℝ) (g : V →ₗ[ℝ] V')
    (hg : ∀ v : V, (∀ e ∈ s, a e v = 0) → g v = 0 → v = 0)
    {e₀ : ι} (he₀ : e₀ ∈ s) (hμ : μ e₀ ≠ 0) (hsum : ∀ v : V, ∑ e ∈ s, μ e * a e v = 0) :
    Module.finrank ℝ V + 1 ≤ Module.finrank ℝ V' + s.card := by
  classical
  have h1 := finrank_le_of_common_kernel (s.erase e₀) a g (fun v hv hgv => by
    have h4 : μ e₀ * a e₀ v + ∑ e ∈ s.erase e₀, μ e * a e v = 0 :=
      (Finset.add_sum_erase s (fun e => μ e * a e v) he₀).trans (hsum v)
    have h5 : ∑ e ∈ s.erase e₀, μ e * a e v = 0 :=
      Finset.sum_eq_zero fun e he => by rw [hv e he, mul_zero]
    rw [h5, add_zero] at h4
    refine hg v (fun e he => ?_) hgv
    by_cases hee : e = e₀
    · rw [hee]
      exact (mul_eq_zero.mp h4).resolve_left hμ
    · exact hv e (Finset.mem_erase.mpr ⟨hee, he⟩))
  rw [Finset.card_erase_of_mem he₀] at h1
  have h2 : 0 < s.card := Finset.card_pos.mpr ⟨e₀, he₀⟩
  omega
theorem exists_orientation {α : Type*} (E : Finset (α × α)) (hswap : ∀ z ∈ E, z.swap ∈ E)
    (hne : ∀ z ∈ E, z.1 ≠ z.2) :
    ∃ E' : Finset (α × α), E' ⊆ E ∧ (∀ z ∈ E, z ∈ E' ∨ z.swap ∈ E') ∧ E.card = 2 * E'.card ∧
      ∀ F : α × α → ℝ, (∀ z ∈ E, F z.swap = F z) → ∑ z ∈ E, F z = 2 * ∑ z ∈ E', F z := by
  classical
  let _ : LinearOrder α := Classical.choose (exists_wellFoundedLT α)
  have hmem : ∀ z : α × α, z ∈ E.filter (fun z => ¬ z.1 < z.2) ↔
      Equiv.prodComm α α z ∈ E.filter (fun z => z.1 < z.2) := by
    intro z
    rw [Finset.mem_filter, Finset.mem_filter]
    show z ∈ E ∧ ¬ z.1 < z.2 ↔ z.swap ∈ E ∧ z.2 < z.1
    constructor
    · rintro ⟨hz, hlt⟩
      exact ⟨hswap z hz, lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm (hne z hz))⟩
    · rintro ⟨hz, hlt⟩
      have hz' : z.swap.swap ∈ E := hswap _ hz
      exact ⟨hz', not_lt.mpr (le_of_lt hlt)⟩
  refine ⟨E.filter (fun z => z.1 < z.2), Finset.filter_subset _ _, fun z hz => ?_, ?_,
    fun F hF => ?_⟩
  · by_cases h : z.1 < z.2
    · exact Or.inl (Finset.mem_filter.mpr ⟨hz, h⟩)
    · exact Or.inr ((hmem z).mp (Finset.mem_filter.mpr ⟨hz, h⟩))
  · have h1 := Finset.card_filter_add_card_filter_not (s := E) (fun z : α × α => z.1 < z.2)
    have h2 := Finset.card_equiv (Equiv.prodComm α α) hmem
    omega
  · have h1 := Finset.sum_filter_add_sum_filter_not E (fun z : α × α => z.1 < z.2) F
    have h2 : ∑ z ∈ E.filter (fun z => ¬ z.1 < z.2), F z
        = ∑ z ∈ E.filter (fun z => z.1 < z.2), F z :=
      Finset.sum_equiv (Equiv.prodComm α α) hmem
        (fun z hz => (hF z (Finset.mem_filter.mp hz).1).symm)
    linarith
lemma finrank_fun_plane (ι : Type*) [Finite ι] :
    Module.finrank ℝ (ι → R2d) = 2 * Nat.card ι := by
  have := Fintype.ofFinite ι
  rw [Module.finrank_pi_fintype ℝ, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    finrank_euclideanSpace_fin, Nat.card_eq_fintype_card, mul_comm]
lemma finrank_fun_real (ι : Type*) [Finite ι] : Module.finrank ℝ (ι → ℝ) = Nat.card ι := by
  have := Fintype.ofFinite ι
  rw [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]
lemma exists_extension {ι M : Type*} [AddCommGroup M] [Module ℝ M] (S : Finset R2d)
    (c : S → ι) :
    ∃ L : (ι → M) →ₗ[ℝ] (R2d → M),
      (∀ (w : ι → M) (p : R2d) (hp : p ∈ S), L w p = w (c ⟨p, hp⟩)) ∧
      ∀ (w : ι → M) (p : R2d), p ∉ S → L w p = 0 := by
  classical
  exact ⟨{ toFun := fun w p => if h : p ∈ S then w (c ⟨p, h⟩) else 0
           map_add' := fun w w' => funext fun p => by by_cases h : p ∈ S <;> simp [h]
           map_smul' := fun a w => funext fun p => by by_cases h : p ∈ S <;> simp [h] },
    fun w p hp => dif_pos hp, fun w p hp => dif_neg hp⟩
noncomputable def diffFun (p q : R2d) : (R2d → ℝ) →ₗ[ℝ] ℝ where
  toFun f := f p - f q
  map_add' f g := by rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
  map_smul' c f := by rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, RingHom.id_apply]
abbrev DiamClassIn (A S : Finset R2d) : Type :=
  Quot (fun p q : S => dist (p : R2d) q = diam (A : Set R2d))
abbrev ContactComponentIn (A S : Finset R2d) : Type :=
  Quot (fun p q : S => dist (p : R2d) q = 1 ∨ dist (p : R2d) q = diam (A : Set R2d))
abbrev DiamClass (A : Finset R2d) : Type := DiamClassIn A A
abbrev ContactComponent (A : Finset R2d) : Type := ContactComponentIn A A
lemma diamClassIn_eq_iff {A S : Finset R2d} (p q : S) :
    (Quot.mk _ p : DiamClassIn A S) = Quot.mk _ q ↔
      Relation.EqvGen (fun p q : S => dist (p : R2d) q = diam (A : Set R2d)) p q := Quot.eq
lemma contactComponentIn_eq_iff {A S : Finset R2d} (p q : S) :
    (Quot.mk _ p : ContactComponentIn A S) = Quot.mk _ q ↔
      Relation.EqvGen
        (fun p q : S => dist (p : R2d) q = 1 ∨ dist (p : R2d) q = diam (A : Set R2d)) p q :=
  Quot.eq
lemma card_contactComponentIn_le (A S : Finset R2d) :
    Nat.card (ContactComponentIn A S) ≤ Nat.card (DiamClassIn A S) := by
  refine Nat.card_le_card_of_surjective
    (Quot.lift (fun p : S => (Quot.mk _ p : ContactComponentIn A S))
      (fun _ _ h => Quot.sound (Or.inr h)) : DiamClassIn A S → ContactComponentIn A S)
    fun κ => ?_
  obtain ⟨p, rfl⟩ := Quot.exists_rep κ
  exact ⟨Quot.mk _ p, rfl⟩
theorem card_le_card_diamClassIn_add {A S : Finset R2d} (hd : diam (A : Set R2d) ≠ 0) :
    ∃ d : ℕ, ((S ×ˢ S).filter (fun z => dist z.1 z.2 = diam (A : Set R2d))).card = 2 * d ∧
      S.card ≤ Nat.card (DiamClassIn A S) + d := by
  classical
  have hE : ∀ z : R2d × R2d, z ∈ (S ×ˢ S).filter (fun z => dist z.1 z.2 = diam (A : Set R2d)) ↔
      z.1 ∈ S ∧ z.2 ∈ S ∧ dist z.1 z.2 = diam (A : Set R2d) := fun z => by
    rw [Finset.mem_filter, Finset.mem_product, and_assoc]
  obtain ⟨E', -, hor, hcard, -⟩ :=
    exists_orientation ((S ×ˢ S).filter (fun z => dist z.1 z.2 = diam (A : Set R2d)))
      (fun z hz => by
        obtain ⟨h1, h2, h3⟩ := (hE z).mp hz
        exact (hE _).mpr ⟨h2, h1, (dist_comm _ _).trans h3⟩)
      (fun z hz h => by
        have h3 := ((hE z).mp hz).2.2
        rw [h, dist_self] at h3
        exact hd h3.symm)
  obtain ⟨X, hX, -⟩ := exists_extension (M := ℝ) S (fun p : S => p)
  have key := finrank_le_of_common_kernel E' (fun z : R2d × R2d => (diffFun z.1 z.2).comp X)
    (LinearMap.funLeft ℝ ℝ (fun κ : DiamClassIn A S => Quot.out κ))
    (fun f hf hσ => by
      have hK : ∀ a b : S, dist (a : R2d) b = diam (A : Set R2d) → f a = f b := by
        intro a b h
        have hX1 : X f a.1 - X f b.1 = 0 := by
          rcases hor (a.1, b.1) ((hE _).mpr ⟨a.2, b.2, h⟩) with h' | h'
          · exact hf _ h'
          · have h1 : X f b.1 - X f a.1 = 0 := hf _ h'
            linarith
        rw [hX f a.1 a.2, hX f b.1 b.2] at hX1
        exact sub_eq_zero.mp hX1
      obtain ⟨f', hf'⟩ : ∃ f' : DiamClassIn A S → ℝ, ∀ a : S, f' (Quot.mk _ a) = f a :=
        ⟨Quot.lift f hK, fun _ => rfl⟩
      funext a
      have h1 : f' (Quot.mk _ (Quot.out (Quot.mk _ a : DiamClassIn A S))) = f' (Quot.mk _ a) :=
        congrArg f' (Quot.out_eq _)
      rw [hf', hf'] at h1
      have h2 : f (Quot.out (Quot.mk _ a : DiamClassIn A S)) = 0 := congrFun hσ (Quot.mk _ a)
      exact h1.symm.trans h2)
  have hS : Nat.card S = S.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [finrank_fun_real, finrank_fun_real, hS] at key
  exact ⟨E'.card, hcard, key⟩
theorem unit_pair_count_of_closed {n : ℕ} {A S : Finset R2d} (hA : IsContactMinimal n A)
    (hSA : S ⊆ A)
    (hS : ∀ p ∈ S, ∀ q ∈ A, dist p q = 1 ∨ dist p q = diam (A : Set R2d) → q ∈ S)
    (hne : ∃ p ∈ S, ∃ q ∈ S, dist p q = 1) :
    ∃ m : ℕ, unitPairs S = 2 * m ∧
      2 * Nat.card (DiamClassIn A S) + 1 ≤ m + 2 * Nat.card (ContactComponentIn A S) := by
  classical
  obtain ⟨μ, hμsymm, hμpos, hμsum⟩ := exists_isStrictStress hA
  obtain ⟨p₀, hp₀, q₀, hq₀, hpq₀⟩ := hne
  have hE : ∀ (B : Finset R2d) (z : R2d × R2d),
      z ∈ (B ×ˢ B).filter (fun z => dist z.1 z.2 = 1) ↔
        z.1 ∈ B ∧ z.2 ∈ B ∧ dist z.1 z.2 = 1 := fun B z => by
    rw [Finset.mem_filter, Finset.mem_product, and_assoc]
  have hS' : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 ∨ dist p q = diam (A : Set R2d) →
      (p ∈ S ↔ q ∈ S) := fun p hp q hq h =>
    ⟨fun hpS => hS p hpS q hq h, fun hqS => hS q hqS p hp (by rw [dist_comm q p]; exact h)⟩
  obtain ⟨E', hsub, hor, hcard, hsumE⟩ :=
    exists_orientation ((S ×ˢ S).filter (fun z => dist z.1 z.2 = 1))
      (fun z hz => by
        obtain ⟨h1, h2, h3⟩ := (hE S z).mp hz
        exact (hE S _).mpr ⟨h2, h1, (dist_comm _ _).trans h3⟩)
      (fun z hz h => by
        have h3 := ((hE S z).mp hz).2.2
        rw [h, dist_self] at h3
        exact zero_ne_one h3)
  obtain ⟨L, hL, hL0⟩ := exists_extension (M := R2d) S
    (fun p : S => (Quot.mk _ p : DiamClassIn A S))
  have hLD : ∀ (w : DiamClassIn A S → R2d), ∀ p ∈ A, ∀ q ∈ A,
      dist p q = diam (A : Set R2d) → L w p = L w q := by
    intro w p hp q hq h
    by_cases hpS : p ∈ S
    · have hqS : q ∈ S := (hS' p hp q hq (Or.inr h)).mp hpS
      rw [hL w p hpS, hL w q hqS]
      exact congrArg w (Quot.sound h)
    · have hqS : q ∉ S := fun hqS => hpS ((hS' p hp q hq (Or.inr h)).mpr hqS)
      rw [hL0 w p hpS, hL0 w q hqS]
  have hLU : ∀ (w : DiamClassIn A S → R2d), ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → p ∉ S →
      L w p - L w q = 0 := by
    intro w p hp q hq h hpS
    have hqS : q ∉ S := fun hqS => hpS ((hS' p hp q hq (Or.inl h)).mpr hqS)
    rw [hL0 w p hpS, hL0 w q hqS, sub_zero]
  have hsum : ∀ w : DiamClassIn A S → R2d,
      ∑ z ∈ E', μ z.1 z.2 * ((edgeFun z.1 z.2).comp L) w = 0 := by
    intro w
    have h1 := hμsum (L w) (hLD w)
    have h0 : ∑ z ∈ (S ×ˢ S).filter (fun z => dist z.1 z.2 = 1),
          μ z.1 z.2 * ⟪z.1 - z.2, L w z.1 - L w z.2⟫_ℝ
        = ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1),
          μ z.1 z.2 * ⟪z.1 - z.2, L w z.1 - L w z.2⟫_ℝ := by
      refine Finset.sum_subset (fun z hz => ?_) (fun z hz hzS => ?_)
      · obtain ⟨h1, h2, h3⟩ := (hE S z).mp hz
        exact (hE A z).mpr ⟨hSA h1, hSA h2, h3⟩
      · obtain ⟨h1, h2, h3⟩ := (hE A z).mp hz
        have hpS : z.1 ∉ S := fun hpS =>
          hzS ((hE S z).mpr ⟨hpS, (hS' z.1 h1 z.2 h2 (Or.inl h3)).mp hpS, h3⟩)
        rw [hLU w z.1 h1 z.2 h2 h3 hpS, inner_zero_right, mul_zero]
    have h2 := hsumE (fun z => μ z.1 z.2 * ⟪z.1 - z.2, L w z.1 - L w z.2⟫_ℝ)
      (fun z _ => by
        show μ z.2 z.1 * ⟪z.2 - z.1, L w z.2 - L w z.1⟫_ℝ = _
        rw [hμsymm z.2 z.1, ← neg_sub z.1 z.2, ← neg_sub (L w z.1) (L w z.2),
          inner_neg_neg])
    show ∑ z ∈ E', μ z.1 z.2 * ⟪z.1 - z.2, L w z.1 - L w z.2⟫_ℝ = 0
    linarith
  have hg : ∀ w : DiamClassIn A S → R2d,
      (∀ z ∈ E', ((edgeFun z.1 z.2).comp L) w = 0) →
      LinearMap.funLeft ℝ R2d
        (fun κ : ContactComponentIn A S => (Quot.mk _ (Quot.out κ) : DiamClassIn A S)) w = 0 →
      w = 0 := by
    intro w hw hσ
    have hu : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → L w p = L w q := by
      refine perturbation hA (L w) (fun p hp q hq hpq => ?_) (hLD w)
      by_cases hpS : p ∈ S
      · have hqS : q ∈ S := (hS' p hp q hq (Or.inl hpq)).mp hpS
        rcases hor (p, q) ((hE S _).mpr ⟨hpS, hqS, hpq⟩) with h | h
        · have h0 : ⟪p - q, L w p - L w q⟫_ℝ = 0 := by
            simpa only [LinearMap.comp_apply, edgeFun_apply] using hw (p, q) h
          exact le_of_eq h0.symm
        · have h0 : ⟪q - p, L w q - L w p⟫_ℝ = 0 := by
            simpa only [LinearMap.comp_apply, edgeFun_apply] using hw (q, p) h
          have h1 : ⟪p - q, L w p - L w q⟫_ℝ = ⟪q - p, L w q - L w p⟫_ℝ := by
            rw [← neg_sub q p, ← neg_sub (L w q) (L w p), inner_neg_neg]
          exact le_of_eq (h1.trans h0).symm
      · have h0 : ⟪p - q, L w p - L w q⟫_ℝ = 0 := by
          rw [hLU w p hp q hq hpq hpS, inner_zero_right]
        exact le_of_eq h0.symm
    have hK : ∀ a b : S,
        (dist (a : R2d) b = 1 ∨ dist (a : R2d) b = diam (A : Set R2d)) →
        w (Quot.mk _ a) = w (Quot.mk _ b) := by
      intro a b h
      rcases h with h | h
      · have h1 := hu a.1 (hSA a.2) b.1 (hSA b.2) h
        rw [hL w a.1 a.2, hL w b.1 b.2] at h1
        exact h1
      · exact congrArg w (Quot.sound h)
    obtain ⟨f, hf⟩ : ∃ f : ContactComponentIn A S → R2d,
        ∀ a : S, f (Quot.mk _ a) = w (Quot.mk _ a) :=
      ⟨Quot.lift (fun a : S => w (Quot.mk _ a)) hK, fun _ => rfl⟩
    funext c
    obtain ⟨p, rfl⟩ := Quot.exists_rep c
    have h1 : f (Quot.mk _ (Quot.out (Quot.mk _ p : ContactComponentIn A S)))
        = f (Quot.mk _ p) := congrArg f (Quot.out_eq _)
    rw [hf, hf] at h1
    have h2 : w (Quot.mk _ (Quot.out (Quot.mk _ p : ContactComponentIn A S))) = 0 :=
      congrFun hσ (Quot.mk _ p)
    exact h1.symm.trans h2
  obtain ⟨e₀, he₀⟩ : ∃ e₀, e₀ ∈ E' :=
    (hor (p₀, q₀) ((hE S _).mpr ⟨hp₀, hq₀, hpq₀⟩)).elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)
  have hμ₀ : μ e₀.1 e₀.2 ≠ 0 := by
    obtain ⟨h1, h2, h3⟩ := (hE S e₀).mp (hsub he₀)
    exact ne_of_gt (hμpos _ (hSA h1) _ (hSA h2) h3)
  have key := finrank_add_one_le_of_relation E'
    (fun z : R2d × R2d => (edgeFun z.1 z.2).comp L) (fun z => μ z.1 z.2)
    (LinearMap.funLeft ℝ R2d
      (fun κ : ContactComponentIn A S => (Quot.mk _ (Quot.out κ) : DiamClassIn A S)))
    hg he₀ hμ₀ hsum
  rw [finrank_fun_plane, finrank_fun_plane] at key
  have key' : 2 * Nat.card (DiamClassIn A S) + 1
      ≤ 2 * Nat.card (ContactComponentIn A S) + E'.card := key
  exact ⟨E'.card, hcard, by omega⟩
theorem unit_pair_count {n : ℕ} {A : Finset R2d} (hA : IsContactMinimal n A) :
    ∃ m : ℕ, unitPairs A = 2 * m ∧
      2 * Nat.card (DiamClass A) + 1 ≤ m + 2 * Nat.card (ContactComponent A) :=
  unit_pair_count_of_closed hA (Finset.Subset.refl A) (fun _ _ _ hq _ => hq) hA.1.2.1.2
theorem unit_pair_count_sub {n : ℕ} {A : Finset R2d} (hA : IsContactMinimal n A) :
    ∃ m : ℕ, unitPairs A = 2 * m ∧
      2 * (Nat.card (DiamClass A) - Nat.card (ContactComponent A)) + 1 ≤ m := by
  obtain ⟨m, h1, h2⟩ := unit_pair_count hA
  have h3 : Nat.card (ContactComponent A) ≤ Nat.card (DiamClass A) :=
    card_contactComponentIn_le A A
  exact ⟨m, h1, by omega⟩
theorem unitPairs_ge {n : ℕ} {A : Finset R2d} (hA : IsContactMinimal n A) :
    4 * Nat.card (DiamClass A) + 2 ≤ unitPairs A + 4 * Nat.card (ContactComponent A) := by
  obtain ⟨m, h1, h2⟩ := unit_pair_count hA
  omega
theorem unit_pair_count_card {n : ℕ} {A : Finset R2d} (hA : IsContactMinimal n A) :
    ∃ m d : ℕ, unitPairs A = 2 * m ∧ diamPairs A = 2 * d ∧
      2 * A.card + 1 ≤ m + 2 * d + 2 * Nat.card (ContactComponent A) := by
  obtain ⟨m, h1, h2⟩ := unit_pair_count hA
  have hd : diam (A : Set R2d) ≠ 0 := (lt_of_lt_of_le zero_lt_one (one_le_diam hA.1.2.1)).ne'
  obtain ⟨d, h3, h4⟩ := card_le_card_diamClassIn_add (A := A) (S := A) hd
  have h5 : A.card ≤ Nat.card (DiamClass A) + d := h4
  exact ⟨m, d, h1, h3, by omega⟩
theorem exists_diam_pair_of_unit_closed {n : ℕ} {A S : Finset R2d} (hA : IsContactMinimal n A)
    (hSA : S ⊆ A) (hS : ∀ p ∈ S, ∀ q ∈ A, dist p q = 1 → q ∈ S)
    (hne : ∃ p ∈ S, ∃ q ∈ S, dist p q = 1) :
    ∃ p ∈ S, ∃ q ∈ A, dist p q = diam (A : Set R2d) := by
  classical
  by_contra hcon
  obtain ⟨p₀, hp₀, q₀, hq₀, hpq₀⟩ := hne
  have hiff : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → (p ∈ S ↔ q ∈ S) := fun p hp q hq h =>
    ⟨fun hpS => hS p hpS q hq h, fun hqS => hS q hqS p hp ((dist_comm q p).trans h)⟩
  have h1 : (if p₀ ∈ S then p₀ else 0) = (if q₀ ∈ S then q₀ else 0) :=
    perturbation hA (fun p => if p ∈ S then p else 0)
      (fun p hp q hq hpq => by
        show 0 ≤ ⟪p - q, (if p ∈ S then p else 0) - (if q ∈ S then q else 0)⟫_ℝ
        by_cases hpS : p ∈ S
        · rw [if_pos hpS, if_pos ((hiff p hp q hq hpq).mp hpS)]
          exact real_inner_self_nonneg
        · have hqS : q ∉ S := fun hqS => hpS ((hiff p hp q hq hpq).mpr hqS)
          have h0 : ⟪p - q, (0 : R2d) - 0⟫_ℝ = 0 := by rw [sub_zero, inner_zero_right]
          rw [if_neg hpS, if_neg hqS]
          exact le_of_eq h0.symm)
      (fun p hp q hq hpq => by
        have hpS : p ∉ S := fun hpS => hcon ⟨p, hpS, q, hq, hpq⟩
        have hqS : q ∉ S := fun hqS => hcon ⟨q, hqS, p, hp, (dist_comm q p).trans hpq⟩
        show (if p ∈ S then p else 0) = (if q ∈ S then q else 0)
        rw [if_neg hpS, if_neg hqS])
      p₀ (hSA hp₀) q₀ (hSA hq₀) hpq₀
  rw [if_pos hp₀, if_pos hq₀] at h1
  rw [h1, dist_self] at hpq₀
  exact zero_ne_one hpq₀
theorem exists_diam_pair_of_closed {n : ℕ} {A S : Finset R2d} (hA : IsContactMinimal n A)
    (hSA : S ⊆ A)
    (hS : ∀ p ∈ S, ∀ q ∈ A, dist p q = 1 ∨ dist p q = diam (A : Set R2d) → q ∈ S)
    (hne : ∃ p ∈ S, ∃ q ∈ S, dist p q = 1) :
    ∃ p ∈ S, ∃ q ∈ S, dist p q = diam (A : Set R2d) := by
  obtain ⟨p, hp, q, hq, h⟩ := exists_diam_pair_of_unit_closed hA hSA
    (fun p hp q hq h => hS p hp q hq (Or.inl h)) hne
  exact ⟨p, hp, q, hS p hp q hq (Or.inr h), h⟩
theorem exists_unit_chain_to_diam_pair {n : ℕ} {A : Finset R2d} (hA : IsContactMinimal n A)
    {p q : R2d} (hp : p ∈ A) (hq : q ∈ A) (hpq : dist p q = 1) :
    ∃ p' ∈ A, ∃ q' ∈ A, dist p' q' = diam (A : Set R2d) ∧
      Relation.ReflTransGen (fun a b : R2d => b ∈ A ∧ dist a b = 1) p p' := by
  classical
  obtain ⟨p', hp', q', hq', h⟩ := exists_diam_pair_of_unit_closed hA
    (S := A.filter (Relation.ReflTransGen (fun a b : R2d => b ∈ A ∧ dist a b = 1) p))
    (Finset.filter_subset _ _)
    (fun x hx y hy hxy =>
      Finset.mem_filter.mpr ⟨hy, (Finset.mem_filter.mp hx).2.tail ⟨hy, hxy⟩⟩)
    ⟨p, Finset.mem_filter.mpr ⟨hp, Relation.ReflTransGen.refl⟩, q,
      Finset.mem_filter.mpr ⟨hq, Relation.ReflTransGen.single ⟨hq, hpq⟩⟩, hpq⟩
  exact ⟨p', (Finset.mem_filter.mp hp').1, q', hq', h, (Finset.mem_filter.mp hp').2⟩
lemma contactComponent_eq_of_chain {A : Finset R2d} {p x : R2d} (hp : p ∈ A)
    (h : Relation.ReflTransGen (fun a b : R2d => b ∈ A ∧ dist a b = 1) p x) :
    ∃ hx : x ∈ A, (Quot.mk _ ⟨x, hx⟩ : ContactComponent A) = Quot.mk _ ⟨p, hp⟩ := by
  induction h with
  | refl => exact ⟨hp, rfl⟩
  | tail _ hbc ih =>
    obtain ⟨hb, hb'⟩ := ih
    have h1 : (Quot.mk _ ⟨_, hbc.1⟩ : ContactComponent A) = Quot.mk _ ⟨_, hb⟩ :=
      Quot.sound (Or.inl ((dist_comm _ _).trans hbc.2))
    exact ⟨hbc.1, h1.trans hb'⟩
theorem card_contactComponent_le_add {n : ℕ} {A : Finset R2d} (hA : IsContactMinimal n A) :
    ∃ d : ℕ, diamPairs A = 2 * d ∧ Nat.card (ContactComponent A) ≤ d +
      (A.filter (fun p => ∀ q ∈ A, dist p q ≠ 1 ∧ dist p q ≠ diam (A : Set R2d))).card := by
  obtain ⟨F, hF⟩ : ∃ F : Finset R2d, F =
      A.filter (fun p => ∀ q ∈ A, dist p q ≠ 1 ∧ dist p q ≠ diam (A : Set R2d)) := ⟨_, rfl⟩
  rw [← hF]
  have hd0 : diam (A : Set R2d) ≠ 0 := (lt_of_lt_of_le zero_lt_one (one_le_diam hA.1.2.1)).ne'
  have hE : ∀ z : R2d × R2d, z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = diam (A : Set R2d)) ↔
      z.1 ∈ A ∧ z.2 ∈ A ∧ dist z.1 z.2 = diam (A : Set R2d) := fun z => by
    rw [Finset.mem_filter, Finset.mem_product, and_assoc]
  obtain ⟨E', hsub, hor, hcard, -⟩ :=
    exists_orientation ((A ×ˢ A).filter (fun z => dist z.1 z.2 = diam (A : Set R2d)))
      (fun z hz => by
        obtain ⟨h1, h2, h3⟩ := (hE z).mp hz
        exact (hE _).mpr ⟨h2, h1, (dist_comm _ _).trans h3⟩)
      (fun z hz h => by
        have h3 := ((hE z).mp hz).2.2
        rw [h, dist_self] at h3
        exact hd0 h3.symm)
  have hFA : ∀ p ∈ F, p ∈ A := fun p hp => by
    rw [hF] at hp
    exact (Finset.mem_filter.mp hp).1
  have hE'A : ∀ z ∈ E', z.1 ∈ A := fun z hz => ((hE z).mp (hsub hz)).1
  have hsurj : Function.Surjective (fun x : F ⊕ E' => Sum.elim
      (fun p : F => (Quot.mk _ ⟨p.1, hFA p.1 p.2⟩ : ContactComponent A))
      (fun z : E' => (Quot.mk _ ⟨z.1.1, hE'A z.1 z.2⟩ : ContactComponent A)) x) := by
    intro κ
    obtain ⟨p, rfl⟩ := Quot.exists_rep κ
    by_cases hfree : ∀ q ∈ A, dist p.1 q ≠ 1 ∧ dist p.1 q ≠ diam (A : Set R2d)
    · have hpF : p.1 ∈ F := by
        rw [hF]
        exact Finset.mem_filter.mpr ⟨p.2, hfree⟩
      exact ⟨Sum.inl ⟨p.1, hpF⟩, rfl⟩
    · obtain ⟨a, ha, b, hb, hab, hcomp⟩ : ∃ a, ∃ ha : a ∈ A, ∃ b ∈ A,
          dist a b = diam (A : Set R2d) ∧
            (Quot.mk _ ⟨a, ha⟩ : ContactComponent A) = Quot.mk _ p := by
        have hex : ∃ q ∈ A, dist p.1 q = 1 ∨ dist p.1 q = diam (A : Set R2d) := by
          by_contra hno
          exact hfree fun q hq =>
            ⟨fun h => hno ⟨q, hq, Or.inl h⟩, fun h => hno ⟨q, hq, Or.inr h⟩⟩
        obtain ⟨q, hq, h | h⟩ := hex
        · obtain ⟨a, -, b, hb, hab, hchain⟩ := exists_unit_chain_to_diam_pair hA p.2 hq h
          obtain ⟨ha, hcomp⟩ := contactComponent_eq_of_chain p.2 hchain
          exact ⟨a, ha, b, hb, hab, hcomp⟩
        · exact ⟨p.1, p.2, q, hq, h, rfl⟩
      rcases hor (a, b) ((hE _).mpr ⟨ha, hb, hab⟩) with h | h
      · exact ⟨Sum.inr ⟨(a, b), h⟩, hcomp⟩
      · have h1 : (Quot.mk _ ⟨b, hb⟩ : ContactComponent A) = Quot.mk _ ⟨a, ha⟩ :=
          Quot.sound (Or.inr ((dist_comm _ _).trans hab))
        exact ⟨Sum.inr ⟨(b, a), h⟩, h1.trans hcomp⟩
  have h1 : Nat.card (ContactComponent A) ≤ Nat.card (F ⊕ E') :=
    Nat.card_le_card_of_surjective _ hsurj
  have hcF : Nat.card F = F.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have hcE : Nat.card E' = E'.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [Nat.card_sum, hcF, hcE] at h1
  exact ⟨E'.card, hcard, by omega⟩
theorem unit_pair_count_free {n : ℕ} {A : Finset R2d} (hA : IsContactMinimal n A) :
    ∃ m d : ℕ, unitPairs A = 2 * m ∧ diamPairs A = 2 * d ∧ 2 * A.card + 1 ≤ m + 4 * d +
      2 * (A.filter (fun p => ∀ q ∈ A, dist p q ≠ 1 ∧ dist p q ≠ diam (A : Set R2d))).card := by
  obtain ⟨m, d, h1, h2, h3⟩ := unit_pair_count_card hA
  obtain ⟨d', h4, h5⟩ := card_contactComponent_le_add hA
  exact ⟨m, d, h1, h2, by omega⟩
lemma inner_pos_of_diam_partners {A : Finset R2d} (hd : 0 < diam (A : Set R2d)) {p b r : R2d}
    (hb : b ∈ A) (hr : r ∈ A) (hpb : dist p b = diam (A : Set R2d))
    (hpr : dist p r = diam (A : Set R2d)) : 0 < ⟪b - p, r - p⟫_ℝ := by
  have h1 : ‖b - p‖ = diam (A : Set R2d) := by
    rw [← dist_eq_norm, dist_comm]
    exact hpb
  have h2 : ‖r - p‖ = diam (A : Set R2d) := by
    rw [← dist_eq_norm, dist_comm]
    exact hpr
  have h3 : ‖(b - p) - (r - p)‖ ≤ diam (A : Set R2d) := by
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm]
    exact dist_le_diam_of_mem A.finite_toSet.isBounded hb hr
  have h4 := norm_sub_sq_real (b - p) (r - p)
  rw [h1, h2] at h4
  have h5 : ‖(b - p) - (r - p)‖ ^ 2 ≤ diam (A : Set R2d) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h3 2
  have h6 : 0 < diam (A : Set R2d) ^ 2 := pow_pos hd 2
  linarith
theorem exists_unit_neighbour_of_diam_pair {n : ℕ} {A : Finset R2d} (hA : IsContactMinimal n A)
    {p q : R2d} (hp : p ∈ A) (hq : q ∈ A) (hpq : dist p q = diam (A : Set R2d)) :
    ∃ r ∈ A, dist p r = 1 := by
  classical
  by_contra hno
  have hno' : ∀ r ∈ A, dist p r ≠ 1 := fun r hr h => hno ⟨r, hr, h⟩
  have hd : 0 < diam (A : Set R2d) := lt_of_lt_of_le zero_lt_one (one_le_diam hA.1.2.1)
  have hne : ∀ b : R2d, dist p b = diam (A : Set R2d) → b ≠ p := by
    intro b hb hbp
    rw [hbp, dist_self] at hb
    exact hd.ne hb
  obtain ⟨v, hv⟩ : ∃ v : R2d → R2d, v = fun x => if x = p then q - p else 0 := ⟨_, rfl⟩
  have hvp : v p = q - p := by
    rw [hv]
    exact if_pos rfl
  have hvn : ∀ x, x ≠ p → v x = 0 := fun x hx => by
    rw [hv]
    exact if_neg hx
  have hunit : ∀ a ∈ A, ∀ b ∈ A, dist a b = 1 → 0 ≤ ⟪a - b, v a - v b⟫_ℝ := by
    intro a ha b hb hab
    have hap : a ≠ p := fun h => hno' b hb (by rw [← h]; exact hab)
    have hbp : b ≠ p := fun h => hno' a ha (by rw [← h, dist_comm]; exact hab)
    simp only [hvn a hap, hvn b hbp, sub_zero, inner_zero_right, le_refl]
  have hdiam : ∀ a ∈ A, ∀ b ∈ A, dist a b = diam (A : Set R2d) →
      v a = v b ∨ ⟪a - b, v a - v b⟫_ℝ < 0 := by
    intro a ha b hb hab
    by_cases hap : a = p
    · rw [hap] at hab ⊢
      have h := inner_pos_of_diam_partners hd hb hq hab hpq
      right
      rw [hvp, hvn b (hne b hab), sub_zero, ← neg_sub b p, inner_neg_left]
      linarith
    · by_cases hbp : b = p
      · rw [hbp] at hab ⊢
        have h := inner_pos_of_diam_partners hd ha hq ((dist_comm _ _).trans hab) hpq
        right
        rw [hvn a hap, hvp, zero_sub, inner_neg_right]
        linarith
      · left
        rw [hvn a hap, hvn b hbp]
  have key := (perturbation_strong hA v hunit hdiam).2 p hp q hq hpq
  rw [hvp, hvn q (hne q hpq)] at key
  exact hne q hpq (sub_eq_zero.mp key)
theorem filter_free_eq {n : ℕ} {A : Finset R2d} (hA : IsContactMinimal n A) :
    A.filter (fun p => ∀ q ∈ A, dist p q ≠ 1 ∧ dist p q ≠ diam (A : Set R2d)) =
      A.filter (fun p => ∀ q ∈ A, dist p q ≠ 1) := by
  refine Finset.filter_congr fun p hp => ⟨fun h q hq => (h q hq).1, fun h q hq => ?_⟩
  refine ⟨h q hq, fun hpq => ?_⟩
  obtain ⟨r, hr, hpr⟩ := exists_unit_neighbour_of_diam_pair hA hp hq hpq
  exact h r hr hpr
theorem unit_pair_count_skeleton {n : ℕ} {A : Finset R2d} (hA : IsContactMinimal n A) :
    ∃ m d : ℕ, unitPairs A = 2 * m ∧ diamPairs A = 2 * d ∧
      2 * (A.filter (fun p => ∃ q ∈ A, dist p q = 1)).card + 1 ≤ m + 4 * d := by
  obtain ⟨m, d, h1, h2, h3⟩ := unit_pair_count_free hA
  rw [filter_free_eq hA] at h3
  have h4 : A.filter (fun p => ∀ q ∈ A, dist p q ≠ 1) =
      A.filter (fun p => ¬ ∃ q ∈ A, dist p q = 1) :=
    Finset.filter_congr fun p _ =>
      ⟨fun h ⟨q, hq, hpq⟩ => h q hq hpq, fun h q hq hpq => h ⟨q, hq, hpq⟩⟩
  have h5 := Finset.card_filter_add_card_filter_not (s := A)
    (p := fun p => ∃ q ∈ A, dist p q = 1)
  rw [h4] at h3
  exact ⟨m, d, h1, h2, by omega⟩
end E99.StrictStress
end
