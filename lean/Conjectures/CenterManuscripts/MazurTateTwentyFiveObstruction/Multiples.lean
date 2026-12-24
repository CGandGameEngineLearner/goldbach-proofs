import Mathlib
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.TateReduction
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.Chord

namespace M25

open Kubert WeierstrassCurve.Affine

structure Trace where
  c : ℚ
  x : ℚ
  y : ℚ
  u : ℚ
  v : ℚ
  w : ℚ
  r : ℚ
  s : ℚ
  m : ℚ
  n : ℚ
  l : ℚ
  hc : c ≠ 0
  hd : c^2-11*c-1 ≠ 0
  hx : x ≠ 0
  hxc : x ≠ c
  hu : u ≠ 0
  huc : u ≠ c
  hr : r ≠ 0
  hrc : r ≠ c
  hxu : x ≠ u
  good : Diagram c x y u v r s m n l
  triple : w*x*(x-u)^2 = cross c x u
  last : cross c u w = 0

section
variable {c x y u v w z r s : ℚ}

private theorem on_curve (h : (E c).toAffine.Nonsingular x y) : On c x y := by
  have h' := (equation_iff _ _).mp h.1
  simp only [E, tateNormalCurve] at h'
  unfold On
  linear_combination h'

private theorem rev_eq : (E c).toAffine.negY x y = rev c x y := by
  simp [negY, rev, E, tateNormalCurve]
  ring

private theorem tangent {h : (E c).toAffine.Nonsingular x y}
    {k : (E c).toAffine.Nonsingular u v}
    (he : Point.some x y h + Point.some x y h = Point.some u v k) :
    ∃ m : ℚ, Meet c x x u m (y-m*x) ∧ rev c u v = m*u+(y-m*x) ∧
      u*discr c x = cross c x x := by
  have hne : y ≠ (E c).toAffine.negY x y := fun hh =>
    Point.some_ne_zero k (he.symm.trans (Point.add_self_of_Y_eq hh))
  let m := (E c).toAffine.slope x x y y
  have ht := (eq_div_iff (sub_ne_zero.mpr hne)).mp (slope_of_Y_ne rfl hne)
  change m * _ = _ at ht
  rw [rev_eq] at ht
  simp only [E, tateNormalCurve, rev] at ht
  have ht' : m*(2*y+(1-c)*x-c) = 3*x^2-2*c*x-(1-c)*y := by
    linear_combination ht
  rw [Point.add_self_of_Y_ne hne] at he
  obtain ⟨hx,hy⟩ := Point.some.inj he
  change (E c).toAffine.addX x x m = u at hx
  change (E c).toAffine.addY x x y m = v at hy
  have hs : x+x+u = m^2+(1-c)*m+c := by
    simp only [E,tateNormalCurve,addX] at hx
    linear_combination -hx
  obtain ⟨h1,h2⟩ := doubling (on_curve h) hs ht'
  refine ⟨m,h1,?_,h2⟩
  rw [addY, negAddY, hx, rev_eq] at hy
  rw [← hy]
  unfold rev
  ring

private theorem through_Q {h : (E c).toAffine.Nonsingular x y}
    {k : (E c).toAffine.Nonsingular r s} {h00 : (E c).toAffine.Nonsingular 0 0}
    (hx : x ≠ 0) (hxr : x ≠ r)
    (he : Point.some x y h + Point.some r s k = Point.some 0 0 h00) :
    ∃ l : ℚ, Meet c x r 0 l c ∧ y = l*x+c ∧ s = l*r+c := by
  let l := (E c).toAffine.slope x r y s
  have hl := (eq_div_iff (sub_ne_zero.mpr hxr)).mp
    (slope_of_X_ne (W := (E c).toAffine) (y₁ := y) (y₂ := s) hxr)
  change l*(x-r) = y-s at hl
  rw [Point.add_of_X_ne hxr] at he
  obtain ⟨hx',hy'⟩ := Point.some.inj he
  change (E c).toAffine.addX x r l = 0 at hx'
  change (E c).toAffine.addY x r y l = 0 at hy'
  rw [addY, negAddY, hx', rev_eq] at hy'
  unfold rev at hy'
  have hy : y = l*x+c := by linear_combination -hy'
  refine ⟨l,chord_zero (hy ▸ on_curve h) hx ?_,hy,?_⟩
  · simp only [E, tateNormalCurve, addX] at hx'
    linear_combination -hx'
  · linear_combination hl + hy

private theorem chord_mul {h : (E c).toAffine.Nonsingular x y}
    {k : (E c).toAffine.Nonsingular u v} {t : (E c).toAffine.Nonsingular w z}
    (hxu : x ≠ u) (he : Point.some x y h + Point.some u v k = Point.some w z t) :
    chord c x y u v = w*(x-u)^2 := by
  rw [Point.add_of_X_ne hxu] at he
  have hx := (Point.some.inj he).1
  rw [← hx, slope_of_X_ne hxu]
  simp only [addX, E, tateNormalCurve, chord]
  field_simp [sub_ne_zero.mpr hxu]
  ring

private theorem cross_values {h : (E c).toAffine.Nonsingular x y}
    {k : (E c).toAffine.Nonsingular u v} {t : (E c).toAffine.Nonsingular w z}
    {h00 : (E c).toAffine.Nonsingular 0 0}
    (hxu : x ≠ u) (huw : u ≠ w)
    (h2 : Point.some x y h + Point.some x y h = Point.some u v k)
    (h3 : Point.some x y h + Point.some u v k = Point.some w z t)
    (h5 : Point.some u v k + Point.some w z t = Point.some 0 0 h00) :
    w*x*(x-u)^2 = cross c x u ∧ cross c u w = 0 := by
  have h1 := chord_cross (on_curve h) (on_curve k)
  have h4 := chord_cross (on_curve k) (on_curve t)
  have he : Point.some x y h + -Point.some u v k = -Point.some x y h := by
    rw [← h2]
    abel
  rw [Point.neg_some, Point.neg_some] at he
  have hb := chord_mul hxu he
  rw [rev_eq] at hb
  rw [chord_mul hxu h3, hb] at h1
  rw [chord_mul huw h5, zero_mul, zero_mul] at h4
  constructor
  · apply mul_right_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr hxu))
    linear_combination h1
  · exact (mul_eq_zero.mp h4.symm).resolve_right (pow_ne_zero _ (sub_ne_zero.mpr huw))

end

private theorem coord {c : ℚ} (P : (E c).toAffine.Point) (ho : addOrderOf P = 25)
    (i : ℕ) (hi : 0 < i) (hl : i < 25) :
    ∃ (x y : ℚ) (h : (E c).toAffine.Nonsingular x y), i • P = Point.some x y h := by
  have hne : i • P ≠ 0 := by
    intro h
    have := Nat.le_of_dvd hi (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h)
    omega
  cases h : i • P with
  | zero => exact (hne h).elim
  | some x y hp => exact ⟨x,y,hp,rfl⟩

private theorem unequal {c x y u v : ℚ} {i j : ℕ} {P : (E c).toAffine.Point}
    (ho : addOrderOf P = 25) {h : (E c).toAffine.Nonsingular x y}
    {k : (E c).toAffine.Nonsingular u v} (hi : i • P = Point.some x y h)
    (hj : j • P = Point.some u v k) (hij : i < j) (hij' : i+j < 25) :
    x ≠ u := by
  intro he
  have hn (m : ℕ) (h0 : 0 < m) (hlt : m < 25) (hz : m • P = 0) : False := by
    have := Nat.le_of_dvd h0 (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz)
    omega
  have he' := (Point.X_eq_iff (h₁ := h) (h₂ := k)).mp he
  rw [← hi, ← hj] at he'
  rcases he' with h1 | h2
  · apply hn (j-i) (by omega) (by omega)
    apply add_left_cancel (a := i • P)
    rw [← add_nsmul, Nat.add_sub_of_le hij.le, add_zero, h1]
  · apply hn (i+j) (by omega) hij'
    rw [add_nsmul, h2, neg_add_cancel]

theorem extract (h : HasLift) : Nonempty Trace := by
  obtain ⟨c,hc,hd,h00,P,h5,h25⟩ := h
  have ho : addOrderOf P = 25 := by
    have hdiv : addOrderOf P ∣ 5^2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h25
    obtain ⟨j,hj,he⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hdiv
    have hne : ¬addOrderOf P ∣ 5 := fun he =>
      Point.some_ne_zero h00 (h5.symm.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mp he))
    interval_cases j <;> simp_all only [pow_zero, pow_one, one_dvd, dvd_refl, not_true_eq_false]
    rfl
  obtain ⟨x,y,hxy,h1⟩ := coord P ho 1 (by decide) (by decide)
  obtain ⟨u,v,huv,h2⟩ := coord P ho 2 (by decide) (by decide)
  obtain ⟨w,z,hwz,h3⟩ := coord P ho 3 (by decide) (by decide)
  obtain ⟨r,s,hrs,h4⟩ := coord P ho 4 (by decide) (by decide)
  obtain ⟨hcc,h2Q⟩ := two_nsmul_origin_coordinates c c hc h00
  have h10 : (10:ℕ) • P = Point.some c (c*c) hcc := by
    rw [show (10:ℕ)=2*5 by decide, mul_smul, h5]
    exact h2Q
  have add {i j k : ℕ} {A B C : (E c).toAffine.Point}
      (a : i • P = A) (b : j • P = B) (d : k • P = C) (eq : i+j = k) : A+B = C := by
    rw [← a, ← b, ← d, ← add_nsmul, eq]
  have e2 := add h1 h1 h2 rfl
  have e3 := add h1 h2 h3 rfl
  have e4 := add h2 h2 h4 rfl
  have e5 := add h1 h4 h5 rfl
  have hx := unequal ho h1 h5 (by decide) (by decide)
  have hxu := unequal ho h1 h2 (by decide) (by decide)
  have hxr := unequal ho h1 h4 (by decide) (by decide)
  have huw := unequal ho h2 h3 (by decide) (by decide)
  obtain ⟨m,hm,hv,hdu⟩ := tangent e2
  obtain ⟨n,hn,hs,hdr⟩ := tangent e4
  obtain ⟨l,hl,hy',hs'⟩ := through_Q hx hxr e5
  obtain ⟨eq3,eq5⟩ := cross_values hxu huw e2 e3 (add h2 h3 h5 rfl)
  exact ⟨⟨c,x,y,u,v,w,r,s,m,n,l,hc,hd,hx,unequal ho h1 h10 (by decide) (by decide),
    unequal ho h2 h5 (by decide) (by decide), unequal ho h2 h10 (by decide) (by decide),
    unequal ho h4 h5 (by decide) (by decide), unequal ho h4 h10 (by decide) (by decide),
    hxu, ⟨on_curve hxy, on_curve huv, on_curve hrs,hm,hn,hl,hv,hs,hy',hs',hdu,hdr⟩,
    eq3,eq5⟩⟩

end M25
