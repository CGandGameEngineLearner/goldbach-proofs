module

public import EHP.Certificates.IntegerRectangle
public import EHP.QuinticShapeChords

@[expose] public section
open Metric

namespace EHP.Certificates

/-- Integer coordinates enclose s times the two unmarked critical points. -/
structure QuinticShapeBox where
  u : IntRectangle
  v : IntRectangle
  deriving Inhabited

namespace QuinticShapeBox

def Contains (B : QuinticShapeBox) (s : ℕ) (u v : ℂ) : Prop :=
  B.u.Contains ((s:ℂ)*u) ∧ B.v.Contains ((s:ℂ)*v)

def fRect (B : QuinticShapeBox) (s : ℕ) : IntRectangle :=
  let T := B.v.sub B.u
  let S := (B.u.add B.v).sub (.realPoint s)
  (((IntRectangle.realPoint (2*(s:ℤ)^2)).add (.scale 2 T.square)).add S.square).neg

def gRect (B : QuinticShapeBox) (s : ℕ) : IntRectangle :=
  let T := B.v.sub B.u
  let S := (B.u.add B.v).sub (.realPoint s)
  S.mul ((IntRectangle.realPoint ((s:ℤ)^2)).sub T.square)

def rootDiff (B : QuinticShapeBox) (s : ℕ) (i : QuinticPair) : IntRectangle :=
  i.apply (.realPoint 0) (.realPoint s) B.u B.v fun a b _ _ => b.sub a

def chordEval (a b c d : IntRectangle) : IntRectangle :=
  let δ := b.sub a
  let δ₂ := δ.square
  let m := a.add b
  let term := (m.sub (.scale 2 c)).mul (m.sub (.scale 2 d))
  (δ₂.mul δ).neg.mul ((IntRectangle.scale 5 term).add δ₂)

def chordRect (B : QuinticShapeBox) (s : ℕ) (i : QuinticPair) : IntRectangle :=
  i.apply (.realPoint 0) (.realPoint s) B.u B.v chordEval

def cap (s : ℕ) : ℤ := 400*(s:ℤ)^10

def chordUpper (B : QuinticShapeBox) (s : ℕ) : ℤ :=
  let e (i : QuinticPair) := (B.chordRect s i).normSq.hi
  max (max (max (e .ab) (e .ac)) (e .ad)) (max (max (e .bc) (e .bd)) (e .cd))

def upper (B : QuinticShapeBox) (s : ℕ) : ℤ := min (cap s) (B.chordUpper s)

private theorem nat_point (s : ℕ) : (IntRectangle.realPoint s).Contains (s:ℂ) := by
  simpa only [Int.cast_natCast] using IntRectangle.realPoint_mem (s:ℤ)

theorem fRect_mem {B : QuinticShapeBox} {s : ℕ} {u v : ℂ} (h : B.Contains s u v) :
    (B.fRect s).Contains (16*(s:ℂ)^2*quinticShapeF u v) := by
  have h2 := IntRectangle.realPoint_mem (2*(s:ℤ)^2)
  have hT := IntRectangle.sub_mem h.2 h.1
  have hS := IntRectangle.sub_mem (IntRectangle.add_mem h.1 h.2) (nat_point s)
  have hh := IntRectangle.neg_mem (IntRectangle.add_mem (IntRectangle.add_mem h2
    (IntRectangle.scale_mem 2 (IntRectangle.square_mem hT))) (IntRectangle.square_mem hS))
  change (B.fRect s).Contains _ at hh
  convert hh using 1
  push_cast
  unfold quinticShapeF
  ring

theorem gRect_mem {B : QuinticShapeBox} {s : ℕ} {u v : ℂ} (h : B.Contains s u v) :
    (B.gRect s).Contains (32*(s:ℂ)^3*quinticShapeG u v) := by
  have hT := IntRectangle.sub_mem h.2 h.1
  have hS := IntRectangle.sub_mem (IntRectangle.add_mem h.1 h.2) (nat_point s)
  have hh := IntRectangle.mul_mem hS (IntRectangle.sub_mem
    (IntRectangle.realPoint_mem ((s:ℤ)^2)) (IntRectangle.square_mem hT))
  change (B.gRect s).Contains _ at hh
  convert hh using 1
  push_cast
  unfold quinticShapeG
  ring

private theorem chordEval_mem {A B C D : IntRectangle} {a b c d : ℂ}
    (ha : A.Contains a) (hb : B.Contains b) (hc : C.Contains c) (hd : D.Contains d) :
    (chordEval A B C D).Contains (quinticRawChord a b c d) := by
  have hδ := IntRectangle.sub_mem hb ha
  have h2 := IntRectangle.square_mem hδ
  have hm := IntRectangle.add_mem ha hb
  have ht := IntRectangle.mul_mem (IntRectangle.sub_mem hm (IntRectangle.scale_mem 2 hc))
    (IntRectangle.sub_mem hm (IntRectangle.scale_mem 2 hd))
  have hh := IntRectangle.mul_mem (IntRectangle.neg_mem (IntRectangle.mul_mem h2 hδ))
    (IntRectangle.add_mem (IntRectangle.scale_mem 5 ht) h2)
  change (chordEval A B C D).Contains _ at hh
  convert hh using 1
  unfold quinticRawChord
  ring

theorem chordRect_mem {B : QuinticShapeBox} {s : ℕ} {u v : ℂ} (h : B.Contains s u v) (i : QuinticPair) :
    (B.chordRect s i).Contains (24*(s:ℂ)^5*quinticValueChord u v i) := by
  rw [←quintic_scaled_chord]
  have hzero : (IntRectangle.realPoint 0).Contains (0:ℂ) := by simpa using nat_point 0
  cases i <;> apply chordEval_mem <;> first | exact h.1 | exact h.2 | exact nat_point s | exact hzero

theorem rootDiff_lower {B : QuinticShapeBox} {s : ℕ} {u v : ℂ} (h : B.Contains s u v)
    (H : QuinticShapeData u v) (i : QuinticPair) : (B.rootDiff s i).normSq.lo ≤ (s:ℤ)^2 := by
  have hzero : (IntRectangle.realPoint 0).Contains (0:ℂ) := by simpa using nat_point 0
  have aux {I J : IntRectangle} {a b : ℂ} (ha : I.Contains ((s:ℂ)*a))
      (hb : J.Contains ((s:ℂ)*b)) (hab : ‖b-a‖≤1) : (J.sub I).normSq.lo≤(s:ℤ)^2 := by
    have hh := (IntRectangle.normSq_mem (IntRectangle.sub_mem hb ha)).1
    rw [←mul_sub,norm_mul,Complex.norm_natCast] at hh
    have hn : (s:ℝ)*‖b-a‖≤s := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg s)
    exact_mod_cast hh.trans (pow_le_pow_left₀ (by positivity) hn 2)
  have hz : (IntRectangle.realPoint 0).Contains ((s:ℂ)*0) := by simpa using hzero
  have hs : (IntRectangle.realPoint s).Contains ((s:ℂ)*1) := by simpa using nat_point s
  have hsym : ‖v-u‖≤1 := by simpa only [norm_sub_rev v u] using H.uv
  cases i with
  | ab => exact aux hz hs (by norm_num)
  | ac => exact aux hz h.1 (by simpa only [sub_zero] using H.u₀)
  | ad => exact aux hz h.2 (by simpa only [sub_zero] using H.v₀)
  | bc => exact aux hs h.1 H.u₁
  | bd => exact aux hs h.2 H.v₁
  | cd => exact aux h.1 h.2 hsym

theorem diameter_le_cap {s : ℕ} {u v : ℂ} (H : QuinticShapeData u v) :
    (24*(s:ℝ)^5*diam (quinticShapeValues u v))^2 ≤ (cap s:ℝ) := by
  have hg := mul_le_mul_of_nonneg_left H.diameter (by positivity : 0≤24*(s:ℝ)^5)
  have hh := pow_le_pow_left₀ (by positivity : 0≤24*(s:ℝ)^5*diam (quinticShapeValues u v)) hg 2
  convert hh using 1
  simp only [cap,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat]
  ring

theorem diameter_le_upper {B : QuinticShapeBox} {s : ℕ} {u v : ℂ}
    (h : B.Contains s u v) (H : QuinticShapeData u v) :
    (24*(s:ℝ)^5*diam (quinticShapeValues u v))^2 ≤ (B.upper s:ℝ) := by
  rw [upper,Int.cast_min]
  refine le_min (diameter_le_cap H) (quintic_shape_diameter_sq_of_chords u v _ _ ?_)
  intro i
  have hb := (IntRectangle.normSq_mem (chordRect_mem h i)).2
  have hmax : (B.chordRect s i).normSq.hi≤B.chordUpper s := by
    cases i <;> simp [chordUpper,le_max_iff]
  have hm : ‖(24:ℂ)*(s:ℂ)^5*quinticValueChord u v i‖ =
      24*(s:ℝ)^5*‖quinticValueChord u v i‖ := by
    norm_num [norm_mul,norm_pow]
  rw [hm] at hb
  exact hb.trans (by exact_mod_cast hmax)

end QuinticShapeBox
end EHP.Certificates
