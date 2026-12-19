import Mathlib

namespace F8Direct.FixedPoint

structure Bounds where
  lo : Int
  hi : Int
deriving DecidableEq

def Contains (D : Int) (a : Bounds) (x : ℝ) : Prop :=
  (a.lo : ℝ) ≤ (D : ℝ)*x ∧ (D : ℝ)*x ≤ (a.hi : ℝ)

def AddCheck (a b c : Bounds) : Prop :=
  c.lo ≤ a.lo+b.lo ∧ a.hi+b.hi ≤ c.hi

def MulCheck (D : Int) (a b c : Bounds) : Prop :=
  D*c.lo ≤ a.lo*b.lo ∧ D*c.lo ≤ a.lo*b.hi ∧
  D*c.lo ≤ a.hi*b.lo ∧ D*c.lo ≤ a.hi*b.hi ∧
  a.lo*b.lo ≤ D*c.hi ∧ a.lo*b.hi ≤ D*c.hi ∧
  a.hi*b.lo ≤ D*c.hi ∧ a.hi*b.hi ≤ D*c.hi

instance (a b c : Bounds) : Decidable (AddCheck a b c) := by
  unfold AddCheck
  infer_instance

instance (D : Int) (a b c : Bounds) : Decidable (MulCheck D a b c) := by
  unfold MulCheck
  infer_instance

theorem add_sound {D : Int} {a b c : Bounds} {x y : ℝ}
    (hx : Contains D a x) (hy : Contains D b y) (hc : AddCheck a b c) :
    Contains D c (x+y) := by
  have hlo : (c.lo : ℝ) ≤ (a.lo : ℝ)+(b.lo : ℝ) := by exact_mod_cast hc.1
  have hhi : (a.hi : ℝ)+(b.hi : ℝ) ≤ (c.hi : ℝ) := by exact_mod_cast hc.2
  rcases hx with ⟨hxlo,hxhi⟩
  rcases hy with ⟨hylo,hyhi⟩
  constructor <;> linarith

theorem neg_sound {D : Int} {a : Bounds} {x : ℝ} (hx : Contains D a x) :
    Contains D ⟨-a.hi,-a.lo⟩ (-x) := by
  rcases hx with ⟨hlo,hhi⟩
  constructor <;> simp only [Int.cast_neg,mul_neg] <;> linarith

theorem linear_lower {a b x t l : ℝ} (hxlo : a ≤ x) (hxhi : x ≤ b)
    (ha : l ≤ a*t) (hb : l ≤ b*t) : l ≤ x*t := by
  by_cases ht : 0 ≤ t
  · exact ha.trans (mul_le_mul_of_nonneg_right hxlo ht)
  · exact hb.trans (mul_le_mul_of_nonpos_right hxhi (le_of_not_ge ht))

theorem linear_upper {a b x t u : ℝ} (hxlo : a ≤ x) (hxhi : x ≤ b)
    (ha : a*t ≤ u) (hb : b*t ≤ u) : x*t ≤ u := by
  by_cases ht : 0 ≤ t
  · exact (mul_le_mul_of_nonneg_right hxhi ht).trans hb
  · exact (mul_le_mul_of_nonpos_right hxlo (le_of_not_ge ht)).trans ha

theorem corners_lower {a b c d x y l : ℝ}
    (hxlo : a ≤ x) (hxhi : x ≤ b) (hylo : c ≤ y) (hyhi : y ≤ d)
    (hac : l ≤ a*c) (had : l ≤ a*d) (hbc : l ≤ b*c) (hbd : l ≤ b*d) :
    l ≤ x*y := by
  have ha : l ≤ a*y := by
    rw [mul_comm a y]
    exact linear_lower hylo hyhi (by simpa [mul_comm] using hac)
      (by simpa [mul_comm] using had)
  have hb : l ≤ b*y := by
    rw [mul_comm b y]
    exact linear_lower hylo hyhi (by simpa [mul_comm] using hbc)
      (by simpa [mul_comm] using hbd)
  exact linear_lower hxlo hxhi ha hb

theorem corners_upper {a b c d x y u : ℝ}
    (hxlo : a ≤ x) (hxhi : x ≤ b) (hylo : c ≤ y) (hyhi : y ≤ d)
    (hac : a*c ≤ u) (had : a*d ≤ u) (hbc : b*c ≤ u) (hbd : b*d ≤ u) :
    x*y ≤ u := by
  have ha : a*y ≤ u := by
    rw [mul_comm a y]
    exact linear_upper hylo hyhi (by simpa [mul_comm] using hac)
      (by simpa [mul_comm] using had)
  have hb : b*y ≤ u := by
    rw [mul_comm b y]
    exact linear_upper hylo hyhi (by simpa [mul_comm] using hbc)
      (by simpa [mul_comm] using hbd)
  exact linear_upper hxlo hxhi ha hb

theorem mul_sound {D : Int} (hD : 0 < D) {a b c : Bounds} {x y : ℝ}
    (hx : Contains D a x) (hy : Contains D b y) (hc : MulCheck D a b c) :
    Contains D c (x*y) := by
  have hDr : (0:ℝ) < D := by exact_mod_cast hD
  rcases hc with ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
  have hlo : (D:ℝ)*(c.lo:ℝ) ≤ ((D:ℝ)*x)*((D:ℝ)*y) :=
    corners_lower hx.1 hx.2 hy.1 hy.2
      (by exact_mod_cast h0) (by exact_mod_cast h1)
      (by exact_mod_cast h2) (by exact_mod_cast h3)
  have hhi : ((D:ℝ)*x)*((D:ℝ)*y) ≤ (D:ℝ)*(c.hi:ℝ) :=
    corners_upper hx.1 hx.2 hy.1 hy.2
      (by exact_mod_cast h4) (by exact_mod_cast h5)
      (by exact_mod_cast h6) (by exact_mod_cast h7)
  have he : ((D:ℝ)*x)*((D:ℝ)*y) = (D:ℝ)*((D:ℝ)*(x*y)) := by ring
  rw [he] at hlo hhi
  exact ⟨(mul_le_mul_iff_right₀ hDr).mp (by simpa [mul_comm] using hlo),
    (mul_le_mul_iff_right₀ hDr).mp (by simpa [mul_comm] using hhi)⟩

theorem widen_sound {D : Int} {a b : Bounds} {x : ℝ}
    (hx : Contains D a x) (hlo : b.lo ≤ a.lo) (hhi : a.hi ≤ b.hi) :
    Contains D b x := by
  have hl : (b.lo:ℝ) ≤ (a.lo:ℝ) := by exact_mod_cast hlo
  have hh : (a.hi:ℝ) ≤ (b.hi:ℝ) := by exact_mod_cast hhi
  exact ⟨hl.trans hx.1,hx.2.trans hh⟩

theorem rational_sound {D a b : Int} (hb : 0 < b) {c : Bounds}
    (hlo : c.lo*b ≤ D*a) (hhi : D*a ≤ c.hi*b) :
    Contains D c ((a:ℝ)/(b:ℝ)) := by
  have hbr : (0:ℝ) < b := by exact_mod_cast hb
  constructor
  · rw [← mul_div_assoc]
    apply (le_div_iff₀ hbr).mpr
    exact_mod_cast hlo
  · rw [← mul_div_assoc]
    apply (div_le_iff₀ hbr).mpr
    exact_mod_cast hhi

end F8Direct.FixedPoint
