import Conjectures.Goldbach.F8Direct.FixedEndpointKernel

namespace F8Direct.FixedFastMul
open FixedPoint FixedEndpoint

section
def floorDiv (a b : Int) : Int := Int.ediv a b
def ceilDivE (a b : Int) : Int := -Int.ediv (-a) b

def mulBoundsE (a b : Bounds) : Bounds :=
  let ll := a.lo * b.lo
  let lh := a.lo * b.hi
  let hl := a.hi * b.lo
  let hh := a.hi * b.hi
  ⟨floorDiv (min (min ll lh) (min hl hh)) FixedConstants.scale,
    ceilDivE (max (max ll lh) (max hl hh)) FixedConstants.scale⟩

def negBoundsE (a : Bounds) : Bounds := ⟨-a.hi, -a.lo⟩
def addBoundsE (a b : Bounds) : Bounds := ⟨a.lo + b.lo, a.hi + b.hi⟩

def boxMulE (a b : Box) : Box :=
  ⟨addBoundsE (mulBoundsE a.re b.re) (negBoundsE (mulBoundsE a.im b.im)),
   addBoundsE (mulBoundsE a.re b.im) (mulBoundsE a.im b.re)⟩
end

noncomputable section

theorem mulCheck_mulBoundsE {D : Int} (hD : 0 < D) (a b : Bounds) :
    MulCheck D a b
      ⟨floorDiv (min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))) D,
       ceilDivE (max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))) D⟩ := by
  set ll := a.lo * b.lo
  set lh := a.lo * b.hi
  set hl := a.hi * b.lo
  set hh := a.hi * b.hi
  set mn := min (min ll lh) (min hl hh)
  set mx := max (max ll lh) (max hl hh)
  have hne : D ≠ 0 := hD.ne'
  have hlo : D * floorDiv mn D ≤ mn := by
    change D * (mn / D) ≤ mn
    have hm := Int.mul_ediv_add_emod mn D
    have hr := Int.emod_nonneg mn hne
    linarith
  have hhi : mx ≤ D * ceilDivE mx D := by
    change mx ≤ D * (-((-mx) / D))
    have hm := Int.mul_ediv_add_emod (-mx) D
    have hr := Int.emod_nonneg (-mx) hne
    linarith
  have h1 : mn ≤ ll := le_trans (min_le_left _ _) (min_le_left _ _)
  have h2 : mn ≤ lh := le_trans (min_le_left _ _) (min_le_right _ _)
  have h3 : mn ≤ hl := le_trans (min_le_right _ _) (min_le_left _ _)
  have h4 : mn ≤ hh := le_trans (min_le_right _ _) (min_le_right _ _)
  have h5 : ll ≤ mx := le_trans (le_max_left _ _) (le_max_left _ _)
  have h6 : lh ≤ mx := le_trans (le_max_right _ _) (le_max_left _ _)
  have h7 : hl ≤ mx := le_trans (le_max_left _ _) (le_max_right _ _)
  have h8 : hh ≤ mx := le_trans (le_max_right _ _) (le_max_right _ _)
  exact ⟨hlo.trans h1, hlo.trans h2, hlo.trans h3, hlo.trans h4,
    h5.trans hhi, h6.trans hhi, h7.trans hhi, h8.trans hhi⟩

theorem mulBoundsE_sound {a b : Bounds} {x y : ℝ}
    (hx : Contains FixedConstants.scale a x)
    (hy : Contains FixedConstants.scale b y) :
    Contains FixedConstants.scale (mulBoundsE a b) (x * y) :=
  mul_sound FixedConstants.scale_pos hx hy
    (mulCheck_mulBoundsE FixedConstants.scale_pos a b)

theorem addBoundsE_sound {a b : Bounds} {x y : ℝ}
    (hx : Contains FixedConstants.scale a x)
    (hy : Contains FixedConstants.scale b y) :
    Contains FixedConstants.scale (addBoundsE a b) (x + y) := by
  rcases hx with ⟨hxlo, hxhi⟩
  rcases hy with ⟨hylo, hyhi⟩
  constructor <;> dsimp [addBoundsE] <;> push_cast <;> linarith

theorem negBoundsE_sound {a : Bounds} {x : ℝ}
    (hx : Contains FixedConstants.scale a x) :
    Contains FixedConstants.scale (negBoundsE a) (-x) :=
  neg_sound hx

theorem box_mulE_sound {a b : Box} {z w : ℂ}
    (hz : Encloses a z) (hw : Encloses b w) :
    Encloses (boxMulE a b) (z * w) := by
  constructor
  · simpa only [boxMulE, Complex.mul_re, sub_eq_add_neg] using
      addBoundsE_sound (mulBoundsE_sound hz.1 hw.1) (negBoundsE_sound (mulBoundsE_sound hz.2 hw.2))
  · simpa only [boxMulE, Complex.mul_im] using
      addBoundsE_sound (mulBoundsE_sound hz.1 hw.2) (mulBoundsE_sound hz.2 hw.1)

theorem endpoint_power_boxE {n : Nat} (hn : 0 < n) {root c s : Bounds}
    (hroot : Contains FixedConstants.scale root (Real.sqrt (n : ℝ))⁻¹)
    (hcos : Contains FixedConstants.scale c (Real.cos (1000 * Real.log (n : ℝ))))
    (hsin : Contains FixedConstants.scale s (Real.sin (1000 * Real.log (n : ℝ)))) :
    Encloses ⟨mulBoundsE root c, negBoundsE (mulBoundsE root s)⟩
      (EM10.horizontalPower (n : ℝ) (1 / 2)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · rw [EM10.horizontalPower_endpoint_re hnR]
    exact mulBoundsE_sound hroot hcos
  · rw [EM10.horizontalPower_endpoint_im hnR]
    exact negBoundsE_sound (mulBoundsE_sound hroot hsin)

end
end F8Direct.FixedFastMul
