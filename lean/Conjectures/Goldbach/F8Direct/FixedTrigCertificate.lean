import Conjectures.Goldbach.F8Direct.FixedTrigReduction

namespace F8Direct.FixedTrigCertificate
open FixedPoint FixedTrigProgram FixedTrigReduction

structure Certificate where
  k : Nat
  reduction : List Bounds
  cosProgram : List Bounds
  sinProgram : List Bounds
  sinProduct : Bounds
  cosReduced : Bounds
  sinReduced : Bounds

def reduced (c : Certificate) : Bounds := c.reduction.getD 4 zeroBound
def cosine (c : Certificate) : Bounds :=
  rotateCosBounds (Nat.mod c.k 4) c.cosReduced c.sinReduced
def sine (c : Certificate) : Bounds :=
  rotateSinBounds (Nat.mod c.k 4) c.cosReduced c.sinReduced

def check (seed : Bounds) (c : Certificate) : Bool :=
  checkProgram FixedConstants.scale [seed,FixedConstants.pi] (reductionProgram c.k c.reduction) &&
  decide (-4*FixedConstants.scale ≤ 5*(reduced c).lo ∧
    5*(reduced c).hi ≤ 4*FixedConstants.scale) &&
  checkProgram FixedConstants.scale [reduced c] (polynomialProgram cosCoefficients c.cosProgram) &&
  checkProgram FixedConstants.scale [reduced c] (polynomialProgram sinCoefficients c.sinProgram) &&
  decide (MulCheck FixedConstants.scale (reduced c) (c.sinProgram.getD 13 zeroBound) c.sinProduct) &&
  decide (c.cosReduced.lo ≤ (c.cosProgram.getD 13 zeroBound).lo-FixedTrigReduction.errorTicks ∧
    (c.cosProgram.getD 13 zeroBound).hi+FixedTrigReduction.errorTicks ≤ c.cosReduced.hi ∧
    c.sinReduced.lo ≤ c.sinProduct.lo-FixedTrigReduction.errorTicks ∧
    c.sinProduct.hi+FixedTrigReduction.errorTicks ≤ c.sinReduced.hi)

theorem sound {seed : Bounds} (c : Certificate) {x : ℝ}
    (hx : Contains FixedConstants.scale seed x) (hc : check seed c = true) :
    Contains FixedConstants.scale (cosine c) (Real.cos (1000*x)) ∧
    Contains FixedConstants.scale (sine c) (Real.sin (1000*x)) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨hred,hsmall⟩,hcos⟩,hsin⟩,hmul⟩,hwide⟩
  let u : ℝ := 1000*x-(c.k:ℝ)*Real.pi/2
  have hu : Contains FixedConstants.scale (reduced c) u := reduction_contains c.k c.reduction hx hred
  have huSmall : |u| ≤ 4/5 := reduced_small hu hsmall.1 hsmall.2
  have hcPoly := cos_polynomial_contains c.cosProgram hu hcos
  have hsPoly := sin_polynomial_contains c.sinProgram hu hsin hmul
  have hcReal : Contains FixedConstants.scale c.cosReduced (Real.cos u) :=
    error_transfer hcPoly (FixedTrig.cos8_error huSmall) hwide.1 hwide.2.1
  have hsReal : Contains FixedConstants.scale c.sinReduced (Real.sin u) :=
    error_transfer hsPoly (FixedTrig.sin9_error huSmall) hwide.2.2.1 hwide.2.2.2
  have hk : 4*(c.k/4)+Nat.mod c.k 4 = c.k := by
    calc _ = Nat.mod c.k 4+4*(c.k/4) := Nat.add_comm _ _
      _ = c.k := Nat.mod_add_div c.k 4
  have harg : 1000*x = u+((4*(c.k/4)+Nat.mod c.k 4:Nat):ℝ)*Real.pi/2 := by
    rw [hk]
    dsimp [u]
    ring
  exact rotated_contains (m := c.k/4) (q := Nat.mod c.k 4)
    (Nat.mod_lt _ (by decide)) hcReal hsReal harg

end F8Direct.FixedTrigCertificate
