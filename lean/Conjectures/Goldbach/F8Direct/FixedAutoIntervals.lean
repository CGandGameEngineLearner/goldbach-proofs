import Conjectures.Goldbach.F8Direct.FixedTrigCertificate

namespace F8Direct.FixedAutoIntervals
open FixedPoint

def ceilDiv (a b : Int) : Int := -((-a)/b)
def rationalBounds (a b : Int) : Bounds :=
  ⟨FixedConstants.scale*a/b,ceilDiv (FixedConstants.scale*a) b⟩
def addBounds (a b : Bounds) : Bounds := ⟨a.lo+b.lo,a.hi+b.hi⟩
def mulBounds (a b : Bounds) : Bounds :=
  let ll := a.lo*b.lo
  let lh := a.lo*b.hi
  let hl := a.hi*b.lo
  let hh := a.hi*b.hi
  ⟨min (min ll lh) (min hl hh)/FixedConstants.scale,
    ceilDiv (max (max ll lh) (max hl hh)) FixedConstants.scale⟩

def nextBound (bs : List Bounds) (op : Op) : Bounds :=
  match op with
  | .rational a b => rationalBounds a b
  | .neg i => FixedTrigReduction.negate (bs.getD i zeroBound)
  | .add i j => addBounds (bs.getD i zeroBound) (bs.getD j zeroBound)
  | .mul i j => mulBounds (bs.getD i zeroBound) (bs.getD j zeroBound)

def traceBounds (bs : List Bounds) : List Op → List Bounds
  | [] => []
  | op::ops => let b := nextBound bs op; b::traceBounds (b::bs) ops

def widen (b : Bounds) : Bounds :=
  ⟨b.lo-FixedTrigReduction.errorTicks,b.hi+FixedTrigReduction.errorTicks⟩

def certificate (seed : Bounds) (k : Nat) : FixedTrigCertificate.Certificate :=
  let red := traceBounds [seed,FixedConstants.pi]
    ((FixedTrigReduction.reductionProgram k []).map Step.op)
  let u := red.getD 4 zeroBound
  let c := traceBounds [u]
    ((FixedTrigProgram.polynomialProgram FixedTrigProgram.cosCoefficients []).map Step.op)
  let s := traceBounds [u]
    ((FixedTrigProgram.polynomialProgram FixedTrigProgram.sinCoefficients []).map Step.op)
  let sp := mulBounds u (s.getD 13 zeroBound)
  ⟨k,red,c,s,sp,widen (c.getD 13 zeroBound),widen sp⟩

theorem checked_sound {seed : Bounds} {k : Nat} {x : ℝ}
    (hx : Contains FixedConstants.scale seed x)
    (hc : FixedTrigCertificate.check seed (certificate seed k) = true) :
    Contains FixedConstants.scale (FixedTrigCertificate.cosine (certificate seed k))
      (Real.cos (1000*x)) ∧
    Contains FixedConstants.scale (FixedTrigCertificate.sine (certificate seed k))
      (Real.sin (1000*x)) := FixedTrigCertificate.sound _ hx hc

end F8Direct.FixedAutoIntervals
