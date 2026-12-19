import Conjectures.Goldbach.F8Direct.FixedTrigProgram

namespace F8Direct.FixedTrigReduction
open FixedPoint

def reductionProgram (k : Nat) (bs : List Bounds) : List Step := [
  ⟨.rational 1000 1, bs.getD 0 zeroBound⟩,
  ⟨.mul 0 1, bs.getD 1 zeroBound⟩,
  ⟨.rational (-(k:Int)) 2, bs.getD 2 zeroBound⟩,
  ⟨.mul 0 4, bs.getD 3 zeroBound⟩,
  ⟨.add 0 2, bs.getD 4 zeroBound⟩
]

theorem reduction_value (k : Nat) (bs : List Bounds) (x p : ℝ) :
    (evalProgram [x,p] (reductionProgram k bs)).getD 0 0 = 1000*x-(k:ℝ)*p/2 := by
  simp [reductionProgram,evalProgram,evalStep]
  ring

theorem reduction_contains (k : Nat) (bs : List Bounds) {seed : Bounds} {x : ℝ}
    (hx : Contains FixedConstants.scale seed x)
    (hc : checkProgram FixedConstants.scale [seed,FixedConstants.pi]
      (reductionProgram k bs) = true) :
    Contains FixedConstants.scale (bs.getD 4 zeroBound) (1000*x-(k:ℝ)*Real.pi/2) := by
  have h := result_sound FixedConstants.scale_pos (reductionProgram k bs)
    (encloses_cons (encloses_cons (encloses_nil FixedConstants.scale)
      FixedConstants.pi_contains) hx) hc 0
  rw [reduction_value] at h
  exact h

theorem reduced_small {b : Bounds} {u : ℝ}
    (hu : Contains FixedConstants.scale b u)
    (hlo : -4*FixedConstants.scale ≤ 5*b.lo)
    (hhi : 5*b.hi ≤ 4*FixedConstants.scale) : |u| ≤ (4/5:ℝ) := by
  have hlr : -4*(FixedConstants.scale:ℝ) ≤ 5*(b.lo:ℝ) := by exact_mod_cast hlo
  have hhr : 5*(b.hi:ℝ) ≤ 4*(FixedConstants.scale:ℝ) := by exact_mod_cast hhi
  have hs : (0:ℝ) < (FixedConstants.scale:ℝ) := by exact_mod_cast FixedConstants.scale_pos
  rcases hu with ⟨hu0,hu1⟩
  rw [abs_le]
  constructor <;> nlinarith

def errorTicks : Int := 28147498

theorem error_transfer {b c : Bounds} {x y : ℝ}
    (hy : Contains FixedConstants.scale b y)
    (he : |x-y| ≤ 1/10000000)
    (hl : c.lo ≤ b.lo-errorTicks) (hh : b.hi+errorTicks ≤ c.hi) :
    Contains FixedConstants.scale c x := by
  have hlr : (c.lo:ℝ) ≤ (b.lo:ℝ)-28147498 := by exact_mod_cast hl
  have hhr : (b.hi:ℝ)+28147498 ≤ (c.hi:ℝ) := by exact_mod_cast hh
  have hs : (0:ℝ) < (FixedConstants.scale:ℝ) := by exact_mod_cast FixedConstants.scale_pos
  have h0 := mul_le_mul_of_nonneg_left (abs_le.mp he).1 hs.le
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp he).2 hs.le
  have herr : (FixedConstants.scale:ℝ)/10000000 ≤ 28147498 := by norm_num [FixedConstants.scale]
  rcases hy with ⟨hy0,hy1⟩
  constructor <;> linarith

noncomputable def rotateCos (q : Nat) (c s : ℝ) : ℝ :=
  match q with | 0 => c | 1 => -s | 2 => -c | _ => s

noncomputable def rotateSin (q : Nat) (c s : ℝ) : ℝ :=
  match q with | 0 => s | 1 => c | 2 => -s | _ => -c

def negate (b : Bounds) : Bounds := ⟨-b.hi,-b.lo⟩
def rotateCosBounds (q : Nat) (c s : Bounds) : Bounds :=
  match q with | 0 => c | 1 => negate s | 2 => negate c | _ => s
def rotateSinBounds (q : Nat) (c s : Bounds) : Bounds :=
  match q with | 0 => s | 1 => c | 2 => negate s | _ => negate c

theorem rotation (m q : Nat) (hq : q < 4) (u : ℝ) :
    Real.cos (u+((4*m+q:Nat):ℝ)*Real.pi/2) = rotateCos q (Real.cos u) (Real.sin u) ∧
    Real.sin (u+((4*m+q:Nat):ℝ)*Real.pi/2) = rotateSin q (Real.cos u) (Real.sin u) := by
  have he : u+((4*m+q:Nat):ℝ)*Real.pi/2 =
      (u+(q:ℝ)*Real.pi/2)+(m:ℝ)*(2*Real.pi) := by push_cast; ring
  rw [he,Real.cos_add_nat_mul_two_pi,Real.sin_add_nat_mul_two_pi]
  interval_cases q
  · simp [rotateCos,rotateSin]
  · simp [rotateCos,rotateSin,Real.cos_add_pi_div_two,Real.sin_add_pi_div_two]
  · norm_num [rotateCos,rotateSin,Real.cos_add,Real.sin_add]
  · norm_num only [Nat.cast_ofNat]
    rw [show (3:ℝ)*Real.pi/2 = Real.pi+Real.pi/2 by ring,← add_assoc,
      Real.cos_add_pi_div_two,Real.sin_add_pi_div_two]
    simp [rotateCos,rotateSin]

theorem rotated_contains {m q : Nat} (hq : q < 4) {u x : ℝ} {c s : Bounds}
    (hc : Contains FixedConstants.scale c (Real.cos u))
    (hs : Contains FixedConstants.scale s (Real.sin u))
    (hx : x = u+((4*m+q:Nat):ℝ)*Real.pi/2) :
    Contains FixedConstants.scale (rotateCosBounds q c s) (Real.cos x) ∧
    Contains FixedConstants.scale (rotateSinBounds q c s) (Real.sin x) := by
  rw [hx,(rotation m q hq u).1,(rotation m q hq u).2]
  interval_cases q <;> simp only [rotateCosBounds,rotateSinBounds,rotateCos,rotateSin]
  · exact ⟨hc,hs⟩
  · exact ⟨neg_sound hs,hc⟩
  · exact ⟨neg_sound hc,neg_sound hs⟩
  · exact ⟨hs,neg_sound hc⟩

end F8Direct.FixedTrigReduction
