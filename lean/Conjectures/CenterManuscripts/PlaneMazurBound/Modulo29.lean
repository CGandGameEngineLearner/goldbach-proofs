import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Int.Basic

namespace X29

def bad (a b c : ℤ) : Prop := ¬(2 ∣ c) ∧
    ((a - 7*c) % 8 = 0 ∧ (b - 5*c) % 8 = 0 ∨
     (a - 7*c) % 8 = 0 ∧ (b - 1*c) % 8 = 0 ∨
     (a - 1*c) % 8 = 0 ∧ (b - 1*c) % 8 = 0 ∨
     (a - 5*c) % 8 = 0 ∧ (b - 7*c) % 8 = 0 ∨
     (a - 1*c) % 8 = 0 ∧ (b - 7*c) % 8 = 0 ∨
     (a - 5*c) % 8 = 0 ∧ (b - 5*c) % 8 = 0 ∨
     (a - 7*c) % 8 = 0 ∧ (b - 0*c) % 8 = 0 ∨
     (a - 3*c) % 8 = 0 ∧ (b - 2*c) % 8 = 0 ∨
     (a - 3*c) % 8 = 0 ∧ (b - 6*c) % 8 = 0)

end X29

/- Arithmetic in the order with basis 1, θ, θ², ω, ωθ, ωθ².
Its index at two is odd. Modulo eight every odd square is one. -/
namespace X29.Ar
abbrev Tri (R : Type) := R × R × R
abbrev Six (R : Type) := Tri R × Tri R
abbrev Z := ZMod 8
abbrev R8 := Six Z
abbrev Bits := Six Bool
abbrev Tag := Bool × Bool × Bool × Bool

def times {R : Type} [CommRing R] (x y : Tri R) : Tri R :=
  let h := x.2.1*y.2.2 + x.2.2*y.2.1
  let k := x.2.2*y.2.2
  (x.1*y.1-2*h+2*k, x.1*y.2.1+x.2.1*y.1-2*k,
    x.1*y.2.2+x.2.1*y.2.1+x.2.2*y.1-h+k)

def scale3 {R : Type} [CommRing R] (n : R) (v : Tri R) : Tri R :=
  (n*v.1,n*v.2.1,n*v.2.2)

def prod {R : Type} [CommRing R] (x y : Six R) : Six R :=
  let z := times x.2 y.2
  (times x.1 y.1 + scale3 7 z, times x.1 y.2 + times x.2 y.1 + z)

def scale {R : Type} [CommRing R] (n : R) (v : Six R) : Six R :=
  (scale3 n v.1,scale3 n v.2)

def id6 : R8 := ((1,0,0),(0,0,0))
def a6 : R8 := ((6,4,5),(5,0,7))
def t6 : R8 := ((0,1,0),(0,0,0))
def r6 : R8 := ((1,1,0),(0,0,0))
def g1 : R8 := ((7,5,5),(1,7,6))
def g2 : R8 := ((1,4,1),(1,6,0))
def g3 : R8 := ((1,5,3),(3,0,1))

def signs (p : Tag) : R8 :=
  prod (prod (if p.1 then -id6 else id6) (if p.2.1 then g1 else id6))
    (prod (if p.2.2.1 then g2 else id6) (if p.2.2.2 then g3 else id6))

def label (p : Tag) : R8 :=
  prod (prod (if p.1 then prod g1 g2 else id6) (if p.2.1 then g3 else id6))
    (prod (if p.2.2.1 then t6 else id6) (if p.2.2.2 then r6 else id6))

def vals (a b c : Z) : R8 :=
  scale a id6 + scale b a6 + scale c (prod a6 a6)

def decA (v : R8) : Z := v.1.1 - 6*(3*v.1.2.2-6*v.2.1) - 3*(5*(v.2.1-v.1.2.2))
def decB (v : R8) : Z := 3*v.1.2.2-6*v.2.1
def decC (v : R8) : Z := 5*(v.2.1-v.1.2.2)

def evenZ (a : Z) : Prop := 4*a = 0
def fourZ (a : Z) : Prop := 2*a = 0
instance (a : Z) : Decidable (evenZ a) := inferInstanceAs (Decidable (4*a = 0))
instance (a : Z) : Decidable (fourZ a) := inferInstanceAs (Decidable (2*a = 0))

def goodZ (a b c : Z) : Prop :=
  (¬evenZ c → ¬evenZ a → evenZ b ∧ ¬fourZ b ∧ c=a) ∧
  (¬evenZ b → evenZ c ∧ ¬evenZ a ∧ evenZ (c+b+a) ∧ ¬fourZ (c+b+a)) ∧
  (fourZ c → evenZ b → ¬evenZ a → fourZ b)

def badZ (a b c : Z) : Prop :=
  ¬evenZ c ∧
    (a=7*c ∧ b=5*c ∨ a=7*c ∧ b=1*c ∨ a=1*c ∧ b=1*c ∨
     a=5*c ∧ b=7*c ∨ a=1*c ∧ b=7*c ∨ a=5*c ∧ b=5*c ∨
     a=7*c ∧ b=0*c ∨ a=3*c ∧ b=2*c ∨ a=3*c ∧ b=6*c)

instance (a b c : Z) : Decidable (goodZ a b c) := by unfold goodZ; infer_instance
instance (a b c : Z) : Decidable (badZ a b c) := by unfold badZ; infer_instance

def bit (u : Bool) : Z := if u then 1 else 0

def vbit (u : Bits) : R8 :=
  ((bit u.1.1,bit u.1.2.1,bit u.1.2.2),(bit u.2.1,bit u.2.2.1,bit u.2.2.2))

def bits (u v : Bits) : R8 := vbit u + scale 2 (vbit v)
def sqr (x : R8) : R8 := prod x x

def low (w : R8) : Prop :=
  let a := decA w
  let b := decB w
  let c := decC w
  scale 2 w = scale 2 (vals a b c) ∧ ¬(evenZ a ∧ evenZ b ∧ evenZ c)
instance (w : R8) : Decidable (low w) := by unfold low; infer_instance

def answer (p : Tag) (a b c : Z) : Prop :=
  (p=(false,false,false,false) ∧ goodZ a b c) ∨ badZ a b c
instance (p : Tag) (a b c : Z) : Decidable (answer p a b c) := by unfold answer; infer_instance

end X29.Ar

namespace X29.Ar

private theorem decompose (x : Z) :
    ∃ a b c : Bool, x = (bit a + 2*bit b) + 4*bit c := by
  revert x
  decide +kernel

theorem witness (x : R8) : ∃ u v w : Bits, x = bits u v + scale 4 (vbit w) := by
  rcases x with ⟨⟨a,b,c⟩,d,e,f⟩
  obtain ⟨a₀,a₁,a₂,rfl⟩ := decompose a
  obtain ⟨b₀,b₁,b₂,rfl⟩ := decompose b
  obtain ⟨c₀,c₁,c₂,rfl⟩ := decompose c
  obtain ⟨d₀,d₁,d₂,rfl⟩ := decompose d
  obtain ⟨e₀,e₁,e₂,rfl⟩ := decompose e
  obtain ⟨f₀,f₁,f₂,rfl⟩ := decompose f
  exact ⟨((a₀,b₀,c₀),d₀,e₀,f₀), ((a₁,b₁,c₁),d₁,e₁,f₁), ((a₂,b₂,c₂),d₂,e₂,f₂), rfl⟩

theorem scale_prod {R : Type} [CommRing R] (a : R) (x y : Six R) :
    scale a (prod x y) = prod x (scale a y) := by
  ext <;> simp [scale,prod,times,scale3] <;> ring

set_option maxHeartbeats 5000000 in
private theorem sqr_scale (x y : R8) (n : Z) :
    sqr (x + scale n y) = sqr x + scale (n+n) (prod x y) + scale (n*n) (sqr y) := by
  ext <;> simp [sqr,scale,prod,times,scale3] <;> ring

private theorem scale_add {R : Type} [CommRing R] (a : R) (x y : Six R) :
    scale a (x+y) = scale a x + scale a y := by
  ext <;> simp [scale,scale3,mul_add]

theorem scale_scale {R : Type} [CommRing R] (a b : R) (x : Six R) :
    scale a (scale b x) = scale (a*b) x := by
  ext <;> simp [scale,scale3,mul_assoc]

theorem scale_zero {R : Type} [CommRing R] (x : Six R) : scale 0 x = 0 := by
  ext <;> simp [scale,scale3]

theorem scale_one {R : Type} [CommRing R] (x : Six R) : scale 1 x = x := by
  ext <;> simp [scale,scale3]

theorem sqr_lift (x y : R8) : sqr (x+scale 4 y) = sqr x := by
  rw [sqr_scale, show (4:Z)+4 = 0 by decide, show (4:Z)*4 = 0 by decide,
    scale_zero, scale_zero, add_zero, add_zero]

theorem sqr_low (u v : Bits) : scale 2 (sqr (bits u v)) = scale 2 (sqr (vbit u)) := by
  rw [bits,sqr_scale,scale_add,scale_add,scale_scale,scale_scale,
    show (2:Z)*(2+2) = 0 by decide, show (2:Z)*(2*2) = 0 by decide,
    scale_zero,scale_zero,add_zero,add_zero]

theorem decode (a b c : Z) :
    decA (vals a b c) = a ∧ decB (vals a b c) = b ∧ decC (vals a b c) = c := by
  revert a b c
  decide +kernel

theorem vals_scale (k a b c : Z) :
    scale k (vals a b c) = vals (k*a) (k*b) (k*c) := by
  rw [vals,scale_add,scale_add,scale_scale,scale_scale,scale_scale]
  rfl


end X29.Ar

namespace X29
open Ar

def good (a b c : ℤ) : Prop :=
  (¬(2∣c) → ¬(2∣a) → 2∣b ∧ ¬(4∣b) ∧ 8∣c-a) ∧
  (¬(2∣b) → 2∣c ∧ ¬(2∣a) ∧ 2∣c+b+a ∧ ¬(4∣c+b+a)) ∧
  (4∣c → 2∣b → ¬(2∣a) → 4∣b)

theorem evZ (a : ℤ) : evenZ (a:Z) ↔ 2∣a := by
  unfold evenZ
  have h := ZMod.intCast_zmod_eq_zero_iff_dvd (4*a) 8
  push_cast at h
  rw [h]
  omega

theorem frZ (a : ℤ) : fourZ (a:Z) ↔ 4∣a := by
  unfold fourZ
  have h := ZMod.intCast_zmod_eq_zero_iff_dvd (2*a) 8
  push_cast at h
  rw [h]
  omega

theorem convert_good (a b c : ℤ) (h : goodZ a b c) : good a b c := by
  unfold goodZ at h
  simp only [← Int.cast_add,evZ,frZ] at h
  exact ⟨fun x y => ⟨(h.1 x y).1,(h.1 x y).2.1, by
    have ht := (ZMod.intCast_eq_intCast_iff_dvd_sub a c 8).mp (h.1 x y).2.2.symm
    exact ht⟩,h.2⟩

private theorem mod8 (a k c : ℤ) :
    ((a:Z) = (k:Z)*c) ↔ (a-k*c) % 8 = 0 := by
  rw [← Int.cast_mul,eq_comm,ZMod.intCast_eq_intCast_iff_dvd_sub]
  omega

theorem convert_bad (a b c : ℤ) (h : badZ a b c) : bad a b c := by
  unfold bad
  simp only [← mod8,Int.cast_ofNat,Int.cast_one,Int.cast_zero,← evZ]
  exact h
end X29
