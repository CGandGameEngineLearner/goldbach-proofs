import Conjectures.TriangleLogSaving.Eg05.PanelReady

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05
open EG05.Local EG05.Uniform

structure Coord (S M A p : ℕ) : Prop where
  prime : p.Prime
  floor : S^9999 ≤ A
  lo : A < p
  hi : p ≤ 2*A
  bound : p < M

structure CubicBounds (S M H : ℕ) (z : ℤ) : Prop where
  low : (H:ℤ) ≤ 20*z
  high : z ≤ (↑(2*M^3:ℕ):ℤ)
  scale : S^29997 ≤ H

variable {S M T W A F D E i p q a b c d x y u v : ℕ} {J : Segment} {w : Seed} {z : ℤ}

lemma Tile.coord (t : Tile S M W A) (l : Lane J M W A) (hp : p ∈ J.primes) :
    Coord S M A p :=
  ⟨(l.sized hp).prime,t.lower,(l.locate hp).1,(l.locate hp).2,(l.sized hp).hi⟩

lemma Tile.lowC (t : Tile S M W A) (hp : p ∈ (lowBand A).primes) : Coord S M A p :=
  t.coord t.lowLane hp

lemma Tile.highC (t : Tile S M W A) (hp : p ∈ (highBand A).primes) : Coord S M A p :=
  t.coord t.highLane hp

lemma Coord.range (r : Coord S M A p) : S^9999 ≤ p ∧ p ≤ M :=
  ⟨r.floor.trans r.lo.le,r.bound.le⟩

lemma gap_band (hp : p ∈ (lowBand A).primes) (hq : q ∈ (highBand A).primes) :
    (A:ℤ) ≤ 20*((q:ℤ)-p) := by
  have := low_bounds hp
  have := high_bounds hq
  omega

lemma cubic_bounds (ha : Coord S M A a) (hb : Coord S M F b)
    (hc : Coord S M D c) (hd : Coord S M E d) (hx : Coord S M i x) (hy : Coord S M u y)
    (hgap : (D:ℤ) ≤ 20*((c:ℤ)-p)) (hpos : q < d) :
    CubicBounds S M (A*D*F)
      ((a:ℤ)*((c:ℤ)-p)*b + ((d:ℤ)-q)*x*y) := by
  have h₁ : (A:ℤ) ≤ a := by exact_mod_cast ha.lo.le
  have h₂ : (F:ℤ) ≤ b := by exact_mod_cast hb.lo.le
  have h₃ : 0 ≤ (c:ℤ)-p := by omega
  have h₄ : 0 ≤ (d:ℤ)-q := by omega
  have h₅ : 0 ≤ ((d:ℤ)-q)*x*y := by positivity
  constructor
  · have lh := mul_le_mul (mul_le_mul h₁ hgap (by positivity) (by positivity))
      h₂ (by positivity) (by positivity)
    push_cast
    linarith only [lh,h₅]
  · have h₆ : (c:ℤ)-p ≤ M := by have := hc.bound; omega
    have h₇ : (d:ℤ)-q ≤ M := by have := hd.bound; omega
    have h₈ : (a:ℤ)*((c:ℤ)-p)*b ≤ (M:ℤ)*M*M :=
      mul_le_mul (mul_le_mul (by exact_mod_cast ha.bound.le) h₆ h₃ (by positivity))
        (by exact_mod_cast hb.bound.le) (by positivity) (by positivity)
    have h₉ : ((d:ℤ)-q)*x*y ≤ (M:ℤ)*M*M :=
      mul_le_mul (mul_le_mul h₇ (by exact_mod_cast hx.bound.le) (by positivity) (by positivity))
        (by exact_mod_cast hy.bound.le) (by positivity) (by positivity)
    push_cast
    linarith only [h₈,h₉]
  · exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul (Nat.mul_le_mul ha.floor hc.floor) hb.floor)

lemma CubicBounds.short (h : CubicBounds S M A z) (r : Regime S M T) :
    (↑(S^29995:ℕ):ℤ) ≤ z := by
  have hu := (r.grow (by decide : 20 ≤ 100) (by decide : 29995 < 29997)).trans h.scale
  have hi : 20*(↑(S^29995:ℕ):ℤ) ≤ A := by exact_mod_cast hu
  exact le_of_mul_le_mul_left (hi.trans h.low) (by norm_num)

lemma CubicBounds.inside (h : CubicBounds S M A z) (r : Regime S M T) :
    z ∈ segment (2*M^3) :=
  mem_Icc.mpr ⟨le_trans (by exact_mod_cast pow_pos r.pos 29995) (h.short r),h.high⟩

lemma Oct.cubic_q (x : Oct ℤ) : x.Q = x.a*(x.g-x.e)*x.d + (x.a-x.c)*x.e*x.h := by
  unfold Q J X Y
  ring

namespace Located
variable (h : Located A F D E w) (g : Scales S M W A F D E)
include h g

lemma P : CubicBounds S M (F*D*E) (lift w).P := by
  rw [Oct.cubic]
  exact cubic_bounds (g.f.lowC h.b) (g.e.lowC h.e) (g.d.highC h.d) (g.f.highC h.f)
    (g.d.highC h.d) (g.e.highC h.g) (gap_band h.h h.d) (band_gap h.b h.f)
lemma Q : CubicBounds S M (A*E*D) (lift w).Q := by
  rw [Oct.cubic_q]
  exact cubic_bounds (g.a.highC h.a) (g.d.highC h.d) (g.e.highC h.g) (g.a.highC h.a)
    (g.e.lowC h.e) (g.d.lowC h.h) (gap_band h.e h.g) (band_gap h.c h.a)
lemma R : CubicBounds S M (F*D*A) (lift w).Rr :=
  cubic_bounds (g.f.highC h.f) (g.a.highC h.a) (g.d.highC h.d) (g.f.highC h.f)
    (g.d.lowC h.h) (g.a.lowC h.c) (gap_band h.h h.d) (band_gap h.b h.f)
lemma U : CubicBounds S M (A*E*F) (lift w).Sg :=
  cubic_bounds (g.a.lowC h.c) (g.f.lowC h.b) (g.e.highC h.g) (g.a.highC h.a)
    (g.e.highC h.g) (g.f.highC h.f) (gap_band h.e h.g) (band_gap h.c h.a)

lemma immersed_at (r : Regime S M T) : immersed M w :=
  ⟨(h.P g).inside r,(h.Q g).inside r,(h.R g).inside r,(h.U g).inside r⟩

end Located
end EG05
end
