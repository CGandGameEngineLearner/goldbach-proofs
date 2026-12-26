import Mathlib.Data.Int.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Algebra
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.List.Range

/-
Analytic number theory adapted from Mikhail Ivanov, DOI 10.5281/zenodo.25456332,
via Conjectures.ArxivProblems.HoweOrderTwo (commit 1f412fae2d).
MIT License

Copyright (c) 2026 Mikhail Ivanov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/


/- Upstream section ArcGate. -/
section
namespace FiveCycle.ArcGate

def t (a b M N : ℕ) : ℤ := (b:ℤ)*M - (a:ℤ)*N

def phase (a b M N : ℕ) : ℤ := t a b M N - b + a

theorem phase_lt {a b M N Y : ℕ}
    (ha : Y ≤ a ∧ a < 2*Y) (hb : Y ≤ b ∧ b < 2*Y)
    (ht : |t a b M N| ≤ (Y:ℤ)) :
    |phase a b M N| < 2*(Y:ℤ) := by
  rw [abs_le] at ht
  rw [abs_lt]
  unfold phase
  omega

private theorem phase_eq_zero_iff {a b M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    phase a b M N = 0 ↔ b*(M-1) = a*(N-1) := by
  have he : phase a b M N = (↑(b*(M-1):ℕ):ℤ) - (↑(a*(N-1):ℕ):ℤ) := by
    unfold phase t
    simp only [Nat.cast_mul, Nat.cast_sub hM, Nat.cast_sub hN, Nat.cast_one]
    ring
  rw [he, sub_eq_zero, Int.ofNat_inj]

private theorem eq_zero_of_cast_zero {G : ℕ} {x : ℤ}
    (hx : |x| < (G:ℤ)) (hz : (x : ZMod G) = 0) : x = 0 := by
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd x G).mp hz
  by_contra hn
  have hNat := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natCast_dvd.mp hd)
  have hlo : (G:ℤ) ≤ |x| := by simpa only [Int.natCast_natAbs] using Int.ofNat_le.mpr hNat
  exact (not_le_of_gt hx) hlo

theorem determinant_iff {a b M N Y G : ℕ}
    (ha : Y ≤ a ∧ a < 2*Y) (hb : Y ≤ b ∧ b < 2*Y)
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hG : 2*Y < G) :
    b*(M-1) = a*(N-1) ↔ |t a b M N| ≤ (Y:ℤ) ∧ (phase a b M N : ZMod G) = 0 := by
  constructor
  · intro he
    have hz := (phase_eq_zero_iff hM hN).mpr he
    refine ⟨?_, by rw [hz, Int.cast_zero]⟩
    rw [abs_le]
    unfold phase at hz
    omega
  · rintro ⟨ht, hz⟩
    have hG' : 2*(Y:ℤ) < (G:ℤ) := by exact_mod_cast hG
    exact (phase_eq_zero_iff hM hN).mp (eq_zero_of_cast_zero ((phase_lt ha hb ht).trans hG') hz)

end FiveCycle.ArcGate
end

/- Upstream section MinorProbe. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorProbe

open FiveCycle.ArcGate
variable {a c u n r s j D V n' : ℕ} {z w : ℤ}

set_option maxHeartbeats 850000 in
def Bad (j A B x s : ℕ) : Prop :=
  ∃ w : ℤ, w ≠ 0 ∧ B*w.natAbs ≤ A*s ∧ (x:ℤ)*w ≡ (j:ℤ) [ZMOD (s:ℤ)]

set_option maxHeartbeats 850000 in
theorem transfer (hz : t a c (u*n) (r*s) = z)
    (hw : (↑(D*c*u:ℕ):ℤ)*w ≡ (j:ℤ) [ZMOD (s:ℤ)]) :
    (D:ℤ)*z*w ≡ (↑(j*n:ℕ):ℤ) [ZMOD (s:ℤ)] := by
  rw [Int.modEq_iff_dvd] at hw ⊢
  obtain ⟨d,hd⟩ := hw
  use d*n + D*a*r*w
  rw [← hz,t]
  push_cast at hd ⊢
  linear_combination (n:ℤ)*hd

set_option maxHeartbeats 850000 in
theorem unique (h : s.Coprime j) (hs : V < s)
    (h1 : V < n ∧ n ≤ 2*V) (h2 : V < n' ∧ n' ≤ 2*V)
    (he : (↑(j*n:ℕ):ℤ) ≡ (↑(j*n':ℕ):ℤ) [ZMOD (s:ℤ)]) : n = n' := by
  have hf := Nat.ModEq.cancel_left_of_coprime h (Int.natCast_modEq_iff.mp he)
  have he' : n-V ≡ n'-V [MOD s] := by
    rw [Nat.modEq_iff_dvd,Nat.cast_sub h1.1.le,Nat.cast_sub h2.1.le]
    ring_nf
    have hd := Nat.modEq_iff_dvd.mp hf
    ring_nf at hd
    exact hd
  change (n-V) % s = (n'-V) % s at he'
  rw [Nat.mod_eq_of_lt (by omega : n-V < s),Nat.mod_eq_of_lt (by omega : n'-V < s)] at he'
  omega

end FiveCycle.MinorProbe
end

/- Upstream section MinorLine. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorLine

set_option maxHeartbeats 850000 in
abbrev Vec := ℤ × ℤ
set_option maxHeartbeats 850000 in
def dot (s d : ℤ) (z : Vec) := s*z.1 + d*z.2
set_option maxHeartbeats 850000 in
def det (z w : Vec) := z.1*w.2-z.2*w.1

set_option maxHeartbeats 850000 in
def Bad (z : Vec) (s d : ℤ) (j A B : ℕ) : Prop :=
  ∃ h : ℤ, h ≠ 0 ∧ (B:ℤ)*|h| ≤ (A:ℤ)*dot s d z ∧
    dot s d z ∣ z.1*h - (j:ℤ)*d ∧ dot s d z ∣ z.2*h + (j:ℤ)*s

variable {u c s d : ℤ} {z w : Vec} {x S : ℕ}

set_option maxHeartbeats 850000 in
theorem pair (he : u*d-s*c=1) (z : Vec) (h j : ℤ) :
    dot s d z ∣ dot u c z*h-j ↔
    dot s d z ∣ z.1*h-j*d ∧ dot s d z ∣ z.2*h+j*s := by
  unfold dot
  constructor
  · rintro ⟨t,ht⟩
    constructor
    · use d*t - c*h
      linear_combination d*ht - z.1*h*he
    use u*h - s*t
    linear_combination -s*ht - z.2*h*he
  rintro ⟨⟨t,ht⟩,⟨r,hr⟩⟩
  use u*t + c*r
  linear_combination u*ht + c*hr + j*he

set_option maxHeartbeats 850000 in
theorem physical (he : u*d-s*c=1) (hx : dot u c z = x) (hS : dot s d z = S)
    (j A B : ℕ) : MinorProbe.Bad j A B x S ↔ Bad z s d j A B := by
  unfold MinorProbe.Bad Bad
  apply exists_congr
  intro h
  rw [← pair he, hx,hS,Int.modEq_iff_dvd,← neg_sub,Int.dvd_neg]
  have hh : B*h.natAbs ≤ A*S ↔ (B:ℤ)*|h| ≤ (A:ℤ)*S := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast Iff.rfl
  rw [hh]

set_option maxHeartbeats 850000 in
theorem companion (he : det z w = 1) (s d h j : ℤ) :
    (dot s d z ∣ z.1*h-j*d ∧ dot s d z ∣ z.2*h+j*s) ↔
      dot s d z ∣ h-j*dot s d w := by
  unfold dot
  unfold det at he
  constructor
  · rintro ⟨⟨t,ht⟩,⟨r,hr⟩⟩
    use w.2*t-w.1*r
    linear_combination w.2*ht-w.1*hr-h*he
  rintro ⟨t,ht⟩
  constructor
  · use z.1*t+j*w.1
    linear_combination z.1*ht+j*d*he
  use z.2*t+j*w.2
  linear_combination z.2*ht-j*s*he

set_option maxHeartbeats 850000 in
theorem bezout (he : u*d-s*c=1) (hw : det z w = 1) :
    dot u c z * dot s d w - dot u c w * dot s d z = 1 := by
  unfold det at hw
  unfold dot
  linear_combination (z.1*w.2-z.2*w.1)*he+hw

set_option maxHeartbeats 850000 in
theorem linear (he : u*d-s*c=1) (hw : det z w = 1) {j : ℕ} (hj : 0 < j)
    (hs : (j:ℤ) < dot s d z) (A B : ℕ) :
    Bad z s d j A B ↔ ∃ m : ℤ,
      (B:ℤ)*|(j:ℤ)*dot s d w - m*dot s d z| ≤ (A:ℤ)*dot s d z := by
  constructor
  · rintro ⟨h,_,hb,h1,h2⟩
    obtain ⟨m,hm⟩ := (companion hw _ _ _ _).mp ⟨h1,h2⟩
    use -m
    rw [show (j:ℤ)*dot s d w - -m*dot s d z = h by linarith]
    exact hb
  rintro ⟨m,hm⟩
  refine ⟨(j:ℤ)*dot s d w - m*dot s d z,?_,hm,(companion hw _ _ _ _).mpr ?_⟩
  · intro hn
    have hd : dot s d z ∣ (j:ℤ) := by
      use m*dot u c z - (j:ℤ)*dot u c w
      linear_combination dot u c z * hn - (j:ℤ) * (bezout he hw)
    exact hs.not_ge (Int.le_of_dvd (by exact_mod_cast hj) hd)
  use -m
  ring

end FiveCycle.MinorLine
end

/- Upstream section GramBasis. -/
section
open scoped BigOperators Classical

namespace FiveCycle.GramBasis

open MinorLine

set_option maxHeartbeats 850000 in
def num (Δ : ℕ) (x y : Vec) := det x y / (Δ:ℤ)

set_option maxHeartbeats 850000 in
def point (W V : Vec) (i j : ℤ) : Vec :=
  (i*W.1+j*V.1,i*W.2+j*V.2)

variable {Δ : ℕ} {x y W V z : Vec}

set_option maxHeartbeats 850000 in
theorem mul_num (h : (Δ:ℤ) ∣ det x y) : (Δ:ℤ)*num Δ x y = det x y :=
  Int.mul_ediv_cancel' h

set_option maxHeartbeats 850000 in
theorem neg_num (hΔ : 0 < Δ) (h : (Δ:ℤ) ∣ det x y) : num Δ y x = -num Δ x y := by
  have he : det y x = -det x y := by unfold det; ring
  apply mul_left_cancel₀ (show (Δ:ℤ) ≠ 0 by positivity)
  rw [mul_num (he.symm ▸ dvd_neg.mpr h),mul_neg,mul_num h,he]

set_option maxHeartbeats 850000 in
theorem point_num (hΔ : 0 < Δ) (hx : (Δ:ℤ) ∣ det x W) (hy : (Δ:ℤ) ∣ det x V) (i j : ℤ) :
    num Δ x (point W V i j) = i*num Δ x W+j*num Δ x V := by
  have h : det x (point W V i j) = (Δ:ℤ)*(i*num Δ x W+j*num Δ x V) := by
    rw [mul_add, mul_left_comm _ i,mul_left_comm (Δ:ℤ) j,mul_num hx,mul_num hy]
    simp only [det,point]
    ring
  rw [num,h,Int.mul_ediv_cancel_left _ (by positivity : (Δ:ℤ) ≠ 0)]

set_option maxHeartbeats 850000 in
theorem first_point (hΔ : 0 < Δ) (hv : det W V = (Δ:ℤ)) (i j : ℤ) :
    num Δ (point W V i j) V = i := by
  have he : det (point W V i j) V = (Δ:ℤ)*i := by
    rw [← hv]
    simp only [det,point]
    ring
  rw [num,he,Int.mul_ediv_cancel_left _ (by positivity : (Δ:ℤ) ≠ 0)]

set_option maxHeartbeats 850000 in
theorem second_point (hΔ : 0 < Δ) (hv : det W V = (Δ:ℤ)) (i j : ℤ) :
    num Δ W (point W V i j) = j := by
  have he : det W (point W V i j) = (Δ:ℤ)*j := by
    rw [← hv]
    simp only [det,point]
    ring
  rw [num,he,Int.mul_ediv_cancel_left _ (by positivity : (Δ:ℤ) ≠ 0)]

set_option maxHeartbeats 850000 in
theorem reconstruct (hΔ : 0 < Δ) (hv : det W V = (Δ:ℤ))
    (h1 : (Δ:ℤ) ∣ det z V) (h2 : (Δ:ℤ) ∣ det W z) :
    point W V (num Δ z V) (num Δ W z) = z := by
  have aux (f : Vec → ℤ)
      (h : f (point W V (num Δ z V) (num Δ W z)) =
        num Δ z V*f W + num Δ W z*f V)
      (he : det z V*f W+det W z*f V = det W V*f z) :
      f (point W V (num Δ z V) (num Δ W z)) = f z := by
    apply mul_left_cancel₀ (show (Δ:ℤ) ≠ 0 by positivity)
    rw [h,mul_add,← mul_assoc,← mul_assoc,mul_num h1,mul_num h2,he,hv]
  exact Prod.ext (aux Prod.fst rfl (by unfold det; ring)) (aux Prod.snd rfl (by unfold det; ring))

set_option maxHeartbeats 850000 in
theorem in_lattice (h : (Δ:ℤ) ∣ det x z) (w u : Vec) :
    (Δ:ℤ) ∣ det (point x w u.1 ((Δ:ℤ)*u.2)) z := by
  obtain ⟨n,hn⟩ := h
  use u.1*n+u.2*det w z
  simp only [det,point] at hn ⊢
  linear_combination u.1*hn

end FiveCycle.GramBasis
end

/- Upstream section MinorRoot. -/
section
namespace FiveCycle.MinorRoot

set_option maxHeartbeats 850000 in
abbrev Root := ℕ × ℕ × ℕ

set_option maxHeartbeats 850000 in
def roots (U V : ℕ) : Finset Root :=
  (Finset.Icc U (16*U) ×ˢ (Finset.Ioc V (2*V) ×ˢ Finset.Icc 1 (2*V))).filter fun g =>
    g.2.2 < g.2.1 ∧ g.1*g.2.2 ≡ 1 [MOD g.2.1]

set_option maxHeartbeats 850000 in
def c (g : Root) : ℤ := ↑((g.1*g.2.2-1)/g.2.1 : ℕ)

set_option maxHeartbeats 850000 in
private theorem mem_roots {U V : ℕ} {g : Root} : g ∈ roots U V ↔
    U ≤ g.1 ∧ g.1 ≤ 16*U ∧ V < g.2.1 ∧ g.2.1 ≤ 2*V ∧
      1 ≤ g.2.2 ∧ g.2.2 ≤ 2*V ∧ g.2.2 < g.2.1 ∧ g.1*g.2.2 ≡ 1 [MOD g.2.1] := by
  simp only [roots, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Ioc, and_assoc]

set_option maxHeartbeats 850000 in
theorem det {U V : ℕ} {g : Root} (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V) :
    (g.1 : ℤ)*g.2.2 - (g.2.1 : ℤ)*c g = 1 := by
  obtain ⟨hu, _, hs, _, hd, _, _, hm⟩ := mem_roots.mp hg
  have hp : 1 ≤ g.1*g.2.2 := Nat.mul_pos (hU.trans_le hu) hd
  obtain ⟨r, hr⟩ := (Nat.modEq_iff_dvd' hp).mp hm.symm
  have hc : c g = (r : ℤ) := by
    unfold c
    rw [hr, Nat.mul_div_cancel_left _ (hV.trans hs)]
  have he : g.1*g.2.2 = g.2.1*r+1 := by omega
  have he' : (g.1 : ℤ)*g.2.2 = (g.2.1 : ℤ)*r+1 := by exact_mod_cast he
  rw [hc]
  omega

set_option maxHeartbeats 850000 in
theorem coprime {U V : ℕ} {g : Root} (hg : g ∈ roots U V) : g.1.Coprime g.2.1 := by
  obtain ⟨_, _, _, _, _, _, _, hm⟩ := mem_roots.mp hg
  exact Nat.coprime_of_mul_modEq_one _ hm

set_option maxHeartbeats 850000 in
theorem exists_unique {U V u s : ℕ} (_hU : 0 < U) (hV : 0 < V)
    (hu : U ≤ u) (hu' : u ≤ 16*U) (hs : V < s) (hs' : s ≤ 2*V) (hc : u.Coprime s) :
    ∃! d : ℕ, (u,s,d) ∈ roots U V := by
  have hs₁ : 1 < s := (show 1 ≤ V from hV).trans_lt hs
  letI : NeZero s := ⟨by omega⟩
  let d := ((u : ZMod s)⁻¹).val
  have hds : d < s := ZMod.val_lt _
  have hmod : u*d ≡ 1 [MOD s] := by
    apply (ZMod.natCast_eq_natCast_iff (u*d) 1 s).mp
    rw [Nat.cast_mul, Nat.cast_one]
    dsimp only [d]
    rw [ZMod.natCast_zmod_val]
    exact ZMod.coe_mul_inv_eq_one u hc
  have hd : 1 ≤ d := by
    by_contra hn
    have hd0 : d = 0 := by omega
    have hm : (u*d) % s = 1 % s := hmod
    simp [hd0, Nat.mod_eq_of_lt hs₁] at hm
  refine ⟨d, mem_roots.mpr ⟨hu, hu', hs, hs', hd, hds.le.trans hs', hds, hmod⟩, ?_⟩
  intro t ht
  obtain ⟨_, _, _, _, _, _, hts, htm⟩ := mem_roots.mp ht
  have he : t % s = d % s := Nat.ModEq.cancel_left_of_coprime hc.symm (htm.trans hmod.symm)
  simpa only [Nat.mod_eq_of_lt hts, Nat.mod_eq_of_lt hds] using he

end FiveCycle.MinorRoot
end

/- Upstream section MinorFrame. -/
section
open FiveCycle.MinorRoot
open FiveCycle.MinorLine (Vec dot)

namespace FiveCycle.MinorFrame

set_option maxHeartbeats 850000 in
def act (g : Root) (z : Vec) : Vec :=
  (dot g.1 (c g) z, dot g.2.1 g.2.2 z)

set_option maxHeartbeats 850000 in
def back (g : Root) (z : Vec) : Vec :=
  (g.2.2*z.1 - c g*z.2, -(g.2.1:ℤ)*z.1 + g.1*z.2)

set_option maxHeartbeats 850000 in
def primitive (z : Vec) : Prop := z.1.natAbs.Coprime z.2.natAbs

set_option maxHeartbeats 850000 in
private theorem primitive_iff_isCoprime (z : Vec) : primitive z ↔ IsCoprime z.1 z.2 := by
  rw [primitive, Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]

variable {U V : ℕ} {g : Root}

set_option maxHeartbeats 850000 in
theorem act_back (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V) (z : Vec) :
    act g (back g z) = z := by
  have he := MinorRoot.det hU hV hg
  apply Prod.ext
  · dsimp [act, back, dot]
    linear_combination z.1*he
  · dsimp [act, back, dot]
    linear_combination z.2*he

set_option maxHeartbeats 850000 in
theorem back_act (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V) (z : Vec) :
    back g (act g z) = z := by
  have he := MinorRoot.det hU hV hg
  apply Prod.ext
  · dsimp [act, back, dot]
    linear_combination z.1*he
  · dsimp [act, back, dot]
    linear_combination z.2*he

set_option maxHeartbeats 850000 in
theorem det_act (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V) (z w : Vec) :
    MinorLine.det (act g z) (act g w) = MinorLine.det z w := by
  have he := MinorRoot.det hU hV hg
  dsimp [MinorLine.det, act, dot]
  linear_combination (z.1*w.2-z.2*w.1)*he

set_option maxHeartbeats 850000 in
theorem primitive_act (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V) (z : Vec) :
    primitive (act g z) ↔ primitive z := by
  rw [primitive_iff_isCoprime, primitive_iff_isCoprime]
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨a*g.1+b*g.2.1, a*c g+b*g.2.2, ?_⟩
    dsimp [act, dot] at hab
    linear_combination hab
  · rintro ⟨a, b, hab⟩
    have he := back_act hU hV hg z
    have h₁ : (back g (act g z)).1 = z.1 := congrArg Prod.fst he
    have h₂ : (back g (act g z)).2 = z.2 := congrArg Prod.snd he
    dsimp [back] at h₁ h₂
    refine ⟨a*g.2.2-b*g.2.1, -a*c g+b*g.1, ?_⟩
    linear_combination hab + a*h₁ + b*h₂

set_option maxHeartbeats 850000 in
theorem back_root (hU : 0 < U) (hV : 0 < V) (hg : g ∈ roots U V) :
    back g ((g.1:ℤ), (g.2.1:ℤ)) = (1,0) := by
  have he := MinorRoot.det hU hV hg
  apply Prod.ext
  · dsimp [back]
    linear_combination he
  · dsimp [back]
    ring

end FiveCycle.MinorFrame
end

/- Upstream section MarkResidue. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MarkResidue

set_option maxHeartbeats 650000 in
theorem inverse_class {d v : ℕ} (hd : 0 < d) (hv : v.Coprime d) :
    ∃ r : ℕ, ∀ u : ℕ, u*v ≡ 1 [MOD d] ↔ u ≡ r [MOD d] := by
  letI : NeZero d := ⟨hd.ne'⟩
  let r := ((v : ZMod d)⁻¹).val
  have hr : r*v ≡ 1 [MOD d] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_mul, Nat.cast_one]
    change (↑((v : ZMod d)⁻¹).val : ZMod d) * (v : ZMod d) = 1
    rw [ZMod.natCast_zmod_val, mul_comm, ZMod.coe_mul_inv_eq_one v hv]
  exact ⟨r, fun u =>
    ⟨fun h => Nat.ModEq.cancel_right_of_coprime hv.symm (h.trans hr.symm),
      fun h => (h.mul_right v).trans hr⟩⟩

set_option maxHeartbeats 650000 in
theorem product_iff {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) (u v : ℕ) :
    (∀ p ∈ T, u*v ≡ 1 [MOD p]) ↔ u*v ≡ 1 [MOD ∏ p ∈ T, p] := by
  induction T using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | @insert p T hp ih =>
    have hpp := hT p (Finset.mem_insert_self _ _)
    have hTp (q : ℕ) (hq : q ∈ T) := hT q (Finset.mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ T, q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hpp (hTp q hq)).mpr (fun he => hp (he.symm ▸ hq))
    rw [Finset.prod_insert hp, ← Nat.modEq_and_modEq_iff_modEq_mul hc,
      Finset.forall_mem_insert, ih hTp]

set_option maxHeartbeats 650000 in
theorem coprime_product {T : Finset ℕ} {v : ℕ} (hT : ∀ p ∈ T, p.Prime)
    (hv : ∀ p ∈ T, ¬ p ∣ v) : v.Coprime (∏ p ∈ T, p) :=
  Nat.Coprime.prod_right fun p hp => ((hT p hp).coprime_iff_not_dvd.mpr (hv p hp)).symm

end FiveCycle.MarkResidue
end

/- Upstream section PrimeInterval. -/
section
open scoped Classical

namespace FiveCycle.PrimeInterval

theorem count {A B m : ℕ} (a : ℕ) (hab : A ≤ B) (hm : 0 < m) :
    |(((Finset.Ioc A B).filter (fun n => Nat.ModEq m n a)).card : ℝ) -
        ((B : ℝ)-A)/m| ≤ 1 := by
  let x : ℚ := ((A : ℚ)-a)/m
  let y : ℚ := ((B : ℚ)-a)/m
  let N := ((Finset.Ioc A B).filter (fun n => Nat.ModEq m n a)).card
  have hm' : (0 : ℚ) < m := Nat.cast_pos.mpr hm
  have hxy : x ≤ y := div_le_div_of_nonneg_right (sub_le_sub_right (Nat.cast_le.mpr hab) _) hm'.le
  have hFloor : 0 ≤ ⌊y⌋ - ⌊x⌋ := sub_nonneg.mpr (Int.floor_mono hxy)
  have hCount : (N : ℤ) = ⌊y⌋ - ⌊x⌋ := by
    have he := Nat.Ioc_filter_modEq_card A B hm a
    change (N : ℤ) = max (⌊y⌋ - ⌊x⌋) 0 at he
    rwa [max_eq_left hFloor] at he
  have hReal : (N : ℝ) = (⌊y⌋ : ℝ) - (⌊x⌋ : ℝ) := by exact_mod_cast hCount
  have hxLower : (⌊x⌋ : ℝ) ≤ (x : ℝ) := by exact_mod_cast Int.floor_le x
  have hxUpper : (x : ℝ) < (⌊x⌋ : ℝ) + 1 := by exact_mod_cast Int.lt_floor_add_one x
  have hyLower : (⌊y⌋ : ℝ) ≤ (y : ℝ) := by exact_mod_cast Int.floor_le y
  have hyUpper : (y : ℝ) < (⌊y⌋ : ℝ) + 1 := by exact_mod_cast Int.lt_floor_add_one y
  have hDifference : (y : ℝ) - (x : ℝ) = ((B : ℝ)-A)/m := by
    dsimp only [x,y]
    push_cast
    ring
  change |(N : ℝ) - ((B : ℝ)-A)/m| ≤ 1
  rw [hReal, ← hDifference, abs_le]
  constructor <;> linarith only [hxLower,hxUpper,hyLower,hyUpper]

end FiveCycle.PrimeInterval
end

/- Upstream section MarkSquare. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MarkSquare

set_option maxHeartbeats 650000 in
theorem bound {p v A B : ℕ} (hp : p.Prime) (hv : ¬ p ∣ v) (hab : A ≤ B) (hB : p^2 ≤ B) :
    (∑ u ∈ Finset.Ioc A B, if u*v ≡ 1 [MOD p^2] then (1:ℝ) else 0) ≤
      2*(B:ℝ)/(p:ℝ)^2 := by
  have hd : 0 < p^2 := pow_pos hp.pos _
  have hc : v.Coprime (p^2) := hp.coprime_pow_of_not_dvd hv
  obtain ⟨r, hr⟩ := MarkResidue.inverse_class hd hc
  have hCount := (abs_le.mp (PrimeInterval.count r hab hd)).2
  have hp2 : (0:ℝ) < (p:ℝ)^2 := pow_pos (Nat.cast_pos.mpr hp.pos) _
  have hB' : (p:ℝ)^2 ≤ B := by exact_mod_cast hB
  have hunit : (1:ℝ) ≤ (B:ℝ)/(p:ℝ)^2 :=
    (le_div_iff₀ hp2).mpr (by simpa only [one_mul] using hB')
  have hlen : ((B:ℝ)-A)/(p:ℝ)^2 ≤ (B:ℝ)/(p:ℝ)^2 :=
    div_le_div_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) hp2.le
  calc
    _ = (↑((Finset.Ioc A B).filter (fun u => u ≡ r [MOD p^2])).card:ℝ) := by
      simp only [hr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ((B:ℝ)-A)/(p:ℝ)^2 + 1 := by
      rw [Nat.cast_pow] at hCount
      linarith only [hCount]
    _ ≤ (B:ℝ)/(p:ℝ)^2 + (B:ℝ)/(p:ℝ)^2 := add_le_add hlen hunit
    _ = _ := by ring

end FiveCycle.MarkSquare
end

/- Upstream section ShortHarmonic. -/
section
open scoped BigOperators Classical

namespace FiveCycle.ShortHarmonic

private noncomputable def harmonic (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1)

private theorem harmonic_mono {m n : ℕ} (h : m ≤ n) : harmonic m ≤ harmonic n :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hi => Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le h))
    (fun _ _ _ => by positivity)

private theorem harmonic_mul_succ_le (a b : ℕ) (ha : 0 < a) :
    harmonic (a * (b + 1)) ≤ harmonic a + harmonic b := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  induction b with
  | zero => simp [harmonic]
  | succ b ih =>
    have hPos : (0 : ℝ) < (a : ℝ) * ((b : ℝ) + 1) := by positivity
    have hBlock : (∑ i ∈ Finset.range a, 1 / (((a * (b + 1) + i : ℕ) : ℝ) + 1)) ≤
        1 / ((b : ℝ) + 1) := by
      calc
        _ ≤ ∑ _i ∈ Finset.range a, 1 / ((a : ℝ) * ((b : ℝ) + 1)) := by
          apply Finset.sum_le_sum
          intro i _
          apply one_div_le_one_div_of_le hPos
          push_cast
          linarith only [Nat.cast_nonneg (α := ℝ) i]
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp
    calc
      _ = harmonic (a * (b + 1)) +
          ∑ i ∈ Finset.range a, 1 / (((a * (b + 1) + i : ℕ) : ℝ) + 1) := by
        unfold harmonic
        rw [show a * (b.succ + 1) = a * (b + 1) + a from Nat.mul_succ a (b + 1),
          Finset.sum_range_add]
      _ ≤ harmonic a + harmonic b + 1 / ((b : ℝ) + 1) := add_le_add ih hBlock
      _ = _ := by rw [harmonic, harmonic, harmonic, Finset.sum_range_succ, add_assoc]

private theorem harmonic_mul_le (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    harmonic (a * b) ≤ harmonic a + harmonic b := by
  have h := harmonic_mul_succ_le a (b - 1) ha
  rw [Nat.sub_add_cancel (Nat.one_le_of_lt hb)] at h
  exact h.trans (add_le_add le_rfl (harmonic_mono (Nat.sub_le b 1)))

private theorem harmonic_pos (v : ℕ) (hv : 0 < v) : 0 < harmonic v := by
  have h : harmonic 1 ≤ harmonic v := harmonic_mono (Nat.one_le_of_lt hv)
  have he : harmonic 1 = 1 := by simp [harmonic]
  exact zero_lt_one.trans_le (he ▸ h)

theorem bound (S : Finset ℕ) (y : ℕ) (hy : 1 ≤ y)
    (hs : ∀ p ∈ S, p.Prime ∧ y < p ∧ p ≤ (y + 1) ^ 2) :
    (∑ p ∈ S, 1 / (p : ℝ)) ≤ 12 := by
  let v := y + 1
  let P := S ×ˢ Finset.range v
  let f (u : ℕ × ℕ) := u.1 * (u.2 + 1) - 1
  let w (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hv : 1 < v := by unfold v; omega
  have hPos (u : ℕ × ℕ) (hu : u ∈ P) : 0 < u.1 * (u.2 + 1) :=
    Nat.mul_pos (hs _ (Finset.mem_product.mp hu).1).1.pos (Nat.succ_pos _)
  have hf (u : ℕ × ℕ) (hu : u ∈ P) : f u + 1 = u.1 * (u.2 + 1) :=
    Nat.sub_add_cancel (Nat.one_le_of_lt (hPos u hu))
  have hMaps (u : ℕ × ℕ) (hu : u ∈ P) : f u ∈ Finset.range (v ^ 3) := by
    obtain ⟨hp, hi⟩ := Finset.mem_product.mp hu
    have hMul : u.1 * (u.2 + 1) ≤ v ^ 3 := by
      rw [pow_succ]
      exact Nat.mul_le_mul (hs _ hp).2.2 (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
    exact Finset.mem_range.mpr (by have he := hf u hu; omega)
  have hFiber (n : ℕ) (hn : n ∈ Finset.range (v ^ 3)) :
      (P.filter (fun u => f u = n)).card ≤ 3 := by
    let A := S.filter fun p => p ∣ n + 1
    have hA : A ⊆ (n + 1).primeFactors := by
      intro p hp
      obtain ⟨hpS, hpDvd⟩ := Finset.mem_filter.mp hp
      exact (hs p hpS).1.mem_primeFactors hpDvd (Nat.succ_ne_zero n)
    have hPow : v ^ A.card ≤ v ^ 3 := by
      calc
        _ = ∏ _p ∈ A, v := (Finset.prod_const v).symm
        _ ≤ ∏ p ∈ A, p := Finset.prod_le_prod' fun p hp =>
          Nat.succ_le_of_lt (hs p (Finset.mem_filter.mp hp).1).2.1
        _ ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n)
          ((Finset.prod_dvd_prod_of_subset _ _ _ hA).trans (Nat.prod_primeFactors_dvd _))
        _ ≤ _ := Nat.succ_le_of_lt (Finset.mem_range.mp hn)
    have hSize : A.card ≤ 3 := by
      by_contra! hToo
      exact (not_le_of_gt (pow_lt_pow_right₀ hv hToo)) hPow
    refine le_trans (Finset.card_le_card_of_injOn Prod.fst ?_ ?_) hSize
    · intro u hu
      obtain ⟨huP, huF⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_product.mp huP).1, ⟨u.2 + 1, (congrArg (· + 1) huF).symm.trans (hf u huP)⟩⟩
    · intro u hu u' hu' he
      obtain ⟨huP, huF⟩ := Finset.mem_filter.mp hu
      obtain ⟨hu'P, hu'F⟩ := Finset.mem_filter.mp hu'
      have hMul : u.1 * (u.2 + 1) = u.1 * (u'.2 + 1) := by
        rw [← hf u huP, huF, he, ← hf u' hu'P, hu'F]
      exact Prod.ext he (Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left
        (hs _ (Finset.mem_product.mp huP).1).1.pos hMul))
  have hWeighted : (∑ p ∈ S, 1 / (p : ℝ)) * harmonic v ≤ 3 * harmonic (v ^ 3) := by
    calc
      _ = ∑ u ∈ P, w (f u) := by
        unfold P harmonic
        rw [Finset.sum_mul, Finset.sum_product]
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have hCast : (f (p, i) : ℝ) + 1 = (p : ℝ) * ((i : ℝ) + 1) := by
          exact_mod_cast hf (p, i) (Finset.mem_product.mpr ⟨hp, hi⟩)
        rw [show w (f (p, i)) = 1 / ((f (p, i) : ℝ) + 1) from rfl, hCast,
          one_div_mul_one_div]
      _ = ∑ n ∈ Finset.range (v ^ 3), ∑ u ∈ P with f u = n, w n :=
        (Finset.sum_fiberwise_of_maps_to' hMaps w).symm
      _ ≤ _ := by
        unfold harmonic
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro n hn
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hFiber n hn)
          (by unfold w; positivity)
  have hCube : harmonic (v ^ 3) ≤ 3 * harmonic v := by
    have h2 := harmonic_mul_le v v (zero_lt_one.trans hv) (zero_lt_one.trans hv)
    have h3 := harmonic_mul_le (v * v) v (by positivity) (zero_lt_one.trans hv)
    rw [show v ^ 3 = (v * v) * v by ring]
    linarith only [h2, h3]
  have hH := harmonic_pos v (zero_lt_one.trans hv)
  have hFinal : (∑ p ∈ S, 1 / (p : ℝ)) * harmonic v ≤ 12 * harmonic v := by
    linarith only [hWeighted, hCube, hH]
  exact le_of_mul_le_mul_right hFinal hH

end FiveCycle.ShortHarmonic
end

/- Upstream section ShortBlock. -/
section
open scoped BigOperators Classical

namespace FiveCycle.ShortBlock

def terms (S : Finset ℕ) (r : ℕ) : Finset (Finset ℕ) :=
  S.powerset.filter fun W => W.card ≤ r

noncomputable def poly (S : Finset ℕ) (g : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ W ∈ terms S r, ∏ i ∈ W, -g i

noncomputable def extra (S : Finset ℕ) (g : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ W ∈ S.powersetCard (r + 1), ∏ i ∈ W, g i

private theorem poly_zero (S : Finset ℕ) (g : ℕ → ℝ) : poly S g 0 = 1 := by
  have he : terms S 0 = {∅} := by
    ext W
    simp [terms]
    rintro rfl
    exact Finset.empty_subset _
  simp [poly, he]

private theorem poly_insert_succ {i : ℕ} {S : Finset ℕ} (hi : i ∉ S)
    (g : ℕ → ℝ) (r : ℕ) :
    poly (insert i S) g (r + 1) = poly S g (r + 1) - g i * poly S g r := by
  unfold poly terms
  simp only [Finset.sum_filter]
  rw [Finset.sum_powerset_insert hi, sub_eq_add_neg, ← neg_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro W hW
  have hn : i ∉ W := Finset.notMem_mono (Finset.mem_powerset.mp hW) hi
  simp only [Finset.card_insert_of_notMem hn, Nat.add_le_add_iff_right,
    Finset.prod_insert hn, mul_ite, mul_zero]

private theorem compare (S : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ i ∈ S, 0 ≤ g i ∧ g i ≤ 1) (r : ℕ) :
    (Even r → (∏ i ∈ S, (1 - g i)) ≤ poly S g r) ∧
      (Odd r → poly S g r ≤ (∏ i ∈ S, (1 - g i))) := by
  induction S using Finset.induction_on generalizing r with
  | empty => simp [poly, terms, Finset.filter_singleton]
  | @insert i S hi ih =>
    have hS : ∀ p ∈ S, 0 ≤ g p ∧ g p ≤ 1 := fun p hp => hg p (Finset.mem_insert_of_mem hp)
    have hgi := (hg i (Finset.mem_insert_self i S)).1
    cases r with
    | zero =>
      constructor
      · intro _
        rw [poly_zero]
        exact Finset.prod_le_one₀ (fun p hp => sub_nonneg.mpr (hg p hp).2)
          (fun p hp => sub_le_self _ (hg p hp).1)
      · simp
    | succ r =>
      rw [poly_insert_succ hi, Finset.prod_insert hi]
      constructor
      · intro hEven
        have hOdd := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hEven)
        calc
          _ = (∏ p ∈ S, (1 - g p)) - g i * (∏ p ∈ S, (1 - g p)) := by ring
          _ ≤ _ := sub_le_sub ((ih hS (r + 1)).1 hEven)
            (mul_le_mul_of_nonneg_left ((ih hS r).2 hOdd) hgi)
      · intro hOdd
        have hEven := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hOdd)
        calc
          _ ≤ (∏ p ∈ S, (1 - g p)) - g i * (∏ p ∈ S, (1 - g p)) :=
            sub_le_sub ((ih hS (r + 1)).2 hOdd)
              (mul_le_mul_of_nonneg_left ((ih hS r).1 hEven) hgi)
          _ = _ := by ring

theorem poly_succ (S : Finset ℕ) (g : ℕ → ℝ) (r : ℕ) (hr : Even r) :
    poly S g (r + 1) = poly S g r - extra S g r := by
  have hUnion : terms S (r + 1) = terms S r ∪ S.powersetCard (r + 1) := by
    ext W
    simp only [terms, Finset.mem_filter, Finset.mem_powerset, Finset.mem_union, Finset.mem_powersetCard]
    by_cases h : W ⊆ S
    · simp only [h, true_and]
      omega
    · simp [h]
  have hDis : Disjoint (terms S r) (S.powersetCard (r + 1)) := by
    apply Finset.disjoint_left.mpr
    intro W hW hW'
    have hle := (Finset.mem_filter.mp hW).2
    have he := (Finset.mem_powersetCard.mp hW').2
    omega
  have hSign : Odd (r + 1) := Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr hr)
  have he : (∑ W ∈ S.powersetCard (r + 1), ∏ i ∈ W, -g i) = -(extra S g r) := by
    rw [extra, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro W hW
    rw [Finset.prod_neg, (Finset.mem_powersetCard.mp hW).2, hSign.neg_one_pow, neg_one_mul]
  calc
    _ = poly S g r + (∑ W ∈ S.powersetCard (r + 1), ∏ i ∈ W, -g i) := by
      unfold poly
      rw [hUnion, Finset.sum_union hDis]
    _ = _ := by rw [he, sub_eq_add_neg]

theorem bounds (S : Finset ℕ) (g : ℕ → ℝ) (r : ℕ)
    (hg : ∀ i ∈ S, 0 ≤ g i ∧ g i ≤ 1) (hr : Even r) :
    (∏ i ∈ S, (1 - g i)) ≤ poly S g r ∧
      poly S g r ≤ (∏ i ∈ S, (1 - g i)) + extra S g r := by
  refine ⟨(compare S g hg r).1 hr, ?_⟩
  have hOdd := Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr hr)
  have h := (compare S g hg (r + 1)).2 hOdd
  rw [poly_succ S g r hr] at h
  exact sub_le_iff_le_add.mp h

end FiveCycle.ShortBlock
end

/- Upstream section MasterExtraction. -/
section
open scoped BigOperators Classical
namespace FiveCycle.MasterExtraction

variable {α β : Type*}

theorem exists_sparse_position (A : Finset α) (high full : α → Finset β)
    {B D : ℕ} (hB : 0 < B) (_hD : D ≤ B)
    (hsize : ∀ a ∈ A, (full a).card ≤ D)
    (hwide : B ≤ (A.biUnion high).card) :
    ∃ a ∈ A, ∃ p ∈ high a,
      (B - D) * A.card ≤ B * (A.filter fun b => p ∉ full b).card := by
  let U := A.biUnion high
  have hU : 0 < U.card := hB.trans_le hwide
  let R (p : β) := A.filter fun b => p ∉ full b
  have hdeg : (U.card - D) * A.card ≤ ∑ p ∈ U, (R p).card := by
    calc
      _ = ∑ _b ∈ A, (U.card - D) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
      _ ≤ ∑ b ∈ A, ∑ p ∈ U, if p ∉ full b then 1 else (0 : ℕ) := by
        refine Finset.sum_le_sum fun b hb => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_one]
        have heq : U.filter (fun p => p ∉ full b) = U \ full b := by
          ext p
          simp
        rw [heq]
        exact (Nat.sub_le_sub_left (hsize b hb) U.card).trans (Finset.le_card_sdiff _ _)
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro p _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_one]
  have hsum : ∑ _p ∈ U, (B - D) * A.card ≤ ∑ p ∈ U, B * (R p).card := by
    rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, ← Finset.mul_sum]
    refine le_trans ?_ (Nat.mul_le_mul_left B hdeg)
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    have hu : B ≤ U.card := hwide
    have h₁ := Nat.mul_le_mul_right D hu
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm U.card B]
    exact Nat.sub_le_sub_left h₁ _
  by_contra hnone
  have hlt : ∑ p ∈ U, B * (R p).card < ∑ _p ∈ U, (B - D) * A.card := by
    apply Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hU)
    intro p hp
    obtain ⟨a, ha, hp'⟩ := Finset.mem_biUnion.mp hp
    exact lt_of_not_ge fun h => hnone ⟨a, ha, p, hp', h⟩
  exact (not_lt_of_ge hsum) hlt

theorem exists_triangular (high full : α → Finset β) {B D m : ℕ}
    (hB : 0 < B) (hD : D ≤ B) (A : Finset α)
    (hsize : ∀ a ∈ A, (full a).card ≤ D)
    (hwide : ∀ U ⊆ A, m ≤ U.card → B ≤ (U.biUnion high).card)
    (r : ℕ) (hcount : B ^ r * m ≤ (B - D) ^ r * A.card) :
    ∃ a : Fin r → α, ∃ p : Fin r → β,
      (∀ i, a i ∈ A) ∧ (∀ i, p i ∈ high (a i)) ∧
      ∀ i j, i < j → p i ∉ full (a j) := by
  induction r generalizing A with
  | zero =>
    exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ r ih =>
    have hm : m ≤ A.card := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < B ^ (r + 1) from Nat.pow_pos hB)
      exact hcount.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _))
    obtain ⟨b, hb, q, hq, hret⟩ := exists_sparse_position A high full hB hD hsize
      (hwide A (Finset.Subset.refl _) hm)
    let T := A.filter fun a => q ∉ full a
    have hsub : T ⊆ A := Finset.filter_subset _ _
    have hcnt : B ^ r * m ≤ (B - D) ^ r * T.card := by
      apply Nat.le_of_mul_le_mul_left _ hB
      calc
        _ = B ^ (r + 1) * m := by rw [pow_succ', Nat.mul_assoc]
        _ ≤ (B - D) ^ (r + 1) * A.card := hcount
        _ = (B - D) ^ r * ((B - D) * A.card) := by rw [pow_succ, Nat.mul_assoc]
        _ ≤ (B - D) ^ r * (B * T.card) := Nat.mul_le_mul_left _ hret
        _ = _ := Nat.mul_left_comm _ _ _
    obtain ⟨a, p, ha, hp, hn⟩ := ih T (fun x hx => hsize x (hsub hx))
      (fun U hU => hwide U (hU.trans hsub)) hcnt
    refine ⟨Fin.cons b a, Fin.cons q p, ?_, ?_, ?_⟩
    · exact Fin.cases hb (fun i => hsub (ha i))
    · exact Fin.cases hq hp
    · intro i j
      refine Fin.cases ?_ (fun j => ?_) j
      · intro hi
        exact False.elim (not_lt_of_ge (Fin.zero_le i) hi)
      · refine Fin.cases ?_ (fun i => ?_) i
        · intro _
          simpa using (Finset.mem_filter.mp (ha j)).2
        · intro hij
          simpa using hn i j (Fin.succ_lt_succ_iff.mp hij)

theorem wide_of_distinct (high : α → Finset β) (A : Finset α) {B D m : ℕ}
    (hinj : Set.InjOn high ↑A)
    (hsmall : ∀ a ∈ A, (high a).card ≤ D)
    (hbin : (∑ j ∈ Finset.range (D + 1), B.choose j) < m) :
    ∀ U ⊆ A, m ≤ U.card → B ≤ (U.biUnion high).card := by
  intro U hU hm
  by_contra hb
  let V := U.biUnion high
  have hv : V.card ≤ B := (lt_of_not_ge hb).le
  have hcard : U.card ≤ ∑ j ∈ Finset.range (D + 1), B.choose j := by
    calc
      _ = (U.image high).card := (Finset.card_image_of_injOn (hinj.mono hU)).symm
      _ ≤ ((Finset.range (D + 1)).biUnion fun j => V.powersetCard j).card := by
        apply Finset.card_le_card
        intro s hs
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
        refine Finset.mem_biUnion.mpr ⟨(high a).card,
          Finset.mem_range.mpr (Nat.lt_succ_of_le (hsmall a (hU ha))), ?_⟩
        exact Finset.mem_powersetCard.mpr
          ⟨fun p hp => Finset.mem_biUnion.mpr ⟨a, ha, hp⟩, rfl⟩
      _ ≤ ∑ j ∈ Finset.range (D + 1), (V.powersetCard j).card := Finset.card_biUnion_le
      _ ≤ _ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Finset.card_powersetCard]
        exact Nat.choose_le_choose j hv
  exact (not_lt_of_ge (hm.trans hcard)) hbin

end FiveCycle.MasterExtraction
end

/- Upstream section MasterStages. -/
section
open scoped BigOperators Classical
namespace FiveCycle.MasterStages

open MasterExtraction

variable {α β γ : Type*} (high full : α → Finset β) (tag : α → γ)

def Available (valid : α → Prop) (B D m r : ℕ) (X : Finset β) : Prop :=
  ∃ (A : Finset α) (t : γ),
    (∀ a ∈ A, valid a ∧ tag a = t ∧ high a ⊆ full a ∧ (full a).card ≤ D ∧
      ∀ p ∈ X, p ∉ full a) ∧ Set.InjOn high ↑A ∧ B ^ r * m ≤ (B - D) ^ r * A.card

theorem exists_stages (valid : α → Prop) {B D m r s : ℕ}
    (hB : 0 < B) (hD : D ≤ B)
    (hbin : (∑ j ∈ Finset.range (D + 1), B.choose j) < m)
    (hpool : ∀ X : Finset β, X.card < r * s → Available high full tag valid B D m r X) :
    ∃ (a : Fin (r * s) → α) (p : Fin (r * s) → β) (tags : Finset γ),
      tags.card ≤ s ∧ (∀ i, valid (a i) ∧ tag (a i) ∈ tags ∧ p i ∈ high (a i)) ∧
      ∀ i j, i < j → p i ∉ full (a j) := by
  by_cases hr : r = 0
  · subst r
    rw [Nat.zero_mul]
    exact ⟨Fin.elim0, Fin.elim0, ∅, Nat.zero_le _, fun i => i.elim0, fun i => i.elim0⟩
  induction s with
  | zero =>
    exact ⟨Fin.elim0, Fin.elim0, ∅, le_rfl, fun i => i.elim0, fun i => i.elim0⟩
  | succ s ih =>
    rw [Nat.mul_succ] at hpool ⊢
    obtain ⟨a, p, tags, htags, ha, hp⟩ :=
      ih (fun X hX => hpool X (Nat.lt_of_lt_of_le hX (Nat.le_add_right _ _)))
    let X := Finset.univ.image p
    have hX : X.card < r * s + r := by
      have hle : X.card ≤ r * s := by
        simpa [X] using (Finset.card_image_le (s := Finset.univ) (f := p))
      exact Nat.lt_of_le_of_lt hle (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hr))
    obtain ⟨A, t, hA, hinj, hcount⟩ := hpool X hX
    have hsize (u : α) (hu : u ∈ A) := (hA u hu).2.2.2.1
    have hwide := wide_of_distinct high A hinj
      (fun u hu => (Finset.card_le_card (hA u hu).2.2.1).trans (hsize u hu)) hbin
    obtain ⟨b, q, hb, hq, hn⟩ := exists_triangular high full hB hD A hsize hwide r hcount
    refine ⟨Fin.append a b, Fin.append p q, insert t tags,
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ htags), ?_, ?_⟩
    · intro i
      cases i using Fin.addCases with
      | left i =>
        rw [Fin.append_left, Fin.append_left]
        exact ⟨(ha i).1, Finset.mem_insert_of_mem (ha i).2.1, (ha i).2.2⟩
      | right i =>
        rw [Fin.append_right, Fin.append_right]
        exact ⟨(hA _ (hb i)).1, Finset.mem_insert.mpr (.inl (hA _ (hb i)).2.1), hq i⟩
    · intro i j
      cases i using Fin.addCases with
      | left i =>
        cases j using Fin.addCases with
        | left j =>
          intro hij
          rw [Fin.append_left, Fin.append_left]
          exact hp i j hij
        | right j =>
          intro _
          rw [Fin.append_left, Fin.append_right]
          exact (hA _ (hb j)).2.2.2.2 _ (Finset.mem_image_of_mem p (Finset.mem_univ i))
      | right i =>
        cases j using Fin.addCases with
        | left j =>
          intro hij
          change r * s + i.val < j.val at hij
          omega
        | right j =>
          intro hij
          rw [Fin.append_right, Fin.append_right]
          exact hn i j (Nat.lt_of_add_lt_add_left (show r * s + i.val < r * s + j.val from hij))

end FiveCycle.MasterStages
end

/- Upstream section MasterSupport. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MasterSupport

variable {α β γ Ω : Type*}

theorem sum_weight_card_tags (E : Finset Ω) (T : Finset γ) (tags : Ω → Finset γ)
    (w : Ω → ℝ) (hTags : ∀ ω ∈ E, tags ω ⊆ T) :
    (∑ ω ∈ E, w ω * ((tags ω).card : ℝ)) =
      ∑ t ∈ T, ∑ ω ∈ E.filter (fun ω => t ∈ tags ω), w ω := by
  calc
    _ = ∑ ω ∈ E, ∑ t ∈ T, if t ∈ tags ω then w ω else 0 := by
      apply Finset.sum_congr rfl
      intro ω hω
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (hTags ω hω), Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ t ∈ T, ∑ ω ∈ E, if t ∈ tags ω then w ω else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      rw [← Finset.sum_filter]

private theorem weight_le_card_supports_mul (E : Finset Ω)
    (F : Finset Ω) (hF : F ⊆ E) (selected : Ω → Finset β)
    (S : Finset (Finset β)) (w : Ω → ℝ) {c : ℝ}
    (hw : ∀ ω ∈ E, 0 ≤ w ω)
    (hCover : ∀ ω ∈ F, ∃ U ∈ S, U ⊆ selected ω)
    (hCap : ∀ U ∈ S, (∑ ω ∈ E.filter (fun ω => U ⊆ selected ω), w ω) ≤ c) :
    (∑ ω ∈ F, w ω) ≤ (S.card : ℝ) * c := by
  let tags (ω : Ω) : Finset (Finset β) := S.filter fun U => U ⊆ selected ω
  calc
    _ ≤ ∑ ω ∈ F, w ω * ((tags ω).card : ℝ) := by
      apply Finset.sum_le_sum
      intro ω hω
      obtain ⟨U, hU, hSub⟩ := hCover ω hω
      have hCard : 1 ≤ ((tags ω).card : ℝ) := by
        exact_mod_cast (Finset.card_pos.mpr ⟨U, Finset.mem_filter.mpr ⟨hU, hSub⟩⟩)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hCard (hw ω (hF hω))
    _ = ∑ U ∈ S, ∑ ω ∈ F.filter (fun ω => U ∈ tags ω), w ω := by
      convert sum_weight_card_tags F S tags w (fun _ _ => Finset.filter_subset _ _) using 1
      apply Finset.sum_congr rfl
      intro U _
      apply Finset.sum_congr ?_ fun _ _ => rfl
      ext ω
      simp only [Finset.mem_filter]
    _ ≤ ∑ _U ∈ S, c := by
      apply Finset.sum_le_sum
      intro U hU
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (hCap U hU)
      · intro ω hω
        obtain ⟨hωF, hTag⟩ := Finset.mem_filter.mp hω
        exact Finset.mem_filter.mpr ⟨hF hωF, (Finset.mem_filter.mp hTag).2⟩
      · intro ω hω _
        exact hw ω (Finset.mem_filter.mp hω).1
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

def Eligible (high full : α → Finset β) (tag : α → γ) (valid : α → Prop)
    (X : Finset β) (D l : ℕ) (t : γ) (a : α) : Prop :=
  valid a ∧ tag a = t ∧ high a ⊆ full a ∧ (full a).card ≤ D ∧
    (∀ p ∈ X, p ∉ full a) ∧ l ≤ (high a).card

theorem exists_common_support_records (high full : α → Finset β) (tag : α → γ)
    (valid : α → Prop) (X : Finset β) (E : Finset Ω) (T : Finset γ)
    (tags : Ω → Finset γ) (selected : Ω → Finset β) (w : Ω → ℝ)
    {D l N : ℕ} {c : ℝ} (hc : 0 ≤ c) (hw : ∀ ω ∈ E, 0 ≤ w ω)
    (hTags : ∀ ω ∈ E, tags ω ⊆ T)
    (hRecord : ∀ ω ∈ E, ∀ t ∈ tags ω, ∃ a : α,
      Eligible high full tag valid X D l t a ∧ high a ⊆ selected ω)
    (hCap : ∀ U : Finset β, l ≤ U.card →
      (∑ ω ∈ E.filter (fun ω => U ⊆ selected ω), w ω) ≤ c)
    (hLower : (T.card : ℝ) * c * ((N - 1 : ℕ) : ℝ) <
      ∑ ω ∈ E, w ω * ((tags ω).card : ℝ)) :
    ∃ (A : Finset α) (t : γ), t ∈ T ∧ N ≤ A.card ∧ Set.InjOn high ↑A ∧
      ∀ a ∈ A, Eligible high full tag valid X D l t a := by
  have hTag : ∃ t ∈ T, c * ((N - 1 : ℕ) : ℝ) <
      ∑ ω ∈ E.filter (fun ω => t ∈ tags ω), w ω := by
    by_contra! hNone
    apply (not_le_of_gt hLower)
    rw [sum_weight_card_tags E T tags w hTags]
    calc
      _ ≤ ∑ _t ∈ T, c * ((N - 1 : ℕ) : ℝ) := Finset.sum_le_sum hNone
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  obtain ⟨t, ht, hMass⟩ := hTag
  let F := E.filter fun ω => t ∈ tags ω
  have hFor (ω : ↥F) : ∃ a : α,
      Eligible high full tag valid X D l t a ∧ high a ⊆ selected ω.val := by
    obtain ⟨hω, htω⟩ := Finset.mem_filter.mp ω.property
    exact hRecord ω.val hω t htω
  let a (ω : ↥F) : α := Classical.choose (hFor ω)
  have ha (ω : ↥F) :
      Eligible high full tag valid X D l t (a ω) ∧ high (a ω) ⊆ selected ω.val :=
    Classical.choose_spec (hFor ω)
  let S := F.attach.image fun ω => high (a ω)
  have hSize (U : Finset β) (hU : U ∈ S) : l ≤ U.card := by
    obtain ⟨ω, _, rfl⟩ := Finset.mem_image.mp hU
    exact (ha ω).1.2.2.2.2.2
  have hCover (ω : Ω) (hω : ω ∈ F) : ∃ U ∈ S, U ⊆ selected ω := by
    let ω' : ↥F := ⟨ω, hω⟩
    exact ⟨high (a ω'), Finset.mem_image_of_mem _ (Finset.mem_attach F ω'), (ha ω').2⟩
  have hBound : (∑ ω ∈ F, w ω) ≤ (S.card : ℝ) * c :=
    weight_le_card_supports_mul E F (Finset.filter_subset _ _) selected S w hw hCover
      (fun U hU => hCap U (hSize U hU))
  have hMany : N ≤ S.card := by
    by_contra hNot
    have hSmall : S.card ≤ N - 1 := Nat.le_pred_of_lt (Nat.lt_of_not_ge hNot)
    have hSmallR : (S.card : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hSmall
    have hh := hBound.trans (mul_le_mul_of_nonneg_right hSmallR hc)
    exact (not_le_of_gt hMass) (hh.trans_eq (mul_comm _ _))
  have hRepresentative (U : ↥S) : ∃ a : α,
      high a = U.val ∧ Eligible high full tag valid X D l t a := by
    obtain ⟨ω, _, hEq⟩ := Finset.mem_image.mp U.property
    exact ⟨a ω, hEq, (ha ω).1⟩
  let rep (U : ↥S) : α := Classical.choose (hRepresentative U)
  have hRep (U : ↥S) : high (rep U) = U.val ∧ Eligible high full tag valid X D l t (rep U) :=
    Classical.choose_spec (hRepresentative U)
  have hRepInj : Function.Injective rep := by
    intro U V hEq
    exact Subtype.ext ((hRep U).1.symm.trans ((congrArg high hEq).trans (hRep V).1))
  let A := S.attach.image rep
  have hCard : A.card = S.card := by
    simp only [A, Finset.card_image_of_injective _ hRepInj, Finset.card_attach]
  refine ⟨A, t, ht, hCard ▸ hMany, ?_, ?_⟩
  · intro a₁ ha₁ a₂ ha₂ hEq
    obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp ha₁
    obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp ha₂
    exact congrArg rep (Subtype.ext ((hRep U).1.symm.trans (hEq.trans (hRep V).1)))
  · intro a ha'
    obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp ha'
    exact (hRep U).2

theorem available_of_weighted_support (high full : α → Finset β) (tag : α → γ)
    (valid : α → Prop) (X : Finset β) (E : Finset Ω) (T : Finset γ)
    (tags : Ω → Finset γ) (selected : Ω → Finset β) (w : Ω → ℝ)
    {B D m r l N : ℕ} {c : ℝ} (hc : 0 ≤ c) (hw : ∀ ω ∈ E, 0 ≤ w ω)
    (hTags : ∀ ω ∈ E, tags ω ⊆ T)
    (hRecord : ∀ ω ∈ E, ∀ t ∈ tags ω, ∃ a : α,
      Eligible high full tag valid X D l t a ∧ high a ⊆ selected ω)
    (hCap : ∀ U : Finset β, l ≤ U.card →
      (∑ ω ∈ E.filter (fun ω => U ⊆ selected ω), w ω) ≤ c)
    (hLower : (T.card : ℝ) * c * ((N - 1 : ℕ) : ℝ) <
      ∑ ω ∈ E, w ω * ((tags ω).card : ℝ))
    (hNeed : B ^ r * m ≤ (B - D) ^ r * N) :
    MasterStages.Available high full tag valid B D m r X := by
  obtain ⟨A, t, _, hMany, hInj, hGood⟩ :=
    exists_common_support_records high full tag valid X E T tags selected w hc hw hTags
      hRecord hCap hLower
  refine ⟨A, t, ?_, hInj, hNeed.trans (Nat.mul_le_mul_left _ hMany)⟩
  intro a ha
  obtain ⟨hValid, hTag, hSub, hCard, hAvoid, _⟩ := hGood a ha
  exact ⟨hValid, hTag, hSub, hCard, hAvoid⟩

end FiveCycle.MasterSupport
end
