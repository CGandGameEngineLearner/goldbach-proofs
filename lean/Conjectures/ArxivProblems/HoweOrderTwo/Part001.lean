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
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.List.Range

/-
Adapted from the Mikhail Ivanov formal Baillie–PSW proof.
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

/- Adapted from BPSW.ArcGate in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.ArcGate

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

end BPSW.ArcGate
end

/- Adapted from BPSW.MinorProbe in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorProbe

open BPSW.ArcGate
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

end BPSW.MinorProbe
end

/- Adapted from BPSW.MinorLine in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorLine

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

end BPSW.MinorLine
end

/- Adapted from BPSW.GramBasis in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.GramBasis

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

end BPSW.GramBasis
end

/- Adapted from BPSW.MinorRoot in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.MinorRoot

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

end BPSW.MinorRoot
end

/- Adapted from BPSW.MinorFrame in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open BPSW.MinorRoot
open BPSW.MinorLine (Vec dot)

namespace BPSW.MinorFrame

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

end BPSW.MinorFrame
end

/- Adapted from BPSW.MarkResidue in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MarkResidue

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

end BPSW.MarkResidue
end

/- Adapted from BPSW.PrimeInterval in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped Classical

namespace BPSW.PrimeInterval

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

end BPSW.PrimeInterval
end

/- Adapted from BPSW.MarkSquare in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MarkSquare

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

end BPSW.MarkSquare
end

/- Adapted from BPSW.ShortHarmonic in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.ShortHarmonic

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

end BPSW.ShortHarmonic
end

/- Adapted from BPSW.ShortBlock in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.ShortBlock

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

end BPSW.ShortBlock
end

/- Adapted from BPSW.MasterExtraction in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.MasterExtraction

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

end BPSW.MasterExtraction
end

/- Adapted from BPSW.MasterStages in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.MasterStages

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

end BPSW.MasterStages
end

/- Adapted from BPSW.MasterSupport in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MasterSupport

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

end BPSW.MasterSupport
end

/- Adapted from BPSW.NeutralSubsetFourier in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.NeutralSubsetFourier

variable {ι G : Type*} [CommGroup G]

set_option maxHeartbeats 1500000 in
private theorem character_prod (χ : AddChar (Additive G) ℂ) (g : ι → G) (T : Finset ι) :
    χ (Additive.ofMul (∏ i ∈ T, g i)) = ∏ i ∈ T, χ (Additive.ofMul (g i)) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    change χ (Additive.ofMul (g a) + Additive.ofMul (∏ i ∈ T, g i)) = _
    rw [AddChar.map_add_eq_mul, ih]

variable [Fintype G]

set_option maxHeartbeats 1500000 in
theorem sum_character_products_eq_neutral_count (S : Finset ι) (g : ι → G) :
    (∑ χ : AddChar (Additive G) ℂ, ∏ i ∈ S, (1 + χ (Additive.ofMul (g i)))) =
      ((S.powerset.filter fun J => (∏ i ∈ J, g i) = 1).card : ℂ) * (Fintype.card G : ℂ) := by
  simp_rw [Finset.prod_one_add, ← character_prod]
  rw [Finset.sum_comm]
  simp_rw [AddChar.sum_apply_eq_ite]
  change (∑ J ∈ S.powerset, if (∏ i ∈ J, g i) = 1 then
    (Fintype.card (Additive G) : ℂ) else 0) = _
  rw [Fintype.card_congr (Additive.ofMul : G ≃ Additive G).symm,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

set_option maxHeartbeats 1500000 in
theorem exists_nonempty_neutral_subset_of_fourier (S : Finset ι) (g : ι → G)
    (hBound :
      (∑ χ ∈ Finset.univ.erase (1 : AddChar (Additive G) ℂ),
        ‖∏ i ∈ S, (1 + χ (Additive.ofMul (g i)))‖) + (Fintype.card G : ℝ) <
        (2 : ℝ) ^ S.card) :
    ∃ J : Finset ι, J ⊆ S ∧ J.Nonempty ∧ (∏ i ∈ J, g i) = 1 := by
  by_contra hNo
  have hFilter : (S.powerset.filter fun J => (∏ i ∈ J, g i) = 1) = {∅} := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · intro hJ
      by_contra hj
      exact hNo ⟨J, hJ.1, Finset.nonempty_iff_ne_empty.mpr hj, hJ.2⟩
    · rintro rfl
      simp
  let f (χ : AddChar (Additive G) ℂ) := ∏ i ∈ S, (1 + χ (Additive.ofMul (g i)))
  have hSum : (∑ χ, f χ) = (Fintype.card G : ℂ) := by
    change (∑ χ : AddChar (Additive G) ℂ, ∏ i ∈ S, (1 + χ (Additive.ofMul (g i)))) = _
    rw [sum_character_products_eq_neutral_count, hFilter, Finset.card_singleton,
      Nat.cast_one, one_mul]
  have hOne : f 1 = (2 : ℂ) ^ S.card := by
    simp only [f, AddChar.one_apply, one_add_one_eq_two, Finset.prod_const]
  have hSplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ (1 : AddChar (Additive G) ℂ))
  rw [hSum] at hSplit
  have hRest := eq_sub_of_add_eq hSplit
  have hLower : (2 : ℝ) ^ S.card ≤
      (Fintype.card G : ℝ) + ∑ χ ∈ Finset.univ.erase 1, ‖f χ‖ := calc
    (2 : ℝ) ^ S.card = ‖f 1‖ := by rw [hOne, norm_pow, Complex.norm_two]
    _ = ‖(Fintype.card G : ℂ) - ∑ χ ∈ Finset.univ.erase 1, f χ‖ := congrArg norm hRest
    _ ≤ (Fintype.card G : ℝ) + ‖∑ χ ∈ Finset.univ.erase 1, f χ‖ := by
      simpa only [Complex.norm_natCast] using
        norm_sub_le (Fintype.card G : ℂ) (∑ χ ∈ Finset.univ.erase 1, f χ)
    _ ≤ _ := add_le_add (le_refl _) (norm_sum_le _ _)
  exact (not_lt_of_ge (by simpa only [add_comm] using hLower)) hBound

end BPSW.NeutralSubsetFourier
end

/- Adapted from BPSW.ComponentDefinitions in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW

def lucasU {R : Type*} [CommRing R] (P Q : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | n + 2 => P * lucasU P Q (n + 1) - Q * lucasU P Q n

def lucasV {R : Type*} [CommRing R] (P Q : R) : ℕ → R
  | 0 => 2
  | 1 => P
  | n + 2 => P * lucasV P Q (n + 1) - Q * lucasV P Q n

@[simp] theorem lucasU_zero {R : Type*} [CommRing R] (P Q : R) :
    lucasU P Q 0 = 0 := rfl

@[simp] theorem lucasU_one {R : Type*} [CommRing R] (P Q : R) :
    lucasU P Q 1 = 1 := rfl

theorem lucasU_step {R : Type*} [CommRing R] (P Q : R) (n : ℕ) :
    lucasU P Q (n + 2) = P * lucasU P Q (n + 1) - Q * lucasU P Q n := rfl

@[simp] theorem lucasV_zero {R : Type*} [CommRing R] (P Q : R) :
    lucasV P Q 0 = 2 := rfl

@[simp] theorem lucasV_one {R : Type*} [CommRing R] (P Q : R) :
    lucasV P Q 1 = P := rfl

theorem lucasV_step {R : Type*} [CommRing R] (P Q : R) (n : ℕ) :
    lucasV P Q (n + 2) = P * lucasV P Q (n + 1) - Q * lucasV P Q n := rfl

def Fermat2 (n : ℕ) : Prop := (2 : ZMod n) ^ (n - 1) = 1

def StrongMR2 (n : ℕ) : Prop :=
  ∃ s d : ℕ, n - 1 = 2 ^ s * d ∧ Odd d ∧
    ((2 : ZMod n) ^ d = 1 ∨
      ∃ r : ℕ, r < s ∧ (2 : ZMod n) ^ (2 ^ r * d) = -1)

def OrdinaryLucas (n : ℕ) (P Q : ZMod n) : Prop :=
  lucasU P Q (n + 1) = 0

def StrongLucas (n : ℕ) (P Q : ZMod n) : Prop :=
  ∃ t e : ℕ, n + 1 = 2 ^ t * e ∧ Odd e ∧
    (lucasU P Q e = 0 ∨
      ∃ r : ℕ, r < t ∧ lucasV P Q (2 ^ r * e) = 0)

end BPSW
end

/- Adapted from BPSW.ComponentImplications in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW

section LucasIdentities

variable {R : Type*} [CommRing R] (P Q : R)

theorem lucasU_add_succ (m n : ℕ) :
    lucasU P Q (m + n + 1) =
      lucasU P Q (m + 1) * lucasU P Q (n + 1) -
        Q * lucasU P Q m * lucasU P Q n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
      rw [show m + 1 + 1 = m + 2 by omega, lucasU_step]
      simp [lucasU_step]
      ring
  | more n h₀ h₁ =>
      have hindex : m + (n + 2) + 1 = (m + n + 1) + 2 := by omega
      rw [hindex, lucasU_step]
      rw [show m + n + 1 + 1 = m + (n + 1) + 1 by omega, h₁, h₀]
      rw [show n + 2 + 1 = (n + 1) + 2 by omega, lucasU_step P Q (n + 1),
        lucasU_step P Q n]
      ring

theorem lucasV_eq (n : ℕ) :
    lucasV P Q n = 2 * lucasU P Q (n + 1) - P * lucasU P Q n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [lucasU_step]; ring
  | more n h₀ h₁ =>
      rw [lucasV_step, h₁, h₀]
      rw [show n + 2 + 1 = (n + 1) + 2 by omega, lucasU_step P Q (n + 1),
        lucasU_step P Q n]
      ring

theorem lucasU_double (m : ℕ) :
    lucasU P Q (2 * m) = lucasU P Q m * lucasV P Q m := by
  cases m with
  | zero => simp
  | succ k =>
      rw [show 2 * (k + 1) = (k + 1) + k + 1 by omega, lucasU_add_succ,
        lucasV_eq]
      rw [show k + 1 + 1 = k + 2 by omega, lucasU_step]
      ring

theorem lucasU_zero_mul_pow_two (m k : ℕ) (hm : lucasU P Q m = 0) :
    lucasU P Q (2 ^ k * m) = 0 := by
  induction k with
  | zero => simpa using hm
  | succ k ih =>
      rw [pow_succ, show 2 ^ k * 2 * m = 2 * (2 ^ k * m) by ring,
        lucasU_double, ih, zero_mul]

theorem lucasV_zero_implies_lucasU_zero (e r t : ℕ) (hrt : r < t)
    (hv : lucasV P Q (2 ^ r * e) = 0) :
    lucasU P Q (2 ^ t * e) = 0 := by
  have hz : lucasU P Q (2 ^ (r + 1) * e) = 0 := by
    rw [pow_succ, show 2 ^ r * 2 * e = 2 * (2 ^ r * e) by ring,
      lucasU_double, hv, mul_zero]
  have h := lucasU_zero_mul_pow_two P Q (2 ^ (r + 1) * e) (t - (r + 1)) hz
  have ht : t - (r + 1) + (r + 1) = t := by omega
  simpa only [← mul_assoc, ← pow_add, ht] using h

end LucasIdentities

theorem strongLucas_implies_ordinaryLucas {n : ℕ} {P Q : ZMod n}
    (h : StrongLucas n P Q) : OrdinaryLucas n P Q := by
  rcases h with ⟨t, e, hne, _he, hU | ⟨r, hrt, hV⟩⟩
  · unfold OrdinaryLucas
    rw [hne]
    exact lucasU_zero_mul_pow_two P Q e t hU
  · unfold OrdinaryLucas
    rw [hne]
    exact lucasV_zero_implies_lucasU_zero P Q e r t hrt hV

section MRIdentity

variable {R : Type*} [CommRing R]

theorem strong_power_implies_fermat (a : R) (s d : ℕ)
    (h : a ^ d = 1 ∨ ∃ r : ℕ, r < s ∧ a ^ (2 ^ r * d) = -1) :
    a ^ (2 ^ s * d) = 1 := by
  rcases h with h | ⟨r, hrs, h⟩
  · rw [mul_comm (2 ^ s) d, pow_mul, h, one_pow]
  · have hsq : a ^ (2 ^ (r + 1) * d) = 1 := by
      rw [pow_succ, show 2 ^ r * 2 * d = (2 ^ r * d) * 2 by ring,
        pow_mul, h]
      ring
    have hs : (r + 1) + (s - (r + 1)) = s := by omega
    have hexp : 2 ^ s * d = (2 ^ (r + 1) * d) * 2 ^ (s - (r + 1)) := by
      calc
        2 ^ s * d = 2 ^ ((r + 1) + (s - (r + 1))) * d := by rw [hs]
        _ = (2 ^ (r + 1) * d) * 2 ^ (s - (r + 1)) := by rw [pow_add]; ring
    rw [hexp, pow_mul, hsq, one_pow]

end MRIdentity

theorem strongMR2_implies_fermat2 {n : ℕ} (h : StrongMR2 n) : Fermat2 n := by
  rcases h with ⟨s, d, hnd, _hd, h⟩
  unfold Fermat2
  rw [hnd]
  exact strong_power_implies_fermat (2 : ZMod n) s d h

end BPSW
end

/- Adapted from BPSW.Selfridge in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW

def selfridgeD (k : ℕ) : ℤ := (-1 : ℤ) ^ k * (2 * k + 5 : ℕ)

def selfridgeQ (k : ℕ) : ℤ := (1 - selfridgeD k) / 4

def SelectedCore (n k : ℕ) : Prop :=
  jacobiSym (selfridgeD k) n = -1 ∧
    ∀ j < k, jacobiSym (selfridgeD j) n ≠ -1

def NoProperFactorAt (n j : ℕ) : Prop :=
  ¬ (1 < (selfridgeD j).natAbs.gcd n ∧ (selfridgeD j).natAbs.gcd n < n)

def Selected (n k : ℕ) : Prop :=
  SelectedCore n k ∧ ∀ j ≤ k, NoProperFactorAt n j

@[simp] theorem selfridgeD_natAbs (k : ℕ) : (selfridgeD k).natAbs = 2 * k + 5 := by
  simp only [selfridgeD, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg,
    Int.natAbs_one, Int.natAbs_natCast, one_pow, one_mul]

theorem selectedCore_unique {n k l : ℕ} (hk : SelectedCore n k)
    (hl : SelectedCore n l) : k = l := by
  rcases lt_trichotomy k l with h | h | h
  · exact False.elim (hl.2 k h hk.1)
  · exact h
  · exact False.elim (hk.2 l h hl.1)

theorem selfridgeD_even (m : ℕ) : selfridgeD (2 * m) = 4 * (m : ℤ) + 5 := by
  norm_num [selfridgeD, pow_mul]
  ring

theorem selfridgeD_odd (m : ℕ) : selfridgeD (2 * m + 1) = -(4 * (m : ℤ) + 7) := by
  norm_num [selfridgeD, pow_add, pow_mul]
  ring

theorem selfridgeD_one_mod_four (k : ℕ) : selfridgeD k % 4 = 1 := by
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hk : k = 2 * m := by omega
    rw [hk, selfridgeD_even]
    omega
  · have hk : k = 2 * m + 1 := by omega
    rw [hk, selfridgeD_odd]
    omega

theorem selfridge_discriminant (k : ℕ) : 1 - 4 * selfridgeQ k = selfridgeD k := by
  have hmod := selfridgeD_one_mod_four k
  have hdiv : (4 : ℤ) ∣ 1 - selfridgeD k := by omega
  have hcancel := Int.ediv_mul_cancel hdiv
  unfold selfridgeQ
  omega

theorem selected_unique {n k l : ℕ} (hk : Selected n k)
    (hl : Selected n l) : k = l :=
  selectedCore_unique hk.1 hl.1

theorem selectedCore_discriminant_ne_square {n k : ℕ} (h : SelectedCore n k)
    (a : ℤ) : selfridgeD k ≠ a ^ 2 := by
  intro heq
  have hj := h.1
  rw [heq, jacobiSym.pow_left] at hj
  rcases jacobiSym.trichotomy a n with hzero | hone | hneg
  · rw [hzero] at hj
    norm_num at hj
  · rw [hone] at hj
    norm_num at hj
  · rw [hneg] at hj
    norm_num at hj

theorem selectedCore_input_ne_square {n k : ℕ} (h : SelectedCore n k)
    (a : ℕ) : n ≠ a ^ 2 := by
  intro heq
  have hj := h.1
  rw [heq, jacobiSym.pow_right] at hj
  rcases jacobiSym.trichotomy (selfridgeD k) a with hzero | hone | hneg
  · rw [hzero] at hj
    norm_num at hj
  · rw [hone] at hj
    norm_num at hj
  · rw [hneg] at hj
    norm_num at hj

theorem selectedCore_not_nine (n : ℕ) : ¬ SelectedCore n 2 := by
  intro h
  apply selectedCore_discriminant_ne_square h 3
  norm_num [selfridgeD]

theorem selected_index_lt_of_proper_divisor {n k j : ℕ} (h : Selected n k)
    (hdiv : (2 * j + 5) ∣ n) (hlt : 2 * j + 5 < n) : k < j := by
  by_contra hnot
  have hle : j ≤ k := by omega
  have hguard := h.2 j hle
  have hgcd : (selfridgeD j).natAbs.gcd n = 2 * j + 5 := by
    rw [selfridgeD_natAbs, Nat.gcd_eq_left hdiv]
  apply hguard
  rw [hgcd]
  exact ⟨by omega, hlt⟩

theorem selected_abs_lt_of_proper_divisor {n k j : ℕ} (h : Selected n k)
    (hdiv : (2 * j + 5) ∣ n) (hlt : 2 * j + 5 < n) :
    (selfridgeD k).natAbs < 2 * j + 5 := by
  rw [selfridgeD_natAbs]
  have := selected_index_lt_of_proper_divisor h hdiv hlt
  omega

theorem no_selected_of_five_dvd {n : ℕ} (hdiv : 5 ∣ n) (hlt : 5 < n) :
    ∀ k, ¬ Selected n k := by
  intro k h
  have : k < 0 := selected_index_lt_of_proper_divisor (j := 0) h hdiv hlt
  omega

theorem selected_zero_of_seven_dvd {n k : ℕ} (h : Selected n k)
    (hdiv : 7 ∣ n) (hlt : 7 < n) : k = 0 := by
  have : k < 1 := selected_index_lt_of_proper_divisor (j := 1) h hdiv hlt
  omega

theorem selected_lt_two_of_eleven_dvd {n k : ℕ} (h : Selected n k)
    (hdiv : 11 ∣ n) (hlt : 11 < n) : k < 2 := by
  have hk : k < 3 := selected_index_lt_of_proper_divisor (j := 3) h hdiv hlt
  have hk2 : k ≠ 2 := by
    intro heq
    subst k
    exact selectedCore_not_nine n h.1
  omega

theorem selectedCore_not_product_of_earlier {n k i j : ℕ} (h : SelectedCore n k)
    (hi : i < k) (hj : j < k)
    (hiz : jacobiSym (selfridgeD i) n ≠ 0)
    (hjz : jacobiSym (selfridgeD j) n ≠ 0)
    (hprod : selfridgeD k = selfridgeD i * selfridgeD j) : False := by
  have hone_i : jacobiSym (selfridgeD i) n = 1 := by
    rcases jacobiSym.trichotomy (selfridgeD i) n with hz | ho | hm
    · exact False.elim (hiz hz)
    · exact ho
    · exact False.elim (h.2 i hi hm)
  have hone_j : jacobiSym (selfridgeD j) n = 1 := by
    rcases jacobiSym.trichotomy (selfridgeD j) n with hz | ho | hm
    · exact False.elim (hjz hz)
    · exact ho
    · exact False.elim (h.2 j hj hm)
  have hminus := h.1
  rw [hprod, jacobiSym.mul_left, hone_i, hone_j] at hminus
  norm_num at hminus

theorem selectedCore_not_product {n k i j : ℕ} (h : SelectedCore n k)
    (hi : i < k) (hj : j < k)
    (hprod : selfridgeD k = selfridgeD i * selfridgeD j) : False := by
  apply selectedCore_not_product_of_earlier h hi hj ?_ ?_ hprod
  · intro hz
    have hh := h.1
    rw [hprod, jacobiSym.mul_left, hz, zero_mul] at hh
    norm_num at hh
  · intro hz
    have hh := h.1
    rw [hprod, jacobiSym.mul_left, hz, mul_zero] at hh
    norm_num at hh

theorem selectedCore_not_1065 (n : ℕ) : ¬ SelectedCore n 530 := by
  intro h
  apply selectedCore_not_product (i := 5) (j := 33) h (by norm_num) (by norm_num)
  norm_num [selfridgeD]

end BPSW
end

/- Adapted from BPSW.Acceptances in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW

def InputGuards (n k : ℕ) : Prop :=
  3 ≤ n ∧ Odd n ∧ (∀ a : ℕ, n ≠ a ^ 2) ∧ Selected n k ∧
    (selfridgeQ k).natAbs.gcd n = 1

def GuardedAccepts (base : ℕ → Prop)
    (lucas : (n : ℕ) → ZMod n → ZMod n → Prop) (n : ℕ) : Prop :=
  n = 2 ∨ ∃ k, InputGuards n k ∧ base n ∧ lucas n 1 (selfridgeQ k : ZMod n)

def AcceptsWW : ℕ → Prop := GuardedAccepts Fermat2 OrdinaryLucas
def AcceptsSW : ℕ → Prop := GuardedAccepts StrongMR2 OrdinaryLucas
def AcceptsWS : ℕ → Prop := GuardedAccepts Fermat2 StrongLucas
def AcceptsSS : ℕ → Prop := GuardedAccepts StrongMR2 StrongLucas

theorem guardedAccepts_mono {base₁ base₂ : ℕ → Prop}
    {lucas₁ lucas₂ : (n : ℕ) → ZMod n → ZMod n → Prop}
    (hb : ∀ n, base₁ n → base₂ n)
    (hl : ∀ n P Q, lucas₁ n P Q → lucas₂ n P Q)
    {n : ℕ} (h : GuardedAccepts base₁ lucas₁ n) :
    GuardedAccepts base₂ lucas₂ n := by
  rcases h with htwo | ⟨k, hg, hbase, hlucas⟩
  · exact Or.inl htwo
  · exact Or.inr ⟨k, hg, hb n hbase, hl n _ _ hlucas⟩

theorem acceptsSS_implies_SW {n : ℕ} (h : AcceptsSS n) : AcceptsSW n :=
  guardedAccepts_mono (fun _ hbase => hbase)
    (fun _ _ _ hl => strongLucas_implies_ordinaryLucas hl) h

theorem acceptsSS_implies_WS {n : ℕ} (h : AcceptsSS n) : AcceptsWS n :=
  guardedAccepts_mono (fun _ hb => strongMR2_implies_fermat2 hb)
    (fun _ _ _ hl => hl) h

theorem acceptsSW_implies_WW {n : ℕ} (h : AcceptsSW n) : AcceptsWW n :=
  guardedAccepts_mono (fun _ hb => strongMR2_implies_fermat2 hb)
    (fun _ _ _ hl => hl) h

theorem acceptsWS_implies_WW {n : ℕ} (h : AcceptsWS n) : AcceptsWW n :=
  guardedAccepts_mono (fun _ hb => hb)
    (fun _ _ _ hl => strongLucas_implies_ordinaryLucas hl) h

theorem acceptsSS_implies_WW {n : ℕ} (h : AcceptsSS n) : AcceptsWW n :=
  acceptsSW_implies_WW (acceptsSS_implies_SW h)

def Sound (accepts : ℕ → Prop) : Prop := ∀ n, accepts n → Nat.Prime n
def Complete (accepts : ℕ → Prop) : Prop := ∀ n, Nat.Prime n → accepts n
def Correct (accepts : ℕ → Prop) : Prop := ∀ n, accepts n ↔ Nat.Prime n
def HasCounterexample (accepts : ℕ → Prop) : Prop :=
  ∃ n, accepts n ∧ ¬ Nat.Prime n

theorem soundSS_of_soundWW (h : Sound AcceptsWW) : Sound AcceptsSS :=
  fun n hn => h n (acceptsSS_implies_WW hn)

theorem counterexampleWW_of_counterexampleSS (h : HasCounterexample AcceptsSS) :
    HasCounterexample AcceptsWW := by
  obtain ⟨n, hn, hnp⟩ := h
  exact ⟨n, acceptsSS_implies_WW hn, hnp⟩

theorem correctSS_of_correctWW_of_completeSS
    (hweak : Correct AcceptsWW) (hprime : Complete AcceptsSS) : Correct AcceptsSS := by
  intro n
  exact ⟨fun hn => (hweak n).mp (acceptsSS_implies_WW hn), hprime n⟩

theorem guardedAccepts_two (base : ℕ → Prop)
    (lucas : (n : ℕ) → ZMod n → ZMod n → Prop) : GuardedAccepts base lucas 2 :=
  Or.inl rfl

theorem guardedAccepts_three_le_of_ne_two {base : ℕ → Prop}
    {lucas : (n : ℕ) → ZMod n → ZMod n → Prop} {n : ℕ}
    (h : GuardedAccepts base lucas n) (hne : n ≠ 2) : 3 ≤ n := by
  rcases h with htwo | ⟨k, hg, _hb, _hl⟩
  · exact False.elim (hne htwo)
  · exact hg.1

theorem acceptsWW_fermat2_of_ne_two {n : ℕ} (h : AcceptsWW n)
    (hne : n ≠ 2) : Fermat2 n := by
  rcases h with htwo | ⟨k, _hg, hb, _hl⟩
  · exact False.elim (hne htwo)
  · exact hb

theorem no_guardedAccepts_of_five_dvd {base : ℕ → Prop}
    {lucas : (n : ℕ) → ZMod n → ZMod n → Prop} {n : ℕ}
    (hdiv : 5 ∣ n) (hlt : 5 < n) : ¬ GuardedAccepts base lucas n := by
  intro h
  rcases h with htwo | ⟨k, hg, _hb, _hl⟩
  · omega
  · exact no_selected_of_five_dvd hdiv hlt k hg.2.2.2.1

theorem no_weak_of_five_dvd {n : ℕ} (hdiv : 5 ∣ n) (hlt : 5 < n) :
    ¬ AcceptsWW n := no_guardedAccepts_of_five_dvd hdiv hlt

theorem no_strong_of_five_dvd {n : ℕ} (hdiv : 5 ∣ n) (hlt : 5 < n) :
    ¬ AcceptsSS n := no_guardedAccepts_of_five_dvd hdiv hlt

theorem guardedAccepts_parameter_bound {base : ℕ → Prop}
    {lucas : (n : ℕ) → ZMod n → ZMod n → Prop} {n j : ℕ}
    (h : GuardedAccepts base lucas n) (hne : n ≠ 2)
    (hdiv : (2 * j + 5) ∣ n) (hlt : 2 * j + 5 < n) :
    ∃ k, InputGuards n k ∧ (selfridgeD k).natAbs < 2 * j + 5 := by
  rcases h with htwo | ⟨k, hg, _hb, _hl⟩
  · exact False.elim (hne htwo)
  · exact ⟨k, hg, selected_abs_lt_of_proper_divisor hg.2.2.2.1 hdiv hlt⟩

end BPSW
end

/- Adapted from BPSW.PrimeSelector in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW

theorem prime_exists_selfridge_nonresidue_lt {p : ℕ} (hp : Nat.Prime p)
    (hp2 : p ≠ 2) : ∃ j : ℕ, j < 2 * p ∧ jacobiSym (selfridgeD j) p = -1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare (F := ZMod p) hchar
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    exact hp2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le)
  have hfour : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by ring]
    exact mul_ne_zero htwo htwo
  let a : ZMod p := (x - 1) / 4
  have ha : 4 * a + 1 = x := by
    calc
      4 * a + 1 = a * 4 + 1 := by ring
      _ = x := by rw [div_mul_cancel₀ (x - 1) hfour]; ring
  let k : ℕ := a.val
  have hkcast : (k : ZMod p) = a := ZMod.natCast_zmod_val a
  have hk0 : k ≠ 0 := by
    intro hk
    have ha0 : a = 0 := by rw [← hkcast, hk]; simp
    have hx1 : x = 1 := by rw [ha0] at ha; simpa using ha.symm
    apply hx
    rw [hx1]
    exact ⟨1, by simp⟩
  have hkpos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  have hkp : k < p := ZMod.val_lt a
  have hmag : 2 * (2 * (k - 1)) + 5 = 4 * k + 1 := by omega
  have hD : selfridgeD (2 * (k - 1)) = (4 * k + 1 : ℕ) := by
    unfold selfridgeD
    rw [hmag, pow_mul]
    norm_num
  have hDcast : (selfridgeD (2 * (k - 1)) : ZMod p) = x := by
    rw [hD]
    push_cast
    rw [hkcast]
    exact ha
  refine ⟨2 * (k - 1), by omega, ?_⟩
  apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
  rwa [hDcast]

theorem prime_noProperFactorAt {p : ℕ} (hp : Nat.Prime p) (j : ℕ) :
    NoProperFactorAt p j := by
  intro h
  have hd : (selfridgeD j).natAbs.gcd p ∣ p := Nat.gcd_dvd_right _ _
  rcases hp.eq_one_or_self_of_dvd _ hd with hg | hg
  · omega
  · omega

theorem prime_exists_selected_lt {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    ∃ j : ℕ, j < 2 * p ∧ Selected p j := by
  classical
  obtain ⟨j, hjlt, hj⟩ := prime_exists_selfridge_nonresidue_lt hp hp2
  have hex : ∃ k, jacobiSym (selfridgeD k) p = -1 := ⟨j, hj⟩
  refine ⟨Nat.find hex, lt_of_le_of_lt (Nat.find_min' hex hj) hjlt, ?_⟩
  constructor
  · exact ⟨Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  · intro k _hk
    exact prime_noProperFactorAt hp k

theorem prime_selectedCore_Q_ne_zero {p k : ℕ} (hp : Nat.Prime p)
    (hk : SelectedCore p k) : (selfridgeQ k : ZMod p) ≠ 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  intro hQ
  have hdisc := congrArg (fun z : ℤ => (z : ZMod p)) (selfridge_discriminant k)
  push_cast at hdisc
  rw [hQ] at hdisc
  have hD : (selfridgeD k : ZMod p) = 1 := by simpa using hdisc.symm
  have hnonsquare := ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mp hk.1
  apply hnonsquare
  rw [hD]
  exact ⟨1, by simp⟩

theorem prime_selectedCore_Q_coprime {p k : ℕ} (hp : Nat.Prime p)
    (hk : SelectedCore p k) : (selfridgeQ k).natAbs.gcd p = 1 := by
  change Nat.Coprime (selfridgeQ k).natAbs p
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro hdiv
  apply prime_selectedCore_Q_ne_zero hp hk
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hdiv)

end BPSW
end

/- Adapted from BPSW.PrimeBase in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW

theorem fermat_power_implies_strong {R : Type*} [CommRing R] [IsDomain R]
    (a : R) (s d : ℕ) (h : a ^ (2 ^ s * d) = 1) :
    a ^ d = 1 ∨ ∃ r : ℕ, r < s ∧ a ^ (2 ^ r * d) = -1 := by
  induction s with
  | zero => exact Or.inl (by simpa using h)
  | succ s ih =>
      have hsquare : (a ^ (2 ^ s * d)) ^ 2 = 1 := by
        calc
          (a ^ (2 ^ s * d)) ^ 2 = a ^ ((2 ^ s * d) * 2) := (pow_mul _ _ _).symm
          _ = a ^ (2 ^ (s + 1) * d) := by congr 1; rw [pow_succ]; ring
          _ = 1 := h
      rcases sq_eq_one_iff.mp hsquare with h₁ | hm₁
      · rcases ih h₁ with hd | ⟨r, hrs, hr⟩
        · exact Or.inl hd
        · exact Or.inr ⟨r, Nat.lt_succ_of_lt hrs, hr⟩
      · exact Or.inr ⟨s, Nat.lt_succ_self s, hm₁⟩

theorem prime_implies_fermat2 {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    Fermat2 p := by
  letI : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
    exact hp2 (Nat.le_antisymm hle hp.two_le)
  exact ZMod.pow_card_sub_one_eq_one htwo

theorem prime_implies_strongMR2 {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    StrongMR2 p := by
  letI : Fact p.Prime := ⟨hp⟩
  have hn : p - 1 ≠ 0 := by have := hp.two_le; omega
  obtain ⟨s, d, hd, hpd⟩ := Nat.exists_eq_two_pow_mul_odd hn
  refine ⟨s, d, hpd, hd, fermat_power_implies_strong (2 : ZMod p) s d ?_⟩
  have hf : (2 : ZMod p) ^ (p - 1) = 1 := prime_implies_fermat2 hp hp2
  rwa [hpd] at hf

end BPSW
end

/- Adapted from BPSW.LucasDomain in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW

theorem ordinary_lucas_power_implies_strong {R : Type*} [CommRing R] [IsDomain R]
    (P Q : R) (t e : ℕ) (h : lucasU P Q (2 ^ t * e) = 0) :
    lucasU P Q e = 0 ∨ ∃ r : ℕ, r < t ∧ lucasV P Q (2 ^ r * e) = 0 := by
  induction t with
  | zero => exact Or.inl (by simpa using h)
  | succ t ih =>
      have hprod : lucasU P Q (2 ^ t * e) * lucasV P Q (2 ^ t * e) = 0 := by
        rw [← lucasU_double]
        have hi : 2 * (2 ^ t * e) = 2 ^ (t + 1) * e := by rw [pow_succ]; ring
        rwa [hi]
      rcases mul_eq_zero.mp hprod with hU | hV
      · rcases ih hU with he | ⟨r, hrt, hr⟩
        · exact Or.inl he
        · exact Or.inr ⟨r, Nat.lt_succ_of_lt hrt, hr⟩
      · exact Or.inr ⟨t, Nat.lt_succ_self t, hV⟩

theorem prime_ordinaryLucas_implies_strongLucas {p : ℕ} (hp : Nat.Prime p)
    {P Q : ZMod p} (h : OrdinaryLucas p P Q) : StrongLucas p P Q := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨t, e, he, hpe⟩ := Nat.exists_eq_two_pow_mul_odd (n := p + 1) (by omega)
  refine ⟨t, e, hpe, he, ordinary_lucas_power_implies_strong P Q t e ?_⟩
  change lucasU P Q (p + 1) = 0 at h
  rwa [hpe] at h

theorem prime_strongLucas_iff_ordinaryLucas {p : ℕ} (hp : Nat.Prime p)
    (P Q : ZMod p) : StrongLucas p P Q ↔ OrdinaryLucas p P Q :=
  ⟨strongLucas_implies_ordinaryLucas, prime_ordinaryLucas_implies_strongLucas hp⟩

end BPSW
end

/- Adapted from BPSW.PrimeGuards in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW

theorem prime_inputGuards_of_selected {p k : ℕ} (hp : Nat.Prime p)
    (hp2 : p ≠ 2) (hk : Selected p k) : InputGuards p k := by
  refine ⟨?_, hp.odd_of_ne_two hp2, ?_, hk, prime_selectedCore_Q_coprime hp hk.1⟩
  · have := hp.two_le
    omega
  · exact fun a => selectedCore_input_ne_square hk.1 a

theorem prime_exists_inputGuards_lt {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    ∃ k : ℕ, k < 2 * p ∧ InputGuards p k := by
  obtain ⟨k, hlt, hk⟩ := prime_exists_selected_lt hp hp2
  exact ⟨k, hlt, prime_inputGuards_of_selected hp hp2 hk⟩

theorem prime_acceptsWW_iff_selected_ordinaryLucas {p : ℕ} (hp : Nat.Prime p)
    (hp2 : p ≠ 2) : AcceptsWW p ↔
      ∃ k, Selected p k ∧ OrdinaryLucas p 1 (selfridgeQ k : ZMod p) := by
  constructor
  · rintro (h2 | ⟨k, hg, _hb, hL⟩)
    · exact False.elim (hp2 h2)
    · exact ⟨k, hg.2.2.2.1, hL⟩
  · rintro ⟨k, hk, hL⟩
    exact Or.inr ⟨k, prime_inputGuards_of_selected hp hp2 hk,
      prime_implies_fermat2 hp hp2, hL⟩

theorem prime_acceptsSS_iff_selected_ordinaryLucas {p : ℕ} (hp : Nat.Prime p)
    (hp2 : p ≠ 2) : AcceptsSS p ↔
      ∃ k, Selected p k ∧ OrdinaryLucas p 1 (selfridgeQ k : ZMod p) := by
  constructor
  · rintro (h2 | ⟨k, hg, _hb, hL⟩)
    · exact False.elim (hp2 h2)
    · exact ⟨k, hg.2.2.2.1, strongLucas_implies_ordinaryLucas hL⟩
  · rintro ⟨k, hk, hL⟩
    exact Or.inr ⟨k, prime_inputGuards_of_selected hp hp2 hk,
      prime_implies_strongMR2 hp hp2, prime_ordinaryLucas_implies_strongLucas hp hL⟩

end BPSW
end

/- Adapted from BPSW.PrimeLucas in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW

open QuadraticAlgebra

theorem lucas_omega_pow_components {R : Type*} [CommRing R] (P Q : R) (n : ℕ) :
    ((omega : QuadraticAlgebra R (-Q) P) ^ (n + 1)).re = -Q * lucasU P Q n ∧
      ((omega : QuadraticAlgebra R (-Q) P) ^ (n + 1)).im = lucasU P Q (n + 1) := by
  induction n with
  | zero => simp [omega]
  | succ n ih =>
      rw [pow_succ _ (n + 1)]
      simp only [re_mul, im_mul, omega_re, omega_im, mul_zero, mul_one,
        zero_add, add_zero, ih.1, ih.2]
      constructor
      · trivial
      · rw [lucasU_step]
        ring

theorem lucasU_eq_im_omega_pow {R : Type*} [CommRing R] (P Q : R) (n : ℕ) :
    lucasU P Q n = ((omega : QuadraticAlgebra R (-Q) P) ^ n).im := by
  cases n with
  | zero => simp [im_one]
  | succ n => exact (lucas_omega_pow_components P Q n).2.symm

theorem prime_ordinaryLucas_of_jacobi {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (Q : ℤ) (hJ : jacobiSym (1 - 4 * Q) p = -1) :
    OrdinaryLucas p 1 (Q : ZMod p) := by
  letI : Fact p.Prime := ⟨hp⟩
  let q : ZMod p := Q
  let A := QuadraticAlgebra (ZMod p) (-q) 1
  let f : ZMod p →+* A := algebraMap (ZMod p) A
  letI : CharP A p := charP_of_injective_algebraMap
    (R := ZMod p) (A := A) QuadraticAlgebra.algebraMap_injective p
  let w : A := omega
  let x : A := 2 * w - 1
  have hw2 : w ^ 2 = w - f q := by
    ext <;> simp [w, f, A, pow_two]
  have hx2 : x ^ 2 = f (1 - 4 * q) := by
    calc
      x ^ 2 = 4 * w ^ 2 - 4 * w + 1 := by dsimp [x]; ring
      _ = f (1 - 4 * q) := by
        rw [hw2]
        simp only [map_sub, map_mul, map_ofNat, map_one]
        ring
  have hEuler : (1 - 4 * q) ^ (p / 2) = -1 := by
    have he := legendreSym.eq_pow p (1 - 4 * Q)
    rw [jacobiSym.legendreSym.to_jacobiSym, hJ] at he
    simpa [q] using he.symm
  have hpodd : p = 2 * (p / 2) + 1 := by
    have hmod := hp.eq_two_or_odd.resolve_left hp2
    omega
  have hxp : x ^ p = -x := by
    calc
      x ^ p = x ^ (2 * (p / 2) + 1) := by rw [← hpodd]
      _ = (x ^ 2) ^ (p / 2) * x := by rw [pow_add, pow_mul, pow_one]
      _ = (f (1 - 4 * q)) ^ (p / 2) * x := by rw [hx2]
      _ = f ((1 - 4 * q) ^ (p / 2)) * x := by rw [map_pow]
      _ = -x := by rw [hEuler, map_neg, map_one, neg_one_mul]
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    exact hp2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le)
  have htwoUnit : IsUnit (2 : A) := by
    have hh := (isUnit_iff_ne_zero.mpr htwo).map f
    simpa only [map_ofNat] using hh
  have htwoP : (2 : A) ^ p = 2 := by
    have hh := congrArg f (ZMod.pow_card (2 : ZMod p))
    simpa only [map_pow, map_ofNat] using hh
  have hwp : w ^ p = 1 - w := by
    apply htwoUnit.mul_left_cancel
    calc
      2 * w ^ p = (2 * w - 1) ^ p + 1 := by
        rw [sub_pow_char, mul_pow, htwoP, one_pow]
        ring
      _ = -x + 1 := by rw [show 2 * w - 1 = x from rfl, hxp]
      _ = 2 * (1 - w) := by dsimp [x]; ring
  have hfinal : w ^ (p + 1) = f q := by
    calc
      w ^ (p + 1) = w ^ p * w := pow_succ w p
      _ = (1 - w) * w := by rw [hwp]
      _ = w - w ^ 2 := by ring
      _ = f q := by rw [hw2]; ring
  unfold OrdinaryLucas
  rw [lucasU_eq_im_omega_pow]
  change (w ^ (p + 1)).im = 0
  have hh := congrArg QuadraticAlgebra.im hfinal
  change (w ^ (p + 1)).im = 0 at hh
  exact hh

theorem prime_ordinaryLucas_at_selected {p k : ℕ} (hp : Nat.Prime p)
    (hp2 : p ≠ 2) (hk : Selected p k) :
    OrdinaryLucas p 1 (selfridgeQ k : ZMod p) := by
  apply prime_ordinaryLucas_of_jacobi hp hp2 (selfridgeQ k)
  rw [selfridge_discriminant]
  exact hk.1.1

theorem completeSS : Complete AcceptsSS := by
  intro p hp
  by_cases hp2 : p = 2
  · exact Or.inl hp2
  · apply (prime_acceptsSS_iff_selected_ordinaryLucas hp hp2).mpr
    obtain ⟨k, _hlt, hk⟩ := prime_exists_selected_lt hp hp2
    exact ⟨k, hk, prime_ordinaryLucas_at_selected hp hp2 hk⟩

theorem completeSW : Complete AcceptsSW :=
  fun p hp => acceptsSS_implies_SW (completeSS p hp)

theorem completeWS : Complete AcceptsWS :=
  fun p hp => acceptsSS_implies_WS (completeSS p hp)

theorem completeWW : Complete AcceptsWW :=
  fun p hp => acceptsSS_implies_WW (completeSS p hp)

theorem correctWW_iff_soundWW : Correct AcceptsWW ↔ Sound AcceptsWW := by
  constructor
  · exact fun h p hp => (h p).mp hp
  · exact fun h p => ⟨h p, completeWW p⟩

theorem correctSS_iff_soundSS : Correct AcceptsSS ↔ Sound AcceptsSS := by
  constructor
  · exact fun h p hp => (h p).mp hp
  · exact fun h p => ⟨h p, completeSS p⟩

end BPSW
end

/- Adapted from BPSW.LucasLifting in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW

open QuadraticAlgebra

theorem map_lucasU {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (P Q : R) (k : ℕ) : f (lucasU P Q k) = lucasU (f P) (f Q) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k h₀ h₁ => simp only [lucasU_step, map_sub, map_mul, h₀, h₁]

theorem intCast_lucasU (P Q : ℤ) (m k : ℕ) :
    ((lucasU P Q k : ℤ) : ZMod m) = lucasU (P : ZMod m) (Q : ZMod m) k :=
  map_lucasU (Int.castRingHom (ZMod m)) P Q k

theorem intCast_isUnit_of_coprime (Q : ℤ) (m : ℕ)
    (hQ : Q.natAbs.Coprime m) : IsUnit (Q : ZMod m) := by
  have habs : IsUnit (Q.natAbs : ZMod m) := (ZMod.isUnit_iff_coprime _ _).mpr hQ
  rcases Int.natAbs_eq Q with hQpos | hQneg
  · rw [hQpos, Int.cast_natCast]
    exact habs
  · rw [hQneg, Int.cast_neg, Int.cast_natCast]
    exact habs.neg

theorem quad_sub_star {R : Type*} [CommRing R] {a b : R}
    (z : QuadraticAlgebra R a b) :
    z - star z = algebraMap R _ z.im *
      (2 * (omega : QuadraticAlgebra R a b) - algebraMap R _ b) := by
  ext <;> simp [omega] <;> ring

theorem quad_eq_star_of_im_zero {R : Type*} [CommRing R] {a b : R}
    (z : QuadraticAlgebra R a b) (hz : z.im = 0) : z = star z := by
  ext <;> simp [hz]

theorem quad_im_zero_of_eq_star {R : Type*} [CommRing R] {a b : R}
    (h2 : IsUnit (2 : R)) (z : QuadraticAlgebra R a b) (hz : z = star z) :
    z.im = 0 := by
  have hi := congrArg QuadraticAlgebra.im hz
  simp only [im_star] at hi
  apply h2.mul_left_cancel
  rw [mul_zero, two_mul]
  exact eq_neg_iff_add_eq_zero.mp hi

theorem add_pow_succ_of_square_zero {R : Type*} [CommRing R]
    (a x : R) (hx : x ^ 2 = 0) (k : ℕ) :
    (a + x) ^ (k + 1) = a ^ (k + 1) + (k + 1 : ℕ) * a ^ k * x := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        (a + x) ^ (k + 1 + 1) = (a + x) ^ (k + 1) * (a + x) := pow_succ _ _
        _ = a ^ (k + 1 + 1) + (k + 1 + 1 : ℕ) * a ^ (k + 1) * x +
            (k + 1 : ℕ) * a ^ k * x ^ 2 := by
              rw [ih]
              push_cast
              simp only [pow_succ]
              ring
        _ = a ^ (k + 1 + 1) + (k + 1 + 1 : ℕ) * a ^ (k + 1) * x := by
          rw [hx]
          ring

theorem pow_eq_of_square_zero_sub {R : Type*} [CommRing R]
    (a b : R) (p : ℕ) (hp : 0 < p)
    (hsq : (a - b) ^ 2 = 0) (hann : (p : R) * (a - b) = 0) : a ^ p = b ^ p := by
  have h := add_pow_succ_of_square_zero b (a - b) hsq (p - 1)
  have hp' : p - 1 + 1 = p := by omega
  rw [hp', show b + (a - b) = a by ring] at h
  rw [h]
  have hz : (p : R) * b ^ (p - 1) * (a - b) = 0 := by
    calc
      (p : R) * b ^ (p - 1) * (a - b) = b ^ (p - 1) * ((p : R) * (a - b)) := by ring
      _ = 0 := by rw [hann, mul_zero]
  rw [hz, add_zero]

theorem units_pow_eq_of_coprime {A : Type*} [CommMonoid A]
    (u v : Aˣ) (m p z : ℕ) (hm : m.Coprime p)
    (huv : u ^ m = v ^ m) (hlift : u ^ (p * z) = v ^ (p * z)) :
    u ^ z = v ^ z := by
  let g : Aˣ := u / v
  have hgm : g ^ m = 1 := by simpa only [g, div_pow, div_eq_one] using huv
  have hgl : g ^ (p * z) = 1 := by simpa only [g, div_pow, div_eq_one] using hlift
  have hom : orderOf g ∣ m := orderOf_dvd_of_pow_eq_one hgm
  have hol : orderOf g ∣ p * z := orderOf_dvd_of_pow_eq_one hgl
  have hoc : (orderOf g).Coprime p := hm.of_dvd_left hom
  have hoz : orderOf g ∣ z := hoc.dvd_mul_left.mp hol
  have hgz : g ^ z = 1 := orderOf_dvd_iff_pow_eq_one.mp hoz
  simpa only [g, div_pow, div_eq_one] using hgz

theorem lucas_square_lift_of_residual_zero {p m z : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (P Q : ℤ)
    (hQ : Q.natAbs.Coprime p) (hm : m.Coprime p)
    (hmain : lucasU (P : ZMod (p ^ 2)) (Q : ZMod (p ^ 2)) m = 0)
    (hres : lucasU (P : ZMod p) (Q : ZMod p) z = 0) :
    lucasU (P : ZMod (p ^ 2)) (Q : ZMod (p ^ 2)) z = 0 := by
  let R := ZMod (p ^ 2)
  let A := QuadraticAlgebra R (-(Q : R)) (P : R)
  let f : R →+* A := algebraMap R A
  let w : A := omega
  have h2R : IsUnit (2 : R) := by
    apply (ZMod.isUnit_iff_coprime 2 (p ^ 2)).mpr
    exact (Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2)).pow_right 2
  have hQR : IsUnit (Q : R) := intCast_isUnit_of_coprime Q (p ^ 2) (hQ.pow_right 2)
  have hw : IsUnit w := by
    apply QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
    simpa [w, QuadraticAlgebra.norm_def, omega] using hQR
  have hwstar : IsUnit (star w) := hw.star
  obtain ⟨u, hu⟩ := hw
  obtain ⟨v, hv⟩ := hwstar
  have him : (w ^ m).im = 0 := by
    rw [← lucasU_eq_im_omega_pow]
    exact hmain
  have huv : u ^ m = v ^ m := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, hu, hv]
    rw [← star_pow]
    exact quad_eq_star_of_im_zero (w ^ m) him
  have hresInt : (p : ℤ) ∣ lucasU P Q z := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    rw [intCast_lucasU]
    exact hres
  obtain ⟨c, hc⟩ := hresInt
  have himz : (w ^ z).im = (p : R) * (c : R) := by
    rw [← lucasU_eq_im_omega_pow, ← intCast_lucasU, hc]
    push_cast
    rfl
  have hdiff : w ^ z - (star w) ^ z = (p : A) *
      (f (c : R) * (2 * w - f (P : R))) := by
    rw [← star_pow, quad_sub_star, himz]
    change f ((p : R) * (c : R)) * (2 * w - f (P : R)) = _
    rw [map_mul, map_natCast]
    ring
  have hpR : (p : R) ^ 2 = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr dvd_rfl
  have hpA : (p : A) ^ 2 = 0 := by
    have hpmap : f (p : R) = (p : A) := map_natCast f p
    calc
      (p : A) ^ 2 = (f (p : R)) ^ 2 := by rw [hpmap]
      _ = f ((p : R) ^ 2) := (f.map_pow _ _).symm
      _ = 0 := by rw [hpR, map_zero]
  have hsq : (w ^ z - (star w) ^ z) ^ 2 = 0 := by
    rw [hdiff, mul_pow, hpA, zero_mul]
  have hann : (p : A) * (w ^ z - (star w) ^ z) = 0 := by
    rw [hdiff, ← mul_assoc, ← pow_two, hpA, zero_mul]
  have hpowers : w ^ (p * z) = (star w) ^ (p * z) := by
    have h := pow_eq_of_square_zero_sub (w ^ z) ((star w) ^ z) p hp.pos hsq hann
    simpa only [← pow_mul, Nat.mul_comm z p] using h
  have hlift : u ^ (p * z) = v ^ (p * z) := by
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, hu, hv] using hpowers
  have hfinal := units_pow_eq_of_coprime u v m p z hm huv hlift
  have heq : w ^ z = star (w ^ z) := by
    have h := congrArg (fun a : Aˣ => (a : A)) hfinal
    rw [star_pow]
    simpa only [Units.val_pow_eq_pow_val, hu, hv] using h
  rw [lucasU_eq_im_omega_pow]
  exact quad_im_zero_of_eq_star h2R (w ^ z) heq

theorem ordinaryLucas_square_lift {n p z : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hdiv : p ^ 2 ∣ n) (P Q : ℤ) (hQ : Q.natAbs.Coprime p)
    (hmain : lucasU (P : ZMod n) (Q : ZMod n) (n + 1) = 0)
    (hres : lucasU (P : ZMod p) (Q : ZMod p) z = 0) :
    lucasU (P : ZMod (p ^ 2)) (Q : ZMod (p ^ 2)) z = 0 := by
  have hpn : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hdiv
  have hm : (n + 1).Coprime p := by
    apply Nat.Coprime.of_dvd_right hpn
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left n)
  have hlocal := congrArg (ZMod.castHom hdiv (ZMod (p ^ 2))) hmain
  simp only [map_lucasU, map_intCast, map_zero] at hlocal
  exact lucas_square_lift_of_residual_zero hp hp2 P Q hQ hm hlocal hres

theorem ordinaryLucas_square_lift_inert {n p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hdiv : p ^ 2 ∣ n) (Q : ℤ) (hQ : Q.natAbs.Coprime p)
    (hmain : OrdinaryLucas n 1 (Q : ZMod n))
    (hJ : jacobiSym (1 - 4 * Q) p = -1) :
    lucasU (1 : ZMod (p ^ 2)) (Q : ZMod (p ^ 2)) (p + 1) = 0 := by
  have hm : lucasU ((1 : ℤ) : ZMod n) (Q : ZMod n) (n + 1) = 0 := by
    simpa only [OrdinaryLucas, Int.cast_one] using hmain
  have hr : lucasU ((1 : ℤ) : ZMod p) (Q : ZMod p) (p + 1) = 0 := by
    simpa only [OrdinaryLucas, Int.cast_one] using prime_ordinaryLucas_of_jacobi hp hp2 Q hJ
  simpa only [Int.cast_one] using ordinaryLucas_square_lift hp hp2 hdiv 1 Q hQ hm hr

theorem prime_lucas_split {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (Q : ℤ) (hQ : Q.natAbs.Coprime p) (hJ : jacobiSym (1 - 4 * Q) p = 1) :
    lucasU (1 : ZMod p) (Q : ZMod p) (p - 1) = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  let q : ZMod p := Q
  let A := QuadraticAlgebra (ZMod p) (-q) 1
  let f : ZMod p →+* A := algebraMap (ZMod p) A
  letI : CharP A p := charP_of_injective_algebraMap
    (R := ZMod p) (A := A) QuadraticAlgebra.algebraMap_injective p
  let w : A := omega
  let x : A := 2 * w - 1
  have hw2 : w ^ 2 = w - f q := by
    ext <;> simp [w, f, A, pow_two]
  have hx2 : x ^ 2 = f (1 - 4 * q) := by
    calc
      x ^ 2 = 4 * w ^ 2 - 4 * w + 1 := by dsimp [x]; ring
      _ = f (1 - 4 * q) := by
        rw [hw2]
        simp only [map_sub, map_mul, map_ofNat, map_one]
        ring
  have hEuler : (1 - 4 * q) ^ (p / 2) = 1 := by
    have he := legendreSym.eq_pow p (1 - 4 * Q)
    rw [jacobiSym.legendreSym.to_jacobiSym, hJ] at he
    simpa [q] using he.symm
  have hpodd : p = 2 * (p / 2) + 1 := by
    have hmod := hp.eq_two_or_odd.resolve_left hp2
    omega
  have hxp : x ^ p = x := by
    calc
      x ^ p = x ^ (2 * (p / 2) + 1) := by rw [← hpodd]
      _ = (x ^ 2) ^ (p / 2) * x := by rw [pow_add, pow_mul, pow_one]
      _ = (f (1 - 4 * q)) ^ (p / 2) * x := by rw [hx2]
      _ = f ((1 - 4 * q) ^ (p / 2)) * x := by rw [map_pow]
      _ = x := by rw [hEuler, map_one, one_mul]
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    exact hp2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le)
  have htwoUnit : IsUnit (2 : A) := by
    have hh := (isUnit_iff_ne_zero.mpr htwo).map f
    simpa only [map_ofNat] using hh
  have htwoP : (2 : A) ^ p = 2 := by
    have hh := congrArg f (ZMod.pow_card (2 : ZMod p))
    simpa only [map_pow, map_ofNat] using hh
  have hwp : w ^ p = w := by
    apply htwoUnit.mul_left_cancel
    calc
      2 * w ^ p = (2 * w - 1) ^ p + 1 := by
        rw [sub_pow_char, mul_pow, htwoP, one_pow]
        ring
      _ = x + 1 := by rw [show 2 * w - 1 = x from rfl, hxp]
      _ = 2 * w := by dsimp [x]; ring
  have hwU : IsUnit w := by
    apply QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
    simpa [w, QuadraticAlgebra.norm_def, omega] using intCast_isUnit_of_coprime Q p hQ
  have hwm1 : w ^ (p - 1) = 1 := by
    apply hwU.mul_right_cancel
    rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ p by have := hp.two_le; omega),
      hwp, one_mul]
  rw [lucasU_eq_im_omega_pow]
  change (w ^ (p - 1)).im = 0
  rw [hwm1, QuadraticAlgebra.im_one]

theorem ordinaryLucas_square_lift_split {n p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hdiv : p ^ 2 ∣ n) (Q : ℤ) (hQ : Q.natAbs.Coprime p)
    (hmain : OrdinaryLucas n 1 (Q : ZMod n))
    (hJ : jacobiSym (1 - 4 * Q) p = 1) :
    lucasU (1 : ZMod (p ^ 2)) (Q : ZMod (p ^ 2)) (p - 1) = 0 := by
  have hm : lucasU ((1 : ℤ) : ZMod n) (Q : ZMod n) (n + 1) = 0 := by
    simpa only [OrdinaryLucas, Int.cast_one] using hmain
  have hr : lucasU ((1 : ℤ) : ZMod p) (Q : ZMod p) (p - 1) = 0 := by
    simpa only [Int.cast_one] using prime_lucas_split hp hp2 Q hQ hJ
  simpa only [Int.cast_one] using ordinaryLucas_square_lift hp hp2 hdiv 1 Q hQ hm hr

theorem ordinaryLucas_square_lift_either {n p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hdiv : p ^ 2 ∣ n) (Q : ℤ) (hQ : Q.natAbs.Coprime p)
    (hD : (1 - 4 * Q).natAbs.Coprime p) (hmain : OrdinaryLucas n 1 (Q : ZMod n)) :
    lucasU (1 : ZMod (p ^ 2)) (Q : ZMod (p ^ 2)) (p - 1) = 0 ∨
      lucasU (1 : ZMod (p ^ 2)) (Q : ZMod (p ^ 2)) (p + 1) = 0 := by
  have hDgcd : (1 - 4 * Q).gcd p = 1 := by
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hD
  rcases jacobiSym.eq_one_or_neg_one hDgcd with hplus | hminus
  · exact Or.inl (ordinaryLucas_square_lift_split hp hp2 hdiv Q hQ hmain hplus)
  · exact Or.inr (ordinaryLucas_square_lift_inert hp hp2 hdiv Q hQ hmain hminus)

theorem guarded_ordinaryLucas_square_lift_either {n p k : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hdiv : p ^ 2 ∣ n)
    (hg : InputGuards n k) (hmain : OrdinaryLucas n 1 (selfridgeQ k : ZMod n)) :
    lucasU (1 : ZMod (p ^ 2)) (selfridgeQ k : ZMod (p ^ 2)) (p - 1) = 0 ∨
      lucasU (1 : ZMod (p ^ 2)) (selfridgeQ k : ZMod (p ^ 2)) (p + 1) = 0 := by
  have hpn : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hdiv
  have hQ : (selfridgeQ k).natAbs.Coprime p :=
    (show (selfridgeQ k).natAbs.Coprime n from hg.2.2.2.2).of_dvd_right hpn
  have hnz : n ≠ 0 := by have := hg.1; omega
  letI : NeZero n := ⟨hnz⟩
  have hDgcd : (selfridgeD k).gcd n = 1 := by
    by_contra hbad
    have hz := jacobiSym.eq_zero_iff_not_coprime.mpr hbad
    rw [hg.2.2.2.1.1.1] at hz
    norm_num at hz
  have hD : (1 - 4 * selfridgeQ k).natAbs.Coprime p := by
    rw [selfridge_discriminant]
    apply Nat.Coprime.of_dvd_right hpn
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hDgcd
  exact ordinaryLucas_square_lift_either hp hp2 hdiv (selfridgeQ k) hQ hD hmain

end BPSW
end

/- Adapted from BPSW.LucasPrimePower in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW

open QuadraticAlgebra

theorem lucas_primePower_succ_lift {p m z e : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (P Q : ℤ)
    (hQ : Q.natAbs.Coprime p) (hm : m.Coprime p) (he : 0 < e)
    (hmain : lucasU (P : ZMod (p ^ (e + 1))) (Q : ZMod (p ^ (e + 1))) m = 0)
    (hres : lucasU (P : ZMod (p ^ e)) (Q : ZMod (p ^ e)) z = 0) :
    lucasU (P : ZMod (p ^ (e + 1))) (Q : ZMod (p ^ (e + 1))) z = 0 := by
  let R := ZMod (p ^ (e + 1))
  let A := QuadraticAlgebra R (-(Q : R)) (P : R)
  let f : R →+* A := algebraMap R A
  let w : A := omega
  have h2R : IsUnit (2 : R) := by
    apply (ZMod.isUnit_iff_coprime 2 (p ^ (e + 1))).mpr
    exact (Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2)).pow_right (e + 1)
  have hQR : IsUnit (Q : R) :=
    intCast_isUnit_of_coprime Q (p ^ (e + 1)) (hQ.pow_right (e + 1))
  have hw : IsUnit w := by
    apply QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
    simpa [w, QuadraticAlgebra.norm_def, omega] using hQR
  have hwstar : IsUnit (star w) := hw.star
  obtain ⟨u, hu⟩ := hw
  obtain ⟨v, hv⟩ := hwstar
  have him : (w ^ m).im = 0 := by
    rw [← lucasU_eq_im_omega_pow]
    exact hmain
  have huv : u ^ m = v ^ m := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, hu, hv]
    rw [← star_pow]
    exact quad_eq_star_of_im_zero (w ^ m) him
  have hresInt : ((p ^ e : ℕ) : ℤ) ∣ lucasU P Q z := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ e)).mp
    rw [intCast_lucasU]
    exact hres
  obtain ⟨c, hc⟩ := hresInt
  have himz : (w ^ z).im = (p : R) ^ e * (c : R) := by
    rw [← lucasU_eq_im_omega_pow, ← intCast_lucasU, hc]
    push_cast
    rfl
  have hdiff : w ^ z - (star w) ^ z = (p : A) ^ e *
      (f (c : R) * (2 * w - f (P : R))) := by
    rw [← star_pow, quad_sub_star, himz]
    change f ((p : R) ^ e * (c : R)) * (2 * w - f (P : R)) = _
    rw [map_mul, map_pow, map_natCast]
    ring
  have hpR : (p : R) ^ (e + 1) = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr dvd_rfl
  have hpA : (p : A) ^ (e + 1) = 0 := by
    have hpmap : f (p : R) = (p : A) := map_natCast f p
    calc
      (p : A) ^ (e + 1) = (f (p : R)) ^ (e + 1) := by rw [hpmap]
      _ = f ((p : R) ^ (e + 1)) := (f.map_pow _ _).symm
      _ = 0 := by rw [hpR, map_zero]
  have hp2e : ((p : A) ^ e) ^ 2 = 0 := by
    rw [← pow_mul]
    exact pow_eq_zero_of_le (by omega : e + 1 ≤ e * 2) hpA
  have hsq : (w ^ z - (star w) ^ z) ^ 2 = 0 := by
    rw [hdiff, mul_pow, hp2e, zero_mul]
  have hann : (p : A) * (w ^ z - (star w) ^ z) = 0 := by
    rw [hdiff, ← mul_assoc, ← pow_succ', hpA, zero_mul]
  have hpowers : w ^ (p * z) = (star w) ^ (p * z) := by
    have h := pow_eq_of_square_zero_sub (w ^ z) ((star w) ^ z) p hp.pos hsq hann
    simpa only [← pow_mul, Nat.mul_comm z p] using h
  have hlift : u ^ (p * z) = v ^ (p * z) := by
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, hu, hv] using hpowers
  have hfinal := units_pow_eq_of_coprime u v m p z hm huv hlift
  have heq : w ^ z = star (w ^ z) := by
    have h := congrArg (fun a : Aˣ => (a : A)) hfinal
    rw [star_pow]
    simpa only [Units.val_pow_eq_pow_val, hu, hv] using h
  rw [lucasU_eq_im_omega_pow]
  exact quad_im_zero_of_eq_star h2R (w ^ z) heq

theorem lucas_primePower_lift_of_residual_zero {p m z E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (P Q : ℤ)
    (hQ : Q.natAbs.Coprime p) (hm : m.Coprime p) (hE : 0 < E)
    (hmain : lucasU (P : ZMod (p ^ E)) (Q : ZMod (p ^ E)) m = 0)
    (hres : lucasU (P : ZMod p) (Q : ZMod p) z = 0) :
    lucasU (P : ZMod (p ^ E)) (Q : ZMod (p ^ E)) z = 0 := by
  have aux : ∀ t : ℕ, 0 < t →
      lucasU (P : ZMod (p ^ t)) (Q : ZMod (p ^ t)) m = 0 →
      lucasU (P : ZMod (p ^ t)) (Q : ZMod (p ^ t)) z = 0 := by
    intro t
    induction t with
    | zero => intro ht; omega
    | succ t ih =>
        intro _ht htop
        cases t with
        | zero =>
            have hdiv : p ^ (0 + 1) ∣ p := by simp
            have hbase := congrArg (ZMod.castHom hdiv (ZMod (p ^ (0 + 1)))) hres
            simpa only [map_lucasU, map_intCast, map_zero] using hbase
        | succ e =>
            have hdiv : p ^ (e + 1) ∣ p ^ (e + 1 + 1) := pow_dvd_pow p (by omega)
            have hdown := congrArg (ZMod.castHom hdiv (ZMod (p ^ (e + 1)))) htop
            simp only [map_lucasU, map_intCast, map_zero] at hdown
            exact lucas_primePower_succ_lift hp hp2 P Q hQ hm (by omega) htop
              (ih (by omega) hdown)
  exact aux E hE hmain

theorem ordinaryLucas_primePower_lift {n p z E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E) (hdiv : p ^ E ∣ n)
    (P Q : ℤ) (hQ : Q.natAbs.Coprime p)
    (hmain : lucasU (P : ZMod n) (Q : ZMod n) (n + 1) = 0)
    (hres : lucasU (P : ZMod p) (Q : ZMod p) z = 0) :
    lucasU (P : ZMod (p ^ E)) (Q : ZMod (p ^ E)) z = 0 := by
  have hpn : p ∣ n := (dvd_pow_self p hE.ne').trans hdiv
  have hm : (n + 1).Coprime p := by
    apply Nat.Coprime.of_dvd_right hpn
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left n)
  have hlocal := congrArg (ZMod.castHom hdiv (ZMod (p ^ E))) hmain
  simp only [map_lucasU, map_intCast, map_zero] at hlocal
  exact lucas_primePower_lift_of_residual_zero hp hp2 P Q hQ hm hE hlocal hres

theorem ordinaryLucas_primePower_lift_inert {n p E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E) (hdiv : p ^ E ∣ n)
    (Q : ℤ) (hQ : Q.natAbs.Coprime p) (hmain : OrdinaryLucas n 1 (Q : ZMod n))
    (hJ : jacobiSym (1 - 4 * Q) p = -1) :
    lucasU (1 : ZMod (p ^ E)) (Q : ZMod (p ^ E)) (p + 1) = 0 := by
  have hm : lucasU ((1 : ℤ) : ZMod n) (Q : ZMod n) (n + 1) = 0 := by
    simpa only [OrdinaryLucas, Int.cast_one] using hmain
  have hr : lucasU ((1 : ℤ) : ZMod p) (Q : ZMod p) (p + 1) = 0 := by
    simpa only [OrdinaryLucas, Int.cast_one] using prime_ordinaryLucas_of_jacobi hp hp2 Q hJ
  simpa only [Int.cast_one] using ordinaryLucas_primePower_lift hp hp2 hE hdiv 1 Q hQ hm hr

theorem ordinaryLucas_primePower_lift_split {n p E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E) (hdiv : p ^ E ∣ n)
    (Q : ℤ) (hQ : Q.natAbs.Coprime p) (hmain : OrdinaryLucas n 1 (Q : ZMod n))
    (hJ : jacobiSym (1 - 4 * Q) p = 1) :
    lucasU (1 : ZMod (p ^ E)) (Q : ZMod (p ^ E)) (p - 1) = 0 := by
  have hm : lucasU ((1 : ℤ) : ZMod n) (Q : ZMod n) (n + 1) = 0 := by
    simpa only [OrdinaryLucas, Int.cast_one] using hmain
  have hr : lucasU ((1 : ℤ) : ZMod p) (Q : ZMod p) (p - 1) = 0 := by
    simpa only [Int.cast_one] using prime_lucas_split hp hp2 Q hQ hJ
  simpa only [Int.cast_one] using ordinaryLucas_primePower_lift hp hp2 hE hdiv 1 Q hQ hm hr

theorem ordinaryLucas_primePower_lift_either {n p E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E) (hdiv : p ^ E ∣ n)
    (Q : ℤ) (hQ : Q.natAbs.Coprime p) (hD : (1 - 4 * Q).natAbs.Coprime p)
    (hmain : OrdinaryLucas n 1 (Q : ZMod n)) :
    lucasU (1 : ZMod (p ^ E)) (Q : ZMod (p ^ E)) (p - 1) = 0 ∨
      lucasU (1 : ZMod (p ^ E)) (Q : ZMod (p ^ E)) (p + 1) = 0 := by
  have hDgcd : (1 - 4 * Q).gcd p = 1 := by
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hD
  rcases jacobiSym.eq_one_or_neg_one hDgcd with hplus | hminus
  · exact Or.inl (ordinaryLucas_primePower_lift_split hp hp2 hE hdiv Q hQ hmain hplus)
  · exact Or.inr (ordinaryLucas_primePower_lift_inert hp hp2 hE hdiv Q hQ hmain hminus)

theorem guarded_ordinaryLucas_primePower_lift_either {n p k E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E) (hdiv : p ^ E ∣ n)
    (hg : InputGuards n k) (hmain : OrdinaryLucas n 1 (selfridgeQ k : ZMod n)) :
    lucasU (1 : ZMod (p ^ E)) (selfridgeQ k : ZMod (p ^ E)) (p - 1) = 0 ∨
      lucasU (1 : ZMod (p ^ E)) (selfridgeQ k : ZMod (p ^ E)) (p + 1) = 0 := by
  have hpn : p ∣ n := (dvd_pow_self p hE.ne').trans hdiv
  have hQ : (selfridgeQ k).natAbs.Coprime p :=
    (show (selfridgeQ k).natAbs.Coprime n from hg.2.2.2.2).of_dvd_right hpn
  have hnz : n ≠ 0 := by have := hg.1; omega
  letI : NeZero n := ⟨hnz⟩
  have hDgcd : (selfridgeD k).gcd n = 1 := by
    by_contra hbad
    have hz := jacobiSym.eq_zero_iff_not_coprime.mpr hbad
    rw [hg.2.2.2.1.1.1] at hz
    norm_num at hz
  have hD : (1 - 4 * selfridgeQ k).natAbs.Coprime p := by
    rw [selfridge_discriminant]
    apply Nat.Coprime.of_dvd_right hpn
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hDgcd
  exact ordinaryLucas_primePower_lift_either hp hp2 hE hdiv (selfridgeQ k) hQ hD hmain

end BPSW
end

/- Adapted from BPSW.LucasRank in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW

open QuadraticAlgebra

theorem lucasOmega_isUnit {R : Type*} [CommRing R] (P Q : R) (hQ : IsUnit Q) :
    IsUnit (omega : QuadraticAlgebra R (-Q) P) := by
  apply QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
  simpa [QuadraticAlgebra.norm_def, omega] using hQ

noncomputable def lucasOmegaUnit {R : Type*} [CommRing R]
    (P Q : R) (hQ : IsUnit Q) : (QuadraticAlgebra R (-Q) P)ˣ :=
  (lucasOmega_isUnit P Q hQ).unit

noncomputable def lucasStarOmegaUnit {R : Type*} [CommRing R]
    (P Q : R) (hQ : IsUnit Q) : (QuadraticAlgebra R (-Q) P)ˣ :=
  (lucasOmega_isUnit P Q hQ).star.unit

@[simp] theorem coe_lucasOmegaUnit {R : Type*} [CommRing R]
    (P Q : R) (hQ : IsUnit Q) :
    (lucasOmegaUnit P Q hQ : QuadraticAlgebra R (-Q) P) = omega :=
  (lucasOmega_isUnit P Q hQ).unit_spec

@[simp] theorem coe_lucasStarOmegaUnit {R : Type*} [CommRing R]
    (P Q : R) (hQ : IsUnit Q) :
    (lucasStarOmegaUnit P Q hQ : QuadraticAlgebra R (-Q) P) = star omega :=
  (lucasOmega_isUnit P Q hQ).star.unit_spec

noncomputable def lucasRatio {R : Type*} [CommRing R]
    (P Q : R) (hQ : IsUnit Q) : (QuadraticAlgebra R (-Q) P)ˣ :=
  lucasOmegaUnit P Q hQ / lucasStarOmegaUnit P Q hQ

noncomputable def lucasRank {R : Type*} [CommRing R]
    (P Q : R) (hQ : IsUnit Q) : ℕ := orderOf (lucasRatio P Q hQ)

theorem lucasU_eq_zero_iff_ratio_pow_eq_one {R : Type*} [CommRing R]
    (P Q : R) (h2 : IsUnit (2 : R)) (hQ : IsUnit Q) (m : ℕ) :
    lucasU P Q m = 0 ↔ lucasRatio P Q hQ ^ m = 1 := by
  rw [lucasRatio, div_pow, div_eq_one]
  constructor
  · intro hm
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, coe_lucasOmegaUnit, coe_lucasStarOmegaUnit]
    rw [← star_pow]
    apply quad_eq_star_of_im_zero
    rw [← lucasU_eq_im_omega_pow]
    exact hm
  · intro hm
    have hv := congrArg (fun u : (QuadraticAlgebra R (-Q) P)ˣ =>
      (u : QuadraticAlgebra R (-Q) P)) hm
    simp only [Units.val_pow_eq_pow_val, coe_lucasOmegaUnit,
      coe_lucasStarOmegaUnit] at hv
    rw [← star_pow] at hv
    rw [lucasU_eq_im_omega_pow]
    exact quad_im_zero_of_eq_star h2 _ hv

theorem lucasU_eq_zero_iff_rank_dvd {R : Type*} [CommRing R]
    (P Q : R) (h2 : IsUnit (2 : R)) (hQ : IsUnit Q) (m : ℕ) :
    lucasU P Q m = 0 ↔ lucasRank P Q hQ ∣ m := by
  rw [lucasRank, orderOf_dvd_iff_pow_eq_one]
  exact lucasU_eq_zero_iff_ratio_pow_eq_one P Q h2 hQ m

theorem lucasU_rank_eq_zero {R : Type*} [CommRing R]
    (P Q : R) (h2 : IsUnit (2 : R)) (hQ : IsUnit Q) :
    lucasU P Q (lucasRank P Q hQ) = 0 :=
  (lucasU_eq_zero_iff_rank_dvd P Q h2 hQ _).mpr dvd_rfl

theorem lucasRank_pos {R : Type*} [CommRing R] [Finite R]
    (P Q : R) (hQ : IsUnit Q) : 0 < lucasRank P Q hQ := by
  let A := QuadraticAlgebra R (-Q) P
  letI : Finite A := Finite.of_injective
    (fun z : A => (z.re, z.im)) (by
      intro z w h
      ext
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h)
  letI : Finite Aˣ := Finite.of_injective (fun u : Aˣ => (u : A))
    (by intro u v h; exact Units.ext h)
  exact orderOf_pos (lucasRatio P Q hQ)

noncomputable def lucasRankMod (P Q : ℤ) (N : ℕ)
    (hQ : Q.natAbs.Coprime N) : ℕ :=
  lucasRank (P : ZMod N) (Q : ZMod N) (intCast_isUnit_of_coprime Q N hQ)

theorem lucasU_mod_eq_zero_iff_rank_dvd (P Q : ℤ) (N : ℕ)
    (h2 : Nat.Coprime 2 N) (hQ : Q.natAbs.Coprime N) (m : ℕ) :
    lucasU (P : ZMod N) (Q : ZMod N) m = 0 ↔ lucasRankMod P Q N hQ ∣ m :=
  lucasU_eq_zero_iff_rank_dvd (P : ZMod N) (Q : ZMod N)
    ((ZMod.isUnit_iff_coprime 2 N).mpr h2) (intCast_isUnit_of_coprime Q N hQ) m

theorem lucasU_rankMod_eq_zero (P Q : ℤ) (N : ℕ)
    (h2 : Nat.Coprime 2 N) (hQ : Q.natAbs.Coprime N) :
    lucasU (P : ZMod N) (Q : ZMod N) (lucasRankMod P Q N hQ) = 0 :=
  (lucasU_mod_eq_zero_iff_rank_dvd P Q N h2 hQ _).mpr dvd_rfl

theorem lucasRankMod_pos (P Q : ℤ) (N : ℕ) (hN : N ≠ 0)
    (hQ : Q.natAbs.Coprime N) : 0 < lucasRankMod P Q N hQ := by
  letI : NeZero N := ⟨hN⟩
  exact lucasRank_pos _ _ _

theorem lucasRankMod_dvd_of_dvd_modulus (P Q : ℤ) {N M : ℕ}
    (hNM : N ∣ M) (h2 : Nat.Coprime 2 M) (hQ : Q.natAbs.Coprime M) :
    lucasRankMod P Q N (hQ.of_dvd_right hNM) ∣ lucasRankMod P Q M hQ := by
  have hz := lucasU_rankMod_eq_zero P Q M h2 hQ
  have hd := congrArg (ZMod.castHom hNM (ZMod N)) hz
  simp only [map_lucasU, map_intCast, map_zero] at hd
  exact (lucasU_mod_eq_zero_iff_rank_dvd P Q N (h2.of_dvd_right hNM)
    (hQ.of_dvd_right hNM) _).mp hd

theorem lucasRankMod_primePower_eq_of_zero {p m E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (P Q : ℤ)
    (hQ : Q.natAbs.Coprime p) (hm : m.Coprime p) (hE : 0 < E)
    (hmain : lucasU (P : ZMod (p ^ E)) (Q : ZMod (p ^ E)) m = 0) :
    lucasRankMod P Q (p ^ E) (hQ.pow_right E) = lucasRankMod P Q p hQ := by
  have h2 : Nat.Coprime 2 p := Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2)
  apply Nat.dvd_antisymm
  · apply (lucasU_mod_eq_zero_iff_rank_dvd P Q (p ^ E)
      (h2.pow_right E) (hQ.pow_right E) _).mp
    exact lucas_primePower_lift_of_residual_zero hp hp2 P Q hQ hm hE hmain
      (lucasU_rankMod_eq_zero P Q p h2 hQ)
  · exact lucasRankMod_dvd_of_dvd_modulus P Q (dvd_pow_self p hE.ne')
      (h2.pow_right E) (hQ.pow_right E)

theorem ordinaryLucas_rank_primePower_eq {n p E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E) (hdiv : p ^ E ∣ n)
    (P Q : ℤ) (hQ : Q.natAbs.Coprime p)
    (hmain : lucasU (P : ZMod n) (Q : ZMod n) (n + 1) = 0) :
    lucasRankMod P Q (p ^ E) (hQ.pow_right E) = lucasRankMod P Q p hQ := by
  have hpn : p ∣ n := (dvd_pow_self p hE.ne').trans hdiv
  have hm : (n + 1).Coprime p := by
    apply Nat.Coprime.of_dvd_right hpn
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left n)
  have hlocal := congrArg (ZMod.castHom hdiv (ZMod (p ^ E))) hmain
  simp only [map_lucasU, map_intCast, map_zero] at hlocal
  exact lucasRankMod_primePower_eq_of_zero hp hp2 P Q hQ hm hE hlocal

end BPSW
end

/- Adapted from ProofBranch.FermatLifting in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.ProofBranch

theorem fermat_primePower_lift {n b p E : ℕ}
    (hn : 1 < n) (hp : p.Prime) (hE : 0 < E) (hdiv : p ^ E ∣ n)
    (hF : (b : ZMod n) ^ (n - 1) = 1) :
    (b : ZMod (p ^ E)) ^ (p - 1) = 1 := by
  have hlocal : (b : ZMod (p ^ E)) ^ (n - 1) = 1 := by
    have h := congrArg (ZMod.castHom hdiv (ZMod (p ^ E))) hF
    simpa only [map_pow, map_natCast, map_one] using h
  have hunit : IsUnit (b : ZMod (p ^ E)) := by
    apply (isUnit_pow_iff (show n - 1 ≠ 0 by omega)).mp
    rw [hlocal]
    exact isUnit_one
  obtain ⟨u, hu⟩ := hunit
  have hunitF : u ^ (n - 1) = 1 := by
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, Units.val_one, hu] using hlocal
  have horder : orderOf u ∣ n - 1 := orderOf_dvd_of_pow_eq_one hunitF
  have hEuler : orderOf u ∣ p ^ (E - 1) * (p - 1) := by
    have h := orderOf_dvd_of_pow_eq_one (ZMod.pow_totient u)
    simpa only [Nat.totient_prime_pow hp hE] using h
  have hpn : p ∣ n := (dvd_pow_self p hE.ne').trans hdiv
  have hcoprime : (n - 1).Coprime p := by
    apply Nat.Coprime.of_dvd_right hpn
    exact (Nat.coprime_self_sub_left (show 1 ≤ n by omega)).mpr (Nat.coprime_one_left n)
  have horderp : (orderOf u).Coprime p := hcoprime.of_dvd_left horder
  have hsmall : orderOf u ∣ p - 1 :=
    ((horderp.pow_right (E - 1)).dvd_mul_left).mp hEuler
  have hsmallpow : u ^ (p - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hsmall
  have h := congrArg (fun a : (ZMod (p ^ E))ˣ => (a : ZMod (p ^ E))) hsmallpow
  simpa only [Units.val_pow_eq_pow_val, Units.val_one, hu] using h

theorem fermat2_primePower_lift {n p E : ℕ}
    (hn : 1 < n) (hp : p.Prime) (hE : 0 < E) (hdiv : p ^ E ∣ n)
    (hF : Fermat2 n) :
    (2 : ZMod (p ^ E)) ^ (p - 1) = 1 :=
  fermat_primePower_lift hn hp hE hdiv hF

theorem fermat_primePower_iff {b p E : ℕ}
    (hp : p.Prime) (hE : 0 < E) :
    (b : ZMod (p ^ E)) ^ (p ^ E - 1) = 1 ↔
      (b : ZMod (p ^ E)) ^ (p - 1) = 1 := by
  constructor
  · intro hF
    exact fermat_primePower_lift (one_lt_pow₀ hp.one_lt hE.ne') hp hE dvd_rfl hF
  · intro hlocal
    obtain ⟨k, hk⟩ := Nat.sub_one_dvd_pow_sub_one p E
    rw [hk, pow_mul, hlocal, one_pow]

theorem fermat2_no_square_of_failed_lift {n p : ℕ}
    (hn : 1 < n) (hp : p.Prime)
    (hfailed : (2 : ZMod (p ^ 2)) ^ (p - 1) ≠ 1) (hF : Fermat2 n) :
    ¬ p ^ 2 ∣ n := by
  intro hdiv
  exact hfailed (fermat2_primePower_lift hn hp (by omega) hdiv hF)

theorem fermat2_not_dvd_nine {n : ℕ} (hn : 1 < n) (hF : Fermat2 n) : ¬ 9 ∣ n := by
  exact fermat2_no_square_of_failed_lift (p := 3) hn (by decide)
    (by decide : (2 : ZMod (3 ^ 2)) ^ (3 - 1) ≠ 1) hF

theorem fermat2_not_dvd_fortynine {n : ℕ} (hn : 1 < n) (hF : Fermat2 n) : ¬ 49 ∣ n := by
  exact fermat2_no_square_of_failed_lift (p := 7) hn (by decide)
    (by decide : (2 : ZMod (7 ^ 2)) ^ (7 - 1) ≠ 1) hF

end BPSW.ProofBranch
end

/- Adapted from BPSW.BaseOrderLifting in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW

theorem base_primePower_succ_lift {p m z e : ℕ} (hp : Nat.Prime p) (b : ℤ)
    (hb : b.natAbs.Coprime p) (hm : m.Coprime p) (he : 0 < e)
    (hmain : (b : ZMod (p ^ (e + 1))) ^ m = 1)
    (hres : (b : ZMod (p ^ e)) ^ z = 1) :
    (b : ZMod (p ^ (e + 1))) ^ z = 1 := by
  let R := ZMod (p ^ (e + 1))
  have huR : IsUnit (b : R) := intCast_isUnit_of_coprime b (p ^ (e + 1))
    (hb.pow_right (e + 1))
  obtain ⟨u, hu⟩ := huR
  have hum : u ^ m = 1 := by
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, Units.val_one, hu] using hmain
  have hzInt : ((p ^ e : ℕ) : ℤ) ∣ b ^ z - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ e)).mp
    push_cast
    exact sub_eq_zero.mpr hres
  obtain ⟨c, hc⟩ := hzInt
  have hdiff : (b : R) ^ z - 1 = (p : R) ^ e * (c : R) := by
    have hh := congrArg (Int.castRingHom R) hc
    simpa only [map_sub, map_pow, map_one, map_mul, map_natCast,
      Int.coe_castRingHom, Nat.cast_pow] using hh
  have hpR : (p : R) ^ (e + 1) = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr dvd_rfl
  have hp2e : ((p : R) ^ e) ^ 2 = 0 := by
    rw [← pow_mul]
    exact pow_eq_zero_of_le (by omega : e + 1 ≤ e * 2) hpR
  have hsq : ((b : R) ^ z - 1) ^ 2 = 0 := by
    rw [hdiff, mul_pow, hp2e, zero_mul]
  have hann : (p : R) * ((b : R) ^ z - 1) = 0 := by
    rw [hdiff, ← mul_assoc, ← pow_succ', hpR, zero_mul]
  have hlift : (b : R) ^ (p * z) = 1 := by
    have hh := pow_eq_of_square_zero_sub ((b : R) ^ z) 1 p hp.pos hsq hann
    simpa only [one_pow, ← pow_mul, Nat.mul_comm z p] using hh
  have huplift : u ^ (p * z) = (1 : Rˣ) ^ (p * z) := by
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, Units.val_one, one_pow, hu] using hlift
  have hum' : u ^ m = (1 : Rˣ) ^ m := by simpa only [one_pow] using hum
  have hfinal := units_pow_eq_of_coprime u 1 m p z hm hum' huplift
  have hh := congrArg (fun a : Rˣ => (a : R)) hfinal
  simpa only [Units.val_pow_eq_pow_val, Units.val_one, one_pow, hu] using hh

theorem base_primePower_lift_of_residual_one {p m z E : ℕ}
    (hp : Nat.Prime p) (b : ℤ) (hb : b.natAbs.Coprime p)
    (hm : m.Coprime p) (hE : 0 < E)
    (hmain : (b : ZMod (p ^ E)) ^ m = 1)
    (hres : (b : ZMod p) ^ z = 1) :
    (b : ZMod (p ^ E)) ^ z = 1 := by
  have aux : ∀ t : ℕ, 0 < t → (b : ZMod (p ^ t)) ^ m = 1 →
      (b : ZMod (p ^ t)) ^ z = 1 := by
    intro t
    induction t with
    | zero => intro ht; omega
    | succ t ih =>
        intro _ht htop
        cases t with
        | zero =>
            have hdiv : p ^ (0 + 1) ∣ p := by simp
            have hbase := congrArg (ZMod.castHom hdiv (ZMod (p ^ (0 + 1)))) hres
            simpa only [map_pow, map_intCast, map_one] using hbase
        | succ e =>
            have hdiv : p ^ (e + 1) ∣ p ^ (e + 1 + 1) := pow_dvd_pow p (by omega)
            have hdown := congrArg (ZMod.castHom hdiv (ZMod (p ^ (e + 1)))) htop
            simp only [map_pow, map_intCast, map_one] at hdown
            exact base_primePower_succ_lift hp b hb hm (by omega) htop
              (ih (by omega) hdown)
  exact aux E hE hmain

theorem baseOrder_dvd_of_dvd_modulus (b : ℤ) {N M : ℕ} (hNM : N ∣ M) :
    orderOf (b : ZMod N) ∣ orderOf (b : ZMod M) := by
  have hd := orderOf_map_dvd (ZMod.castHom hNM (ZMod N)).toMonoidHom
    (b : ZMod M)
  change orderOf ((ZMod.castHom hNM (ZMod N)) (b : ZMod M)) ∣ _ at hd
  simpa only [map_intCast] using hd

theorem baseOrder_primePower_eq_of_one {p m E : ℕ} (hp : Nat.Prime p)
    (b : ℤ) (hb : b.natAbs.Coprime p) (hm : m.Coprime p) (hE : 0 < E)
    (hmain : (b : ZMod (p ^ E)) ^ m = 1) :
    orderOf (b : ZMod (p ^ E)) = orderOf (b : ZMod p) := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    exact base_primePower_lift_of_residual_one hp b hb hm hE hmain
      (pow_orderOf_eq_one _)
  · exact baseOrder_dvd_of_dvd_modulus b (dvd_pow_self p hE.ne')

theorem baseOrder_primePower_eq_of_fermat_lift {p E : ℕ} (hp : Nat.Prime p)
    (b : ℤ) (hb : b.natAbs.Coprime p) (hE : 0 < E)
    (hlift : (b : ZMod (p ^ E)) ^ (p - 1) = 1) :
    orderOf (b : ZMod (p ^ E)) = orderOf (b : ZMod p) := by
  apply baseOrder_primePower_eq_of_one hp b hb _ hE hlift
  exact (Nat.coprime_self_sub_left hp.one_le).mpr (Nat.coprime_one_left p)

theorem base_pow_eq_one_of_local_conditions {p E m : ℕ} (hp : Nat.Prime p)
    (b : ℤ) (hb : b.natAbs.Coprime p) (hE : 0 < E)
    (horder : orderOf (b : ZMod p) ∣ m)
    (hlift : (b : ZMod (p ^ E)) ^ (p - 1) = 1) :
    (b : ZMod (p ^ E)) ^ m = 1 := by
  apply orderOf_dvd_iff_pow_eq_one.mp
  rw [baseOrder_primePower_eq_of_fermat_lift hp b hb hE hlift]
  exact horder

end BPSW
end

/- Adapted from BPSW.CompositeSelector in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW

theorem composite_has_odd_proper_divisor_ge_five {n : ℕ}
    (hn : 3 ≤ n) (hodd : Odd n) (hneq : n ≠ 9) (hcomp : ¬ n.Prime) :
    ∃ m : ℕ, 5 ≤ m ∧ Odd m ∧ m ∣ n ∧ m < n := by
  obtain ⟨m, hmd, hm2, hmn⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hcomp
  obtain ⟨c, hmc⟩ := hmd
  have hoddmc : Odd (m * c) := by simpa only [← hmc] using hodd
  have hmOdd := (Nat.odd_mul.mp hoddmc).1
  have hcOdd := (Nat.odd_mul.mp hoddmc).2
  by_cases hm5 : 5 ≤ m
  · exact ⟨m, hm5, hmOdd, ⟨c, hmc⟩, hmn⟩
  · have hmrem := Nat.odd_iff.mp hmOdd
    have hm3 : m = 3 := by omega
    subst m
    have hcrem := Nat.odd_iff.mp hcOdd
    have hc5 : 5 ≤ c := by omega
    refine ⟨c, hc5, hcOdd, ?_, ?_⟩
    · rw [hmc]
      exact dvd_mul_left c 3
    · omega

theorem composite_selector_has_stop {n : ℕ}
    (hn : 3 ≤ n) (hodd : Odd n) (hneq : n ≠ 9) (hcomp : ¬ n.Prime) :
    ∃ j : ℕ, j < n ∧ ¬ NoProperFactorAt n j := by
  obtain ⟨m, hm5, hmOdd, hmd, hmn⟩ :=
    composite_has_odd_proper_divisor_ge_five hn hodd hneq hcomp
  let j := (m - 5) / 2
  have hmrem := Nat.odd_iff.mp hmOdd
  have hmag : 2 * j + 5 = m := by dsimp [j]; omega
  have hjn : j < n := by omega
  have hg : (selfridgeD j).natAbs.gcd n = m := by
    rw [selfridgeD_natAbs, hmag, Nat.gcd_eq_left hmd]
  refine ⟨j, hjn, ?_⟩
  intro hno
  apply hno
  rw [hg]
  exact ⟨by omega, hmn⟩

end BPSW
end

/- Adapted from BPSW.SelectorTermination in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW

def StopAt (n j : ℕ) : Prop :=
  ¬ NoProperFactorAt n j ∨ jacobiSym (selfridgeD j) n = -1

instance (n j : ℕ) : Decidable (StopAt n j) := by
  unfold StopAt NoProperFactorAt
  infer_instance

theorem exists_stop_lt_two_mul {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (hneq : n ≠ 9) : ∃ j : ℕ, j < 2 * n ∧ StopAt n j := by
  by_cases hp : n.Prime
  · obtain ⟨j, hj, hJ⟩ := prime_exists_selfridge_nonresidue_lt hp (by omega)
    exact ⟨j, hj, Or.inr hJ⟩
  · obtain ⟨j, hj, hg⟩ := composite_selector_has_stop hn hodd hneq hp
    exact ⟨j, by omega, Or.inl hg⟩

def boundedFirstStop (n : ℕ) : Option ℕ :=
  (List.range (2 * n)).find? (fun j => decide (StopAt n j))

theorem boundedFirstStop_ne_none {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (hneq : n ≠ 9) : boundedFirstStop n ≠ none := by
  obtain ⟨j, hj, hs⟩ := exists_stop_lt_two_mul hn hodd hneq
  intro hempty
  have hnone := List.find?_eq_none.mp hempty
  have hnot := hnone j (List.mem_range.mpr hj)
  exact hnot (by simpa using hs)

theorem boundedFirstStop_eq_some_iff {n k : ℕ} :
    boundedFirstStop n = some k ↔
      StopAt n k ∧ k < 2 * n ∧ ∀ j < k, ¬ StopAt n j := by
  unfold boundedFirstStop
  rw [List.find?_eq_some_iff_getElem]
  simp

theorem selected_of_boundedFirstStop {n k : ℕ}
    (hfind : boundedFirstStop n = some k) (hguard : NoProperFactorAt n k) :
    Selected n k := by
  obtain ⟨hstop, _hbound, hbefore⟩ := boundedFirstStop_eq_some_iff.mp hfind
  have hjac : jacobiSym (selfridgeD k) n = -1 := hstop.resolve_left (not_not.mpr hguard)
  refine ⟨⟨hjac, ?_⟩, ?_⟩
  · intro j hj hJ
    exact hbefore j hj (Or.inr hJ)
  · intro j hj
    rcases lt_or_eq_of_le hj with hjlt | rfl
    · by_contra hg
      exact hbefore j hjlt (Or.inl hg)
    · exact hguard

theorem boundedFirstStop_of_selected {n k : ℕ} (h : Selected n k) (hlt : k < 2 * n) :
    boundedFirstStop n = some k := by
  apply boundedFirstStop_eq_some_iff.mpr
  refine ⟨Or.inr h.1.1, hlt, ?_⟩
  intro j hj hstop
  rcases hstop with hg | hJ
  · exact hg (h.2 j (Nat.le_of_lt hj))
  · exact h.1.2 j hj hJ

theorem selected_index_lt_two_mul {n k : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (hneq : n ≠ 9) (h : Selected n k) : k < 2 * n := by
  obtain ⟨j, hj, hs⟩ := exists_stop_lt_two_mul hn hodd hneq
  have hkj : k ≤ j := by
    by_contra hnot
    have hjk : j < k := by omega
    rcases hs with hg | hJ
    · exact hg (h.2 j (Nat.le_of_lt hjk))
    · exact h.1.2 j hjk hJ
  omega

theorem selected_iff_boundedFirstStop {n k : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (hneq : n ≠ 9) : Selected n k ↔
      boundedFirstStop n = some k ∧ NoProperFactorAt n k := by
  constructor
  · intro h
    exact ⟨boundedFirstStop_of_selected h (selected_index_lt_two_mul hn hodd hneq h),
      h.2 k (le_refl k)⟩
  · rintro ⟨hfind, hguard⟩
    exact selected_of_boundedFirstStop hfind hguard

end BPSW
end

