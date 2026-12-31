import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis

-- SPDX-License-Identifier: Apache-2.0

section MergedPart0

/-!
# Stage 1 (Algebraic Moduli Map): `X_0(13) ×_{X(1)} X_0(13) → X_s^+(13) = Q_f`

Purely algebraic bridge from rational symmetric coordinates `(s, p) = (t₁ + t₂, t₁ t₂)`
satisfying `j₁₃(t₁) = j₁₃(t₂)` (`t₁ ≠ t₂`) to a rational point on the smooth plane quartic
`Q_f(ℚ)`, and from `Q_f(ℚ) = {P₀, ..., P₆}` to `j ∈ ℤ`.
-/

namespace BdmtvSplitCartan13.Stage1

/-- Numerator of the `X_0(13)` Hauptmodul `j₁₃(t) = j13Num t / t`. -/
def j13Num {R : Type*} [CommRing R] (t : R) : R :=
  (t ^ 2 + 5 * t + 13) * (t ^ 4 + 7 * t ^ 3 + 20 * t ^ 2 + 19 * t + 1) ^ 3

/-- Even and odd parts of `R(s, h)` expressed in `(s, p)` where `p = 13 * h^2`. -/
def rEven {R : Type*} [CommRing R] (s p : R) : R :=
  -p^3*s - 3*p^3 + 2*p^2*s^3 + 15*p^2*s^2 + 38*p^2*s + 22*p^2 - p*s^5 - 13*p*s^4 - 74*p*s^3 - 222*p*s^2 - 346*p*s - 204*p - 1

def rOdd {R : Type*} [CommRing R] (s p : R) : R :=
  p^3 - 4*p^2*s^2 - 39*p^2*s - 104*p^2 + p*s^4 + 26*p*s^3 + 182*p*s^2 + 546*p*s + 650*p + s^6 + 13*s^5 + 78*s^4 + 260*s^3 + 494*s^2 + 468*s + 143

/-- Degree-7 affine model `R(s, h) = 0` of `X_s^+(13)`. -/
def rCurve {R : Type*} [CommRing R] (s h : R) : R :=
  2197*h^7 - 2197*h^6*s - 6591*h^6 - 676*h^5*s^2 - 6591*h^5*s - 17576*h^5 + 338*h^4*s^3 + 2535*h^4*s^2 + 6422*h^4*s + 3718*h^4 + 13*h^3*s^4 + 338*h^3*s^3 + 2366*h^3*s^2 + 7098*h^3*s + 8450*h^3 - 13*h^2*s^5 - 169*h^2*s^4 - 962*h^2*s^3 - 2886*h^2*s^2 - 4498*h^2*s - 2652*h^2 + h*s^6 + 13*h*s^5 + 78*h*s^4 + 260*h*s^3 + 494*h*s^2 + 468*h*s + 143*h - 1

/-- Degree-4 birational map `(s, h) ↦ (xMap s h : yMap s h : zMap s h)` from `R(s, h) = 0` to `Q_f`. -/
def xMap {R : Type*} [CommRing R] (s h : R) : R :=
  -845*h^4 + 169*h^3*s - 169*h^3 + 39*h^2*s^2 + 286*h^2*s + 585*h^2 - 13*h*s^3 - 91*h*s^2 - 260*h*s - 208*h + s^4 + 9*s^3 + 35*s^2 + 63*s + 43

def yMap {R : Type*} [CommRing R] (s h : R) : R :=
  -507*h^4 - 676*h^3 + 13*h^2*s^2 + 91*h^2*s - 39*h^2 + s^3 + 7*s^2 + 18*s + 16

def zMap {R : Type*} [CommRing R] (s h : R) : R :=
  -507*h^4 + 169*h^3*s - 13*h^2*s^2 + 13*h^2*s + 39*h^2 + 13*h + s^2 + 4*s + 5

/-- Degree-3 inverse map `(X : Y : Z) ↦ (aS / bDen, aH / bDen)` from `Q_f` to `(s, h)`. -/
def bDen {R : Type*} [CommRing R] (x y z : R) : R :=
  x * y ^ 2 + x * y * z - x * z ^ 2 - y ^ 3 - 4 * y ^ 2 * z + 5 * y * z ^ 2 - z ^ 3

def aH {R : Type*} [CommRing R] (x y z : R) : R :=
  -x ^ 2 * z + x * y ^ 2 + x * z ^ 2 - y ^ 3 + 2 * y ^ 2 * z - 4 * y * z ^ 2 + 2 * z ^ 3

def aS {R : Type*} [CommRing R] (x y z : R) : R :=
  x ^ 2 * y - 4 * x ^ 2 * z + 2 * x * y ^ 2 - 10 * x * y * z + 8 * x * z ^ 2 - 3 * y ^ 3 + 24 * y ^ 2 * z - 18 * y * z ^ 2

/-! ## Helper lemmas: no rational roots via projective `ZMod q` check -/

private lemma exists_coprime_rat (r : ℚ) :
    ∃ (a b : ℤ), b ≠ 0 ∧ IsCoprime a b ∧ r = (a : ℚ) / (b : ℚ) := by
  refine ⟨r.num, r.den, by exact_mod_cast r.den_nz, ?_, r.num_div_den.symm⟩
  exact Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd, Nat.Coprime] using r.reduced)

private lemma coprime_zmod_ne_zero {q : ℕ} [Fact q.Prime] {a b : ℤ} (hcop : IsCoprime a b) :
    (a : ZMod q) ≠ 0 ∨ (b : ZMod q) ≠ 0 := by
  by_contra h2
  have ha : (a : ZMod q) = 0 := by tauto
  have hb : (b : ZMod q) = 0 := by tauto
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at ha hb
  rcases hcop with ⟨u, v, huv⟩
  have hd : (q : ℤ) ∣ 1 :=
    huv ▸ dvd_add (dvd_mul_of_dvd_right ha u) (dvd_mul_of_dvd_right hb v)
  have hq1 : (q : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hd
  have hqp : 2 ≤ q := (Fact.out : q.Prime).two_le
  omega

private lemma poly2_ne_zero_rat {q : ℕ} [Fact q.Prime] (c2 c1 c0 : ℤ)
    (h : ∀ a b : ZMod q, (a ≠ 0 ∨ b ≠ 0) →
      (c2 : ZMod q) * a ^ 2 + (c1 : ZMod q) * a * b + (c0 : ZMod q) * b ^ 2 ≠ 0)
    (r : ℚ) : (c2 : ℚ) * r ^ 2 + (c1 : ℚ) * r + (c0 : ℚ) ≠ 0 := by
  rcases exists_coprime_rat r with ⟨a, b, hb, hcop, rfl⟩
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  intro h0
  have hZ : c2 * a ^ 2 + c1 * a * b + c0 * b ^ 2 = 0 := by
    have h1 : ((c2 * a ^ 2 + c1 * a * b + c0 * b ^ 2 : ℤ) : ℚ) = 0 := by
      push_cast; field_simp [hbQ] at h0; linear_combination h0
    exact_mod_cast h1
  have hmod : ((c2 * a ^ 2 + c1 * a * b + c0 * b ^ 2 : ℤ) : ZMod q) = 0 := by simp [hZ]
  push_cast at hmod
  exact h (a : ZMod q) (b : ZMod q) (coprime_zmod_ne_zero hcop) hmod

private lemma poly3_ne_zero_rat {q : ℕ} [Fact q.Prime] (c3 c2 c1 c0 : ℤ)
    (h : ∀ a b : ZMod q, (a ≠ 0 ∨ b ≠ 0) →
      (c3 : ZMod q) * a ^ 3 + (c2 : ZMod q) * a ^ 2 * b + (c1 : ZMod q) * a * b ^ 2 +
      (c0 : ZMod q) * b ^ 3 ≠ 0)
    (r : ℚ) : (c3 : ℚ) * r ^ 3 + (c2 : ℚ) * r ^ 2 + (c1 : ℚ) * r + (c0 : ℚ) ≠ 0 := by
  rcases exists_coprime_rat r with ⟨a, b, hb, hcop, rfl⟩
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  intro h0
  have hZ : c3 * a ^ 3 + c2 * a ^ 2 * b + c1 * a * b ^ 2 + c0 * b ^ 3 = 0 := by
    have h1 : ((c3 * a ^ 3 + c2 * a ^ 2 * b + c1 * a * b ^ 2 + c0 * b ^ 3 : ℤ) : ℚ) = 0 := by
      push_cast; field_simp [hbQ] at h0; linear_combination h0
    exact_mod_cast h1
  have hmod : ((c3 * a ^ 3 + c2 * a ^ 2 * b + c1 * a * b ^ 2 + c0 * b ^ 3 : ℤ) : ZMod q) = 0 := by
    simp [hZ]
  push_cast at hmod
  exact h (a : ZMod q) (b : ZMod q) (coprime_zmod_ne_zero hcop) hmod

private lemma poly4_ne_zero_rat {q : ℕ} [Fact q.Prime] (c4 c3 c2 c1 c0 : ℤ)
    (h : ∀ a b : ZMod q, (a ≠ 0 ∨ b ≠ 0) →
      (c4 : ZMod q) * a ^ 4 + (c3 : ZMod q) * a ^ 3 * b + (c2 : ZMod q) * a ^ 2 * b ^ 2 +
      (c1 : ZMod q) * a * b ^ 3 + (c0 : ZMod q) * b ^ 4 ≠ 0)
    (r : ℚ) :
    (c4 : ℚ) * r ^ 4 + (c3 : ℚ) * r ^ 3 + (c2 : ℚ) * r ^ 2 + (c1 : ℚ) * r + (c0 : ℚ) ≠ 0 := by
  rcases exists_coprime_rat r with ⟨a, b, hb, hcop, rfl⟩
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  intro h0
  have hZ : c4 * a ^ 4 + c3 * a ^ 3 * b + c2 * a ^ 2 * b ^ 2 + c1 * a * b ^ 3 + c0 * b ^ 4 = 0 := by
    have h1 : ((c4 * a ^ 4 + c3 * a ^ 3 * b + c2 * a ^ 2 * b ^ 2 +
        c1 * a * b ^ 3 + c0 * b ^ 4 : ℤ) : ℚ) = 0 := by
      push_cast; field_simp [hbQ] at h0; linear_combination h0
    exact_mod_cast h1
  have hmod : ((c4 * a ^ 4 + c3 * a ^ 3 * b + c2 * a ^ 2 * b ^ 2 +
      c1 * a * b ^ 3 + c0 * b ^ 4 : ℤ) : ZMod q) = 0 := by simp [hZ]
  push_cast at hmod
  exact h (a : ZMod q) (b : ZMod q) (coprime_zmod_ne_zero hcop) hmod

private lemma poly6_ne_zero_rat {q : ℕ} [Fact q.Prime] (c6 c5 c4 c3 c2 c1 c0 : ℤ)
    (h : ∀ a b : ZMod q, (a ≠ 0 ∨ b ≠ 0) →
      (c6 : ZMod q) * a ^ 6 + (c5 : ZMod q) * a ^ 5 * b + (c4 : ZMod q) * a ^ 4 * b ^ 2 +
      (c3 : ZMod q) * a ^ 3 * b ^ 3 + (c2 : ZMod q) * a ^ 2 * b ^ 4 +
      (c1 : ZMod q) * a * b ^ 5 + (c0 : ZMod q) * b ^ 6 ≠ 0)
    (r : ℚ) :
    (c6 : ℚ) * r ^ 6 + (c5 : ℚ) * r ^ 5 + (c4 : ℚ) * r ^ 4 + (c3 : ℚ) * r ^ 3 +
    (c2 : ℚ) * r ^ 2 + (c1 : ℚ) * r + (c0 : ℚ) ≠ 0 := by
  rcases exists_coprime_rat r with ⟨a, b, hb, hcop, rfl⟩
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  intro h0
  have hZ : c6 * a ^ 6 + c5 * a ^ 5 * b + c4 * a ^ 4 * b ^ 2 + c3 * a ^ 3 * b ^ 3 +
      c2 * a ^ 2 * b ^ 4 + c1 * a * b ^ 5 + c0 * b ^ 6 = 0 := by
    have h1 : ((c6 * a ^ 6 + c5 * a ^ 5 * b + c4 * a ^ 4 * b ^ 2 + c3 * a ^ 3 * b ^ 3 +
      c2 * a ^ 2 * b ^ 4 + c1 * a * b ^ 5 + c0 * b ^ 6 : ℤ) : ℚ) = 0 := by
      push_cast; field_simp [hbQ] at h0; linear_combination h0
    exact_mod_cast h1
  have hmod : ((c6 * a ^ 6 + c5 * a ^ 5 * b + c4 * a ^ 4 * b ^ 2 + c3 * a ^ 3 * b ^ 3 +
      c2 * a ^ 2 * b ^ 4 + c1 * a * b ^ 5 + c0 * b ^ 6 : ℤ) : ZMod q) = 0 := by simp [hZ]
  push_cast at hmod
  exact h (a : ZMod q) (b : ZMod q) (coprime_zmod_ne_zero hcop) hmod

/-! ## Specific irrational factors (each proved nonvanishing over `ℚ` by `decide` mod 2, 3, 5, or 11) -/

private lemma f2a_ne_zero (h : ℚ) : 13 * h ^ 2 + 13 * h + 1 ≠ 0 := by
  have hdec : ∀ a b : ZMod 2, (a ≠ 0 ∨ b ≠ 0) →
      (13 : ZMod 2) * a ^ 2 + (13 : ZMod 2) * a * b + (1 : ZMod 2) * b ^ 2 ≠ 0 := by decide
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  simpa using poly2_ne_zero_rat (q := 2) 13 13 1 hdec h

private lemma f2b_ne_zero (h : ℚ) : 39 * h ^ 2 + 13 * h + 2 ≠ 0 := by
  have hdec : ∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      (39 : ZMod 5) * a ^ 2 + (13 : ZMod 5) * a * b + (2 : ZMod 5) * b ^ 2 ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  simpa using poly2_ne_zero_rat (q := 5) 39 13 2 hdec h

private lemma f2c_ne_zero (h : ℚ) : 91 * h ^ 2 + 52 * h + 1 ≠ 0 := by
  have hdec : ∀ a b : ZMod 11, (a ≠ 0 ∨ b ≠ 0) →
      (91 : ZMod 11) * a ^ 2 + (52 : ZMod 11) * a * b + (1 : ZMod 11) * b ^ 2 ≠ 0 := by decide
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  simpa using poly2_ne_zero_rat (q := 11) 91 52 1 hdec h

private lemma f4_ne_zero (h : ℚ) :
    169 * h ^ 4 + 169 * h ^ 3 + 26 * h ^ 2 - 13 * h + 1 ≠ 0 := by
  have hdec : ∀ a b : ZMod 3, (a ≠ 0 ∨ b ≠ 0) →
      (169 : ZMod 3) * a ^ 4 + (169 : ZMod 3) * a ^ 3 * b + (26 : ZMod 3) * a ^ 2 * b ^ 2 +
      ((-13 : ℤ) : ZMod 3) * a * b ^ 3 + (1 : ZMod 3) * b ^ 4 ≠ 0 := by decide
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h0 := poly4_ne_zero_rat (q := 3) 169 169 26 (-13) 1 hdec h
  convert h0 using 1; norm_num; ring

private lemma f6_ne_zero (h : ℚ) :
    2197 * h ^ 6 + 4394 * h ^ 5 + 3718 * h ^ 4 + 1352 * h ^ 3 + 182 * h ^ 2 + 1 ≠ 0 := by
  have hdec : ∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      (2197 : ZMod 5) * a ^ 6 + (4394 : ZMod 5) * a ^ 5 * b + (3718 : ZMod 5) * a ^ 4 * b ^ 2 +
      (1352 : ZMod 5) * a ^ 3 * b ^ 3 + (182 : ZMod 5) * a ^ 2 * b ^ 4 +
      (0 : ZMod 5) * a * b ^ 5 + (1 : ZMod 5) * b ^ 6 ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h0 := poly6_ne_zero_rat (q := 5) 2197 4394 3718 1352 182 0 1 hdec h
  convert h0 using 1; norm_num

private lemma g2_ne_zero (s : ℚ) : s ^ 2 + 7 * s + 9 ≠ 0 := by
  have hdec : ∀ a b : ZMod 2, (a ≠ 0 ∨ b ≠ 0) →
      (1 : ZMod 2) * a ^ 2 + (7 : ZMod 2) * a * b + (9 : ZMod 2) * b ^ 2 ≠ 0 := by decide
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h0 := poly2_ne_zero_rat (q := 2) 1 7 9 hdec s
  convert h0 using 1; norm_num

private lemma g3_ne_zero (s : ℚ) : s ^ 3 + 10 * s ^ 2 + 29 * s + 12 ≠ 0 := by
  have hdec : ∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      (1 : ZMod 5) * a ^ 3 + (10 : ZMod 5) * a ^ 2 * b + (29 : ZMod 5) * a * b ^ 2 +
      (12 : ZMod 5) * b ^ 3 ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h0 := poly3_ne_zero_rat (q := 5) 1 10 29 12 hdec s
  convert h0 using 1; norm_num

private lemma g4_ne_zero (s : ℚ) : s ^ 4 + 14 * s ^ 3 + 80 * s ^ 2 + 217 * s + 250 ≠ 0 := by
  have hdec : ∀ a b : ZMod 3, (a ≠ 0 ∨ b ≠ 0) →
      (1 : ZMod 3) * a ^ 4 + (14 : ZMod 3) * a ^ 3 * b + (80 : ZMod 3) * a ^ 2 * b ^ 2 +
      (217 : ZMod 3) * a * b ^ 3 + (250 : ZMod 3) * b ^ 4 ≠ 0 := by decide
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h0 := poly4_ne_zero_rat (q := 3) 1 14 80 217 250 hdec s
  convert h0 using 1; norm_num

private lemma g6_ne_zero (s : ℚ) :
    s ^ 6 + 20 * s ^ 5 + 171 * s ^ 4 + 812 * s ^ 3 + 2277 * s ^ 2 + 3582 * s + 2484 ≠ 0 := by
  have hdec : ∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      (1 : ZMod 5) * a ^ 6 + (20 : ZMod 5) * a ^ 5 * b + (171 : ZMod 5) * a ^ 4 * b ^ 2 +
      (812 : ZMod 5) * a ^ 3 * b ^ 3 + (2277 : ZMod 5) * a ^ 2 * b ^ 4 +
      (3582 : ZMod 5) * a * b ^ 5 + (2484 : ZMod 5) * b ^ 6 ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h0 := poly6_ne_zero_rat (q := 5) 1 20 171 812 2277 3582 2484 hdec s
  convert h0 using 1; norm_num

/-! ## Core polynomial identities -/

theorem j13_diff_identity {R : Type*} [CommRing R] (t1 t2 : R) :
    t2 * j13Num t1 - t1 * j13Num t2 =
      -(t1 - t2) * (13 * rEven (t1 + t2) (t1 * t2) ^ 2 - (t1 * t2) * rOdd (t1 + t2) (t1 * t2) ^ 2) := by
  unfold j13Num rEven rOdd
  ring

theorem rCurve_eq_even_odd {R : Type*} [CommRing R] (s h : R) :
    rCurve s h = rEven s (13 * h ^ 2) + h * rOdd s (13 * h ^ 2) := by
  unfold rCurve rEven rOdd
  ring

set_option maxHeartbeats 800000 in
theorem rEven_rOdd_not_both_zero (s p : ℚ) (he : rEven s p = 0) (ho : rOdd s p = 0) : False := by
  have hres : ((s^2 + 7*s + 9)^2*(s^3 + 10*s^2 + 29*s + 12)*(s^4 + 14*s^3 + 80*s^2 + 217*s + 250)^2*(s^6 + 20*s^5 + 171*s^4 + 812*s^3 + 2277*s^2 + 3582*s + 2484)) = 0 := by
    have hid : (6*p^2*s^10 + 188*p^2*s^9 + 2709*p^2*s^8 + 24070*p^2*s^7 + 148928*p^2*s^6 + 680184*p^2*s^5 + 2327944*p^2*s^4 + 5835858*p^2*s^3 + 10084953*p^2*s^2 + 10670166*p^2*s + 5178276*p^2 - 20*p*s^12 - 848*p*s^11 - 16614*p*s^10 - 200702*p*s^9 - 1682937*p*s^8 - 10429724*p*s^7 - 49370056*p*s^6 - 180316126*p*s^5 - 502630028*p*s^4 - 1034932366*p*s^3 - 1480555089*p*s^2 - 1310075190*p*s - 538405812*p - 7*s^14 - 244*s^13 - 3570*s^12 - 24170*s^11 + 16971*s^10 + 2029879*s^9 + 22507876*s^8 + 149394082*s^7 + 694218922*s^6 + 2356437706*s^5 + 5868419035*s^4 + 10503282263*s^3 + 12844992417*s^2 + 9642323574*s + 3360305196) * rEven s p + (6*p^2*s^11 + 206*p^2*s^10 + 3273*p^2*s^9 + 32197*p^2*s^8 + 221138*p^2*s^7 + 1126968*p^2*s^6 + 4368496*p^2*s^5 + 12819690*p^2*s^4 + 27592527*p^2*s^3 + 40925025*p^2*s^2 + 37188774*p^2*s + 15534828*p^2 - 8*p*s^13 - 316*p*s^12 - 5874*p*s^11 - 68736*p*s^10 - 570400*p*s^9 - 3566339*p*s^8 - 17282592*p*s^7 - 65285802*p*s^6 - 190050500*p*s^5 - 415358036*p*s^4 - 652924440*p*s^3 - 688045773*p*s^2 - 426658734*p*s - 113517396*p + s^15 + 59*s^14 + 1630*s^13 + 27972*s^12 + 333447*s^11 + 2924709*s^10 + 19497768*s^9 + 100588834*s^8 + 404805536*s^7 + 1270352860*s^6 + 3081621607*s^5 + 5669595749*s^4 + 7647231721*s^3 + 7123046151*s^2 + 4082342346*s + 1078764372) * rOdd s p =
        ((s^2 + 7*s + 9)^2*(s^3 + 10*s^2 + 29*s + 12)*(s^4 + 14*s^3 + 80*s^2 + 217*s + 250)^2*(s^6 + 20*s^5 + 171*s^4 + 812*s^3 + 2277*s^2 + 3582*s + 2484)) := by
      unfold rEven rOdd; ring
    rw [he, ho] at hid
    simpa using hid.symm
  have h1 := g2_ne_zero s
  have h2 := g3_ne_zero s
  have h3 := g4_ne_zero s
  have h4 := g6_ne_zero s
  have hne : ((s^2 + 7*s + 9)^2*(s^3 + 10*s^2 + 29*s + 12)*(s^4 + 14*s^3 + 80*s^2 + 217*s + 250)^2*(s^6 + 20*s^5 + 171*s^4 + 812*s^3 + 2277*s^2 + 3582*s + 2484)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h1) h2) (pow_ne_zero 2 h3)) h4
  exact hne hres

/-- Given rational `(s, p)` satisfying `13 * rEven(s, p)^2 = p * rOdd(s, p)^2`,
produce rational `h` with `13 * h^2 = p` and `rCurve s h = 0`. -/
theorem exists_h_of_sym_eq (s p : ℚ) (hrel : 13 * rEven s p ^ 2 - p * rOdd s p ^ 2 = 0) :
    ∃ h : ℚ, 13 * h ^ 2 = p ∧ rCurve s h = 0 := by
  have ho_ne : rOdd s p ≠ 0 := by
    intro ho
    have he2 : rEven s p ^ 2 = 0 := by rw [ho] at hrel; linarith
    exact rEven_rOdd_not_both_zero s p (sq_eq_zero_iff.mp he2) ho
  refine ⟨-(rEven s p) / rOdd s p, ?_, ?_⟩
  · field_simp [ho_ne]; linarith
  · rw [rCurve_eq_even_odd]
    have hp : 13 * (-(rEven s p) / rOdd s p) ^ 2 = p := by field_simp [ho_ne]; linarith
    rw [hp]; field_simp [ho_ne]; ring

set_option maxHeartbeats 800000 in
theorem qfPoly_map_eq_zero {R : Type*} [CommRing R] (s h : R) (hr : rCurve s h = 0) :
    qfPoly (xMap s h) (yMap s h) (zMap s h) = 0 := by
  have hid : qfPoly (xMap s h) (yMap s h) (zMap s h) = (-24505338*h^9 + 19307236*h^8*s - 12252669*h^8 - 8825349*h^7*s^2 - 8968154*h^7*s - 32845150*h^7 + 2884661*h^6*s^3 + 10310521*h^6*s^2 + 27190072*h^6*s + 11281595*h^6 - 650312*h^5*s^4 - 3781037*h^5*s^3 - 10857574*h^5*s^2 - 10767497*h^5*s - 4027101*h^5 + 96668*h^4*s^5 + 746980*h^4*s^4 + 2559505*h^4*s^3 + 4051268*h^4*s^2 + 3012087*h^4*s + 850239*h^4 - 9126*h^3*s^6 - 88218*h^3*s^5 - 370110*h^3*s^4 - 808496*h^3*s^3 - 940316*h^3*s^2 - 562432*h^3*s - 142805*h^3 + 507*h^2*s^7 + 6084*h^2*s^6 + 31096*h^2*s^5 + 85007*h^2*s^4 + 125736*h^2*s^3 + 90584*h^2*s^2 + 19942*h^2*s - 2873*h^2 - 13*h*s^8 - 195*h*s^7 - 1092*h*s^6 - 2535*h*s^5 + 845*h*s^4 + 18252*h*s^3 + 41743*h*s^2 + 41912*h*s + 16562*h - 13*s^7 - 182*s^6 - 1131*s^5 - 3991*s^4 - 8554*s^3 - 11063*s^2 - 7956*s - 2444) * rCurve s h := by
    unfold qfPoly xMap yMap zMap rCurve; ring
  rw [hid, hr, mul_zero]

set_option maxHeartbeats 800000 in
theorem aS_map_eq {R : Type*} [CommRing R] (s h : R) (hr : rCurve s h = 0) :
    aS (xMap s h) (yMap s h) (zMap s h) = s * bDen (xMap s h) (yMap s h) (zMap s h) := by
  have hid : aS (xMap s h) (yMap s h) (zMap s h) - s * bDen (xMap s h) (yMap s h) (zMap s h) =
      (39546*h^5*s + 316368*h^5 - 6591*h^4*s^2 - 81289*h^4*s + 57122*h^4 + 169*h^3*s^3 + 15041*h^3*s^2 + 27209*h^3*s + 51883*h^3 - 1690*h^2*s^3 - 5915*h^2*s^2 - 5746*h^2*s + 4563*h^2 + 52*h*s^4 + 299*h*s^3 + 520*h*s^2 + 793*h*s + 1144*h - 13*s^4 - 65*s^3 - 130*s^2 - 130*s - 52) * rCurve s h := by
    unfold aS bDen xMap yMap zMap rCurve; ring
  rw [hr, mul_zero] at hid
  exact sub_eq_zero.mp hid

set_option maxHeartbeats 800000 in
theorem aH_map_eq {R : Type*} [CommRing R] (s h : R) (hr : rCurve s h = 0) :
    aH (xMap s h) (yMap s h) (zMap s h) = h * bDen (xMap s h) (yMap s h) (zMap s h) := by
  have hid : aH (xMap s h) (yMap s h) (zMap s h) - h * bDen (xMap s h) (yMap s h) (zMap s h) =
      (39546*h^6 - 6591*h^5*s + 85683*h^5 + 169*h^4*s^2 - 24843*h^4*s + 10985*h^4 + 3718*h^3*s^2 + 3887*h^3*s + 6760*h^3 - 351*h^2*s^3 - 1157*h^2*s^2 - 1300*h^2*s + 13*h^2 + 13*h*s^4 + 78*h*s^3 + 117*h*s^2 + 78*h*s + 65*h - s^4 + 3*s^3 + 33*s^2 + 71*s + 48) * rCurve s h := by
    unfold aH bDen xMap yMap zMap rCurve; ring
  rw [hr, mul_zero] at hid
  exact sub_eq_zero.mp hid

set_option maxHeartbeats 800000 in
/-- `yMap s h = 0 ∧ zMap s h = 0` has NO rational solutions `(s, h)` (excludes all base points AND `P₀`). -/
theorem yMap_zMap_not_both_zero (s h : ℚ) (hy : yMap s h = 0) (hz : zMap s h = 0) : False := by
  have hres : ((13*h^2 + 13*h + 1)*(39*h^2 + 13*h + 2)*(169*h^4 + 169*h^3 + 26*h^2 - 13*h + 1)*(2197*h^6 + 4394*h^5 + 3718*h^4 + 1352*h^3 + 182*h^2 + 1)) = 0 := by
    have hid : (-2599051*h^10 + 371293*h^9*s - 4455516*h^9 + 514098*h^8*s - 3227393*h^8 + 199927*h^7*s - 1485172*h^7 + 6591*h^6*s - 441597*h^6 - 13182*h^5*s - 61516*h^5 - 3887*h^4*s + 1183*h^4 - 507*h^3*s + 507*h^3 + 39*h^2*s - 39*h^2 + 13*h*s + 13*h - s - 3) * yMap s h + (2227758*h^10 + 371293*h^9*s + 6311981*h^9 + 685464*h^8*s + 6454786*h^8 + 28561*h^7*s^2 + 628342*h^7*s + 3284515*h^7 + 39546*h^6*s^2 + 355914*h^6*s + 964483*h^6 + 17576*h^5*s^2 + 101062*h^5*s + 131820*h^5 + 3549*h^4*s^2 + 13182*h^4*s - 2366*h^4 + 338*h^3*s^2 + 845*h^3*s - 1183*h^3 - 26*h^2*s^2 - 52*h^2*s + 221*h^2 - 13*h*s^2 - 52*h*s - 65*h + s^2 + 6*s + 10) * zMap s h =
        ((13*h^2 + 13*h + 1)*(39*h^2 + 13*h + 2)*(169*h^4 + 169*h^3 + 26*h^2 - 13*h + 1)*(2197*h^6 + 4394*h^5 + 3718*h^4 + 1352*h^3 + 182*h^2 + 1)) := by
      unfold yMap zMap; ring
    rw [hy, hz] at hid
    simpa using hid.symm
  have h1 := f2a_ne_zero h
  have h2 := f2b_ne_zero h
  have h3 := f4_ne_zero h
  have h4 := f6_ne_zero h
  have hne : ((13*h^2 + 13*h + 1)*(39*h^2 + 13*h + 2)*(169*h^4 + 169*h^3 + 26*h^2 - 13*h + 1)*(2197*h^6 + 4394*h^5 + 3718*h^4 + 1352*h^3 + 182*h^2 + 1)) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4
  exact hne hres

theorem map_ne_zero_triple (s h : ℚ) :
    xMap s h ≠ 0 ∨ yMap s h ≠ 0 ∨ zMap s h ≠ 0 := by
  by_contra h0
  push_neg at h0
  exact yMap_zMap_not_both_zero s h h0.2.1 h0.2.2

set_option maxHeartbeats 1200000 in
/-- Classification of `(s, h)` when `(xMap s h : yMap s h : zMap s h)` hits one of `P₀..P₆`. -/
theorem classify_sh_of_sevenPt (s h : ℚ) (hr : rCurve s h = 0)
    (h7 : IsSevenPt (xMap s h) (yMap s h) (zMap s h)) :
    (s = 3 ∧ h = 1) ∨ (s = -7 ∧ h = -1) ∨ (s = -2 ∧ h = -1) ∨
    (s = -4 ∧ h = 1) ∨ (s = -6 ∧ h = -1) ∨ (s = -5 ∧ h = -1) := by
  have hS := aS_map_eq s h hr
  have hH := aH_map_eq s h hr
  rcases h7 with ⟨t, ht, hx, hy, hz⟩ | ⟨t, ht, hx, hy, hz⟩ | ⟨t, ht, hx, hy, hz⟩ |
    ⟨t, ht, hx, hy, hz⟩ | ⟨t, ht, hx, hy, hz⟩ | ⟨t, ht, hx, hy, hz⟩ | ⟨t, ht, hx, hy, hz⟩
  · exfalso
    exact yMap_zMap_not_both_zero s h (by simpa using hy) (by simpa using hz)
  · left
    rw [hx, hy, hz] at hS hH
    simp only [aS, aH, bDen] at hS hH
    have ht3 : t ^ 3 ≠ 0 := pow_ne_zero 3 ht
    exact ⟨mul_left_cancel₀ ht3 (by linear_combination hS),
           mul_left_cancel₀ ht3 (by linear_combination hH)⟩
  · right; left
    have hxy : xMap s h - yMap s h = 0 := by rw [hx, hy]; ring
    have hz0 : zMap s h = 0 := by simpa using hz
    have hres : (13*(h + 1)^2*(13*h^2 + 13*h + 1)*(169*h^4 + 169*h^3 + 26*h^2 - 13*h + 1)*(2197*h^6 + 4394*h^5 + 3718*h^4 + 1352*h^3 + 182*h^2 + 1)) = 0 := by
      have hid : (371293*h^10 + 3341637*h^9 - 371293*h^8*s + 4369833*h^8 - 428415*h^7*s + 2370563*h^7 - 107653*h^6*s + 709631*h^6 + 30758*h^5*s + 131820*h^5 + 14196*h^4*s + 7267*h^4 + 169*h^3*s - 3549*h^3 - 325*h^2*s - 468*h^2 + 65*h + 3*s + 4) * (xMap s h - yMap s h) + (-371293*h^10 - 2599051*h^9 + 28561*h^8*s^2 + 628342*h^8*s - 1113879*h^8 + 257049*h^7*s^2 + 2027831*h^7*s + 3513003*h^7 - 28561*h^6*s^3 + 81289*h^6*s^2 + 1164410*h^6*s + 2823145*h^6 - 32955*h^5*s^3 - 123032*h^5*s^2 - 116441*h^5*s + 287807*h^5 - 10478*h^4*s^3 - 57629*h^4*s^2 - 158860*h^4*s - 170014*h^4 - 169*h^3*s^3 - 1183*h^3*s^2 - 7774*h^3*s - 17069*h^3 + 286*h^2*s^3 + 1755*h^2*s^2 + 5005*h^2*s + 5356*h^2 - 26*h*s^2 - 52*h*s - 130*h - 3*s^3 - 16*s^2 - 37*s - 19) * zMap s h =
          (13*(h + 1)^2*(13*h^2 + 13*h + 1)*(169*h^4 + 169*h^3 + 26*h^2 - 13*h + 1)*(2197*h^6 + 4394*h^5 + 3718*h^4 + 1352*h^3 + 182*h^2 + 1)) := by
        unfold xMap yMap zMap; ring
      rw [hxy, hz0] at hid; simpa using hid.symm
    have h1 := f2a_ne_zero h; have h3 := f4_ne_zero h; have h4 := f6_ne_zero h
    have hh : h = -1 := by
      have hfac : (h + 1) ^ 2 = 0 := by
        rcases mul_eq_zero.mp hres with h123 | h6
        · rcases mul_eq_zero.mp h123 with h12 | h5
          · rcases mul_eq_zero.mp h12 with h10 | h2a
            · rcases mul_eq_zero.mp h10 with h13 | hsq
              · norm_num at h13
              · exact hsq
            · exact absurd h2a h1
          · exact absurd h5 h3
        · exact absurd h6 h4
      linarith [sq_eq_zero_iff.mp hfac]
    subst hh
    unfold zMap at hz0
    unfold xMap yMap at hxy
    have hq1 : -4 * (s + 7) * (3 * s + 17) = 0 := by linear_combination hz0
    have hq2 : (s + 7) * (s ^ 3 + 14 * s ^ 2 + 47 * s + 2) = 0 := by linear_combination hxy
    rcases mul_eq_zero.mp hq1 with h4s7 | h17
    · rcases mul_eq_zero.mp h4s7 with h4 | hs7
      · norm_num at h4
      · exact ⟨by linarith, rfl⟩
    · exfalso
      have hsval : s = -17 / 3 := by linarith
      rw [hsval] at hq2
      norm_num at hq2
  · right; right; left
    rw [hx, hy, hz] at hS hH
    simp only [aS, aH, bDen] at hS hH
    have ht3 : t ^ 3 ≠ 0 := pow_ne_zero 3 ht
    exact ⟨mul_left_cancel₀ ht3 (by linear_combination hS / 2),
           mul_left_cancel₀ ht3 (by linear_combination hH / 2)⟩
  · right; right; right; left
    have hxz : xMap s h - zMap s h = 0 := by rw [hx, hz]; ring
    have hyz : yMap s h - zMap s h = 0 := by rw [hy, hz]; ring
    have hres : (13*(h - 1)*(2*h + 1)*(13*h^2 + 13*h + 1)*(91*h^2 + 52*h + 1)*(169*h^4 + 169*h^3 + 26*h^2 - 13*h + 1)*(2197*h^6 + 4394*h^5 + 3718*h^4 + 1352*h^3 + 182*h^2 + 1)) = 0 := by
      have hid : (-33787663*h^12 + 28960854*h^11*s - 4826809*h^11 + 43812574*h^10*s - 14851720*h^10 + 1113879*h^9*s^2 + 14109134*h^9*s - 114729537*h^9 + 1456611*h^8*s^2 - 11367278*h^8*s - 127439182*h^8 + 114244*h^7*s^2 - 13309426*h^7*s - 59149831*h^7 - 514098*h^6*s^2 - 6333951*h^6*s - 13019422*h^6 - 210912*h^5*s^2 - 1320397*h^5*s - 823875*h^5 - 13351*h^4*s^2 + 1690*h^4*s + 209560*h^4 + 2704*h^3*s^2 + 24674*h^3*s + 26364*h^3 - 1053*h^2*s - 4108*h^2 + 117*h*s^2 + 377*h*s + 520*h - 10*s^2 - 46*s - 73) * (xMap s h - zMap s h) + (-57921708*h^12 - 19307236*h^11*s - 120670225*h^11 + 8539739*h^10*s^2 - 371293*h^10*s + 20421115*h^10 - 1113879*h^9*s^3 + 4455516*h^9*s^2 - 7425860*h^9*s + 119927639*h^9 - 1456611*h^8*s^3 - 4883931*h^8*s^2 - 34901542*h^8*s + 55779633*h^8 - 114244*h^7*s^3 + 799708*h^7*s^2 - 8596861*h^7*s + 24591021*h^7 + 514098*h^6*s^3 + 4787263*h^6*s^2 + 12509718*h^6*s + 21884317*h^6 + 210912*h^5*s^3 + 1849874*h^5*s^2 + 5477121*h^5*s + 6608576*h^5 + 13351*h^4*s^3 + 73515*h^4*s^2 + 88049*h^4*s - 292370*h^4 - 2704*h^3*s^3 - 29744*h^3*s^2 - 110695*h^3*s - 180830*h^3 + 2314*h^2*s^2 + 13013*h^2*s + 26234*h^2 - 117*h*s^3 - 858*h*s^2 - 2613*h*s - 3029*h + 10*s^3 + 76*s^2 + 231*s + 251) * (yMap s h - zMap s h) =
          (13*(h - 1)*(2*h + 1)*(13*h^2 + 13*h + 1)*(91*h^2 + 52*h + 1)*(169*h^4 + 169*h^3 + 26*h^2 - 13*h + 1)*(2197*h^6 + 4394*h^5 + 3718*h^4 + 1352*h^3 + 182*h^2 + 1)) := by
        unfold xMap yMap zMap; ring
      rw [hxz, hyz] at hid; simpa using hid.symm
    have h1 := f2a_ne_zero h; have h2 := f2c_ne_zero h; have h3 := f4_ne_zero h; have h4 := f6_ne_zero h
    have hh_or : h = 1 ∨ h = -1 / 2 := by
      rcases mul_eq_zero.mp hres with hA | h6
      · rcases mul_eq_zero.mp hA with hB | h5
        · rcases mul_eq_zero.mp hB with hC | h2c
          · rcases mul_eq_zero.mp hC with hD | h2a
            · rcases mul_eq_zero.mp hD with hE | h21
              · rcases mul_eq_zero.mp hE with h13 | hm1
                · norm_num at h13
                · left; linarith
              · right; linarith
            · exact absurd h2a h1
          · exact absurd h2c h2
        · exact absurd h5 h3
      · exact absurd h6 h4
    rcases hh_or with rfl | rfl
    · unfold yMap zMap at hyz
      unfold xMap zMap at hxz
      have hq1 : (s + 4) * (s ^ 2 + 28 * s - 189) = 0 := by linear_combination hyz
      have hq2 : (s - 3) * (s + 4) * (s ^ 2 - 5 * s + 12) = 0 := by linear_combination hxz
      rcases mul_eq_zero.mp hq2 with hs34 | hpos2
      · rcases mul_eq_zero.mp hs34 with hs3 | hs4
        · exfalso
          have hsval : s = 3 := by linarith
          rw [hsval] at hq1; norm_num at hq1
        · exact ⟨by linarith, rfl⟩
      · exfalso
        have hpos : s ^ 2 - 5 * s + 12 > 0 := by nlinarith
        linarith
    · exfalso
      unfold yMap zMap at hyz
      have hq1 : (s + 4) * (8 * s ^ 2 + 68 * s + 165) = 0 := by linear_combination 8 * hyz
      rcases mul_eq_zero.mp hq1 with hs4 | hpos
      · have hs : s = -4 := by linarith
        rw [hs] at hr; unfold rCurve at hr; norm_num at hr
      · have hgt : 8 * s ^ 2 + 68 * s + 165 = 2 * (2 * s + 17 / 2) ^ 2 + 41 / 2 := by ring
        nlinarith [sq_nonneg (2 * s + 17 / 2)]
  · right; right; right; right; left
    rw [hx, hy, hz] at hS hH
    simp only [aS, aH, bDen] at hS hH
    have ht3 : t ^ 3 ≠ 0 := pow_ne_zero 3 ht
    exact ⟨mul_left_cancel₀ ht3 (by linear_combination hS / 10),
           mul_left_cancel₀ ht3 (by linear_combination hH / 10)⟩
  · right; right; right; right; right
    rw [hx, hy, hz] at hS hH
    simp only [aS, aH, bDen] at hS hH
    have ht3 : t ^ 3 ≠ 0 := pow_ne_zero 3 ht
    exact ⟨mul_left_cancel₀ ht3 (by linear_combination -hS / 8),
           mul_left_cancel₀ ht3 (by linear_combination -hH / 8)⟩

/-- For each of the 6 rational CM pairs `(s, h)`, any complex root `t` of `t^2 - s*t + 13*h^2 = 0`
has an INTEGER `j`-invariant `j13Num t / t ∈ ℤ`! -/
theorem j_is_int_of_cm_sh {j : ℚ} {t : ℂ} (ht : t ≠ 0)
    (hj : j13Num t = (j : ℂ) * t)
    {s h : ℚ} (hquad : t ^ 2 - (s : ℂ) * t + 13 * (h : ℂ) ^ 2 = 0)
    (hcm : (s = 3 ∧ h = 1) ∨ (s = -7 ∧ h = -1) ∨ (s = -2 ∧ h = -1) ∨
      (s = -4 ∧ h = 1) ∨ (s = -6 ∧ h = -1) ∨ (s = -5 ∧ h = -1)) :
    ∃ n : ℤ, j = (n : ℚ) := by
  have solve_j (n : ℤ) (hdiv : j13Num t - (n : ℂ) * t = 0) : ∃ m : ℤ, j = (m : ℚ) := by
    refine ⟨n, ?_⟩
    have hC : ((j : ℂ) - (n : ℂ)) * t = 0 := by linear_combination -hj + hdiv
    have hEqC : (j : ℂ) = (n : ℂ) := sub_eq_zero.mp ((mul_eq_zero.mp hC).resolve_right ht)
    exact_mod_cast hEqC
  rcases hcm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · apply solve_j (-884736000)
    have hq : t ^ 2 - (3 : ℂ) * t + 13 * (1 : ℂ) ^ 2 = 0 := by simpa using hquad
    have hid : j13Num t - ((-884736000 : ℤ) : ℂ) * t = (t^12 + 29*t^11 + 399*t^10 + 3368*t^9 + 18749*t^8 + 66803*t^7 + 113790*t^6 - 193489*t^5 - 1550371*t^4 - 1600936*t^3 + 15706551*t^2 + 68056673*t + 1) * (t ^ 2 - (3 : ℂ) * t + 13 * (1 : ℂ) ^ 2) := by
      unfold j13Num; push_cast; ring
    rw [hid, hq, mul_zero]
  · apply solve_j (54000)
    have hq : t ^ 2 - (-7 : ℂ) * t + 13 * (-1 : ℂ) ^ 2 = 0 := by simpa using hquad
    have hid : j13Num t - ((54000 : ℤ) : ℂ) * t = (t^12 + 19*t^11 + 179*t^10 + 1048*t^9 + 4169*t^8 + 11533*t^7 + 22190*t^6 + 28321*t^5 + 22649*t^4 + 8104*t^3 + 3371*t^2 - 4097*t + 1) * (t ^ 2 - (-7 : ℂ) * t + 13 * (-1 : ℂ) ^ 2) := by
      unfold j13Num; push_cast; ring
    rw [hid, hq, mul_zero]
  · apply solve_j (-12288000)
    have hq : t ^ 2 - (-2 : ℂ) * t + 13 * (-1 : ℂ) ^ 2 = 0 := by simpa using hquad
    have hid : j13Num t - ((-12288000 : ℤ) : ℂ) * t = (t^12 + 24*t^11 + 264*t^10 + 1708*t^9 + 6984*t^8 + 18168*t^7 + 29990*t^6 + 37416*t^5 + 44664*t^4 - 40916*t^3 - 144264*t^2 + 945288*t + 1) * (t ^ 2 - (-2 : ℂ) * t + 13 * (-1 : ℂ) ^ 2) := by
      unfold j13Num; push_cast; ring
    rw [hid, hq, mul_zero]
  · apply solve_j (287496)
    have hq : t ^ 2 - (-4 : ℂ) * t + 13 * (1 : ℂ) ^ 2 = 0 := by simpa using hquad
    have hid : j13Num t - ((287496 : ℤ) : ℂ) * t = (t^12 + 22*t^11 + 224*t^10 + 1366*t^9 + 5456*t^8 + 14758*t^7 + 27158*t^6 + 33094*t^5 + 23936*t^4 + 8854*t^3 + 7952*t^2 - 22058*t + 1) * (t ^ 2 - (-4 : ℂ) * t + 13 * (1 : ℂ) ^ 2) := by
      unfold j13Num; push_cast; ring
    rw [hid, hq, mul_zero]
  · apply solve_j (1728)
    have hq : t ^ 2 - (-6 : ℂ) * t + 13 * (-1 : ℂ) ^ 2 = 0 := by simpa using hquad
    have hid : j13Num t - ((1728 : ℤ) : ℂ) * t = (t^12 + 20*t^11 + 192*t^10 + 1136*t^9 + 4520*t^8 + 12452*t^7 + 23646*t^6 + 29828*t^5 + 23000*t^4 + 9056*t^3 + 1200*t^2 - 76*t + 1) * (t ^ 2 - (-6 : ℂ) * t + 13 * (-1 : ℂ) ^ 2) := by
      unfold j13Num; push_cast; ring
    rw [hid, hq, mul_zero]
  · apply solve_j (0)
    have hq : t ^ 2 - (-5 : ℂ) * t + 13 * (-1 : ℂ) ^ 2 = 0 := by simpa using hquad
    have hid : j13Num t - ((0 : ℤ) : ℂ) * t = (t^12 + 21*t^11 + 207*t^10 + 1240*t^9 + 4941*t^8 + 13515*t^7 + 25310*t^6 + 31335*t^5 + 23661*t^4 + 9160*t^3 + 1143*t^2 + 57*t + 1) * (t ^ 2 - (-5 : ℂ) * t + 13 * (-1 : ℂ) ^ 2) := by
      unfold j13Num; push_cast; ring
    rw [hid, hq, mul_zero]

/-- Complete algebraic Stage 1 finale: given `s, p : ℚ` coming from distinct `t₁, t₂ ∈ ℂˣ` with
`j13Num t₁ = j * t₁`, `j13Num t₂ = j * t₂`, `t₁ + t₂ = s`, `t₁ * t₂ = p`, and assuming
`Q_f(ℚ) = {P₀, ..., P₆}`, we conclude `∃ n : ℤ, j = n`. -/
theorem j_is_int_of_sym_rat
    (hQf : ∀ (x y z : ℚ), (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → qfPoly x y z = 0 → IsSevenPt x y z)
    {j s p : ℚ} {t1 t2 : ℂ} (ht1 : t1 ≠ 0) (hne : t1 ≠ t2)
    (hj1 : j13Num t1 = (j : ℂ) * t1) (hj2 : j13Num t2 = (j : ℂ) * t2)
    (hs : t1 + t2 = (s : ℂ)) (hp : t1 * t2 = (p : ℂ)) :
    ∃ n : ℤ, j = (n : ℚ) := by
  have hdiff : t2 * j13Num t1 - t1 * j13Num t2 = 0 := by
    rw [hj1, hj2]; ring
  rw [j13_diff_identity, hs, hp] at hdiff
  have hsub_ne : -(t1 - t2) ≠ 0 := neg_ne_zero.mpr (sub_ne_zero.mpr hne)
  have hrelC : 13 * rEven (s : ℂ) (p : ℂ) ^ 2 - (p : ℂ) * rOdd (s : ℂ) (p : ℂ) ^ 2 = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left hsub_ne
  have hrel : 13 * rEven s p ^ 2 - p * rOdd s p ^ 2 = 0 := by
    have hcast : ((13 * rEven s p ^ 2 - p * rOdd s p ^ 2 : ℚ) : ℂ) = 0 := by
      simpa [rEven, rOdd] using hrelC
    exact_mod_cast hcast
  obtain ⟨h, hh2, hrc⟩ := exists_h_of_sym_eq s p hrel
  have h7 : IsSevenPt (xMap s h) (yMap s h) (zMap s h) :=
    hQf (xMap s h) (yMap s h) (zMap s h) (map_ne_zero_triple s h) (qfPoly_map_eq_zero s h hrc)
  have hcm := classify_sh_of_sevenPt s h hrc h7
  have hquad : t1 ^ 2 - (s : ℂ) * t1 + 13 * (h : ℂ) ^ 2 = 0 := by
    have hpC : (p : ℂ) = 13 * (h : ℂ) ^ 2 := by exact_mod_cast hh2.symm
    rw [← hpC, ← hs, ← hp]; ring
  exact j_is_int_of_cm_sh ht1 hj1 hquad hcm

end BdmtvSplitCartan13.Stage1

end MergedPart0

section MergedPart1

/-!
# Stage 1 (Algebraic Certificates for Rational Model of `X₀(13)`)

Self-contained polynomial identities and `List ℤ` Horner certificates verified by
`decide +kernel` and `ring`, linking `(u, v) = (E₄ / g², E₆ / g³)` on `pUV(u, v) = 0`
to the unique `X₀(13)` Hauptmodul coordinate `T` and ruling out the nodal locus `G₁₆(T) = 0`
and `U₈(u) = 0` for all rational `j ∈ ℚ` (via `R₈(j) ≠ 0` modulo `17`).
-/

open Matrix

namespace BdmtvSplitCartan13.Stage1

/-! ## Core polynomials in `(u, v)` and `T` -/

def pUV {R : Type*} [CommRing R] (u v : R) : R :=
  41067*u ^ 6 + 1944*u ^ 5*v - 35729811*u ^ 5 + 27*u ^ 4*v ^ 2 + 2689128*u ^ 4*v + 136767633015*u ^ 4 + 169676*u ^ 3*v ^ 2 + 10960569360*u ^ 3*v + 6511162615022*u ^ 3 + 2592*u ^ 2*v ^ 3 + 570134682*u ^ 2*v ^ 2 + 2683628575056*u ^ 2*v + 859823413662213*u ^ 2 + 13920192*u*v ^ 3 + 73966021116*u*v ^ 2 + 176374033571736*u*v + 4403338088148909*u + 140608*v ^ 4 + 1390120992*v ^ 3 + 18927399919363*v ^ 2 + 2709746515783944*v - 8177627877990831

def dWtUV {R : Type*} [CommRing R] (u v : R) : R :=
  492804*u ^ 6 + 25272*u ^ 5*v - 357298110*u ^ 5 + 378*u ^ 4*v ^ 2 + 29580408*u ^ 4*v + 1094141064120*u ^ 4 + 2036112*u ^ 3*v ^ 2 + 98645124240*u ^ 3*v + 39066975690132*u ^ 3 + 33696*u ^ 2*v ^ 3 + 5701346820*u ^ 2*v ^ 2 + 18785400025392*u ^ 2*v + 3439293654648852*u ^ 2 + 153122112*u*v ^ 3 + 591728168928*u*v ^ 2 + 881870167858680*u*v + 8806676176297818*u + 1687296*v ^ 4 + 12511088928*v ^ 3 + 113564399516178*v ^ 2 + 8129239547351832*v

def p1UT {R : Type*} [CommRing R] (u t : R) : R :=
  t ^ 4*u - 169*t ^ 4 + 11*t ^ 3*u - 1183*t ^ 3 + 56*t ^ 2*u - 3380*t ^ 2 + 143*t*u - 3211*t + 169*u - 169

def p2VT {R : Type*} [CommRing R] (v t : R) : R :=
  t ^ 6*v + 2197*t ^ 6 + 16*t ^ 5*v + 21970*t ^ 5 + 124*t ^ 4*v + 101062*t ^ 4 + 566*t ^ 3*v + 237276*t ^ 3 + 1612*t ^ 2*v + 268034*t ^ 2 + 2704*t*v + 83486*t + 2197*v - 2197

def nuT {R : Type*} [CommRing R] (t : R) : R :=
  169 * (t ^ 4 + 7 * t ^ 3 + 20 * t ^ 2 + 19 * t + 1)

def duT {R : Type*} [CommRing R] (t : R) : R :=
  (t ^ 2 + 5 * t + 13) * (t ^ 2 + 6 * t + 13)

def nvT {R : Type*} [CommRing R] (t : R) : R :=
  -2197 * (t ^ 6 + 10 * t ^ 5 + 46 * t ^ 4 + 108 * t ^ 3 + 122 * t ^ 2 + 38 * t - 1)

def dvT {R : Type*} [CommRing R] (t : R) : R :=
  (t ^ 2 + 5 * t + 13) ^ 2 * (t ^ 2 + 6 * t + 13)

def d0UV {R : Type*} [CommRing R] (u v : R) : R :=
  27378*u ^ 4 + 243*u ^ 3*v - 114360441*u ^ 3 - 1857141*u ^ 2*v + 176708363611*u ^ 2 - 37336*u*v ^ 2 + 5354416353*u*v + 12532698551893*u + 130466648*v ^ 2 + 2382247447905*v - 126713163007977

def n0UV {R : Type*} [CommRing R] (u v : R) : R :=
  1755*u ^ 3*v + 165638421*u ^ 3 + 5113771*u ^ 2*v - 595779346851*u ^ 2 + 240760*u*v ^ 2 - 29379186967*u*v - 16311414245633*u - 677923896*v ^ 2 - 5236928480303*v + 22174008188943

def d1UV {R : Type*} [CommRing R] (u v : R) : R :=
  135*u ^ 3*v + 16589547*u ^ 3 + 585247*u ^ 2*v - 52667540757*u ^ 2 + 21320*u*v ^ 2 - 2577887299*u*v - 431898042511*u - 56893512*v ^ 2 - 408053606051*v - 61113729886599

def n1UV {R : Type*} [CommRing R] (u v : R) : R :=
  -27378*u ^ 4 - 1053*u ^ 3*v + 44838573*u ^ 3 - 157677*u ^ 2*v + 85957671137*u ^ 2 - 68744*u*v ^ 2 + 7632898689*u*v - 3523266481033*u + 173879368*v ^ 2 + 25413149385*v + 3404044298733

def g16T {R : Type*} [CommRing R] (t : R) : R :=
  7*t ^ 16 + 414*t ^ 15 + 11680*t ^ 14 + 208704*t ^ 13 + 2644510*t ^ 12 + 25207230*t ^ 11 + 187066352*t ^ 10 + 1103182350*t ^ 9 + 5228449493*t ^ 8 + 19997298270*t ^ 7 + 61576758128*t ^ 6 + 151223857230*t ^ 5 + 290777523070*t ^ 4 + 423929008752*t ^ 3 + 442929190480*t ^ 2 + 297196277118*t + 96889010407

def r8J {R : Type*} [CommRing R] (j : R) : R :=
  96889010407*j ^ 8 - 17089359047245570392*j ^ 7 - 1146780416420546960425689072*j ^ 6 + 3843108118112658073047710189982720*j ^ 5 - 73529520184264184331086006985987705600*j ^ 4 + 912358562288406130103739662833908477696000*j ^ 3 - 5850460908371402634355152235968891552238080000*j ^ 2 + 17175275661220983987186524132614739206710951936000*j - 19608807670738683148015448013755522262119837859840000

def u8U {R : Type*} [CommRing R] (u : R) : R :=
  382725*u ^ 8 - 3693018420*u ^ 7 + 14590803840600*u ^ 6 - 30481007237814692*u ^ 5 + 36450442536218660170*u ^ 4 - 25300159849043427439260*u ^ 3 + 9873535523894157031954960*u ^ 2 - 1986957740156744241928172300*u + 159494683317767456145677823945

def l1sU {R : Type*} [CommRing R] (u : R) : R :=
  3780*u ^ 4 - 18188456*u ^ 3 + 17460139008*u ^ 2 + 24871002198120*u - 30435294962487428

def l0sU {R : Type*} [CommRing R] (u : R) : R :=
  215865*u ^ 5 - 1248671541*u ^ 4 + 2271823795826*u ^ 3 - 1083997824268658*u ^ 2 - 244698303411505723*u + 5614815216432798519

/-! ## Elementary `List ℤ` Horner polynomial engine (fast `decide +kernel` identities) -/

def hEval {R : Type*} [CommRing R] : List ℤ → R → R
  | [], _ => 0
  | a :: as, x => (a : R) + x * hEval as x

def hAdd : List ℤ → List ℤ → List ℤ
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: hAdd as bs

def hScale (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: as => (c * a) :: hScale c as

def hMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, bs => hAdd (hScale a bs) (0 :: hMul as bs)

def hPow (as : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => hMul as (hPow as n)

def hTrim : List ℤ → List ℤ
  | [] => []
  | a :: as =>
    match hTrim as with
    | [] => if a = 0 then [] else [a]
    | ts => a :: ts

lemma hEval_add {R : Type*} [CommRing R] (as bs : List ℤ) (x : R) :
    hEval (hAdd as bs) x = hEval as x + hEval bs x := by
  induction as generalizing bs with
  | nil => simp [hAdd, hEval]
  | cons a as ih =>
    cases bs with
    | nil => simp [hAdd, hEval]
    | cons b bs =>
      simp only [hAdd, hEval, Int.cast_add, ih]
      ring

lemma hEval_scale {R : Type*} [CommRing R] (c : ℤ) (as : List ℤ) (x : R) :
    hEval (hScale c as) x = (c : R) * hEval as x := by
  induction as with
  | nil => simp [hScale, hEval]
  | cons a as ih =>
    simp only [hScale, hEval, Int.cast_mul, ih]
    ring

lemma hEval_mul {R : Type*} [CommRing R] (as bs : List ℤ) (x : R) :
    hEval (hMul as bs) x = hEval as x * hEval bs x := by
  induction as with
  | nil => simp [hMul, hEval]
  | cons a as ih =>
    simp only [hMul, hEval_add, hEval_scale, hEval, Int.cast_zero, zero_add, ih]
    ring

lemma hEval_pow {R : Type*} [CommRing R] (as : List ℤ) (n : ℕ) (x : R) :
    hEval (hPow as n) x = (hEval as x) ^ n := by
  induction n with
  | zero => simp [hPow, hEval]
  | succ n ih => simp only [hPow, hEval_mul, ih, pow_succ']

lemma hEval_trim {R : Type*} [CommRing R] (as : List ℤ) (x : R) :
    hEval (hTrim as) x = hEval as x := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [hTrim]
    cases h : hTrim as with
    | nil =>
      have h0 : hEval as x = 0 := by rw [← ih, h]; rfl
      by_cases ha : a = 0
      · simp [ha, hEval, h0]
      · simp [ha, hEval, h0]
    | cons t ts =>
      have h1 : hEval (t :: ts) x = hEval as x := h ▸ ih
      rw [hEval, h1]; rfl

/-! ## `R₈(j) ≠ 0` for all `j : ℚ` (via projective check mod `17`) -/

private lemma r8_mod17_ne_zero :
    ∀ a b : ZMod 17, (a ≠ 0 ∨ b ≠ 0) →
      (96889010407 : ZMod 17) * a ^ 8 + ((-17089359047245570392 : ℤ) : ZMod 17) * a ^ 7 * b +
      ((-1146780416420546960425689072 : ℤ) : ZMod 17) * a ^ 6 * b ^ 2 +
      (3843108118112658073047710189982720 : ZMod 17) * a ^ 5 * b ^ 3 +
      ((-73529520184264184331086006985987705600 : ℤ) : ZMod 17) * a ^ 4 * b ^ 4 +
      (912358562288406130103739662833908477696000 : ZMod 17) * a ^ 3 * b ^ 5 +
      ((-5850460908371402634355152235968891552238080000 : ℤ) : ZMod 17) * a ^ 2 * b ^ 6 +
      (17175275661220983987186524132614739206710951936000 : ZMod 17) * a * b ^ 7 +
      ((-19608807670738683148015448013755522262119837859840000 : ℤ) : ZMod 17) * b ^ 8 ≠ 0 := by
  decide +kernel

theorem r8J_ne_zero_rat (q : ℚ) : r8J q ≠ 0 := by
  have h17 : Fact (Nat.Prime 17) := ⟨by decide⟩
  let a : ℤ := q.num
  let b : ℤ := q.den
  have hb : b ≠ 0 := Int.natCast_ne_zero.mpr q.den_nz
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hq : q = (a : ℚ) / (b : ℚ) := q.num_div_den.symm
  have hcop : IsCoprime a b :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [a, b, Int.gcd, Nat.Coprime] using q.reduced)
  have hnz : (a : ZMod 17) ≠ 0 ∨ (b : ZMod 17) ≠ 0 := by
    by_contra h2
    have ha : (a : ZMod 17) = 0 := by tauto
    have hb0 : (b : ZMod 17) = 0 := by tauto
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at ha hb0
    rcases hcop with ⟨x, y, hxy⟩
    have hd : (17 : ℤ) ∣ 1 :=
      hxy ▸ dvd_add (dvd_mul_of_dvd_right ha x) (dvd_mul_of_dvd_right hb0 y)
    have hle : (17 : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hd
    omega
  intro h0
  rw [hq] at h0
  have hZ : 96889010407 * a ^ 8 - 17089359047245570392 * a ^ 7 * b -
      1146780416420546960425689072 * a ^ 6 * b ^ 2 +
      3843108118112658073047710189982720 * a ^ 5 * b ^ 3 -
      73529520184264184331086006985987705600 * a ^ 4 * b ^ 4 +
      912358562288406130103739662833908477696000 * a ^ 3 * b ^ 5 -
      5850460908371402634355152235968891552238080000 * a ^ 2 * b ^ 6 +
      17175275661220983987186524132614739206710951936000 * a * b ^ 7 -
      19608807670738683148015448013755522262119837859840000 * b ^ 8 = 0 := by
    have h1 : ((96889010407 * a ^ 8 - 17089359047245570392 * a ^ 7 * b -
        1146780416420546960425689072 * a ^ 6 * b ^ 2 +
        3843108118112658073047710189982720 * a ^ 5 * b ^ 3 -
        73529520184264184331086006985987705600 * a ^ 4 * b ^ 4 +
        912358562288406130103739662833908477696000 * a ^ 3 * b ^ 5 -
        5850460908371402634355152235968891552238080000 * a ^ 2 * b ^ 6 +
        17175275661220983987186524132614739206710951936000 * a * b ^ 7 -
        19608807670738683148015448013755522262119837859840000 * b ^ 8 : ℤ) : ℚ) = 0 := by
      unfold r8J at h0
      push_cast
      field_simp [hbQ] at h0
      linear_combination h0
    exact_mod_cast h1
  have hmod : ((96889010407 * a ^ 8 - 17089359047245570392 * a ^ 7 * b -
      1146780416420546960425689072 * a ^ 6 * b ^ 2 +
      3843108118112658073047710189982720 * a ^ 5 * b ^ 3 -
      73529520184264184331086006985987705600 * a ^ 4 * b ^ 4 +
      912358562288406130103739662833908477696000 * a ^ 3 * b ^ 5 -
      5850460908371402634355152235968891552238080000 * a ^ 2 * b ^ 6 +
      17175275661220983987186524132614739206710951936000 * a * b ^ 7 -
      19608807670738683148015448013755522262119837859840000 * b ^ 8 : ℤ) : ZMod 17) = 0 := by
    simp [hZ]
  have hmod' : (96889010407 : ZMod 17) * (a : ZMod 17) ^ 8 +
      ((-17089359047245570392 : ℤ) : ZMod 17) * (a : ZMod 17) ^ 7 * (b : ZMod 17) +
      ((-1146780416420546960425689072 : ℤ) : ZMod 17) * (a : ZMod 17) ^ 6 * (b : ZMod 17) ^ 2 +
      (3843108118112658073047710189982720 : ZMod 17) * (a : ZMod 17) ^ 5 * (b : ZMod 17) ^ 3 +
      ((-73529520184264184331086006985987705600 : ℤ) : ZMod 17) * (a : ZMod 17) ^ 4 * (b : ZMod 17) ^ 4 +
      (912358562288406130103739662833908477696000 : ZMod 17) * (a : ZMod 17) ^ 3 * (b : ZMod 17) ^ 5 +
      ((-5850460908371402634355152235968891552238080000 : ℤ) : ZMod 17) * (a : ZMod 17) ^ 2 * (b : ZMod 17) ^ 6 +
      (17175275661220983987186524132614739206710951936000 : ZMod 17) * (a : ZMod 17) * (b : ZMod 17) ^ 7 +
      ((-19608807670738683148015448013755522262119837859840000 : ℤ) : ZMod 17) * (b : ZMod 17) ^ 8 = 0 := by
    push_cast at hmod ⊢
    linear_combination hmod
  exact r8_mod17_ne_zero (a : ZMod 17) (b : ZMod 17) hnz hmod'

/-! ## `G₁₆(T) ≠ 0` when `j13Num T = j * T` (`j : ℚ`) -/

private def j13NumList : List ℤ := [13, 746, 15145, 124852, 354536, 534820, 509366, 333580, 157118, 54340, 13832, 2548, 325, 26, 1]
private def g16List : List ℤ := [96889010407, 297196277118, 442929190480, 423929008752, 290777523070, 151223857230, 
   61576758128, 19997298270, 5228449493, 1103182350, 187066352, 25207230, 2644510, 208704, 11680, 
   414, 7]
private def qG16List : List ℤ := [815730721, -11067260273597450, -57134627158093089781540, 14707862025620036670494870448, 
   -17497792592981781816702107948534, 16336888847671754913639993030374534, 
   -7174296616179970626818531930786870536, 1400152820331432772148043857033670085326, 
   -120411145692910641029344156810390405160985, 1833092371067418423208442871591429162760526, 
   -1356675792044861756145403320085455351679312, -95250021264938643812471106974341951159837778, 
   -146887527660350416706261211264466032690482250, 
   2511946584111177907649642099306380500490838240, 
   13746932826747328899177385798261942100124059284, 
   12869172393543975943022590745162740410789659662, 
   -108403965359786214057684188891476447095681914589, 
   -159581518983659607882132938951446469670502587468, 
   3294653452875364606592787699571949540483307162208, 
   27006527657372208477114017652080547593297814668320, 
   122171914756846667007949365988174156798139227654832, 
   400041350534363912371169193059002129506413546732244, 
   1035162118430908654819856026710843411354039344075320, 
   2208343577828667507035456088926400562772576776858268, 
   3978941536175506683948415933012791617310874969950536, 
   6143784584954816901830816829840232733057840238813312, 
   8194798090728391235845685419054256284407168844821456, 
   9458335816498555700055450976484421164035811648830684, 
   9380470721242531760589639572770387488801210004996156, 
   7802891775277438794059055178448835038884841017402964, 
   5060615564497016102172694565847145941601112494512528, 
   1843476325023006409123914252974446727631034002203656, 
   -1090503845065782301438889506016219870984997475572187, 
   -3189106107120040019909059769863314289419729232517662, 
   -4243384688039158238829040685059690657156142309843388, 
   -4362511671418720923662859502880532423113887805865012, 
   -3843693863623954249504678829876277490506190013495718, 
   -3022680054523028675709443822748910947647854186460442, 
   -2167743434533138538873007318876908611064245549721928, 
   -1437804228484893787013026946741281683246049633454334, 
   -891697377913094808869182923279673957051879192140063, 
   -522123604005762859905314468180591340983689296593466, 
   -291294790366067396867997443993326091249410802968296, 
   -156140300117884555181687505348596699877516588374538, 
   -80941082371674738329951357580636867572595362760678, 
   -40716784761959351416902447596521890234697133058384, 
   -19857185303539985929074699400316192550018770324004, 
   -9333827273252629164716303974264846655127629055906, 
   -4182822757693377689183437574812362568706043427410, 
   -1757293027818288707370166638641953758342363100506, 
   -673667483097874701925769036711254530503723858340, 
   -223459977787292553009104644246435494949019730312, 
   -55010025262165108705435052414615803312549363254, 
   -1934291858861810021975238792173015476478072418, 
   9281473805188348083668611111036482502720605336, 
   8167398545753524399186508983194835939647047502, 
   5023183067987358448059598697372056220430327825, 
   2617845919819068193317115934155250782358452722, 
   1224466709183866867838389768617568716372945528, 527012776246770693263509910744149532734812342, 
   211442305750772541375573975247037085450750090, 79668719159228682579026982185053116149349852, 
   28318237153077150878559000540516601876065348, 9522248143924818931567384641580106021423282, 
   3034248390336101961435750872551495817932709, 917133205897648076190321798077100800158000, 
   263085694369199479720800033426305493348624, 71631086709794787142281505085140972739516, 
   18508938156887070141010130395540975477756, 4537094971888660389892744995455255247460, 
   1054510920780112221304207055086873575312, 232214822724746183969995266360678602184, 
   48407821797683982492439781381178320648, 9542928506146548065283633375865542980, 
   1776938041429861335014764356828456184, 312101997343783519320417235239906492, 
   51627549484474824756592986124365200, 8029017564429889941457385638096936, 
   1171575483332650136282972094433504, 160035539202385812309481404212796, 
   20411414580972882282764859329859, 2423533364265378831957982757662, 
   266967579104326144775164433044, 27175788142644722350076889200, 2544573343584395390011903782, 
   217970906766115148013510142, 16971828478254110354349680, 1191866903808470463924350, 
   74776166812622445663927, 4141701856087064400054, 199472265382102552952, 8187982068636167630, 
   278674531899790810, 7554395707119576, 153023621789276, 2060374466206, 13841287201]

private def hG16List : List ℤ :=
  let f := j13NumList
  let x := [0, 1]
  hAdd (hAdd (hAdd (hAdd (hAdd (hAdd (hAdd (hAdd
    (hScale 96889010407 (hPow f 8))
    (hScale (-17089359047245570392) (hMul (hPow f 7) x)))
    (hScale (-1146780416420546960425689072) (hMul (hPow f 6) (hPow x 2))))
    (hScale 3843108118112658073047710189982720 (hMul (hPow f 5) (hPow x 3))))
    (hScale (-73529520184264184331086006985987705600) (hMul (hPow f 4) (hPow x 4))))
    (hScale 912358562288406130103739662833908477696000 (hMul (hPow f 3) (hPow x 5))))
    (hScale (-5850460908371402634355152235968891552238080000) (hMul (hPow f 2) (hPow x 6))))
    (hScale 17175275661220983987186524132614739206710951936000 (hMul f (hPow x 7))))
    (hScale (-19608807670738683148015448013755522262119837859840000) (hPow x 8))

private lemma hG16_eq_mul : hTrim hG16List = hTrim (hMul qG16List g16List) := by decide +kernel

private lemma hEval_j13Num (t : ℂ) : hEval j13NumList t = j13Num t := by
  simp only [j13NumList, j13Num, hEval, Int.cast_ofNat]
  ring

private lemma hEval_g16 (t : ℂ) : hEval g16List t = g16T t := by
  simp only [g16List, g16T, hEval, Int.cast_ofNat]
  ring

theorem g16T_ne_zero_of_j13Num {j : ℚ} {t : ℂ} (ht : t ≠ 0)
    (hj : j13Num t = (j : ℂ) * t) : g16T t ≠ 0 := by
  intro hg0
  have hev := congrArg (fun l => hEval l t) hG16_eq_mul
  rw [hEval_trim, hEval_trim, hEval_mul, hEval_g16, hg0, mul_zero] at hev
  unfold hG16List at hev
  simp only [hEval_add, hEval_scale, hEval_mul, hEval_pow, hEval_j13Num] at hev
  have hx : hEval [0, 1] t = t := by simp [hEval]
  rw [hx, hj] at hev
  have hr8C : t ^ 8 * r8J (j : ℂ) = 0 := by
    unfold r8J
    push_cast at hev ⊢
    linear_combination hev
  have h0C : r8J (j : ℂ) = 0 := (mul_eq_zero.mp hr8C).resolve_left (pow_ne_zero 8 ht)
  have h0Q : r8J j = 0 := by
    have hc : ((r8J j : ℚ) : ℂ) = 0 := by simpa [r8J] using h0C
    exact_mod_cast hc
  exact r8J_ne_zero_rat j h0Q

/-! ## `U₈(u) = 0 ∧ L1s(u) * v + L0s(u) = 0` impossible for `j ∈ ℚ` -/

private def u8List : List ℤ := [159494683317767456145677823945, -1986957740156744241928172300, 9873535523894157031954960, 
   -25300159849043427439260, 36450442536218660170, -30481007237814692, 14590803840600, 
   -3693018420, 382725]
private def l1sList : List ℤ := [-30435294962487428, 24871002198120, 17460139008, -18188456, 3780]
private def l0sList : List ℤ := [5614815216432798519, -244698303411505723, -1083997824268658, 2271823795826, -1248671541, 215865]
private def aUList : List ℤ := [0, 0, 0, 1600658806095842592412304164319357952, -2616040931025445809629870253404160, 
   -767650541040233979724653318144, 3413913450346389856882618368, -1434178887639332320032768, 
   -772625370673145253888, 799750510671310848, -237608168878080, 24690355200]
private def bUList : List ℤ := [-31526149914685294076074244766048593361, 2747871514860424212579586984948848474, 
   -47704364735901898028627447180717725, 370290580817288449037406042632328, 
   -1563118881929609984419002071730, 3867542192968909086350728412, -5787009870250444352963186, 
   5311553186650009757016, -2987116268259269757, 1001907546960346, -184102425585, 14288400]
private def qU8List : List ℤ := [
   -119969947124352474909275125392721451997530575776272861478168285747083964713752124821129073264476043740655383146126278339418838588741555296156667719032894536958833538871791780589025041673889246506351391219371156991816428395365899247306874909349140991981731998223865158113977794671611685591061772952490005893639658035740672000, 
   82159671284706453176137096963254316621922496799724264433680995990326474355704879924333735852341481446842023539851149616584853556702226184392355185843643226489621886105554220083597744618504625085142374125223736308593813864414997093559657889732529257507919076192340261789536975457602161663565728233166306342279579806203904000, 
   -25941366587174561499912673276654259622225499352593446179173167137244188075941209102380831709710231452522118231796872838555559556055114297991672379232068950183885758980326927895448501877430262290863843448377817971085263188969653095496558864652793628951851822851639724978720920161961161569448528984404508509561677592657920000, 
   5012479064137521106818667769800134088385879304412445619110094221273664314554648358748194676725947972224682679296462227870099111499253033759065828487181700837929830837437942256876734790679423754977535826560189851234614062807465351560365710091151748501716089849075574127817044898887905588720300077276891557931890000684646400, 
   -663685510952836427575472243889746326295376567969025357896482325565206590864417005065841439860394336970170831999812484353851320204820820301464176784699810819442121850117963938012685066139556249617796972345083770363236212668607093073545091228719410074188012913320770547480771995640226146200184794746939509978382975841075200, 
   63930083408468643575167215004075463570034538190866165069563755624937540712187690382737452804460458300508267457692355753716722398634878386781986125969829982828048233560165805717004328508194467431476784931877258475795724753169366250380212755899848971834446241841135765338484510958362885226650413641484782509879788254003200, 
   -4645417735063659785271608490606217360832093258044894342825273863389158410483266552593834472992897096634291256408999834774115749190011633907151469257944433072913634014475571864618957542262040291048822317523539072906703590386619222660502710862004153391495318546477721399344296662693021745302818821861727067012311757619200, 
   260822804753370631241724503475858912268210822565316287919867402612240045621367343884392512247207929753858579504885590854877214074474186179442491382356871872668168308476814416144527905014494137581610149945463347808120003089596583214419474809010646424978836453861287136724270487923919623398651775919693217987300216012800, 
   -11511995753474350850280628744394529038845989674678006062314633376082863064097836473626843776617235715047199910374727072350265993308511076473508078835237355325261094217998027134138917697742193638168161123097521542315562686782638903284012516594944966958458375373392656388848750402772542315193139909802206270640734863360, 
   404912483176605620963946063348945321987078991768256531494697273738493334951290944135212415687914257177328760124526735182667346774875651486924925976228053248472347012042037152102773826069575958479607266304622645256283737179470091611266239432977573113131631688125098782196073116710665697434267607692229469226380820480, 
   -11488818018267363736239253944486844129159941289568081914628322265784873755991272046750765167102393311557377874915840149404795675179011021788979831909050932853867061525028458189905176704909223735213495730366371768637393286000263261945278557670637539818517255192326766955030984578395366621182813528680757041981030400, 
   266244403438190069291072020657758830949460037192968675938561805435281816615688097033902784781754576774382076929733024512322856743703210755828572701615415751926389218118867373289004639191913411684395035074356073768682321501034771216056029297336842459439679387500804621410253173612804868277040875607798628441128960, 
   -5109621774228170264124436059153059325523920553574844022523793731894611381513904122186173238799185872213242756764926528614196299747979018986673991966630489295225159801704281820185054601800645794944091503519242708561172513896571724982967493862004672979354889231271325231625602155462600098175776937804620732825600, 
   82515072241146885485317820308771760051375611242008970520009736838192015423632925297796526754949647852708963704936258063951562513753299455393667925714462769501923805175877996488521280801122748079910931341148701122573351372646798168679186608662280829140665237199528307281506893482882354471508666066172540616704, 
   -1141570467181385594690821484871761878459204133413510350964370549300939851598096663526144653797916511524476108729469746610490787185755674166689761271848717476788496730603487884690231013779154489903393736894711119352174432548343728186987039715428911791380734586416855396123909429039270770206323786272747814912, 
   13786559625553479143123180023321374238497764862442579587408019240685185709849905397418684487263774480494067293420475599376132652587469500061155199406553396373100685874682352470193344152657150071702786317886128845592953496399130899568743159510867122278114138134895016281769034929121232271565643889703387136, 
   -147967156762157562290883169016721417854867704560507835810244241634647892283829736799816354071393454794270209541290410623150746365961736491964756157222350863755689300992940548125545004147358521833119176989022925541208180319448235952581441074522619189506332160035280393540314448428515788603254766936522752, 
   1433203138419741779822292758748237867849845141101213127944651389796394727747978269073537418230021339742403555861870233791871337563836997427177361416371509909312004640749733294539313808390994553179589799191029592982864708771024167345891446368391471313435408138146443928179098894492285806006031798501376, 
   -12677412853376985620051491573460787201809860583105598905251434953603484142671246467041380210534740141714672898917961173854451209918930645126979999130064913343624437341225684291961551777428199219693223437901048941288237780898062139881001946625220666135557932519228690829471719001066708271328613367808, 
   103236734527197527899711983192704827041455504249204698119599395407519324002956037273420516017932339670344763766419287752476279682171208050585851801299346845619208174680487997362683646895165367840790323009111616224946190584763020591175234146204366158992784831095273438420445448441854929269082292224, 
   -777618290784460641684022495742049507737063065808253794097849350384621956718920968173016794676575852425171980564987841893295925951149326815566414686408210276999556836315991321739190816267323839580672638434820375943632702039991754820403942883559041899640253297217881688771169186101107516929736704, 
   5431360239959111665940600860857861058298283100033869611362921297713139436161238071546554986894463551618051737100702912397002150453241323340850810967390055343464430920256424036234798844076338487798213891170567843025687495589831270388801407859530903911777589024617516574611482639108791058038784, 
   -35233815933222219206897370882776955858246708680226866318565532032344066635006966570443803517439908224871813337001716307319235565806719895693969176687196491501541841808789839173402325158685615917825352565416756601879321350668238404992214020518100327343343218245018610363913708346810833043456, 
   212626799236270173045254390222427151919496317971517505711236582596362416161697348820447161293263112213407435083117667074630948706253998759659209095025264639842025951939268205023577537635890395601105275492044047660291097027390982488034264142144420904901179092850106764472422000099604824064, 
   -1195757057762650816628217476117230610366438832231427735426613791955031484817622086983309130119774266786160680662672386515061091928242383133468110548156414317068003904319930465852229608416827236774823957160828418426153837469299503509323403857157718704454014213457155019753627700877590528, 
   6277068476701637668792603207633737575494492849388658008924274168771150010511345678433343661715847524761126416910560005576838920621003557295637517417841834815674643988308810092026013672163696023184958290449544493587396950581082140906220427483270834882641004720230415720287339265654784, 
   -30803637658221312823177873974774446641472797389658434950932175608165646652627241683451367005199592935759924332819578696300151770267932773459128995997964732076413588567672437217580263590223923999000473433482350078595897818593277949854899549391550841668641535357241119319059135987712, 
   141511882943494129545931394703686128286675721706330549785892711252539867024640273671492469884264543827514701571666931268905135066031415028985821714065013587750852219769511247166232002819762998178210713435116309994725339021080962320757148975001940333233320995989562220845188775936, 
   -609461062777542178913357135101247949835814441535961636664964078988462469421911096064594158724349930974277056403684495876322710796706411925687414585212017400729740707322804623439987487153686637416475030814901484759926535495174302181636471581317751082451211861602124749086916608, 
   2463691671163869248032906096742545077329885973330386803921977490570739358091048866998930698754563120993275904558733449217129546172154678066294166467859248562109055481726877123695006395063936145084620412276484086495984969258203552586934419215814554363232828469495101229367296, 
   -9353187050732806254112008884428346099551315058532204803477783545037451122943517030828800881006374885161804175880676131456682295920638953233012752434372119268431117273501667572100541743953861783752317919025215630103374043580955123964849512570416365860323195250767489400832, 
   33332020624042789867599626154688498601729736601468900046583131432591730962631166729944992336301329796365044944989980494456765643429992496250051781336598768884701238909975215034807167945064010479822391239037423671724759815227786646316849732556902503211132421570901835776, 
   -111322784981948007492057720935992712775523577388774175164247066519830646259820510992862832808960396788058311608986789846466019791978157961135982058930519917435145791451946457485550314253189529410456178312105542275030263949236510252613565272653079796985443940753735680, 
   347532068444554049863936372196422116429175903643160866933477084464412798837255419955299952696834149808928939532332007905429763888628518086890064968807183104778896183283489038242311157091422408234812938846634595331999771325162428853728038723145857617724106189307904, 
   -1010900076516874305904719230975063960734865792160296729654759071464840108746619884597923810872223263201437956915426108509432343745304874749421831777974924400547560495835595980556612027048290970333159677944444820043345700283524178623267205492022777421985073856512, 
   2730717606545089729013112443699397207180715469091879360736982222884211745515253540650295572713690959986690590248577167484120987276253759958928252637297108560434515282683101642656718246746731639886965642835696211589720293569964085091238686503916062654001577984, 
   -6828976926502419215931224203383312468119473888785137567184702564703027731386871008058445652341177996541504090920191779847563828353015073943458472781854573550765341296530796213892284636359516031367832545960880859705182003839754586633585691761672052900102144, 
   15769305306495355720464022584079115861322807151653325645196197001540419034637282266231062895030466372487063135181286092959278461125084853251414453984271672911254905173553499860663345971760648438020731631438541454772366856337334477069390899905442229518336, 
   -33556920162830545763201365611726697125281878273572028689824874339942244546338090809359589045589195041905796054924315832100676335779369877947414009068592900526816925466610930230672873607887535603740600630815491651367821269069212690867217928891448426496, 
   65716387643144170983148267709582628820874038183571069277371639642089848012738126365919883370579412205448315624992109460153814270367001673455848955042718482648523082302001174187065264822522381871610061006686936174694748729459474246155836407341383680, 
   -118344656669854809833877436980825846071004667649642268269716672603482426669740266497247672959481005158185024432925717907778267768613828801733030018857001442027458020637617045428260146384530318528700471619468031610628460683774951831913261418151936, 
   195920718514902280923129200204150708325769150747397164915923578566523112027734718861960610867767119487869150279127333166277014750545640668078897708718262596395343820872358339172504150827033256629643163171072149256044678845209742055794911739904, 
   -298200510609958357681690514270283099855368066804479092403927749782908583739621419025770431497982967582279311937000616247032687679895693703425486746594822578388024669823657613148818696147182780020849564206680806114175351651560702225107910656, 
   417439732850893893368512894540882516964688771847560357441973752155344617549657155037954812292569645085172346857670982491033845539562824024204373780012866764878005614414960599233285451293642484401947201617342635969503920639767015522828288, 
   -537748687444518427284065382651824355609592296546536995484745404968493027450845076850854269118336827168270574851809260388708547005376595668180234074548481704220689192276245170602795155128948236706471774277021385902523150184323783589888, 
   637905304238574273848165392212218344912510249195308959570636460605470226451874846140401982059180092318870650751518919426394549404394754691503423257681664646769899914560265121313824721029423418607942902941983920789394458964790345728, 
   -697327556325714474699863607158526660776212391042900268362920411809509223317344349455114568029178998295529750658979605230337792608596463812335200292895592805905225490639284514767888218200761787823375321138507433962735909713477632, 
   702965350443313745757601374125836194981558274893174039697596401580205654250372061451452023585092197430948443695715161892177315353269763711729025087011037662739330125083290654731085674901646354110592747298272553555519185354752, 
   -653949396000553004434136769385730277932163641056633055543947879902991459481386636567946152541405158302511517509217881904056588362050137620111329607598412834536347903550899935876785644238536461006812036656426400567825268736, 
   561740369287886075913997279726938048540501942054511969372800415963483573639629883796397107916437226232533510322723906312628362831401846058979718914679646015369579378972767484597723997624994785261855137323862393456951296, 
   -445798367617621317629308886754944262345051796184906141844015998795102260464925866989682769103603146507597731672220996946911695245461681928286722048664371094656279213253033444496851843772401536778723165533605032099840, 
   326992106418019740990943705799482277013525631233089662254039813376609349946009785246350764011010934207137582504213848783866678061353397459123839595151647523523317338289949317884101728194971174456827369436659843072, 
   -221750816263463042032770692967621098167072723567662037834578431366810158664697766365486079248911251458732669310546079487969086478997379081344950250311895077988289488292385721011705226769957108456610164178419712, 
   139059015194505695607990910373952319200644751120071922130419215171633523424359762331626402802651065285260502969376454306339322140239134542169773784012429418837644540674739263292309066689458847587533066338304, 
   -80640817984757457676692279915395876964373012432216030675419258789292058343184264691445440673617450712238179707951710162153197891587053327007027531745545870130920985950927023891607870789855933343555649536, 
   43239747593089242674677509856480137676363323176247227332714018859363872660514180438661199619932719483019474673941749079023028038896622909211957780549896531658753686478794574740212036832441453118488576, 
   -21432092052127406620601452984460896118428666228397110216160262121855216717318091956260731654787465380482501466864901990457582009556821611545735330244198303397438225125277530417291476352184627494912, 
   9815332227862218571589758481499112140101233672030977226088432971885765167199081474420155198531750187628707336218554291545718262401648182563790827620633798973333659681672531134857889911171710976, 
   -4150778681886336584154441029617257995267635442841313848945001808713650220152083926239597701838516313017864002225114320203455585815134325929090233938236588544079605508679611446315957862006784, 
   1619480800744605280786197165135425971855031722631476629690136449661182985533255370906106405649019038768445990414711735389627440971871587261455819209799648951427665264691397655194027163648, 
   -582351675405431840679145621534194791953946880833394789198226201937374294232448753426936451891040985526057277291631328886224472893289125802012729765116435805895634894585797042178621440, 
   192749763607299635930792399770421918399515428503398388815880901202611237835870256343855293916555461664517675418832849797481238493037805978536528166471369517245971636691806462148608, 
   -58629846427979143074027373559938065029212061560822221075000521312426595128134483017390602531757822150425431386979285976199557522566877323082400784288304906798829634180060545024, 
   16358511267684746462951666227466297715300296324444135270196699130252778487347743858655013825909075505216774158763202792041730489508749228920104157702918133934292374078357504, 
   -4177340848726224194223293294037100789193700542057033189744729038039013397601231467647687442422854226263517902818736840065870791378071343227604330050312628301747003064320, 
   973736316316791557911104871078076620859495630172444457178485903265008952063897950928054064237468709624465249843678493266310972094053056902210087075544281030070370304, 
   -206545140154071089768929898444597262589359178304781791989720152992491689117727064096416535247025337147293981517620383647396730537828317701008661921981003726848000, 
   39721064426847175383893889464349321401225589480111424249887992040611917662642802885601117752256079442612912320691632121788833178927210358858288743523024896000, 
   -6895426184861088180715732264605739363188106260637887011713502938971463326292781590366476489658815791199264489319108747528581080621298977032255391662080000, 
   1074908514720228024723095448501098095109294959539421256067685943652446164290017724995492607903753923412864308319363061225073506981902382592006553600000, 
   -149530344510614943945498899947764357792360032218861950875266948857430216032508329165355235466081690122165643522649480620252914978193543895449600000, 
   18421519713925631638810949938935599218954277614174603997021049159631907963732327370307705630787284785464526623291348327538117277463347200000000, 
   -1991048943560318193304495574092508145171976406450851046513101371348055249019343639575509007943385387247218533303014281267618126233600000000, 
   186587751723719978832750419882826605600808117156019950774216395130819279704608916325772492621237429758924329792799232610009088000000000, 
   -14933515955802974111549563420853580682325829849650438338259045662110298583749467303642000159305518003771094224888355880960000000000, 
   1000529534777235027477848497905520414670276094619362412184133334279324895448270946246210997780250175149537618485575680000000000, 
   -54589885029006285826675463548772062561982266909374482174728564081729173875351189675997099426080915206271139840000000000000, 
   2329884529847541100379251933086249783084343361308881540920796837630185509171994138266842229313216383549440000000000000, 
   -72965359875509760546078233589705975419954444858463607254566792160617978322268495782025757203837747200000000000000, 
   1491249515111309743047861604015220725057072798574220505097874475987222108106669198948595400704000000000000000, 
   -14925709027557669919590804196984733520336770814353172983809688280191705579067819266408448000000000000000]
private def aULList : List ℤ := [-1999006502443815936178599559231598856332196, -128179227088663944362757896854907544300, 
   1036109934837300659187901435457095492, -280660565166670929736648943671860]
private def bULList : List ℤ := [-10683264553358925297454341874391851572336469800780855249, 
   121102622654886789609434371591192340149228781309238015, 
   -541867877123714038533137740400867240352905700394029, 
   1184089556904829829132616132184356148370095999523, 
   -1350032414073599093794026162630596526909142819, 811094493865192382522825846997893336542605, 
   -242373174541331458358268286077394246815, 28416882223125431635835705546775825]

private def hU8List : List ℤ :=
  hAdd (hAdd (hAdd (hAdd (hAdd (hAdd (hAdd (hAdd
    (hScale 96889010407 (hPow aUList 8))
    (hScale (-17089359047245570392) (hMul (hPow aUList 7) bUList)))
    (hScale (-1146780416420546960425689072) (hMul (hPow aUList 6) (hPow bUList 2))))
    (hScale 3843108118112658073047710189982720 (hMul (hPow aUList 5) (hPow bUList 3))))
    (hScale (-73529520184264184331086006985987705600) (hMul (hPow aUList 4) (hPow bUList 4))))
    (hScale 912358562288406130103739662833908477696000 (hMul (hPow aUList 3) (hPow bUList 5))))
    (hScale (-5850460908371402634355152235968891552238080000) (hMul (hPow aUList 2) (hPow bUList 6))))
    (hScale 17175275661220983987186524132614739206710951936000 (hMul aUList (hPow bUList 7))))
    (hScale (-19608807670738683148015448013755522262119837859840000) (hPow bUList 8))

private lemma hU8_eq_mul : hTrim hU8List = hTrim (hMul qU8List u8List) := by decide +kernel
private lemma bezout_UL_eq : hTrim (hAdd (hMul aULList u8List) (hMul bULList l1sList)) = [6317398786331042406667058531355574966310999555316656740994968927076352] := by decide +kernel

private lemma hEval_u8 (u : ℂ) : hEval u8List u = u8U u := by
  simp only [u8List, u8U, hEval, Int.cast_ofNat, Int.cast_neg]; ring
private lemma hEval_l1s (u : ℂ) : hEval l1sList u = l1sU u := by
  simp only [l1sList, l1sU, hEval, Int.cast_ofNat, Int.cast_neg]; ring
private lemma hEval_aU (u : ℂ) : hEval aUList u = 1728 * u ^ 3 * l1sU u ^ 2 := by
  simp only [aUList, l1sU, hEval, Int.cast_ofNat, Int.cast_neg, Int.cast_zero]; ring
private lemma hEval_bU (u : ℂ) : hEval bUList u = u ^ 3 * l1sU u ^ 2 - l0sU u ^ 2 := by
  simp only [bUList, l1sU, l0sU, hEval, Int.cast_ofNat, Int.cast_neg]; ring

theorem u8_and_lin_impossible {j : ℚ} {u v : ℂ} (huv : u ^ 3 ≠ v ^ 2)
    (hj : 1728 * u ^ 3 = (j : ℂ) * (u ^ 3 - v ^ 2))
    (hU8 : u8U u = 0) (hLin : l1sU u * v + l0sU u = 0) : False := by
  have hL1_ne : l1sU u ≠ 0 := by
    intro h0
    have hb := congrArg (fun l => hEval l u) bezout_UL_eq
    rw [hEval_trim, hEval_add, hEval_mul, hEval_mul, hEval_u8, hEval_l1s, hU8, h0] at hb
    simp [hEval] at hb
  have hv : v = -(l0sU u) / l1sU u := by
    field_simp [hL1_ne]; linear_combination hLin
  have hBu_ne : u ^ 3 * l1sU u ^ 2 - l0sU u ^ 2 ≠ 0 := by
    intro h0
    apply huv
    rw [hv]; field_simp [hL1_ne]; linear_combination h0
  have hAu_eq : 1728 * u ^ 3 * l1sU u ^ 2 = (j : ℂ) * (u ^ 3 * l1sU u ^ 2 - l0sU u ^ 2) := by
    have h1 := congrArg (· * l1sU u ^ 2) hj
    have hv2 : v ^ 2 * l1sU u ^ 2 = l0sU u ^ 2 := by rw [hv]; field_simp [hL1_ne]
    linear_combination h1 - (j : ℂ) * hv2
  have hev := congrArg (fun l => hEval l u) hU8_eq_mul
  rw [hEval_trim, hEval_trim, hEval_mul, hEval_u8, hU8, mul_zero] at hev
  unfold hU8List at hev
  simp only [hEval_add, hEval_scale, hEval_mul, hEval_pow, hEval_aU, hEval_bU] at hev
  rw [hAu_eq] at hev
  have hr8C : (u ^ 3 * l1sU u ^ 2 - l0sU u ^ 2) ^ 8 * r8J (j : ℂ) = 0 := by
    unfold r8J
    push_cast at hev ⊢
    linear_combination hev
  have h0C : r8J (j : ℂ) = 0 := (mul_eq_zero.mp hr8C).resolve_left (pow_ne_zero 8 hBu_ne)
  have h0Q : r8J j = 0 := by
    have hc : ((r8J j : ℚ) : ℂ) = 0 := by simpa [r8J] using h0C
    exact_mod_cast hc
  exact r8J_ne_zero_rat j h0Q

/-! ## PRS identities `A_fin * P1 + B_fin * P2 = 685464 * P_uv` and `u = 169` case -/

def aFinC (k : Fin 6) (u v : ℂ) : ℂ :=
  match k with
  | 0 => 6169176*u ^ 5*v + 160398576*u ^ 5 + 173394*u ^ 4*v ^ 2 + 46699891173*u ^ 4*v - 191445725367*u ^ 4 - 507*u ^ 3*v ^ 3 + 4053831899*u ^ 3*v ^ 2 + 26773879936999*u ^ 3*v + 527817747292329*u ^ 3 + 104216385*u ^ 2*v ^ 3 + 3239352833067*u ^ 2*v ^ 2 - 2291357413252323*u ^ 2*v + 29296445961322839*u ^ 2 + 685464*u*v ^ 4 + 134414435103*u*v ^ 3 + 61419064170321*u*v ^ 2 - 121035757947158379*u*v + 3646313408264133867*u + 1939634632*v ^ 4 + 4698546204443*v ^ 3 - 28273260234819561*v ^ 2 + 1859606558306188458*v + 20269613633579939772
  | 1 => 10855377*u ^ 5*v + 90224199*u ^ 5 + 367848*u ^ 4*v ^ 2 + 47149898289*u ^ 4*v + 1910127605997*u ^ 4 + 2106*u ^ 3*v ^ 3 + 4451974436*u ^ 3*v ^ 2 + 22650399756816*u ^ 3*v + 555696976143946*u ^ 3 + 117322842*u ^ 2*v ^ 3 + 2871388474812*u ^ 2*v ^ 2 - 2546469854668584*u ^ 2*v - 101626247304262122*u ^ 2 + 843648*u*v ^ 4 + 129493231998*u*v ^ 3 - 28449926613732*u*v ^ 2 - 88893499138596633*u*v - 7566123037781072193*u + 1877257408*v ^ 4 + 575654894958*v ^ 3 - 24431281925479780*v ^ 2 - 868575911451214161*v + 88909896165475644909
  | 2 => 6881004*u ^ 5*v + 942341634*u ^ 5 + 247806*u ^ 4*v ^ 2 + 21877868805*u ^ 4*v + 5246591751921*u ^ 4 + 1977*u ^ 3*v ^ 3 + 2210351169*u ^ 3*v ^ 2 + 9839792849939*u ^ 3*v + 3081275151316999*u ^ 3 + 59488845*u ^ 2*v ^ 3 + 1237491722025*u ^ 2*v ^ 2 - 903770090525367*u ^ 2*v - 271496170253059167*u ^ 2 + 450216*u*v ^ 4 + 59246795595*u*v ^ 3 - 20704563417837*u*v ^ 2 - 31557876661613835*u*v - 11800317027940769133*u + 864370104*v ^ 4 - 706611049937*v ^ 3 - 10318845973389499*v ^ 2 - 2781651575113496514*v + 85685184905587927218
  | 3 => 2336256*u ^ 5*v + 982441278*u ^ 5 + 87048*u ^ 4*v ^ 2 + 5560226919*u ^ 4*v + 3810278197791*u ^ 4 + 807*u ^ 3*v ^ 3 + 607833005*u ^ 3*v ^ 2 + 2539427656181*u ^ 3*v + 1653951953708691*u ^ 3 + 16690947*u ^ 2*v ^ 3 + 297395668089*u ^ 2*v ^ 2 - 145722951730161*u ^ 2*v - 219881950904793567*u ^ 2 + 131976*u*v ^ 4 + 15158950677*u*v ^ 3 - 5853495408345*u*v ^ 2 - 14482999578180393*u*v - 6501214163002710645*u + 221861848*v ^ 4 - 463021306943*v ^ 3 - 2883161894030613*v ^ 2 - 1842272782975062594*v + 38696535118652612292
  | 4 => 424359*u ^ 5*v + 451120995*u ^ 5 + 16146*u ^ 4*v ^ 2 + 782885571*u ^ 4*v + 1094271387963*u ^ 4 + 162*u ^ 3*v ^ 3 + 92607944*u ^ 3*v ^ 2 + 401995960756*u ^ 3*v + 416778034357646*u ^ 3 + 2590770*u ^ 2*v ^ 3 + 40754604852*u ^ 2*v ^ 2 - 1027820708460*u ^ 2*v - 66399542599070850*u ^ 2 + 21216*u*v ^ 4 + 2184059670*u*v ^ 3 - 281615344296*u*v ^ 2 - 4106390896706163*u*v - 1634616950278389441*u + 31988320*v ^ 4 - 98515171690*v ^ 3 - 513745576624358*v ^ 2 - 503588109922426815*v + 8752787705409519447
  | 5 => 36504*u ^ 5*v + 80199288*u ^ 5 + 1404*u ^ 4*v ^ 2 + 47725431*u ^ 4*v + 98075932071*u ^ 4 + 15*u ^ 3*v ^ 3 + 6413043*u ^ 3*v ^ 2 + 29564205125*u ^ 3*v + 34157092480433*u ^ 3 + 183027*u ^ 2*v ^ 3 + 2389270455*u ^ 2*v ^ 2 - 124806800313*u ^ 2*v - 9865842969173685*u ^ 2 + 1560*u*v ^ 4 + 141119901*u*v ^ 3 - 16753854039*u*v ^ 2 - 788688431868129*u*v - 191719942472896149*u + 2056392*v ^ 4 - 11231984543*v ^ 3 - 64252661701007*v ^ 2 - 64722080470252218*v + 921346074253633626

def bFinC (k : Fin 4) (u v : ℂ) : ℂ :=
  match k with
  | 0 => -474552*u ^ 6 - 13338*u ^ 5*v - 3591231579*u ^ 5 + 39*u ^ 4*v ^ 2 - 311811422*u ^ 4*v - 2055409730088*u ^ 4 - 8016684*u ^ 3*v ^ 2 - 248824231708*u ^ 3*v + 181488665192406*u ^ 3 - 52728*u ^ 2*v ^ 3 - 10330799310*u ^ 2*v ^ 2 - 4307811189084*u ^ 2*v + 9967168960682700*u ^ 2 - 149149936*u*v ^ 3 - 346893109212*u*v ^ 2 + 2202321220785894*u*v - 95126081555089923*u + 193072360*v ^ 3 + 795337452975*v ^ 2 + 3731277940385034*v + 992218849196220828
  | 1 => -652509*u ^ 6 - 23166*u ^ 5*v - 2236240617*u ^ 5 - 177*u ^ 4*v ^ 2 - 222270490*u ^ 4*v - 871774800299*u ^ 4 - 5942040*u ^ 3*v ^ 2 - 118910296180*u ^ 3*v + 171863042684606*u ^ 3 - 44616*u ^ 2*v ^ 3 - 5831756346*u ^ 2*v ^ 2 + 8834740199532*u ^ 2*v - 923514036896451*u ^ 2 - 86016944*u*v ^ 3 + 288836250560*u*v ^ 2 + 1110100203364386*u*v - 203462177374626573*u + 2741627512*v ^ 3 + 5927915149507*v ^ 2 - 47818423633695234*v + 1240273561495276035
  | 2 => -241839*u ^ 6 - 9126*u ^ 5*v - 526522035*u ^ 5 - 87*u ^ 4*v ^ 2 - 59956130*u ^ 4*v - 143708584357*u ^ 4 - 1671072*u ^ 3*v ^ 2 - 21619648804*u ^ 3*v + 58890863671874*u ^ 3 - 13416*u ^ 2*v ^ 3 - 1310093070*u ^ 2*v ^ 2 + 4922244667548*u ^ 2*v - 1999637424269745*u ^ 2 - 20493616*u*v ^ 3 + 218210381272*u*v ^ 2 + 205324316860026*u*v - 85900039846587447*u + 2278253848*v ^ 3 + 10604499373*v ^ 2 - 24204918281863722*v + 460673037126816813
  | 3 => -36504*u ^ 6 - 1404*u ^ 5*v - 38471667*u ^ 5 - 15*u ^ 4*v ^ 2 - 6142812*u ^ 4*v - 8002849322*u ^ 4 - 180492*u ^ 3*v ^ 2 - 908925264*u ^ 3*v + 7118066271446*u ^ 3 - 1560*u ^ 2*v ^ 3 - 106761018*u ^ 2*v ^ 2 + 655094517480*u ^ 2*v - 671646572288328*u ^ 2 - 1792752*u*v ^ 3 + 39019923956*u*v ^ 2 - 24305512562916*u*v - 15167053414735131*u + 347530248*v ^ 3 - 2661729342623*v ^ 2 - 5010880461727452*v + 70872774942587202

set_option maxHeartbeats 1600000 in
theorem prs_bezout_identity (u v t : ℂ) :
    (aFinC 0 u v + aFinC 1 u v * t + aFinC 2 u v * t ^ 2 + aFinC 3 u v * t ^ 3 +
      aFinC 4 u v * t ^ 4 + aFinC 5 u v * t ^ 5) * p1UT u t +
    (bFinC 0 u v + bFinC 1 u v * t + bFinC 2 u v * t ^ 2 + bFinC 3 u v * t ^ 3) * p2VT v t =
      685464 * pUV u v := by
  unfold aFinC bFinC p1UT p2VT pUV
  ring

private def k1U (u : ℂ) : ℂ := 2759702400*u ^ 11 - 21647391816960*u ^ 10 + 52549059033933696*u ^ 9 - 34924609991865185280*u ^ 8 - 24746229103892757537024*u ^ 7 + 15358662854949445264556544*u ^ 6 + 27140972963585666441657826048*u ^ 5 - 18463974841972659335620993612800*u ^ 4 + 1717580910914641339500549769525632*u ^ 3 + 378881698309333787258857358467461888*u ^ 2 - 8228972495923696556013979844885295744*u + 111755325710575212466856557733957007360
private def k0U (u : ℂ) : ℂ := 58298713200*u ^ 12 - 642527823712320*u ^ 11 + 2061483070930204896*u ^ 10 - 2265649390036474398528*u ^ 9 - 123546312227367660504432*u ^ 8 + 1383310846049088663187718016*u ^ 7 - 334977792686306449493965953984*u ^ 6 - 181680815953832524649643825590400*u ^ 5 + 50974541998630164823611338396117136*u ^ 4 + 273575855883471492286083355226984640*u ^ 3 - 12299026793751664383080491155236052768*u ^ 2 - 100306495331272772988230731686971869248*u + 11603807536749515925050855433010731473520
private def k1List : List ℤ := [111755325710575212466856557733957007360, -8228972495923696556013979844885295744, 
   378881698309333787258857358467461888, 1717580910914641339500549769525632, 
   -18463974841972659335620993612800, 27140972963585666441657826048, 15358662854949445264556544, 
   -24746229103892757537024, -34924609991865185280, 52549059033933696, -21647391816960, 2759702400]
private def k0List : List ℤ := [11603807536749515925050855433010731473520, -100306495331272772988230731686971869248, 
   -12299026793751664383080491155236052768, 273575855883471492286083355226984640, 
   50974541998630164823611338396117136, -181680815953832524649643825590400, 
   -334977792686306449493965953984, 1383310846049088663187718016, -123546312227367660504432, 
   -2265649390036474398528, 2061483070930204896, -642527823712320, 58298713200]
private def aKUList : List ℤ := [
   233972517362942743232461676653587148345315512893440659337114488313125577108712340829031290701690302301691590, 
   -2110505430133890039617123456783678628832641819839531358112084290322997317053057427505553150741061351819495, 
   7232813219135060469309935226410439505584171981869590074799782254719106227084973952316284593224539809760, 
   -12265927947654778777731435876866826883827398989064706375717888732077589586772669513184276259005787905, 
   11331050279672314890268530757286828013754826712566206515671656444429760612464176968060284659324542, 
   -5784706889532382302814413878934235950995044220104464969720677485402266629726660791561993278825, 
   1529199040164741421805934130063191134247928008478970524097270923117304616823583795357607420, 
   -163403692318328278737350670820021617166126389478037215568837051399013406108658511168975]
private def bKUList : List ℤ := [
   -142357094990200066393893575647042869375708279125038209957185446843820969476756150419725094743792943147733009523625984, 
   11776919839020007548760819274098378256644712114000372090119675327269931910105668688221858510446872800363595876982528, 
   -514234642186422895046928076638167515684396819168998548348733756826897748967487785486116436523069194680094998352768, 
   -4282208196617458083303766729936918804106764086414181394858924059194726565127026358218681740714677467230142133760, 
   12378706594097583624461837282136475937110482771253363918884824096531149482073247551557544825300143590351797248, 
   2711011931023472306897194287764136177565433075149894469280873868744727930298198593917878316199504791209984, 
   -13225425949440385534424259542078609085750925256970395855585096167034326595300666768663637736035019233024, 
   -9137071364077405775526816035896794979358451364851912648804326264922767383273001321072685740127644160, 
   19847000478814468336567823443389617889866015407381542019970462479306356699891312826521704733751296, 
   -8899603355675980950180090253904468254246246550312312082802053930622701310342129979294973576960, 
   1178249557410025775215456570392902540845882019062967015728361031954486000314166971202422400]
private def qKLList : List ℤ := [6148485880449436234440899520, -405500495209942059583888128, 17438648831985254947407360, 
   -165838629788364712787712, 496273471791938984832, -269273520206975232, 291843854555136, 
   -2633388176640, 980740800]

private lemma bezout_KU_eq : hTrim (hAdd (hMul aKUList k1List) (hMul bKUList u8List)) = [3442475101719580827516129167262217911934983909604548511583797314623422066382886164393984929683145741877108022019564481336483435714410846900715520] := by decide +kernel
private lemma kl_div_u8_eq :
    hTrim (hAdd (hMul k1List l0sList) (hScale (-1) (hMul k0List l1sList))) = hTrim (hMul qKLList u8List) := by
  decide +kernel

private lemma hEval_k1 (u : ℂ) : hEval k1List u = k1U u := by
  simp only [k1List, k1U, hEval, Int.cast_ofNat, Int.cast_neg]; ring
private lemma hEval_k0 (u : ℂ) : hEval k0List u = k0U u := by
  simp only [k0List, k0U, hEval, Int.cast_ofNat, Int.cast_neg]; ring
private lemma hEval_l0s (u : ℂ) : hEval l0sList u = l0sU u := by
  simp only [l0sList, l0sU, hEval, Int.cast_ofNat, Int.cast_neg]; ring

private lemma det_fin4 (A : Matrix (Fin 4) (Fin 4) ℂ) :
    A.det =
      A 0 0 * (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) +
        A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1)) -
      A 0 1 * (A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
        A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)) +
      A 0 2 * (A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) - A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
        A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) -
      A 0 3 * (A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1) - A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0) +
        A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove]
  ring

set_option maxHeartbeats 1200000 in
/-- If all four `bFinC k u v` vanish and `u ≠ 169`, then `u8U u = 0` and `l1sU u * v + l0sU u = 0`. -/
theorem bFin_all_zero_implies_u8_lin {u v : ℂ} (hu : u ≠ 169)
    (hb0 : bFinC 0 u v = 0) (hb1 : bFinC 1 u v = 0)
    (hb2 : bFinC 2 u v = 0) (hb3 : bFinC 3 u v = 0) :
    u8U u = 0 ∧ l1sU u * v + l0sU u = 0 := by
  let m00 : ℂ := -474552*u ^ 6 - 3591231579*u ^ 5 - 2055409730088*u ^ 4 + 181488665192406*u ^ 3 + 9967168960682700*u ^ 2 - 95126081555089923*u + 992218849196220828
  let m01 : ℂ := -13338*u ^ 5 - 311811422*u ^ 4 - 248824231708*u ^ 3 - 4307811189084*u ^ 2 + 2202321220785894*u + 3731277940385034
  let m02 : ℂ := 39*u ^ 4 - 8016684*u ^ 3 - 10330799310*u ^ 2 - 346893109212*u + 795337452975
  let m03 : ℂ := -52728*u ^ 2 - 149149936*u + 193072360
  let m10 : ℂ := -652509*u ^ 6 - 2236240617*u ^ 5 - 871774800299*u ^ 4 + 171863042684606*u ^ 3 - 923514036896451*u ^ 2 - 203462177374626573*u + 1240273561495276035
  let m11 : ℂ := -23166*u ^ 5 - 222270490*u ^ 4 - 118910296180*u ^ 3 + 8834740199532*u ^ 2 + 1110100203364386*u - 47818423633695234
  let m12 : ℂ := -177*u ^ 4 - 5942040*u ^ 3 - 5831756346*u ^ 2 + 288836250560*u + 5927915149507
  let m13 : ℂ := -44616*u ^ 2 - 86016944*u + 2741627512
  let m20 : ℂ := -241839*u ^ 6 - 526522035*u ^ 5 - 143708584357*u ^ 4 + 58890863671874*u ^ 3 - 1999637424269745*u ^ 2 - 85900039846587447*u + 460673037126816813
  let m21 : ℂ := -9126*u ^ 5 - 59956130*u ^ 4 - 21619648804*u ^ 3 + 4922244667548*u ^ 2 + 205324316860026*u - 24204918281863722
  let m22 : ℂ := -87*u ^ 4 - 1671072*u ^ 3 - 1310093070*u ^ 2 + 218210381272*u + 10604499373
  let m23 : ℂ := -13416*u ^ 2 - 20493616*u + 2278253848
  let m30 : ℂ := -36504*u ^ 6 - 38471667*u ^ 5 - 8002849322*u ^ 4 + 7118066271446*u ^ 3 - 671646572288328*u ^ 2 - 15167053414735131*u + 70872774942587202
  let m31 : ℂ := -1404*u ^ 5 - 6142812*u ^ 4 - 908925264*u ^ 3 + 655094517480*u ^ 2 - 24305512562916*u - 5010880461727452
  let m32 : ℂ := -15*u ^ 4 - 180492*u ^ 3 - 106761018*u ^ 2 + 39019923956*u - 2661729342623
  let m33 : ℂ := -1560*u ^ 2 - 1792752*u + 347530248
  let M : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j =>
    match i, j with
    | 0, 0 => m00 | 0, 1 => m01 | 0, 2 => m02 | 0, 3 => m03
    | 1, 0 => m10 | 1, 1 => m11 | 1, 2 => m12 | 1, 3 => m13
    | 2, 0 => m20 | 2, 1 => m21 | 2, 2 => m22 | 2, 3 => m23
    | 3, 0 => m30 | 3, 1 => m31 | 3, 2 => m32 | 3, 3 => m33
  have hMv : M *ᵥ ![1, v, v ^ 2, v ^ 3] = 0 := by
    ext i
    fin_cases i
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      change m00 * 1 + m01 * v + m02 * v ^ 2 + m03 * v ^ 3 = 0
      rw [← hb0]; unfold bFinC; dsimp only [m00, m01, m02, m03]; ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      change m10 * 1 + m11 * v + m12 * v ^ 2 + m13 * v ^ 3 = 0
      rw [← hb1]; unfold bFinC; dsimp only [m10, m11, m12, m13]; ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      change m20 * 1 + m21 * v + m22 * v ^ 2 + m23 * v ^ 3 = 0
      rw [← hb2]; unfold bFinC; dsimp only [m20, m21, m22, m23]; ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      change m30 * 1 + m31 * v + m32 * v ^ 2 + m33 * v ^ 3 = 0
      rw [← hb3]; unfold bFinC; dsimp only [m30, m31, m32, m33]; ring
  have hdet_eq : M.det = 8225568 * (u - 169) ^ 9 * u8U u := by
    rw [det_fin4]
    change m00 * (m11 * (m22 * m33 - m23 * m32) - m12 * (m21 * m33 - m23 * m31) +
        m13 * (m21 * m32 - m22 * m31)) -
      m01 * (m10 * (m22 * m33 - m23 * m32) - m12 * (m20 * m33 - m23 * m30) +
        m13 * (m20 * m32 - m22 * m30)) +
      m02 * (m10 * (m21 * m33 - m23 * m31) - m11 * (m20 * m33 - m23 * m30) +
        m13 * (m20 * m31 - m21 * m30)) -
      m03 * (m10 * (m21 * m32 - m22 * m31) - m11 * (m20 * m32 - m22 * m30) +
        m12 * (m20 * m31 - m21 * m30)) = 8225568 * (u - 169) ^ 9 * u8U u
    dsimp only [m00, m01, m02, m03, m10, m11, m12, m13, m20, m21, m22, m23, m30, m31, m32, m33]
    unfold u8U
    ring
  have hdet0 : M.det = 0 := by
    have hmul := congrArg (fun w => (M.adjugate *ᵥ w) 0) hMv
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul
    simpa using hmul
  rw [hdet_eq] at hdet0
  have hU8 : u8U u = 0 := by
    have hne : (8225568 : ℂ) * (u - 169) ^ 9 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 9 (sub_ne_zero.mpr hu))
    exact (mul_eq_zero.mp hdet0).resolve_left hne
  have hK : k1U u * v + k0U u = 0 := by
    have hid : (-1506960*u ^ 6 + 1305756192*u ^ 5 - 2343619238064*u ^ 4 + 3728201631590592*u ^ 3 + 3077001029053710096*u ^ 2 - 60781535544976271584*u + 13476221912749814502960) * bFinC 0 u v + (5110560*u ^ 6 - 5664252672*u ^ 5 + 15324373018656*u ^ 4 - 14533448068129536*u ^ 3 - 16361806961186316448*u ^ 2 + 847158634144500807168*u - 1809933176978249167520) * bFinC 1 u v + (-11072880*u ^ 6 + 14606288736*u ^ 5 - 43121036331984*u ^ 4 + 28692923006749248*u ^ 3 + 45998423120200304624*u ^ 2 - 191082320479264088992*u + 1036002474605196921680) * bFinC 2 u v =
        k1U u * v + k0U u := by
      unfold bFinC k1U k0U; ring
    rw [hb0, hb1, hb2] at hid
    simpa using hid.symm
  have hK1_ne : k1U u ≠ 0 := by
    intro h0
    have hb := congrArg (fun l => hEval l u) bezout_KU_eq
    rw [hEval_trim, hEval_add, hEval_mul, hEval_mul, hEval_k1, hEval_u8, h0, hU8] at hb
    simp [hEval] at hb
  have hcross : k1U u * l0sU u - k0U u * l1sU u = 0 := by
    have hev := congrArg (fun l => hEval l u) kl_div_u8_eq
    rw [hEval_trim, hEval_trim, hEval_add, hEval_scale, hEval_mul, hEval_mul, hEval_mul,
      hEval_k1, hEval_l0s, hEval_k0, hEval_l1s, hEval_u8, hU8, mul_zero] at hev
    push_cast at hev
    linear_combination hev
  have hLin : l1sU u * v + l0sU u = 0 := by
    have hmul : k1U u * (l1sU u * v + l0sU u) = l1sU u * (k1U u * v + k0U u) + (k1U u * l0sU u - k0U u * l1sU u) := by
      ring
    rw [hK, hcross] at hmul
    simp only [mul_zero, add_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hK1_ne
  exact ⟨hU8, hLin⟩

/-! ## Special case `u = 169` Bezout identity -/

theorem pUV_169 (v : ℂ) :
    pUV 169 v = 140608 * (v + 2197) * (v ^ 3 + 24947 * v ^ 2 + 290493931 * v + 531919178609) := by
  unfold pUV; ring

theorem p1UT_169 (t : ℂ) : p1UT 169 t = 676 * (t ^ 3 + 9 * t ^ 2 + 31 * t + 42) := by
  unfold p1UT; ring

theorem prs_169_identity (v t : ℂ) :
    ((33 * v ^ 3 + 182351 * v ^ 2 + 72402135 * v - 371157478055) * t ^ 5 +
      (506 * v ^ 3 + 3800810 * v ^ 2 + 6767186218 * v + 5196204692770) * t ^ 4 +
      (3473 * v ^ 3 + 29059719 * v ^ 2 + 44633502823 * v + 25164477012129) * t ^ 3 +
      (13377 * v ^ 3 + 127283195 * v ^ 2 + 181174275815 * v + 62280224817629) * t ^ 2 +
      (28730 * v ^ 3 + 304157074 * v ^ 2 + 392294074666 * v + 1039240938554) * t +
      (29237 * v ^ 3 + 368012879 * v ^ 2 + 533280338747 * v + 25164477012129)) *
        (t ^ 3 + 9 * t ^ 2 + 31 * t + 42) +
    ((-33 * v ^ 2 - 109850 * v + 168938315) * t ^ 2 +
      (-275 * v ^ 2 - 2355184 * v - 2534074725) * t +
      (-558 * v ^ 2 - 7012824 * v - 9933572922)) * p2VT v t =
      2028 * (v ^ 3 + 24947 * v ^ 2 + 290493931 * v + 531919178609) := by
  unfold p2VT; ring

private def aV3List : List ℤ := [497796869599393, 47058967488, 2131891]
private def bV3List : List ℤ := [32052755813, 70352403]
private def b169_2List : List ℤ := [168938315, -109850, -33]
private def v3List : List ℤ := [531919178609, 290493931, 24947, 1]

private lemma bezout_v3_eq : hTrim (hAdd (hMul aV3List b169_2List) (hMul bV3List v3List)) = [101146439906601988446912] := by
  decide +kernel

theorem b169_lead_ne_zero {v : ℂ} (hv : v ^ 3 + 24947 * v ^ 2 + 290493931 * v + 531919178609 = 0) :
    -33 * v ^ 2 - 109850 * v + 168938315 ≠ 0 := by
  intro h0
  have hb := congrArg (fun l => hEval l v) bezout_v3_eq
  rw [hEval_trim, hEval_add, hEval_mul, hEval_mul] at hb
  have h1 : hEval b169_2List v = -33 * v ^ 2 - 109850 * v + 168938315 := by
    simp only [b169_2List, hEval, Int.cast_ofNat, Int.cast_neg]; ring
  have h2 : hEval v3List v = v ^ 3 + 24947 * v ^ 2 + 290493931 * v + 531919178609 := by
    simp only [v3List, hEval, Int.cast_ofNat, Int.cast_one]; ring
  rw [h1, h2, h0, hv] at hb
  simp [hEval] at hb

/-! ## Univariate `T` identities (denominators, `u, v` formulas, `D₀, D₁`, `dWtUV`) -/

theorem duT_ne_zero_of_p1UT {u t : ℂ} (h : p1UT u t = 0) : duT t ≠ 0 := by
  have h1 : (t ^ 2 + 5 * t + 13) ≠ 0 := by
    intro hz
    have hnu : t ^ 4 + 7 * t ^ 3 + 20 * t ^ 2 + 19 * t + 1 = 0 := by
      have hid : p1UT u t = u * (t ^ 2 + 5 * t + 13) * (t ^ 2 + 6 * t + 13) -
          169 * (t ^ 4 + 7 * t ^ 3 + 20 * t ^ 2 + 19 * t + 1) := by unfold p1UT; ring
      rw [h, hz] at hid; linear_combination hid / 169
    have hbez : (-t) * (t ^ 4 + 7 * t ^ 3 + 20 * t ^ 2 + 19 * t + 1) +
        (t ^ 3 + 2 * t ^ 2 - 3 * t + 8) * (t ^ 2 + 5 * t + 13) = 104 := by ring
    rw [hnu, hz] at hbez; norm_num at hbez
  have h2 : (t ^ 2 + 6 * t + 13) ≠ 0 := by
    intro hz
    have hnu : t ^ 4 + 7 * t ^ 3 + 20 * t ^ 2 + 19 * t + 1 = 0 := by
      have hid : p1UT u t = u * (t ^ 2 + 5 * t + 13) * (t ^ 2 + 6 * t + 13) -
          169 * (t ^ 4 + 7 * t ^ 3 + 20 * t ^ 2 + 19 * t + 1) := by unfold p1UT; ring
      rw [h, hz] at hid; linear_combination hid / 169
    have hbez : (-1) * (t ^ 4 + 7 * t ^ 3 + 20 * t ^ 2 + 19 * t + 1) +
        (t ^ 2 + t + 1) * (t ^ 2 + 6 * t + 13) = 12 := by ring
    rw [hnu, hz] at hbez; norm_num at hbez
  exact mul_ne_zero h1 h2

theorem dvT_ne_zero_of_p1UT {u t : ℂ} (h : p1UT u t = 0) : dvT t ≠ 0 := by
  have hd := duT_ne_zero_of_p1UT h
  have h1 : t ^ 2 + 5 * t + 13 ≠ 0 := left_ne_zero_of_mul hd
  have h2 : t ^ 2 + 6 * t + 13 ≠ 0 := right_ne_zero_of_mul hd
  exact mul_ne_zero (pow_ne_zero 2 h1) h2

theorem uv_eq_of_p1_p2 {u v t : ℂ} (h1 : p1UT u t = 0) (h2 : p2VT v t = 0) :
    u = nuT t / duT t ∧ v = nvT t / dvT t := by
  have hd1 := duT_ne_zero_of_p1UT h1
  have hd2 := dvT_ne_zero_of_p1UT h1
  constructor
  · field_simp [hd1]
    have hid : p1UT u t = u * duT t - nuT t := by unfold p1UT duT nuT; ring
    linear_combination hid.symm.trans h1
  · field_simp [hd2]
    have hid : p2VT v t = v * dvT t - nvT t := by unfold p2VT dvT nvT; ring
    linear_combination hid.symm.trans h2

theorem uv_cube_sub_sq_eq (t : ℂ) (hd : duT t ≠ 0) :
    (nuT t / duT t) ^ 3 - (nvT t / dvT t) ^ 2 =
      8340725952 * t / ((t ^ 2 + 5 * t + 13) ^ 4 * (t ^ 2 + 6 * t + 13) ^ 3) := by
  have h1 : t ^ 2 + 5 * t + 13 ≠ 0 := left_ne_zero_of_mul hd
  have h2 : t ^ 2 + 6 * t + 13 ≠ 0 := right_ne_zero_of_mul hd
  unfold nuT duT nvT dvT
  field_simp [h1, h2]
  ring

theorem j13Num_eq_of_uv_j {j : ℚ} {t : ℂ} (hd : duT t ≠ 0)
    (hj : 1728 * (nuT t / duT t) ^ 3 = (j : ℂ) * ((nuT t / duT t) ^ 3 - (nvT t / dvT t) ^ 2)) :
    j13Num t = (j : ℂ) * t := by
  rw [uv_cube_sub_sq_eq t hd] at hj
  have h1 : t ^ 2 + 5 * t + 13 ≠ 0 := left_ne_zero_of_mul hd
  have h2 : t ^ 2 + 6 * t + 13 ≠ 0 := right_ne_zero_of_mul hd
  generalize ha : t ^ 2 + 5 * t + 13 = a at h1 hj
  generalize hb : t ^ 2 + 6 * t + 13 = b at h2 hj
  have hdu : duT t = a * b := by unfold duT; rw [ha, hb]
  rw [hdu] at hj
  field_simp [h1, h2] at hj
  have hnum : 8340725952 * (j13Num t - (j : ℂ) * t) = 0 := by
    rw [← ha] at hj
    unfold nuT at hj
    unfold j13Num
    linear_combination hj
  exact sub_eq_zero.mp ((mul_eq_zero.mp hnum).resolve_left (by norm_num))

set_option maxHeartbeats 800000 in
theorem d0_mul_t_eq_n0 (t : ℂ) (hd : duT t ≠ 0) :
    d0UV (nuT t / duT t) (nvT t / dvT t) * t = n0UV (nuT t / duT t) (nvT t / dvT t) := by
  have h1 : t ^ 2 + 5 * t + 13 ≠ 0 := left_ne_zero_of_mul hd
  have h2 : t ^ 2 + 6 * t + 13 ≠ 0 := right_ne_zero_of_mul hd
  generalize ha : t ^ 2 + 5 * t + 13 = a at h1
  generalize hb : t ^ 2 + 6 * t + 13 = b at h2
  have hdu : duT t = a * b := by unfold duT; rw [ha, hb]
  have hdv : dvT t = a ^ 2 * b := by unfold dvT; rw [ha, hb]
  rw [hdu, hdv]
  unfold d0UV n0UV
  field_simp [h1, h2]
  rw [← ha, ← hb]
  unfold nuT nvT
  ring

set_option maxHeartbeats 800000 in
theorem d1_mul_t_eq_n1 (t : ℂ) (hd : duT t ≠ 0) :
    d1UV (nuT t / duT t) (nvT t / dvT t) * t = n1UV (nuT t / duT t) (nvT t / dvT t) := by
  have h1 : t ^ 2 + 5 * t + 13 ≠ 0 := left_ne_zero_of_mul hd
  have h2 : t ^ 2 + 6 * t + 13 ≠ 0 := right_ne_zero_of_mul hd
  generalize ha : t ^ 2 + 5 * t + 13 = a at h1
  generalize hb : t ^ 2 + 6 * t + 13 = b at h2
  have hdu : duT t = a * b := by unfold duT; rw [ha, hb]
  have hdv : dvT t = a ^ 2 * b := by unfold dvT; rw [ha, hb]
  rw [hdu, hdv]
  unfold d1UV n1UV
  field_simp [h1, h2]
  rw [← ha, ← hb]
  unfold nuT nvT
  ring

set_option maxHeartbeats 800000 in
theorem neg3_d0_sub_5_d1_eq_g16 (t : ℂ) (hd : duT t ≠ 0) :
    -3 * d0UV (nuT t / duT t) (nvT t / dvT t) - 5 * d1UV (nuT t / duT t) (nvT t / dvT t) =
      70583547826688 * g16T t / ((t ^ 2 + 5 * t + 13) ^ 5 * (t ^ 2 + 6 * t + 13) ^ 4) := by
  have h1 : t ^ 2 + 5 * t + 13 ≠ 0 := left_ne_zero_of_mul hd
  have h2 : t ^ 2 + 6 * t + 13 ≠ 0 := right_ne_zero_of_mul hd
  generalize ha : t ^ 2 + 5 * t + 13 = a at h1 ⊢
  generalize hb : t ^ 2 + 6 * t + 13 = b at h2 ⊢
  have hdu : duT t = a * b := by unfold duT; rw [ha, hb]
  have hdv : dvT t = a ^ 2 * b := by unfold dvT; rw [ha, hb]
  rw [hdu, hdv]
  unfold d0UV d1UV
  field_simp [h1, h2]
  rw [← ha, ← hb]
  unfold nuT nvT g16T
  ring

set_option maxHeartbeats 800000 in
theorem dWtUV_eq_g16 (t : ℂ) (hd : duT t ≠ 0) :
    dWtUV (nuT t / duT t) (nvT t / dvT t) =
      870884658494511538176 * g16T t / ((t ^ 2 + 5 * t + 13) ^ 8 * (t ^ 2 + 6 * t + 13) ^ 6) := by
  have h1 : t ^ 2 + 5 * t + 13 ≠ 0 := left_ne_zero_of_mul hd
  have h2 : t ^ 2 + 6 * t + 13 ≠ 0 := right_ne_zero_of_mul hd
  generalize ha : t ^ 2 + 5 * t + 13 = a at h1 ⊢
  generalize hb : t ^ 2 + 6 * t + 13 = b at h2 ⊢
  have hdu : duT t = a * b := by unfold duT; rw [ha, hb]
  have hdv : dvT t = a ^ 2 * b := by unfold dvT; rw [ha, hb]
  rw [hdu, hdv]
  unfold dWtUV
  field_simp [h1, h2]
  rw [← ha, ← hb]
  unfold nuT nvT g16T
  ring

end BdmtvSplitCartan13.Stage1

end MergedPart1
