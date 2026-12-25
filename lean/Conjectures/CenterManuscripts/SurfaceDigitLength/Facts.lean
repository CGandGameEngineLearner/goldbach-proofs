import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitLength.Asy
import Conjectures.CenterManuscripts.SurfaceDigitLength.Mono
import Conjectures.CenterManuscripts.SurfaceDigitLength.Poly

/-!
Integral forms of the forward map and the explicit inequalities that hold at all large
integers (consequences of the degree gaps (choice24)).
-/

namespace SurfaceDigitLength

open SurfaceCore Polynomial

/-- The four extra facts on the data requested from the core (INTERFACE section 3). -/
structure Extra (D : Data) : Prop where
  cX_lc : 0 < D.cX.leadingCoeff
  cY_lc : 0 < D.cY.leadingCoeff
  wz_lc : 0 < D.wz.leadingCoeff
  wz_lt : D.wz.natDegree < D.K.natDegree

/-- Integral forms `M w* = W*` of the rational coefficients of the forward map. -/
structure Aux (D : Data) where
  M : ℕ
  Mpos : 0 < M
  W0 : ℤ[X]
  We : ℤ[X]
  Wx : ℤ[X]
  Wy : ℤ[X]
  Wz : ℤ[X]
  h0 : Data.toQ W0 = (M : ℚ[X]) * D.w0
  he : Data.toQ We = (M : ℚ[X]) * D.we
  hx : Data.toQ Wx = (M : ℚ[X]) * D.wx
  hy : Data.toQ Wy = (M : ℚ[X]) * D.wy
  hz : Data.toQ Wz = (M : ℚ[X]) * D.wz
  d0 : D.S ∣ W0 - (M : ℤ[X]) * (D.γ + D.S)
  de : D.S ∣ We
  dx : D.S ∣ Wx
  dy : D.S ∣ Wy
  dz : D.S ∣ Wz

lemma toQ_natCast (M : ℕ) : Data.toQ (M : ℤ[X]) = (M : ℚ[X]) := by
  simp [Data.toQ]

lemma aux_exists {W : ℕ → Prop} (D : Data) (hD : D.Good W) : Nonempty (Aux D) := by
  obtain ⟨_, _, M, hM, ⟨h0, e0⟩, ⟨he, ee⟩, ⟨hx, ex⟩, ⟨hy, ey⟩, ⟨hz, ez⟩⟩ := hD.cong_fwd
  refine ⟨⟨M, hM, (M : ℤ[X]) * (D.γ + D.S) + D.S * h0, D.S * he, D.S * hx, D.S * hy, D.S * hz,
    ?_, ?_, ?_, ?_, ?_, ?_, dvd_mul_right _ _, dvd_mul_right _ _, dvd_mul_right _ _,
    dvd_mul_right _ _⟩⟩
  · have e2 : Data.toQ ((M : ℤ[X]) * (D.γ + D.S) + D.S * h0) =
        (M : ℚ[X]) * Data.toQ (D.γ + D.S) + Data.toQ (D.S * h0) := by
      simp only [Data.toQ, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_natCast]
    rw [e2, ← e0]; ring
  · exact ee.symm
  · exact ex.symm
  · exact ey.symm
  · exact ez.symm
  · exact ⟨h0, by ring⟩

lemma toQ_injective : Function.Injective (Data.toQ) :=
  Polynomial.map_injective _ (RingHom.injective_int _)

lemma toQ_eval (p : ℤ[X]) (T : ℤ) : (Data.toQ p).eval (T : ℚ) = ((p.eval T : ℤ) : ℚ) := by
  simp [Data.toQ]

namespace Aux

variable {D : Data} (X : Aux D)

lemma eval_W (B : ℤ[X]) (w : ℚ[X]) (h : Data.toQ B = (X.M : ℚ[X]) * w) (T : ℤ) :
    ((B.eval T : ℤ) : ℚ) = (X.M : ℚ) * w.eval (T : ℚ) := by
  rw [← toQ_eval, h, eval_mul, eval_natCast]

lemma Wz_deg : X.Wz.natDegree = D.wz.natDegree := by
  have h1 := natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)) X.Wz
  have h2 : ((X.M : ℚ[X]) * D.wz).natDegree = D.wz.natDegree := by
    rw [← Polynomial.C_eq_natCast, natDegree_C_mul]
    exact_mod_cast X.Mpos.ne'
  change (Data.toQ X.Wz).natDegree = _ at h1
  rw [X.hz, h2] at h1
  exact h1.symm

lemma Wz_lc (hE : Extra D) : 0 < X.Wz.leadingCoeff := by
  have h1 := leadingCoeff_map_of_injective (RingHom.injective_int (Int.castRingHom ℚ)) X.Wz
  change (Data.toQ X.Wz).leadingCoeff = _ at h1
  rw [X.hz, ← Polynomial.C_eq_natCast, leadingCoeff_C_mul_of_isUnit] at h1
  · have : (0 : ℚ) < (X.M : ℚ) * D.wz.leadingCoeff :=
      mul_pos (by exact_mod_cast X.Mpos) hE.wz_lc
    rw [h1, eq_intCast] at this
    exact_mod_cast this
  · exact (isUnit_iff_ne_zero.mpr (by exact_mod_cast X.Mpos.ne'))

/-- The shifted constant term absorbing an unchanged third seed coordinate. -/
noncomputable def Wg : ℤ[X] := X.W0 - (X.M : ℤ[X]) * (D.γ + D.S)

/-- The shear exponent. -/
noncomputable def d : ℕ :=
  X.W0.natDegree + X.We.natDegree + X.Wx.natDegree + X.Wy.natDegree + X.Wg.natDegree + 2

/-- The exponent bounding the affine coefficients. -/
def C3 : ℕ := D.α.natDegree + D.cX.natDegree + D.β.natDegree + D.cY.natDegree + X.Wz.natDegree + 1

end Aux

lemma ne_zero_of_deg {p : ℤ[X]} (h : 0 < p.natDegree) : p ≠ 0 := by
  intro h0; rw [h0, natDegree_zero] at h; omega

/-! Degree facts. -/

section deg

variable {W : ℕ → Prop} {D : Data} (hD : D.Good W)
include hD

lemma deg_γS : (D.γ + D.S).natDegree = D.S.natDegree :=
  natDegree_add_eq_right_of_natDegree_lt hD.γ_lt

lemma sdeg_eq : D.sdeg = D.α.natDegree + D.β.natDegree + D.S.natDegree := by
  rw [Data.sdeg, deg_γS hD]

lemma S_deg_pos : 1 ≤ D.S.natDegree := by have := hD.α_lt; omega

lemma degs : 1 ≤ D.sdeg ∧ 2 * D.sdeg < D.a.natDegree ∧ D.sdeg + D.a.natDegree < D.b.natDegree ∧
    D.sdeg + D.b.natDegree < D.c.natDegree ∧ D.sdeg + D.c.natDegree < D.K.natDegree := by
  have := S_deg_pos hD
  have := sdeg_eq hD
  exact ⟨by omega, hD.gap_a, hD.gap_b, hD.gap_c, hD.gap_K⟩

lemma lcK : 0 < D.K.leadingCoeff := by rw [hD.K_monic.leadingCoeff]; exact one_pos

end deg

/-! Generic eventual inequalities. -/

/-- `2 |B(T)| ≤ T ^ d Wz(T)`. -/
lemma ev_small (B Wz : ℤ[X]) (hWz : 0 < Wz.leadingCoeff) (d : ℕ) (hd : B.natDegree < d) :
    Ev (fun T => 2 * |B.eval T| ≤ T ^ d * Wz.eval T) := by
  have h := ev_lt (lo_mul (lo_pow d) (lo_poly Wz hWz))
    (ob_mul (ob_const 2) (ob_abs (ob_poly B))) (by omega)
  exact ev_mono h (fun T h1 => le_of_lt h1)

/-- `((T+1)^d - T^d) Wz(T) Wz(T+1) ≥ |B(T+1)| Wz(T) + |B(T)| Wz(T+1)`. -/
lemma ev_fB (B Wz : ℤ[X]) (hWz : 0 < Wz.leadingCoeff) (d : ℕ) (hd : B.natDegree + 2 ≤ d) :
    Ev (fun T => |B.eval (T + 1)| * Wz.eval T + |B.eval T| * Wz.eval (T + 1) ≤
      ((T + 1) ^ d - T ^ d) * Wz.eval T * Wz.eval (T + 1)) := by
  have hL := lo_mul (lo_mul (lo_powdiff d (by omega)) (lo_poly Wz hWz)) (lo_shift (lo_poly Wz hWz))
  have hO : Ob (fun T => |B.eval (T + 1)| * Wz.eval T + |B.eval T| * Wz.eval (T + 1))
      (B.natDegree + Wz.natDegree) :=
    ob_add (ob_mul (ob_abs (ob_shift (ob_poly B))) (ob_poly Wz))
      (ob_mul (ob_abs (ob_poly B)) (ob_shift (ob_poly Wz)))
  exact ev_mono (ev_lt hL hO (by omega)) (fun T h1 => le_of_lt h1)

/-- The ratio conditions for one denominator `B` with offset `o`. -/
lemma ev_ratio (K B o : ℤ[X]) (AEf KSf : ℤ → ℤ) (dc : ℕ)
    (hK : 0 < K.leadingCoeff) (hB : 0 < B.leadingCoeff) (hBK : B.natDegree < K.natDegree)
    (hAE : Ob AEf dc) (hdc : dc + 1 < K.natDegree) (hKS : Lo KSf K.natDegree)
    (ho : o.natDegree + 1 < K.natDegree) :
    Ev (fun T => 0 ≤ (K.eval (T + 1) - AEf (T + 1)) * B.eval T - (K.eval T + AEf T) * B.eval (T + 1) ∧
      (K.eval T + AEf T) * |o.eval (T + 1) * B.eval T - o.eval T * B.eval (T + 1)| ≤
        KSf T * ((K.eval (T + 1) - AEf (T + 1)) * B.eval T - (K.eval T + AEf T) * B.eval (T + 1))) := by
  have hN0 := lo_sub (lo_cross K B hK hB hBK)
    (ob_add (ob_mul (ob_shift hAE) (ob_poly B)) (ob_mul hAE (ob_shift (ob_poly B))))
    (j := K.natDegree - 1 + B.natDegree) (by omega)
  have hN : Lo (fun T => (K.eval (T + 1) - AEf (T + 1)) * B.eval T
      - (K.eval T + AEf T) * B.eval (T + 1)) (K.natDegree - 1 + B.natDegree) :=
    lo_congr hN0 (fun T => le_of_eq (by ring))
  have h1 := ev_mono (lo_pos hN) (fun T h => le_of_lt h)
  have hDen : Ob (fun T => K.eval T + AEf T) K.natDegree :=
    ob_add (ob_poly K) (ob_mono hAE (by omega))
  have hdiff : Ob (fun T => |o.eval (T + 1) * B.eval T - o.eval T * B.eval (T + 1)|)
      (o.natDegree + B.natDegree) :=
    ob_abs (ob_sub (ob_mul (ob_shift (ob_poly o)) (ob_poly B)) (ob_mul (ob_poly o) (ob_shift (ob_poly B))))
  have h2 := ev_lt (lo_mul hKS hN) (ob_mul hDen hdiff) (by omega)
  exact ev_mono (ev_and h1 h2) (fun T h => ⟨h.1, le_of_lt h.2⟩)

end SurfaceDigitLength
