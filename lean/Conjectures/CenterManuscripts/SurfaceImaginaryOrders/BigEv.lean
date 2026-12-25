import Mathlib
import Conjectures.CenterManuscripts.SurfaceImaginaryOrders.SoundC

/-!
`BigC` holds for all complex `T` of large modulus, given the degree gaps of the core data and
a degree budget `deg K > deg` of the coefficients of the third coordinate identity.
-/

namespace SIO

open SurfaceCore SurfaceDigitLength Polynomial

lemma ObC.congr {f g : ℂ → ℝ} {j : ℕ} (h : ObC f j) (e : ∀ T, f T = g T) : ObC g j := by
  have : f = g := funext e
  rw [← this]; exact h

lemma evC_one (p : Polynomial ℤ) (hp : p ≠ 0) : EvC (fun T => 1 ≤ ‖ev p T‖) := by
  by_cases h0 : p.natDegree = 0
  · refine ⟨0, fun T _ => ?_⟩
    show 1 ≤ ‖ev p T‖
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, ev_C, Complex.norm_intCast]
    have : p.coeff 0 ≠ 0 := by
      intro hc; apply hp; rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
    exact_mod_cast Int.one_le_abs this
  · refine ⟨max 2 (2 * cS p), fun T hT => ?_⟩
    have hT2 : 2 ≤ ‖T‖ := le_trans (le_max_left _ _) hT
    have h1 := norm_ev_ge p hp T (by linarith) (le_trans (le_max_right _ _) hT)
    have h2 : ‖T‖ ≤ ‖T‖ ^ p.natDegree := le_self_pow₀ (by linarith) h0
    linarith

lemma evC_half (p : Polynomial ℤ) (hp : p ≠ 0) : EvC (fun T => 1 / 2 ≤ ‖ev p T‖) :=
  (evC_one p hp).mono (fun _ h => by linarith)

lemma evC_ne (p : Polynomial ℤ) (hp : p ≠ 0) : EvC (fun T => ev p T ≠ 0) :=
  (evC_one p hp).mono (fun _ h h0 => by rw [h0, norm_zero] at h; linarith)

/-- `‖ev p T‖` as a function. -/
noncomputable def nv (p : Polynomial ℤ) : ℂ → ℝ := fun T => ‖ev p T‖

lemma obC_nv (p : Polynomial ℤ) {j : ℕ} (h : p.natDegree ≤ j) : ObC (nv p) j := obC_poly_le p h

lemma loC_nv (p : Polynomial ℤ) (hp : p ≠ 0) : LoC (nv p) p.natDegree := loC_poly p hp

variable {D : Data}

/-- Degree budget for the identity of the third coordinate. -/
structure Budget (D : Data) (X : Aux D) : Prop where
  b1 : (pc1 X).natDegree < D.K.natDegree
  b2 : (pc2 X).natDegree < D.K.natDegree
  b3 : (pc3 X).natDegree < D.K.natDegree
  b4a : (pc4a X).natDegree < D.K.natDegree
  b4b : (pc4b X).natDegree + 1 < D.K.natDegree

lemma Wz_ne_zero {W : ℕ → Prop} (hD : D.Good W) (X : Aux D) : X.Wz ≠ 0 := by
  intro h
  have h1 := X.hz
  rw [h] at h1
  simp only [Data.toQ, Polynomial.map_zero] at h1
  have h2 : D.wz = 0 := by
    have hM : (X.M : ℚ[X]) ≠ 0 := by
      rw [← Polynomial.C_eq_natCast, Ne, Polynomial.C_eq_zero]; exact_mod_cast X.Mpos.ne'
    exact (mul_eq_zero.mp h1.symm).resolve_left hM
  have := hD.wz_ne 0
  rw [h2] at this; simp at this

lemma lin_ne_zero (Wz Wx : Polynomial ℤ) (d : ℕ) (hWz : Wz ≠ 0) (hd : Wx.natDegree < d) :
    Wz * Polynomial.X ^ d - Wx ≠ 0 := by
  intro h
  have e : Wz * Polynomial.X ^ d = Wx := sub_eq_zero.mp h
  have h1 : (Wz * Polynomial.X ^ d).natDegree = Wz.natDegree + d := by
    rw [Polynomial.natDegree_mul hWz (pow_ne_zero _ Polynomial.X_ne_zero), Polynomial.natDegree_X_pow]
  rw [e] at h1; omega

set_option maxHeartbeats 4000000 in
theorem bigC_ev {W : ℕ → Prop} (hD : D.Good W) (X : Aux D) (hB : Budget D X) :
    EvC (BigC D X ((pden X).natDegree + 1)) := by
  obtain ⟨hs1, hga, hgb, hgc, hgK⟩ := degs hD
  have hb1 := hB.b1; have hb2 := hB.b2; have hb3 := hB.b3; have hb4 := hB.b4a; have hb5 := hB.b4b
  have hsd := sdeg_eq hD
  have hγS := deg_γS hD
  have hK0 : D.K ≠ 0 := hD.K_monic.ne_zero
  have ha0 : D.a ≠ 0 := ne_zero_of_deg (by omega)
  have hb0 : D.b ≠ 0 := ne_zero_of_deg (by omega)
  have hc0 : D.c ≠ 0 := ne_zero_of_deg (by omega)
  have hα0 : D.α ≠ 0 := hD.α_monic.ne_zero
  have hβ0 : D.β ≠ 0 := hD.β_monic.ne_zero
  have hγS0 : D.γ + D.S ≠ 0 := hD.γS_monic.ne_zero
  have hS0 : D.S ≠ 0 := hD.S_monic.ne_zero
  have hγ0 : D.γ ≠ 0 := by
    intro h; have := hD.γ_pos 0; rw [h] at this; simp at this
  have hcX0 : D.cX ≠ 0 := by intro h; have := hD.cX_ne 0; rw [h] at this; simp at this
  have hcY0 : D.cY ≠ 0 := by intro h; have := hD.cY_ne 0; rw [h] at this; simp at this
  have hWz0 := Wz_ne_zero hD X
  have hdx : X.Wx.natDegree < X.d := by simp only [Aux.d]; omega
  have hdy : X.Wy.natDegree < X.d := by simp only [Aux.d]; omega
  have hM0 : (X.M : ℤ) ≠ 0 := by exact_mod_cast X.Mpos.ne'
  have hp1 : pc1 X ≠ 0 := mul_ne_zero hcY0 (lin_ne_zero _ _ _ hWz0 hdx)
  have hp2 : pc2 X ≠ 0 := mul_ne_zero hcX0 (lin_ne_zero _ _ _ hWz0 hdy)
  have hp3 : pc3 X ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by rwa [Ne, Polynomial.C_eq_zero]) hcX0) hcY0
  have hpd : pden X ≠ 0 := mul_ne_zero (mul_ne_zero hcX0 hcY0) hWz0
  -- degrees
  set s := D.sdeg with hs
  set dc := D.c.natDegree with hdc
  set dK := D.K.natDegree with hdK
  have hlo : ∀ {p : Polynomial ℤ}, p.natDegree ≤ s → ObC (nv p) s := fun h => obC_nv _ h
  -- the seed product and L1
  have oP0 : ObC (fun T => nv D.α T * nv D.β T * nv (D.γ + D.S) T) s := by
    have := ((obC_nv D.α le_rfl).mul (obC_nv D.β le_rfl)).mul (obC_nv (D.γ + D.S) le_rfl)
    refine (this.mono ?_).congr (fun T => rfl)
    omega
  have oL1 : ObC (fun T => 1 + nv D.a T + nv D.b T + nv D.c T) dc :=
    (((obC_const (by norm_num : (0 : ℝ) ≤ 1) dc).add (obC_nv D.a (by omega))).add
      (obC_nv D.b (by omega))).add (obC_nv D.c le_rfl)
  have oP0sq : ObC (fun T => (nv D.α T * nv D.β T * nv (D.γ + D.S) T) ^ 2) (s + s) :=
    (oP0.mul oP0).congr (fun T => by ring)
  have oL1P0 : ObC (fun T => (1 + nv D.a T + nv D.b T + nv D.c T) *
      (nv D.α T * nv D.β T * nv (D.γ + D.S) T)) (dc + s) := oL1.mul oP0
  have lK := loC_nv D.K hK0
  -- d1
  have e1 : EvC (fun T => 15 * (nv D.α T * nv D.β T * nv (D.γ + D.S) T) ^ 2
      + 3 * (1 + nv D.a T + nv D.b T + nv D.c T) * (nv D.α T * nv D.β T * nv (D.γ + D.S) T)
      < nv D.K T) := by
    have o := ((oP0sq.const_mul (by norm_num : (0 : ℝ) ≤ 15)).mono (show s + s ≤ dc + s by omega)).add
      (oL1P0.const_mul (by norm_num : (0 : ℝ) ≤ 3))
    exact (evC_lt o lK (by omega)).mono (fun T h => by beta_reduce at h ⊢; linarith)
  -- d2
  have oab : ObC (fun T => nv D.a T + nv D.b T) D.b.natDegree :=
    (obC_nv D.a (by omega)).add (obC_nv D.b le_rfl)
  have e2 : EvC (fun T => 15 * (nv D.α T * nv D.β T * nv (D.γ + D.S) T) ^ 2
      + 3 * (nv D.a T + nv D.b T) * (nv D.α T * nv D.β T * nv (D.γ + D.S) T) < nv D.c T) := by
    have o := ((oP0sq.const_mul (by norm_num : (0 : ℝ) ≤ 15)).mono
      (show s + s ≤ D.b.natDegree + s by omega)).add ((oab.mul oP0).const_mul (by norm_num : (0 : ℝ) ≤ 3))
    exact (evC_lt o (loC_nv D.c hc0) (by omega)).mono (fun T h => by beta_reduce at h ⊢; linarith)
  -- d3
  have e3 : EvC (fun T => 15 * (nv D.α T * nv D.β T * nv (D.γ + D.S) T) ^ 2
      + 3 * nv D.a T * (nv D.α T * nv D.β T * nv (D.γ + D.S) T) < nv D.b T) := by
    have o := ((oP0sq.const_mul (by norm_num : (0 : ℝ) ≤ 15)).mono
      (show s + s ≤ D.a.natDegree + s by omega)).add
        (((obC_nv D.a le_rfl).mul oP0).const_mul (by norm_num : (0 : ℝ) ≤ 3))
    exact (evC_lt o (loC_nv D.b hb0) (by omega)).mono (fun T h => by beta_reduce at h ⊢; linarith)
  -- d4
  have e4 : EvC (fun T => 4 * ((1 + nv D.a T + nv D.b T + nv D.c T)
      + (3 * (nv D.α T * nv D.β T * nv (D.γ + D.S) T) ^ 2
        + (1 + nv D.a T + nv D.b T + nv D.c T) * (nv D.α T * nv D.β T * nv (D.γ + D.S) T)))
      ≤ nv D.K T) := by
    have o := (((oL1.mono (show dc ≤ dc + s by omega)).add
      (((oP0sq.const_mul (by norm_num : (0 : ℝ) ≤ 3)).mono (show s + s ≤ dc + s by omega)).add
        oL1P0)).const_mul (by norm_num : (0 : ℝ) ≤ 4))
    exact (evC_le o lK (by omega)).mono (fun T h => by beta_reduce at h ⊢; linarith)
  -- d5
  have e5 : EvC (fun T => 288 + 144 * (1 + nv D.a T + nv D.b T + nv D.c T)
      + 144 * nv D.K T * (nv D.α T * nv D.β T * nv (D.γ + D.S) T)
      + 144 * (3 * (nv D.α T * nv D.β T * nv (D.γ + D.S) T) ^ 2
        + (1 + nv D.a T + nv D.b T + nv D.c T) * (nv D.α T * nv D.β T * nv (D.γ + D.S) T))
      < nv D.K T ^ 2) := by
    have o := (((obC_const (by norm_num : (0 : ℝ) ≤ 288) (dK + s)).add
      ((oL1.const_mul (by norm_num : (0 : ℝ) ≤ 144)).mono (show dc ≤ dK + s by omega))).add
      ((((obC_nv D.K le_rfl).mul oP0)).const_mul (by norm_num : (0 : ℝ) ≤ 144))).add
      (((((oP0sq.const_mul (by norm_num : (0 : ℝ) ≤ 3)).mono (show s + s ≤ dc + s by omega)).add
        oL1P0).const_mul (by norm_num : (0 : ℝ) ≤ 144)).mono (show dc + s ≤ dK + s by omega))
    have l := lK.mul lK
    exact (evC_lt o l (by omega)).mono (fun T h => by beta_reduce at h ⊢; nlinarith)
  -- seed positivity and nonvanishing
  have p0 := evC_one D.α hα0
  have p1 := evC_one D.β hβ0
  have p2 := evC_one (D.γ + D.S) hγS0
  have n0 := evC_ne D.α hα0
  have n1 := evC_ne D.β hβ0
  have n2 := evC_ne D.γ hγ0
  -- centres below S
  have lS := loC_nv D.S hS0
  have hMn : (0 : ℝ) ≤ ((X.M : ℕ) : ℝ) := by positivity
  have l0 : EvC (fun T => ‖(X.M : ℂ) * ev D.α T‖ < ‖ev D.S T‖) := by
    have o := (obC_nv D.α le_rfl).const_mul hMn
    exact (evC_lt o lS hD.α_lt).mono (fun T h => by
      simp only [nv] at h; rw [norm_mul, Complex.norm_natCast]; exact h)
  have l1 : EvC (fun T => ‖(X.M : ℂ) * ev D.β T‖ < ‖ev D.S T‖) := by
    have o := (obC_nv D.β le_rfl).const_mul hMn
    exact (evC_lt o lS hD.β_lt).mono (fun T h => by
      simp only [nv] at h; rw [norm_mul, Complex.norm_natCast]; exact h)
  have l2 : EvC (fun T => ‖(X.M : ℂ) * ev D.γ T‖ < ‖ev D.S T‖) := by
    have o := (obC_nv D.γ le_rfl).const_mul hMn
    exact (evC_lt o lS hD.γ_lt).mono (fun T h => by
      simp only [nv] at h; rw [norm_mul, Complex.norm_natCast]; exact h)
  -- growth
  have gb : EvC (fun T => 1 + nv D.a T + nv D.b T + nv D.c T + nv D.α T + nv D.β T
      + nv (D.γ + D.S) T ≤ nv D.K T / 2) := by
    have o := (((oL1.add (obC_nv D.α (by omega))).add (obC_nv D.β (by omega))).add
      (obC_nv (D.γ + D.S) (by omega))).const_mul (by norm_num : (0 : ℝ) ≤ 2)
    exact (evC_le o lK (by omega)).mono (fun T h => by beta_reduce at h ⊢; linarith)
  have gT : EvC (fun T => ‖T‖ ≤ nv D.K T / 2) := by
    have o := ((obC_normT 1).const_mul (by norm_num : (0 : ℝ) ≤ 2))
    exact (evC_le o lK (by omega)).mono (fun T h => by simp only [pow_one] at h; linarith)
  have g31 := evC_half (pc1 X) hp1
  have g32 := evC_half (pc2 X) hp2
  have g33 := evC_half (pc3 X) hp3
  have g4 : EvC (fun T => 8 * (nv (pc1 X) T + nv (pc2 X) T + nv (pc3 X) T) ≤ nv D.K T / 2) := by
    have o := (((obC_nv (pc1 X) le_rfl).mono (show (pc1 X).natDegree ≤ dK - 1 by omega)).add
      ((obC_nv (pc2 X) le_rfl).mono (show (pc2 X).natDegree ≤ dK - 1 by omega))).add
      ((obC_nv (pc3 X) le_rfl).mono (show (pc3 X).natDegree ≤ dK - 1 by omega))
    exact (evC_le (o.const_mul (by norm_num : (0 : ℝ) ≤ 16)) lK (by omega)).mono
      (fun T h => by beta_reduce at h ⊢; linarith)
  have g5 : EvC (fun T => 8 * (nv (pc4a X) T + ‖T‖ * nv (pc4b X) T) ≤ nv D.K T / 2) := by
    have o := ((obC_nv (pc4a X) le_rfl).mono (show (pc4a X).natDegree ≤ dK - 1 by omega)).add
      (((obC_normT 1).mul (obC_nv (pc4b X) le_rfl)).mono
        (show 1 + (pc4b X).natDegree ≤ dK - 1 by omega))
    exact (evC_le (o.const_mul (by norm_num : (0 : ℝ) ≤ 16)) lK (by omega)).mono
      (fun T h => by simp only [pow_one] at h; linarith)
  have g6 : EvC (fun T => 4 * nv (pden X) T ≤ ‖T‖ ^ ((pden X).natDegree + 1)) := by
    have o := (obC_nv (pden X) le_rfl).const_mul (by norm_num : (0 : ℝ) ≤ 4)
    exact (evC_le o (loC_normT ((pden X).natDegree + 1)) (by omega)).mono (fun T h => by simpa using h)
  have g7 := evC_ne (pden X) hpd
  have hT1 := evC_ge 1
  -- assemble
  have all := hT1.and (p0.and (p1.and (p2.and (e1.and (e2.and (e3.and (e4.and (e5.and (n0.and
    (n1.and (n2.and (l0.and (l1.and (l2.and (gb.and (gT.and (g31.and (g32.and (g33.and (g4.and
    (g5.and (g6.and g7))))))))))))))))))))))
  refine all.mono (fun T h => ?_)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24⟩ := h
  simp only [nv] at *
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24⟩

end SIO
