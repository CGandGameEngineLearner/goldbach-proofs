import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.LiftMain

/-!
Lemma lift25 (field `Good.lift`) from `LiftHyp`, and the fact that exactness only depends on
the normalized coordinates modulo `F^m` (used for the density words).
-/

namespace SurfaceCore

open Polynomial Matrix

noncomputable section

namespace LiftHyp

variable {D : Data}

/-- The local relation from a one letter version (for the main chain). -/
theorem loc_of_step (F : Polynomial ℤ) (m : ℕ) (φ : P3 →+* Polynomial ℤ) (v0 : Fin 3 → Polynomial ℤ)
    (ν : List (Fin 3) → Fin 3 → Polynomial ℤ) (h0 : ∀ j, F ^ m ∣ ν [] j - v0 j)
    (hstep : ∀ a w j, F ^ m ∣ ν (a :: w) j - (φ.mapMatrix (Smat a) *ᵥ ν w) j) :
    ∀ w j, F ^ m ∣ ν w j - (φ.mapMatrix (wmat w) *ᵥ v0) j := by
  intro w
  induction w with
  | nil => intro j; simpa using h0 j
  | cons a w ih =>
    intro j
    rw [wmat_cons, map_mul, ← Matrix.mulVec_mulVec]
    have e : ν (a :: w) j - (φ.mapMatrix (Smat a) *ᵥ (φ.mapMatrix (wmat w) *ᵥ v0)) j =
        (ν (a :: w) j - (φ.mapMatrix (Smat a) *ᵥ ν w) j) +
          (φ.mapMatrix (Smat a) *ᵥ (ν w - φ.mapMatrix (wmat w) *ᵥ v0)) j := by
      rw [Matrix.mulVec_sub]; simp only [Pi.sub_apply]; ring
    rw [e]
    refine dvd_add (hstep a w j) ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.dvd_sum (fun k _ => dvd_mul_of_dvd_right (by simpa using ih k) _)

/-- Exactness only depends on the normalized coordinates modulo `F^m`. -/
theorem exact_congr (L : LiftHyp D) (e : ℕ) (w w' : List (Fin 3))
    (h : ∀ j, L.F ^ L.m ∣ L.ν w j - L.ν w' j) (hw : D.Exact e w') : D.Exact e w := by
  rw [L.exact_iff] at hw ⊢
  obtain ⟨h0, h1, h2⟩ := hw
  refine ⟨?_, ?_, ?_⟩
  · have := dvd_add h0 (L.FX_dvd.trans (h 0)); simpa using this
  · have := dvd_add h1 (L.FY_dvd.trans (h 1)); simpa using this
  · have e1 : L.Q e w = L.Q e w' + (C (L.M : ℤ) * (L.ν w 2 - L.ν w' 2)
        - L.gx * (L.ν w 0 - L.ν w' 0) - L.gy * (L.ν w 1 - L.ν w' 1)) := by
      unfold Q; ring
    rw [e1]
    refine dvd_add h2 (dvd_sub (dvd_sub ?_ ?_) ?_)
    · exact dvd_mul_of_dvd_right (L.H_dvd.trans (h 2)) _
    · exact dvd_mul_of_dvd_right (L.H_dvd.trans (h 0)) _
    · exact dvd_mul_of_dvd_right (L.H_dvd.trans (h 1)) _

/-- Evaluate a rational identity at an integer. -/
theorem eval_toQ (p : Polynomial ℤ) (t : ℤ) :
    (Data.toQ p).eval (t : ℚ) = ((p.eval t : ℤ) : ℚ) := by
  simp [Data.toQ]

/-- Manuscript Lemma lift25, in the exact shape of the field `Good.lift`. -/
theorem lift_of (L : LiftHyp D) : ∃ C r : ℕ, ∀ (e : ℕ) (w : List (Fin 3)) (t : ℤ),
    (C : ℤ) * (1 + (e : ℤ) + (w.length : ℤ)) ^ r < t →
    (∃ x y z : ℤ, D.fwdAt t e x y z = at3 t (D.orb w)) →
    ∃ x y z : Polynomial ℤ, D.fwdQ e (Data.toQ x) (Data.toQ y) (Data.toQ z) =
      fun i => Data.toQ (D.orb w i) := by
  obtain ⟨Δ, Cb, hCb, hρ⟩ := lact_bnd L.F sS (nS L.y) L.v0 sS_abs L.m
  obtain ⟨Δg, Ag, hg⟩ := exists_bnd_fintype (![L.g0, L.ge, L.gx, L.gy] : Fin 4 → Polynomial ℤ)
  have hg0 : Bnd Δg Ag L.g0 := hg 0
  have hge : Bnd Δg Ag L.ge := hg 1
  have hgx : Bnd Δg Ag L.gx := hg 2
  have hgy : Bnd Δg Ag L.gy := hg 3
  have hAg : 0 ≤ Ag := hg0.nonneg
  set Dq := Δg + Δ with hDq
  obtain ⟨cX, hcX⟩ := dvd_of_eval_dvd L.FX_monic Dq
  obtain ⟨cY, hcY⟩ := dvd_of_eval_dvd L.FY_monic Dq
  obtain ⟨cH, hcH⟩ := dvd_of_eval_dvd L.H_monic Dq
  set C1 : ℤ := ((L.M : ℤ) + 2 * ((Dq + 1 : ℕ) : ℤ) * Ag + 1) * Cb + 2 * Ag with hC1def
  have hC1 : 0 ≤ C1 := by positivity
  refine ⟨(cX + cY + cH) * (C1.toNat + 1), L.m + 1, fun e w t ht hfw => ?_⟩
  obtain ⟨ρ, hρw⟩ := hρ w
  have hloc : ∀ j, L.F ^ L.m ∣ L.ν w j - ρ j := by
    intro j
    have h1 := L.loc w j
    rw [wmat_lact L.F L.φ L.y L.φX] at h1
    have := dvd_add h1 (hρw j).2
    simpa using this
  set n : ℤ := (w.length : ℤ) with hn
  have hn0 : 0 ≤ n := by positivity
  set P : ℤ := (1 + (e : ℤ) + n) ^ (L.m + 1) with hP
  have he0 : (0 : ℤ) ≤ e := by positivity
  have hbase : 1 ≤ 1 + (e : ℤ) + n := by linarith
  have hP1 : 1 ≤ P := one_le_pow₀ hbase
  have hpow : (1 + n) ^ L.m ≤ P :=
    (pow_le_pow_left₀ (by positivity) (by linarith) L.m).trans
      (pow_le_pow_right₀ hbase (Nat.le_succ L.m))
  have he : (e : ℤ) ≤ P := (by linarith : (e : ℤ) ≤ 1 + e + n).trans (le_self_pow₀ hbase (by omega))
  set A : ℤ := Cb * (1 + n) ^ L.m with hA
  have hA0 : 0 ≤ A := by positivity
  have hAP : A ≤ Cb * P := mul_le_mul_of_nonneg_left hpow hCb
  have hCbP : 0 ≤ Cb * P := by positivity
  have hAC : A ≤ C1 * P := by
    refine hAP.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    have : 0 ≤ ((L.M : ℤ) + 2 * ((Dq + 1 : ℕ) : ℤ) * Ag) * Cb := by positivity
    linarith
  have hb : ∀ j, Bnd Dq (C1 * P) (ρ j) := fun j =>
    (hρw j).1.mono (by omega) hAC
  -- the threshold
  have hroot : ∀ c : ℕ, c ≤ cX + cY + cH → (c : ℤ) * (C1 * P + 1) ≤ t := by
    intro c hc
    have hc' : (c : ℤ) ≤ ((cX + cY + cH : ℕ) : ℤ) := by exact_mod_cast hc
    have ht' : (((cX + cY + cH : ℕ) : ℤ)) * ((C1 + 1) * P) < t := by
      have : (((cX + cY + cH) * (C1.toNat + 1) : ℕ) : ℤ) = ((cX + cY + cH : ℕ) : ℤ) * (C1 + 1) := by
        push_cast; rw [Int.toNat_of_nonneg hC1]
      rw [this] at ht; linarith
    have h1 : C1 * P + 1 ≤ (C1 + 1) * P := by nlinarith
    have h2 : 0 ≤ C1 * P + 1 := by positivity
    calc (c : ℤ) * (C1 * P + 1) ≤ ((cX + cY + cH : ℕ) : ℤ) * (C1 * P + 1) :=
          mul_le_mul_of_nonneg_right hc' h2
      _ ≤ ((cX + cY + cH : ℕ) : ℤ) * ((C1 + 1) * P) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ t := ht'.le
  obtain ⟨x, y, z, hxyz⟩ := hfw
  have h0 : ((D.α.eval t : ℤ) : ℚ) + ((D.cX.eval t : ℤ) : ℚ) * x =
      (((D.orb w 0).eval t : ℤ) : ℚ) := congrFun hxyz 0
  have h1 : ((D.β.eval t : ℤ) : ℚ) + ((D.cY.eval t : ℤ) : ℚ) * y =
      (((D.orb w 1).eval t : ℤ) : ℚ) := congrFun hxyz 1
  have h2 : D.w0.eval (t : ℚ) + D.we.eval (t : ℚ) * (e : ℚ) + D.wx.eval (t : ℚ) * x
      + D.wy.eval (t : ℚ) * y + D.wz.eval (t : ℚ) * z = (((D.orb w 2).eval t : ℤ) : ℚ) :=
    congrFun hxyz 2
  rw [L.orb0, eval_add, eval_mul] at h0
  rw [L.orb1, eval_add, eval_mul] at h1
  rw [L.orb2, eval_add, eval_mul] at h2
  have hcXt := L.cX_ne t
  have hcYt := L.cY_ne t
  rw [L.cX_eq, eval_mul] at hcXt h0
  rw [L.cY_eq, eval_mul] at hcYt h1
  have hSt : D.S.eval t ≠ 0 := left_ne_zero_of_mul hcXt
  have hx : L.FX.eval t * x = (L.ν w 0).eval t := by
    apply mul_left_cancel₀ hSt
    have : ((D.S.eval t * L.FX.eval t * x : ℤ) : ℚ) = ((D.S.eval t * (L.ν w 0).eval t : ℤ) : ℚ) := by
      push_cast at h0 ⊢; linarith
    rw [← mul_assoc]; exact_mod_cast this
  have hy : L.FY.eval t * y = (L.ν w 1).eval t := by
    apply mul_left_cancel₀ hSt
    have : ((D.S.eval t * L.FY.eval t * y : ℤ) : ℚ) = ((D.S.eval t * (L.ν w 1).eval t : ℤ) : ℚ) := by
      push_cast at h1 ⊢; linarith
    rw [← mul_assoc]; exact_mod_cast this
  -- the first two coordinates
  have hX : L.FX ∣ L.ν w 0 := by
    have hd : L.FX.eval t ∣ (ρ 0).eval t := by
      have h3 : L.FX.eval t ∣ (L.ν w 0 - ρ 0).eval t := eval_dvd (L.FX_dvd.trans (hloc 0))
      rw [eval_sub] at h3
      have h4 : L.FX.eval t ∣ (L.ν w 0).eval t := ⟨x, hx.symm⟩
      have := dvd_sub h4 h3
      simpa using this
    have := hcX (C1 * P) (ρ 0) (hb 0) t (hroot cX (by omega)) hd
    have h5 := dvd_add this (L.FX_dvd.trans (hloc 0))
    simpa using h5
  have hY : L.FY ∣ L.ν w 1 := by
    have hd : L.FY.eval t ∣ (ρ 1).eval t := by
      have h3 : L.FY.eval t ∣ (L.ν w 1 - ρ 1).eval t := eval_dvd (L.FY_dvd.trans (hloc 1))
      rw [eval_sub] at h3
      have h4 : L.FY.eval t ∣ (L.ν w 1).eval t := ⟨y, hy.symm⟩
      have := dvd_sub h4 h3
      simpa using this
    have := hcY (C1 * P) (ρ 1) (hb 1) t (hroot cY (by omega)) hd
    have h5 := dvd_add this (L.FY_dvd.trans (hloc 1))
    simpa using h5
  -- the third coordinate
  have i0 := congrArg (Polynomial.eval (t : ℚ)) L.w0_eq
  have ie := congrArg (Polynomial.eval (t : ℚ)) L.we_eq
  have ix := congrArg (Polynomial.eval (t : ℚ)) L.wx_eq
  have iy := congrArg (Polynomial.eval (t : ℚ)) L.wy_eq
  have iz := congrArg (Polynomial.eval (t : ℚ)) L.wz_eq
  simp only [eval_mul, eval_sub, eval_natCast, eval_toQ] at i0 ie ix iy iz
  push_cast at i0 ie ix iy iz h2
  have hxq : ((L.FX.eval t : ℤ) : ℚ) * (x : ℚ) = (((L.ν w 0).eval t : ℤ) : ℚ) := by
    exact_mod_cast hx
  have hyq : ((L.FY.eval t : ℤ) : ℚ) * (y : ℚ) = (((L.ν w 1).eval t : ℤ) : ℚ) := by
    exact_mod_cast hy
  have hQt : (L.Q e w).eval t = L.M * (L.ν w 2).eval t - L.g0.eval t - e * L.ge.eval t
      - L.gx.eval t * (L.ν w 0).eval t - L.gy.eval t * (L.ν w 1).eval t := by
    simp [Q, eval_sub, eval_mul]
  have hz : L.H.eval t * z = (L.Q e w).eval t := by
    have hSq : ((D.S.eval t : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hSt
    have key : ((D.S.eval t : ℤ) : ℚ) * (((L.H.eval t : ℤ) : ℚ) * (z : ℚ)) =
        ((D.S.eval t : ℤ) : ℚ) * (((L.Q e w).eval t : ℤ) : ℚ) := by
      rw [hQt]; push_cast
      linear_combination (L.M : ℚ) * h2 - i0 - (e : ℚ) * ie - (x : ℚ) * ix - (y : ℚ) * iy
        - (z : ℚ) * iz - ((D.S.eval t : ℤ) : ℚ) * ((L.gx.eval t : ℤ) : ℚ) * hxq
        - ((D.S.eval t : ℤ) : ℚ) * ((L.gy.eval t : ℤ) : ℚ) * hyq
    exact_mod_cast mul_left_cancel₀ hSq key
  -- the carry
  set ρQ : Polynomial ℤ := C (L.M : ℤ) * ρ 2 - L.g0 - C (e : ℤ) * L.ge - L.gx * ρ 0 - L.gy * ρ 1
  have hQρ : L.H ∣ L.Q e w - ρQ := by
    have e1 : L.Q e w - ρQ = C (L.M : ℤ) * (L.ν w 2 - ρ 2) - L.gx * (L.ν w 0 - ρ 0)
        - L.gy * (L.ν w 1 - ρ 1) := by
      simp only [Q, ρQ]; ring
    rw [e1]
    refine dvd_sub (dvd_sub ?_ ?_) ?_
    · exact dvd_mul_of_dvd_right (L.H_dvd.trans (hloc 2)) _
    · exact dvd_mul_of_dvd_right (L.H_dvd.trans (hloc 0)) _
    · exact dvd_mul_of_dvd_right (L.H_dvd.trans (hloc 1)) _
  have hbQ : Bnd Dq (C1 * P) ρQ := by
    have t1 := ((hρw 2).1.C_mul (L.M : ℤ)).mono (show Δ ≤ Dq by omega) le_rfl
    have t2 := hg0.mono (show Δg ≤ Dq by omega) le_rfl
    have t3 := (hge.C_mul (e : ℤ)).mono (show Δg ≤ Dq by omega) le_rfl
    have t4 := hgx.mul (hρw 0).1
    have t5 := hgy.mul (hρw 1).1
    have t := (((t1.sub t2).sub t3).sub t4).sub t5
    refine t.mono le_rfl ?_
    rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ (L.M : ℤ)),
      abs_of_nonneg (by positivity : (0 : ℤ) ≤ (e : ℤ))]
    have k1 : ((L.M : ℤ) + 2 * ((Dq + 1 : ℕ) : ℤ) * Ag) * A ≤
        ((L.M : ℤ) + 2 * ((Dq + 1 : ℕ) : ℤ) * Ag) * (Cb * P) :=
      mul_le_mul_of_nonneg_left hAP (by positivity)
    have k2 : (e : ℤ) * Ag ≤ P * Ag := mul_le_mul_of_nonneg_right he hAg
    have k3 : Ag ≤ P * Ag := le_mul_of_one_le_left hAg hP1
    have k4 : C1 * P = ((L.M : ℤ) + 2 * ((Dq + 1 : ℕ) : ℤ) * Ag) * (Cb * P) + Cb * P
        + 2 * (P * Ag) := by rw [hC1def]; ring
    rw [k4]
    have k5 : (((Δg + Δ + 1 : ℕ)) : ℤ) = ((Dq + 1 : ℕ) : ℤ) := by rw [hDq]
    rw [k5]
    nlinarith
  have hHd : L.H.eval t ∣ ρQ.eval t := by
    have h3 : L.H.eval t ∣ (L.Q e w - ρQ).eval t := eval_dvd hQρ
    rw [eval_sub] at h3
    have h4 : L.H.eval t ∣ (L.Q e w).eval t := ⟨z, hz.symm⟩
    have := dvd_sub h4 h3
    simpa using this
  have hZ : L.H ∣ L.Q e w := by
    have := hcH (C1 * P) ρQ hbQ t (hroot cH (by omega)) hHd
    have h5 := dvd_add this hQρ
    simpa using h5
  exact (L.exact_iff e w).mpr ⟨hX, hY, hZ⟩

end LiftHyp

end

end SurfaceCore
