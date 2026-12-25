import Mathlib
import Conjectures.CenterManuscripts.SurfaceImaginaryOrders.LiftC

/-!
Manuscript Lemma lift25 at one complex specialization in an imaginary quadratic order
(port of `SurfaceCore.LiftHyp.lift_of`).
-/

namespace SIO

open SurfaceCore Polynomial

lemma odvd_of_dvd {q : Qd} {t : ℂ} (ht : IsO q t) {A B : Polynomial ℤ} (h : A ∣ B) :
    ODvd q (ev A t) (ev B t) := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨ev g t, ht.eval_ev g, by rw [ev_mul]⟩

lemma odvd_sub_of {q : Qd} {t : ℂ} (ht : IsO q t) {A B ρ : Polynomial ℤ}
    (h1 : ODvd q (ev A t) (ev B t)) (h2 : A ∣ B - ρ) : ODvd q (ev A t) (ev ρ t) := by
  have h3 := odvd_of_dvd ht h2
  rw [ev_sub] at h3
  have := h1.sub h3
  simpa using this

variable {D : Data}

/-- Lemma lift25 at a complex point of an imaginary quadratic order. -/
theorem lift_ofC (L : LiftHyp D) : ∃ C r : ℕ, ∀ (q : Qd) (e : ℕ) (w : List (Fin 3)) (t : ℂ),
    IsO q t → (C : ℝ) * (1 + (e : ℝ) + (w.length : ℝ)) ^ r < ‖t‖ →
    ODvd q (ev L.FX t) (ev (L.ν w 0) t) → ODvd q (ev L.FY t) (ev (L.ν w 1) t) →
    ODvd q (ev L.H t) (ev (L.Q e w) t) → D.Exact e w := by
  obtain ⟨Δ, Cb, hCb, hρ⟩ := lact_bnd L.F sS (nS L.y) L.v0 sS_abs L.m
  obtain ⟨Δg, Ag, hg⟩ := exists_bnd_fintype (![L.g0, L.ge, L.gx, L.gy] : Fin 4 → Polynomial ℤ)
  have hg0 : Bnd Δg Ag L.g0 := hg 0
  have hge : Bnd Δg Ag L.ge := hg 1
  have hgx : Bnd Δg Ag L.gx := hg 2
  have hgy : Bnd Δg Ag L.gy := hg 3
  have hAg : 0 ≤ Ag := hg0.nonneg
  set Dq := Δg + Δ with hDq
  obtain ⟨cX, hcX⟩ := dvd_of_eval_dvdC L.FX_monic Dq
  obtain ⟨cY, hcY⟩ := dvd_of_eval_dvdC L.FY_monic Dq
  obtain ⟨cH, hcH⟩ := dvd_of_eval_dvdC L.H_monic Dq
  set C1 : ℤ := ((L.M : ℤ) + 2 * ((Dq + 1 : ℕ) : ℤ) * Ag + 1) * Cb + 2 * Ag with hC1def
  have hC1 : 0 ≤ C1 := by positivity
  refine ⟨(cX + cY + cH) * (C1.toNat + 1), L.m + 1, fun q e w t htO ht hX0 hY0 hZ0 => ?_⟩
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
  have hAC : A ≤ C1 * P := by
    refine hAP.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    have : 0 ≤ ((L.M : ℤ) + 2 * ((Dq + 1 : ℕ) : ℤ) * Ag) * Cb := by positivity
    linarith
  have hb : ∀ j, Bnd Dq (C1 * P) (ρ j) := fun j =>
    (hρw j).1.mono (by omega) hAC
  -- the threshold
  have hroot : ∀ c : ℕ, c ≤ cX + cY + cH → (c : ℝ) * (((C1 * P : ℤ) : ℝ) + 1) ≤ ‖t‖ := by
    intro c hc
    have hc' : (c : ℝ) ≤ ((cX + cY + cH : ℕ) : ℝ) := by exact_mod_cast hc
    have hPr : ((P : ℤ) : ℝ) = (1 + (e : ℝ) + (w.length : ℝ)) ^ (L.m + 1) := by
      rw [hP, hn]; push_cast; ring
    have hC1r : ((C1.toNat : ℕ) : ℝ) = (C1 : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hC1]
    have ht' : ((cX + cY + cH : ℕ) : ℝ) * (((C1 : ℝ) + 1) * (P : ℝ)) < ‖t‖ := by
      have e1 : (((cX + cY + cH) * (C1.toNat + 1) : ℕ) : ℝ) =
          ((cX + cY + cH : ℕ) : ℝ) * ((C1 : ℝ) + 1) := by
        push_cast; rw [hC1r]
      rw [e1, ← hPr] at ht
      linarith
    have hP1r : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP1
    have hC1r0 : (0 : ℝ) ≤ (C1 : ℝ) := by exact_mod_cast hC1
    have h1 : ((C1 * P : ℤ) : ℝ) + 1 ≤ ((C1 : ℝ) + 1) * (P : ℝ) := by push_cast; nlinarith
    have h2 : (0 : ℝ) ≤ ((C1 * P : ℤ) : ℝ) + 1 := by push_cast; positivity
    calc (c : ℝ) * (((C1 * P : ℤ) : ℝ) + 1) ≤ ((cX + cY + cH : ℕ) : ℝ) * (((C1 * P : ℤ) : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hc' h2
      _ ≤ ((cX + cY + cH : ℕ) : ℝ) * (((C1 : ℝ) + 1) * (P : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ‖t‖ := ht'.le
  -- the first two coordinates
  have hX : L.FX ∣ L.ν w 0 := by
    have hd : ODvd q (ev L.FX t) (ev (ρ 0) t) := odvd_sub_of htO hX0 (L.FX_dvd.trans (hloc 0))
    have := hcX q (C1 * P) (ρ 0) (hb 0) t htO (hroot cX (by omega)) hd
    have h5 := dvd_add this (L.FX_dvd.trans (hloc 0))
    simpa using h5
  have hY : L.FY ∣ L.ν w 1 := by
    have hd : ODvd q (ev L.FY t) (ev (ρ 1) t) := odvd_sub_of htO hY0 (L.FY_dvd.trans (hloc 1))
    have := hcY q (C1 * P) (ρ 1) (hb 1) t htO (hroot cY (by omega)) hd
    have h5 := dvd_add this (L.FY_dvd.trans (hloc 1))
    simpa using h5
  -- the carry
  set ρQ : Polynomial ℤ := C (L.M : ℤ) * ρ 2 - L.g0 - C (e : ℤ) * L.ge - L.gx * ρ 0 - L.gy * ρ 1
  have hQρ : L.H ∣ L.Q e w - ρQ := by
    have e1 : L.Q e w - ρQ = C (L.M : ℤ) * (L.ν w 2 - ρ 2) - L.gx * (L.ν w 0 - ρ 0)
        - L.gy * (L.ν w 1 - ρ 1) := by
      simp only [LiftHyp.Q, ρQ]; ring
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
  have hZ : L.H ∣ L.Q e w := by
    have hd : ODvd q (ev L.H t) (ev ρQ t) := odvd_sub_of htO hZ0 hQρ
    have := hcH q (C1 * P) ρQ hbQ t htO (hroot cH (by omega)) hd
    have h5 := dvd_add this hQρ
    simpa using h5
  exact (L.exact_iff e w).mpr ⟨hX, hY, hZ⟩

end SIO
