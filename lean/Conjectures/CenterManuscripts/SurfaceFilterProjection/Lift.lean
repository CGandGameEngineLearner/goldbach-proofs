import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Exact

namespace SFP
noncomputable section
open Filter Topology Finset
open SurfaceCore Polynomial SurfaceCore.Cfg
namespace Chart
variable {W : ℕ → Prop} (S : Chart W)
variable (P : S.Rows)

-- A single linear combination of the orbit entries. Adapted from LiftHyp.lift_of.
theorem lift_row {D : Data} (L : LiftHyp D) (M : ℕ) (g0 ge gx gy H : ℤ[X])
    (hH : H.Monic) (hdiv : H ∣ L.F^L.m) :
    let q := fun (e : ℕ) (w : Word) => C (M:ℤ) * L.ν w 2 - g0 - C (e:ℤ)*ge - gx*L.ν w 0 - gy*L.ν w 1
    ∃ c : ℕ, ∀ (e : ℕ) (w : Word) (t : ℤ), (c:ℤ)*(1+e+(w.length:ℤ))^(L.m+1) < t →
      H.eval t ∣ (q e w).eval t → H ∣ q e w := by
  intro q
  obtain ⟨Δ, Cb, hCb, hρ⟩ := lact_bnd L.F sS (nS L.y) L.v0 sS_abs L.m
  obtain ⟨Δg, Ag, hg⟩ := exists_bnd_fintype (![g0, ge, gx, gy] : Fin 4 → Polynomial ℤ)
  have hg0 : Bnd Δg Ag g0 := hg 0
  have hge : Bnd Δg Ag ge := hg 1
  have hgx : Bnd Δg Ag gx := hg 2
  have hgy : Bnd Δg Ag gy := hg 3
  have hAg : 0 ≤ Ag := hg0.nonneg
  set Dq := Δg + Δ with hDq
  obtain ⟨cH, hcH⟩ := dvd_of_eval_dvd hH Dq
  set C1 : ℤ := ((M : ℤ) + 2 * ((Dq + 1 : ℕ) : ℤ) * Ag + 1) * Cb + 2 * Ag with hC1def
  have hC1 : 0 ≤ C1 := by positivity
  refine ⟨cH * (C1.toNat + 1), fun e w t ht hz => ?_⟩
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
    have : 0 ≤ ((M : ℤ) + 2 * ((Dq + 1 : ℕ) : ℤ) * Ag) * Cb := by positivity
    linarith
  have hb : ∀ j, Bnd Dq (C1 * P) (ρ j) := fun j =>
    (hρw j).1.mono (by omega) hAC
  -- the threshold
  have hroot : ∀ c : ℕ, c ≤ cH → (c : ℤ) * (C1 * P + 1) ≤ t := by
    intro c hc
    have hc' : (c : ℤ) ≤ ((cH : ℕ) : ℤ) := by exact_mod_cast hc
    have ht' : (((cH : ℕ) : ℤ)) * ((C1 + 1) * P) < t := by
      have : (((cH) * (C1.toNat + 1) : ℕ) : ℤ) = ((cH : ℕ) : ℤ) * (C1 + 1) := by
        push_cast; rw [Int.toNat_of_nonneg hC1]
      rw [this] at ht; linarith
    have h1 : C1 * P + 1 ≤ (C1 + 1) * P := by nlinarith
    have h2 : 0 ≤ C1 * P + 1 := by positivity
    calc (c : ℤ) * (C1 * P + 1) ≤ ((cH : ℕ) : ℤ) * (C1 * P + 1) :=
          mul_le_mul_of_nonneg_right hc' h2
      _ ≤ ((cH : ℕ) : ℤ) * ((C1 + 1) * P) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ t := ht'.le
  -- the carry
  set ρQ : Polynomial ℤ := C (M : ℤ) * ρ 2 - g0 - C (e : ℤ) * ge - gx * ρ 0 - gy * ρ 1
  have hQρ : H ∣ q e w - ρQ := by
    have e1 : q e w - ρQ = C (M : ℤ) * (L.ν w 2 - ρ 2) - gx * (L.ν w 0 - ρ 0)
        - gy * (L.ν w 1 - ρ 1) := by
      simp only [q, ρQ]; ring
    rw [e1]
    refine dvd_sub (dvd_sub ?_ ?_) ?_
    · exact dvd_mul_of_dvd_right (hdiv.trans (hloc 2)) _
    · exact dvd_mul_of_dvd_right (hdiv.trans (hloc 0)) _
    · exact dvd_mul_of_dvd_right (hdiv.trans (hloc 1)) _
  have hbQ : Bnd Dq (C1 * P) ρQ := by
    have t1 := ((hρw 2).1.C_mul (M : ℤ)).mono (show Δ ≤ Dq by omega) le_rfl
    have t2 := hg0.mono (show Δg ≤ Dq by omega) le_rfl
    have t3 := (hge.C_mul (e : ℤ)).mono (show Δg ≤ Dq by omega) le_rfl
    have t4 := hgx.mul (hρw 0).1
    have t5 := hgy.mul (hρw 1).1
    have t := (((t1.sub t2).sub t3).sub t4).sub t5
    refine t.mono le_rfl ?_
    rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ (M : ℤ)),
      abs_of_nonneg (by positivity : (0 : ℤ) ≤ (e : ℤ))]
    have k1 : ((M : ℤ) + 2 * ((Dq + 1 : ℕ) : ℤ) * Ag) * A ≤
        ((M : ℤ) + 2 * ((Dq + 1 : ℕ) : ℤ) * Ag) * (Cb * P) :=
      mul_le_mul_of_nonneg_left hAP (by positivity)
    have k2 : (e : ℤ) * Ag ≤ P * Ag := mul_le_mul_of_nonneg_right he hAg
    have k3 : Ag ≤ P * Ag := le_mul_of_one_le_left hAg hP1
    have k4 : C1 * P = ((M : ℤ) + 2 * ((Dq + 1 : ℕ) : ℤ) * Ag) * (Cb * P) + Cb * P
        + 2 * (P * Ag) := by rw [hC1def]; ring
    rw [k4]
    have k5 : (((Δg + Δ + 1 : ℕ)) : ℤ) = ((Dq + 1 : ℕ) : ℤ) := by rw [hDq]
    rw [k5]
    nlinarith
  have hHd : H.eval t ∣ ρQ.eval t := by
    have h3 : H.eval t ∣ (q e w - ρQ).eval t := eval_dvd hQρ
    rw [eval_sub] at h3
    have h4 := hz
    have := dvd_sub h4 h3
    simpa using this
  have hZ : H ∣ q e w := by
    have := hcH (C1 * P) ρQ hbQ t (hroot cH (by omega)) hHd
    have h5 := dvd_add this hQρ
    simpa using h5
  exact hZ

end Chart

end
end SFP
