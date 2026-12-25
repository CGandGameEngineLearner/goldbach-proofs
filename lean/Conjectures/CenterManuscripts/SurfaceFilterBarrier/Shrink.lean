import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterBarrier.Remainder

namespace SFB
noncomputable section

open SurfaceCore Polynomial
def Short (D : Data) (C r : ℕ) := ∀ (e : ℕ) (a b : Word) (i j : I) (n : ℕ),
  i ≠ j → D.Exact e (a++alt i j (2*n)++b) →
  C*(1+e+(a++b).length)^r < n → D.Exact e (a++b)

-- Polynomial representatives and bounds adapted from SurfaceCore.LiftHyp.lift_of.
-- Here the divisibility test uses the repetition number instead of a specialization.
set_option maxHeartbeats 2000000 in
lemma short_exists {D : Data} (L : LiftHyp D) : ∃ C r, Short D C r := by
  obtain ⟨Δ, Cb, hCb, hρ⟩ := lact_bnd L.F sS (nS L.y) L.v0 sS_abs L.m
  obtain ⟨Δg, Ag, hg⟩ := exists_bnd_fintype (![L.g0, L.ge, L.gx, L.gy] : Fin 4 → Polynomial ℤ)
  have hg0 : Bnd Δg Ag L.g0 := hg 0
  have hge : Bnd Δg Ag L.ge := hg 1
  have hgx : Bnd Δg Ag L.gx := hg 2
  have hgy : Bnd Δg Ag L.gy := hg 3
  have hAg : 0 ≤ Ag := hg0.nonneg
  set Dq := Δg + Δ with hDq
  obtain ⟨cX, hcX⟩ := dvd_near L.FX_monic Dq L.m.factorial (Nat.factorial_pos _)
  obtain ⟨cY, hcY⟩ := dvd_near L.FY_monic Dq L.m.factorial (Nat.factorial_pos _)
  obtain ⟨cH, hcH⟩ := dvd_near L.H_monic Dq L.m.factorial (Nat.factorial_pos _)
  set C1 : ℤ := ((L.M : ℤ) + 2 * ((Dq + 1 : ℕ) : ℤ) * Ag + 1) * Cb + 2 * Ag with hC1def
  have hC1 : 0 ≤ C1 := by positivity
  refine ⟨(cX+cY+cH)*C1.toNat,L.m+1,fun e a b i j k hij hex ht => ?_⟩
  let w := a++b
  obtain ⟨hx,hy,hq⟩ := shrink_near L (block_low a b hij L.m k) hex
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
  have hk (c : ℕ) (hc : c ≤ cX+cY+cH) : (c:ℤ)*(C1*P) < k := by
    have h1 : (c:ℤ) ≤ ((cX+cY+cH:ℕ):ℤ) := by exact_mod_cast hc
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ C1*P))
    rw [← mul_assoc]
    have ht' := (Nat.cast_lt (α:=ℤ)).mpr ht
    push_cast at ht' ⊢
    rw [Int.toNat_of_nonneg hC1] at ht'
    exact ht'
  exact (L.exact_iff e w).mpr ⟨hcX (hb 0) (L.FX_dvd.trans (hloc 0)) hx (hk _ (by omega)),
    hcY (hb 1) (L.FY_dvd.trans (hloc 1)) hy (hk _ (by omega)),hcH hbQ hQρ hq (hk _ (by omega))⟩

end
end SFB

