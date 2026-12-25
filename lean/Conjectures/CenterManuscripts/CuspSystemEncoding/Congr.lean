import Mathlib
import Conjectures.CenterManuscripts.CuspSystemEncoding.Divisors

/-! Reduction of B at S = 0 modulo N | 219, giving the congruence constraints mod 3 and 73. -/

open Polynomial

namespace CSE
noncomputable section

def ev0 (N : ℕ) : ℤ[X] →+* ZMod N := (Int.castRingHom (ZMod N)).comp (evalRingHom 0)

theorem ev0_apply (N : ℕ) (h : ℤ[X]) : ev0 N h = ((h.eval 0 : ℤ) : ZMod N) := rfl

theorem TT_eval0 : TT.eval 0 = 0 := by simp [TT]

theorem gg_eval0 (m : ℕ) : (gg m).eval 0 = 151 := by
  simp [gg, TT, (dd_pos m).ne']

theorem ff_eval0 (m k : ℕ) : (ff m k).eval 0 = eps k + 2 * 149 ^ 3 * rr k := by
  rw [← coeff_zero_eq_eval_zero, ff_coeff0]

theorem ff_eval0_mod (m k : ℕ) : ∃ t : ℤ, (ff m k).eval 0 = 1 + 219 * t := by
  rw [ff_eval0]; unfold eps rr
  split_ifs
  · exact ⟨2207726, by norm_num⟩
  · exact ⟨0, by norm_num⟩

theorem cast219 (N : ℕ) (hN : (N : ℤ) ∣ 219) : ((219 : ℤ) : ZMod N) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr hN

theorem ff_ev0 (N : ℕ) (hN : (N : ℤ) ∣ 219) (m k : ℕ) : ev0 N (ff m k) = 1 := by
  obtain ⟨t, ht⟩ := ff_eval0_mod m k
  have := cast219 N hN
  rw [ev0_apply, ht, Int.cast_add, Int.cast_mul, this]; simp

theorem gg_ev0 (N : ℕ) (m : ℕ) : ev0 N (gg m) = 151 := by
  rw [ev0_apply, gg_eval0]; push_cast; rfl

theorem FF_ev0 (N : ℕ) (hN : (N : ℤ) ∣ 219) (m : ℕ) : ev0 N (FF m) = 151 := by
  unfold FF
  rw [map_mul, map_prod, gg_ev0]
  simp [ff_ev0 N hN]

def ev (m N : ℕ) (hN : (N : ℤ) ∣ 219) (h151 : IsUnit (151 : ZMod N)) : BB m →+* ZMod N :=
  IsLocalization.Away.lift (FF m) (g := ev0 N) (by rw [FF_ev0 N hN]; exact h151)

theorem ev_alg (m N : ℕ) (hN : (N : ℤ) ∣ 219) (h151 : IsUnit (151 : ZMod N)) (h : ℤ[X]) :
    ev m N hN h151 (algebraMap ℤ[X] (BB m) h) = ev0 N h :=
  IsLocalization.Away.lift_eq _ _ h

theorem ev_UU (m N : ℕ) (hN : (N : ℤ) ∣ 219) (h151 : IsUnit (151 : ZMod N)) (k : ℤ)
    (n : Fin (m + 1) → ℤ) :
    ev m N hN h151 (UU m k n : BB m) = ((h151.unit ^ k : (ZMod N)ˣ) : ZMod N) := by
  have hg : Units.map (ev m N hN h151 : BB m →* ZMod N) (gU m) = h151.unit := by
    ext; simp [gU_coe, ev_alg, gg_ev0]
  have hf : ∀ i, Units.map (ev m N hN h151 : BB m →* ZMod N) (fU m i) = 1 := by
    intro i; ext; simp [fU_coe, ev_alg, ff_ev0 N hN]
  have := congrArg Units.val (show Units.map (ev m N hN h151 : BB m →* ZMod N) (UU m k n) =
    h151.unit ^ k by
      unfold UU
      rw [map_mul, map_zpow, hg, map_prod]
      simp [map_zpow, hf])
  simpa using this

theorem congr_mod (m N : ℕ) (hN : (N : ℤ) ∣ 219) (h151 : IsUnit (151 : ZMod N))
    (ε : ℤ) (α β : ℕ) (k : ℤ) (n : Fin (m + 1) → ℤ)
    (hd : (219 : BB m) ∣ (ε : BB m) * 2 ^ α * 3 ^ β * (UU m k n : BB m) - 151) :
    (ε : ZMod N) * 2 ^ α * 3 ^ β * ((h151.unit ^ k : (ZMod N)ˣ) : ZMod N) = 151 := by
  obtain ⟨w, hw⟩ := hd
  have h := congrArg (ev m N hN h151) hw
  have h219 : ev m N hN h151 (219 : BB m) = 0 := by
    have := cast219 N hN; push_cast at this
    rw [map_ofNat]; exact this
  rw [map_mul, h219, zero_mul, map_sub, sub_eq_zero] at h
  simpa [ev_UU, map_ofNat] using h

theorem beta_zero (m : ℕ) (ε : ℤ) (α β : ℕ) (k : ℤ) (n : Fin (m + 1) → ℤ)
    (hd : (219 : BB m) ∣ (ε : BB m) * 2 ^ α * 3 ^ β * (UU m k n : BB m) - 151) : β = 0 := by
  have h := congr_mod m 3 (by norm_num) (by decide) ε α β k n hd
  by_contra hb
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
  rw [pow_succ, show (3 : ZMod 3) = 0 from rfl] at h
  simp at h
  exact absurd h (by decide)

end
end CSE
