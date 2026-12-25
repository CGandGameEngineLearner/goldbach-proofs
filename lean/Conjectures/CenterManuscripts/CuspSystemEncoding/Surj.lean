import Mathlib
import Conjectures.CenterManuscripts.CuspNormalParameter
import Conjectures.CenterManuscripts.CuspSystemEncoding.Back

/-! Every point of the cusp curve with coordinates in A'' comes from a solution n. -/

open Polynomial

namespace CSE
noncomputable section

variable (m : ℕ)

theorem h151_73 : IsUnit (151 : ZMod 73) := ⟨⟨151, 44, by decide, by decide⟩, rfl⟩

theorem no_const (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (α : ℕ) (hα : α ≤ 2)
    (h : (ε : ZMod 73) * 2 ^ α * 3 ^ 0 * ((h151_73.unit ^ (0 : ℤ) : (ZMod 73)ˣ) : ZMod 73) = 151) :
    False := by
  rw [zpow_zero, Units.val_one, pow_zero, mul_one, mul_one] at h
  rcases hε with rfl | rfl <;> interval_cases α <;> revert h <;> decide

theorem alpha_zero (α : ℕ) (hα : α ≤ 2) (k : ℤ) (hk : (α : ℤ) + k = 1)
    (h : ((1 : ℤ) : ZMod 73) * 2 ^ α * 3 ^ 0 * ((h151_73.unit ^ k : (ZMod 73)ˣ) : ZMod 73) = 151) :
    α = 0 := by
  rw [Int.cast_one, one_mul, pow_zero, mul_one] at h
  interval_cases α
  · rfl
  · have hk0 : k = 0 := by omega
    rw [hk0, zpow_zero, Units.val_one, mul_one] at h
    revert h; decide
  · have hk0 : k = -1 := by omega
    rw [hk0] at h
    have hi := unit151_inv h151_73
    have : (4 : ZMod 73) = 151 * 151 := by
      calc (4 : ZMod 73) = 4 * (((h151_73.unit ^ (-1 : ℤ) : (ZMod 73)ˣ) : ZMod 73) * 151) := by
            rw [hi, mul_one]
        _ = (2 ^ 2 * ((h151_73.unit ^ (-1 : ℤ) : (ZMod 73)ˣ) : ZMod 73)) * 151 := by ring
        _ = 151 * 151 := by rw [h]
    revert this; decide

theorem surj (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) (hdeg : ∀ h ∈ H, h.totalDegree ≤ 2)
    (e : ℕ) (x y : BB m) (hx : x ∈ AA m H) (hy : y ∈ AA m H)
    (hs : (166 + 219 * y) ^ 2 = (31 + 219 * x) ^ 2 * (166 + 219 * y) + DB m e * (31 + 219 * x) ^ 3) :
    ∃ n : Fin (m + 1) → ℤ, n 0 = e + 1 ∧ (∀ h ∈ H, MvPolynomial.eval n h = 0) ∧
      (31 + 219 * x) * ((UU m 1 n : BB m) - DB m e) = 166 + 219 * y ∧
      (31 + 219 * x) * (UU m 1 n : BB m) = ((UU m 1 n : BB m) - DB m e) ^ 2 := by
  obtain ⟨u, ⟨h1, h2, h3, h4⟩, -⟩ :=
    Conjectures.CenterManuscripts.CuspNormalParameter (BB m) (not_unit_219 m) e x y hs
  change (31 + 219 * x) * (u - DB m e) = 166 + 219 * y at h1
  change (31 + 219 * x) * u = (u - DB m e) ^ 2 at h2
  change u ∣ DB m e ^ 2 at h3
  have hD2 : algebraMap ℤ[X] (BB m) (C 2 ^ 2 * C 3 ^ (24 * (e + 1))) = DB m e ^ 2 := by
    simp only [map_mul, map_pow, map_ofNat, DB]
    ring
  rw [← hD2] at h3
  obtain ⟨α, hα, β, -, ε, hε, k, n, hu⟩ := divisor_form m u 2 (24 * (e + 1)) h3
  have hβ : β = 0 := beta_zero m ε α β k n (hu ▸ h4)
  subst hβ
  have hpu : phi2 m u = mk2 m (C ((ε : ℚ) * 2 ^ α * ((2 : ℚ) ^ k * ((3 : ℚ) ^ 12) ^ (n 0))) *
      (1 + JT m * (C (1 / 2) * LQ m k n))) := by
    rw [hu, map_mul, map_mul, map_mul, phi2_UU', pow_zero, map_one, mul_one]
    rw [show C ((ε : ℚ) * 2 ^ α * ((2 : ℚ) ^ k * ((3 : ℚ) ^ 12) ^ (n 0))) =
      C (ε : ℚ) * C 2 ^ α * C ((2 : ℚ) ^ k * ((3 : ℚ) ^ 12) ^ (n 0)) by
        rw [C_mul, C_mul, C_pow]]
    simp only [map_mul, map_pow, mk2C, map_intCast, map_ofNat]
    ring
  obtain ⟨γ, w, hw, hxw⟩ := hx
  obtain ⟨γy, wy, -, hyw⟩ := hy
  set c' := (2 : ℚ) ^ k * ((3 : ℚ) ^ 12) ^ (n 0) with hc'
  set c := (ε : ℚ) * 2 ^ α * c' with hc
  set d := cq e
  set L := LQ m k n
  set gX := 31 + 219 * γ
  set gY := 166 + 219 * γy
  have hc'0 : c' ≠ 0 := by positivity
  have hε0 : (ε : ℚ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hc0 : c ≠ 0 := mul_ne_zero (mul_ne_zero hε0 (pow_ne_zero _ two_ne_zero)) hc'0
  have hpx : phi2 m (31 + 219 * x) = mk2 m (C gX) := by
    rw [map_add, map_mul, phi2_good m γ w x hxw, map_ofNat, map_ofNat, mk2C, map_add, map_mul,
      map_ofNat, map_ofNat]
  have hpy : phi2 m (166 + 219 * y) = mk2 m (C gY) := by
    rw [map_add, map_mul, phi2_good m γy wy y hyw, map_ofNat, map_ofNat, mk2C, map_add, map_mul,
      map_ofNat, map_ofNat]
  have hpD : phi2 m (DB m e) = mk2 m (C d) := by
    rw [phi2_eq, phi3_DB, pr_alg]; rfl
  -- first jet of Y = X (u - D)
  have hE1 : mk2 m (C gX * (C c * (1 + JT m * (C (1 / 2) * L)) - C d) - C gY) = 0 := by
    rw [map_sub, map_mul, map_sub, ← hpx, ← hpu, ← hpD, ← hpy, ← map_sub, ← map_mul, h1, sub_self]
  have hP1 : C gX * (C c * (1 + JT m * (C (1 / 2) * L)) - C d) - C gY =
      C (gX * (c - d) - gY) + JT m * (C (gX * c / 2) * L) + JT m ^ 2 * 0 := by
    rw [show gX * c / 2 = gX * c * (1 / 2) by ring]
    simp only [C_sub, C_mul]
    ring
  rw [hP1] at hE1
  obtain ⟨-, hz1⟩ := digits2' m _ _ 0 (LQ_natDeg_lt m k n _) hE1
  rcases mul_eq_zero.mp hz1 with hC | hL
  swap
  · exfalso
    obtain ⟨rfl, rfl⟩ := LQ_zero m k n hL
    exact no_const ε hε α hα (congr_mod m 73 (by norm_num) h151_73 ε α 0 0 _ (hu ▸ h4))
  have hgX : gX = 0 := by
    rw [C_eq_zero] at hC
    have : gX * c = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hc0
  -- first jet of X u = (u - D)^2
  have hE2 : mk2 m (C gX * (C c * (1 + JT m * (C (1 / 2) * L))) -
      (C c * (1 + JT m * (C (1 / 2) * L)) - C d) ^ 2) = 0 := by
    rw [map_sub, map_mul, map_pow, map_sub, ← hpx, ← hpu, ← hpD, ← map_sub, ← map_pow, ← map_mul,
      h2, sub_self]
  have hP2 : C gX * (C c * (1 + JT m * (C (1 / 2) * L))) -
      (C c * (1 + JT m * (C (1 / 2) * L)) - C d) ^ 2 =
      C (gX * c - (c - d) ^ 2) + JT m * (C (gX * c * (1 / 2) - 2 * (1 / 2) * (c - d) * c) * L) +
        JT m ^ 2 * (C (-(c * c * (1 / 2) * (1 / 2))) * L ^ 2) := by
    simp only [C_sub, C_mul, C_neg, C_pow, map_ofNat]
    ring
  rw [hP2] at hE2
  have hdeg2 : (C (gX * c * (1 / 2) - 2 * (1 / 2) * (c - d) * c) * L).natDegree < dd m := LQ_natDeg_lt m k n _
  obtain ⟨hcd, -⟩ := digits2' m _ _ _ hdeg2 hE2
  rw [hgX, zero_mul, zero_sub, neg_eq_zero] at hcd
  have hcd' : c = d := sub_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp hcd)
  -- sign and exponents
  have hpos : 0 < c' * 2 ^ α := by positivity
  have hε1 : ε = 1 := by
    rcases hε with h | h
    · exact h
    · exfalso
      have hd : 0 < d := by unfold d cq; positivity
      have : c = -(c' * 2 ^ α) := by rw [hc, h]; push_cast; ring
      linarith
  subst hε1
  have hpad := pad α k (n 0) e (by
    have : c = (2 : ℚ) ^ α * ((2 : ℚ) ^ k * ((3 : ℚ) ^ 12) ^ (n 0)) := by rw [hc, hc']; push_cast; ring
    rw [← this, hcd']; rfl)
  have hα0 : α = 0 := alpha_zero α hα k hpad.1 (congr_mod m 73 (by norm_num) h151_73 1 α 0 k n (hu ▸ h4))
  subst hα0
  have hk1 : k = 1 := by have := hpad.1; push_cast at this; omega
  subst hk1
  have huU : u = (UU m 1 n : BB m) := by rw [hu]; simp
  subst huU
  refine ⟨n, hpad.2, ?_, h1, h2⟩
  -- second jet gives H(n) = 0
  have hK := key m e n hpad.2 _ h2
  have h3x : phi3 m (31 + 219 * x) = mk3 m (C (31 + 219 * γ) + JT m ^ 2 * (C 219 * w)) := by
    rw [map_add, map_mul, hxw]
    simp only [map_add, map_mul, map_pow, mk3_C, map_ofNat]
    rw [jj3]
    ring
  rw [h3x, show jj3 m ^ 2 * mk3 m (C (cq e / 4) * LQ m 1 n ^ 2) =
    mk3 m (JT m ^ 2 * (C (cq e / 4) * LQ m 1 n ^ 2)) by rw [map_mul, map_pow]; rfl] at hK
  obtain ⟨-, hw2⟩ := digits3 m _ _ _ (LQ_sq_natDeg_lt m 1 n _)
    ((natDegree_C_mul_le _ _).trans_lt hw.1) hK
  intro h hh
  have e1 := congrArg (lam h) hw2
  rw [lam_smul, hw.2 h hh, mul_zero, lam_L2 h (hdeg h hh)] at e1
  have hd0 : cq e / 4 ≠ 0 := div_ne_zero (cq_ne e) (by norm_num)
  exact_mod_cast (mul_eq_zero.mp e1.symm).resolve_left hd0

/-- iota as a Z-algebra map -/
def iotaA : BB m →ₐ[ℤ] RatFunc ℚ :=
  { iota m with commutes' := fun r => by simp }

theorem iotaA_apply (z : BB m) : iotaA m z = iota m z := rfl

end
end CSE
