import Mathlib
import Conjectures.CenterManuscripts.CuspNormalParameter
import Conjectures.CenterManuscripts.CuspOddFieldFibres.Forward
import Conjectures.CenterManuscripts.CuspOddFieldFibres.JetCore
import Conjectures.CenterManuscripts.CuspOddFieldFibres.Norm73

/-! The backward direction: points of A_Loc on the cusp come from exponents n. -/

open Polynomial NumberField

namespace COF
noncomputable section

variable (K : Type) [Field K] [NumberField K] (m : ℕ)

theorem cst219' : cst K m 219 = 219 := by simpa using cst_nat K m 219

theorem cst_add (a b : K) : cst K m (a + b) = cst K m a + cst K m b := by simp [cst]

theorem LL_natDegree1 (k : ℤ) (n : Fin (m + 1) → ℤ) : (LL K m k n).natDegree < dd m := by
  have h := LL_natDegree K m k n
  rw [natDegree_pow] at h
  omega

theorem Pp_deg (k : ℤ) (n : Fin (m + 1) → ℤ) : (C (1 / 2 : K) * LL K m k n).natDegree < dd m :=
  lt_of_le_of_lt (natDegree_C_mul_le _ _) (LL_natDegree1 K m k n)

theorem Pp2_deg (k : ℤ) (n : Fin (m + 1) → ℤ) :
    ((C (1 / 2 : K) * LL K m k n) ^ 2).natDegree < dd m := by
  rw [mul_pow, ← C_pow]
  exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (LL_natDegree K m k n)

/-- if a * w = b in Loc with constants a, b in O_K, a nonzero, then a divides b in O_K -/
theorem const_of_mul (a b : 𝓞 K) (ha : a ≠ 0) (w : Loc K m)
    (h : algebraMap (𝓞 K)[X] (Loc K m) (C a) * w = algebraMap (𝓞 K)[X] (Loc K m) (C b)) :
    ∃ t : 𝓞 K, a * t = b := by
  have ha' : (a : K) ≠ 0 := by exact_mod_cast ha
  have h1 := congrArg (iota K m) h
  rw [map_mul, iota_algebraMap, iota_algebraMap] at h1
  have e : ∀ c : 𝓞 K, toRF K (C c) = algebraMap K (RatFunc K) (c : K) := by
    intro c; simp [toRF, toKX]
  rw [e, e] at h1
  have hA : algebraMap K (RatFunc K) (a : K) ≠ 0 := by simpa using ha'
  have h2 : iota K m w = algebraMap K (RatFunc K) ((b : K) / a) := by
    rw [map_div₀, ← h1, mul_comm, mul_div_cancel_right₀ _ hA]
  have hi := const_integral K m w _ h2
  refine ⟨⟨_, hi⟩, ?_⟩
  apply RingOfIntegers.ext
  change (a : K) * ((b : K) / a) = b
  field_simp

theorem mk_eq_dvd (z : ℤ) (h : mk219 K (z : 𝓞 K) = 0) : (219 : ℤ) ∣ z := dvd219_int K z h

variable (H : Finset (MvPolynomial (Fin (m + 1)) ℤ))

theorem psi_lin (z : Loc K m) (γ : K) (w : K[X]) (a : ℕ)
    (hz : psi K m z = cst K m γ + jj K m ^ 2 * pi3 K m w) :
    psi K m (a + 219 * z) = cst K m (a + 219 * γ) + jj K m ^ 2 * pi3 K m (C 219 * w) := by
  rw [map_add, map_mul, map_natCast, map_ofNat, hz]
  have e1 : cst K m (a + 219 * γ) = a + 219 * cst K m γ := by
    rw [cst_add, cst_mul, cst_nat, cst219']
  have e2 : pi3 K m (C 219 * w) = 219 * pi3 K m w := by
    rw [map_mul, ← cst, cst219']
  rw [e1, e2]; ring

/-- the case analysis of the constant c * u0 = D -/
theorem const_analysis (hK : Odd (Module.finrank ℚ K)) (e : ℕ) (c c2 : 𝓞 K) (k : ℤ)
    (n : Fin (m + 1) → ℤ)
    (hcu : (c : K) * u0 K m k n = 2 * 3 ^ (12 * (e + 1)))
    (hc2 : c * c2 = (2 * 3 ^ (12 * (e + 1))) ^ 2)
    (hev : mk219 K c * ((u151 K ^ k : (QO K)ˣ) : QO K) = mk219 K 151) :
    k = 1 ∧ c = 1 ∧ n 0 = e + 1 := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have h3 : (3 : K) ≠ 0 := three_ne_zero
  rw [u0_val] at hcu
  set b : ℤ := 12 * (e + 1) - 12 * n 0 with hb
  have hcK : (c : K) = algebraMap ℚ K ((2 : ℚ) ^ (1 - k) * 3 ^ b) := by
    rw [map_mul, map_zpow₀, map_zpow₀, map_ofNat, map_ofNat]
    have e1 : (2 : K) ^ (1 - k) = 2 * (2 ^ k)⁻¹ := by
      rw [zpow_sub₀ h2, zpow_one, div_eq_mul_inv]
    have e2 : (3 : K) ^ b = 3 ^ (12 * (e + 1)) * ((3 ^ 12) ^ n 0)⁻¹ := by
      have ea : (3 : K) ^ (12 * (e + 1)) = 3 ^ (12 * ((e : ℤ) + 1)) := by
        rw [← zpow_natCast]; congr 1 <;> push_cast <;> ring
      have eb : ((3 : K) ^ 12) ^ n 0 = 3 ^ (12 * n 0) := by
        rw [← zpow_natCast (3 : K) 12, ← zpow_mul]; norm_num
      rw [ea, eb, ← zpow_neg, ← zpow_add₀ h3, hb, sub_eq_add_neg]
    rw [e1, e2]
    have hk : (2 : K) ^ k ≠ 0 := zpow_ne_zero _ h2
    have hn : ((3 : K) ^ 12) ^ n 0 ≠ 0 := zpow_ne_zero _ (pow_ne_zero _ h3)
    field_simp
    linear_combination hcu
  obtain ⟨z1, hz1⟩ := rat_of_integral K _ (by rw [← hcK]; exact RingOfIntegers.isIntegral_coe c)
  obtain ⟨hk1, hb0⟩ := pow23_int _ _ z1 hz1.symm
  -- c as an integer
  have hcz : c = (z1 : 𝓞 K) := by
    apply RingOfIntegers.ext
    rw [hcK, hz1]; simp
  obtain ⟨a1, ha1⟩ : ∃ a1 : ℕ, 1 - k = a1 := ⟨(1 - k).toNat, by omega⟩
  obtain ⟨b1, hb1⟩ : ∃ b1 : ℕ, b = b1 := ⟨b.toNat, by omega⟩
  have hz1' : z1 = 2 ^ a1 * 3 ^ b1 := by
    have : (z1 : ℚ) = 2 ^ a1 * 3 ^ b1 := by
      rw [← hz1, ha1, hb1, zpow_natCast, zpow_natCast]
    exact_mod_cast this
  -- the cofactor is an integer too
  have hz1ne : (z1 : K) ≠ 0 := by
    rw [hz1']; push_cast; exact mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ three_ne_zero)
  have hc2K : (c2 : K) = algebraMap ℚ K (((2 * 3 ^ (12 * (e + 1))) ^ 2 : ℚ) / z1) := by
    have h := congrArg (algebraMap (𝓞 K) K) hc2
    rw [hcz] at h
    simp only [map_mul, map_pow, map_ofNat, map_intCast] at h
    rw [map_div₀, map_intCast, map_pow, map_mul, map_pow, map_ofNat, map_ofNat, eq_div_iff hz1ne,
      mul_comm]
    exact h
  obtain ⟨z2, hz2⟩ := rat_of_integral K _ (by rw [← hc2K]; exact RingOfIntegers.isIntegral_coe c2)
  have hzz : z1 * z2 = (2 * 3 ^ (12 * (e + 1))) ^ 2 := by
    have hq : (z1 : ℚ) ≠ 0 := by exact_mod_cast (fun h => hz1ne (by rw [h]; simp))
    have : ((2 * 3 ^ (12 * (e + 1))) ^ 2 : ℚ) = z1 * z2 := by
      rw [← hz2]; field_simp
    exact_mod_cast this.symm
  have ha2 : a1 ≤ 2 := by
    by_contra hcon
    obtain ⟨r, hr⟩ : Odd ((3 : ℤ) ^ (24 * (e + 1))) := Odd.pow (by decide)
    have h8 : (8 : ℤ) ∣ z1 := by
      rw [hz1', show a1 = (a1 - 3) + 3 by omega, pow_add]
      exact Dvd.intro_left (2 ^ (a1 - 3) * 3 ^ b1) (by ring)
    have h8' : (8 : ℤ) ∣ 4 * 3 ^ (24 * (e + 1)) := by
      have : (2 * 3 ^ (12 * (e + 1)) : ℤ) ^ 2 = 4 * 3 ^ (24 * (e + 1)) := by ring
      rw [← this, ← hzz]; exact h8.mul_right _
    rw [hr] at h8'
    omega
  rw [hcz] at hev
  have hk : k = 1 ∨ k = 0 ∨ k = -1 := by omega
  have key : ∀ t : ℤ, mk219 K (t : 𝓞 K) = 0 → (219 : ℤ) ∣ t := fun t ht => dvd219_int K t ht
  have hu : ((u151 K : (QO K)ˣ) : QO K) = mk219 K 151 := rfl
  rcases hk with rfl | rfl | rfl
  · rw [zpow_one, hu] at hev
    have h0 : mk219 K (((z1 - 1) * 151 : ℤ) : 𝓞 K) = 0 := by
      push_cast; rw [map_mul, map_sub, sub_mul, hev, map_one, one_mul, sub_self]
    have hd := key _ h0
    have ha1' : a1 = 0 := by omega
    rw [ha1', pow_zero, one_mul] at hz1'
    rcases b1 with _ | b1
    · refine ⟨rfl, ?_, ?_⟩
      · rw [hcz, hz1']; simp
      · omega
    · rw [hz1', pow_succ] at hd
      exfalso
      generalize (3 : ℤ) ^ b1 = t at hd
      omega
  · rw [zpow_zero, Units.val_one, mul_one] at hev
    have h0 : mk219 K (((z1 - 151) : ℤ) : 𝓞 K) = 0 := by
      push_cast; rw [map_sub, hev, sub_self]
    have hd := key _ h0
    have ha1' : a1 = 1 := by omega
    rw [ha1', pow_one] at hz1'
    exfalso
    rcases b1 with _ | b1
    · rw [hz1'] at hd; norm_num at hd
    · rw [hz1', pow_succ] at hd
      generalize (3 : ℤ) ^ b1 = t at hd
      omega
  · rw [zpow_neg_one] at hev
    have hev2 : mk219 K (z1 : 𝓞 K) = mk219 K 151 * mk219 K 151 := by
      have := congrArg (· * mk219 K 151) hev
      rw [mul_assoc, ← hu, Units.inv_mul, mul_one] at this
      exact this
    have h0 : mk219 K (((z1 - 22801) : ℤ) : 𝓞 K) = 0 := by
      push_cast; rw [map_sub, hev2, ← map_mul]; norm_num
    have hd := key _ h0
    have ha1' : a1 = 2 := by omega
    rw [ha1'] at hz1'
    exfalso
    rcases b1 with _ | b1
    · rw [hz1'] at hd; norm_num at hd
    · rw [hz1', pow_succ] at hd
      generalize (3 : ℤ) ^ b1 = t at hd
      omega

end
end COF
