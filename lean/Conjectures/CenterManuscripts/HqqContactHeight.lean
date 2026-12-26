import Mathlib
import Conjectures.JoshiAbc.OpenaiClassicalAbc

/- SPDX-License-Identifier: Apache-2.0
   Five marked roots in a cubic identity suffice for the contact height bound.
   The sixth root is used only in transferring multiplicity one.
   The abc input is the verified Goldbach port of OpenAI/math 0a7d702ba75d.
   The signed reduction below is adapted from the Ben Green desk. -/

namespace HqqContactHeightAux

def A (a b : ℤ) := (a+5*b)^2 * (a-b)
def B (a b : ℤ) := (a-3*b)^2 * (a+3*b)
def C (a b : ℤ) := 2*(a+b)^3
def T (a b : ℤ) := (a+5*b)*(a-b)*(a-3*b)*(a+3*b)*(a+b)

theorem cubic (a b : ℤ) : A a b + B a b = C a b := by
  unfold A B C
  ring

theorem gcd_reduction (a b : ℤ) :
    A a b + 32*b^3 = (a+b)^2 * (a+7*b) := by
  unfold A
  ring

theorem omitted_root (a b : ℤ) :
    T a b - 3840*b^5 =
    (a-5*b)*(a^4+10*a^3*b+40*a^2*b^2+150*a*b^3+759*b^4) := by
  unfold T
  ring

theorem sextic (a b : ℤ) :
    (a^2-b^2)*(a^2-9*b^2)*(a^2-25*b^2) = T a b * (a-5*b) := by
  unfold T
  ring

theorem gcd_bound (a b : ℤ) (h : Nat.Coprime a.natAbs b.natAbs) :
    (A a b).gcd (C a b) ≤ 2 * 32^3 := by
  have hcop : (a+b).natAbs.Coprime b.natAbs := by
    rw [Nat.Coprime, ← Int.gcd_eq_natAbs, Int.gcd_add_self_left, Int.gcd_eq_natAbs]
    exact h
  have hg : (A a b).natAbs.gcd (a+b).natAbs ∣ 32 := by
    have hg' : ((A a b).gcd (a+b) : ℤ) ∣ 32*b^3 := by
      rw [← dvd_add_right (Int.gcd_dvd_left (A a b) (a+b)), gcd_reduction]
      exact dvd_mul_of_dvd_left (dvd_pow (Int.gcd_dvd_right _ _) (by decide : 2 ≠ 0)) _
    rw [Int.natCast_dvd, Int.gcd_eq_natAbs, Int.natAbs_mul, Int.natAbs_pow] at hg'
    exact ((hcop.of_dvd_left (Nat.gcd_dvd_right _ _)).pow_right 3).dvd_of_dvd_mul_right hg'
  have hpow : Nat.gcd (A a b).natAbs ((a+b).natAbs^3) ∣ ((A a b).natAbs.gcd (a+b).natAbs)^3 :=
    gcd_pow_right_dvd_pow_gcd
  rw [Int.gcd_eq_natAbs, C, Int.natAbs_mul, Int.natAbs_pow]
  apply Nat.le_of_dvd (by decide)
  exact (gcd_mul_dvd_mul_gcd (A a b).natAbs 2 ((a+b).natAbs^3)).trans
    (mul_dvd_mul (Nat.gcd_dvd_right _ _) (hpow.trans (pow_dvd_pow_of_dvd hg _)))

theorem prime_support (a b : ℤ) (p : ℕ) (hp : p.Prime) (hb : 25 < p)
    (hd : p ∣ (A a b).natAbs * (C a b).natAbs * (B a b).natAbs) :
    p ∣ (T a b).natAbs := by
  have h : A a b * C a b * B a b ∣ 2 * (T a b)^3 := by
    refine ⟨(a+5*b)*(a-b)^2*(a-3*b)*(a+3*b)^2, ?_⟩
    unfold A B C T
    ring
  have hd' := Int.natAbs_dvd_natAbs.mpr h
  simp only [Int.natAbs_mul, Int.natAbs_pow] at hd'
  rcases hp.dvd_mul.mp (hd.trans hd') with h₂ | h₃
  · have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h₂
    omega
  · exact hp.dvd_of_dvd_pow h₃

theorem size_T (a b : ℤ) : (T a b).natAbs ≤ (6 * max a.natAbs b.natAbs)^5 := by
  let h := max a.natAbs b.natAbs
  have h₁ : (a+5*b).natAbs ≤ 6*h := by
    apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_mul]
    change a.natAbs + 5*b.natAbs ≤ 6*max a.natAbs b.natAbs
    omega
  have h₂ : (a-b).natAbs ≤ 6*h := by
    apply (Int.natAbs_sub_le _ _).trans
    unfold h
    omega
  have h₃ : (a-3*b).natAbs ≤ 6*h := by
    apply (Int.natAbs_sub_le _ _).trans
    rw [Int.natAbs_mul]
    change a.natAbs + 3*b.natAbs ≤ 6*max a.natAbs b.natAbs
    omega
  have h₄ : (a+3*b).natAbs ≤ 6*h := by
    apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_mul]
    change a.natAbs + 3*b.natAbs ≤ 6*max a.natAbs b.natAbs
    omega
  have h₅ : (a+b).natAbs ≤ 6*h := by
    apply (Int.natAbs_add_le _ _).trans
    unfold h
    omega
  simp only [T, Int.natAbs_mul]
  exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃) h₄) h₅).trans
    (le_of_eq (by unfold h; ring))

theorem height_control (a b : ℤ) (hb : 0 < b) :
    (max |a| b)^3 ≤ 8 * max |A a b| |C a b| := by
  have h₃ := le_abs_self (a+b)
  have h₄ := neg_le_abs (a+b)
  have h₅ := le_abs_self (a+5*b)
  have h₆ := neg_le_abs (a-b)
  rcases le_total b |a+b| with h|h
  · have hh : max |a| b ≤ 2*|a+b| := max_le (abs_le.mpr ⟨by omega, by omega⟩) (by omega)
    calc
      _ ≤ (2*|a+b|)^3 := by gcongr
      _ = 8 * |a+b|^3 := by ring
      _ ≤ 8 * |C a b| := by
        rw [C, abs_mul, abs_pow, abs_of_pos (by decide : (0 : ℤ) < 2)]
        have hp : 0 ≤ |a+b|^3 := by positivity
        linarith
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · have hh : max |a| b ≤ 2*b := max_le (abs_le.mpr ⟨by omega, by omega⟩) (by omega)
    have h₁ : b ≤ |a+5*b| := by omega
    have h₂ : b ≤ |a-b| := by omega
    calc
      _ ≤ (2*b)^3 := by gcongr
      _ = 8 * (b^2*b) := by ring
      _ ≤ 8 * |A a b| := by rw [A, abs_mul, abs_pow]; gcongr
      _ ≤ _ := by gcongr; exact le_max_left _ _

theorem finish_height (h m D : ℝ) (hh : 0 < h) (hm : 1 ≤ m) (hd : 0 < D)
    (hpow : h^36 ≤ D * h^35 * m^7) : Real.log h ≤ D*m^24 := by
  have hle : h ≤ D*m^7 := by
    apply le_of_mul_le_mul_right _ (show 0 < h^35 by positivity)
    convert hpow using 1 <;> ring
  exact (Real.log_le_self hh.le).trans (hle.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (by decide : 7 ≤ 24)) hd.le))

def G (x : ℚ) := (x^2-1)*(x^2-9)*(x^2-25)

theorem T_coprime (x : ℚ) : IsCoprime (T x.num x.den) (x.den : ℤ) := by
  have h := x.isCoprime_num_den
  simpa only [T, neg_mul, one_mul, ← sub_eq_add_neg] using
    ((((h.add_mul_right_left 5).mul_left (h.add_mul_right_left (-1))).mul_left
      (h.add_mul_right_left (-3))).mul_left (h.add_mul_right_left 3)).mul_left
        (h.add_mul_right_left 1)

theorem num_eq (x : ℚ) :
    (G x).num = T x.num (x.den : ℤ) * (x.num - 5*(x.den : ℤ)) := by
  have hd : 0 < (x.den : ℤ) := by exact_mod_cast x.den_pos
  have hc : IsCoprime (x.num - 5*(x.den : ℤ)) (x.den : ℤ) := by
    simpa only [neg_mul, sub_eq_add_neg] using x.isCoprime_num_den.add_mul_right_left (-5)
  have he : G x =
      ((T x.num x.den * (x.num - 5*(x.den : ℤ)) : ℤ) : ℚ) /
      (((x.den : ℤ)^6 : ℤ) : ℚ) := by
    conv_lhs => rw [← x.num_div_den]
    rw [G, ← sextic]
    push_cast
    have hh : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
    field_simp
  rw [he]
  exact Rat.num_div_eq_of_coprime (pow_pos hd 6)
    (Int.isCoprime_iff_nat_coprime.mp ((T_coprime x).mul_left hc).pow_right)

theorem single_prime (x : ℚ) (p : ℕ) (hp : p.Prime) (hbig : 25 < p)
    (hd : p ∣ (T x.num (x.den : ℤ)).natAbs)
    (h2 : ¬ p^2 ∣ (T x.num (x.den : ℤ)).natAbs) :
    p ∣ (G x).num.natAbs ∧ ¬ p^2 ∣ (G x).num.natAbs := by
  have hc : Nat.Coprime p (x.num - 5*(x.den : ℤ)).natAbs := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have hd' := Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr hd)
    have h' := Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr h)
    have hD : (p : ℤ) ∣ 3840*(x.den : ℤ)^5 := by
      apply (dvd_sub_right hd').mp
      rw [omitted_root]
      exact dvd_mul_of_dvd_left h' _
    have hb := Nat.Coprime.of_dvd_left hd (Int.isCoprime_iff_nat_coprime.mp (T_coprime x))
    have h3840 : p ∣ 3840 := by
      apply (hb.pow_right 5).dvd_of_dvd_mul_right
      simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
          show (3840 : ℤ).natAbs = 3840 by rfl] using
        (Int.natAbs_dvd_natAbs.mpr hD)
    rw [show 3840 = 2^8*(15 : ℕ) by decide] at h3840
    rcases hp.dvd_or_dvd h3840 with h|h
    · have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h)
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 15) h
      omega
  rw [num_eq, Int.natAbs_mul]
  exact ⟨dvd_mul_of_dvd_left hd _, fun h => h2 ((hc.pow_left 2).dvd_of_dvd_mul_right h)⟩

theorem odd_prod_pos (m : ℕ) :
    0 < (∏ p ∈ (m.primeFactors.filter fun p => 25 < p ∧ Odd (m.factorization p)), p) := by
  exact Finset.prod_pos fun _ hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

theorem radical_bound (w t m : ℕ) (hw : w ≠ 0) (ht : t ≠ 0) (hm : m ≠ 0)
    (support : ∀ p : ℕ, p.Prime → 25 < p → p ∣ w → p ∣ t)
    (single : ∀ p : ℕ, p.Prime → 25 < p → p ∣ t → ¬ p^2 ∣ t → p ∣ m ∧ ¬ p^2 ∣ m) :
    (w.primeFactors.prod id)^2 ≤ (Nat.factorial 25)^2 * t *
      (∏ p ∈ (m.primeFactors.filter fun p => 25 < p ∧ Odd (m.factorization p)), p) := by
  refine Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.factorial_pos _) _)
    (Nat.pos_of_ne_zero ht)) (odd_prod_pos m)) ?_
  rw [← Finset.prod_pow]
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq hne
    exact Nat.coprime_iff_isRelPrime.mp (Nat.coprime_pow_primes 2 2
      (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq) hne)
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    change p^2 ∣ _
    by_cases hs : p ≤ 25
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp'.pos hs) 2) _) _
    have hl := lt_of_not_ge hs
    have hpt := support p hp' hl ((Nat.mem_primeFactors_of_ne_zero hw).mp hp).2
    by_cases h2 : p^2 ∣ t
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2 _) _
    obtain ⟨hpm, hpm2⟩ := single p hp' hl hpt h2
    have hone := (hp'.dvd_iff_one_le_factorization hm).mp hpm
    have hlt := mt (hp'.pow_dvd_iff_le_factorization hm).mpr hpm2
    have hodd : Odd (m.factorization p) := by
      rw [show m.factorization p = 1 by omega]
      exact odd_one
    rw [sq]
    exact mul_dvd_mul (dvd_mul_of_dvd_right hpt _)
      (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr
        ⟨(Nat.mem_primeFactors_of_ne_zero hm).mpr ⟨hp',hpm⟩, hl,hodd⟩))

/- Signed reduction adapted from Inverse47.abcAdd and Inverse47.abcInts in
   Conjectures.BenGreen.InverseSieveExceptions.SievePart001, Goldbach proofs,
   b99c4f764, Apache-2.0. We keep a common bound for both signed inputs. -/

def rad (m : ℕ) : ℕ := m.primeFactors.prod id

lemma abc_add {ε K : ℝ} (he : 0 < ε) (hK : 0 < K)
    (H : ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ (1 + ε))
    {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : x + y = z) :
    (z : ℝ) ≤ Nat.gcd x y * K * (rad (x * y * z) : ℝ) ^ (1 + ε) := by
  subst z
  have hg := Nat.gcd_pos_of_pos_left y hx
  have hcop := Nat.coprime_div_gcd_div_gcd hg
  have h1 := (Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)).symm
  have h2 := (Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)).symm
  generalize x / Nat.gcd x y = s at hcop h1
  generalize y / Nat.gcd x y = t at hcop h2
  generalize Nat.gcd x y = g at hg h1 h2 ⊢
  subst x y
  have hs := Nat.pos_of_mul_pos_left hx
  have ht := Nat.pos_of_mul_pos_left hy
  have hh := H s t (s+t) hs ht (by omega) rfl hcop
  have hrad : rad (s * t * (s+t)) ≤ rad (g*s * (g*t) * (g*s+g*t)) := by
    have hd : s*t*(s+t) ∣ g*s * (g*t) * (g*s+g*t) := ⟨g^3, by ring⟩
    exact Finset.prod_le_prod_of_subset_of_one_le (Nat.primeFactors_mono hd (by positivity))
      fun _ hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le
  rw [show ((g*s+g*t:ℕ):ℝ) = (g:ℝ) * ((s+t:ℕ):ℝ) by push_cast; ring, mul_assoc (g:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (hh.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hrad) (by positivity)) hK.le))
    (by positivity)

def SignedBound (K : ℝ) : Prop :=
  ∀ u v : ℤ, u ≠ 0 → v ≠ 0 → u-v ≠ 0 →
    (↑(max u.natAbs v.natAbs) : ℝ) ≤ (u.gcd v : ℝ) * K *
      (rad (u.natAbs * v.natAbs * (u-v).natAbs) : ℝ) ^ (1 + (1:ℝ)/6)

theorem signed_abc : ∃ K : ℝ, 0 < K ∧ SignedBound K := by
  have he : 0 < (1:ℝ)/6 := by norm_num
  obtain ⟨K, hk, h⟩ := Conjectures.JoshiAbc.OpenaiClassicalAbc _ he
  refine ⟨K, hk, fun u v hu hv hw => ?_⟩
  have h₁ := Int.natAbs_pos.mpr hu
  have h₂ := Int.natAbs_pos.mpr hv
  have h₃ := Int.natAbs_pos.mpr hw
  have split : u.natAbs + v.natAbs = (u-v).natAbs ∨
      v.natAbs + (u-v).natAbs = u.natAbs ∨
      (u-v).natAbs + u.natAbs = v.natAbs := by omega
  rw [Int.gcd_eq_natAbs]
  rcases split with e|e|e
  · exact le_trans (Nat.cast_le.mpr (by omega : max u.natAbs v.natAbs ≤ (u-v).natAbs))
      (abc_add he hk h h₁ h₂ e)
  · have h' := abc_add he hk h h₂ h₃ e
    rw [show v.natAbs.gcd (u-v).natAbs = u.natAbs.gcd v.natAbs by
      rw [← e, Nat.gcd_comm (_+_), Nat.gcd_self_add_right],
      show v.natAbs * (u-v).natAbs * u.natAbs = u.natAbs * v.natAbs * (u-v).natAbs by ring] at h'
    rwa [max_eq_left (by omega : v.natAbs ≤ u.natAbs)]
  · have h' := abc_add he hk h h₃ h₁ e
    rw [show (u-v).natAbs.gcd u.natAbs = u.natAbs.gcd v.natAbs by
      rw [← e, Nat.gcd_add_self_right, Nat.gcd_comm],
      show (u-v).natAbs * u.natAbs * v.natAbs = u.natAbs * v.natAbs * (u-v).natAbs by ring] at h'
    rwa [max_eq_right (by omega : u.natAbs ≤ v.natAbs)]

/- The five marked factors cost five powers of the height after squaring
   the radical. With epsilon equal to one sixth, raising to the twelfth
   power leaves one full power of the height on the left. -/

lemma powers {h r m U V : ℝ} (hh : 0 < h) (hr : 0 ≤ r) (hm : 1 ≤ m)
    (hU : 0 < U) (hV : 0 < V)
    (h₁ : h^3 ≤ U * r^(1 + (1:ℝ)/6)) (h₂ : r^2 ≤ V * h^5 * m) :
    Real.log h ≤ (U^12 * V^7) * m^24 := by
  have he : (r^(1 + (1:ℝ)/6))^12 = (r^2)^7 := by
    rw [← Real.rpow_mul_natCast hr,
      show (1 + (1:ℝ)/6) * ↑(12:ℕ) = ↑(14:ℕ) by norm_num,
      Real.rpow_natCast, ← pow_mul]
  apply finish_height _ _ _ hh hm (by positivity)
  calc
    h^36 = (h^3)^12 := by rw [← pow_mul]
    _ ≤ (U * r^(1 + (1:ℝ)/6))^12 := pow_le_pow_left₀ (by positivity) h₁ _
    _ = U^12 * (r^2)^7 := by rw [mul_pow, he]
    _ ≤ U^12 * (V * h^5 * m)^7 := by gcongr
    _ = _ := by ring

def abcProduct (a b : ℤ) := (A a b).natAbs * (C a b).natAbs * (B a b).natAbs

lemma product_ne {a b : ℤ} (ht : T a b ≠ 0) :
    A a b ≠ 0 ∧ B a b ≠ 0 ∧ C a b ≠ 0 ∧ abcProduct a b ≠ 0 := by
  simp only [T, ne_eq, mul_eq_zero, not_or] at ht
  obtain ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := ht
  have ha : A a b ≠ 0 := mul_ne_zero (pow_ne_zero _ h₁) h₂
  have hb : B a b ≠ 0 := mul_ne_zero (pow_ne_zero _ h₃) h₄
  have hc : C a b ≠ 0 := mul_ne_zero (by decide) (pow_ne_zero _ h₅)
  exact ⟨ha,hb,hc,mul_ne_zero (mul_ne_zero (Int.natAbs_ne_zero.mpr ha)
    (Int.natAbs_ne_zero.mpr hc)) (Int.natAbs_ne_zero.mpr hb)⟩

lemma cubic_bound {K : ℝ} (hk : 0 < K) (habc : SignedBound K)
    (a b : ℤ) (hb : 0 < b) (cop : a.natAbs.Coprime b.natAbs) (ht : T a b ≠ 0) :
    (↑(max a.natAbs b.natAbs) : ℝ)^3 ≤
      (8 * (2 * 32^3) * K) * (rad (abcProduct a b) : ℝ)^(1 + (1:ℝ)/6) := by
  obtain ⟨hA,hB,hC,_⟩ := product_ne ht
  have hc : A a b - C a b = -B a b := by rw [← cubic]; ring
  have est := habc (A a b) (C a b) hA hC (hc.symm ▸ neg_ne_zero.mpr hB)
  rw [hc, Int.natAbs_neg] at est
  have step : (max a.natAbs b.natAbs)^3 ≤ 8 * max (A a b).natAbs (C a b).natAbs := by
    apply Int.ofNat_le.mp
    simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_max, Nat.cast_ofNat, Int.natCast_natAbs,
      abs_of_pos hb] using height_control a b hb
  have hd : ((A a b).gcd (C a b) : ℝ) ≤ 2 * 32^3 := by
    exact_mod_cast gcd_bound a b cop
  calc
    _ ≤ 8 * (↑(max (A a b).natAbs (C a b).natAbs) : ℝ) := by exact_mod_cast step
    _ ≤ 8 * (((A a b).gcd (C a b) : ℝ) * K *
        (rad (abcProduct a b) : ℝ)^(1 + (1:ℝ)/6)) := mul_le_mul_of_nonneg_left est (by norm_num)
    _ ≤ 8 * ((2 * 32^3) * K * (rad (abcProduct a b) : ℝ)^(1 + (1:ℝ)/6)) := by gcongr
    _ = _ := by ring

def M (x : ℚ) : ℕ :=
  ∏ p ∈ ((G x).num.natAbs.primeFactors.filter fun p =>
    25 < p ∧ Odd ((G x).num.natAbs.factorization p)), p

lemma radical_real (x : ℚ) (hx : G x ≠ 0) (ht : T x.num x.den ≠ 0) :
    (rad (abcProduct x.num x.den) : ℝ)^2 ≤
      ((Nat.factorial 25 : ℝ)^2 * 6^5) * (↑(max x.num.natAbs x.den) : ℝ)^5 * M x := by
  have hm := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx)
  have h := radical_bound _ _ _ (product_ne ht).2.2.2 (Int.natAbs_ne_zero.mpr ht)
    hm (prime_support x.num x.den) (single_prime x)
  have hu := size_T x.num x.den
  rw [Int.natAbs_natCast] at hu
  have hs : (rad (abcProduct x.num x.den))^2 ≤
      (Nat.factorial 25)^2 * (6 * max x.num.natAbs x.den)^5 * M x :=
    h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu))
  rw [mul_pow, ← mul_assoc] at hs
  exact_mod_cast hs

theorem bound : ∃ H : ℝ, 0 < H ∧ ∀ x : ℚ, G x ≠ 0 →
    Real.log (max (x.num.natAbs : ℝ) x.den) ≤ H * (M x : ℝ)^24 := by
  obtain ⟨K,hk,habc⟩ := signed_abc
  have hf := Nat.factorial_pos 25
  refine ⟨(8*(2*32^3)*K)^12 * ((Nat.factorial 25 : ℝ)^2 * 6^5)^7,
    by positivity, ?_⟩
  intro x hx
  have ht : T x.num x.den ≠ 0 := by
    have hn := Rat.num_ne_zero.mpr hx
    rw [num_eq] at hn
    exact left_ne_zero_of_mul hn
  have hcop : x.num.natAbs.Coprime (x.den : ℤ).natAbs := by
    rw [Int.natAbs_natCast]
    exact x.reduced
  have h₁ := cubic_bound hk habc x.num x.den (by exact_mod_cast x.den_pos) hcop ht
  rw [Int.natAbs_natCast] at h₁
  have hh : 0 < (↑(max x.num.natAbs x.den) : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le x.den_pos (le_max_right _ _))
  have hm : 1 ≤ (M x : ℝ) := Nat.one_le_cast.mpr (odd_prod_pos _)
  rw [← Nat.cast_max]
  exact powers hh (by positivity) hm (by positivity) (by positivity) h₁ (radical_real x hx ht)

end HqqContactHeightAux

theorem Conjectures.CenterManuscripts.HqqContactHeight : (by
  classical
  exact let G := fun x : ℚ => (x^2-1)*(x^2-9)*(x^2-25); let M : ℚ → ℕ := fun x : ℚ => ∏ p ∈ ((G x).num.natAbs.primeFactors.filter fun p => 25 < p ∧ Odd ((G x).num.natAbs.factorization p)), p; let bound := fun H : ℝ => ∀ x : ℚ, G x ≠ 0 → Real.log (max (x.num.natAbs : ℝ) x.den) ≤ H * (M x : ℝ)^24; ∃ H : ℝ, 0 < H ∧ bound H) := by
  exact HqqContactHeightAux.bound
