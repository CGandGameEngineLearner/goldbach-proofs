
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.GOSDrinfeld.LocalOrders
import Mathlib.Algebra.CharP.Frobenius

/-! # Uniformizers and lower jumps for the two test equations -/
noncomputable section
open scoped Classical
namespace LanglandsGaloisGeo.GOSDrinfeld

namespace Place
variable {K : Type*} [Field K] (P : Place K) {p m n e : ℕ} {t y : K}

theorem frob_unit (hp : 1 < p) {c : K} (hc : c ≠ 0) (h : c^p = c) :
    P.v c = 0 := by
  have hv := P.pow hc p
  rw [h] at hv
  have hzero : ((p : ℤ) - 1) * P.v c = 0 := by linear_combination -hv
  exact (mul_eq_zero.mp hzero).resolve_left (by omega)

theorem cast_unit [Fact p.Prime] [CharP K p] (hn : ¬p ∣ n) :
    (n : K) ≠ 0 ∧ P.v n = 0 := by
  have h := mt (CharP.cast_eq_zero_iff K p n).mp hn
  exact ⟨h, P.frob_unit (Fact.out : p.Prime).one_lt h (map_natCast (frobenius K p) n)⟩

theorem as_pole (hp : p.Prime) (hm : 0 < m) (hpm : p.Coprime m)
    (he : 0 < e) (bound : e ≤ p)
    (ht : t ≠ 0) (vt : P.v t = -(e : ℤ)) (eq : y^p - y = t^m) :
    e = p ∧ y ≠ 0 ∧ P.v y = -(m : ℤ) := by
  have ht' := pow_ne_zero m ht
  have hy : y ≠ 0 := by
    intro h
    rw [h, zero_pow hp.pos.ne', sub_zero] at eq
    exact ht' eq.symm
  have heq : y^p ≠ y := sub_ne_zero.mp (eq ▸ ht' : y^p - y ≠ 0)
  have neg : P.v y < 0 := by
    by_contra! hn
    have h := P.sub (pow_ne_zero p hy) hy heq
    rw [eq, P.pow hy, P.pow ht, vt] at h
    have h₁ : 0 ≤ (p : ℤ) * P.v y := mul_nonneg (by omega) hn
    have h₂ : (m : ℤ) * -(e : ℤ) < 0 := mul_neg_of_pos_of_neg (by omega) (by omega)
    omega
  have hlt : P.v (y^p) < P.v y := by
    rw [P.pow hy]
    simpa using mul_lt_mul_of_neg_right (show (1 : ℤ) < p by exact_mod_cast hp.one_lt) neg
  have hval := (P.sub_eq (pow_ne_zero p hy) hy hlt).2
  rw [eq, P.pow ht, vt, P.pow hy] at hval
  have hdvd : p ∣ e := hpm.dvd_of_dvd_mul_left (by
    rw [← Int.natCast_dvd_natCast, Nat.cast_mul]
    exact ⟨-P.v y, by linear_combination -hval⟩)
  have ep := le_antisymm bound (Nat.le_of_dvd he hdvd)
  subst e
  refine ⟨rfl, hy, ?_⟩
  exact mul_left_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.pos.ne')
    (show (p : ℤ) * P.v y = p * -(m : ℤ) by linear_combination -hval)

theorem uniformizer_exponents (hp : p.Prime) (hpm : p.Coprime m) :
    ∃ (a : ℤ) (b : ℕ), ¬p ∣ b ∧ a * -(p : ℤ) + b * -(m : ℤ) = 1 := by
  let z := -p.gcdB m
  let b := (z % (p : ℤ)).toNat
  have hb : (b : ℤ) = z % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _
    (by exact_mod_cast hp.pos.ne'))
  have hab : (-(p.gcdA m) + m * (z / p)) * -(p : ℤ) + b * -(m : ℤ) = 1 := by
    have hg := Nat.gcd_eq_gcd_ab p m
    rw [hpm.gcd_eq_one, Nat.cast_one] at hg
    rw [hb, eq_sub_of_add_eq (Int.emod_add_mul_ediv z p)]
    dsimp [z]
    linear_combination -hg
  refine ⟨_, b, ?_, hab⟩
  intro h
  have hd : (p : ℤ) ∣ 1 := by
    rw [← hab]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_neg.mpr (dvd_refl _)) _)
      (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr h) _)
  have : p ∣ 1 := by exact_mod_cast hd
  exact hp.ne_one (Nat.dvd_one.mp this)

theorem artin_schreier [Fact p.Prime] [CharP K p]
    (hm : 0 < m) (hpm : p.Coprime m) (he : 0 < e) (bound : e ≤ p)
    (ht : t ≠ 0) (vt : P.v t = -(e : ℤ)) (eq : y^p - y = t^m) :
    e = p ∧ ∃ (a : ℤ) (b : ℕ), P.v (t^a * y^b) = 1 ∧
      ∀ c : K, c ≠ 0 → c^p = c →
        t^a * (y+c)^b - t^a * y^b ≠ 0 ∧
        P.v (t^a * (y+c)^b - t^a * y^b) = m + 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨rfl, hy, vy⟩ := P.as_pole hp hm hpm he bound ht vt eq
  obtain ⟨a, b, hb, hab⟩ := uniformizer_exponents hp hpm
  have hπ := mul_ne_zero (zpow_ne_zero a ht) (pow_ne_zero b hy)
  have vπ : P.v (t^a * y^b) = 1 := by
    rw [P.mul (zpow_ne_zero a ht) (pow_ne_zero b hy), P.zpow ht, P.pow hy, vt, vy, hab]
  refine ⟨rfl, a, b, vπ, ?_⟩
  intro c hc hcp
  have hv : P.v (c/y) = (m : ℤ) := by
    rw [div_eq_mul_inv, P.mul hc (inv_ne_zero hy), P.frob_unit hp.one_lt hc hcp, P.inv hy, vy]
    ring
  obtain ⟨hn, hz⟩ := P.cast_unit hb
  obtain ⟨h₁, h₂⟩ := P.pow_break (div_ne_zero hc hy) (by omega) b hn hz
  have factor : t^a * (y+c)^b - t^a * y^b = t^a * y^b * ((1+c/y)^b - 1) := by
    rw [mul_sub, mul_one, mul_assoc, ← mul_pow, show y * (1+c/y) = y+c by field_simp]
  rw [factor, P.mul hπ h₁, vπ, h₂, hv, add_comm (1 : ℤ) (m : ℤ)]
  exact ⟨mul_ne_zero hπ h₁, rfl⟩

/-- Use y at zero and its inverse at infinity, with the inverse root of unity. -/
theorem kummer [Fact p.Prime] [CharP K p] (hpn : p.Coprime n) (he : 0 < e) (bound : e ≤ n)
    (ht : t ≠ 0) (vt : P.v t = e) (eq : y^n = t) :
    e = n ∧ P.v y = 1 ∧ ∀ ζ : K, ζ ≠ 1 → ζ^n = 1 →
      ζ*y-y ≠ 0 ∧ P.v (ζ*y-y) = 1 := by
  have hn : n ≠ 0 := by omega
  have hy : y ≠ 0 := by
    intro h
    rw [h, zero_pow hn] at eq
    exact ht eq.symm
  have h := P.pow hy n
  rw [eq, vt] at h
  have hd : n ∣ e := Int.natCast_dvd_natCast.mp ⟨_, h⟩
  have en := le_antisymm bound (Nat.le_of_dvd he hd)
  have vy : P.v y = 1 := mul_left_cancel₀ (show (n : ℤ) ≠ 0 by omega)
    (by rw [← h, en, mul_one])
  refine ⟨en, vy, ?_⟩
  intro ζ hz hζ
  have hz0 : ζ ≠ 0 := by
    intro h0
    rw [h0, zero_pow hn] at hζ
    exact zero_ne_one hζ
  have hv := P.pow hz0 n
  rw [hζ, P.one] at hv
  have vu := (mul_eq_zero.mp hv.symm).resolve_left (by omega)
  have vl := P.sub hz0 one_ne_zero hz
  rw [vu, P.one] at vl
  have vd : P.v (ζ-1) = 0 := by
    by_contra hne
    obtain ⟨hc, hv'⟩ := P.cast_unit ((Fact.out : p.Prime).coprime_iff_not_dvd.mp hpn)
    have hbad := (P.pow_break (sub_ne_zero.mpr hz) (by omega) n hc hv').1
    exact hbad (by rw [add_sub_cancel, hζ, sub_self])
  rw [← sub_one_mul, P.mul (sub_ne_zero.mpr hz) hy, vd, vy, zero_add]
  exact ⟨mul_ne_zero (sub_ne_zero.mpr hz) hy, rfl⟩

end Place
end LanglandsGaloisGeo.GOSDrinfeld
