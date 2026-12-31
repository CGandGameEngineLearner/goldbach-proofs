
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prime-to-characteristic powers and the uniformizer in a wild extension

The additive valuation takes values in `WithTop ℤ`. In particular the calculation
of a lower break never assigns a finite value to the zero displacement.
-/


namespace LanglandsGaloisGeo.HasseArfSatake.Valuation

variable {L : Type*} [Field L] (v : AddValuation L (WithTop ℤ))
  {p m n e : ℕ} {t y u : L}

theorem nonzero_of_value {a : ℤ} (h : v y = ↑a) : y ≠ 0 :=
  (v.ne_top_iff).mp (h ▸ WithTop.coe_ne_top)

/-- Every nonzero element fixed by a nontrivial power has valuation zero. -/
theorem value_pow_fixed (hp : 1 < p) (hy : y ≠ 0) (h : y ^ p = y) : v y = 0 := by
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hy)
  have hv := congrArg v h
  rw [v.map_pow, ← ha, ← WithTop.coe_nsmul, WithTop.coe_inj, nsmul_eq_mul] at hv
  rw [← ha, WithTop.coe_eq_zero]
  apply (mul_eq_zero.mp (show ((p : ℤ) - 1) * a = 0 by
    rw [sub_mul, one_mul, hv, sub_self])).resolve_left
  omega

theorem power_near_one (hu : 0 < v (u - 1)) (i : ℕ) : 0 < v (u ^ i - 1) := by
  have hv : v u = 0 := (v.map_eq_of_lt_sub ((v.map_one).symm ▸ hu : v 1 < v (u - 1))).trans
    v.map_one
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show u ^ (i + 1) - 1 = (u ^ i - 1) * u + (u - 1) by ring]
    apply v.map_lt_add _ hu
    rwa [v.map_mul, hv, add_zero]

/-- The derivative of the power map at one is a unit, so it preserves
the order of the difference from one. This works also for `u = 1`. -/
theorem value_power_sub_one (hu : 0 < v (u - 1)) (hn : v (n : L) = 0) :
    v (u ^ n - 1) = v (u - 1) := by
  have hsum : 0 < v (∑ i ∈ Finset.range n, (u ^ i - 1)) :=
    v.map_lt_sum (by simp) (fun i _ => power_near_one v hu i)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_one] at hsum
  rw [← geom_sum_mul, v.map_mul, v.map_eq_of_lt_sub (by rw [hn]; exact hsum), hn, zero_add]

theorem root_of_unity_value (hn : 0 < n) (h : u ^ n = 1) : v u = 0 := by
  apply value_pow_fixed v (show 1 < n + 1 by omega)
  · intro hu
    rw [hu, zero_pow hn.ne'] at h
    exact zero_ne_one h
  · rw [pow_succ, h, one_mul]

/-- Any nonidentity root of unity of order prime to the residue
characteristic remains nonidentity in the residue field. -/
theorem tame_separation (hn : 0 < n) (h : u ^ n = 1) (hu : u ≠ 1)
    (hn' : v (n : L) = 0) : v (u - 1) = 0 := by
  have hv := root_of_unity_value v hn h
  apply le_antisymm _ (v.map_le_sub hv.ge v.map_one.ge)
  by_contra! hpos
  have he := value_power_sub_one v hpos hn'
  rw [h, sub_self, v.map_zero] at he
  exact v.ne_top_iff.mpr (sub_ne_zero.mpr hu) he.symm

variable [Fact p.Prime] [CharP L p]

theorem value_natCast (hc : n.Coprime p) : v (n : L) = 0 := by
  have hp := Fact.out (p := p.Prime)
  apply value_pow_fixed v hp.one_lt
  · rw [Ne, CharP.cast_eq_zero_iff L p n]
    exact hp.coprime_iff_not_dvd.mp hc.symm
  · exact map_natCast (frobenius L p) n

/-- Positive exponents for a monomial of valuation one. The congruence
`b * m ≡ -1 [MOD p]` also gives exactly the unit needed for the derivative. -/
theorem uniformizer_exponents (hm : 0 < m) (hc : m.Coprime p) :
    ∃ a b : ℕ, (a : ℤ) * p - (b : ℤ) * m = 1 ∧ b.Coprime p := by
  have hp := Fact.out (p := p.Prime)
  have h := Nat.gcd_eq_gcd_ab p m
  rw [hc.symm.gcd_eq_one, Int.natCast_one] at h
  let x := p.gcdA m
  let z := p.gcdB m
  let k := (x.natAbs : ℤ) + z.natAbs
  have hk : 0 ≤ k := by unfold k; omega
  have h₁ : 0 ≤ x + k * m := by
    have hkm : k * 1 ≤ k * (m : ℤ) := mul_le_mul_of_nonneg_left (by omega) hk
    rw [mul_one] at hkm
    have hx : -x ≤ k := by unfold k; omega
    omega
  have h₂ : 0 ≤ k * p - z := by
    have hkp : k * 1 ≤ k * (p : ℤ) := mul_le_mul_of_nonneg_left (by have := hp.pos; omega) hk
    rw [mul_one] at hkp
    have hz : z ≤ k := by unfold k; omega
    omega
  let a := (x + k * m).toNat
  let b := (k * p - z).toNat
  have hunit : (a : ℤ) * p - (b : ℤ) * m = 1 := by
    unfold a b
    rw [Int.toNat_of_nonneg h₁, Int.toNat_of_nonneg h₂, h]
    unfold x z
    ring
  refine ⟨a, b, hunit, Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr ?_)⟩
  intro hd
  have hdiv : (p : ℤ) ∣ (1 : ℤ) := hunit ▸
    dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd) _)
  have hdiv' : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa)
  exact hp.not_dvd_one hdiv'

end LanglandsGaloisGeo.HasseArfSatake.Valuation
