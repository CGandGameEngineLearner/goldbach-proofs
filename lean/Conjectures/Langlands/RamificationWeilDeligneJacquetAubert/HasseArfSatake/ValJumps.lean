
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.Valuation

/-!
# The Artin–Schreier and tame Kummer computations

Let `t` be a base uniformizer. We only use the elementary upper bound on its
value upstairs. In particular, total ramification is a consequence of the
equation, coprimality, and the degree bound. The ring automorphisms may be
indexed by any group whose nonidentity elements move `y`.
-/


namespace LanglandsGaloisGeo.HasseArfSatake.Valuation

variable {L : Type*} [Field L] (v : AddValuation L (WithTop ℤ))
  {p m n e : ℕ} {t y w : L}

theorem kummer_value (he : 0 < e) (hen : e ≤ n)
    (ht : v t = ↑(e : ℤ)) (h : y ^ n = t) : e = n ∧ v y = 1 := by
  have hn : 0 < n := he.trans_le hen
  have hy : y ≠ 0 := fun hz =>
    nonzero_of_value v ht (by rw [← h, hz, zero_pow hn.ne'])
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hy)
  rw [← h, v.map_pow, ← ha, ← WithTop.coe_nsmul, WithTop.coe_inj, nsmul_eq_mul] at ht
  have hd : n ∣ e := Int.natCast_dvd_natCast.mp ⟨a, ht.symm⟩
  have heq := le_antisymm hen (Nat.le_of_dvd he hd)
  rw [heq] at ht
  refine ⟨heq, ?_⟩
  rw [← ha, ← WithTop.coe_one, WithTop.coe_inj]
  exact mul_left_cancel₀ (by omega : (n : ℤ) ≠ 0) (ht.trans (mul_one _).symm)

variable [Fact p.Prime]

/-- Exact pole order and ramification index, derived before choosing
a uniformizer. No assumption on the residue field is used. -/
theorem artinSchreier_pole_value (he : 0 < e) (hep : e ≤ p) (hm : 0 < m)
    (hc : m.Coprime p) (hw : v w = ↑(-((m : ℤ) * e))) (h : y ^ p - y = w) :
    e = p ∧ v y = ↑(-(m : ℤ)) := by
  have hp := Fact.out (p := p.Prime)
  have hy : y ≠ 0 := by
    intro hz
    rw [hz, zero_pow hp.ne_zero, sub_zero] at h
    exact nonzero_of_value v hw h.symm
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hy)
  have hv := (congrArg v h).trans hw
  have hv' : v (y ^ p) = ↑((p : ℤ) * a) := by
    rw [v.map_pow, ← ha, ← WithTop.coe_nsmul, nsmul_eq_mul]
  have han : a < 0 := by
    by_contra! han
    have hle : 0 ≤ v (y ^ p - y) := v.map_le_sub
      (by rw [hv', ← WithTop.coe_zero, WithTop.coe_le_coe]; exact mul_nonneg (by omega) han)
      (by rwa [← ha, ← WithTop.coe_zero, WithTop.coe_le_coe])
    rw [hv, ← WithTop.coe_zero, WithTop.coe_le_coe] at hle
    have hme : 0 < (m : ℤ) * e := mul_pos (by omega) (by omega)
    omega
  have hpole : v (y ^ p) < v y := by
    rw [hv', ← ha, WithTop.coe_lt_coe]
    simpa only [one_mul] using mul_lt_mul_of_neg_right (show (1 : ℤ) < p by
      have := hp.one_lt; omega) han
  rw [v.map_sub_eq_of_lt_left hpole, hv', WithTop.coe_inj] at hv
  have hd : p ∣ m * e := Int.natCast_dvd_natCast.mp ⟨-a, by
    rw [Int.natCast_mul, mul_neg, hv, neg_neg]⟩
  have heq := le_antisymm hep (Nat.le_of_dvd he (hc.symm.dvd_of_dvd_mul_left hd))
  rw [heq, mul_comm (m : ℤ), ← mul_neg] at hv
  exact ⟨heq, ha.symm.trans (congrArg _ (mul_left_cancel₀ (by omega : (p : ℤ) ≠ 0) hv))⟩

omit [Fact p.Prime] in
theorem inverse_value (ht : v t = ↑(e : ℤ)) (m : ℕ) :
    v (t ^ m)⁻¹ = ↑(-((m : ℤ) * e)) := by
  rw [v.map_inv, v.map_pow, ht, ← WithTop.coe_nsmul, nsmul_eq_mul]
  rfl

theorem artinSchreier_value (he : 0 < e) (hep : e ≤ p) (hm : 0 < m)
    (hc : m.Coprime p) (ht : v t = ↑(e : ℤ)) (h : y ^ p - y = (t ^ m)⁻¹) :
    e = p ∧ v y = ↑(-(m : ℤ)) :=
  artinSchreier_pole_value v he hep hm hc (inverse_value v ht m) h

variable [CharP L p]

/-- The additive translation parameter is fixed by Frobenius. -/
theorem artinSchreier_translation (h : y ^ p - y = w) (s : L ≃+* L)
    (hw : s w = w) (hy : s y ≠ y) : v (s y - y) = 0 := by
  apply value_pow_fixed v (Fact.out (p := p.Prime)).one_lt (sub_ne_zero.mpr hy)
  have hs := congrArg s h
  rw [map_sub, map_pow, hw, ← h] at hs
  rw [sub_pow_char]
  rw [sub_eq_iff_eq_add.mp hs]
  ring

/-- The tame generator is itself a uniformizer. -/
theorem kummer_displacement (hc : n.Coprime p) (hn : 0 < n)
    (hv : v y = 1) (h : y ^ n = t) (s : L ≃+* L)
    (ht : s t = t) (hy : s y ≠ y) : v (s y - y) = 1 := by
  have hy' : y ≠ 0 := nonzero_of_value v (a := 1) hv
  have hunit : (s y / y) ^ n = 1 := by
    rw [div_pow, ← map_pow, h, ht]
    exact div_self (h ▸ pow_ne_zero n hy')
  have hne : s y / y ≠ 1 := fun heq => hy ((div_eq_one_iff_eq hy').mp heq)
  have hv' := tame_separation v hn hunit hne (value_natCast v hc)
  rw [show s y - y = (s y / y - 1) * y by
    rw [div_sub_one hy', div_mul_cancel₀ _ hy'], v.map_mul, hv', hv, zero_add]

/-- The wild uniformizer transforms by a principal unit whose difference
from one has order `m`. The exponent `b` is prime to `p`. -/
theorem artinSchreier_displacement (hm : 0 < m) (hv : v y = ↑(-(m : ℤ)))
    (h : y ^ p - y = w) {a b : ℕ} (hc : b.Coprime p)
    (hπ : v (t ^ a * y ^ b) = 1) (s : L ≃+* L) (ht : s t = t) (hw : s w = w) (hy : s y ≠ y) :
    v (s (t ^ a * y ^ b) - t ^ a * y ^ b) = ↑((m : ℤ) + 1) := by
  have hy' := nonzero_of_value v hv
  have hu : v (s y / y - 1) = ↑(m : ℤ) := by
    rw [div_sub_one hy', v.map_div, artinSchreier_translation v h s hw hy, hv,
      ← WithTop.coe_zero]
    change (↑((0 : ℤ) - -(m : ℤ)) : WithTop ℤ) = ↑(m : ℤ)
    rw [sub_neg_eq_add, zero_add]
  have hpos : 0 < v (s y / y - 1) := by
    rw [hu, ← WithTop.coe_zero, WithTop.coe_lt_coe]
    omega
  have heq : s (t ^ a * y ^ b) - t ^ a * y ^ b =
      ((s y / y) ^ b - 1) * (t ^ a * y ^ b) := by
    rw [map_mul, map_pow, map_pow, ht, sub_mul, one_mul, div_pow, mul_left_comm,
      div_mul_cancel₀ _ (pow_ne_zero b hy')]
  rw [heq, v.map_mul, hπ, value_power_sub_one v hpos (value_natCast v hc), hu,
    WithTop.coe_add, WithTop.coe_one]

variable {G : Type*} [Group G] (σ : G → L ≃+* L)

/-- Break zero for a tame Kummer extension `yⁿ = t`. -/
theorem kummer_jump (he : 0 < e) (hen : e ≤ n) (hc : n.Coprime p)
    (ht : v t = ↑(e : ℤ)) (h : y ^ n = t)
    (hfix : ∀ g, σ g t = t) (hmove : ∀ g, g ≠ 1 → σ g y ≠ y) :
    ∃ π : L, v π = 1 ∧ ∀ g : G, g ≠ 1 → v (σ g π - π) = 1 := by
  have hv := (kummer_value v he hen ht h).2
  exact ⟨y, hv, fun g hg =>
    kummer_displacement v hc (he.trans_le hen) hv h (σ g) (hfix g) (hmove g hg)⟩

/-- Break `m` for an Artin–Schreier extension `yᵖ - y = w`. -/
theorem artinSchreier_pole_jump (he : 0 < e) (hep : e ≤ p) (hm : 0 < m) (hc : m.Coprime p)
    (ht : v t = ↑(e : ℤ)) (hw : v w = ↑(-((m : ℤ) * e))) (h : y ^ p - y = w)
    (hfix : ∀ g, σ g t = t) (hfixw : ∀ g, σ g w = w) (hmove : ∀ g, g ≠ 1 → σ g y ≠ y) :
    ∃ π : L, v π = 1 ∧ ∀ g : G, g ≠ 1 → v (σ g π - π) = ↑((m : ℤ) + 1) := by
  obtain ⟨heq, hv⟩ := artinSchreier_pole_value v he hep hm hc hw h
  obtain ⟨a, b, hab, hb⟩ := uniformizer_exponents hm hc
  have hπ : v (t ^ a * y ^ b) = 1 := by
    rw [v.map_mul, v.map_pow, v.map_pow, ht, hv, heq, ← WithTop.coe_nsmul,
      ← WithTop.coe_nsmul, ← WithTop.coe_add, nsmul_eq_mul, nsmul_eq_mul,
      mul_neg, ← sub_eq_add_neg, hab, WithTop.coe_one]
  exact ⟨_, hπ, fun g hg =>
    artinSchreier_displacement v hm hv h hb hπ (σ g) (hfix g) (hfixw g) (hmove g hg)⟩

/-- Break `m` for an Artin–Schreier extension `yᵖ - y = t⁻ᵐ`. -/
theorem artinSchreier_jump (he : 0 < e) (hep : e ≤ p) (hm : 0 < m) (hc : m.Coprime p)
    (ht : v t = ↑(e : ℤ)) (h : y ^ p - y = (t ^ m)⁻¹)
    (hfix : ∀ g, σ g t = t) (hmove : ∀ g, g ≠ 1 → σ g y ≠ y) :
    ∃ π : L, v π = 1 ∧ ∀ g : G, g ≠ 1 → v (σ g π - π) = ↑((m : ℤ) + 1) :=
  artinSchreier_pole_jump v σ he hep hm hc ht (inverse_value v ht m) h hfix
    (fun g => by rw [map_inv₀, map_pow, hfix]) hmove

end LanglandsGaloisGeo.HasseArfSatake.Valuation
