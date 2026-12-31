
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.ValLocal

/-!
# Tameness for arbitrary Kummer classes

The valuation of the Kummer parameter need not be coprime to `n`.
A first ramification automorphism acts trivially on every initial term.
For a Kummer generator, the ratio between its conjugate and itself is
an `n`-th root of unity, so its residue determines it.
-/


namespace LanglandsGaloisGeo.HasseArfSatake.Valuation

open IntermediateField

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {v : AddValuation L (WithTop ℤ)} {i n p : ℕ} {x π y : L} {s : L ≃ₐ[K] L}

/-- Positive lower groups act trivially on the associated graded ring. -/
theorem LowerAt.initial_term (h : LowerAt v s i) (hi : 0 < i)
    (hπ : v π = 1) (d : ℕ) (hx : v x = ↑(d : ℤ)) : v x < v (s x - x) := by
  have hπ' : π ≠ 0 := nonzero_of_value v (a := 1) hπ
  have hsmall : v π < v (s π - π) := by
    apply lt_of_lt_of_le _ (h π (by rw [hπ]; exact zero_le_one))
    rw [hπ, ← WithTop.coe_one, WithTop.coe_lt_coe]
    omega
  have hs := v.map_eq_of_lt_sub hsmall
  induction d generalizing x with
  | zero =>
    have hx' : 0 ≤ v x := by simp [hx]
    apply lt_of_lt_of_le _ (h x hx')
    rw [hx, WithTop.coe_lt_coe]
    omega
  | succ d ih =>
    have hd : v (x / π) = ↑(d : ℤ) := by
      rw [v.map_div, hx, hπ]
      change (↑(((d + 1 : ℕ) : ℤ) - 1) : WithTop ℤ) = ↑(d : ℤ)
      simp
    have heq : s x - x = s π * (s (x / π) - x / π) + (x / π) * (s π - π) := by
      calc
        _ = s ((x / π) * π) - (x / π) * π := by rw [div_mul_cancel₀ _ hπ']
        _ = _ := by rw [map_mul]; ring
    have hmul : v x = v (x / π) + v π := by
      rw [← v.map_mul, div_mul_cancel₀ _ hπ']
    rw [heq, hmul]
    apply v.map_lt_add
    · rw [v.map_mul, hs, add_comm (v (x / π))]
      exact WithTop.add_lt_add_left (v.ne_top_iff.mpr hπ') (ih hd)
    · rw [v.map_mul]
      exact WithTop.add_lt_add_left (hd ▸ WithTop.coe_ne_top) hsmall

theorem LowerAt.fixes_integral_radical (h : LowerAt v s i) (hi : 0 < i)
    (hπ : v π = 1) (hn : 0 < n) (hn' : v (n : L) = 0)
    (hy : y ≠ 0) (hpow : s (y ^ n) = y ^ n)
    (d : ℕ) (hd : v y = ↑(d : ℤ)) : s y = y := by
  by_contra hne
  have hroot : (s y / y) ^ n = 1 := by
    rw [div_pow, ← map_pow, hpow, div_self (pow_ne_zero n hy)]
  have hsep := tame_separation v hn hroot (mt (div_eq_one_iff_eq hy).mp hne) hn'
  have hval : v (s y - y) = v y := by
    rw [show s y - y = (s y / y - 1) * y by
      rw [div_sub_one hy, div_mul_cancel₀ _ hy], v.map_mul, hsep, zero_add]
  exact (h.initial_term hi hπ d hd).ne hval.symm

theorem LowerAt.fixes_radical (h : LowerAt v s i) (hi : 0 < i)
    (hπ : v π = 1) (hn : 0 < n) (hn' : v (n : L) = 0)
    (hpow : s (y ^ n) = y ^ n) : s y = y := by
  by_cases hz : y = 0
  · rw [hz, map_zero]
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hz)
  rcases le_total 0 a with hpos | hneg
  · exact h.fixes_integral_radical hi hπ hn hn' hz hpow a.toNat (by
      rw [Int.toNat_of_nonneg hpos, ha])
  · apply inv_injective
    rw [← map_inv₀]
    apply h.fixes_integral_radical hi hπ hn hn' (inv_ne_zero hz) _ (-a).toNat
    · rw [v.map_inv, ← ha, Int.toNat_of_nonneg (by omega)]
      rfl
    · rw [inv_pow, map_inv₀, hpow]

/-- For an arbitrary Kummer parameter in the base field all positive
lower groups vanish. This includes unramified and mixed extensions. -/
theorem kummer_tame [Fact p.Prime] [CharP K p]
    (hπ : ∃ π : L, v π = 1) (hgen : K⟮y⟯ = ⊤) (hn : 0 < n)
    (hc : n.Coprime p) {a : K} (hy : y ^ n = algebraMap K L a)
    (s : L ≃ₐ[K] L) (i : ℕ) (hi : 0 < i) : LowerAt v s i ↔ s = 1 := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  constructor
  · intro h
    by_contra hs
    apply generator_moved hgen s hs
    apply h.fixes_radical hi hπ.choose_spec hn (value_natCast v hc)
    rw [hy, s.commutes]
  · rintro rfl x _
    simp

end LanglandsGaloisGeo.HasseArfSatake.Valuation
