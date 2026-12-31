
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.ValTame
import Mathlib.RingTheory.HahnSeries.Valuation
import Mathlib.RingTheory.HahnSeries.Summable

/-!
# Artin–Schreier reduction over the Laurent series field

Here `k⟦ℤ⟧` is Mathlib's underlying type for `LaurentSeries k`. An
Artin–Schreier class is minimized over translations by `bᵖ - b`.
Over a finite coefficient field, Frobenius is surjective, so the leading
coefficient of any pole of order divisible by `p` can be cancelled.
-/


namespace LanglandsGaloisGeo.HasseArfSatake.Valuation

open HahnSeries IntermediateField

variable {k : Type*} [Field k] {p : ℕ}

/-- Pole order of a Laurent series. The zero series has pole order zero. -/
noncomputable def pole (f : k⟦ℤ⟧) : ℕ := (-f.order).toNat

/-- Least pole order occurring among representatives of the additive class. -/
noncomputable def reducedPole (p : ℕ) (f : k⟦ℤ⟧) : ℕ :=
  sInf (Set.range fun b => pole (f - (b ^ p - b)))

theorem reducedPole_le (p : ℕ) (f b : k⟦ℤ⟧) :
    reducedPole p f ≤ pole (f - (b ^ p - b)) :=
  Nat.sInf_le (Set.mem_range_self b)

theorem reducedPole_attained (p : ℕ) (f : k⟦ℤ⟧) :
    ∃ b, pole (f - (b ^ p - b)) = reducedPole p f :=
  Nat.sInf_mem (Set.range_nonempty _)

theorem pole_order {f : k⟦ℤ⟧} (hf : 0 < pole f) : f.order = -(pole f : ℤ) := by
  unfold pole at *
  omega

theorem pole_ne_zero {f : k⟦ℤ⟧} (hf : 0 < pole f) : f ≠ 0 := by
  rintro rfl
  simp [pole] at hf

theorem pole_strictly_smaller {f g : k⟦ℤ⟧} (hf : 0 < pole f)
    (hg : f.orderTop < g.orderTop) : pole g < pole f := by
  by_cases hz : g = 0
  · simpa [hz, pole] using hf
  rw [← order_eq_orderTop_of_ne_zero (pole_ne_zero hf), ← order_eq_orderTop_of_ne_zero hz,
    WithTop.coe_lt_coe] at hg
  unfold pole at *
  omega

variable [Finite k] [Fact p.Prime] [CharP k p]

theorem cancel_leading_pole {f : k⟦ℤ⟧} (hf : 0 < pole f) (hd : p ∣ pole f) :
    ∃ b, pole (f - (b ^ p - b)) < pole f := by
  obtain ⟨d, hd⟩ := hd
  have hdp : 0 < d := Nat.pos_of_ne_zero fun hz => by
    rw [hd, hz, mul_zero] at hf
    exact lt_irrefl _ hf
  have hlt : d < pole f := by
    rw [hd]
    simpa only [one_mul] using
      Nat.mul_lt_mul_of_pos_right (Fact.out (p := p.Prime)).one_lt hdp
  obtain ⟨c, hc⟩ := Finite.surjective_of_injective (frobenius_inj k p) f.leadingCoeff
  change c ^ p = f.leadingCoeff at hc
  let b := single (-(d : ℤ)) c
  have hb : b ^ p = single f.order f.leadingCoeff := by
    have hg : p • (-(d : ℤ)) = f.order := by
      rw [pole_order hf, hd, Int.natCast_mul, nsmul_eq_mul, mul_neg]
    rw [show b = single (-(d : ℤ)) c by rfl, single_pow, hc, hg]
  refine ⟨b, pole_strictly_smaller hf ?_⟩
  rw [sub_sub_eq_add_sub, add_sub_right_comm, ← order_eq_orderTop_of_ne_zero (pole_ne_zero hf)]
  apply lt_of_lt_of_le _ min_orderTop_le_orderTop_add
  apply lt_min
  · rw [hb]
    exact le_orderTop_of_leadingCoeff_eq (order_eq_orderTop_of_ne_zero (pole_ne_zero hf)).symm
      (orderTop_single (leadingCoeff_ne_zero.mpr (pole_ne_zero hf))) leadingCoeff_of_single.symm
  · exact lt_orderTop_single (by rw [pole_order hf]; omega)

/-- A positive minimal pole order is automatically prime to the characteristic. -/
theorem reducedPole_coprime (f : k⟦ℤ⟧) (hf : 0 < reducedPole p f) :
    (reducedPole p f).Coprime p := by
  apply Nat.Coprime.symm
  apply (Fact.out (p := p.Prime)).coprime_iff_not_dvd.mpr
  intro hd
  obtain ⟨b, hb⟩ := reducedPole_attained p f
  rw [← hb] at hf hd
  obtain ⟨c, hc⟩ := cancel_leading_pole hf hd
  have : CharP k⟦ℤ⟧ p := charP_of_injective_algebraMap (algebraMap k k⟦ℤ⟧).injective p
  have heq : f - (b ^ p - b) - (c ^ p - c) = f - ((b + c) ^ p - (b + c)) := by
    rw [add_pow_char]
    ring
  rw [heq, hb] at hc
  exact (reducedPole_le p f (b + c)).not_gt hc

end LanglandsGaloisGeo.HasseArfSatake.Valuation
