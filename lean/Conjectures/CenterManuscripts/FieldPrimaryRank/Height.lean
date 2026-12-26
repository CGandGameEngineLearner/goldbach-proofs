import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.HeightIdeal

namespace PRank
noncomputable section
open scoped nonZeroDivisors NNReal ENNReal
open NumberField NumberField.InfinitePlace IsDedekindDomain FractionalIdeal
open NumberField.mixedEmbedding Module MeasureTheory

variable {M : Type} [Field M] [NumberField M]

def heightBound (n m s D : ℕ) := (2^n * (D+1) * s^n)^m

private lemma minkUpper (I : (Fr M)ˣ) :
    (minkowskiBound M I).toReal <
      2^Module.finrank ℚ M * ((discr M).natAbs + (1:ℝ)) * (absNorm (I : Fr M):ℝ) := by
  classical
  have hpos : 0 < (absNorm (I : Fr M) : ℝ) :=
    Rat.cast_pos.mpr (lt_of_le_of_ne (absNorm_nonneg _) (Ne.symm
      (FractionalIdeal.absNorm_eq_zero_iff.not.mpr I.ne_zero)))
  have hsq : √|(discr M:ℝ)| < (discr M).natAbs + (1:ℝ) := by
    rw [show ((discr M).natAbs:ℝ) = |(discr M:ℝ)| by rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]]
    exact (Real.sqrt_lt' (by positivity)).mpr (by nlinarith [abs_nonneg (discr M:ℝ)])
  have hco := covolume_idealLattice M I
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ (fundamentalDomain_idealLattice M I),
    measureReal_def] at hco
  rw [minkowskiBound,ENNReal.toReal_mul,hco,ENNReal.toReal_pow,ENNReal.toReal_ofNat,
    mixedEmbedding.finrank]
  have h2 := pow_le_one₀ (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)
    (n:=nrComplexPlaces M)
  have hx := (mul_le_of_le_one_left (Real.sqrt_nonneg |(discr M:ℝ)|) h2).trans_lt hsq
  convert mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hx hpos)
    (by positivity : (0:ℝ) < 2^Module.finrank ℚ M) using 1 <;> ring

open scoped Classical in
private lemma volumeLower (f : InfinitePlace M → ℝ≥0) :
    (∏ w : InfinitePlace M, (f w : ℝ) ^ w.mult) ≤ (volume (convexBodyLT M f)).toReal := by
  classical
  rw [convexBodyLT_volume,ENNReal.toReal_mul,ENNReal.coe_toReal,ENNReal.coe_toReal,
    NNReal.coe_prod]
  simp only [NNReal.coe_pow]
  exact le_mul_of_one_le_left (by positivity)
    (by exact_mod_cast one_le_convexBodyLTFactor M)

private lemma radii (m : ℕ) (hm : 0 < m) (a : Mˣ) (B : ℝ) (hB : 0 < B) :
    ∃ f : InfinitePlace M → ℝ≥0,
      (∀ w, w (a:M) * (f w:ℝ)^m = B) ∧
      (|Algebra.norm ℚ (a:M)|:ℚ) * (∏ w : InfinitePlace M, (f w : ℝ)^w.mult)^m =
        B^Module.finrank ℚ M := by
  classical
  have ha (w : InfinitePlace M) : 0 < w (a:M) := pos_iff.mpr a.ne_zero
  let f : InfinitePlace M → ℝ≥0 := fun w => ⟨(B / w (a:M))^((m:ℝ)⁻¹),
    Real.rpow_nonneg (div_pos hB (ha w)).le _⟩
  have hf (w : InfinitePlace M) : w (a:M) * (f w:ℝ)^m = B := by
    change w (a:M) * ((B / w (a:M))^((m:ℝ)⁻¹))^m = B
    rw [Real.rpow_inv_natCast_pow (div_pos hB (ha w)).le hm.ne',mul_div_cancel₀ _ (ha w).ne']
  refine ⟨f,hf,?_⟩
  rw [← prod_eq_abs_norm,← Finset.prod_pow,← Finset.prod_mul_distrib,← sum_mult_eq (K:=M),
    ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro w _
  rw [pow_right_comm,← mul_pow,hf]

/-- Uniform archimedean representatives for classes whose principal valuations are
multiples of m away from the primes above s. -/
theorem height (m s : ℕ) (hm : 0 < m) (hs : 0 < s) (a : Mˣ)
    (ha : ∀ p : HeightOneSpectrum (𝓞 M), (s : 𝓞 M) ∉ p.asIdeal →
      (m:ℤ) ∣ count M p (spanSingleton (𝓞 M)⁰ (a:M))) :
    ∃ b : Mˣ, IsIntegral ℤ ((a:M)*(b:M)^m) ∧
      ∀ σ : M →+* ℂ, ‖σ ((a:M)*(b:M)^m)‖ ≤
        (heightBound (Module.finrank ℚ M) m s (discr M).natAbs : ℝ) := by
  classical
  obtain ⟨I,hint,hn⟩ := adjustIdeal m s hm hs a ha
  let n := Module.finrank ℚ M
  let D := (discr M).natAbs
  let B := heightBound n m s D
  let C : ℝ := 2^n * ((D:ℝ)+1)
  let A : ℝ := ↑|Algebra.norm ℚ (a:M)|
  let J : ℝ := ↑(absNorm (I:Fr M))
  have hA : 0 < A := Rat.cast_pos.mpr (abs_pos.mpr (Algebra.norm_ne_zero_iff.mpr a.ne_zero))
  have hB : 0 < B := by unfold B heightBound; positivity
  have hn' : A * J ^ m ≤ ((s:ℝ)^n)^m := by
    unfold A J
    exact_mod_cast hn
  obtain ⟨f,hf,hprod⟩ := radii m hm a B (Nat.cast_pos.mpr hB)
  have hp : C*J ≤ ∏ w : InfinitePlace M, (f w:ℝ)^w.mult := by
    apply le_of_pow_le_pow_left₀ hm.ne' (by positivity)
    apply le_of_mul_le_mul_left _ hA
    calc
      A * (C*J)^m = C^m * (A*J^m) := by rw [mul_pow]; ring
      _ ≤ C^m * ((s:ℝ)^n)^m := mul_le_mul_of_nonneg_left hn' (by unfold C; positivity)
      _ = (B:ℝ) := by simp only [B,heightBound,C,Nat.cast_pow,Nat.cast_mul,Nat.cast_add,
          Nat.cast_one,Nat.cast_ofNat,mul_pow]
      _ ≤ (B:ℝ)^n := le_self_pow₀ (by exact_mod_cast hB : (1:ℝ) ≤ B) Module.finrank_pos.ne'
      _ = _ := hprod.symm
  have hvol : minkowskiBound M I < volume (convexBodyLT M f) := by
    have hlt := (minkUpper I).trans_le (hp.trans (volumeLower f))
    exact lt_of_not_ge (fun h => hlt.not_ge (ENNReal.toReal_mono (minkowskiBound_lt_top M I).ne h))
  obtain ⟨b,hb,h0,hle⟩ := exists_ne_zero_mem_ideal_lt M I hvol
  refine ⟨Units.mk0 b h0,hint b hb,?_⟩
  intro σ
  let w := InfinitePlace.mk σ
  change w ((a:M)*b^m) ≤ (B:ℝ)
  rw [map_mul,map_pow,← hf w]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (apply_nonneg w _) (hle w).le _) (apply_nonneg w _)

end
end PRank
