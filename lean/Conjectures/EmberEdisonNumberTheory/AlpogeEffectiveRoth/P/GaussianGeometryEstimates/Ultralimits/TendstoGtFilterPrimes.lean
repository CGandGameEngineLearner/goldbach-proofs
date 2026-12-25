module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.IsBigOCompTendsto

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits.IsBigOReflAsymptoticsTheory
variable {R : UltrafilterFilterAtTopUniformOnData}

theorem primeLtOne {q : ℕ × Nat.Primes → Prop} (h : ∀ᶠ p in R.filterPrimes, q p) :
    ∀ᶠ i in (R.U : Filter ℕ), ∃ P, q (i, P) := by
  by_contra none
  obtain ⟨p, hp, hp'⟩ := (h.and (R.tendstoFilterPrimes.eventually (Ultrafilter.eventually_not.2 none))).exists
  exact hp' ⟨p.2, hp⟩

theorem subsingletonElimInProof_3 {σ : Type} [Fintype σ] (d d' : DecidableEq σ) {Z : σ → submoduleProjectiveVarieties} {E}
    (h : @UltrafilterFilterAtTopUniformOnData.FilterPrimesPrimesCondition R σ _ d Z E) : @UltrafilterFilterAtTopUniformOnData.FilterPrimesPrimesCondition R σ _ d' Z E :=
  Subsingleton.elim d d' ▸ h

theorem tendstoGtLog_6 :
    Tendsto (fun p : ℕ × Nat.Primes => Real.log ((p.2 : ℕ) ^ R.n : ℕ) / R.J p.1) R.filterPrimes (𝓝 0) := by
  have hJImpl := UltrafilterFilterAtTopUniformOnData.tendstoFilter.comp R.tendstoFilterPrimes
  have sq := (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp hJImpl
  refine squeeze_zero' ?_ ?_ sq
  · filter_upwards [hJImpl.eventually_ge_atTop 0] with p hp using div_nonneg (Real.log_natCast_nonneg _) hp
  · filter_upwards [hJImpl.eventually_ge_atTop 1, IndexOfDiscreteTheory.powLeExp_9 (R := R)] with p hp hle
    have pos : (0 : ℝ) < ((p.2 : ℕ) ^ R.n : ℕ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    refine div_le_div_of_nonneg_right ((Real.log_le_iff_le_exp pos).2 (le_trans ?_ hle)) (zero_le_one.trans hp)
    exact le_mul_of_one_le_left pos.le hp

theorem tendstoGtAtTop_18 {D : ∀ p : ℕ × Nat.Primes, MixedSampleSpace → ZMod ((p.2 : ℕ) ^ R.n)} (l : ∀ᶠ p in R.filterPrimes, Loc (D p))
    (h : (fun p => eventProbability fun ω => D p ω ≠ 0) =O[R.filterPrimes] fun p => 1 / R.J p.1) :
    Tendsto (fun p => ResidueGeometry.H (D p)) R.filterPrimes (𝓝 0) := by
  have small : Tendsto (fun p => eventProbability fun ω => D p ω ≠ 0) R.filterPrimes (𝓝 0) :=
    h.trans_tendsto (tendsto_const_nhds.div_atTop (UltrafilterFilterAtTopUniformOnData.tendstoFilter.comp R.tendstoFilterPrimes))
  have binary := (Real.binEntropy_continuous.tendsto' 0 0 Real.binEntropy_zero).comp small
  have count : Tendsto (fun p => (eventProbability fun ω => D p ω ≠ 0) * Real.log ((p.2 : ℕ) ^ R.n : ℕ)) R.filterPrimes (𝓝 0) :=
    (h.mul (isBigO_refl _ _)).trans_tendsto (tendstoGtLog_6.congr fun p => (one_div_mul_eq_div _ _).symm)
  refine squeeze_zero' (.of_forall fun p => ResidueGeometry.valueNonneg_20 _) (l.mono fun p hp => ?_) (by simpa using binary.add count)
  simpa [ZMod.card] using ResidueGeometry.binEntropyBound_2 hp 0

theorem tendstoGtFilterPrimes {Z : Unit → submoduleProjectiveVarieties} {E E'} (h : R.FilterPrimesPrimesCondition Z E) (h' : R.FilterPrimesPrimesCondition Z E') :
    Tendsto (fun p => ResidueGeometry.H fun ω => E p () ω - E' p () ω) R.filterPrimes (𝓝 0) := by
  refine tendstoGtAtTop_18 ((h.1.and h'.1).mono fun p hp => (hp.1.1.evalEqZero hp.2.1).comp fun c => c.1 () - c.2 ()) ?_
  refine IndexOfDiscreteTheory.fIdentity_5 (h.2.add h'.2) (fun _ => IndexOfDiscreteTheory.valueNonneg_6 _) (.of_forall fun p => ?_)
  refine le_trans (measureReal_mono fun ω hω => ?_) (measureReal_union_le _ _)
  by_contra agree
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at agree
  exact hω (by rw [agree.1, agree.2, sub_self])

end ArithmeticProofFramework.Ultralimits.IsBigOReflAsymptoticsTheory
