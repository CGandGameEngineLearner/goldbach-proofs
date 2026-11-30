import New.Reduction.Data.PrincipalRaySplitting
import New.Reduction.Zeros.RayClassGenerators
import New.Reduction.Zeros.SplitPrimeWindows
import New.Reduction.Data.FixedRayLevelWindow

/-!
# The split-prime tent of a cyclotomic layer of the ray field is the ideal sum over the base

For a totally complex Galois base `B`, a rational prime above the modulus `q` splits completely
in the ray field of modulus `q` over `B` exactly when it splits completely in `B` and one
(equivalently every) prime of `B` above it lies in the trivial ray class modulo `q`. Hence the
rational split-prime tent sum of `H(μ_M)` is `New.t14SplitPrimeIdealSum`.
-/

noncomputable section
open Finset Real NumberField
open scoped Classical

namespace New

open DedekindZetaZeroFree.AbelianQuotient in
/-- Over a prime splitting completely in the ray field and prime to the modulus, every prime of
the base lies in the trivial ray class. -/
theorem rayIdealClass_eq_one_of_localRay_splitsCompletely (B : Type) [Field B] [NumberField B]
    [IsTotallyComplex B] [Algebra B Ω] (q : ℕ) [NeZero q]
    (hq : Ideal.span {((q : ℕ) : 𝓞 B)} ≠ ⊥) {p : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ q)
    (hs : SplitsCompletely (localRayFixedField B q) p) {w : FinPlace B}
    (hw : w ∈ finPlacesAbove B p) :
    rayIdealClass B (Ideal.span {((q : ℕ) : 𝓞 B)}) hq w.asIdeal = some 1 := by
  have hw' : (p : 𝓞 B) ∈ w.asIdeal := (mem_finPlacesAbove_iff hp).1 hw
  have hqw : (q : 𝓞 B) ∉ w.asIdeal :=
    w.isPrime.notMem_of_isCoprime_of_mem (hp.coprime_iff_not_dvd.mpr hpq).cast hw'
  obtain ⟨β, hβ, hd, -⟩ := localRay_exists_prime_generator B q hp hs w hw' hqw
  have hβ0 : β ≠ 0 := by
    rintro rfl
    exact w.ne_bot (by rw [← hβ]; simp)
  exact (rayIdealClass_eq_one_iff B _ hq _).2 ⟨β, hβ0, hβ, Ideal.mem_span_singleton.2 hd,
    fun φ ↦ Cohomology.isTotallyPositive_of_isTotallyComplex (β : B) φ⟩

open DedekindZetaZeroFree.AbelianQuotient in
/-- A prime splitting completely in a totally complex Galois base, prime to the modulus, with
one prime above it in the trivial ray class, splits completely in the ray field. -/
theorem localRay_splitsCompletely_of_exists_rayIdealClass (B : Type) [Field B] [NumberField B]
    [IsGalois ℚ B] [IsTotallyComplex B] [Algebra B Ω] (q : ℕ) [NeZero q]
    (hq : Ideal.span {((q : ℕ) : 𝓞 B)} ≠ ⊥) {p : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ q)
    (hB : SplitsCompletely B p)
    (h : ∃ v ∈ finPlacesAbove B p,
      rayIdealClass B (Ideal.span {((q : ℕ) : 𝓞 B)}) hq v.asIdeal = some 1) :
    SplitsCompletely (localRayFixedField B q) p := by
  refine localRay_splitsCompletely_of_generators B q hp hB hpq fun w hw ↦ ?_
  obtain ⟨α, -, hα, hc, -⟩ := (rayIdealClass_eq_one_iff B _ hq _).1
    (forall_rayIdealClass_eq_one_of_exists B q hq hp h w ((mem_finPlacesAbove_iff hp).2 hw))
  exact ⟨α, hα, Ideal.mem_span_singleton.1 hc⟩

/-- For a window that lies above the modulus, the cyclotomic level and the discriminant of the
base, the split-prime tent sum of `J = H(μ_M)`, `H` the ray field of modulus `q` over `B`, is
the ideal-theoretic sum over the base. -/
theorem levelSplitTent_eq_t14SplitPrimeIdealSum (B : Type) [Field B] [NumberField B]
    [IsGalois ℚ B] [IsTotallyComplex B] [Algebra B Ω]
    (q : ℕ) [NeZero q] (M : ℕ) [NeZero M] {V : ℝ}
    (hqV : (q : ℝ) ≤ Real.exp V) (hMV : (M : ℝ) ≤ Real.exp V)
    (hdV : ((NumberField.discr B).natAbs : ℝ) ≤ Real.exp V)
    (hq : Ideal.span {((q : ℕ) : 𝓞 B)} ≠ ⊥) :
    levelSplitTent (CyclotomicField M (localRayFixedField B q)) V =
      t14SplitPrimeIdealSum B hq M (Real.exp V) := by
  unfold levelSplitTent t14SplitPrimeIdealSum levelRayWindow
  rw [Finset.sum_filter]
  have hsub : Icc 2 ⌊2 * exp V⌋₊ ⊆ Icc 1 ⌊2 * exp V⌋₊ := Icc_subset_Icc_left (by norm_num)
  rw [Finset.sum_subset hsub (fun p hp1 hp2 ↦ by
    have h1 : p = 1 := by
      simp only [mem_Icc, not_and, not_le] at hp1 hp2
      by_contra hne
      have := hp2 (by omega)
      omega
    subst h1
    exact ite_eq_right fun h ↦ Nat.not_prime_one h.1)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p.Prime
  swap
  · rw [ite_eq_right fun h ↦ hp h.1, ite_eq_right fun h ↦ hp h.1]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have htw : tentWeight (1 / 8) (Real.log ((p : ℝ) / Real.exp V)) =
      max 0 (1 - 8 * |log (p : ℝ) - V - 1 / 8|) := by
    unfold tentWeight
    rw [Real.log_div hp0 (Real.exp_ne_zero V), Real.log_exp]
    congr 1
    ring
  by_cases hw : log (p : ℝ) ∈ Set.Ioo V (V + 1 / 4)
  swap
  · rw [ite_eq_right fun h ↦ hw h.2.2]
    have hz : max 0 (1 - 8 * |log (p : ℝ) - V - 1 / 8|) = 0 := by
      apply max_eq_left
      have h1 := le_abs_self (log (p : ℝ) - V - 1 / 8)
      have h2 := neg_le_abs (log (p : ℝ) - V - 1 / 8)
      rcases not_and_or.mp hw with h | h
      · linarith
      · linarith
    rw [htw, hz]
    simp
  have hpe : Real.exp V < p := (lt_log_iff_exp_lt (by exact_mod_cast hp.pos)).mp hw.1
  have hpq : ¬ p ∣ q := fun h ↦ by
    have h1 : q < p := by exact_mod_cast lt_of_le_of_lt hqV hpe
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) h) (by omega)
  have hpM : ¬ p ∣ M := fun h ↦ by
    have h1 : M < p := by exact_mod_cast lt_of_le_of_lt hMV hpe
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne M)) h) (by omega)
  have hdisc : ¬ ((p : ℤ) ∣ NumberField.discr B) := fun h ↦ by
    have h1 : (NumberField.discr B).natAbs < p := by exact_mod_cast lt_of_le_of_lt hdV hpe
    have h2 : 0 < (NumberField.discr B).natAbs :=
      Int.natAbs_pos.2 (NumberField.discr_ne_zero B)
    exact absurd (Nat.le_of_dvd h2 (Int.natCast_dvd.1 h)) (by omega)
  have hZ : (p : ZMod M) = 1 ↔ M ∣ p - 1 := by
    have h := ZMod.natCast_eq_natCast_iff p 1 M
    rw [Nat.cast_one] at h
    rw [h, ← Nat.modEq_iff_dvd' hp.one_le]
    exact ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩
  have hJ := levelPrime_splits_cyclotomic_iff (localRayFixedField B q) hp hpM
  by_cases hs : SplitsCompletely (localRayFixedField B q) p ∧ M ∣ p - 1
  · have hB : SplitsCompletely B p :=
      hs.1.of_algHom hp (IsScalarTower.toAlgHom ℚ B (localRayFixedField B q))
    rw [ite_eq_left ⟨hp, hJ.2 hs, hw⟩, ite_eq_left ⟨hp, hB, hdisc, hZ.2 hs.2⟩,
      Finset.filter_true_of_mem fun w hw ↦
        rayIdealClass_eq_one_of_localRay_splitsCompletely B q hq hp hpq hs.1 hw,
      hB.card_finPlacesAbove hp, htw]
    have hfr : (Module.finrank ℚ B : ℝ) ≠ 0 := by
      exact_mod_cast (Module.finrank_pos (R := ℚ) (M := B)).ne'
    rw [div_self hfr, one_mul]
    rfl
  · rw [ite_eq_right fun h ↦ hs (hJ.1 h.2.1)]
    by_cases hc : p.Prime ∧ SplitsCompletely B p ∧ ¬((p : ℤ) ∣ NumberField.discr B) ∧
        (p : ZMod M) = 1
    · rw [ite_eq_left hc, Finset.filter_eq_empty_iff.2 fun v hv hv1 ↦ hs
        ⟨localRay_splitsCompletely_of_exists_rayIdealClass B q hq hp hpq hc.2.1 ⟨v, hv, hv1⟩,
          hZ.1 hc.2.2.2⟩]
      simp
    · rw [ite_eq_right hc]

end New
