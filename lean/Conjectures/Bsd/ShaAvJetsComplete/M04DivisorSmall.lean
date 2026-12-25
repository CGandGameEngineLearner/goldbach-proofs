import Conjectures.Bsd.ShaAvJetsComplete.M03Divisor
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.RingTheory.FractionalIdeal.Norm

/-!
Minkowski small-element theorem for divisors (`Divisor.small`), proved
directly from Mathlib's `NumberField.mixedEmbedding.exists_ne_zero_mem_ideal_lt`
without porting SPD/Frames/Place.Frame/Place.Complete.

Source interface: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/RankCircuits/Place/API.lean (Divisor.small)
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvJetsComplete

open Conjectures.Bsd.ShaAvCoarseV1
open NumberField Module Filter Real IsDedekindDomain
open scoped BigOperators nonZeroDivisors NNReal ENNReal

section DivisorSmall

variable {K : Type} [Field K] [NumberField K]

/-- Map a `p`-adic embedding of `K` to the corresponding nonzero prime ideal of `𝓞 K`. -/
def finEmbToSpec {p : Nat.Primes} (v : FinEmb K p) : HeightOneSpectrum (𝓞 K) where
  asIdeal := {
    carrier := {x : 𝓞 K | letI : Fact p.val.Prime := ⟨p.property⟩; ‖v x‖ < 1}
    zero_mem' := by letI : Fact p.val.Prime := ⟨p.property⟩; simp, add_mem' := fun {x y} hx hy => by
      letI : Fact p.val.Prime := ⟨p.property⟩
      change ‖v (x + y)‖ < 1; rw [map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
    smul_mem' := fun r {x} hx => by
      letI : Fact p.val.Prime := ⟨p.property⟩
      change ‖v (r * x)‖ < 1; rw [map_mul, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Pl.finEmb_norm_le_one v r)).trans_lt hx
  }
  isPrime := by
    letI : Fact p.val.Prime := ⟨p.property⟩
    refine ⟨fun htop => ?_, fun {x y} hxy => ?_⟩
    · have h1 : (1 : 𝓞 K) ∈ (⊤ : Ideal (𝓞 K)) := trivial
      rw [← htop] at h1
      change ‖v (1 : K)‖ < 1 at h1
      simp at h1
    · change ‖v (x * y)‖ < 1 at hxy
      rw [map_mul, norm_mul] at hxy
      by_contra hnot
      push Not at hnot
      exact hxy.not_ge (one_le_mul_of_one_le_of_one_le (not_lt.mp hnot.1) (not_lt.mp hnot.2))
  ne_bot := by
    letI : Fact p.val.Prime := ⟨p.property⟩
    intro hbot
    have hp_mem : (p.val : 𝓞 K) ∈ ({x : 𝓞 K | ‖v x‖ < 1} : Set (𝓞 K)) := by
      change ‖v (p.val : 𝓞 K)‖ < 1
      change ‖v (p.val : K)‖ < 1
      rw [map_natCast, Pl.cp_norm_p]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt)
    have h0 : (p.val : 𝓞 K) = 0 := Ideal.mem_bot.mp (hbot ▸ hp_mem)
    exact p.prop.ne_zero (Nat.cast_eq_zero.mp (congrArg Subtype.val h0))

lemma mem_finEmbToSpec_iff {p : Nat.Primes} (v : FinEmb K p) (x : 𝓞 K) :
    x ∈ (finEmbToSpec v).asIdeal ↔ letI : Fact p.val.Prime := ⟨p.property⟩; ‖v x‖ < 1 := .rfl

lemma finEmbToSpec_contains_p {p : Nat.Primes} (v : FinEmb K p) :
    (p.val : 𝓞 K) ∈ (finEmbToSpec v).asIdeal := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  change ‖v (p.val : K)‖ < 1
  rw [map_natCast, Pl.cp_norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt)

lemma finEmb_norm_eq_one_of_notMem {p : Nat.Primes} (v : FinEmb K p) {x : 𝓞 K}
    (hx : x ∉ (finEmbToSpec v).asIdeal) :
    letI : Fact p.val.Prime := ⟨p.property⟩; ‖v x‖ = 1 := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  exact le_antisymm (Pl.finEmb_norm_le_one v x) (not_lt.mp hx)

/-- The finite set of prime ideals of `𝓞 K` containing `p`. -/
def primesOver (K : Type) [Field K] [NumberField K] (p : Nat.Primes) :
    Finset (HeightOneSpectrum (𝓞 K)) := by
  classical
  have hne : Ideal.span {(p.val : 𝓞 K)} ≠ 0 := by
    rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
    exact fun h => p.prop.ne_zero (Nat.cast_eq_zero.mp (congrArg Subtype.val h))
  exact (Ideal.finite_factors hne).toFinset

lemma mem_primesOver_iff (p : Nat.Primes) (P : HeightOneSpectrum (𝓞 K)) :
    P ∈ primesOver K p ↔ (p.val : 𝓞 K) ∈ P.asIdeal := by
  classical
  simp [primesOver, Ideal.dvd_span_singleton]

lemma finEmbToSpec_mem_primesOver {p : Nat.Primes} (v : FinEmb K p) :
    finEmbToSpec v ∈ primesOver K p :=
  (mem_primesOver_iff p _).mpr (finEmbToSpec_contains_p v)

/-- Every nonzero prime ideal of `𝓞 K` lies over a unique rational prime. -/
lemma exists_prime_mem_spec (P : HeightOneSpectrum (𝓞 K)) :
    ∃ p : Nat.Primes, (p.val : 𝓞 K) ∈ P.asIdeal := by
  have hgt : 1 < Ideal.absNorm P.asIdeal := HeightOneSpectrum.one_lt_absNorm P
  have hmem : (Ideal.absNorm P.asIdeal : 𝓞 K) ∈ P.asIdeal := by
    simpa [nsmul_eq_mul] using Ideal.absNorm_mem P.asIdeal
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (by omega : Ideal.absNorm P.asIdeal ≠ 1)
  have hmul : ∃ k, Ideal.absNorm P.asIdeal = q * k := hd
  obtain ⟨k, hk⟩ := hmul
  -- By induction on the prime factorization of absNorm P.asIdeal, some prime factor lies in P.
  suffices ∀ n : ℕ, (n : 𝓞 K) ∈ P.asIdeal → n ≠ 0 → ∃ r : Nat.Primes, (r.val : 𝓞 K) ∈ P.asIdeal by
    exact this _ hmem (by omega)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hn0
    by_cases h1 : n = 1
    · exfalso; subst h1
      exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (by simpa using hn) isUnit_one)
    obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨m, rfl⟩ := hrd
    have hm0 : m ≠ 0 := right_ne_zero_of_mul hn0
    rw [Nat.cast_mul] at hn
    rcases P.isPrime.mem_or_mem hn with hrP | hmP
    · exact ⟨⟨r, hr⟩, hrP⟩
    · exact ih m (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hr.one_lt) hmP hm0

lemma absNorm_spec_eq_prime_pow (p : Nat.Primes) (P : HeightOneSpectrum (𝓞 K))
    (hP : (p.val : 𝓞 K) ∈ P.asIdeal) :
    ∃ f : ℕ, 0 < f ∧ Ideal.absNorm P.asIdeal = p.val ^ f := by
  have hdvd : Ideal.absNorm P.asIdeal ∣ Ideal.absNorm (Ideal.span {(p.val : 𝓞 K)}) :=
    Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_singleton_le_iff_mem P.asIdeal |>.mpr hP)
  have hspan : Ideal.absNorm (Ideal.span {(p.val : 𝓞 K)}) = p.val ^ Module.finrank ℚ K := by
    rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast, RingOfIntegers.rank]
    simp
  rw [hspan] at hdvd
  obtain ⟨f, hf, heq⟩ := (Nat.dvd_prime_pow p.prop).mp hdvd
  refine ⟨f, ?_, heq⟩
  by_contra h0
  push_neg at h0
  have : f = 0 := Nat.le_zero.mp h0
  rw [this, pow_zero] at heq
  exact (HeightOneSpectrum.one_lt_absNorm P).ne' heq

/-- Existence of a local uniformizer at `P` which is a unit at all other primes over `p`. -/
lemma exists_local_unif (p : Nat.Primes) (P : HeightOneSpectrum (𝓞 K))
    (hP : P ∈ primesOver K p) :
    ∃ α : 𝓞 K, α ∈ P.asIdeal ∧ α ∉ P.asIdeal ^ 2 ∧
      ∀ Q ∈ primesOver K p, Q ≠ P → α ∉ Q.asIdeal := by
  classical
  have hne_sq : P.asIdeal ^ 2 < P.asIdeal :=
    Ideal.pow_lt_self P.asIdeal P.ne_bot P.isPrime.ne_top 2 (by decide)
  obtain ⟨β, hβP, hβ2⟩ := IsConcreteLE.exists_of_lt hne_sq
  let J : Ideal (𝓞 K) := ∏ Q ∈ (primesOver K p).erase P, Q.asIdeal
  have hcop : IsCoprime (P.asIdeal ^ 2) J := by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hne
    obtain ⟨M, hMm, hle⟩ := Ideal.exists_le_maximal _ hne
    have hP2M : P.asIdeal ^ 2 ≤ M := le_sup_left.trans hle
    have hJM : J ≤ M := le_sup_right.trans hle
    have hPM : P.asIdeal ≤ M := hMm.isPrime.le_of_pow_le hP2M
    have hPeM : P.asIdeal = M := (P.isMaximal).eq_of_le hMm.ne_top hPM
    rw [← hPeM] at hJM
    have hex := (P.isPrime.prod_le.mp hJM)
    obtain ⟨Q, hQe, hQP⟩ := hex
    have hQP' : Q.asIdeal = P.asIdeal := (Q.isMaximal).eq_of_le P.isPrime.ne_top hQP
    exact (Finset.mem_erase.mp hQe).1 (HeightOneSpectrum.ext hQP')
  obtain ⟨u, hu, w, hw, huw⟩ := Ideal.isCoprime_iff_exists.mp hcop
  refine ⟨β * w + u, ?_, ?_, ?_⟩
  · have hw1 : w = 1 - u := eq_sub_of_add_eq' huw
    rw [hw1, mul_sub, mul_one]
    have huP : u ∈ P.asIdeal := Ideal.pow_le_self (by norm_num) hu
    exact P.asIdeal.add_mem (P.asIdeal.sub_mem hβP (P.asIdeal.mul_mem_left β huP)) huP
  · intro hmem
    have hw1 : w = 1 - u := eq_sub_of_add_eq' huw
    rw [hw1, mul_sub, mul_one] at hmem
    have h1 := (P.asIdeal ^ 2).sub_mem hmem hu
    have h2 := (P.asIdeal ^ 2).add_mem h1 ((P.asIdeal ^ 2).mul_mem_left β hu)
    simp only [sub_add_cancel, add_sub_cancel_right] at h2
    exact hβ2 h2
  · intro Q hQ hne hmem
    have hwQ : w ∈ Q.asIdeal :=
      (Finset.dvd_prod_of_mem (fun R : HeightOneSpectrum (𝓞 K) => R.asIdeal)
        (Finset.mem_erase.mpr ⟨hne, hQ⟩)) |> Ideal.le_of_dvd |>.trans (le_refl _) |> fun h => h hw
    have huQ : u ∈ Q.asIdeal := by
      have := Q.asIdeal.sub_mem hmem (Q.asIdeal.mul_mem_left β hwQ)
      simpa using this
    have : (1 : 𝓞 K) ∈ Q.asIdeal := huw ▸ Q.asIdeal.add_mem huQ hwQ
    exact Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ this isUnit_one)

lemma prod_finEmb_eq_absNorm (p : Nat.Primes) (α : 𝓞 K) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    ∏ v : FinEmb K p, ‖v α‖ = ‖(Ideal.absNorm (Ideal.span {α}) : Padic p.val)‖ := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  have hpe := congrArg norm (Pl.prod_embeddings (PadicComplex p.val) (α : K))
  rw [norm_prod] at hpe
  have h1 : (∏ v : FinEmb K p, ‖v α‖) = ‖(Algebra.norm ℚ (α : K) : PadicComplex p.val)‖ := by
    refine Eq.trans ?_ hpe
    exact congrArg (fun inst : Fintype (K →+* PadicComplex p.val) =>
      @Finset.prod _ _ _ (@Finset.univ _ inst) (fun v => ‖v (α : K)‖)) (Subsingleton.elim _ _)
  rw [h1]
  have hnorm : Algebra.norm ℚ (α : K) = (Algebra.norm ℤ α : ℚ) := (Algebra.coe_norm_int α).symm
  rw [hnorm, Rat.cast_intCast, Ideal.absNorm_span_singleton α]
  have h2 := norm_algebraMap (PadicComplex p.val) ((Algebra.norm ℤ α : ℤ) : Padic p.val)
  rw [map_intCast, norm_one, mul_one] at h2
  rw [h2]
  have habs_norm : ∀ z : ℤ, ‖(z : Padic p.val)‖ = ‖(z.natAbs : Padic p.val)‖ := fun z => by
    rcases Int.natAbs_eq z with h | h
    · exact congrArg (fun t : ℤ => ‖(t : Padic p.val)‖) h
    · rw [h]; simp
  exact habs_norm (Algebra.norm ℤ α)

lemma absNorm_ne_div_p (p : Nat.Primes) (Q : HeightOneSpectrum (𝓞 K))
    (hQ : Q ∉ primesOver K p) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    ‖(Ideal.absNorm Q.asIdeal : Padic p.val)‖ = 1 := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  rw [Padic.norm_natCast_eq_one_iff, p.prop.coprime_iff_not_dvd]
  intro hdvd
  obtain ⟨r, hr⟩ := exists_prime_mem_spec Q
  obtain ⟨f, hf, hEq⟩ := absNorm_spec_eq_prime_pow r Q hr
  rw [hEq] at hdvd
  have hpr : p.val = r.val := (Nat.prime_dvd_prime_iff_eq p.prop r.prop).mp (p.prop.dvd_of_dvd_pow hdvd)
  exact hQ ((mem_primesOver_iff p Q).mpr (hpr ▸ hr))

lemma pow_dvd_iff_le_count {I : Ideal (𝓞 K)} (hI : I ≠ 0) (P : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    P.asIdeal ^ n ∣ I ↔ n ≤ (Associates.mk P.asIdeal).count (Associates.mk I).factors := by
  rw [← Associates.mk_dvd_mk, Associates.mk_pow]
  exact Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hI)
    (Associates.irreducible_mk.mpr P.irreducible)

lemma maxPow_dvd_ideal {I : Ideal (𝓞 K)} (hI : I ≠ 0) (P : HeightOneSpectrum (𝓞 K)) :
    P.asIdeal ^ (Associates.mk P.asIdeal).count (Associates.mk I).factors ∣ I :=
  (pow_dvd_iff_le_count hI P _).mpr le_rfl

lemma valuation_local_unif (p : Nat.Primes) (P : HeightOneSpectrum (𝓞 K)) {α : 𝓞 K}
    (hα1 : α ∈ P.asIdeal) (hα2 : α ∉ P.asIdeal ^ 2) :
    P.valuation K (α : K) = WithZero.exp (-1 : ℤ) := by
  have hα0 : α ≠ 0 := fun h => hα2 (h ▸ (P.asIdeal ^ 2).zero_mem)
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_apply,
    HeightOneSpectrum.intValuationDef_if_neg P hα0]
  congr 1
  have hd1 : P.asIdeal ∣ Ideal.span {α} := Ideal.dvd_span_singleton.mpr hα1
  have hd2 : ¬ P.asIdeal ^ 2 ∣ Ideal.span {α} := fun h => hα2 (Ideal.dvd_span_singleton.mp h)
  have hne : Ideal.span {α} ≠ 0 := by rwa [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
  have hc1 : 1 ≤ (Associates.mk P.asIdeal).count (Associates.mk (Ideal.span {α})).factors := by
    by_contra hlt
    push Not at hlt
    have h0 : (Associates.mk P.asIdeal).count (Associates.mk (Ideal.span {α})).factors = 0 := by omega
    exact (Associates.count_ne_zero_iff_dvd hne P.irreducible).mpr hd1 h0
  have hc2 : (Associates.mk P.asIdeal).count (Associates.mk (Ideal.span {α})).factors < 2 := by
    by_contra hge
    push Not at hge
    exact hd2 (dvd_trans (pow_dvd_pow _ hge) (maxPow_dvd_ideal hne P))
  omega

lemma fiber_prod_unif (p : Nat.Primes) (P : HeightOneSpectrum (𝓞 K))
    (hP : P ∈ primesOver K p) {α : 𝓞 K}
    (hα1 : α ∈ P.asIdeal) (hα2 : α ∉ P.asIdeal ^ 2)
    (hαQ : ∀ Q ∈ primesOver K p, Q ≠ P → α ∉ Q.asIdeal) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    letI : DecidablePred (fun v : FinEmb K p => finEmbToSpec v = P) := Classical.decPred _
    ∏ v ∈ Finset.univ.filter (fun v : FinEmb K p => finEmbToSpec v = P), ‖v α‖ =
      (Ideal.absNorm P.asIdeal : ℝ)⁻¹ := by
  classical
  letI : Fact p.val.Prime := ⟨p.property⟩
  have hrest : ∏ v ∈ Finset.univ.filter (fun v : FinEmb K p => finEmbToSpec v ≠ P), ‖v α‖ = 1 :=
    Finset.prod_eq_one fun v hv => by
      have hne := (Finset.mem_filter.mp hv).2
      exact finEmb_norm_eq_one_of_notMem v (hαQ _ (finEmbToSpec_mem_primesOver v) hne)
  have hsplit : (∏ v : FinEmb K p, ‖v α‖) =
      (∏ v ∈ Finset.univ.filter (fun v : FinEmb K p => finEmbToSpec v = P), ‖v α‖) *
      (∏ v ∈ Finset.univ.filter (fun v : FinEmb K p => finEmbToSpec v ≠ P), ‖v α‖) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v : FinEmb K p => finEmbToSpec v = P)]
  rw [hrest, mul_one] at hsplit
  rw [← hsplit, prod_finEmb_eq_absNorm p α]
  have hα0 : α ≠ 0 := fun h => hα2 (h ▸ (P.asIdeal ^ 2).zero_mem)
  have hne : Ideal.span {α} ≠ 0 := by rwa [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
  have hfac := Ideal.finprod_heightOneSpectrum_factorization hne
  have hv_norm : ‖(Ideal.absNorm (Ideal.span {α}) : Padic p.val)‖ =
      ∏ᶠ Q : HeightOneSpectrum (𝓞 K),
        ‖(Ideal.absNorm (Q.maxPowDividing (Ideal.span {α})) : Padic p.val)‖ := by
    let f : Ideal (𝓞 K) →* ℝ :=
      { toFun := fun I => ‖(Ideal.absNorm I : Padic p.val)‖
        map_one' := by simp
        map_mul' := fun I J => by simp [map_mul, norm_mul] }
    have hfin_supp : (Function.mulSupport (fun Q : HeightOneSpectrum (𝓞 K) =>
        Q.maxPowDividing (Ideal.span {α}))).Finite :=
      (Ideal.finite_factors hne).subset fun Q hQ => by
        by_contra hnd
        exact hQ (by
          simp only [HeightOneSpectrum.maxPowDividing]
          have h0 : (Associates.mk Q.asIdeal).count (Associates.mk (Ideal.span {α})).factors = 0 := by
            by_contra hne0
            exact hnd ((Associates.count_ne_zero_iff_dvd hne Q.irreducible).mp hne0)
          rw [h0, pow_zero])
    have hmap := MonoidHom.map_finprod f hfin_supp
    have hlhs : f (∏ᶠ Q : HeightOneSpectrum (𝓞 K), Q.maxPowDividing (Ideal.span {α})) =
        ‖(Ideal.absNorm (Ideal.span {α}) : Padic p.val)‖ := by
      rw [hfac]; rfl
    exact hlhs.symm.trans hmap
  rw [hv_norm, finprod_eq_single _ P]
  · have hmax : P.maxPowDividing (Ideal.span {α}) = P.asIdeal := by
      rw [HeightOneSpectrum.maxPowDividing]
      have hcnt : (Associates.mk P.asIdeal).count (Associates.mk (Ideal.span {α})).factors = 1 := by
        have hv := valuation_local_unif p P hα1 hα2
        rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_apply,
          HeightOneSpectrum.intValuationDef_if_neg P hα0] at hv
        have := congrArg WithZero.log hv
        simp only [WithZero.log_exp] at this
        omega
      rw [hcnt, pow_one]
    rw [hmax]
    obtain ⟨f, hf, hEq⟩ := absNorm_spec_eq_prime_pow p P ((mem_primesOver_iff p P).mp hP)
    rw [hEq, Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow, Nat.cast_pow]
  · intro Q hQP
    by_cases hQo : Q ∈ primesOver K p
    · have hnot : α ∉ Q.asIdeal := hαQ Q hQo hQP
      have hcnt : (Associates.mk Q.asIdeal).count (Associates.mk (Ideal.span {α})).factors = 0 := by
        by_contra h0
        exact hnot (Ideal.dvd_span_singleton.mp ((Associates.count_ne_zero_iff_dvd hne Q.irreducible).mp h0))
      rw [HeightOneSpectrum.maxPowDividing, hcnt, pow_zero, map_one, Nat.cast_one, norm_one]
    · have hpow : ∃ k, Ideal.absNorm (Q.maxPowDividing (Ideal.span {α})) = Ideal.absNorm Q.asIdeal ^ k :=
        ⟨_, by rw [HeightOneSpectrum.maxPowDividing, map_pow]⟩
      obtain ⟨k, hk⟩ := hpow
      rw [hk, Nat.cast_pow, norm_pow, absNorm_ne_div_p p Q hQo, one_pow]

lemma fiber_nonempty (p : Nat.Primes) (P : HeightOneSpectrum (𝓞 K))
    (hP : P ∈ primesOver K p) :
    ∃ v : FinEmb K p, finEmbToSpec v = P := by
  classical
  letI : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨α, hα1, hα2, hαQ⟩ := exists_local_unif p P hP
  have hprod := fiber_prod_unif p P hP hα1 hα2 hαQ
  have hlt1 : (Ideal.absNorm P.asIdeal : ℝ)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm P)
  by_contra hne
  push_neg at hne
  have hempty : Finset.univ.filter (fun v : FinEmb K p => finEmbToSpec v = P) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun v _ => hne v
  rw [hempty, Finset.prod_empty] at hprod
  linarith

lemma finEmb_norm_unit_val {p : Nat.Primes} (v : FinEmb K p) {u : K}
    (hu : (finEmbToSpec v).valuation K u = 1) :
    letI : Fact p.val.Prime := ⟨p.property⟩; ‖v u‖ = 1 := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  set P := finEmbToSpec v
  obtain ⟨a, b, hb_mem, hab⟩ := IsFractionRing.div_surjective (𝓞 K) u
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb_mem
  have hab' : u = (a : K) / (b : K) := hab.symm
  set m : ℕ := (Associates.mk P.asIdeal).count (Associates.mk (Ideal.span {b})).factors
  have hbnz : Ideal.span {b} ≠ 0 := by rwa [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
  have hPm_dvd_b : P.asIdeal ^ m ∣ Ideal.span {b} := maxPow_dvd_ideal hbnz P
  obtain ⟨B, hB⟩ := hPm_dvd_b
  have hB_not_le : ¬ B ≤ P.asIdeal := by
    intro hle
    have hP1dvd : P.asIdeal ^ (m + 1) ∣ Ideal.span {b} := by
      rw [hB, pow_succ]; exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.mpr hle)
    have hc := (pow_dvd_iff_le_count hbnz P (m + 1)).mp hP1dvd
    omega
  obtain ⟨y, hyB, hy_not⟩ := IsConcreteLE.not_le_iff_exists.mp hB_not_le
  have hPm0 : ((P.asIdeal ^ m : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
    rw [ne_eq, FractionalIdeal.coeIdeal_eq_zero]; exact pow_ne_zero m P.ne_bot
  let t : K := (y : K) / (b : K)
  have ht_inv : t ∈ ((P.asIdeal ^ m : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
    rw [FractionalIdeal.mem_inv_iff hPm0]
    intro z hz
    obtain ⟨z', hz', rfl⟩ := hz
    have hzb : z' * y ∈ P.asIdeal ^ m * B := Ideal.mul_mem_mul hz' hyB
    rw [← hB] at hzb
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hzb
    refine (FractionalIdeal.mem_one_iff _).mpr ⟨c, ?_⟩
    have hbc : (b : K) * (c : K) = (z' : K) * (y : K) := by exact_mod_cast hc.symm
    have hbk : (b : K) ≠ 0 := by exact_mod_cast hb0
    change (c : K) = (y : K) / (b : K) * (z' : K)
    rw [div_mul_eq_mul_div, eq_div_iff hbk]
    rw [mul_comm (c : K) (b : K), hbc, mul_comm]
  have hva_le : P.valuation K (a : K) ≤ P.valuation K (b : K) := by
    have hbval : P.valuation K (b : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr (by exact_mod_cast hb0)
    have := congrArg (· * P.valuation K (b : K)) hu
    rw [hab', map_div₀, div_mul_cancel₀ _ hbval, one_mul] at this
    exact this.le
  have hPm_dvd_a : P.asIdeal ^ m ∣ Ideal.span {a} := by
    by_cases ha0 : a = 0
    · simp [ha0]
    have hva : P.valuation K (a : K) ≤ WithZero.exp (-(m : ℤ)) := by
      refine hva_le.trans ?_
      rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_apply,
        HeightOneSpectrum.intValuationDef_if_neg P hb0]
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_apply,
      HeightOneSpectrum.intValuationDef_if_neg P ha0, WithZero.exp_le_exp] at hva
    have hanz : Ideal.span {a} ≠ 0 := by rwa [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
    exact dvd_trans (pow_dvd_pow _ (by omega : m ≤ _)) (maxPow_dvd_ideal hanz P)
  have hta_mem : t * (a : K) ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) :=
    (FractionalIdeal.mem_inv_iff hPm0).mp ht_inv (a : K)
      (FractionalIdeal.mem_coeIdeal_of_mem _ (Ideal.dvd_span_singleton.mp hPm_dvd_a))
  obtain ⟨a', ha'⟩ := (FractionalIdeal.mem_one_iff _).mp hta_mem
  have hy0 : (y : K) ≠ 0 := fun h => hy_not (by
    have : y = 0 := Subtype.ext h; exact this ▸ P.asIdeal.zero_mem)
  have hu_eq : u = (a' : K) / (y : K) := by
    have hbk : (b : K) ≠ 0 := by exact_mod_cast hb0
    have ha'_eq : (a' : K) = t * (a : K) := ha'
    rw [hab', ha'_eq]
    dsimp [t]; field_simp [hbk, hy0]
  have hy_norm : ‖v y‖ = 1 := finEmb_norm_eq_one_of_notMem v hy_not
  have ha'_not : a' ∉ P.asIdeal := by
    have hyval : P.valuation K (y : K) = 1 :=
      (HeightOneSpectrum.valuation_eq_one_iff_notMem P).mpr hy_not
    have ha'val : P.valuation K (a' : K) = 1 := by
      rw [hu_eq, map_div₀, hyval, div_one] at hu; exact hu
    exact (HeightOneSpectrum.valuation_eq_one_iff_notMem P).mp ha'val
  rw [hu_eq, map_div₀, norm_div, finEmb_norm_eq_one_of_notMem v ha'_not, hy_norm, div_one]

lemma finEmb_norm_eq_unif_zpow {p : Nat.Primes} (v : FinEmb K p) {α : 𝓞 K}
    (hα1 : α ∈ (finEmbToSpec v).asIdeal) (hα2 : α ∉ (finEmbToSpec v).asIdeal ^ 2)
    {x : K} (hx : x ≠ 0) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    ‖v x‖ = ‖v α‖ ^ (-WithZero.log ((finEmbToSpec v).valuation K x)) := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  set P := finEmbToSpec v
  set n : ℤ := -WithZero.log (P.valuation K x)
  have hα0 : (α : K) ≠ 0 := fun h => hα2 (by
    have : α = 0 := Subtype.ext h; exact this ▸ (P.asIdeal ^ 2).zero_mem)
  have hvx_ne : P.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hvα : P.valuation K (α : K) = WithZero.exp (-1 : ℤ) := valuation_local_unif p P hα1 hα2
  have hu : P.valuation K (x / (α : K) ^ n) = 1 := by
    rw [map_div₀, map_zpow₀, hvα, ← WithZero.exp_zsmul, ← WithZero.exp_log hvx_ne]
    simp [n, ← WithZero.exp_sub]
  have h1 := finEmb_norm_unit_val v hu
  rw [map_div₀, norm_div, map_zpow₀, norm_zpow, div_eq_one_iff_eq] at h1
  · exact h1
  · exact zpow_ne_zero _ (norm_ne_zero_iff.mpr ((map_ne_zero v).mpr hα0))

lemma finEmb_unif_eq_p_rpow {p : Nat.Primes} (v : FinEmb K p) {α : 𝓞 K}
    (hα1 : α ∈ (finEmbToSpec v).asIdeal) (hα2 : α ∉ (finEmbToSpec v).asIdeal ^ 2) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    ‖v α‖ = (p.val : ℝ) ^ (-(1 : ℝ) / ((-WithZero.log ((finEmbToSpec v).valuation K (p.val : K)) : ℤ) : ℝ)) := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  set P := finEmbToSpec v
  set e : ℤ := -WithZero.log (P.valuation K (p.val : K))
  have hp_pos : (0 : ℝ) < p.val := by exact_mod_cast p.prop.pos
  have he_pos : 0 < e := by
    have hlt : P.valuation K (p.val : K) < 1 :=
      (HeightOneSpectrum.valuation_lt_one_iff_mem P (p.val : 𝓞 K)).mpr (finEmbToSpec_contains_p v)
    have hp0 : P.valuation K (p.val : K) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr (Nat.cast_ne_zero.mpr p.prop.ne_zero)
    have hlog_neg : WithZero.log (P.valuation K (p.val : K)) < 0 := by
      by_contra h
      push Not at h
      have : (1 : WithZero (Multiplicative ℤ)) ≤ P.valuation K (p.val : K) := by
        rw [← WithZero.exp_zero, ← WithZero.exp_log hp0]
        exact WithZero.exp_le_exp.mpr h
      exact hlt.not_ge this
    omega
  have hp_eq := finEmb_norm_eq_unif_zpow v hα1 hα2 (Nat.cast_ne_zero.mpr p.prop.ne_zero)
  rw [map_natCast, Pl.cp_norm_p] at hp_eq
  have hα_pos : 0 < ‖v α‖ :=
    norm_pos_iff.mpr ((map_ne_zero v).mpr (fun h => hα2 (by
      have : α = 0 := Subtype.ext h; exact this ▸ (P.asIdeal ^ 2).zero_mem)))
  have hlog : (e : ℝ) * log ‖v α‖ = -log (p.val : ℝ) := by
    have := congrArg log hp_eq
    rw [log_inv, log_zpow] at this
    exact this.symm
  rw [← exp_log hα_pos, Real.rpow_def_of_pos hp_pos]
  congr 1
  have he_ne : (e : ℝ) ≠ 0 := by exact_mod_cast he_pos.ne'
  field_simp [he_ne]
  linarith

lemma finEmb_abs_eq_of_toSpec_eq {p : Nat.Primes} {v w : FinEmb K p}
    (h : finEmbToSpec v = finEmbToSpec w) :
    (Place.fin ⟨p, v⟩).abs = (Place.fin ⟨p, w⟩).abs := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  ext x
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨α, hα1, hα2, _⟩ := exists_local_unif p (finEmbToSpec v) (finEmbToSpec_mem_primesOver v)
  change ‖v x‖ = ‖w x‖
  rw [finEmb_norm_eq_unif_zpow v hα1 hα2 hx,
    finEmb_norm_eq_unif_zpow w (h ▸ hα1) (h ▸ hα2) hx,
    finEmb_unif_eq_p_rpow v hα1 hα2,
    finEmb_unif_eq_p_rpow w (h ▸ hα1) (h ▸ hα2), h]

/-- Any element `x` of `∏ P ∈ S, P ^ k P` satisfies `P.valuation K x ≤ exp (-k P)` for `P ∈ S`
and `P.valuation K x ≤ 1` for `P ∉ S`. -/
lemma valuation_le_of_mem_prod_zpow (S : Finset (HeightOneSpectrum (𝓞 K)))
    (k : HeightOneSpectrum (𝓞 K) → ℤ) {x : K}
    (hx : x ∈ ∏ P ∈ S, ((P.asIdeal : FractionalIdeal (𝓞 K)⁰ K)) ^ (k P)) :
    (∀ P ∈ S, P.valuation K x ≤ WithZero.exp (-(k P))) ∧
      (∀ P, P ∉ S → P.valuation K x ≤ 1) := by
  classical
  let nPos (P : HeightOneSpectrum (𝓞 K)) : ℕ := (k P).toNat
  let nNeg (P : HeightOneSpectrum (𝓞 K)) : ℕ := (-k P).toNat
  let Ipos : Ideal (𝓞 K) := ∏ P ∈ S, P.asIdeal ^ nPos P
  let Ineg : Ideal (𝓞 K) := ∏ P ∈ S, P.asIdeal ^ nNeg P
  have hcoe_prod (f : HeightOneSpectrum (𝓞 K) → ℕ) (T : Finset (HeightOneSpectrum (𝓞 K))) :
      ((∏ P ∈ T, P.asIdeal ^ f P : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) =
      ∏ P ∈ T, ((P.asIdeal : FractionalIdeal (𝓞 K)⁰ K)) ^ (f P) := by
    induction T using Finset.induction with
    | empty => simp
    | @insert Q U hQU ih =>
      rw [Finset.prod_insert hQU, Finset.prod_insert hQU,
        FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_pow, ih]
  have hP0 (P : HeightOneSpectrum (𝓞 K)) : (P.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
    rw [ne_eq, FractionalIdeal.coeIdeal_eq_zero]; exact P.ne_bot
  have hI_eq : (∏ P ∈ S, ((P.asIdeal : FractionalIdeal (𝓞 K)⁰ K)) ^ (k P)) =
      (Ipos : FractionalIdeal (𝓞 K)⁰ K) * (Ineg : FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
    rw [hcoe_prod nPos S, hcoe_prod nNeg S, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun P _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (hP0 P)]
    congr 1; simp [nPos, nNeg]; omega
  rw [hI_eq] at hx
  have hval_bound (P : HeightOneSpectrum (𝓞 K)) :
      P.valuation K x ≤ WithZero.exp (if P ∈ S then -(k P) else 0) := by
    have hIneg0 : (Ineg : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
      rw [ne_eq, FractionalIdeal.coeIdeal_eq_zero]
      exact Finset.prod_ne_zero_iff.mpr fun Q _ => pow_ne_zero _ Q.ne_bot
    have ha_bd : ∀ a ∈ (Ipos : FractionalIdeal (𝓞 K)⁰ K),
        P.valuation K a ≤ WithZero.exp (-(if P ∈ S then (nPos P : ℤ) else 0)) := by
      rintro a ⟨a', ha', rfl⟩
      by_cases hP : P ∈ S
      · rw [if_pos hP]
        have hmem_P : a' ∈ P.asIdeal ^ nPos P :=
          Ideal.le_of_dvd (Finset.dvd_prod_of_mem (fun Q : HeightOneSpectrum (𝓞 K) => Q.asIdeal ^ nPos Q) hP) ha'
        by_cases ha0 : a' = 0
        · simp [ha0]
        change P.valuation K (a' : K) ≤ WithZero.exp (-(nPos P : ℤ))
        rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_apply,
          HeightOneSpectrum.intValuationDef_if_neg P ha0, WithZero.exp_le_exp]
        have hanz : Ideal.span {a'} ≠ 0 := by rwa [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
        have hc := (pow_dvd_iff_le_count hanz P (nPos P)).mp (Ideal.dvd_span_singleton.mpr hmem_P)
        omega
      · rw [if_neg hP, neg_zero, WithZero.exp_zero]
        exact HeightOneSpectrum.valuation_le_one P a'
    have hb_bd : ∀ b ∈ (Ineg : FractionalIdeal (𝓞 K)⁰ K)⁻¹,
        P.valuation K b ≤ WithZero.exp (if P ∈ S then (nNeg P : ℤ) else 0) := by
      intro b hb
      let J : Ideal (𝓞 K) := ∏ Q ∈ S.erase P, Q.asIdeal ^ nNeg Q
      have hJ_not : ¬ J ≤ P.asIdeal := by
        intro hle
        obtain ⟨Q, hQe, hQP⟩ := P.isPrime.prod_le.mp hle
        by_cases hn0 : nNeg Q = 0
        · rw [hn0, pow_zero] at hQP
          exact P.isPrime.ne_top (top_le_iff.mp (by simpa [Ideal.one_eq_top] using hQP))
        · have hQP' : Q.asIdeal ≤ P.asIdeal := P.isPrime.le_of_pow_le hQP
          exact (Finset.mem_erase.mp hQe).1 (HeightOneSpectrum.ext (Q.isMaximal.eq_of_le P.isPrime.ne_top hQP'))
      obtain ⟨w, hwJ, hw_not⟩ := IsConcreteLE.not_le_iff_exists.mp hJ_not
      obtain ⟨π₀, hπ₀⟩ := P.valuation_exists_uniformizer' K
      let m := if P ∈ S then nNeg P else 0
      let y : 𝓞 K := w * π₀ ^ m
      have hy_in : y ∈ Ineg := by
        by_cases hP : P ∈ S
        · have hm : m = nNeg P := if_pos hP
          rw [show y = w * π₀ ^ nNeg P by simp [y, hm]]
          change w * π₀ ^ nNeg P ∈ ∏ Q ∈ S, Q.asIdeal ^ nNeg Q
          rw [← Finset.mul_prod_erase S (fun Q : HeightOneSpectrum (𝓞 K) => Q.asIdeal ^ nNeg Q) hP,
            mul_comm (P.asIdeal ^ nNeg P)]
          refine Ideal.mul_mem_mul hwJ ?_
          have hπ_mem : π₀ ∈ P.asIdeal :=
            (HeightOneSpectrum.valuation_lt_one_iff_mem P π₀).mp (by
              rw [hπ₀, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega))
          exact Ideal.pow_mem_pow hπ_mem (nNeg P)
        · have hm0 : m = 0 := if_neg hP
          rw [show y = w by simp [y, hm0]]
          have heq : S.erase P = S := Finset.erase_eq_of_notMem hP
          exact (show J = Ineg by simp [J, Ineg, heq]) ▸ hwJ
      have hby : b * (y : K) ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) :=
        (FractionalIdeal.mem_inv_iff hIneg0).mp hb (y : K) (FractionalIdeal.mem_coeIdeal_of_mem _ hy_in)
      obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff _).mp hby
      have hvy : P.valuation K (y : K) = WithZero.exp (-(m : ℤ)) := by
        have hy_cast : (y : K) = (w : K) * (π₀ : K) ^ m := by simp [y]
        rw [hy_cast, map_mul, map_pow, (HeightOneSpectrum.valuation_eq_one_iff_notMem P).mpr hw_not,
          one_mul, hπ₀, ← WithZero.exp_nsmul]
        simp [m]
      have hle1 : P.valuation K b * WithZero.exp (-(m : ℤ)) ≤ 1 := by
        rw [← hvy, ← map_mul, ← hc]
        exact HeightOneSpectrum.valuation_le_one P c
      calc P.valuation K b
          = P.valuation K b * WithZero.exp (-(m : ℤ)) * WithZero.exp (m : ℤ) := by
            rw [mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, mul_one]
        _ ≤ 1 * WithZero.exp (m : ℤ) := mul_le_mul_of_nonneg_right hle1 (by simp)
        _ = WithZero.exp (if P ∈ S then (nNeg P : ℤ) else 0) := by simp [m]
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun u w hu hw => ?_)
    · rw [map_mul]
      refine (mul_le_mul' (ha_bd a ha) (hb_bd b hb)).trans ?_
      rw [← WithZero.exp_add, WithZero.exp_le_exp]
      split_ifs <;> simp [nPos, nNeg] <;> omega
    · exact ((P.valuation K).map_add u w).trans (max_le hu hw)
  refine ⟨fun P hP => ?_, fun P hP => ?_⟩
  · simpa [hP] using hval_bound P
  · simpa [hP] using hval_bound P

private lemma prime_eq_of_mem_primesOver {p q : Nat.Primes} {P : HeightOneSpectrum (𝓞 K)}
    (hp : P ∈ primesOver K p) (hq : P ∈ primesOver K q) : p = q := by
  have h1 : (p.val : 𝓞 K) ∈ P.asIdeal := (mem_primesOver_iff p P).mp hp
  have h2 : (q.val : 𝓞 K) ∈ P.asIdeal := (mem_primesOver_iff q P).mp hq
  by_contra hne
  have hcop : IsCoprime (p.val : ℤ) (q.val : ℤ) :=
    (Nat.prime_iff_prime_int.mp p.prop).coprime_iff_not_dvd.mpr fun h =>
      hne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop q.prop).mp
        (Int.natCast_dvd_natCast.mp h)))
  obtain ⟨u, w, huw⟩ := hcop
  have h1mem : (1 : 𝓞 K) ∈ P.asIdeal := by
    have hsum := P.asIdeal.add_mem (P.asIdeal.mul_mem_left (u : 𝓞 K) h1)
      (P.asIdeal.mul_mem_left (w : 𝓞 K) h2)
    have heq : (u : 𝓞 K) * (p.val : 𝓞 K) + (w : 𝓞 K) * (q.val : 𝓞 K) = 1 := by
      exact_mod_cast huw
    rwa [heq] at hsum
  exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1mem isUnit_one)

private lemma fractionalIdeal_absNorm_coeIdeal (J : Ideal (𝓞 K)) :
    FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 K)⁰ K) = (Ideal.absNorm J : ℚ) :=
  FractionalIdeal.coeIdeal_absNorm J

private noncomputable def divisorExp (a : Divisor K) (p : Nat.Primes)
    (P : HeightOneSpectrum (𝓞 K)) : ℤ := by
  classical
  exact if h : P ∈ primesOver K p then
    -WithZero.log (P.valuation K
      (a.realized (⟨p, (fiber_nonempty p P h).choose⟩ : FinPlace K)).choose)
  else 0

private lemma norm_exp_divisor_at (a : Divisor K) (p : Nat.Primes) (v : FinEmb K p) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    ∀ x : K, ‖v x‖ ≤ exp (a (.fin ⟨p, v⟩)) ↔
      (finEmbToSpec v).valuation K x ≤ WithZero.exp (-(divisorExp a p (finEmbToSpec v))) := by
  classical
  letI : Fact p.val.Prime := ⟨p.property⟩
  set P := finEmbToSpec v
  have hPp : P ∈ primesOver K p := finEmbToSpec_mem_primesOver v
  let v₀ : FinEmb K p := (fiber_nonempty p P hPp).choose
  have hv₀ : finEmbToSpec v₀ = P := (fiber_nonempty p P hPp).choose_spec
  obtain ⟨α, hα1, hα2, _⟩ := exists_local_unif p P hPp
  have habs : (Place.fin ⟨p, v⟩).abs = (Place.fin ⟨p, v₀⟩).abs :=
    finEmb_abs_eq_of_toSpec_eq hv₀.symm
  have ha_eq : a (.fin ⟨p, v⟩) = a (.fin ⟨p, v₀⟩) := a.consistent habs
  let x₀ : K := (a.realized (⟨p, v₀⟩ : FinPlace K)).choose
  have hx₀ : ‖v₀ x₀‖ = exp (a (.fin ⟨p, v₀⟩)) :=
    (a.realized (⟨p, v₀⟩ : FinPlace K)).choose_spec
  have hx₀_ne : x₀ ≠ 0 := fun hz =>
    (exp_pos (a (.fin ⟨p, v₀⟩))).ne (by simpa [hz] using hx₀.symm)
  have hk_eq : divisorExp a p P = -WithZero.log (P.valuation K x₀) := by
    simp only [divisorExp, dif_pos hPp, v₀, x₀]
  have hα_pos : 0 < ‖v α‖ :=
    norm_pos_iff.mpr ((map_ne_zero v).mpr fun h => hα2 (by
      have : α = 0 := Subtype.ext h
      exact this ▸ (P.asIdeal ^ 2).zero_mem))
  have hα_lt1 : ‖v α‖ < 1 := hα1
  have h1 := finEmb_norm_eq_unif_zpow v₀ (hv₀.symm ▸ hα1) (hv₀.symm ▸ hα2) hx₀_ne
  have h2 := finEmb_unif_eq_p_rpow v₀ (hv₀.symm ▸ hα1) (hv₀.symm ▸ hα2)
  have h3 := finEmb_unif_eq_p_rpow v hα1 hα2
  rw [hv₀] at h1 h2
  have ha_unif : exp (a (.fin ⟨p, v⟩)) = ‖v α‖ ^ (divisorExp a p P) := by
    rw [ha_eq, ← hx₀, h1, h2, ← h3, hk_eq]
  intro x
  by_cases hx : x = 0
  · simp [hx, (exp_pos _).le]
  rw [ha_unif, finEmb_norm_eq_unif_zpow v hα1 hα2 hx,
    zpow_le_zpow_iff_right_of_lt_one₀ hα_pos hα_lt1]
  have hvx_ne : P.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hlog_eq : (finEmbToSpec v).valuation K x ≤ WithZero.exp (-(divisorExp a p (finEmbToSpec v))) ↔
      WithZero.log (P.valuation K x) ≤ -(divisorExp a p P) := by
    have heq : (finEmbToSpec v).valuation K x = P.valuation K x := rfl
    have heq2 : divisorExp a p (finEmbToSpec v) = divisorExp a p P := rfl
    rw [heq, heq2]
    conv_lhs => rw [← WithZero.exp_log hvx_ne]
    exact WithZero.exp_le_exp
  have hsub : WithZero.log ((finEmbToSpec v).valuation K x) = WithZero.log (P.valuation K x) := rfl
  rw [hlog_eq, hsub]
  omega

private lemma divisorExp_eq_zero_of_zero (a : Divisor K) (p : Nat.Primes) (v : FinEmb K p)
    (ha0 : a (.fin ⟨p, v⟩) = 0) : divisorExp a p (finEmbToSpec v) = 0 := by
  classical
  letI : Fact p.val.Prime := ⟨p.property⟩
  set P := finEmbToSpec v
  have hPp : P ∈ primesOver K p := finEmbToSpec_mem_primesOver v
  let v₀ : FinEmb K p := (fiber_nonempty p P hPp).choose
  have hv₀ : finEmbToSpec v₀ = P := (fiber_nonempty p P hPp).choose_spec
  let x₀ : K := (a.realized (⟨p, v₀⟩ : FinPlace K)).choose
  have hx₀ : ‖v₀ x₀‖ = exp (a (.fin ⟨p, v₀⟩)) :=
    (a.realized (⟨p, v₀⟩ : FinPlace K)).choose_spec
  have habs : (Place.fin ⟨p, v₀⟩).abs = (Place.fin ⟨p, v⟩).abs :=
    finEmb_abs_eq_of_toSpec_eq hv₀
  have hnorm : ‖v₀ x₀‖ = 1 := by
    rw [hx₀, a.consistent habs, ha0, exp_zero]
  have hx₀_ne : x₀ ≠ 0 := fun hz => by
    have : (0 : ℝ) = 1 := by simpa [hz] using hnorm
    norm_num at this
  obtain ⟨α, hα1, hα2, _⟩ := exists_local_unif p P hPp
  have hnz := finEmb_norm_eq_unif_zpow v₀ (hv₀.symm ▸ hα1) (hv₀.symm ▸ hα2) hx₀_ne
  rw [hv₀, hnorm] at hnz
  have hα_pos : 0 < ‖v₀ α‖ :=
    norm_pos_iff.mpr ((map_ne_zero v₀).mpr fun h => hα2 (by
      have : α = 0 := Subtype.ext h
      exact this ▸ (P.asIdeal ^ 2).zero_mem))
  have hα_lt1 : ‖v₀ α‖ < 1 := by
    have hm : α ∈ (finEmbToSpec v₀).asIdeal := hv₀.symm ▸ hα1
    exact hm
  have hlog : WithZero.log (P.valuation K x₀) = 0 :=
    neg_eq_zero.mp ((zpow_eq_one_iff_right₀ hα_pos.le hα_lt1.ne).mp hnz.symm)
  simp only [divisorExp, dif_pos hPp, v₀, x₀, hlog, neg_zero]

private lemma fiber_absNorm_zpow_eq (a : Divisor K) (p : Nat.Primes)
    (P : HeightOneSpectrum (𝓞 K)) (hP : P ∈ primesOver K p) :
    (Ideal.absNorm P.asIdeal : ℝ) ^ (divisorExp a p P) =
    ∏ v ∈ @Finset.filter (FinEmb K p) (fun v => finEmbToSpec v = P)
        (Classical.decPred _) Finset.univ,
      exp (-a (.fin ⟨p, v⟩)) := by
  classical
  letI : Fact p.val.Prime := ⟨p.property⟩
  let v₀ : FinEmb K p := (fiber_nonempty p P hP).choose
  have hv₀ : finEmbToSpec v₀ = P := (fiber_nonempty p P hP).choose_spec
  obtain ⟨α, hα1, hα2, hα3⟩ := exists_local_unif p P hP
  have hf := fiber_prod_unif p P hP hα1 hα2 hα3
  rw [show (Ideal.absNorm P.asIdeal : ℝ) ^ (divisorExp a p P) =
      ((Ideal.absNorm P.asIdeal : ℝ)⁻¹) ^ (-(divisorExp a p P)) by
        rw [inv_zpow, zpow_neg, inv_inv],
    ← hf, ← Finset.prod_zpow]
  let x₀ : K := (a.realized (⟨p, v₀⟩ : FinPlace K)).choose
  have hx₀ : ‖v₀ x₀‖ = exp (a (.fin ⟨p, v₀⟩)) :=
    (a.realized (⟨p, v₀⟩ : FinPlace K)).choose_spec
  have hx₀_ne : x₀ ≠ 0 := fun hz =>
    (exp_pos (a (.fin ⟨p, v₀⟩))).ne (by simpa [hz] using hx₀.symm)
  have h1 := finEmb_norm_eq_unif_zpow v₀ (hv₀.symm ▸ hα1) (hv₀.symm ▸ hα2) hx₀_ne
  have h2 := finEmb_unif_eq_p_rpow v₀ (hv₀.symm ▸ hα1) (hv₀.symm ▸ hα2)
  rw [hv₀] at h1 h2
  have hk_eq : divisorExp a p P = -WithZero.log (P.valuation K x₀) := by
    simp only [divisorExp, dif_pos hP, v₀, x₀]
  refine Finset.prod_congr (by ext v; simp) fun v hv => ?_
  have hveq : finEmbToSpec v = P := (Finset.mem_filter.mp hv).2
  have habs := finEmb_abs_eq_of_toSpec_eq (hveq.trans hv₀.symm)
  rw [exp_neg, a.consistent habs, ← hx₀, h1, h2]
  have h3 := finEmb_unif_eq_p_rpow v (hveq.symm ▸ hα1) (hveq.symm ▸ hα2)
  rw [hveq] at h3
  rw [← h3, ← zpow_neg, hk_eq, neg_neg]

/-- Minkowski small-element theorem for divisors (replaces `PlaceAPI.approx` at `b = 0`). -/
theorem Divisor.small (a : Divisor K) (ha : adelicCost K ≤ a.deg) :
    ∃ x : K, x ≠ 0 ∧ a.Cost x := by
  classical
  -- Step 1: Finite support of `a` at finite places.
  have hfin := (Pl.cofinite_finPlace _).mp ((Pl.cofinite_place _).mp a.cofinite)
  rw [eventually_cofinite] at hfin
  let s : Finset Nat.Primes := hfin.toFinset
  have hs_zero : ∀ p ∉ s, ∀ v : FinEmb K p, a (.fin ⟨p, v⟩) = 0 := by
    intro p hp v
    have hnp : ¬ p ∈ {x : Nat.Primes | ¬ ∀ v : FinEmb K x, a (.fin ⟨x, v⟩) = 0} :=
      fun hm => hp (hfin.mem_toFinset.mpr hm)
    simp only [Set.mem_ofPred_eq, not_not] at hnp
    exact hnp v
  let S : Finset (HeightOneSpectrum (𝓞 K)) := s.biUnion (primesOver K)
  let k (P : HeightOneSpectrum (𝓞 K)) : ℤ := ∑ p ∈ s, divisorExp a p P
  have hk_eq : ∀ p ∈ s, ∀ P ∈ primesOver K p, k P = divisorExp a p P := by
    intro p hp P hPp
    refine Finset.sum_eq_single p (fun q _ hqp => ?_) (fun h => (h hp).elim)
    simp only [divisorExp]
    exact dif_neg fun hPq => hqp (prime_eq_of_mem_primesOver hPq hPp)
  have hk_zero : ∀ P ∉ S, k P = 0 := by
    intro P hP
    refine Finset.sum_eq_zero fun p hp => ?_
    simp only [divisorExp]
    exact dif_neg fun hPp => hP (Finset.mem_biUnion.mpr ⟨p, hp, hPp⟩)
  -- Step 2: Build the fractional ideal unit `I` and compute its `absNorm`.
  let Punit (P : HeightOneSpectrum (𝓞 K)) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
    Units.mk0 (P.asIdeal : FractionalIdeal (𝓞 K)⁰ K)
      (by rw [ne_eq, FractionalIdeal.coeIdeal_eq_zero]; exact P.ne_bot)
  let I : (FractionalIdeal (𝓞 K)⁰ K)ˣ := ∏ P ∈ S, (Punit P) ^ (k P)
  have hI_val : I.1 = ∏ P ∈ S, ((P.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ (k P)) := by
    change (∏ P ∈ S, (Punit P) ^ (k P)).1 = _
    induction S using Finset.induction_on with
    | empty => simp
    | @insert P T hPT ih =>
      rw [Finset.prod_insert hPT, Finset.prod_insert hPT, Units.val_mul, ih]
      simp [Punit]
  have hI_norm : (FractionalIdeal.absNorm I.1 : ℝ) =
      exp (-(∑ p ∈ s, ∑ v : FinEmb K p, a (.fin ⟨p, v⟩))) := by
    have hprod_I : (FractionalIdeal.absNorm I.1 : ℝ) =
        ∏ P ∈ S, ((Ideal.absNorm P.asIdeal : ℝ) ^ (k P)) := by
      rw [hI_val, map_prod, Rat.cast_prod]
      refine Finset.prod_congr rfl fun P _ => ?_
      rw [map_zpow₀, Rat.cast_zpow, fractionalIdeal_absNorm_coeIdeal, Rat.cast_natCast]
    rw [hprod_I]
    have hdisj : (s : Set Nat.Primes).PairwiseDisjoint (primesOver K) := by
      intro p _ q _ hpq
      change Disjoint (primesOver K p) (primesOver K q)
      rw [Finset.disjoint_left]
      exact fun P hPp hPq => hpq (prime_eq_of_mem_primesOver hPp hPq)
    rw [show S = s.biUnion (primesOver K) from rfl, Finset.prod_biUnion hdisj]
    rw [show exp (-(∑ p ∈ s, ∑ v : FinEmb K p, a (.fin ⟨p, v⟩))) =
        ∏ p ∈ s, ∏ v : FinEmb K p, exp (-a (.fin ⟨p, v⟩)) by
      simp [← exp_sum, Finset.sum_neg_distrib]]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [← Finset.prod_fiberwise_of_maps_to (t := primesOver K p)
      (g := finEmbToSpec) (fun v _ => finEmbToSpec_mem_primesOver v)]
    refine Finset.prod_congr rfl fun P hPp => ?_
    rw [hk_eq p hp P hPp]
    exact fiber_absNorm_zpow_eq a p P hPp
  -- Step 3: Apply Minkowski convex body theorem (`exists_ne_zero_mem_ideal_lt`).
  let f : InfinitePlace K → ℝ≥0 := fun w => ⟨exp (a (.arch w.embedding)), (exp_pos _).le⟩
  have hvol_lt : mixedEmbedding.minkowskiBound K I <
      MeasureTheory.volume (mixedEmbedding.convexBodyLT K f) := by
    rw [mixedEmbedding.convexBodyLT_volume, mixedEmbedding.minkowskiBound,
      mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis,
      mixedEmbedding.volume_fundamentalDomain_latticeBasis,
      mixedEmbedding.finrank]
    have hprod_f : (∏ w : InfinitePlace K, (f w : ℝ) ^ w.mult) =
        exp (∑ σ : Arch K, a (.arch σ)) := by
      rw [exp_sum]
      symm
      rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.univ)
        (g := fun σ : K →+* ℂ => InfinitePlace.mk σ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun w _ => ?_
      have hcon : ∀ σ ∈ Finset.univ.filter (fun σ : K →+* ℂ => InfinitePlace.mk σ = w),
          exp (a (.arch σ)) = (f w : ℝ) := by
        intro σ hσ
        have hmk : InfinitePlace.mk σ = w := (Finset.mem_filter.mp hσ).2
        have habs : (Place.arch σ).abs = (Place.arch w.embedding).abs := by
          ext x
          change ‖σ x‖ = ‖w.embedding x‖
          rw [InfinitePlace.norm_embedding_eq, ← hmk, InfinitePlace.apply]
        change exp (a (.arch σ)) = exp (a (.arch w.embedding))
        rw [a.consistent habs]
      rw [Finset.prod_congr rfl hcon, Finset.prod_const]
      congr 1
      exact InfinitePlace.card_filter_mk_eq w
    have hdeg_eq : (∑ σ : Arch K, a (.arch σ)) +
        (∑ p ∈ s, ∑ v : FinEmb K p, a (.fin ⟨p, v⟩)) =
        (Module.finrank ℚ K : ℝ) * a.deg := by
      rw [Divisor.deg_def, Pl.psum_finite s hs_zero]
      have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := by
        exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
      rw [mul_div_cancel₀ _ hd]
      congr 1
      exact Finset.sum_congr rfl fun p _ =>
        congrArg (fun inst : Fintype (FinEmb K p) => @Finset.sum _ _ _ (@Finset.univ _ inst) _)
          (Subsingleton.elim _ _)
    have hdiscr_pos : (0 : ℝ) < |(discr K : ℝ)| :=
      abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K))
    have hsqrt_discr : Real.sqrt |(discr K : ℝ)| =
        exp ((Module.finrank ℚ K : ℝ) * rdLog K / 2) := by
      rw [rdLog]
      have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := by
        exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
      rw [mul_div_cancel₀ _ hd, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hdiscr_pos]
      ring_nf
    have hineq : (FractionalIdeal.absNorm I.1 : ℝ) *
        (2 : ℝ)⁻¹ ^ InfinitePlace.nrComplexPlaces K *
        Real.sqrt |(discr K : ℝ)| * (2 : ℝ) ^ Module.finrank ℚ K <
        (2 : ℝ) ^ InfinitePlace.nrRealPlaces K * (π : ℝ) ^ InfinitePlace.nrComplexPlaces K *
          ∏ w : InfinitePlace K, (f w : ℝ) ^ w.mult := by
      rw [hI_norm, hprod_f, hsqrt_discr]
      have hcard_r := InfinitePlace.card_add_two_mul_card_eq_rank K
      have h2eq : (2 : ℝ)⁻¹ ^ InfinitePlace.nrComplexPlaces K *
          (2 : ℝ) ^ Module.finrank ℚ K =
          (2 : ℝ) ^ InfinitePlace.nrRealPlaces K *
          (2 : ℝ) ^ InfinitePlace.nrComplexPlaces K := by
        rw [← hcard_r, pow_add, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, inv_pow]
        have hpos : (2 : ℝ) ^ InfinitePlace.nrComplexPlaces K ≠ 0 := by positivity
        field_simp [hpos]
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
      calc exp (-(∑ p ∈ s, ∑ v : FinEmb K p, a (.fin ⟨p, v⟩))) *
              (2 : ℝ)⁻¹ ^ InfinitePlace.nrComplexPlaces K *
              exp ((Module.finrank ℚ K : ℝ) * rdLog K / 2) *
              (2 : ℝ) ^ Module.finrank ℚ K
          = (2 : ℝ) ^ InfinitePlace.nrRealPlaces K *
              (2 : ℝ) ^ InfinitePlace.nrComplexPlaces K *
              exp ((Module.finrank ℚ K : ℝ) * rdLog K / 2 -
                ∑ p ∈ s, ∑ v : FinEmb K p, a (.fin ⟨p, v⟩)) := by
            rw [show exp (-(∑ p ∈ s, ∑ v : FinEmb K p, a (.fin ⟨p, v⟩))) *
                (2 : ℝ)⁻¹ ^ InfinitePlace.nrComplexPlaces K *
                exp ((Module.finrank ℚ K : ℝ) * rdLog K / 2) *
                (2 : ℝ) ^ Module.finrank ℚ K =
                ((2 : ℝ)⁻¹ ^ InfinitePlace.nrComplexPlaces K *
                  (2 : ℝ) ^ Module.finrank ℚ K) *
                (exp ((Module.finrank ℚ K : ℝ) * rdLog K / 2) *
                  exp (-(∑ p ∈ s, ∑ v : FinEmb K p, a (.fin ⟨p, v⟩)))) by ring,
              h2eq, ← exp_add, sub_eq_add_neg]
        _ < (2 : ℝ) ^ InfinitePlace.nrRealPlaces K *
              (π : ℝ) ^ InfinitePlace.nrComplexPlaces K *
              exp (∑ σ : Arch K, a (.arch σ)) := by
            apply mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
            · exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by norm_num) Real.two_le_pi _) (by positivity)
            · rw [exp_lt_exp]
              have hlog_nn : 0 ≤ log (Module.finrank ℚ K : ℝ) :=
                Divisor.log_nat_nonneg (Module.finrank ℚ K)
              have hrd_nn : 0 ≤ rdLog K :=
                div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K)))
                  (Nat.cast_nonneg _)
              have hgap : rdLog K / 2 < a.deg := by
                unfold adelicCost at ha
                nlinarith [sq_nonneg (1 + log (Module.finrank ℚ K : ℝ)), hrd_nn]
              have hd_pos : (0 : ℝ) < Module.finrank ℚ K := by
                exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
              have hmul : (Module.finrank ℚ K : ℝ) * (rdLog K / 2) <
                  (Module.finrank ℚ K : ℝ) * a.deg :=
                mul_lt_mul_of_pos_left hgap hd_pos
              have hhalf : (Module.finrank ℚ K : ℝ) * rdLog K / 2 =
                  (Module.finrank ℚ K : ℝ) * (rdLog K / 2) := by ring
              linarith only [hdeg_eq, hmul, hhalf]
            · positivity
            · positivity
    have hlt_en : ENNReal.ofReal ((FractionalIdeal.absNorm I.1 : ℝ) *
        (2 : ℝ)⁻¹ ^ InfinitePlace.nrComplexPlaces K *
        Real.sqrt |(discr K : ℝ)| * (2 : ℝ) ^ Module.finrank ℚ K) <
        ENNReal.ofReal ((2 : ℝ) ^ InfinitePlace.nrRealPlaces K *
          (π : ℝ) ^ InfinitePlace.nrComplexPlaces K *
          ∏ w : InfinitePlace K, (f w : ℝ) ^ w.mult) :=
      (ENNReal.ofReal_lt_ofReal_iff (mul_pos
        (mul_pos (pow_pos two_pos _) (pow_pos Real.pi_pos _))
        (Finset.prod_pos fun w _ => pow_pos (exp_pos _) _))).mpr hineq
    have hI_nn : (0 : ℝ) ≤ (FractionalIdeal.absNorm I.1 : ℝ) := by
      exact_mod_cast FractionalIdeal.absNorm_nonneg I.1
    have hsq : ENNReal.ofReal (Real.sqrt |(discr K : ℝ)|) =
        ENNReal.ofReal (↑(NNReal.sqrt ‖discr K‖₊) : ℝ) := by
      congr 1
      rw [Real.sqrt_eq_iff_eq_sq (abs_nonneg _) (NNReal.coe_nonneg _)]
      norm_cast
      rw [NNReal.sq_sqrt]
      simp [Int.norm_eq_abs]
    have hleft : ENNReal.ofReal ((FractionalIdeal.absNorm I.1 : ℝ) *
        (2 : ℝ)⁻¹ ^ InfinitePlace.nrComplexPlaces K *
        Real.sqrt |(discr K : ℝ)| * (2 : ℝ) ^ Module.finrank ℚ K) =
        ENNReal.ofReal (FractionalIdeal.absNorm I.1 : ℝ) *
        ((2 : ℝ≥0∞)⁻¹ ^ InfinitePlace.nrComplexPlaces K *
          ↑(NNReal.sqrt ‖discr K‖₊)) *
        (2 : ℝ≥0∞) ^ Module.finrank ℚ K := by
      rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hI_nn (by positivity))
          (Real.sqrt_nonneg _)),
        ENNReal.ofReal_mul (mul_nonneg hI_nn (by positivity)),
        ENNReal.ofReal_mul hI_nn, ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos two_pos,
        ENNReal.ofReal_ofNat, hsq, ENNReal.ofReal_coe_nnreal]
      ring
    have hright : ENNReal.ofReal ((2 : ℝ) ^ InfinitePlace.nrRealPlaces K *
        (π : ℝ) ^ InfinitePlace.nrComplexPlaces K *
        ∏ w : InfinitePlace K, (f w : ℝ) ^ w.mult) =
        ↑(mixedEmbedding.convexBodyLTFactor K) *
          ↑(∏ w : InfinitePlace K, f w ^ w.mult) := by
      have hfac : ((mixedEmbedding.convexBodyLTFactor K : ℝ≥0) : ℝ) =
          (2 : ℝ) ^ InfinitePlace.nrRealPlaces K * (π : ℝ) ^ InfinitePlace.nrComplexPlaces K := by
        unfold mixedEmbedding.convexBodyLTFactor
        rw [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_pow, NNReal.coe_ofNat, NNReal.coe_real_pi]
      have hfp : ((∏ w : InfinitePlace K, f w ^ w.mult : ℝ≥0) : ℝ) =
          ∏ w : InfinitePlace K, (f w : ℝ) ^ w.mult := by
        rw [NNReal.coe_prod]
        exact Finset.prod_congr rfl fun w _ => NNReal.coe_pow _ _
      rw [← hfac, ← hfp, ← NNReal.coe_mul, ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul]
    rw [← hleft, ← hright]
    exact hlt_en
  obtain ⟨x, hxI, hx_ne, hx_arch⟩ := mixedEmbedding.exists_ne_zero_mem_ideal_lt K I hvol_lt
  refine ⟨x, hx_ne, ?_⟩
  rintro (σ | ⟨p, v⟩)
  · have hbd := hx_arch (InfinitePlace.mk σ)
    have habs : (Place.arch σ).abs = (Place.arch (InfinitePlace.mk σ).embedding).abs := by
      ext y
      change ‖σ y‖ = ‖(InfinitePlace.mk σ).embedding y‖
      rw [InfinitePlace.norm_embedding_eq, InfinitePlace.apply]
    rw [a.consistent habs]
    exact hbd.le
  · letI : Fact p.val.Prime := ⟨p.property⟩
    refine (norm_exp_divisor_at a p v x).mpr ?_
    have hmem := valuation_le_of_mem_prod_zpow S k (by simpa [I, Punit] using hxI)
    by_cases hP : finEmbToSpec v ∈ S
    · have hp_mem : p ∈ s := by
        obtain ⟨q, hq, hPq⟩ := Finset.mem_biUnion.mp hP
        have heq := prime_eq_of_mem_primesOver hPq (finEmbToSpec_mem_primesOver v)
        exact heq ▸ hq
      rw [← hk_eq p hp_mem (finEmbToSpec v) (finEmbToSpec_mem_primesOver v)]
      exact hmem.1 _ hP
    · have hp_not : p ∉ s := fun hps =>
        hP (Finset.mem_biUnion.mpr ⟨p, hps, finEmbToSpec_mem_primesOver v⟩)
      rw [divisorExp_eq_zero_of_zero a p v (hs_zero p hp_not v), neg_zero, WithZero.exp_zero]
      exact hmem.2 _ hP

end DivisorSmall

end Conjectures.Bsd.ShaAvJetsComplete
