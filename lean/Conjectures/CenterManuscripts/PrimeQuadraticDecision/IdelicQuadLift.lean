import Mathlib
import Conjectures.CenterManuscripts.PrimeResidueSupply.RayClassPrimes
import Conjectures.CenterManuscripts.PrimeQuadraticDecision.SplitSolvability

/-!
# IdelicQuadLift

Given a non-square `D : ℤ`, `N' ≠ 0`, a rational point `(v₀, u₀)` on `v^2 - D u^2 = N'`
whose non-`SList` denominators are coprime to `2 * D * N' * M₁ * ∏ b_i`, and integer residues
`(v_mod, u_mod)` of `(v₀, u₀)` mod `M₁`, uses `PrimeResidueSupply.frequently_varpi_mem_coset`
on `K = ℚ(√D)` to find an odd prime `q > N_bound` satisfying all Kummer conditions `(b, l) ∈ F`
and `(v, u) ∈ L'^2` (`L' = ℤ[SList⁻¹, 1/q]`) on `v^2 - D u^2 = N'` with
`(v - v_mod) / M₁ ∈ L'` and `(u - u_mod) / M₁ ∈ L'`.
-/

namespace PrimeQuadraticDecision

open Filter NumberField IsDedekindDomain
open OAI.NumberTheory.Transcendence.Arith PrimeDensity CFT
open OAI.NumberTheory.ExtendedRiemannHypothesis

noncomputable section

section LocalHelpers

private lemma norm_eq_one_of_sub_one_lt {K : Type} [Field K] [NumberField K]
    (v : FinPlace K) {x : (Place.fin v).Completion} (hx : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have h1 : x = 1 + (x - 1) := by ring
  rw [h1]
  have hlt : ‖x - 1‖ < ‖(1 : (Place.fin v).Completion)‖ := by simpa using hx
  have hmax := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne'
  rw [norm_one, max_eq_left hx.le] at hmax
  exact hmax

private lemma norm_abv_nat_lt_one_iff {K : Type} [Field K] [NumberField K]
    (v : FinPlace K) (M : ℕ) (hM : 0 < M) :
    ‖(M : (Place.fin v).Completion)‖ < 1 ↔ v.resPrime.val ∣ M := by
  have heq : ‖(M : (Place.fin v).Completion)‖ = v.abv (M : K) := by
    simpa [Place.abv_fin] using (Place.norm_algebraMap (Place.fin v) (M : K))
  rw [heq]
  constructor
  · intro hlt
    have hmem : (M : 𝓞 K) ∈ v.asIdeal := by
      by_contra hnot
      have h1 : v.abv ((M : 𝓞 K) : K) = 1 := (v.abv_eq_one_iff (M : 𝓞 K)).mpr hnot
      have h2 : ((M : 𝓞 K) : K) = (M : K) := by simp
      rw [h2] at h1; linarith
    have hunder : (M : ℤ) ∈ v.asIdeal.under ℤ := by simpa [Ideal.mem_comap] using hmem
    rw [v.under_int, Ideal.mem_span_singleton] at hunder
    exact Int.natCast_dvd_natCast.mp hunder
  · intro hdvd
    have hunder : (M : ℤ) ∈ v.asIdeal.under ℤ := by
      rw [v.under_int, Ideal.mem_span_singleton]
      exact Int.natCast_dvd_natCast.mpr hdvd
    have hmem : (M : 𝓞 K) ∈ v.asIdeal := by simpa [Ideal.mem_comap] using hunder
    have hle : v.abv ((M : 𝓞 K) : K) ≤ 1 := (FinPlace.isIntegral_iff _).mp (isIntegral_natCast M) v
    have hne : v.abv ((M : 𝓞 K) : K) ≠ 1 := fun h => ((v.abv_eq_one_iff (M : 𝓞 K)).mp h) hmem
    have h2 : ((M : 𝓞 K) : K) = (M : K) := by simp
    rw [← h2]
    exact lt_of_le_of_ne hle hne

private lemma abv_nat_eq_one_of_not_dvd {K : Type} [Field K] [NumberField K]
    (v : FinPlace K) {n : ℕ} (hn : 0 < n) (hnd : ¬ v.resPrime.val ∣ n) :
    v.abv (n : K) = 1 := by
  have hle : v.abv (n : K) ≤ 1 := (FinPlace.isIntegral_iff _).mp (isIntegral_natCast n) v
  have hge : ¬ v.abv (n : K) < 1 := by
    rw [← (by simpa [Place.abv_fin] using (Place.norm_algebraMap (Place.fin v) (n : K)) :
      ‖(n : (Place.fin v).Completion)‖ = v.abv (n : K)), norm_abv_nat_lt_one_iff v n hn]
    exact hnd
  exact le_antisymm hle (not_lt.mp hge)

private lemma abv_int_eq_natAbs {K : Type} [Field K] [NumberField K]
    (v : FinPlace K) (z : ℤ) : v.abv (z : K) = v.abv (z.natAbs : K) := by
  rcases Int.natAbs_eq z with h | h
  · have hK : (z : K) = (z.natAbs : K) := by simpa using congrArg (Int.cast (R := K)) h
    rw [hK]
  · have hK : (z : K) = -(z.natAbs : K) := by simpa using congrArg (Int.cast (R := K)) h
    rw [hK, map_neg_eq_map]

private lemma abv_rat_le_one_of_not_dvd_den {K : Type} [Field K] [NumberField K]
    (v : FinPlace K) (r : ℚ) (hnd : ¬ v.resPrime.val ∣ r.den) :
    v.abv (r : K) ≤ 1 := by
  rw [show (r : K) = (r.num : K) / (r.den : K) by rw [Rat.cast_def],
    map_div₀, abv_nat_eq_one_of_not_dvd v r.pos hnd, div_one]
  exact (FinPlace.isIntegral_iff _).mp (isIntegral_intCast _) v

private lemma abv_add_le_max {K : Type} [Field K] [NumberField K]
    (v : FinPlace K) (x y : K) : v.abv (x + y) ≤ max (v.abv x) (v.abv y) := by
  have h : ∀ z : K, v.abv z = ‖algebraMap K (Place.fin v).Completion z‖ := fun z => by
    simp [Place.abv_fin]
  rw [h, h, h, map_add]
  exact IsUltrametricDist.norm_add_le_max _ _

private lemma abv_sub_le_max {K : Type} [Field K] [NumberField K]
    (v : FinPlace K) (x y : K) : v.abv (x - y) ≤ max (v.abv x) (v.abv y) := by
  have h : ∀ z : K, v.abv z = ‖algebraMap K (Place.fin v).Completion z‖ := fun z => by
    simp [Place.abv_fin]
  rw [h, h, h, sub_eq_add_neg, map_add, map_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg])

private lemma finite_finPlace_dvd {K : Type} [Field K] [NumberField K]
    (M : ℕ) (hM : 0 < M) :
    {v : FinPlace K | ‖(M : (Place.fin v).Completion)‖ < 1}.Finite := by
  have hsub : {v : FinPlace K | ‖(M : (Place.fin v).Completion)‖ < 1} ⊆
      ⋃ p ∈ M.primeFactors, {v : FinPlace K | v.resPrime.val = p} := by
    intro v hv
    have hdvd : v.resPrime.val ∣ M := (norm_abv_nat_lt_one_iff v M hM).mp hv
    exact Set.mem_iUnion₂.mpr ⟨v.resPrime.val, Nat.mem_primeFactors.mpr ⟨v.resPrime.property, hdvd, hM.ne'⟩, rfl⟩
  exact (M.primeFactors.finite_toSet.biUnion fun p _ => FinPlace.finite_resPrime K p).subset hsub

private def congrSubgroup {K : Type} [Field K] [NumberField K]
    (v : FinPlace K) (M : ℕ) (hM : 0 < M) : Subgroup (Place.fin v).Completionˣ :=
  if hlt : ‖(M : (Place.fin v).Completion)‖ < 1 then
    { carrier := {u : (Place.fin v).Completionˣ |
        ‖(u : (Place.fin v).Completion) - 1‖ < ‖(M : (Place.fin v).Completion)‖}
      one_mem' := by
        simp only [Set.mem_ofPred_eq, Units.val_one, sub_self, norm_zero]
        exact norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hM.ne')
      mul_mem' := fun {u w} hu hw => by
        simp only [Set.mem_ofPred_eq] at hu hw ⊢
        have hw1 : ‖(w : (Place.fin v).Completion)‖ = 1 :=
          norm_eq_one_of_sub_one_lt v (hw.trans hlt)
        have hsplit : (u * w : (Place.fin v).Completionˣ).val - 1 =
            ((u : (Place.fin v).Completion) - 1) * (w : (Place.fin v).Completion) +
              ((w : (Place.fin v).Completion) - 1) := by
          simp [Units.val_mul]; ring
        rw [hsplit]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hw)
        rw [norm_mul, hw1, mul_one]
        exact hu
      inv_mem' := fun {u} hu => by
        simp only [Set.mem_ofPred_eq] at hu ⊢
        have hu1 : ‖(u : (Place.fin v).Completion)‖ = 1 :=
          norm_eq_one_of_sub_one_lt v (hu.trans hlt)
        have hsplit : ((u⁻¹ : (Place.fin v).Completionˣ) : (Place.fin v).Completion) - 1 =
            -((u⁻¹ : (Place.fin v).Completionˣ) : (Place.fin v).Completion) *
              ((u : (Place.fin v).Completion) - 1) := by
          rw [Units.val_inv_eq_inv_val]
          have hu0 : (u : (Place.fin v).Completion) ≠ 0 := u.ne_zero
          field_simp [hu0]; ring
        rw [hsplit, norm_mul, norm_neg, Units.val_inv_eq_inv_val, norm_inv, hu1, inv_one, one_mul]
        exact hu }
  else
    (Place.fin v).subgroup

private lemma isOpen_congrSubgroup {K : Type} [Field K] [NumberField K]
    (v : FinPlace K) (M : ℕ) (hM : 0 < M) :
    IsOpen (congrSubgroup v M hM : Set (Place.fin v).Completionˣ) := by
  unfold congrSubgroup
  split_ifs with hlt
  · exact isOpen_lt (continuous_norm.comp (Units.continuous_val.sub continuous_const)) continuous_const
  · exact (Place.fin v).isOpen_subgroup

private def rayBoxK {K : Type} [Field K] [NumberField K] (M : ℕ) (hM : 0 < M) :
    Subgroup (Idele K) :=
  Idele.box fun w =>
    match w with
    | .fin v => congrSubgroup v M hM
    | .inf v => (Place.Infinity.sign v).ker

private lemma isOpen_rayBoxK {K : Type} [Field K] [NumberField K] (M : ℕ) (hM : 0 < M) :
    IsOpen (rayBoxK (K := K) M hM : Set (Idele K)) := by
  apply Idele.isOpen_box
  · intro w
    cases w with
    | fin v => exact isOpen_congrSubgroup v M hM
    | inf v => exact Place.Infinity.isOpen_ker_sign v
  · have hfin_div := finite_finPlace_dvd (K := K) M hM
    have hfin_all : {w : Place K | match w with
        | .fin v => ‖(M : (Place.fin v).Completion)‖ < 1
        | .inf _ => True}.Finite := by
      have h1 : (Place.fin '' {v : FinPlace K | ‖(M : (Place.fin v).Completion)‖ < 1}).Finite :=
        hfin_div.image Place.fin
      have h2 : (Place.inf '' (Set.univ : Set (InfinitePlace K))).Finite :=
        Set.finite_univ.image Place.inf
      refine (h1.union h2).subset fun w hw => ?_
      cases w with
      | fin v => exact Or.inl ⟨v, hw, rfl⟩
      | inf v => exact Or.inr ⟨v, trivial, rfl⟩
    rw [Filter.eventually_cofinite]
    refine hfin_all.subset fun w hw => ?_
    cases w with
    | fin v =>
      by_contra hnot
      have hnot' : ¬ ‖(M : (Place.fin v).Completion)‖ < 1 := hnot
      apply hw
      change (Place.fin v).subgroup ≤ congrSubgroup v M hM
      unfold congrSubgroup
      rw [dite_eq_right (fun h => absurd h hnot')]
    | inf v => trivial

private lemma norm_pos_of_signs {K : Type} [Field K] [NumberField K]
    {α : Kˣ} (hpos : ∀ v : InfinitePlace K, Place.Infinity.sign v (Idele.diag α (.inf v)) = 1) :
    0 < Algebra.norm ℚ (α : K) := by
  have hreal : (0 : ℝ) < (Algebra.norm ℚ (α : K) : ℝ) := by
    let v₀ : InfinitePlace ℚ := InfinitePlace.mk (Rat.castHom ℂ)
    have hv₀_real : v₀.IsReal := by
      rw [InfinitePlace.isReal_iff]; ext x; simp [v₀]
    have hprod := Place.prod_norm (K := ℚ) (L := K) (v := Place.inf v₀) (α : K)
    have h1 := congrArg (Place.Infinity.equivReal hv₀_real) hprod
    rw [map_prod] at h1
    have hrhs : Place.Infinity.equivReal hv₀_real
        (algebraMap ℚ (Place.inf v₀).Completion (Algebra.norm ℚ (α : K))) =
        (Algebra.norm ℚ (α : K) : ℝ) := by
      have h1' : algebraMap ℚ (Place.inf v₀).Completion (Algebra.norm ℚ (α : K)) =
          ((Algebra.norm ℚ (α : K) : ℚ) : (Place.inf v₀).Completion) := rfl
      rw [h1', map_ratCast]
    rw [← h1.trans hrhs]
    apply Finset.prod_pos
    rintro ⟨wval, hcom⟩ _
    cases wval with
    | fin u => cases hcom
    | inf u =>
      have heq_norm := Place.Infinity.equivReal_norm hv₀_real hcom
        (algebraMap K (Place.inf u).Completion (α : K))
      have hpos_u : 0 < Algebra.norm ℝ (algebraMap K (Place.inf u).Completion (α : K)) :=
        (Place.Infinity.sign_eq_one u (Idele.diag α (.inf u))).mp (hpos u)
      exact heq_norm.symm ▸ hpos_u
  exact_mod_cast hreal

private lemma mem_adjoin_of_abv_le_one {K : Type} [Field K] [NumberField K]
    {S' : Set ℕ} (hS'_pr : ∀ p ∈ S', p.Prime) (x : ℚ)
    (hx : ∀ w : FinPlace K, w.resPrime.val ∉ S' → w.abv (x : K) ≤ 1) :
    x ∈ Algebra.adjoin ℤ ((fun p : ℕ => (p : ℚ)⁻¹) '' S') := by
  rw [mem_adjoin_iff_den_primes hS'_pr]
  intro p hp hpdvd
  by_contra hpnot
  have hmax_Z : (Ideal.span ({(p : ℤ)} : Set ℤ)).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  obtain ⟨P, hP_max, hP_under⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (R := ℤ) (S := 𝓞 K)
    (Ideal.span ({(p : ℤ)} : Set ℤ)) (by
      intro z hz; rw [RingHom.mem_ker] at hz
      have hz0 : z = 0 := by simpa using hz
      subst hz0; exact Ideal.zero_mem _)
  have hP_ne_bot : P ≠ ⊥ := by
    intro hbot
    have : (p : ℤ) ∈ Ideal.span ({(p : ℤ)} : Set ℤ) := Ideal.mem_span_singleton_self _
    rw [← hP_under, hbot] at this; simp at this; exact hp.ne_zero this
  let w : FinPlace K := ⟨P, hP_max.isPrime, hP_ne_bot⟩
  have hw_p : w.resPrime.val = p := by
    have h1 := w.under_int
    change P.under ℤ = Ideal.span ({(w.resPrime.val : ℤ)} : Set ℤ) at h1
    rw [hP_under] at h1
    have hd1 : (w.resPrime.val : ℤ) ∣ (p : ℤ) :=
      Ideal.mem_span_singleton.mp (h1 ▸ Ideal.mem_span_singleton_self _)
    exact (Nat.prime_dvd_prime_iff_eq w.resPrime.property hp).mp (Int.natCast_dvd_natCast.mp hd1)
  have hle1 : w.abv (x : K) ≤ 1 := hx w (by rwa [hw_p])
  have hnum_cop : ¬ p ∣ x.num.natAbs := fun h => by
    have h1 : p ∣ Nat.gcd x.num.natAbs x.den := Nat.dvd_gcd h hpdvd
    rw [x.reduced] at h1; exact hp.not_dvd_one h1
  have hpos_num : 0 < x.num.natAbs := Nat.pos_of_ne_zero (fun h0 => hnum_cop (h0 ▸ dvd_zero p))
  have hnum_abv : w.abv (x.num : K) = 1 := by
    rw [abv_int_eq_natAbs, abv_nat_eq_one_of_not_dvd w hpos_num (by rwa [hw_p])]
  have hden_lt : w.abv (x.den : K) < 1 := by
    rw [← (by simpa [Place.abv_fin] using (Place.norm_algebraMap (Place.fin w) (x.den : K)) :
      ‖(x.den : (Place.fin w).Completion)‖ = w.abv (x.den : K)),
      norm_abv_nat_lt_one_iff w x.den x.pos, hw_p]
    exact hpdvd
  have hden_pos : 0 < w.abv (x.den : K) := by
    rw [← (by simpa [Place.abv_fin] using (Place.norm_algebraMap (Place.fin w) (x.den : K)) :
      ‖(x.den : (Place.fin w).Completion)‖ = w.abv (x.den : K))]
    exact norm_pos_iff.mpr (Nat.cast_ne_zero.mpr x.den_nz)
  rw [show (x : K) = (x.num : K) / (x.den : K) by rw [Rat.cast_def], map_div₀, hnum_abv] at hle1
  have : 1 < 1 / w.abv (x.den : K) := (one_lt_div hden_pos).mpr hden_lt
  linarith

private lemma abv_nat_le_one {K : Type} [Field K] [NumberField K]
    (v : FinPlace K) (n : ℕ) : v.abv (n : K) ≤ 1 :=
  (FinPlace.isIntegral_iff _).mp (isIntegral_natCast n) v

private lemma abv_int_le_one {K : Type} [Field K] [NumberField K]
    (v : FinPlace K) (n : ℤ) : v.abv (n : K) ≤ 1 :=
  (FinPlace.isIntegral_iff _).mp (isIntegral_intCast n) v

private lemma padicValNat_absNorm_eq_sum {K : Type} [Field K] [NumberField K]
    (p : ℕ) (hp : p.Prime) (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥) :
    multiplicity p J.absNorm =
      ∑ v' ∈ (FinPlace.finite_resPrime K p).toFinset,
        v'.f * (UniqueFactorizationMonoid.normalizedFactors J).count v'.asIdeal := by
  classical
  let T_p := (FinPlace.finite_resPrime K p).toFinset
  have hmem_Tp : ∀ v' : FinPlace K, v' ∈ T_p ↔ v'.resPrime.val = p := fun v' => by simp [T_p]
  have hprod := Ideal.prod_normalizedFactors_eq_self hJ
  have hnorm := congrArg Ideal.absNorm hprod
  rw [map_multiset_prod] at hnorm
  rw [← hnorm]
  have hfac_pr : ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors J, Prime P :=
    fun P hP => UniqueFactorizationMonoid.prime_of_normalized_factor P hP
  generalize UniqueFactorizationMonoid.normalizedFactors J = ms at hfac_pr ⊢
  induction ms using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.count_zero, mul_zero,
      Finset.sum_const_zero]
    exact padicValNat.eq_zero_of_not_dvd hp.not_dvd_one
  | cons P tl ih =>
    have hP_pr : Prime P := hfac_pr P (Multiset.mem_cons_self P tl)
    have htl_pr : ∀ Q ∈ tl, Prime Q := fun Q hQ => hfac_pr Q (Multiset.mem_cons_of_mem hQ)
    have hP_ne : P ≠ ⊥ := hP_pr.ne_zero
    have hP_abs_pos : 0 < P.absNorm := Ideal.absNorm_pos_of_nonZeroDivisors ⟨P, mem_nonZeroDivisors_of_ne_zero hP_ne⟩
    have htl_abs_pos : 0 < (tl.map Ideal.absNorm).prod := by
      apply Multiset.prod_pos; intro n hn
      obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp hn
      exact Ideal.absNorm_pos_of_nonZeroDivisors ⟨Q, mem_nonZeroDivisors_of_ne_zero (htl_pr Q hQ).ne_zero⟩
    have : Fact p.Prime := ⟨hp⟩
    rw [Multiset.map_cons, Multiset.prod_cons,
      padicValNat.mul hP_abs_pos.ne' htl_abs_pos.ne', ih htl_pr]
    let vP : FinPlace K := ⟨P, Ideal.isPrime_of_prime hP_pr, hP_ne⟩
    have hP_eq : multiplicity p P.absNorm = if vP ∈ T_p then vP.f else 0 := by
      rw [vP.absNorm_eq]
      by_cases hvP : vP ∈ T_p
      · have hp_eq : vP.resPrime.val = p := (hmem_Tp vP).mp hvP
        rw [if_pos hvP, hp_eq, padicValNat.prime_pow]
      · rw [if_neg hvP]
        have hp_ne : vP.resPrime.val ≠ p := fun h => hvP ((hmem_Tp vP).mpr h)
        apply padicValNat.eq_zero_of_not_dvd; intro hd
        exact hp_ne ((Nat.prime_dvd_prime_iff_eq hp vP.resPrime.property).mp (hp.dvd_of_dvd_pow hd)).symm
    rw [hP_eq]
    have hsum_add : ∑ v' ∈ T_p, v'.f * (P ::ₘ tl).count v'.asIdeal =
        (∑ v' ∈ T_p, v'.f * (if P = v'.asIdeal then 1 else 0)) +
        ∑ v' ∈ T_p, v'.f * tl.count v'.asIdeal := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v' _ => ?_
      rw [Multiset.count_cons, mul_add]
      by_cases hPv : v'.asIdeal = P
      · rw [hPv]; simp; ring
      · simp [hPv, Ne.symm hPv]
    rw [hsum_add]; congr 1
    by_cases hvP : vP ∈ T_p
    · rw [if_pos hvP, Finset.sum_eq_single vP]
      · simp [vP]
      · intro v' _ hne
        have hne' : P ≠ v'.asIdeal := fun h => hne (IsDedekindDomain.HeightOneSpectrum.ext h.symm)
        simp [hne']
      · intro hnot; exact absurd hvP hnot
    · rw [if_neg hvP]; symm; apply Finset.sum_eq_zero; intro v' _
      have hne' : P ≠ v'.asIdeal := fun h => hvP (by
        have : vP = v' := IsDedekindDomain.HeightOneSpectrum.ext h; rwa [this])
      simp [hne']

private lemma count_normalizedFactors_mul {K : Type} [Field K] [NumberField K]
    (v' : FinPlace K) {A B : Ideal (𝓞 K)} (hA : A ≠ ⊥) (hB : B ≠ ⊥) :
    (UniqueFactorizationMonoid.normalizedFactors (A * B)).count v'.asIdeal =
      (UniqueFactorizationMonoid.normalizedFactors A).count v'.asIdeal +
      (UniqueFactorizationMonoid.normalizedFactors B).count v'.asIdeal := by
  have h := UniqueFactorizationMonoid.normalizedFactors_mul hA hB
  have heq : UniqueFactorizationMonoid.normalizedFactors (A * B) =
      UniqueFactorizationMonoid.normalizedFactors A + UniqueFactorizationMonoid.normalizedFactors B := by
    simpa [Associated, Ideal.isUnit_iff] using h
  rw [heq, Multiset.count_add]

private lemma count_normalizedFactors_prod {K : Type} [Field K] [NumberField K]
    [DecidableEq (FinPlace K)]
    (v' : FinPlace K) (s : Finset (FinPlace K)) (f : FinPlace K → ℕ) :
    (UniqueFactorizationMonoid.normalizedFactors (∏ u ∈ s, u.asIdeal ^ f u)).count v'.asIdeal =
      if v' ∈ s then f v' else 0 := by
  have hne_all : ∀ t : Finset (FinPlace K), (∏ u ∈ t, u.asIdeal ^ f u) ≠ ⊥ := fun t =>
    Finset.prod_ne_zero_iff.mpr fun u _ => pow_ne_zero _ u.ne_bot
  induction s using Finset.induction_on with
  | empty => simp [UniqueFactorizationMonoid.normalizedFactors_one]
  | insert u s hu ih =>
    rw [Finset.prod_insert hu, count_normalizedFactors_mul v' (pow_ne_zero _ u.ne_bot) (hne_all s), ih]
    have hpow : (UniqueFactorizationMonoid.normalizedFactors (u.asIdeal ^ f u)).count v'.asIdeal =
        if u = v' then f u else 0 := by
      have hpr : Prime u.asIdeal := Ideal.prime_of_isPrime u.ne_bot u.isPrime
      have hnorm_u : normalize u.asIdeal = u.asIdeal := by
        obtain ⟨e, he⟩ := normalize_associated u.asIdeal
        have : (e : Ideal (𝓞 K)) = 1 := (Ideal.one_eq_top (R := 𝓞 K)).symm ▸ Ideal.isUnit_iff.mp e.isUnit
        simpa [this] using he.symm
      have h1 : UniqueFactorizationMonoid.normalizedFactors (u.asIdeal ^ f u) =
          Multiset.replicate (f u) u.asIdeal := by
        rw [UniqueFactorizationMonoid.normalizedFactors_pow,
            UniqueFactorizationMonoid.normalizedFactors_irreducible hpr.irreducible, hnorm_u,
            Multiset.nsmul_singleton]
      rw [h1, Multiset.count_replicate]
      by_cases huv : u = v'
      · subst huv; simp
      · have : u.asIdeal ≠ v'.asIdeal := fun h => huv (IsDedekindDomain.HeightOneSpectrum.ext h)
        simp [huv, this]
    rw [hpow]
    by_cases huv : u = v'
    · subst huv; simp [hu]
    · simp [huv, Ne.symm huv]

private lemma fractionalIdeal_count_prime {K : Type} [Field K] [NumberField K]
    (v' : FinPlace K) (P : Ideal (𝓞 K)) (hP : Prime P) :
    FractionalIdeal.count K v' (P : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
      if P = v'.asIdeal then 1 else 0 := by
  let vP : FinPlace K := ⟨P, Ideal.isPrime_of_prime hP, hP.ne_zero⟩
  have h1 : (P : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
      (Idele.ideal (varpi vP) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
    rw [varpi, Idele.ideal_single, vP.ord_uniformizer, zpow_one]; rfl
  rw [h1, Idele.count_ideal]
  by_cases hPv : P = v'.asIdeal
  · have heq : vP = v' := IsDedekindDomain.HeightOneSpectrum.ext hPv
    subst heq; simp [vP, varpi, Idele.single_same, vP.ord_uniformizer]
  · have hne : Place.fin v' ≠ Place.fin vP := fun h =>
      hPv (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal (Place.fin.inj h)).symm
    simp [hPv, varpi, Idele.single_ne hne]

private lemma count_normalizedFactors_span {K : Type} [Field K] [NumberField K]
    (v' : FinPlace K) (xO : 𝓞 K) (hxO : xO ≠ 0) :
    ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({xO} : Set (𝓞 K)))).count v'.asIdeal : ℤ) =
      v'.ord ((Place.fin v').algebraUnits (Units.mk0 (xO : K) (by exact_mod_cast hxO))) := by
  let xU : Kˣ := Units.mk0 (xO : K) (by exact_mod_cast hxO)
  rw [v'.ord_algebraUnits xU]
  have hcoe : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (xU : K) =
      (Ideal.span ({xO} : Set (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :=
    (FractionalIdeal.coeIdeal_span_singleton xO).symm
  rw [hcoe]
  have hne_sp : Ideal.span ({xO} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hxO
  have hprod := Ideal.prod_normalizedFactors_eq_self hne_sp
  have hfac_pr : ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({xO} : Set (𝓞 K))), Prime P :=
    fun P hP => UniqueFactorizationMonoid.prime_of_normalized_factor P hP
  conv_rhs => rw [← hprod]
  generalize UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({xO} : Set (𝓞 K))) = ms at hfac_pr ⊢
  induction ms using Multiset.induction_on with
  | empty =>
    simp [Ideal.one_eq_top, FractionalIdeal.coeIdeal_top, FractionalIdeal.count_one]
  | cons P tl ih =>
    have hP_pr : Prime P := hfac_pr P (Multiset.mem_cons_self P tl)
    have htl_pr : ∀ Q ∈ tl, Prime Q := fun Q hQ => hfac_pr Q (Multiset.mem_cons_of_mem hQ)
    have htl_ne : tl.prod ≠ ⊥ := fun h0 =>
      (htl_pr ⊥ (Multiset.prod_eq_zero_iff.mp h0)).ne_zero rfl
    rw [Multiset.prod_cons, FractionalIdeal.coeIdeal_mul,
      FractionalIdeal.count_mul K v' (FractionalIdeal.coeIdeal_ne_zero.mpr hP_pr.ne_zero)
        (FractionalIdeal.coeIdeal_ne_zero.mpr htl_ne),
      fractionalIdeal_count_prime v' P hP_pr, ← ih htl_pr, Multiset.count_cons]
    by_cases hPv : P = v'.asIdeal
    · subst hPv; simp; ring
    · simp [hPv, Ne.symm hPv]

end LocalHelpers

section QuadraticField

private lemma irreducible_X_sq_sub_C {D : ℤ} (hD : ∀ r : ℚ, r ^ 2 ≠ (D : ℚ)) :
    Irreducible (Polynomial.X ^ 2 - Polynomial.C (D : ℚ)) := by
  let f : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C (D : ℚ)
  change Irreducible f
  have hdeg : f.natDegree = 2 := by dsimp [f]; compute_degree!
  have hf0 : f ≠ 0 := by intro h0; rw [h0] at hdeg; simp at hdeg
  refine ⟨fun hu => by
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega, ?_⟩
  intro p q hpq
  have hp0 : p ≠ 0 := fun h => hf0 (by rw [hpq, h, zero_mul])
  have hq0 : q ≠ 0 := fun h => hf0 (by rw [hpq, h, mul_zero])
  have hsum : p.natDegree + q.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, hdeg]
  by_cases hp1 : p.natDegree = 0
  · left
    rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hp0, hp1]; rfl
  by_cases hq1 : q.natDegree = 0
  · right
    rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hq0, hq1]; rfl
  exfalso
  have hp_deg : p.natDegree = 1 := by omega
  have hlead : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
  let r : ℚ := -(p.coeff 0) / p.leadingCoeff
  have hpr : p.eval r = 0 := by
    have hlin : p = Polynomial.C p.leadingCoeff * Polynomial.X + Polynomial.C (p.coeff 0) := by
      ext n
      rcases n with _ | _ | n
      · simp
      · simp [Polynomial.leadingCoeff, hp_deg]
      · have hgt : p.natDegree < n + 2 := by omega
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    rw [hlin, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_C]
    dsimp [r]; field_simp [hlead]; ring
  have hfr : f.eval r = 0 := by rw [hpq, Polynomial.eval_mul, hpr, zero_mul]
  simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hfr
  exact hD r (sub_eq_zero.mp hfr)

/-- Norm formula in `K = AdjoinRoot (X^2 - C (D : ℚ))`: `(Algebra.norm ℚ x : K) = x * conj x`. -/
private lemma quad_norm_eq_mul_conj {D : ℤ} (hD : ∀ r : ℚ, r ^ 2 ≠ (D : ℚ)) :
    let poly : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C (D : ℚ)
    let _ : Fact (Irreducible poly) := ⟨irreducible_X_sq_sub_C hD⟩
    let K := AdjoinRoot poly
    let sqD : K := AdjoinRoot.root poly
    have hsq : sqD ^ 2 = (D : K) := by
      have h0 := AdjoinRoot.eval₂_root poly
      simp only [poly, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h0
      exact sub_eq_zero.mp h0
    let conj : K →ₐ[ℚ] K := AdjoinRoot.liftAlgHom poly (Algebra.ofId ℚ K) (-sqD) (by
      dsimp only [poly]
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, neg_sq, hsq]
      simp)
    ∀ x : K, (Algebra.norm ℚ x : K) = x * conj x := by
  intro poly _ K sqD hsq conj x
  let pb := AdjoinRoot.powerBasis (show poly ≠ 0 from (irreducible_X_sq_sub_C hD).ne_zero)
  have hdeg_poly : poly.natDegree = 2 := by dsimp [poly]; compute_degree!
  have hdim_pb : pb.dim = 2 := by dsimp [pb]; rw [AdjoinRoot.powerBasis_dim, hdeg_poly]
  have hconj_sqD : conj sqD = -sqD := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hconj_rat : ∀ r : ℚ, conj (r : K) = (r : K) := fun r => conj.commutes r
  let c := pb.basis.repr x
  let a : ℚ := c ⟨0, by omega⟩
  let b : ℚ := c ⟨1, by omega⟩
  have hx_eq : x = (a : K) + (b : K) * sqD := by
    have hrepr := (pb.basis.sum_repr x).symm
    have hsum : ∑ i : Fin pb.dim, c i • pb.basis i = (a : K) + (b : K) * sqD := by
      have h2 : ∑ i : Fin 2, c (Fin.cast hdim_pb.symm i) • pb.basis (Fin.cast hdim_pb.symm i) =
          ∑ i : Fin pb.dim, c i • pb.basis i :=
        Fintype.sum_equiv (finCongr hdim_pb.symm) _ _ (fun _ => rfl)
      rw [← h2, Fin.sum_univ_two]
      simp only [Fin.cast, Fin.val_zero, Fin.val_one, PowerBasis.coe_basis,
        pow_zero, pow_one, Algebra.smul_def, mul_one]
      rfl
    rw [hrepr]; exact hsum
  have hnorm_val : Algebra.norm ℚ x = a ^ 2 - (D : ℚ) * b ^ 2 := by
    trans (Algebra.leftMulMatrix pb.basis x).det
    · exact Algebra.norm_eq_matrix_det pb.basis x
    have heqM : Algebra.leftMulMatrix pb.basis x =
        (Matrix.of ![![a, (D : ℚ) * b], ![b, a]]).reindex (finCongr hdim_pb.symm) (finCongr hdim_pb.symm) := by
      ext i j
      have hi : i.1 = 0 ∨ i.1 = 1 := by omega
      have hj : j.1 = 0 ∨ j.1 = 1 := by omega
      have hact0 : x * pb.basis ⟨0, by omega⟩ = a • pb.basis ⟨0, by omega⟩ + b • pb.basis ⟨1, by omega⟩ := by
        rw [hx_eq]; simp [pb, sqD, Algebra.smul_def]
      have hact1 : x * pb.basis ⟨1, by omega⟩ = ((D : ℚ) * b) • pb.basis ⟨0, by omega⟩ + a • pb.basis ⟨1, by omega⟩ := by
        rw [hx_eq]; simp only [PowerBasis.coe_basis, AdjoinRoot.powerBasis_gen, pow_zero, pow_one,
          Algebra.smul_def, map_mul, map_intCast, Rat.cast_intCast]
        calc ((a : K) + (b : K) * sqD) * sqD = (b : K) * sqD ^ 2 + (a : K) * sqD := by ring
          _ = (D : K) * (b : K) * 1 + (a : K) * sqD := by rw [hsq]; ring
      rcases hj with hj0 | hj1
      · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hjeq, Algebra.leftMulMatrix_eq_repr_mul, hact0, map_add, map_smul, map_smul,
          pb.basis.repr_self, pb.basis.repr_self]
        rcases hi with hi0 | hi1
        · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; simp [Matrix.reindex, finCongr]
        · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1]; simp [Matrix.reindex, finCongr]
      · have hjeq : j = ⟨1, by omega⟩ := Fin.ext hj1
        rw [hjeq, Algebra.leftMulMatrix_eq_repr_mul, hact1, map_add, map_smul, map_smul,
          pb.basis.repr_self, pb.basis.repr_self]
        rcases hi with hi0 | hi1
        · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; simp [Matrix.reindex, finCongr]
        · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1]; simp [Matrix.reindex, finCongr]
    rw [heqM, Matrix.det_reindex_self, Matrix.det_fin_two]
    simp; ring
  rw [hnorm_val, hx_eq, map_add, map_mul, hconj_rat, hconj_rat, hconj_sqD]
  have h1 : ((a : K) + (b : K) * sqD) * ((a : K) + (b : K) * -sqD) =
      (a : K) ^ 2 - (b : K) ^ 2 * sqD ^ 2 := by ring
  rw [h1, hsq]; push_cast; ring

private lemma isIntegral_abv_iff {K : Type} [Field K] [NumberField K] {inst : Algebra ℤ K} (x : K) :
    @IsIntegral ℤ K _ _ inst x ↔ ∀ v : FinPlace K, v.abv x ≤ 1 := by
  have : inst = Ring.toIntAlgebra K := Subsingleton.elim _ _
  subst this
  exact FinPlace.isIntegral_iff x

private lemma exists_gamma_for_quad {K : Type} [Field K] [NumberField K]
    [DecidableEq (FinPlace K)]
    (conj : K →ₐ[ℚ] K) (hnorm_formula : ∀ x : K, (Algebra.norm ℚ x : K) = x * conj x)
    (M : ℕ) (hM_pos : 0 < M)
    (SList : List ℕ)
    (F : List (ℕ × ℕ)) (hF : ∀ pr ∈ F, pr.1.Prime ∧ Odd pr.2 ∧ pr.1 ∣ M)
    (α₀ : K) (hα₀_ne : α₀ ≠ 0)
    (S_zero : Finset (FinPlace K))
    (hmem_Sz : ∀ v : FinPlace K, v ∈ S_zero ↔ v.abv α₀ < 1 ∧ v.resPrime.val ∉ SList ∧ ¬ v.resPrime.val ∣ M)
    (B_avoid : ℕ) :
    let α₀U : Kˣ := Units.mk0 α₀ hα₀_ne
    let ordK : FinPlace K → Kˣ → ℤ := fun v x => v.ord ((Place.fin v).algebraUnits x)
    let d₁ : ℕ := ∏ v ∈ S_zero, v.asIdeal.absNorm ^ (ordK v α₀U).toNat
    ∃ (v₀_pl : FinPlace K) (γ : Kˣ) (c : ℕ),
      B_avoid < v₀_pl.resPrime.val ∧
      d₁ < v₀_pl.resPrime.val ∧
      v₀_pl ∉ S_zero ∧ ¬ v₀_pl.resPrime.val ∣ M ∧
      (∀ v : FinPlace K, v.abv (γ : K) =
        if v = v₀_pl then v₀_pl.step ^ (-1 : ℤ) else if v ∈ S_zero then v.abv α₀ else 1) ∧
      IsIntegral ℤ (γ : K) ∧
      IsIntegral ℤ (((γ : K) - (c : K)) / (M : K)) ∧
      Algebra.norm ℚ (γ : K) = (d₁ : ℚ) * (v₀_pl.resPrime.val : ℚ) ∧
      (∀ pr ∈ F, ∃ r : ZMod pr.1, r ^ pr.2 = (v₀_pl.resPrime.val : ZMod pr.1)) := by
  classical
  let α₀U : Kˣ := Units.mk0 α₀ hα₀_ne
  let ordK : FinPlace K → Kˣ → ℤ := fun v x => v.ord ((Place.fin v).algebraUnits x)
  have hordK_abv : ∀ (v : FinPlace K) (x : Kˣ), v.abv (x : K) = v.step ^ (-ordK v x) := fun v x => by
    have h := (v.ord_eq_iff ((Place.fin v).algebraUnits x) (ordK v x)).mp rfl
    simpa [Place.coe_algebraUnits, Place.norm_algebraMap, Place.abv_fin] using h
  let d₁ : ℕ := ∏ v ∈ S_zero, v.asIdeal.absNorm ^ (ordK v α₀U).toNat
  have hd₁_pos : 0 < d₁ := by
    apply Finset.prod_pos; intro v _
    exact pow_pos (Ideal.absNorm_pos_of_nonZeroDivisors ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩) _
  have hd₁_cop_M : Nat.Coprime d₁ M := by
    apply Nat.Coprime.prod_left; intro v hv
    apply Nat.Coprime.pow_left; rw [v.absNorm_eq]; apply Nat.Coprime.pow_left
    exact v.resPrime.property.coprime_iff_not_dvd.mpr ((hmem_Sz v).mp hv).2.2
  let S_M : Finset (FinPlace K) := (finite_finPlace_dvd (K := K) M hM_pos).toFinset
  have hmem_SM : ∀ v : FinPlace K, v ∈ S_M ↔ v.resPrime.val ∣ M := fun v => by
    simp [S_M, norm_abv_nat_lt_one_iff v M hM_pos]
  let L_exp : ℕ := (F.map Prod.snd).prod
  have hL_odd : Odd L_exp := by
    have h1 : ∀ l ∈ F.map Prod.snd, Odd l := by
      intro l hl; obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hl; exact (hF pr hpr).2.1
    dsimp only [L_exp]
    generalize F.map Prod.snd = ls at h1 ⊢
    induction ls with
    | nil => exact odd_one
    | cons a tl ih =>
      rw [List.prod_cons]
      exact (h1 a List.mem_cons_self).mul (ih (fun l hl => h1 l (List.mem_cons_of_mem a hl)))
  let c : ℕ := d₁ ^ ((L_exp + 1) / 2)
  have hc_pos : 0 < c := pow_pos hd₁_pos _
  have hc_cop_M : Nat.Coprime c M := hd₁_cop_M.pow_left _
  have hc_sq : c ^ 2 = d₁ * d₁ ^ L_exp := by
    dsimp [c]; rw [← pow_mul, ← pow_succ']; congr 1; obtain ⟨k, hk⟩ := hL_odd; omega
  have hdisj_MSz : Disjoint S_M S_zero := by
    rw [Finset.disjoint_left]; intro v hvM hvz
    exact ((hmem_Sz v).mp hvz).2.2 ((hmem_SM v).mp hvM)
  have hc_abv_SM : ∀ v ∈ S_M, v.abv (c : K) = 1 := fun v hvM =>
    abv_nat_eq_one_of_not_dvd v hc_pos fun hd => by
      have h1 : v.resPrime.val ∣ Nat.gcd c M := Nat.dvd_gcd hd ((hmem_SM v).mp hvM)
      rw [hc_cop_M] at h1; exact v.resPrime.property.not_dvd_one h1
  let g_val : ∀ w : Place K, w.Completionˣ := fun w =>
    match w with
    | .fin v =>
      if hvM : v ∈ S_M then
        have hc_ne : algebraMap K (Place.fin v).Completion (c : K) ≠ 0 := by
          intro h0
          have h1 := hc_abv_SM v hvM
          have heq : ‖algebraMap K (Place.fin v).Completion (c : K)‖ = v.abv (c : K) := by
            rw [Place.norm_algebraMap, Place.abv_fin]
          rw [h0, norm_zero] at heq; linarith
        (Units.mk0 (algebraMap K (Place.fin v).Completion (c : K)) hc_ne)⁻¹
      else if hvz : v ∈ S_zero then
        have hα_ne : algebraMap K (Place.fin v).Completion α₀ ≠ 0 :=
          (map_ne_zero_iff (algebraMap K (Place.fin v).Completion) (RingHom.injective _)).mpr hα₀_ne
        (Units.mk0 (algebraMap K (Place.fin v).Completion α₀) hα_ne)⁻¹
      else 1
    | .inf _ => 1
  let g : Idele K := ∏ v ∈ (S_M ∪ S_zero), Idele.single (.fin v) (g_val (.fin v))
  have hg_apply : ∀ w : Place K, g w = g_val w := fun w => by
    rw [Idele.prod_apply]
    cases w with
    | inf v =>
      simp only [g_val]; apply Finset.prod_eq_one; intro x _; exact Idele.single_ne (by simp) _
    | fin v =>
      by_cases hv : v ∈ S_M ∪ S_zero
      · rw [Finset.prod_eq_single_of_mem v hv (fun x _ hx => Idele.single_ne (by simp [hx.symm]) _),
          Idele.single_same]
      · have hvM : v ∉ S_M := fun h => hv (Finset.mem_union_left _ h)
        have hvz : v ∉ S_zero := fun h => hv (Finset.mem_union_right _ h)
        simp only [g_val, hvM, hvz, ↓reduceDIte]
        apply Finset.prod_eq_one; intro x hx
        exact Idele.single_ne (by intro heq; exact hv ((Place.fin.inj heq) ▸ hx)) _
  let U : Subgroup (Idele K) := rayBoxK M hM_pos ⊔ Idele.diag.range
  have hU_open : IsOpen (U : Set (Idele K)) :=
    Subgroup.isOpen_mono le_sup_left (isOpen_rayBoxK M hM_pos)
  have hfreq := PrimeResidueSupply.frequently_varpi_mem_coset U hU_open le_sup_right g
  have ht : Tendsto (fun v : FinPlace K => v.resPrime.val) cofinite cofinite :=
    fun _ hs => Set.Finite.preimage' hs fun p _ => FinPlace.finite_resPrime K p
  rw [Nat.cofinite_eq_atTop] at ht
  have hnot_fin : ∀ᶠ v : FinPlace K in cofinite, v ∉ S_M ∪ S_zero :=
    Filter.eventually_cofinite.mpr (by
      have hset : {x : FinPlace K | ¬ x ∉ S_M ∪ S_zero} = ((S_M ∪ S_zero : Finset (FinPlace K)) : Set (FinPlace K)) := by
        ext x; exact not_not
      rw [hset]; exact (S_M ∪ S_zero).finite_toSet)
  obtain ⟨v₀_pl, ⟨hdeg, hmemU⟩, hgt, hv0_not⟩ :=
    (hfreq.and_eventually ((ht.eventually (eventually_gt_atTop (max B_avoid d₁))).and hnot_fin)).exists
  rw [Subgroup.mem_sup] at hmemU
  obtain ⟨u_id, hu_id, _, ⟨γ, rfl⟩, heq_id⟩ := hmemU
  have hplace : ∀ w : Place K, u_id w * Idele.diag γ w = (g w)⁻¹ * (varpi v₀_pl) w := fun w =>
    congrArg (fun x : Idele K => x w) heq_id
  let q : ℕ := v₀_pl.resPrime.val
  have hq_prime : q.Prime := v₀_pl.resPrime.property
  have hγ_abv : ∀ v : FinPlace K, v.abv (γ : K) =
      if v = v₀_pl then v₀_pl.step ^ (-1 : ℤ) else if v ∈ S_zero then v.abv α₀ else 1 := by
    intro v
    have hw := hplace (.fin v)
    have hu_norm : ‖(u_id (.fin v) : (Place.fin v).Completion)‖ = 1 := by
      have hum := hu_id (.fin v)
      change u_id (.fin v) ∈ congrSubgroup v M hM_pos at hum
      unfold congrSubgroup at hum
      split_ifs at hum with hlt
      · exact norm_eq_one_of_sub_one_lt v (hum.trans hlt)
      · exact (Place.mem_subgroup_fin v _).mp hum
    have hdiag_norm : ‖(Idele.diag γ (.fin v) : (Place.fin v).Completion)‖ = v.abv (γ : K) := by
      simp [Idele.diag_apply, Place.abv_fin]
    have hnorm_eq := congrArg (fun x : (Place.fin v).Completionˣ => ‖(x : (Place.fin v).Completion)‖) hw
    simp only [Units.val_mul, norm_mul, hu_norm, one_mul, hdiag_norm] at hnorm_eq
    rw [hnorm_eq, hg_apply]
    by_cases hv0 : v = v₀_pl
    · subst hv0
      have hvM : v ∉ S_M := fun h => hv0_not (Finset.mem_union_left _ h)
      have hvz : v ∉ S_zero := fun h => hv0_not (Finset.mem_union_right _ h)
      simp only [g_val, hvM, hvz, ↓reduceDIte, inv_one, Units.val_one, norm_one, one_mul, ↓reduceIte,
        varpi, Idele.single_same]
      have hord := v.ord_uniformizer
      simpa using (v.ord_eq_iff _ 1).mp hord
    · have hne_p : Place.fin v ≠ Place.fin v₀_pl := fun h => hv0 (Place.fin.inj h)
      simp only [hv0, ↓reduceIte, varpi, Idele.single_ne hne_p, Units.val_one, norm_one, mul_one]
      dsimp only [g_val]
      by_cases hvM : v ∈ S_M
      · have hvz' : v ∉ S_zero := Finset.disjoint_left.mp hdisj_MSz hvM
        rw [dite_eq_left hvM, if_neg hvz', inv_inv, Units.val_mk0, Place.norm_algebraMap, Place.abv_fin]
        exact hc_abv_SM v hvM
      · by_cases hvz : v ∈ S_zero
        · rw [dite_eq_right hvM, dite_eq_left hvz, if_pos hvz, inv_inv, Units.val_mk0,
            Place.norm_algebraMap, Place.abv_fin]
        · rw [dite_eq_right hvM, dite_eq_right hvz, if_neg hvz, inv_one, Units.val_one, norm_one]
  have hγ_int : IsIntegral ℤ (γ : K) := by
    rw [FinPlace.isIntegral_iff]; intro v; rw [hγ_abv v]
    split_ifs with hv0 hvz
    · subst hv0; rw [zpow_neg_one]; exact (inv_le_one₀ (by linarith [v.one_lt_step])).mpr v.one_lt_step.le
    · exact le_of_lt ((hmem_Sz v).mp hvz).1
    · exact le_rfl
  have hγ_sub_c_int : IsIntegral ℤ (((γ : K) - (c : K)) / (M : K)) := by
    rw [FinPlace.isIntegral_iff]; intro v; rw [map_div₀]
    by_cases hvM : v ∈ S_M
    · have hlt : ‖(M : (Place.fin v).Completion)‖ < 1 :=
        (norm_abv_nat_lt_one_iff v M hM_pos).mpr ((hmem_SM v).mp hvM)
      have hv_ne : v ≠ v₀_pl := fun h => hv0_not (h ▸ Finset.mem_union_left _ hvM)
      have hw := hplace (.fin v)
      rw [hg_apply, varpi, Idele.single_ne (by simp [hv_ne]), mul_one] at hw
      dsimp only [g_val] at hw
      rw [dite_eq_left hvM, inv_inv] at hw
      have hγ_eq : (Idele.diag γ (.fin v) : (Place.fin v).Completion) =
          algebraMap K (Place.fin v).Completion (c : K) * ((u_id (.fin v))⁻¹ : (Place.fin v).Completion) := by
        have h1 := congrArg (fun x => (u_id (.fin v))⁻¹ * x) hw
        simp only [inv_mul_cancel_left] at h1
        have h2 := congrArg Units.val h1
        simpa [Units.val_mul, mul_comm] using h2
      have hu_inv : (u_id (.fin v))⁻¹ ∈ congrSubgroup v M hM_pos :=
        (congrSubgroup v M hM_pos).inv_mem (hu_id (.fin v))
      unfold congrSubgroup at hu_inv; rw [dite_eq_left hlt] at hu_inv
      have hsub_norm : v.abv ((γ : K) - (c : K)) < v.abv (M : K) := by
        have h1 : v.abv ((γ : K) - (c : K)) =
            ‖(Idele.diag γ (.fin v) : (Place.fin v).Completion) - algebraMap K (Place.fin v).Completion (c : K)‖ := by
          rw [← Place.abv_fin, ← Place.norm_algebraMap (Place.fin v), map_sub]; rfl
        have h2 : v.abv (M : K) = ‖(M : (Place.fin v).Completion)‖ := by
          rw [← Place.abv_fin, ← Place.norm_algebraMap (Place.fin v), map_natCast]
        rw [h1, h2, hγ_eq]
        have hfac : algebraMap K (Place.fin v).Completion (c : K) *
              (((u_id (.fin v))⁻¹ : (Place.fin v).Completionˣ) : (Place.fin v).Completion) -
              algebraMap K (Place.fin v).Completion (c : K) =
            algebraMap K (Place.fin v).Completion (c : K) *
              ((((u_id (.fin v))⁻¹ : (Place.fin v).Completionˣ) : (Place.fin v).Completion) - 1) := by ring
        rw [← Units.val_inv_eq_inv_val, hfac, norm_mul]
        have hc1 : ‖algebraMap K (Place.fin v).Completion (c : K)‖ = 1 := by
          rw [Place.norm_algebraMap, Place.abv_fin]; exact hc_abv_SM v hvM
        rw [hc1, one_mul]; exact hu_inv
      have hM_abv_pos : 0 < v.abv (M : K) := by
        rw [← (by simpa [Place.abv_fin] using (Place.norm_algebraMap (Place.fin v) (M : K)) :
          ‖(M : (Place.fin v).Completion)‖ = v.abv (M : K))]
        exact norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hM_pos.ne')
      exact (div_le_one hM_abv_pos).mpr hsub_norm.le
    · rw [abv_nat_eq_one_of_not_dvd v hM_pos (fun h => hvM ((hmem_SM v).mpr h)), div_one]
      exact (FinPlace.isIntegral_iff _).mp (hγ_int.sub (isIntegral_natCast c)) v
  have hγ_pos : 0 < Algebra.norm ℚ (γ : K) := by
    apply norm_pos_of_signs; intro v
    have hw := hplace (.inf v)
    rw [hg_apply, varpi, Idele.single_ne (by simp), mul_one] at hw
    dsimp only [g_val] at hw; rw [inv_one] at hw
    have hu_sign : Place.Infinity.sign v (u_id (.inf v)) = 1 := hu_id (.inf v)
    have hmul := congrArg (Place.Infinity.sign v) hw
    rw [map_mul, hu_sign, one_mul, map_one] at hmul; exact hmul
  have hγ_norm : Algebra.norm ℚ (γ : K) = (d₁ : ℚ) * (q : ℚ) := by
    have hdeg_split : v₀_pl.e = 1 ∧ v₀_pl.f = 1 := mul_eq_one.mp hdeg
    have hq_norm : v₀_pl.asIdeal.absNorm = q := by rw [v₀_pl.absNorm_eq, hdeg_split.2, pow_one]
    let γO : 𝓞 K := ⟨(γ : K), hγ_int⟩
    have hu_ideal : Idele.ideal u_id = 1 := by
      rw [Idele.ideal_eq_one, Idele.mem_level]; intro w _
      cases w with
      | inf _ => simp
      | fin v =>
        rw [Place.mem_subgroup_fin]
        have hum := hu_id (.fin v)
        change u_id (.fin v) ∈ congrSubgroup v M hM_pos at hum
        unfold congrSubgroup at hum; split_ifs at hum with hlt
        · exact norm_eq_one_of_sub_one_lt v (hum.trans hlt)
        · exact (Place.mem_subgroup_fin v _).mp hum
    have hg_ideal : (((Idele.ideal g)⁻¹ : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
        ∏ v ∈ S_zero, (v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^ (ordK v α₀U).toNat := by
      have hg_prod : Idele.ideal g = ∏ v ∈ (S_M ∪ S_zero), Idele.ideal (Idele.single (.fin v) (g_val (.fin v))) := by
        dsimp [g]; rw [map_prod]
      have hSM_one : ∀ v ∈ S_M, Idele.ideal (Idele.single (.fin v) (g_val (.fin v))) = 1 := by
        intro v hvM
        rw [Idele.ideal_single]
        have hord0 : v.ord (g_val (.fin v)) = 0 := by
          rw [v.ord_eq_iff]; simp only [neg_zero, zpow_zero]
          dsimp only [g_val]; rw [dite_eq_left hvM, Units.val_inv_eq_inv_val, norm_inv, Units.val_mk0]
          have hc1 : ‖algebraMap K (Place.fin v).Completion (c : K)‖ = 1 := by
            rw [Place.norm_algebraMap, Place.abv_fin]; exact hc_abv_SM v hvM
          rw [hc1, inv_one]
        rw [hord0, zpow_zero]
      have hSz_eq : ∀ v ∈ S_zero,
          (((Idele.ideal (Idele.single (.fin v) (g_val (.fin v))))⁻¹ :
            (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
            FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
          (v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^ (ordK v α₀U).toNat := by
        intro v hvz
        have hvM : v ∉ S_M := Finset.disjoint_right.mp hdisj_MSz hvz
        rw [Idele.ideal_single]
        have hord_pos : 0 < ordK v α₀U := by
          have hlt : v.abv α₀ < 1 := ((hmem_Sz v).mp hvz).1
          rw [show v.abv α₀ = v.step ^ (-ordK v α₀U) from hordK_abv v α₀U] at hlt
          by_contra hle; push Not at hle
          have : (1 : ℝ) ≤ v.step ^ (-ordK v α₀U) := one_le_zpow₀ v.one_lt_step.le (by omega)
          linarith
        have hord_inv : v.ord (g_val (.fin v)) = -(ordK v α₀U) := by
          rw [v.ord_eq_iff]
          dsimp only [g_val]; rw [dite_eq_right hvM, dite_eq_left hvz, Units.val_inv_eq_inv_val, norm_inv, Units.val_mk0, neg_neg]
          have h1 : ‖algebraMap K (Place.fin v).Completion α₀‖ = v.step ^ (-ordK v α₀U) := by
            rw [Place.norm_algebraMap, Place.abv_fin]; exact hordK_abv v α₀U
          rw [h1, ← zpow_neg, neg_neg]
        rw [hord_inv, ← zpow_neg, neg_neg]
        have hnat : ((ordK v α₀U).toNat : ℤ) = ordK v α₀U := Int.toNat_of_nonneg (le_of_lt hord_pos)
        rw [← hnat, zpow_natCast, Units.val_pow_eq_pow_val]; rfl
      rw [hg_prod, Finset.prod_union hdisj_MSz, Finset.prod_eq_one hSM_one, one_mul,
        ← Finset.prod_inv_distrib]
      change (Units.coeHom (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)) _ = _
      rw [map_prod]
      exact Finset.prod_congr rfl hSz_eq
    have hspan : Ideal.span ({γO} : Set (𝓞 K)) =
        (∏ v ∈ S_zero, v.asIdeal ^ (ordK v α₀U).toNat) * v₀_pl.asIdeal := by
      have hid := congrArg Idele.ideal heq_id
      rw [map_mul, map_mul, map_inv, hu_ideal, one_mul, Idele.ideal_diag, varpi,
        Idele.ideal_single, v₀_pl.ord_uniformizer, zpow_one] at hid
      have hval := congrArg Units.val hid
      have hcoe : (Ideal.span ({γO} : Set (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
          (((∏ v ∈ S_zero, v.asIdeal ^ (ordK v α₀U).toNat) * v₀_pl.asIdeal : Ideal (𝓞 K)) :
            FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
        rw [FractionalIdeal.coeIdeal_span_singleton]
        change (toPrincipalIdeal (𝓞 K) K γ : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = _
        rw [hval, Units.val_mul, hg_ideal, FractionalIdeal.coeIdeal_mul]
        congr 1
        have hfp : ∀ t : Finset (FinPlace K),
            ((∏ v ∈ t, v.asIdeal ^ (ordK v α₀U).toNat : Ideal (𝓞 K)) :
              FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
            ∏ v ∈ t, (v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^ (ordK v α₀U).toNat := by
          intro t; induction t using Finset.induction_on with
          | empty => simp [Ideal.one_eq_top, FractionalIdeal.coeIdeal_top]
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha, FractionalIdeal.coeIdeal_mul,
              FractionalIdeal.coeIdeal_pow, ih]
        exact (hfp S_zero).symm
      exact FractionalIdeal.coeIdeal_injective hcoe
    have h1 : Int.natAbs (Algebra.norm ℤ γO) = Ideal.absNorm (Ideal.span ({γO} : Set (𝓞 K))) :=
      (Ideal.absNorm_span_singleton γO).symm
    rw [hspan, map_mul, map_prod, hq_norm] at h1
    have hprod_norm : ∏ v ∈ S_zero, Ideal.absNorm (v.asIdeal ^ (ordK v α₀U).toNat) = d₁ :=
      Finset.prod_congr rfl fun v _ => by rw [map_pow]
    rw [hprod_norm] at h1
    have h2 : Algebra.norm ℚ (γ : K) = (Algebra.norm ℤ γO : ℚ) := (Algebra.coe_norm_int γO).symm
    rw [h2] at hγ_pos ⊢
    have hposZ : (0 : ℤ) < Algebra.norm ℤ γO := by exact_mod_cast hγ_pos
    have hcastZ : Algebra.norm ℤ γO = (Int.natAbs (Algebra.norm ℤ γO) : ℤ) :=
      (Int.natAbs_of_nonneg hposZ.le).symm
    rw [hcastZ, h1]; push_cast; rfl
  have hq_kummer : ∀ pr ∈ F, ∃ r : ZMod pr.1, r ^ pr.2 = (q : ZMod pr.1) := by
    intro pr hpr
    have hb_pr : pr.1.Prime := (hF pr hpr).1
    have hb_dvd_M : pr.1 ∣ M := (hF pr hpr).2.2
    have hγc_mod : (d₁ : ZMod pr.1) * (q : ZMod pr.1) = (c : ZMod pr.1) ^ 2 := by
      obtain ⟨kM, hkM⟩ := hb_dvd_M
      let z : K := (kM : K) * (((γ : K) - (c : K)) / (M : K))
      have hz_int : IsIntegral ℤ z := (isIntegral_natCast kM).mul hγ_sub_c_int
      have hcz_int : IsIntegral ℤ (conj z) := hz_int.map conj
      have hdiff : (γ : K) - (c : K) = (pr.1 : K) * z := by
        dsimp [z]
        have hM0 : (M : K) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
        have hkM' : (M : K) = (pr.1 : K) * (kM : K) := by exact_mod_cast hkM
        field_simp [hM0]; rw [hkM']; ring
      have hdiff_conj : conj (γ : K) - (c : K) = (pr.1 : K) * conj z := by
        have h := congrArg conj hdiff
        rw [map_sub, map_mul, map_natCast, map_natCast] at h
        exact h
      let rQ : ℚ := ((d₁ : ℚ) * (q : ℚ) - (c : ℚ) ^ 2) / (pr.1 : ℚ)
      have hrQ_intK : IsIntegral ℤ (rQ : K) := by
        have heqK : (rQ : K) = (c : K) * (z + conj z) + (pr.1 : K) * (z * conj z) := by
          have hb0 : (pr.1 : K) ≠ 0 := Nat.cast_ne_zero.mpr hb_pr.ne_zero
          have hγconj : (γ : K) * conj (γ : K) = (d₁ : K) * (q : K) := by
            rw [← hnorm_formula (γ : K), hγ_norm]; push_cast; rfl
          have hγ_eq : (γ : K) = (c : K) + (pr.1 : K) * z := by linear_combination hdiff
          have hγc_eq : conj (γ : K) = (c : K) + (pr.1 : K) * conj z := by linear_combination hdiff_conj
          have h1 : (d₁ : K) * (q : K) - (c : K) ^ 2 =
              (pr.1 : K) * ((c : K) * (z + conj z) + (pr.1 : K) * (z * conj z)) := by
            rw [← hγconj, hγc_eq, hγ_eq]; ring
          dsimp [rQ]; push_cast; rw [div_eq_iff hb0]; linear_combination h1
        rw [heqK]
        exact ((isIntegral_natCast c).mul (hz_int.add hcz_int)).add
          ((isIntegral_natCast pr.1).mul (hz_int.mul hcz_int))
      have hrQ_den : rQ.den = 1 := by
        have hmem := mem_adjoin_of_abv_le_one (S' := ∅) (fun _ h => absurd h (Set.notMem_empty _)) rQ
          (fun w _ => (FinPlace.isIntegral_iff _).mp hrQ_intK w)
        rw [mem_adjoin_iff_den_primes (fun _ h => absurd h (Set.notMem_empty _))] at hmem
        by_contra hne1
        obtain ⟨p0, hp0, hp0d⟩ := Nat.exists_prime_and_dvd hne1
        exact hmem p0 hp0 hp0d
      have hZ : (d₁ : ℤ) * (q : ℤ) - (c : ℤ) ^ 2 = (pr.1 : ℤ) * rQ.num := by
        apply Int.cast_injective (α := ℚ); push_cast
        have hb0 : (pr.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pr.ne_zero
        have hm' : (rQ.num : ℚ) = rQ := by rw [← Rat.mul_den_eq_num rQ, hrQ_den]; simp
        rw [hm']; dsimp [rQ]; field_simp [hb0]
      have hmod := congrArg (Int.cast (R := ZMod pr.1)) hZ
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
        ZMod.natCast_self, zero_mul] at hmod
      exact sub_eq_zero.mp hmod
    have hd1_cop_b : Nat.Coprime d₁ pr.1 := Nat.Coprime.coprime_dvd_right hb_dvd_M hd₁_cop_M
    have hd1_unit : IsUnit (d₁ : ZMod pr.1) := (ZMod.isUnit_iff_coprime d₁ pr.1).mpr hd1_cop_b
    obtain ⟨kL, hkL⟩ := (List.dvd_prod (List.mem_map.mpr ⟨pr, hpr, rfl⟩) : pr.2 ∣ L_exp)
    refine ⟨(d₁ : ZMod pr.1) ^ kL, ?_⟩
    rw [← pow_mul, mul_comm, ← hkL]
    have hmul : (d₁ : ZMod pr.1) * (q : ZMod pr.1) = (d₁ : ZMod pr.1) * (d₁ : ZMod pr.1) ^ L_exp := by
      rw [hγc_mod]; have := congrArg (Nat.cast (R := ZMod pr.1)) hc_sq; simpa using this
    exact (hd1_unit.mul_left_cancel hmul).symm
  exact ⟨v₀_pl, γ, c,
    lt_of_le_of_lt (le_max_left _ _) hgt,
    lt_of_le_of_lt (le_max_right _ _) hgt,
    fun h => hv0_not (Finset.mem_union_right _ h),
    fun h => hv0_not (Finset.mem_union_left _ ((hmem_SM v₀_pl).mpr h)),
    hγ_abv, hγ_int, hγ_sub_c_int, hγ_norm, hq_kummer⟩

theorem exists_prime_lift_norm_eq
    (D N' : ℤ) (hD_nsq : ∀ r : ℚ, r ^ 2 ≠ (D : ℚ)) (hN' : N' ≠ 0)
    (M₁ : ℕ) (hM₁ : 0 < M₁)
    (SList : List ℕ) (hSList : ∀ p ∈ SList, p.Prime ∧ Odd p)
    (F : List (ℕ × ℕ)) (hF : ∀ pr ∈ F, pr.1.Prime ∧ Odd pr.2 ∧ pr.1 ∉ SList)
    (v₀ u₀ : ℚ) (hvu : v₀ ^ 2 - (D : ℚ) * u₀ ^ 2 = (N' : ℚ))
    (hden_v : ∀ p : ℕ, p.Prime → p ∣ v₀.den → p ∉ SList →
      ¬ p ∣ (2 * D.natAbs * N'.natAbs * M₁ * (F.map Prod.fst).prod))
    (hden_u : ∀ p : ℕ, p.Prime → p ∣ u₀.den → p ∉ SList →
      ¬ p ∣ (2 * D.natAbs * N'.natAbs * M₁ * (F.map Prod.fst).prod))
    (v_mod u_mod : ℤ)
    (hv_congr : ∀ p : ℕ, p.Prime → p ∣ M₁ → ¬ p ∣ ((v₀ - (v_mod : ℚ)) / (M₁ : ℚ)).den)
    (hu_congr : ∀ p : ℕ, p.Prime → p ∣ M₁ → ¬ p ∣ ((u₀ - (u_mod : ℚ)) / (M₁ : ℚ)).den)
    (N_bound : ℕ) :
    ∃ (q : ℕ) (v u : ℚ),
      q.Prime ∧ Odd q ∧ N_bound < q ∧
      (∀ pr ∈ F, ∃ r : ZMod pr.1, r ^ pr.2 = (q : ZMod pr.1)) ∧
      v ^ 2 - (D : ℚ) * u ^ 2 = (N' : ℚ) ∧
      let L' := Algebra.adjoin ℤ ((fun p : ℕ => (p : ℚ)⁻¹) '' ({q} ∪ (SList.toFinset : Set ℕ)))
      v ∈ L' ∧ u ∈ L' ∧ (v - (v_mod : ℚ)) / (M₁ : ℚ) ∈ L' ∧ (u - (u_mod : ℚ)) / (M₁ : ℚ) ∈ L' := by
  classical
  have hD_ne : D ≠ 0 := fun h0 => hD_nsq 0 (by simp [h0])
  have hD_pos : 0 < D.natAbs := Int.natAbs_pos.mpr hD_ne
  have hN'_pos : 0 < N'.natAbs := Int.natAbs_pos.mpr hN'
  have hF_prod_pos : 0 < (F.map Prod.fst).prod := by
    apply List.prod_pos; intro b hb
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hb; exact (hF pr hpr).1.pos
  let M : ℕ := 2 * D.natAbs * N'.natAbs * M₁ * (F.map Prod.fst).prod
  have hM_pos : 0 < M := by positivity
  let poly : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C (D : ℚ)
  have hirr : Irreducible poly := irreducible_X_sq_sub_C hD_nsq
  have : Fact (Irreducible poly) := ⟨hirr⟩
  let K := AdjoinRoot poly
  let pb := AdjoinRoot.powerBasis (show poly ≠ 0 from hirr.ne_zero)
  have : FiniteDimensional ℚ K := pb.finite
  have : NumberField K := {}
  let sqD : K := AdjoinRoot.root poly
  have hsqD_sq : sqD ^ 2 = (D : K) := by
    have h0 := AdjoinRoot.eval₂_root poly
    simp only [poly, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h0
    exact sub_eq_zero.mp h0
  have hsqD_int : IsIntegral ℤ sqD := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C D, Polynomial.monic_X_pow_sub_C D (by decide), ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hsqD_sq]; simp
  let conj : K →ₐ[ℚ] K := AdjoinRoot.liftAlgHom poly (Algebra.ofId ℚ K) (-sqD) (by
    dsimp only [poly]
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, neg_sq, hsqD_sq]; simp)
  have hconj_sqD : conj sqD = -sqD := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hconj_rat : ∀ r : ℚ, conj (r : K) = (r : K) := fun r => conj.commutes r
  have hnorm_formula : ∀ x : K, (Algebra.norm ℚ x : K) = x * conj x := quad_norm_eq_mul_conj hD_nsq
  have hdeg_poly : poly.natDegree = 2 := by dsimp [poly]; compute_degree!
  have hdim_pb : pb.dim = 2 := by dsimp [pb]; rw [AdjoinRoot.powerBasis_dim, hdeg_poly]
  let α₀ : K := (v₀ : K) + (u₀ : K) * sqD
  have hconj_α₀ : conj α₀ = (v₀ : K) - (u₀ : K) * sqD := by
    dsimp [α₀]; rw [map_add, map_mul, hconj_rat, hconj_rat, hconj_sqD]; ring
  have hα₀_mul_conj : α₀ * conj α₀ = (N' : K) := by
    rw [hconj_α₀]; dsimp [α₀]
    have h1 : ((v₀ : K) + (u₀ : K) * sqD) * ((v₀ : K) - (u₀ : K) * sqD) =
        (v₀ : K) ^ 2 - (u₀ : K) ^ 2 * sqD ^ 2 := by ring
    rw [h1, hsqD_sq]
    have h2 : (v₀ : K) ^ 2 - (u₀ : K) ^ 2 * (D : K) = ((v₀ ^ 2 - (D : ℚ) * u₀ ^ 2 : ℚ) : K) := by
      push_cast; ring
    rw [h2, hvu]; push_cast; rfl
  have hα₀_ne : α₀ ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hα₀_mul_conj
    exact (Int.cast_ne_zero.mpr hN' : (N' : K) ≠ 0) hα₀_mul_conj.symm
  -- Clear denominators of α₀ with c₀ = v₀.den * u₀.den
  let c₀ : ℕ := v₀.den * u₀.den
  have hc₀_pos : 0 < c₀ := Nat.mul_pos v₀.pos u₀.pos
  have hc₀_int : IsIntegral ℤ ((c₀ : K) * α₀) := by
    have hv_int : IsIntegral ℤ ((c₀ : K) * (v₀ : K)) := by
      have h : (c₀ : ℚ) * v₀ = ((v₀.num * (u₀.den : ℤ) : ℤ) : ℚ) := by
        dsimp [c₀]; push_cast
        have h1 : v₀ * (v₀.den : ℚ) = (v₀.num : ℚ) := Rat.mul_den_eq_num v₀
        linear_combination (u₀.den : ℚ) * h1
      rw [show (c₀ : K) * (v₀ : K) = ((v₀.num * (u₀.den : ℤ) : ℤ) : K) by simpa using congrArg (Rat.cast (K := K)) h]
      exact isIntegral_intCast _
    have hu_int : IsIntegral ℤ ((c₀ : K) * (u₀ : K)) := by
      have h : (c₀ : ℚ) * u₀ = ((u₀.num * (v₀.den : ℤ) : ℤ) : ℚ) := by
        dsimp [c₀]; push_cast
        have h1 : u₀ * (u₀.den : ℚ) = (u₀.num : ℚ) := Rat.mul_den_eq_num u₀
        linear_combination (v₀.den : ℚ) * h1
      rw [show (c₀ : K) * (u₀ : K) = ((u₀.num * (v₀.den : ℤ) : ℤ) : K) by simpa using congrArg (Rat.cast (K := K)) h]
      exact isIntegral_intCast _
    rw [show (c₀ : K) * α₀ = (c₀ : K) * (v₀ : K) + ((c₀ : K) * (u₀ : K)) * sqD by dsimp [α₀]; ring]
    exact hv_int.add (hu_int.mul hsqD_int)
  let S_M : Finset (FinPlace K) := (finite_finPlace_dvd (K := K) M hM_pos).toFinset
  have hmem_SM : ∀ v : FinPlace K, v ∈ S_M ↔ v.resPrime.val ∣ M := fun v => by
    simp [S_M, norm_abv_nat_lt_one_iff v M hM_pos]
  have hfin_supp : {v : FinPlace K | v.abv α₀ ≠ 1}.Finite := by
    let N_c : ℕ := c₀ ^ 2 * N'.natAbs
    have hNc_pos : 0 < N_c := Nat.mul_pos (pow_pos hc₀_pos 2) hN'_pos
    refine (finite_finPlace_dvd (K := K) N_c hNc_pos).subset fun v hv => ?_
    change ‖(N_c : (Place.fin v).Completion)‖ < 1
    rw [norm_abv_nat_lt_one_iff v N_c hNc_pos]
    by_contra hndvd
    have hc₀1 : v.abv (c₀ : K) = 1 := abv_nat_eq_one_of_not_dvd v hc₀_pos
      (fun h => hndvd (dvd_trans h (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _)))
    have hN'1 : v.abv (N' : K) = 1 := by
      rw [abv_int_eq_natAbs]
      exact abv_nat_eq_one_of_not_dvd v hN'_pos (fun h => hndvd (dvd_mul_of_dvd_right h _))
    have hα_le : v.abv α₀ ≤ 1 := by
      have h1 := (isIntegral_abv_iff _).mp hc₀_int v; rw [map_mul, hc₀1, one_mul] at h1; exact h1
    have hconj_le : v.abv (conj α₀) ≤ 1 := by
      have hc_int : IsIntegral ℤ ((c₀ : K) * conj α₀) := by
        have h := hc₀_int.map conj
        rw [map_mul, show conj (c₀ : K) = (c₀ : K) from by simpa using hconj_rat (c₀ : ℚ)] at h; exact h
      have h1 := (isIntegral_abv_iff _).mp hc_int v; rw [map_mul, hc₀1, one_mul] at h1; exact h1
    have hprod1 : v.abv α₀ * v.abv (conj α₀) = 1 := by rw [← map_mul, hα₀_mul_conj, hN'1]
    exact hv (by nlinarith [v.abv.nonneg α₀, v.abv.nonneg (conj α₀)])
  let S_zero : Finset (FinPlace K) :=
    (hfin_supp.subset (t := {v : FinPlace K | v.abv α₀ < 1 ∧ v.resPrime.val ∉ SList ∧ ¬ v.resPrime.val ∣ M})
      (fun v hv => ne_of_lt hv.1)).toFinset
  have hmem_Sz : ∀ v : FinPlace K, v ∈ S_zero ↔ v.abv α₀ < 1 ∧ v.resPrime.val ∉ SList ∧ ¬ v.resPrime.val ∣ M :=
    fun v => by simp [S_zero]
  let α₀U : Kˣ := Units.mk0 α₀ hα₀_ne
  let ordK : FinPlace K → Kˣ → ℤ := fun v x => v.ord ((Place.fin v).algebraUnits x)
  have hordK_abv : ∀ (v : FinPlace K) (x : Kˣ), v.abv (x : K) = v.step ^ (-ordK v x) := fun v x => by
    have h := (v.ord_eq_iff ((Place.fin v).algebraUnits x) (ordK v x)).mp rfl
    simpa [Place.coe_algebraUnits, Place.norm_algebraMap, Place.abv_fin] using h
  let d₁ : ℕ := ∏ v ∈ S_zero, v.asIdeal.absNorm ^ (ordK v α₀U).toNat
  have hd₁_pos : 0 < d₁ := by
    apply Finset.prod_pos; intro v _
    exact pow_pos (Ideal.absNorm_pos_of_nonZeroDivisors ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩) _
  have hd₁_cop_M : Nat.Coprime d₁ M := by
    apply Nat.Coprime.prod_left; intro v hv
    apply Nat.Coprime.pow_left; rw [v.absNorm_eq]; apply Nat.Coprime.pow_left
    exact v.resPrime.property.coprime_iff_not_dvd.mpr ((hmem_Sz v).mp hv).2.2
  let B_avoid : ℕ := max (max N_bound 2) (max M (SList.foldr max 0 + v₀.den + u₀.den))
  have hF_M : ∀ pr ∈ F, pr.1.Prime ∧ Odd pr.2 ∧ pr.1 ∣ M := fun pr hpr =>
    ⟨(hF pr hpr).1, (hF pr hpr).2.1,
      dvd_mul_of_dvd_right (List.dvd_prod (List.mem_map.mpr ⟨pr, hpr, rfl⟩)) _⟩
  obtain ⟨v₀_pl, γ, c, hgt, hq_gt_d1, hv0_not_Sz, hv0_not_M,
      hγ_abv, hγ_int, hγ_sub_c_int, hγ_norm, hq_kummer⟩ :=
    exists_gamma_for_quad conj hnorm_formula M hM_pos SList F hF_M α₀ hα₀_ne S_zero hmem_Sz B_avoid
  let q : ℕ := v₀_pl.resPrime.val
  have hq_prime : q.Prime := v₀_pl.resPrime.property
  have hq_gt_N : N_bound < q := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hgt
  have hq_gt_2 : 2 < q := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hgt
  have hq_odd : Odd q := hq_prime.odd_of_ne_two (by omega)
  -- 4. Construct β = α₀ * (conj γ / γ) = v + u * sqD
  let β : K := α₀ * (conj (γ : K) / (γ : K))
  have hγ_ne : (γ : K) ≠ 0 := γ.ne_zero
  have hconj_γ_ne : conj (γ : K) ≠ 0 := fun h0 => by
    have h := hnorm_formula (γ : K); rw [h0, mul_zero, hγ_norm] at h
    push_cast at h
    have hne : (d₁ : K) * (q : K) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hd₁_pos.ne') (Nat.cast_ne_zero.mpr hq_prime.ne_zero)
    exact hne (by simpa [d₁, q] using h)
  have hconj_β : conj β = conj α₀ * ((γ : K) / conj (γ : K)) := by
    dsimp [β]
    have hid : conj.comp conj = AlgHom.id ℚ K := by
      apply AdjoinRoot.algHom_ext
      change conj (conj sqD) = sqD
      rw [hconj_sqD, map_neg, hconj_sqD, neg_neg]
    have hcc : conj (conj (γ : K)) = (γ : K) := AlgHom.congr_fun hid (γ : K)
    rw [map_mul, map_div₀, hcc]
  have hβ_mul_conj : β * conj β = (N' : K) := by
    rw [hconj_β]; dsimp [β]
    have h1 : α₀ * (conj (γ : K) / (γ : K)) * (conj α₀ * ((γ : K) / conj (γ : K))) = α₀ * conj α₀ := by
      field_simp [hγ_ne, hconj_γ_ne]
    rw [h1, hα₀_mul_conj]
  let v : ℚ := pb.basis.repr β ⟨0, by omega⟩
  let u : ℚ := pb.basis.repr β ⟨1, by omega⟩
  have hβ_eq : β = (v : K) + (u : K) * sqD := by
    have hrepr := (pb.basis.sum_repr β).symm
    have hsum : ∑ i : Fin pb.dim, pb.basis.repr β i • pb.basis i = (v : K) + (u : K) * sqD := by
      have h2 : ∑ i : Fin 2, pb.basis.repr β (Fin.cast hdim_pb.symm i) • pb.basis (Fin.cast hdim_pb.symm i) =
          ∑ i : Fin pb.dim, pb.basis.repr β i • pb.basis i :=
        Fintype.sum_equiv (finCongr hdim_pb.symm) _ _ (fun _ => rfl)
      rw [← h2, Fin.sum_univ_two]
      simp only [Fin.cast, Fin.val_zero, Fin.val_one, PowerBasis.coe_basis,
        pow_zero, pow_one, Algebra.smul_def, mul_one]
      rfl
    rw [hrepr]; exact hsum
  have hvu_new : v ^ 2 - (D : ℚ) * u ^ 2 = (N' : ℚ) := by
    apply Rat.cast_injective (α := K)
    have h1 : β * conj β = ((v ^ 2 - (D : ℚ) * u ^ 2 : ℚ) : K) := by
      rw [hβ_eq, map_add, map_mul, hconj_rat, hconj_rat, hconj_sqD]
      have h2 : ((v : K) + (u : K) * sqD) * ((v : K) + (u : K) * -sqD) =
          (v : K) ^ 2 - (u : K) ^ 2 * sqD ^ 2 := by ring
      rw [h2, hsqD_sq]; push_cast; ring
    rw [← h1, hβ_mul_conj]; push_cast; rfl
  -- 5. Show w.abv β ≤ 1 for all w.resPrime ∉ S'
  let S' : Set ℕ := {q} ∪ (SList.toFinset : Set ℕ)
  have hS'_pr : ∀ p ∈ S', p.Prime := fun p hp => by
    rcases hp with rfl | hpS
    · exact hq_prime
    · exact (hSList p (List.mem_toFinset.mp hpS)).1
  have hβ_abv_le : ∀ w : FinPlace K, w.resPrime.val ∉ S' → w.abv β ≤ 1 := by
    intro w hw_not
    have hw_not_q : w.resPrime.val ≠ q := fun h => hw_not (Or.inl h)
    have hw_not_SL : w.resPrime.val ∉ SList := fun h => hw_not (Or.inr (List.mem_toFinset.mpr h))
    have hw_ne_v0 : w ≠ v₀_pl := fun h => hw_not_q (h ▸ rfl)
    have hconj_γ_le : w.abv (conj (γ : K)) ≤ 1 := (isIntegral_abv_iff _).mp (hγ_int.map conj) w
    by_cases hw_M : w.resPrime.val ∣ M
    · have hw_not_z : w ∉ S_zero := fun h => ((hmem_Sz w).mp h).2.2 hw_M
      have hγ1 : w.abv (γ : K) = 1 := by rw [hγ_abv w, if_neg hw_ne_v0, if_neg hw_not_z]
      have hα_le : w.abv α₀ ≤ 1 := by
        have hv_le := abv_rat_le_one_of_not_dvd_den w v₀ (fun hd => hden_v _ w.resPrime.property hd hw_not_SL hw_M)
        have hu_le := abv_rat_le_one_of_not_dvd_den w u₀ (fun hd => hden_u _ w.resPrime.property hd hw_not_SL hw_M)
        have hsq_le : w.abv sqD ≤ 1 := (isIntegral_abv_iff _).mp hsqD_int w
        exact (abv_add_le_max w (v₀ : K) ((u₀ : K) * sqD)).trans
          (max_le hv_le (by rw [map_mul]; exact mul_le_one₀ hu_le (w.abv.nonneg _) hsq_le))
      dsimp [β]; rw [map_mul, map_div₀, hγ1, div_one]
      exact mul_le_one₀ hα_le (w.abv.nonneg _) hconj_γ_le
    · by_cases hα_lt : w.abv α₀ < 1
      · have hw_z : w ∈ S_zero := (hmem_Sz w).mpr ⟨hα_lt, hw_not_SL, hw_M⟩
        have hγ_eq : w.abv (γ : K) = w.abv α₀ := by rw [hγ_abv w, if_neg hw_ne_v0, if_pos hw_z]
        have hα_pos : 0 < w.abv α₀ := by
          rw [← (by simp [Place.abv_fin] : ‖algebraMap K (Place.fin w).Completion α₀‖ = w.abv α₀)]
          exact norm_pos_iff.mpr ((map_ne_zero_iff _ (RingHom.injective _)).mpr hα₀_ne)
        dsimp [β]; rw [map_mul, map_div₀, hγ_eq, mul_div_left_comm, div_self (ne_of_gt hα_pos), mul_one]
        exact hconj_γ_le
      · push Not at hα_lt
        have hw_not_z : w ∉ S_zero := fun h => not_lt_of_ge hα_lt ((hmem_Sz w).mp h).1
        have hγ1 : w.abv (γ : K) = 1 := by rw [hγ_abv w, if_neg hw_ne_v0, if_neg hw_not_z]
        by_cases hα_eq1 : w.abv α₀ = 1
        · dsimp [β]; rw [map_mul, map_div₀, hα_eq1, hγ1, div_one, one_mul]; exact hconj_γ_le
        · have hα_gt1 : 1 < w.abv α₀ := lt_of_le_of_ne hα_lt (Ne.symm hα_eq1)
          have hq_abv1 : w.abv (q : K) = 1 := abv_nat_eq_one_of_not_dvd w hq_prime.pos
            (fun h => hw_not_q ((Nat.prime_dvd_prime_iff_eq w.resPrime.property hq_prime).mp h))
          have hconj_γ_d1 : w.abv (conj (γ : K)) = w.abv (d₁ : K) := by
            have h1 : (γ : K) * conj (γ : K) = (d₁ : K) * (q : K) := by
              rw [← hnorm_formula (γ : K), hγ_norm]; dsimp only [d₁, q]; push_cast; rfl
            have h2 := congrArg w.abv h1
            rw [map_mul, map_mul, hγ1, one_mul, hq_abv1, mul_one] at h2; exact h2
          let p := w.resPrime.val
          have hp : p.Prime := w.resPrime.property
          have hN'_ndvd : ¬ p ∣ N'.natAbs := fun h =>
            hw_M (dvd_trans h (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _) _))
          let αO : 𝓞 K := ⟨(c₀ : K) * α₀, hc₀_int⟩
          let cO : 𝓞 K := (c₀ : 𝓞 K)
          have hαO_ne : αO ≠ 0 := fun h0 => hα₀_ne
            ((mul_eq_zero.mp (congrArg Subtype.val h0)).resolve_left (Nat.cast_ne_zero.mpr hc₀_pos.ne'))
          have hcO_ne : cO ≠ 0 := Nat.cast_ne_zero.mpr hc₀_pos.ne'
          have hA_norm : (Ideal.span ({αO} : Set (𝓞 K))).absNorm = c₀ ^ 2 * N'.natAbs := by
            rw [Ideal.absNorm_span_singleton]
            have h1 : (Algebra.norm ℤ αO : ℚ) = Algebra.norm ℚ ((c₀ : K) * α₀) := Algebra.coe_norm_int αO
            have h2 : Algebra.norm ℚ ((c₀ : K) * α₀) = (c₀ : ℚ) ^ 2 * (N' : ℚ) := by
              apply Rat.cast_injective (α := K)
              rw [hnorm_formula ((c₀ : K) * α₀), map_mul,
                show conj (c₀ : K) = (c₀ : K) from by simpa using hconj_rat (c₀ : ℚ)]
              have : (c₀ : K) * α₀ * ((c₀ : K) * conj α₀) = (c₀ : K) ^ 2 * (α₀ * conj α₀) := by ring
              rw [this, hα₀_mul_conj]; push_cast; rfl
            rw [h2] at h1
            have hZ : Algebra.norm ℤ αO = (c₀ : ℤ) ^ 2 * N' := by exact_mod_cast h1
            rw [hZ, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
          have hB_norm : (Ideal.span ({cO} : Set (𝓞 K))).absNorm = c₀ ^ 2 := by
            rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, pb.finrank, hdim_pb]
          let T_p : Finset (FinPlace K) := (FinPlace.finite_resPrime K p).toFinset
          have hmem_Tp : ∀ v' : FinPlace K, v' ∈ T_p ↔ v'.resPrime.val = p := fun v' => by simp [T_p]
          have hord_neg : ordK w α₀U < 0 := by
            rw [show w.abv α₀ = w.step ^ (-ordK w α₀U) from hordK_abv w α₀U] at hα_gt1
            by_contra hge; push Not at hge
            have : w.step ^ (-ordK w α₀U) ≤ 1 := zpow_le_one_of_nonpos₀ w.one_lt_step.le (by omega)
            linarith
          let I_pos : Ideal (𝓞 K) := ∏ v' ∈ T_p, v'.asIdeal ^ (ordK v' α₀U).toNat
          let I_neg : Ideal (𝓞 K) := ∏ v' ∈ T_p, v'.asIdeal ^ (-ordK v' α₀U).toNat
          have hI_pos_ne : I_pos ≠ ⊥ := Finset.prod_ne_zero_iff.mpr fun v' _ => pow_ne_zero _ v'.ne_bot
          have hI_neg_ne : I_neg ≠ ⊥ := Finset.prod_ne_zero_iff.mpr fun v' _ => pow_ne_zero _ v'.ne_bot
          have hpadic_eq : multiplicity p (Ideal.span ({αO} : Set (𝓞 K)) * I_neg).absNorm =
              multiplicity p (Ideal.span ({cO} : Set (𝓞 K)) * I_pos).absNorm := by
            have hJ1_ne : Ideal.span ({αO} : Set (𝓞 K)) * I_neg ≠ ⊥ :=
              mul_ne_zero (mt Ideal.span_singleton_eq_bot.mp hαO_ne) hI_neg_ne
            have hJ2_ne : Ideal.span ({cO} : Set (𝓞 K)) * I_pos ≠ ⊥ :=
              mul_ne_zero (mt Ideal.span_singleton_eq_bot.mp hcO_ne) hI_pos_ne
            rw [padicValNat_absNorm_eq_sum p hp _ hJ1_ne, padicValNat_absNorm_eq_sum p hp _ hJ2_ne]
            refine Finset.sum_congr rfl fun v' hv' => ?_
            congr 1
            rw [count_normalizedFactors_mul v' (mt Ideal.span_singleton_eq_bot.mp hαO_ne) hI_neg_ne,
                count_normalizedFactors_mul v' (mt Ideal.span_singleton_eq_bot.mp hcO_ne) hI_pos_ne,
                count_normalizedFactors_prod v' T_p _, count_normalizedFactors_prod v' T_p _,
                if_pos hv', if_pos hv']
            have hα_ord := count_normalizedFactors_span v' αO hαO_ne
            have hc_ord := count_normalizedFactors_span v' cO hcO_ne
            have hord_diff : ordK v' (Units.mk0 (αO : K) (by exact_mod_cast hαO_ne)) -
                ordK v' (Units.mk0 (cO : K) (by exact_mod_cast hcO_ne)) = ordK v' α₀U := by
              have hmul : Units.mk0 (αO : K) (by exact_mod_cast hαO_ne) =
                  Units.mk0 (cO : K) (by exact_mod_cast hcO_ne) * α₀U := by ext; rfl
              have h1 := hordK_abv v' (Units.mk0 (αO : K) (by exact_mod_cast hαO_ne))
              have h2 := hordK_abv v' (Units.mk0 (cO : K) (by exact_mod_cast hcO_ne))
              have h3 := hordK_abv v' α₀U
              have hmul_val : ((Units.mk0 (αO : K) (by exact_mod_cast hαO_ne) : Kˣ) : K) =
                  ((Units.mk0 (cO : K) (by exact_mod_cast hcO_ne) : Kˣ) : K) * (α₀U : K) := by
                rw [hmul, Units.val_mul]
              rw [hmul_val, map_mul, h2, h3, ← zpow_add₀ (zero_lt_one.trans v'.one_lt_step).ne'] at h1
              have h4 := (zpow_right_strictMono₀ v'.one_lt_step).injective h1
              omega
            dsimp only [ordK] at hord_diff ⊢
            omega
          have : Fact p.Prime := ⟨hp⟩
          have hA_pos : 0 < (Ideal.span ({αO} : Set (𝓞 K))).absNorm := by rw [hA_norm]; positivity
          have hB_pos : 0 < (Ideal.span ({cO} : Set (𝓞 K))).absNorm := by rw [hB_norm]; positivity
          have hIp_pos : 0 < I_pos.absNorm := Ideal.absNorm_pos_of_nonZeroDivisors ⟨I_pos, mem_nonZeroDivisors_of_ne_zero hI_pos_ne⟩
          have hIn_pos : 0 < I_neg.absNorm := Ideal.absNorm_pos_of_nonZeroDivisors ⟨I_neg, mem_nonZeroDivisors_of_ne_zero hI_neg_ne⟩
          rw [map_mul, map_mul, padicValNat.mul hA_pos.ne' hIn_pos.ne',
              padicValNat.mul hB_pos.ne' hIp_pos.ne', hA_norm, hB_norm,
              padicValNat.mul (pow_ne_zero 2 hc₀_pos.ne') hN'_pos.ne',
              padicValNat.eq_zero_of_not_dvd hN'_ndvd, add_zero] at hpadic_eq
          have hIp_dvd_d1 : I_pos.absNorm ∣ d₁ := by
            dsimp [I_pos, d₁]; rw [map_prod]
            have hsub : T_p.filter (fun v' => 0 < ordK v' α₀U) ⊆ S_zero := by
              intro v' hv'
              obtain ⟨hv'T, hv'pos⟩ := Finset.mem_filter.mp hv'
              have hp_eq : v'.resPrime.val = p := (hmem_Tp v').mp hv'T
              refine (hmem_Sz v').mpr ⟨?_, hp_eq ▸ hw_not_SL, hp_eq ▸ hw_M⟩
              rw [show v'.abv α₀ = v'.step ^ (-ordK v' α₀U) from hordK_abv v' α₀U]
              exact zpow_lt_one_of_neg₀ v'.one_lt_step (by omega)
            have hprod_filt : ∏ v' ∈ T_p, (v'.asIdeal ^ (ordK v' α₀U).toNat).absNorm =
                ∏ v' ∈ T_p.filter (fun v' => 0 < ordK v' α₀U), v'.asIdeal.absNorm ^ (ordK v' α₀U).toNat := by
              rw [← Finset.prod_filter_mul_prod_filter_not T_p (fun v' => 0 < ordK v' α₀U)]
              have h1 : ∏ v' ∈ T_p.filter (fun v' => ¬ 0 < ordK v' α₀U), (v'.asIdeal ^ (ordK v' α₀U).toNat).absNorm = 1 := by
                apply Finset.prod_eq_one; intro v' hv'
                have h0 : (ordK v' α₀U).toNat = 0 := Int.toNat_of_nonpos (not_lt.mp (Finset.mem_filter.mp hv').2)
                simp [h0]
              rw [h1, mul_one]; exact Finset.prod_congr rfl fun v' _ => by rw [map_pow]
            rw [hprod_filt]; exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
          have hpow_dvd_In : p ^ (-ordK w α₀U).toNat ∣ I_neg.absNorm := by
            dsimp [I_neg]; rw [map_prod]
            have hd1 : (w.asIdeal ^ (-ordK w α₀U).toNat).absNorm ∣ ∏ v' ∈ T_p, (v'.asIdeal ^ (-ordK v' α₀U).toNat).absNorm :=
              Finset.dvd_prod_of_mem _ ((hmem_Tp w).mpr rfl)
            rw [map_pow, w.absNorm_eq] at hd1
            have hd2 : p ^ (-ordK w α₀U).toNat ∣ (p ^ w.f) ^ (-ordK w α₀U).toNat := by
              rw [← pow_mul]; exact pow_dvd_pow p (Nat.le_mul_of_pos_left _ w.f_pos)
            exact dvd_trans hd2 hd1
          have hpow_dvd_d1 : p ^ (-ordK w α₀U).toNat ∣ d₁ := by
            have hle1 : (-ordK w α₀U).toNat ≤ multiplicity p I_neg.absNorm :=
              (padicValNat_dvd_iff_le hIn_pos.ne').mp hpow_dvd_In
            have hle2 : multiplicity p I_pos.absNorm ≤ multiplicity p d₁ :=
              (padicValNat_dvd_iff_le hd₁_pos.ne').mp (dvd_trans (pow_multiplicity_dvd p I_pos.absNorm) hIp_dvd_d1)
            exact (padicValNat_dvd_iff_le hd₁_pos.ne').mpr (by omega)
          obtain ⟨kd, hkd⟩ := hpow_dvd_d1
          let pU : Kˣ := Units.mk0 (p : K) (Nat.cast_ne_zero.mpr hp.ne_zero)
          have hp_abv_le : w.abv (p : K) ≤ w.step ^ (-1 : ℤ) := by
            have hlt : w.abv (p : K) < 1 := by
              rw [← (by simpa [Place.abv_fin] using (Place.norm_algebraMap (Place.fin w) (p : K)) :
                ‖(p : (Place.fin w).Completion)‖ = w.abv (p : K)), norm_abv_nat_lt_one_iff w p hp.pos]
            rw [show w.abv (p : K) = w.step ^ (-ordK w pU) from hordK_abv w pU] at hlt ⊢
            have hord_pos : 1 ≤ ordK w pU := by
              by_contra hle; push Not at hle
              have : 1 ≤ w.step ^ (-ordK w pU) := one_le_zpow₀ w.one_lt_step.le (by omega)
              linarith
            exact zpow_le_zpow_right₀ w.one_lt_step.le (by omega)
          have hd1_abv_le : w.abv (d₁ : K) ≤ w.step ^ (ordK w α₀U) := by
            rw [hkd, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow]
            have hkd_le : w.abv (kd : K) ≤ 1 := abv_nat_le_one w kd
            calc w.abv (p : K) ^ (-ordK w α₀U).toNat * w.abv (kd : K)
                ≤ w.abv (p : K) ^ (-ordK w α₀U).toNat * 1 := mul_le_mul_of_nonneg_left hkd_le (pow_nonneg (w.abv.nonneg _) _)
              _ = w.abv (p : K) ^ (-ordK w α₀U).toNat := mul_one _
              _ ≤ (w.step ^ (-1 : ℤ)) ^ (-ordK w α₀U).toNat := pow_le_pow_left₀ (w.abv.nonneg _) hp_abv_le _
              _ = w.step ^ (ordK w α₀U) := by
                rw [← zpow_natCast, ← zpow_mul]; congr 1
                have hnat : ((-ordK w α₀U).toNat : ℤ) = -ordK w α₀U := Int.toNat_of_nonneg (by omega)
                omega
          dsimp [β]; rw [map_mul, map_div₀, hγ1, div_one, hconj_γ_d1]
          calc w.abv α₀ * w.abv (d₁ : K)
              ≤ w.step ^ (-ordK w α₀U) * w.step ^ (ordK w α₀U) := by
                rw [show w.abv α₀ = w.step ^ (-ordK w α₀U) from hordK_abv w α₀U]
                exact mul_le_mul_of_nonneg_left hd1_abv_le (zpow_nonneg (by linarith [w.one_lt_step]) _)
            _ = 1 := by rw [← zpow_add₀ (zero_lt_one.trans w.one_lt_step).ne', neg_add_cancel, zpow_zero]
  -- 6. Show w.abv (conj β) ≤ 1 for all w.resPrime ∉ S'
  have hconj_β_abv_le : ∀ w : FinPlace K, w.resPrime.val ∉ S' → w.abv (conj β) ≤ 1 := by
    let dS : ℕ := q * ∏ p ∈ c₀.primeFactors.filter (fun p => p ∈ SList), p ^ (multiplicity p c₀)
    have hdS_S' : ∀ p : ℕ, p.Prime → p ∣ dS → p ∈ S' := by
      intro p hp hpd
      rcases hp.dvd_mul.mp hpd with hq' | hprod
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hq')
      · obtain ⟨r, hr, hpr⟩ := Prime.exists_mem_finset_dvd hp.prime hprod
        have hr_mem := Finset.mem_filter.mp hr
        rw [(Nat.prime_dvd_prime_iff_eq hp (Nat.mem_primeFactors.mp hr_mem.1).1).mp (hp.dvd_of_dvd_pow hpr)]
        exact Or.inr (List.mem_toFinset.mpr hr_mem.2)
    have hdS_pos : 0 < dS := Nat.mul_pos hq_prime.pos
      (Finset.prod_pos fun p hp => pow_pos (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.pos _)
    have hdS_int : IsIntegral ℤ ((dS : K) * β) := by
      rw [isIntegral_abv_iff]; intro w
      by_cases hw : w.resPrime.val ∈ S'
      · rcases hw with hq_eq | hSL
        · have hq_dvd_dS : q ∣ dS := dvd_mul_right q _
          obtain ⟨k, hk⟩ := hq_dvd_dS
          rw [hk, Nat.cast_mul, mul_comm (q : K), mul_assoc, map_mul]
          have hqβ_le : w.abv ((q : K) * β) ≤ 1 := by
            have h1 : (q : K) * β = α₀ * (conj (γ : K)) ^ 2 / (d₁ : K) := by
              have hγc : (γ : K) * conj (γ : K) = (d₁ : K) * (q : K) := by
                rw [← hnorm_formula (γ : K), hγ_norm]; dsimp only [d₁, q]; push_cast; rfl
              have hd10 : (d₁ : K) ≠ 0 := Nat.cast_ne_zero.mpr hd₁_pos.ne'
              dsimp [β]; rw [← mul_div_assoc, ← mul_div_assoc, div_eq_div_iff hγ_ne hd10]
              linear_combination -α₀ * conj (γ : K) * hγc
            rw [h1, map_div₀, map_mul, map_pow,
              abv_nat_eq_one_of_not_dvd w hd₁_pos (by rw [hq_eq]; exact Nat.not_dvd_of_pos_of_lt hd₁_pos hq_gt_d1), div_one]
            have hgt' : SList.foldr max 0 + v₀.den + u₀.den < q :=
              lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hgt
            have hv_le := abv_rat_le_one_of_not_dvd_den w v₀ (by rw [hq_eq]; exact Nat.not_dvd_of_pos_of_lt v₀.pos (by omega))
            have hu_le := abv_rat_le_one_of_not_dvd_den w u₀ (by rw [hq_eq]; exact Nat.not_dvd_of_pos_of_lt u₀.pos (by omega))
            have hα_le : w.abv α₀ ≤ 1 := (abv_add_le_max w (v₀ : K) ((u₀ : K) * sqD)).trans
              (max_le hv_le (by rw [map_mul]; exact mul_le_one₀ hu_le (w.abv.nonneg _) ((isIntegral_abv_iff _).mp hsqD_int w)))
            have hcγ_le : w.abv (conj (γ : K)) ≤ 1 := (isIntegral_abv_iff _).mp (hγ_int.map conj) w
            exact mul_le_one₀ hα_le (pow_nonneg (w.abv.nonneg _) _) (pow_le_one₀ (w.abv.nonneg _) hcγ_le)
          exact mul_le_one₀ (abv_nat_le_one w k) (w.abv.nonneg _) hqβ_le
        · have hSL_mem : w.resPrime.val ∈ SList := List.mem_toFinset.mp hSL
          have hw_ne_v0 : w ≠ v₀_pl := by
            intro heq; subst heq
            have hle_max : ∀ l : List ℕ, ∀ x ∈ l, x ≤ l.foldr max 0 := by
              intro l; induction l with
              | nil => intro x hx; simp at hx
              | cons a tl ih =>
                intro x hx; rcases List.mem_cons.mp hx with rfl | htl
                · exact le_max_left _ _
                · exact le_trans (ih x htl) (le_max_right _ _)
            have h1 := hle_max SList q hSL_mem
            have hgt' : SList.foldr max 0 + v₀.den + u₀.den < q :=
              lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hgt
            omega
          have hγ1 : w.abv (γ : K) = 1 := by
            rw [hγ_abv w, if_neg hw_ne_v0, if_neg (fun h => ((hmem_Sz w).mp h).2.1 hSL_mem)]
          let p := w.resPrime.val
          have hp : p.Prime := w.resPrime.property
          let m_p : ℕ := multiplicity p c₀
          have hmp_dvd_c0 : p ^ m_p ∣ c₀ := pow_multiplicity_dvd p c₀
          have hmp_dvd_dS : p ^ m_p ∣ dS := by
            by_cases hmp0 : m_p = 0
            · simp [hmp0]
            · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun r => r ^ multiplicity r c₀)
                (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, dvd_trans (dvd_pow_self p hmp0) hmp_dvd_c0, hc₀_pos.ne'⟩, hSL_mem⟩)) q
          let c₀' : ℕ := c₀ / p ^ m_p
          have hc0_eq : c₀ = p ^ m_p * c₀' := (Nat.mul_div_cancel' hmp_dvd_c0).symm
          have hc0'_pos : 0 < c₀' := Nat.div_pos (Nat.le_of_dvd hc₀_pos hmp_dvd_c0) (pow_pos hp.pos _)
          have hc0'_ndvd : ¬ p ∣ c₀' := fun hd => by
            have : Fact p.Prime := ⟨hp⟩
            have h2 : m_p + 1 ≤ multiplicity p c₀ :=
              (padicValNat_dvd_iff_le hc₀_pos.ne').mp (by rw [hc0_eq, pow_succ]; exact mul_dvd_mul_left (p ^ m_p) hd)
            dsimp only [m_p] at h2
            omega
          obtain ⟨kd, hkd⟩ := hmp_dvd_dS
          have hdS_α_le : w.abv ((dS : K) * α₀) ≤ 1 := by
            have heq : (dS : K) * α₀ = (kd : K) * (((c₀ : K) * α₀) / (c₀' : K)) := by
              have hc0'0 : (c₀' : K) ≠ 0 := Nat.cast_ne_zero.mpr hc0'_pos.ne'
              rw [hkd, hc0_eq]; push_cast; field_simp [hc0'0]
            rw [heq, map_mul, map_div₀, abv_nat_eq_one_of_not_dvd w hc0'_pos hc0'_ndvd, div_one]
            exact mul_le_one₀ (abv_nat_le_one w kd) (w.abv.nonneg _)
              ((isIntegral_abv_iff _).mp hc₀_int w)
          dsimp [β]; rw [← mul_assoc, map_mul, map_div₀, hγ1, div_one]
          exact mul_le_one₀ hdS_α_le (w.abv.nonneg _) ((isIntegral_abv_iff _).mp (hγ_int.map conj) w)
      · rw [map_mul]
        exact mul_le_one₀ (abv_nat_le_one w dS) (w.abv.nonneg _) (hβ_abv_le w hw)
    have hconj_dS_int : IsIntegral ℤ ((dS : K) * conj β) := by
      have h := hdS_int.map conj
      rw [map_mul, show conj (dS : K) = (dS : K) from by simpa using hconj_rat (dS : ℚ)] at h; exact h
    intro w hw
    have h1 := (isIntegral_abv_iff _).mp hconj_dS_int w
    rw [map_mul, abv_nat_eq_one_of_not_dvd w hdS_pos (fun hd => hw (hdS_S' _ w.resPrime.property hd)), one_mul] at h1
    exact h1
  -- 7. Congruence mod M at w ∈ S_M (w ∉ S')
  have hdiff_SM : ∀ w : FinPlace K, w.resPrime.val ∉ S' → w.resPrime.val ∣ M →
      w.abv ((β - α₀) / (M : K)) ≤ 1 ∧ w.abv ((conj β - conj α₀) / (M : K)) ≤ 1 := by
    intro w hw_not hw_M
    have hw_not_q : w.resPrime.val ≠ q := fun h => hw_not (Or.inl h)
    have hw_not_SL : w.resPrime.val ∉ SList := fun h => hw_not (Or.inr (List.mem_toFinset.mpr h))
    have hγ1 : w.abv (γ : K) = 1 := by
      rw [hγ_abv w, if_neg (fun h => hw_not_q (congrArg (fun x : FinPlace K => x.resPrime.val) h)),
        if_neg (fun h => ((hmem_Sz w).mp h).2.2 hw_M)]
    have hconj_γ1 : w.abv (conj (γ : K)) = 1 := by
      have hd1_1 := abv_nat_eq_one_of_not_dvd w hd₁_pos fun hd => by
        have h1 : w.resPrime.val ∣ Nat.gcd d₁ M := Nat.dvd_gcd hd hw_M
        rw [hd₁_cop_M] at h1; exact w.resPrime.property.not_dvd_one h1
      have hq_1 := abv_nat_eq_one_of_not_dvd w hq_prime.pos
        (fun hd => hw_not_q ((Nat.prime_dvd_prime_iff_eq w.resPrime.property hq_prime).mp hd))
      have h1 : (γ : K) * conj (γ : K) = (d₁ : K) * (q : K) := by
        rw [← hnorm_formula (γ : K), hγ_norm]; dsimp only [d₁, q]; push_cast; rfl
      have h2 := congrArg w.abv h1
      rw [map_mul, map_mul, hγ1, one_mul, hd1_1, hq_1, mul_one] at h2; exact h2
    have hv_le := abv_rat_le_one_of_not_dvd_den w v₀ (fun hd => hden_v _ w.resPrime.property hd hw_not_SL hw_M)
    have hu_le := abv_rat_le_one_of_not_dvd_den w u₀ (fun hd => hden_u _ w.resPrime.property hd hw_not_SL hw_M)
    have hsq_le : w.abv sqD ≤ 1 := (isIntegral_abv_iff _).mp hsqD_int w
    have hα_le : w.abv α₀ ≤ 1 := (abv_add_le_max w (v₀ : K) ((u₀ : K) * sqD)).trans
      (max_le hv_le (by rw [map_mul]; exact mul_le_one₀ hu_le (w.abv.nonneg _) hsq_le))
    have hcα_le : w.abv (conj α₀) ≤ 1 := by
      rw [hconj_α₀]; exact (abv_sub_le_max w (v₀ : K) ((u₀ : K) * sqD)).trans
        (max_le hv_le (by rw [map_mul]; exact mul_le_one₀ hu_le (w.abv.nonneg _) hsq_le))
    have hcg_sub_g : IsIntegral ℤ ((conj (γ : K) - (γ : K)) / (M : K)) := by
      have h1 : (conj (γ : K) - (γ : K)) / (M : K) =
          conj (((γ : K) - (c : K)) / (M : K)) - ((γ : K) - (c : K)) / (M : K) := by
        rw [map_div₀, map_sub, show conj (c : K) = (c : K) from by simpa using hconj_rat (c : ℚ),
          show conj (M : K) = (M : K) from by simpa using hconj_rat (M : ℚ)]; ring
      rw [h1]; exact (hγ_sub_c_int.map conj).sub hγ_sub_c_int
    have hcg_le : w.abv ((conj (γ : K) - (γ : K)) / (M : K)) ≤ 1 := (isIntegral_abv_iff _).mp hcg_sub_g w
    have hM0 : (M : K) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    constructor
    · rw [show (β - α₀) / (M : K) = α₀ * ((conj (γ : K) - (γ : K)) / (M : K)) / (γ : K) by
        dsimp [β]; field_simp [hγ_ne, hM0], map_div₀, map_mul, hγ1, div_one]
      exact mul_le_one₀ hα_le (w.abv.nonneg _) hcg_le
    · rw [show (conj β - conj α₀) / (M : K) = -(conj α₀ * ((conj (γ : K) - (γ : K)) / (M : K)) / conj (γ : K)) by
        rw [hconj_β]; field_simp [hconj_γ_ne, hM0]; ring, map_neg_eq_map, map_div₀, map_mul, hconj_γ1, div_one]
      exact mul_le_one₀ hcα_le (w.abv.nonneg _) hcg_le
  -- 8. Conclude v, u, (v - v_mod)/M₁, (u - u_mod)/M₁ ∈ L'!
  have h2_dvd_M : 2 * M₁ ∣ M := ⟨D.natAbs * N'.natAbs * (F.map Prod.fst).prod, by dsimp [M]; ring⟩
  have h2D_dvd_M : 2 * D.natAbs * M₁ ∣ M := ⟨N'.natAbs * (F.map Prod.fst).prod, by dsimp [M]; ring⟩
  have hvu_diff_abv : ∀ w : FinPlace K, w.resPrime.val ∉ S' → w.resPrime.val ∣ M →
      w.abv (((v - v₀) / (M₁ : ℚ) : ℚ) : K) ≤ 1 ∧ w.abv (((u - u₀) / (M₁ : ℚ) : ℚ) : K) ≤ 1 := by
    intro w hw hwM
    have hd := hdiff_SM w hw hwM
    have hM10 : (M₁ : K) ≠ 0 := Nat.cast_ne_zero.mpr hM₁.ne'
    constructor
    · obtain ⟨k, hk⟩ := h2_dvd_M
      have hk0 : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by intro h0; rw [h0, mul_zero] at hk; omega)
      have heq : (((v - v₀) / (M₁ : ℚ) : ℚ) : K) = (k : K) * ((β - α₀) / (M : K) + (conj β - conj α₀) / (M : K)) := by
        have h1 : (2 : K) * ((v : K) - (v₀ : K)) = (β - α₀) + (conj β - conj α₀) := by
          rw [hβ_eq, hconj_α₀, map_add, map_mul, hconj_rat, hconj_rat, hconj_sqD]; dsimp [α₀]; ring
        have hkK : (M : K) = 2 * (M₁ : K) * (k : K) := by rw [hk]; push_cast; ring
        have hMne : (M : K) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
        push_cast
        rw [← add_div, ← mul_div_assoc, div_eq_div_iff hM10 hMne, hkK]
        linear_combination (M₁ : K) * (k : K) * h1
      rw [heq, map_mul]
      exact mul_le_one₀ (abv_nat_le_one w k) (w.abv.nonneg _)
        ((abv_add_le_max w _ _).trans (max_le hd.1 hd.2))
    · obtain ⟨k, hk⟩ := h2D_dvd_M
      have hk0 : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by intro h0; rw [h0, mul_zero] at hk; omega)
      have hD0 : (D : K) ≠ 0 := Int.cast_ne_zero.mpr hD_ne
      have hsq_le : w.abv sqD ≤ 1 := (isIntegral_abv_iff _).mp hsqD_int w
      have hsub_le : w.abv ((β - α₀) / (M : K) - (conj β - conj α₀) / (M : K)) ≤ 1 :=
        (abv_sub_le_max w _ _).trans (max_le hd.1 hd.2)
      have h1 : (2 : K) * (D : K) * ((u : K) - (u₀ : K)) = sqD * ((β - α₀) - (conj β - conj α₀)) := by
        rw [hβ_eq, hconj_α₀, map_add, map_mul, hconj_rat, hconj_rat, hconj_sqD]; dsimp [α₀]
        calc (2 : K) * (D : K) * ((u : K) - (u₀ : K)) = 2 * ((u : K) - (u₀ : K)) * sqD ^ 2 := by rw [hsqD_sq]; ring
          _ = _ := by ring
      have hD_sign : (D.natAbs : K) = (D : K) ∨ (D.natAbs : K) = -(D : K) := by
        rcases Int.natAbs_eq D with h | h
        · left; simpa using congrArg (Int.cast (R := K)) h.symm
        · right; simpa using congrArg (Int.cast (R := K)) (by linarith : (D.natAbs : ℤ) = -D)
      have hM_eq : (M : K) = (2 : K) * (D.natAbs : K) * (M₁ : K) * (k : K) := by rw [hk]; push_cast; ring
      have hMne : (M : K) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
      rcases hD_sign with hDs | hDs
      · have heq : (((u - u₀) / (M₁ : ℚ) : ℚ) : K) = (k : K) * sqD * ((β - α₀) / (M : K) - (conj β - conj α₀) / (M : K)) := by
          push_cast
          rw [← sub_div, ← mul_div_assoc, div_eq_div_iff hM10 hMne, hM_eq, hDs]
          linear_combination (M₁ : K) * (k : K) * h1
        rw [heq, map_mul, map_mul]
        exact mul_le_one₀ (mul_le_one₀ (abv_nat_le_one w k) (w.abv.nonneg _) hsq_le)
          (w.abv.nonneg _) hsub_le
      · have heq : (((u - u₀) / (M₁ : ℚ) : ℚ) : K) = -((k : K) * sqD * ((β - α₀) / (M : K) - (conj β - conj α₀) / (M : K))) := by
          push_cast
          rw [← sub_div, ← mul_div_assoc, ← neg_div, div_eq_div_iff hM10 hMne, hM_eq, hDs]
          linear_combination -(M₁ : K) * (k : K) * h1
        rw [heq, map_neg_eq_map, map_mul, map_mul]
        exact mul_le_one₀ (mul_le_one₀ (abv_nat_le_one w k) (w.abv.nonneg _) hsq_le)
          (w.abv.nonneg _) hsub_le
  have hvu_abv_le : ∀ w : FinPlace K, w.resPrime.val ∉ S' → w.abv (v : K) ≤ 1 ∧ w.abv (u : K) ≤ 1 := by
    intro w hw
    have hw_not_SL : w.resPrime.val ∉ SList := fun h => hw (Or.inr (List.mem_toFinset.mpr h))
    by_cases hwM : w.resPrime.val ∣ M
    · have hdiff := hvu_diff_abv w hw hwM
      have hM1_le : w.abv (M₁ : K) ≤ 1 := abv_nat_le_one w M₁
      have hv₀_le := abv_rat_le_one_of_not_dvd_den w v₀ (fun hd => hden_v _ w.resPrime.property hd hw_not_SL hwM)
      have hu₀_le := abv_rat_le_one_of_not_dvd_den w u₀ (fun hd => hden_u _ w.resPrime.property hd hw_not_SL hwM)
      have hM10 : (M₁ : K) ≠ 0 := Nat.cast_ne_zero.mpr hM₁.ne'
      constructor
      · rw [show (v : K) = (v₀ : K) + (M₁ : K) * (((v - v₀) / (M₁ : ℚ) : ℚ) : K) by push_cast; field_simp [hM10]; ring]
        exact (abv_add_le_max w _ _).trans (max_le hv₀_le (by rw [map_mul]; exact mul_le_one₀ hM1_le (w.abv.nonneg _) hdiff.1))
      · rw [show (u : K) = (u₀ : K) + (M₁ : K) * (((u - u₀) / (M₁ : ℚ) : ℚ) : K) by push_cast; field_simp [hM10]; ring]
        exact (abv_add_le_max w _ _).trans (max_le hu₀_le (by rw [map_mul]; exact mul_le_one₀ hM1_le (w.abv.nonneg _) hdiff.2))
    · have h2D_ndvd : ¬ w.resPrime.val ∣ (2 * D.natAbs) := fun h =>
        hwM (dvd_trans h (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _))
      have h2_1 := abv_nat_eq_one_of_not_dvd w (by decide : 0 < 2) (fun h => h2D_ndvd (dvd_mul_of_dvd_left h _))
      have hD_1 : w.abv (D : K) = 1 := by
        rw [abv_int_eq_natAbs]; exact abv_nat_eq_one_of_not_dvd w hD_pos (fun h => h2D_ndvd (dvd_mul_of_dvd_right h _))
      have hβ_le := hβ_abv_le w hw
      have hcβ_le := hconj_β_abv_le w hw
      constructor
      · rw [show (v : K) = (β + conj β) / (2 : K) by rw [hβ_eq, map_add, map_mul, hconj_rat, hconj_rat, hconj_sqD]; ring,
          map_div₀, show w.abv (2 : K) = 1 from by simpa using h2_1, div_one]
        exact (abv_add_le_max w _ _).trans (max_le hβ_le hcβ_le)
      · have hD0 : (D : K) ≠ 0 := Int.cast_ne_zero.mpr hD_ne
        have hu_eq : (u : K) = sqD * (β - conj β) / ((2 : K) * (D : K)) := by
          rw [hβ_eq, map_add, map_mul, hconj_rat, hconj_rat, hconj_sqD]
          have h1 : sqD * ((v : K) + (u : K) * sqD - ((v : K) + (u : K) * -sqD)) = 2 * (u : K) * sqD ^ 2 := by ring
          rw [h1, hsqD_sq]; field_simp [hD0]
        rw [hu_eq, map_div₀, map_mul w.abv sqD, map_mul w.abv (2 : K) (D : K),
          show w.abv (2 : K) = 1 from by simpa using h2_1, hD_1, mul_one, div_one]
        exact mul_le_one₀ ((isIntegral_abv_iff _).mp hsqD_int w) (w.abv.nonneg _)
          ((abv_sub_le_max w _ _).trans (max_le hβ_le hcβ_le))
  have hM1_dvd_M : M₁ ∣ M := dvd_trans (dvd_mul_left M₁ 2) h2_dvd_M
  refine ⟨q, v, u, hq_prime, hq_odd, hq_gt_N, hq_kummer, hvu_new,
    mem_adjoin_of_abv_le_one (K := K) hS'_pr v (fun w hw => (hvu_abv_le w hw).1),
    mem_adjoin_of_abv_le_one (K := K) hS'_pr u (fun w hw => (hvu_abv_le w hw).2), ?_, ?_⟩
  · apply mem_adjoin_of_abv_le_one (K := K) hS'_pr
    intro w hw
    by_cases hwM1 : w.resPrime.val ∣ M₁
    · rw [show (((v - (v_mod : ℚ)) / (M₁ : ℚ) : ℚ) : K) =
          (((v - v₀) / (M₁ : ℚ) : ℚ) : K) + (((v₀ - (v_mod : ℚ)) / (M₁ : ℚ) : ℚ) : K) by push_cast; ring]
      exact (abv_add_le_max w _ _).trans (max_le (hvu_diff_abv w hw (dvd_trans hwM1 hM1_dvd_M)).1
        (abv_rat_le_one_of_not_dvd_den w _ (hv_congr _ w.resPrime.property hwM1)))
    · rw [show (((v - (v_mod : ℚ)) / (M₁ : ℚ) : ℚ) : K) = ((v : K) - (v_mod : K)) / (M₁ : K) by push_cast; rfl,
        map_div₀, abv_nat_eq_one_of_not_dvd w hM₁ hwM1, div_one]
      exact (abv_sub_le_max w _ _).trans
        (max_le (hvu_abv_le w hw).1 (abv_int_le_one w v_mod))
  · apply mem_adjoin_of_abv_le_one (K := K) hS'_pr
    intro w hw
    by_cases hwM1 : w.resPrime.val ∣ M₁
    · rw [show (((u - (u_mod : ℚ)) / (M₁ : ℚ) : ℚ) : K) =
          (((u - u₀) / (M₁ : ℚ) : ℚ) : K) + (((u₀ - (u_mod : ℚ)) / (M₁ : ℚ) : ℚ) : K) by push_cast; ring]
      exact (abv_add_le_max w _ _).trans (max_le (hvu_diff_abv w hw (dvd_trans hwM1 hM1_dvd_M)).2
        (abv_rat_le_one_of_not_dvd_den w _ (hu_congr _ w.resPrime.property hwM1)))
    · rw [show (((u - (u_mod : ℚ)) / (M₁ : ℚ) : ℚ) : K) = ((u : K) - (u_mod : K)) / (M₁ : K) by push_cast; rfl,
        map_div₀, abv_nat_eq_one_of_not_dvd w hM₁ hwM1, div_one]
      exact (abv_sub_le_max w _ _).trans
        (max_le (hvu_abv_le w hw).2 (abv_int_le_one w u_mod))

end QuadraticField

end

end PrimeQuadraticDecision
