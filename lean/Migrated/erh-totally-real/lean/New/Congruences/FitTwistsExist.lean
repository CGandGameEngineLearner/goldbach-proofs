import New.Congruences.FirstOrder.DenominatorBound
import New.Congruences.FirstOrder.OddColumnCoefficients
import New.Congruences.GaloisRepresentations.RowsFromEigensystems
import New.Congruences.Selmer.TwistingTheorem
import New.Determinant.Chain.NormOfChain
import New.OneLift.HeckeValues.CentralAction
import New.Targets

/-!
# All data have regular families of m-fold twists

This file states the conclusion of the Selmer group argument.

* `New.exists_isRegularFamily`: for all data `D` there is a family of `m`-fold twists, one for each
  prime `ℓ` and isomorphism `ι : ℂ ≃ ℚ̄_ℓ`, that is regular (`New.Data.IsRegularFamily`): for the
  first `m` powers of its members the inverse ratios of `L`-values have height at most `D.x₁`, and
  the logarithms of the denominators of the projections to lifts sum over the primes to at most
  `D.denominatorBudget`.
* `New.Selmer.exists_mFoldTwist_hasDenominatorsLe`: the twist for one prime and one isomorphism.
* `New.Selmer.range_goodLift_le_span_hasLiftHeckePolynomial`: the lifts are spanned by forms that
  lift one of finitely many eigensystems, which do not depend on the twist.

Notions from other files:
* `New.Data.MFoldTwist`: a twist ϑ whose tame part ψ has ψ_wⁿ non-trivial for all places w in its
  set Q and 1 ≤ n ≤ m.
* `New.Data.IsNegligible`: nonnegative reals `e l` with `∑ e l log l ≤ x ^ C` over every finite set
  of primes, where `x = D.x` is the length of the prime sum, the smallest scale of the data.
* `New.Selmer.IsMainSummand`: an `ℓ`-adic Galois representation satisfies the local and global
  conditions `IsMainSummandLike` and, up to a twist and a string of characters, gives the traces of
  the representations attached to the lifts of a Hecke eigensystem, for all twists of a descent
  pair.
* `New.Selmer.DenominatorLe`: an operator `Λ` on a space `Z` of forms, with determinant of norm at
  least `exp (-(dim Z · r · β))` at `ι`, clears the denominators of the orthogonal projection to
  `Z`. Here `r` is the rank of the source of the lift.

## Relation to the literature

For each prime ℓ and each identification of the complex numbers with the algebraic closure of the
ℓ-adic numbers, there is a twist whose first m powers have few congruences. For these twists, the
denominators of projections to theta lifts and the divisibility of ratios of Hecke values sum over
all ℓ to a total that the heights afford. It is known that denominators of projections to lifts give
Selmer classes and that twisting lowers Selmer ranks. Related work: Prasanna, Integrality of a ratio
of Petersson norms, 2006 (after Ribet, 1976; Wiles); Klosin, Congruences among modular forms on
U(2,2) and the Bloch–Kato conjecture, 2009; Mazur–Rubin, Ranks of twists of elliptic curves, 2010.
-/

open New Selmer Submodule Data GaloisRep Polynomial Multiset Finset Real

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]

/-- Let the projection to the space `Z` of lifts have denominator at most `exp β` per dimension of
`Z` and per unit of the rank `r` of the source (`DenominatorLe`). If `β ≤ β'`, then some operator
with determinant of norm at least `exp (-(dim Z · r · β'))` clears this denominator
(`New.Data.ClearsProjection`). -/
lemma New.Selmer.DenominatorLe.clearsProjection {P : Parameters kBase} {D : Data P} {ℓ : ℕ}
    [Fact ℓ.Prime] {ι : ℂ ≃+* PadicAlgCl ℓ} {ϑ : D.Twist} {j : ℕ} {β β' : ℝ}
    (h_denom : DenominatorLe ι (D.descentPair ϑ j) D.e₀ (D.goodLift ϑ j).range β) (hββ' : β ≤ β') :
    D.ClearsProjection ι ϑ j β' := by
  obtain ⟨Λ, h_det, h_int⟩ := h_denom
  refine ⟨Λ, ?_, fun y hy h_test ↦ (h_int y hy h_test).left⟩
  calc exp (-(Module.finrank ℂ (D.goodLift ϑ j).range * (D.r * β')))
      ≤ exp (-(Module.finrank ℂ (D.goodLift ϑ j).range * (Fintype.card D.RowIndex * β))) := by
        rw [D.card_rowIndex]
        gcongr
    _ ≤ ‖ι Λ.det‖ := h_det

/-- Summed over a finite set `T` of primes `l` with weights `log l`, the `l`-adic valuations of a
natural number `a` are at most `log b` for every natural number `b ≥ a`. -/
lemma New.Selmer.sum_padicValNat_mul_log_le (T : Finset ℕ) (hT : ∀ l ∈ T, l.Prime) {a b : ℕ}
    (hab : a ≤ b) : ∑ l ∈ T, (padicValNat l a : ℝ) * log l ≤ log b :=
  calc ∑ l ∈ T, (padicValNat l a : ℝ) * log l = ∑ l ∈ T, a.factorization l * log l :=
      sum_congr rfl fun l hl ↦ by rw [a.factorization_def (hT l hl), Nat.padicValNat_def]
    _ ≤ ∑ l ∈ T ∪ a.factorization.support, a.factorization l * log l := by
      grw [← T.subset_union_left]
    _ = log a := by
      rw [log_nat_eq_sum_factorization,
        Finsupp.sum_of_support_subset _ subset_union_right _ (by simp)]
    _ ≤ log b := by
      rw [← log_of_nat_eq_posLog, ← log_of_nat_eq_posLog]
      exact posLog_le_posLog (by linarith [a.cast_nonneg (α := ℝ)]) (Nat.cast_le.2 hab)

lemma New.Selmer.sum_half_pow_mul_log_le (T : Finset ℕ) :
    ∑ l ∈ T, (1 / 2 : ℝ) ^ l * log l ≤ 2 :=
  calc ∑ l ∈ T, (1 / 2 : ℝ) ^ l * log l ≤ ∑ l ∈ T, l * (1 / 2 : ℝ) ^ l :=
      sum_le_sum fun l _ ↦ by grw [log_le_self l.cast_nonneg, mul_comm]
    _ ≤ 1 / 2 / (1 - 1 / 2) ^ 2 :=
      sum_le_hasSum T (by simp) (hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num))
    _ = 2 := by norm_num

/-- Let `natB` be the weight `b` of the data `D` as a natural number, and `halfGap = r ^ 8`. The
product of the natural numbers `k` with `natB - 30 halfGap³ < k ≤ natB + 30 halfGap³` (truncated
subtraction), which enters the crystalline loss `crystallineLoss`, is at most
`(natB + 30 halfGap³) ^ (60 halfGap³)`. -/
lemma New.Selmer.prod_Ioc_natB_le_pow {P : Parameters kBase} (D : Data P) :
    ∏ k ∈ Finset.Ioc (D.natB - 30 * D.halfGap ^ 3) (D.natB + 30 * D.halfGap ^ 3), k ≤
      (D.natB + 30 * D.halfGap ^ 3) ^ (60 * D.halfGap ^ 3) := by
  have h_pos : 0 < D.halfGap := Nat.zero_lt_of_lt D.k_add_t_add_one_le_halfGap
  set hCube : ℕ := D.halfGap ^ 3
  have h_card : #(Finset.Ioc (D.natB - 30 * hCube) (D.natB + 30 * hCube)) ≤ 60 * hCube := by
    rw [Nat.card_Ioc]
    omega
  calc _ ≤ (D.natB + 30 * hCube) ^ #(Finset.Ioc (D.natB - 30 * hCube) (D.natB + 30 * hCube)) :=
      prod_le_pow_card _ _ _ fun k hk ↦ (Finset.mem_Ioc.1 hk).2
    _ ≤ (D.natB + 30 * hCube) ^ (60 * hCube) := Nat.pow_le_pow_right (by positivity) h_card

/-- Let `m` be the number of lifts, `r` the rank of the target, `k = r + 1 - m` the rank of the
source, `b = D.natB` the weight as a natural number, `h = D.halfGap = r ^ 8`, and `M = D.M` the
product of the two level primes. The local loss `defectBound D l` is
`5237 (m / k) (b v_l(M) + v_l((2 b)! Π ^ h³))`, where `v_l` is the `l`-adic valuation and `Π` is the
product of the positive integers in `(b - 30 h³, b + 30 h³]`. Summed over any finite set `T` of
primes `l` with weights `log l`, these losses are at most
`5237 (m / k) (b log M + log ((2 b)! (b + 30 h³) ^ (60 h⁶)))`. -/
lemma New.Selmer.sum_defectBound_mul_log_le {P : Parameters kBase} (D : Data P) (T : Finset ℕ)
    (hT : ∀ l ∈ T, l.Prime) :
    ∑ l ∈ T, (defectBound D l : ℝ) * log l ≤
      5237 * ((D.m : ℝ) / D.k) * (D.natB * log D.M +
        log ((2 * D.natB).factorial *
          ((D.natB + 30 * D.halfGap ^ 3) ^ (60 * D.halfGap ^ 3)) ^ D.halfGap ^ 3 : ℕ)) := by
  -- `defectBound` is a combination of two valuations; bound each weighted sum by a logarithm
  set hCube : ℕ := D.halfGap ^ 3
  let N : ℕ := (2 * D.natB).factorial *
    (∏ k ∈ Finset.Ioc (D.natB - 30 * hCube) (D.natB + 30 * hCube), k) ^ hCube
  have hN : N ≤ (2 * D.natB).factorial * ((D.natB + 30 * hCube) ^ (60 * hCube)) ^ hCube :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (prod_Ioc_natB_le_pow D) _)
  calc ∑ l ∈ T, (defectBound D l : ℝ) * log l
      = 5237 * ((D.m : ℝ) / D.k) * (D.natB * ∑ l ∈ T, (padicValNat l D.M : ℝ) * log l +
          ∑ l ∈ T, (padicValNat l N : ℝ) * log l) := by
        rw [mul_sum, ← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun l _ ↦ ?_
        push_cast [defectBound, crystallineLoss, N, hCube]
        ring
    _ ≤ _ := by
        gcongr
        exacts [sum_padicValNat_mul_log_le T hT le_rfl, sum_padicValNat_mul_log_le T hT hN]

/-- **Bound for the local loss.** The numbers `localDefectBound D l = 4 f · defectBound D l` have
`∑ localDefectBound D l · log l ≤ 4 · 5237 e¹⁸⁰ f (m / k) b log b` over every finite set `T` of
primes. Here `f` is the number of infinite places of `D.E`, `m` the number of lifts, `k = r + 1 - m`
the rank of the source, `b = exp D.logB` the weight, and `defectBound D l` is `5237 (m / k)` times a
sum of `l`-adic valuations of integers attached to `D`. -/
lemma New.Selmer.sum_localDefectBound_mul_log_le {P : Parameters kBase} (D : Data P) (T : Finset ℕ)
    (hT : ∀ l ∈ T, l.Prime) :
    ∑ l ∈ T, (localDefectBound D l : ℝ) * log l ≤
      4 * 5237 * exp 180 * (D.f * ((D.m : ℝ) / D.k) * D.b * D.logB) := by
  have h_bracket : D.natB * log D.M + log ((2 * D.natB).factorial *
      ((D.natB + 30 * D.halfGap ^ 3) ^ (60 * D.halfGap ^ 3)) ^ D.halfGap ^ 3 : ℕ) ≤
        exp 180 * D.b * D.logB := by
    push_cast
    exact D.le_of_hasLogBound
  calc ∑ l ∈ T, (localDefectBound D l : ℝ) * log l = 4 * D.f * ∑ l ∈ T,
         (defectBound D l : ℝ) * log l := by
        simp [localDefectBound, mul_sum, mul_assoc]
    _ ≤ 4 * D.f * (5237 * ((D.m : ℝ) / D.k) * (exp 180 * D.b * D.logB)) := by
        grw [sum_defectBound_mul_log_le D T hT, h_bracket]
    _ = _ := by ring

/-- The numbers `twistError l D = (4 f + 3) r v_l(D.chosenGroupOrder) + 2⁻ˡ` are negligible with
the exponent `999`: with weights `log l` they sum to at most `D.x ^ 999` over every finite set of
primes. -/
lemma New.Selmer.isNegligible_twistError {P : Parameters kBase} (D : Data P) :
    D.IsNegligible 999 fun l : ℕ ↦ twistError l D := by
  refine ⟨fun l ↦ NNReal.coe_nonneg _, fun T hT ↦ ?_⟩
  calc ∑ l ∈ T, (twistError l D : ℝ) * log l
      = (4 * D.f + 3) * D.r * ∑ l ∈ T, (padicValNat l D.chosenGroupOrder : ℝ) * log l +
          ∑ l ∈ T, (1 / 2 : ℝ) ^ l * log l := by
        simp [twistError, add_mul, sum_add_distrib, mul_sum, mul_assoc]
    _ ≤ (4 * D.f + 3) * D.r * log D.chosenGroupOrder + 2 := by
        grw [sum_padicValNat_mul_log_le T hT le_rfl, sum_half_pow_mul_log_le T]
    _ ≤ D.x ^ 999 := D.le_of_hasLogBound

/-- Prime-weighted sum of `ERH.cyclotomicDenomExp q t l` (`erh-5` R8 Page 1): for any `q ≠ 0`,
`t : ℕ`, and finite set `T` of primes,
`∑ l ∈ T, ERH.cyclotomicDenomExp q t l * log l ≤ log q + (2 * log q + t) * log (2 * t + 1)`. -/
lemma New.Selmer.sum_cyclotomicDenomExp_mul_log_le {q t : ℕ} (hq : q ≠ 0) (T : Finset ℕ)
    (hT : ∀ l ∈ T, l.Prime) :
    ∑ l ∈ T, (ERH.cyclotomicDenomExp q t l : ℝ) * log l ≤
      log q + (2 * log q + t) * log (2 * t + 1) := by
  have h_log2 : (1 / 2 : ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have h_logt_nonneg : 0 ≤ log (2 * (t : ℝ) + 1) := Real.log_nonneg (by linarith [t.cast_nonneg (α := ℝ)])
  rw [← sum_filter_add_sum_filter_not T (fun l ↦ l ∣ q)]
  -- Primes dividing `q`: `padicValNat l q + Nat.log l (t - 1)`
  have h_dvd_sum : ∑ l ∈ T.filter (· ∣ q), (ERH.cyclotomicDenomExp q t l : ℝ) * log l ≤
      log q + 2 * log q * log (2 * t + 1) := by
    have h_split : ∑ l ∈ T.filter (· ∣ q), (ERH.cyclotomicDenomExp q t l : ℝ) * log l =
        ∑ l ∈ T.filter (· ∣ q), (padicValNat l q : ℝ) * log l +
        ∑ l ∈ T.filter (· ∣ q), (Nat.log l (t - 1) : ℝ) * log l := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun l hl ↦ ?_
      have h_lq : l ∣ q := (Finset.mem_filter.1 hl).2
      simp [ERH.cyclotomicDenomExp, h_lq, add_mul]
    rw [h_split]
    have h_v : ∑ l ∈ T.filter (· ∣ q), (padicValNat l q : ℝ) * log l ≤ log q :=
      sum_padicValNat_mul_log_le _ (fun l hl ↦ hT l (Finset.mem_filter.1 hl).1) le_rfl
    have h_card : ((T.filter (· ∣ q)).card : ℝ) ≤ 2 * log q := by
      calc ((T.filter (· ∣ q)).card : ℝ)
          = ∑ _l ∈ T.filter (· ∣ q), (1 : ℝ) := by simp
        _ ≤ ∑ l ∈ T.filter (· ∣ q), 2 * ((padicValNat l q : ℝ) * log l) := by
            refine sum_le_sum fun l hl ↦ ?_
            have hl_p : l.Prime := hT l (Finset.mem_filter.1 hl).1
            have : Fact l.Prime := ⟨hl_p⟩
            have h1_nat : 1 ≤ padicValNat l q := by
              rw [Nat.padicValNat_def, ← q.factorization_def hl_p]
              exact hl_p.factorization_pos_of_dvd hq (Finset.mem_filter.1 hl).2
            have h1 : (1 : ℝ) ≤ padicValNat l q := Nat.one_le_cast.2 h1_nat
            have hl2 : log 2 ≤ log (l : ℝ) :=
              Real.log_le_log (by positivity) (by exact_mod_cast hl_p.two_le)
            nlinarith
        _ = 2 * ∑ l ∈ T.filter (· ∣ q), (padicValNat l q : ℝ) * log l := by rw [← mul_sum]
        _ ≤ 2 * log q := by linarith
    have h_tpart : ∑ l ∈ T.filter (· ∣ q), (Nat.log l (t - 1) : ℝ) * log l ≤
        2 * log q * log (2 * t + 1) := by
      calc ∑ l ∈ T.filter (· ∣ q), (Nat.log l (t - 1) : ℝ) * log l
          ≤ ∑ _l ∈ T.filter (· ∣ q), log (2 * (t : ℝ) + 1) := by
            refine sum_le_sum fun l hl ↦ ?_
            have hl_p : l.Prime := hT l (Finset.mem_filter.1 hl).1
            rcases le_or_gt t 1 with ht1 | ht1
            · have : t - 1 = 0 := by omega
              simp [this, h_logt_nonneg]
            · have hpow : (l ^ Nat.log l (t - 1) : ℕ) ≤ 2 * t + 1 :=
                (Nat.pow_log_le_self l (by omega)).trans (by omega)
              have hpos : (0 : ℝ) < (l ^ Nat.log l (t - 1) : ℕ) := by
                exact_mod_cast pow_pos hl_p.pos _
              calc (Nat.log l (t - 1) : ℝ) * log l
                  = log ((l ^ Nat.log l (t - 1) : ℕ) : ℝ) := by simp [Real.log_pow]
                _ ≤ log (2 * (t : ℝ) + 1) := Real.log_le_log hpos (by exact_mod_cast hpow)
        _ = ((T.filter (· ∣ q)).card : ℝ) * log (2 * (t : ℝ) + 1) := by simp
        _ ≤ 2 * log q * log (2 * (t : ℝ) + 1) := by gcongr
    linarith
  -- Primes not dividing `q`: nonzero only for `l ≤ t`, where `l ^ h_l ≤ 2 * t + 1`
  have h_ndvd_sum : ∑ l ∈ T.filter (fun l ↦ ¬l ∣ q), (ERH.cyclotomicDenomExp q t l : ℝ) * log l ≤
      t * log (2 * t + 1) := by
    have h_sub : (T.filter (fun l ↦ ¬l ∣ q)).filter (· ≤ t) ⊆ Finset.Icc 1 t := by
      intro l hl
      have hl_p : l.Prime := hT l (Finset.mem_filter.1 (Finset.mem_filter.1 hl).1).1
      exact Finset.mem_Icc.2 ⟨hl_p.one_le, (Finset.mem_filter.1 hl).2⟩
    calc ∑ l ∈ T.filter (fun l ↦ ¬l ∣ q), (ERH.cyclotomicDenomExp q t l : ℝ) * log l
        = ∑ l ∈ (T.filter (fun l ↦ ¬l ∣ q)).filter (· ≤ t),
            (ERH.cyclotomicDenomExp q t l : ℝ) * log l := by
          symm
          rw [Finset.sum_filter]
          refine sum_congr rfl fun l hl ↦ ?_
          have h_nlq : ¬l ∣ q := (Finset.mem_filter.1 hl).2
          by_cases hlt : l ≤ t
          · simp [hlt]
          · simp [ERH.cyclotomicDenomExp, h_nlq, hlt]
      _ ≤ ∑ _l ∈ (T.filter (fun l ↦ ¬l ∣ q)).filter (· ≤ t), log (2 * (t : ℝ) + 1) := by
          refine sum_le_sum fun l hl ↦ ?_
          have hl_mem := Finset.mem_filter.1 hl
          have h_nlq : ¬l ∣ q := (Finset.mem_filter.1 hl_mem.1).2
          have hl_p : l.Prime := hT l (Finset.mem_filter.1 hl_mem.1).1
          have hlt : l ≤ t := hl_mem.2
          have hdiv_pos : 0 < (t - 1) / (l - 1) :=
            Nat.div_pos (by have := hl_p.two_le; omega) (by have := hl_p.two_le; omega)
          have hpow : l ^ (1 + Nat.log l ((t - 1) / (l - 1))) ≤ 2 * t + 1 := by
            calc l ^ (1 + Nat.log l ((t - 1) / (l - 1)))
                = l * l ^ Nat.log l ((t - 1) / (l - 1)) := by rw [pow_add, pow_one]
              _ ≤ l * ((t - 1) / (l - 1)) :=
                  Nat.mul_le_mul_left l (Nat.pow_log_le_self l hdiv_pos.ne')
              _ ≤ (2 * (l - 1)) * ((t - 1) / (l - 1)) :=
                  Nat.mul_le_mul_right _ (by have := hl_p.two_le; omega)
              _ = 2 * ((l - 1) * ((t - 1) / (l - 1))) := by ring
              _ ≤ 2 * (t - 1) := Nat.mul_le_mul_left 2 (Nat.mul_div_le (t - 1) (l - 1))
              _ ≤ 2 * t + 1 := by omega
          have hpos : (0 : ℝ) < (l ^ (1 + Nat.log l ((t - 1) / (l - 1))) : ℕ) := by
            exact_mod_cast pow_pos hl_p.pos _
          calc (ERH.cyclotomicDenomExp q t l : ℝ) * log l
              = ((1 + Nat.log l ((t - 1) / (l - 1)) : ℕ) : ℝ) * log l := by
                simp [ERH.cyclotomicDenomExp, h_nlq, hlt]
            _ = log ((l ^ (1 + Nat.log l ((t - 1) / (l - 1))) : ℕ) : ℝ) := by simp [Real.log_pow]
            _ ≤ log (2 * (t : ℝ) + 1) := Real.log_le_log hpos (by exact_mod_cast hpow)
      _ = (((T.filter (fun l ↦ ¬l ∣ q)).filter (· ≤ t)).card : ℝ) * log (2 * (t : ℝ) + 1) := by simp
      _ ≤ (t : ℝ) * log (2 * (t : ℝ) + 1) := by
          gcongr
          exact_mod_cast (Finset.card_le_card h_sub).trans (by simp)
  linarith

/-- **Exact `log A` budget (`erh-5` Page 3 §4):**
`∑ l ∈ T, sepExp D l * log l ≤ log 4 + 2 * ((D.t - 1) * log (P.q₁ D.towerExp * P.d) + log (2 * (D.t - 1))!)`. -/
lemma New.Selmer.sum_sepExp_mul_log_le {P : Parameters kBase} (D : Data P) (T : Finset ℕ)
    (hT : ∀ l ∈ T, l.Prime) :
    ∑ l ∈ T, (sepExp D l : ℝ) * log l ≤
      log 4 + 2 * (((D.t - 1 : ℕ) : ℝ) * log (P.q₁ D.towerExp * P.d : ℕ) +
        log ((2 * (D.t - 1)).factorial : ℕ)) := by
  set q : ℕ := P.q₁ D.towerExp * P.d
  have h_pt (l : ℕ) (hl : l ∈ T) :
      (sepExp D l : ℝ) * log l ≤
        (padicValNat l 4 : ℝ) * log l +
          2 * (((D.t - 1 : ℕ) : ℝ) * ((padicValNat l q : ℝ) * log l) +
            (padicValNat l (2 * (D.t - 1)).factorial : ℝ) * log l) := by
    have : Fact l.Prime := ⟨hT l hl⟩
    have h1 : sepExp D l ≤ padicValNat l 4 + 2 * ERH.stabilizerExp q (D.t - 1) l :=
      sepExp_le_padicValNat_four_add_two_mul_stabilizerExp (D := D) (ℓ := l)
    have h2 := ERH.stabilizerExp_le_pow_mul_factorial q (D.t - 1) l
    have hle : sepExp D l ≤ padicValNat l 4 +
        2 * ((D.t - 1) * padicValNat l q + padicValNat l (2 * (D.t - 1)).factorial) := by omega
    have hcast : (sepExp D l : ℝ) ≤ (padicValNat l 4 : ℝ) +
        2 * (((D.t - 1 : ℕ) : ℝ) * (padicValNat l q : ℝ) +
          (padicValNat l (2 * (D.t - 1)).factorial : ℝ)) := by exact_mod_cast hle
    have hlog : 0 ≤ log (l : ℝ) := Real.log_nonneg (mod_cast (hT l hl).one_le)
    calc (sepExp D l : ℝ) * log l
        ≤ ((padicValNat l 4 : ℝ) +
            2 * (((D.t - 1 : ℕ) : ℝ) * (padicValNat l q : ℝ) +
              (padicValNat l (2 * (D.t - 1)).factorial : ℝ))) * log l :=
          mul_le_mul_of_nonneg_right hcast hlog
      _ = _ := by ring
  calc ∑ l ∈ T, (sepExp D l : ℝ) * log l
      ≤ ∑ l ∈ T, ((padicValNat l 4 : ℝ) * log l +
          2 * (((D.t - 1 : ℕ) : ℝ) * ((padicValNat l q : ℝ) * log l) +
            (padicValNat l (2 * (D.t - 1)).factorial : ℝ) * log l)) :=
        sum_le_sum h_pt
    _ = ∑ l ∈ T, (padicValNat l 4 : ℝ) * log l +
          2 * (((D.t - 1 : ℕ) : ℝ) * ∑ l ∈ T, (padicValNat l q : ℝ) * log l +
            ∑ l ∈ T, (padicValNat l (2 * (D.t - 1)).factorial : ℝ) * log l) := by
        simp only [sum_add_distrib, ← mul_sum]
    _ ≤ log (4 : ℕ) + 2 * (((D.t - 1 : ℕ) : ℝ) * log q +
          log ((2 * (D.t - 1)).factorial : ℕ)) := by
        gcongr
        · exact sum_padicValNat_mul_log_le T hT (b := 4) le_rfl
        · exact sum_padicValNat_mul_log_le T hT le_rfl
        · exact sum_padicValNat_mul_log_le T hT le_rfl
    _ = _ := by norm_num

/-- The half-gap-free Kummer triangle separation cost summed over any finite set `T` of primes
with weights `log l` is at most `D.x ^ 200` (independent of `D.halfGap` and `D.chosenGroupOrder`). -/
lemma New.Selmer.sum_triangleBound_mul_log_le {P : Parameters kBase} (D : Data P) (T : Finset ℕ)
    (hT : ∀ l ∈ T, l.Prime) :
    ∑ l ∈ T, (((4 * D.t + 1) * triangleBound D l + sepExp D l : ℕ) : ℝ) * log l ≤ D.x ^ 200 := by
  set q : ℕ := P.q₁ D.towerExp * P.d
  have hq_pos : 0 < q := mul_pos (NeZero.pos _) P.d_prime.pos
  set n : ℕ := Module.finrank ℚ D.E
  set δ : ℕ := Nat.clog 2 (NumberField.discr D.E).natAbs
  set B_max : ℕ := (q + D.t) ^ 3 * (n ^ 2 + n * δ + 2 * n + 1)
  have h_pt (l : ℕ) (hl : l ∈ T) :
      ((4 * D.t + 1) * triangleBound D l + sepExp D l : ℕ) ≤
        ((4 * D.t + 1) * (max D.t 1 * B_max + 1) + 1) * (D.t + 2) *
          ERH.cyclotomicDenomExp q D.t l := by
    have : Fact l.Prime := ⟨hT l hl⟩
    by_cases h0 : ERH.cyclotomicDenomExp q D.t l = 0
    · have hsep0 : sepExp D l = 0 := sepExp_eq_zero_of_cyclotomicDenomExp_eq_zero h0
      simp [triangleBound, hsep0, h0]
    · have hl_le : l ≤ q + D.t := by
        by_cases h_lq : l ∣ q
        · exact (Nat.le_of_dvd hq_pos h_lq).trans (Nat.le_add_right q D.t)
        · have hlt : l ≤ D.t := by
            by_contra h_not
            exact h0 (by simp [ERH.cyclotomicDenomExp, h_lq, h_not])
          exact hlt.trans (Nat.le_add_left D.t q)
      have h_tri : triangleBound D l ≤ (max D.t 1 * B_max + 1) * sepExp D l := by
        dsimp only [triangleBound, B_max, n, δ]
        gcongr
      calc (4 * D.t + 1) * triangleBound D l + sepExp D l
          ≤ (4 * D.t + 1) * ((max D.t 1 * B_max + 1) * sepExp D l) + sepExp D l := by gcongr
        _ = ((4 * D.t + 1) * (max D.t 1 * B_max + 1) + 1) * sepExp D l := by ring
        _ ≤ ((4 * D.t + 1) * (max D.t 1 * B_max + 1) + 1) *
              ((D.t + 2) * ERH.cyclotomicDenomExp q D.t l) :=
            Nat.mul_le_mul_left _ sepExp_le_add_two_mul_cyclotomicDenomExp
        _ = ((4 * D.t + 1) * (max D.t 1 * B_max + 1) + 1) * (D.t + 2) *
              ERH.cyclotomicDenomExp q D.t l := by ring
  have h_sum_le :
      ∑ l ∈ T, (((4 * D.t + 1) * triangleBound D l + sepExp D l : ℕ) : ℝ) * log l ≤
        (((4 * D.t + 1) * (max D.t 1 * B_max + 1) + 1) * (D.t + 2) : ℕ) *
          (log q + (2 * log q + D.t) * log (2 * D.t + 1)) := by
    calc ∑ l ∈ T, (((4 * D.t + 1) * triangleBound D l + sepExp D l : ℕ) : ℝ) * log l
        ≤ ∑ l ∈ T, ((((4 * D.t + 1) * (max D.t 1 * B_max + 1) + 1) * (D.t + 2) : ℕ) : ℝ) *
            ((ERH.cyclotomicDenomExp q D.t l : ℝ) * log l) := by
          refine sum_le_sum fun l hl ↦ ?_
          have hlog_nonneg : 0 ≤ log (l : ℝ) := Real.log_nonneg (by exact_mod_cast (hT l hl).one_le)
          have h_cast : (((4 * D.t + 1) * triangleBound D l + sepExp D l : ℕ) : ℝ) ≤
              ((((4 * D.t + 1) * (max D.t 1 * B_max + 1) + 1) * (D.t + 2) : ℕ) : ℝ) *
                (ERH.cyclotomicDenomExp q D.t l : ℝ) := by
            exact_mod_cast h_pt l hl
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right h_cast hlog_nonneg
      _ = ((((4 * D.t + 1) * (max D.t 1 * B_max + 1) + 1) * (D.t + 2) : ℕ) : ℝ) *
            ∑ l ∈ T, (ERH.cyclotomicDenomExp q D.t l : ℝ) * log l := by rw [← mul_sum]
      _ ≤ ((((4 * D.t + 1) * (max D.t 1 * B_max + 1) + 1) * (D.t + 2) : ℕ) : ℝ) *
            (log q + (2 * log q + D.t) * log (2 * D.t + 1)) := by
          gcongr
          exact sum_cyclotomicDenomExp_mul_log_le hq_pos.ne' T hT
  -- Bound `n`, `δ`, `q`, and the logarithmic factor in terms of `D`'s `HasLogBound` quantities.
  have hx_nn : (0 : ℝ) ≤ D.x := by linarith [(D.le_of_hasLogBound : (1 : ℝ) ≤ D.x)]
  have hcb_nn : (0 : ℝ) ≤ P.constantBound := by linarith [(Data.le_constantBound (P := P)).1]
  have h_n_eq : (n : ℝ) = 2 * D.f := by
    exact_mod_cast New.finrank_eq_two_mul_card_infinitePlace D.E
  have h_δ_le : (δ : ℝ) ≤ 48 * D.f * D.x + 1 := by
    have h_discr_pos : 0 < (NumberField.discr D.E).natAbs :=
      Int.natAbs_pos.2 (NumberField.discr_ne_zero D.E)
    have h_clog : (δ : ℝ) ≤ 2 * log ((NumberField.discr D.E).natAbs : ℝ) + 1 := by
      rcases Nat.eq_zero_or_pos δ with h0 | hpos
      · rw [h0, Nat.cast_zero]
        have : 0 ≤ log ((NumberField.discr D.E).natAbs : ℝ) :=
          Real.log_nonneg (by exact_mod_cast h_discr_pos)
        linarith
      · have hlt : (2 ^ (δ - 1) : ℕ) < (NumberField.discr D.E).natAbs := by
          by_contra h_not
          have hle : δ ≤ δ - 1 :=
            (Nat.clog_le_iff_le_pow (by norm_num)).2 (not_lt.1 h_not)
          omega
        have h_log2 : (1 / 2 : ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
        have h_loglt : ((δ - 1 : ℕ) : ℝ) * log 2 < log ((NumberField.discr D.E).natAbs : ℝ) := by
          calc ((δ - 1 : ℕ) : ℝ) * log 2 = log ((2 ^ (δ - 1) : ℕ) : ℝ) := by simp [Real.log_pow]
            _ < log ((NumberField.discr D.E).natAbs : ℝ) :=
                Real.log_lt_log (by positivity) (by exact_mod_cast hlt)
        have h_cast : ((δ - 1 : ℕ) : ℝ) = (δ : ℝ) - 1 := Nat.cast_sub hpos
        nlinarith
    have h_discr_le : ((NumberField.discr D.E).natAbs : ℝ) ≤ (D.x ^ 12) ^ n := by
      have hrd : NumberField.rootDiscr D.E ≤ D.x ^ 12 := D.rootDisc_mem_Icc.2
      rw [NumberField.rootDiscr_def, Int.cast_abs] at hrd
      have h_nonneg : (0 : ℝ) ≤ D.x ^ 12 := by positivity
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 Module.finrank_pos
      have h1 : |((NumberField.discr D.E : ℤ) : ℝ)| ≤ (D.x ^ 12) ^ (n : ℝ) :=
        (Real.rpow_inv_le_iff_of_pos (by positivity) h_nonneg hn_pos).1 hrd
      simpa [Real.rpow_natCast, Int.cast_abs] using h1
    have h_log_discr : log ((NumberField.discr D.E).natAbs : ℝ) ≤ (n : ℝ) * (12 * D.logX) := by
      calc log ((NumberField.discr D.E).natAbs : ℝ)
          ≤ log ((D.x ^ 12) ^ n) := Real.log_le_log (by exact_mod_cast h_discr_pos) h_discr_le
        _ = (n : ℝ) * (12 * D.logX) := by simp [Real.log_pow]
    have h_logX_le : D.logX ≤ D.x := by
      have h_eq : D.x = exp D.logX := rfl
      linarith [Real.add_one_le_exp D.logX]
    rw [h_n_eq] at h_log_discr
    nlinarith [D.f.cast_nonneg (α := ℝ)]
  have h_q_le : (q : ℝ) ≤ D.x ^ 12 * P.constantBound := by
    have hcb := Data.le_constantBound (P := P)
    have hq1 : (P.q₁ D.towerExp : ℝ) ≤ D.x ^ 12 := D.q₁_le
    calc (q : ℝ) = (P.q₁ D.towerExp : ℝ) * (P.d : ℝ) := by simp [q]
      _ ≤ D.x ^ 12 * P.constantBound := by gcongr; exact hcb.2.2.1
  have h_logq_le : log (q : ℝ) ≤ q := Real.log_le_self (Nat.cast_nonneg q)
  have h_logt_le : log (2 * (D.t : ℝ) + 1) ≤ 2 * D.t + 1 := Real.log_le_self (by positivity)
  have h_Bmax_le : (B_max : ℝ) ≤ (D.x ^ 12 * P.constantBound + D.t) ^ 3 *
      ((2 * D.f) ^ 2 + (2 * D.f) * (48 * D.f * D.x + 1) + 2 * (2 * D.f) + 1) := by
    push_cast [B_max]
    rw [h_n_eq]
    gcongr
  have h_logfac_le : log (q : ℝ) + (2 * log (q : ℝ) + D.t) * log (2 * D.t + 1 : ℝ) ≤
      (D.x ^ 12 * P.constantBound) +
        (2 * (D.x ^ 12 * P.constantBound) + D.t) * (2 * D.t + 1) := by
    have hq_nn : (0 : ℝ) ≤ log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq_pos)
    have hlogt_nn : (0 : ℝ) ≤ log (2 * (D.t : ℝ) + 1) :=
      Real.log_nonneg (by linarith [D.t.cast_nonneg (α := ℝ)])
    calc log (q : ℝ) + (2 * log (q : ℝ) + D.t) * log (2 * (D.t : ℝ) + 1)
        ≤ (q : ℝ) + (2 * (q : ℝ) + D.t) * (2 * D.t + 1 : ℝ) := by gcongr
      _ ≤ (D.x ^ 12 * P.constantBound) +
            (2 * (D.x ^ 12 * P.constantBound) + D.t) * (2 * D.t + 1) := by gcongr
  calc ∑ l ∈ T, (((4 * D.t + 1) * triangleBound D l + sepExp D l : ℕ) : ℝ) * log l
      ≤ ((((4 * D.t + 1) * (max D.t 1 * B_max + 1) + 1) * (D.t + 2) : ℕ) : ℝ) *
          (log q + (2 * log q + D.t) * log (2 * D.t + 1)) := h_sum_le
    _ ≤ (((4 * (D.t : ℝ) + 1) * ((D.t + 1) * ((D.x ^ 12 * P.constantBound + D.t) ^ 3 *
            ((2 * D.f) ^ 2 + (2 * D.f) * (48 * D.f * D.x + 1) + 2 * (2 * D.f) + 1)) + 1) + 1) *
          (D.t + 2)) * ((D.x ^ 12 * P.constantBound) +
            (2 * (D.x ^ 12 * P.constantBound) + D.t) * (2 * D.t + 1)) := by
        have h_log_nn : 0 ≤ log (q : ℝ) + (2 * log (q : ℝ) + D.t) * log (2 * (D.t : ℝ) + 1) := by
          have : 0 ≤ log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq_pos)
          have : 0 ≤ log (2 * (D.t : ℝ) + 1) :=
            Real.log_nonneg (by linarith [D.t.cast_nonneg (α := ℝ)])
          positivity
        push_cast
        gcongr
        exact max_le (by linarith) (by linarith [D.t.cast_nonneg (α := ℝ)])
    _ ≤ D.x ^ 200 := D.le_of_hasLogBound

/-- For any odd-class bound `X : ℕ`, the error term `denominatorError D X l` summed over a finite
set `T` of primes with weights `log l` is at most `D.t * log X + D.x ^ 4000`. -/
lemma New.Selmer.sum_denominatorError_mul_log_le {P : Parameters kBase} (D : Data P) {X : ℕ}
    (T : Finset ℕ) (hT : ∀ l ∈ T, l.Prime) :
    ∑ l ∈ T, (denominatorError D X l).toReal * log l ≤ D.t * log X + D.x ^ 4000 := by
  let c : ℝ := 8 * D.f * D.t + 2
  calc ∑ l ∈ T, (denominatorError D X l).toReal * log l
      = D.t * ∑ l ∈ T, (padicValNat l X : ℝ) * log l +
          c * ∑ l ∈ T, (padicValNat l D.chosenGroupOrder : ℝ) * log l +
          ∑ l ∈ T, (((4 * D.t + 1) * triangleBound D l + sepExp D l : ℕ) : ℝ) * log l := by
        rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun l _ ↦ ?_
        rw [denominatorError_eq_natCast, ENNReal.toReal_natCast]
        push_cast [c]
        ring
    _ ≤ D.t * log X + c * log D.chosenGroupOrder + D.x ^ 200 := by
        grw [sum_padicValNat_mul_log_le T hT le_rfl, sum_padicValNat_mul_log_le T hT le_rfl,
          sum_triangleBound_mul_log_le D T hT]
    _ ≤ D.t * log X + D.x ^ 4000 := by
        have hc : c * log D.chosenGroupOrder + D.x ^ 200 ≤ D.x ^ 4000 := D.le_of_hasLogBound
        linarith

/-- The error term `denominatorError D X l` of the bound for the denominators of projections to
lifts is negligible with exponent `4000` whenever the `l`-adic valuations of `X` are negligible
with exponent `2000`. -/
lemma New.Selmer.isNegligible_denominatorError {P : Parameters kBase} (D : Data P) {X : ℕ}
    (hX : D.IsNegligible 2000 fun l : ℕ ↦ padicValNat l X) :
    D.IsNegligible 4000 fun l : ℕ ↦ (denominatorError D X l).toReal := by
  refine ⟨fun l ↦ ENNReal.toReal_nonneg, fun T hT ↦ ?_⟩
  let c : ℝ := 8 * D.f * D.t + 2
  calc ∑ l ∈ T, (denominatorError D X l).toReal * log l
      = D.t * ∑ l ∈ T, (padicValNat l X : ℝ) * log l +
          c * ∑ l ∈ T, (padicValNat l D.chosenGroupOrder : ℝ) * log l +
          ∑ l ∈ T, (((4 * D.t + 1) * triangleBound D l + sepExp D l : ℕ) : ℝ) * log l := by
        rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun l _ ↦ ?_
        rw [denominatorError_eq_natCast, ENNReal.toReal_natCast]
        push_cast [c]
        ring
    _ ≤ D.t * D.x ^ 2000 + c * log D.chosenGroupOrder + D.x ^ 200 := by
        grw [hX.sum_mul_log_le T hT, sum_padicValNat_mul_log_le T hT le_rfl,
          sum_triangleBound_mul_log_le D T hT]
    _ ≤ D.x ^ 4000 := D.le_of_hasLogBound

/-- The `l`-adic valuations of the class number of `U(1)` at the level `D.chosenLevel` (the number
of double cosets `StdClasses`) are negligible with the exponent `30`: with weights `log l` they sum
to at most `D.x ^ 30` over every finite set of primes. -/
lemma New.Selmer.isNegligible_padicValNat_card_stdClasses {P : Parameters kBase} (D : Data P) :
    D.IsNegligible 30 fun l : ℕ ↦
      padicValNat l (Nat.card (StdClasses (n := Unit) D.chosenLevel)) := by
  refine ⟨fun l ↦ Nat.cast_nonneg _, fun T hT ↦ ?_⟩
  have h_classes : (Nat.card (StdClasses (n := Unit) D.chosenLevel) : ℝ) ≤ exp (D.x ^ 30) :=
    D.card_stdClasses_le_exp (D.principalLevel_le_chosenLevel (dvd_mul_right ..))
      (Fintype.card_unit.trans_le D.nat_le_of_hasLogBound)
  calc ∑ l ∈ T, (padicValNat l (Nat.card (StdClasses (n := Unit) D.chosenLevel)) : ℝ) * log l
      ≤ log (Nat.card (StdClasses (n := Unit) D.chosenLevel)) :=
        sum_padicValNat_mul_log_le T hT le_rfl
    _ ≤ D.x ^ 30 := (log_le_iff_le_exp (Nat.cast_pos.2 Nat.card_pos)).2 h_classes

/-- The clearing terms and the rank-one class number term fit the denominator budget
whenever the total logarithmic cost of the odd columns fits its assigned share. -/
lemma New.Selmer.sum_clearingBoundAtCost_add_padicValNat_le {P : Parameters kBase} (D : Data P) (cost : ℕ → ℕ)
    (T : Finset ℕ) (hT : ∀ l ∈ T, l.Prime)
    (hcost : ∑ l ∈ T, (cost l : ℝ) * log l ≤ D.t * D.b) :
    ∑ l ∈ T, (clearingBoundAtCost D (cost l) l * log l +
      padicValNat l (Nat.card (StdClasses (n := Unit) D.chosenLevel)) * log l) ≤
        D.denominatorBudget := by
  -- the terms are the local loss and negligible numbers, and all are small against
  -- `denominatorBudget`
  calc _ = ∑ l ∈ T, (localDefectBound D l : ℝ) * log l +
        (1 + 2 * D.t) * ∑ l ∈ T, (twistError l D : ℝ) * log l +
        ∑ l ∈ T, (denominatorErrorAtCost D (cost l) l).toReal * log l +
        ∑ l ∈ T, (padicValNat l D.chosenGroupOrder : ℝ) * log l +
        ∑ l ∈ T, (padicValNat l (Nat.card (StdClasses (n := Unit) D.chosenLevel)) : ℝ) * log l := by
        simp only [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun l _ ↦ ?_
        push_cast [clearingBoundAtCost, ENNReal.coe_toNNReal_eq_toReal]
        ring
    _ ≤ 4 * 5237 * exp 180 * (D.f * ((D.m : ℝ) / D.k) * D.b * D.logB) +
        (1 + 2 * D.t) * D.x ^ 999 + (D.t * D.b + D.x ^ 4000) +
        log D.chosenGroupOrder + D.x ^ 30 := by
        have h_err : ∑ l ∈ T, (denominatorErrorAtCost D (cost l) l).toReal * log l ≤ D.t * D.b + D.x ^ 4000 :=
          calc
            _ = ∑ l ∈ T, (cost l : ℝ) * log l +
                ∑ l ∈ T, (denominatorError D 1 l).toReal * log l := by
              rw [← sum_add_distrib]
              refine sum_congr rfl fun l hl ↦ ?_
              rw [denominatorErrorAtCost_eq_natCast, denominatorError_eq_natCast]
              have hv : padicValNat l 1 = 0 := by
                rw [Nat.padicValNat_def, ← (1 : ℕ).factorization_def (hT l hl),
                  Nat.factorization_one, Finsupp.zero_apply]
              rw [hv]
              simp only [mul_zero, zero_add, ENNReal.toReal_natCast]
              push_cast
              ring
            _ ≤ D.t * D.b + D.x ^ 4000 := add_le_add hcost (by
              simpa using sum_denominatorError_mul_log_le D (X := 1) T hT)
        grw [sum_localDefectBound_mul_log_le D T hT,
          (isNegligible_twistError D).sum_mul_log_le T hT, h_err,
          sum_padicValNat_mul_log_le T hT (a := D.chosenGroupOrder) le_rfl,
          (isNegligible_padicValNat_card_stdClasses D).sum_mul_log_le T hT]
    _ ≤ D.denominatorBudget := D.le_of_hasLogBound

/-- The common integer gives a weighted local charge with the required total logarithm. -/
private theorem sum_oddColumnCost_mul_log_le {P : Parameters kBase} (D : Data P) {X : ℕ}
    (hX_log : log X ≤ D.b) (T : Finset ℕ) (hT : ∀ l ∈ T, l.Prime) :
    ∑ l ∈ T, ((D.t * padicValNat l X : ℕ) : ℝ) * log l ≤ D.t * D.b := by
  simp only [Nat.cast_mul, mul_assoc, ← mul_sum]
  exact mul_le_mul_of_nonneg_left ((sum_padicValNat_mul_log_le T hT le_rfl).trans hX_log)
    (Nat.cast_nonneg _)

/-- The number `clearingBound D X l` is the bound for the exponent of `l` in the denominator of a
projection to lifts, per dimension and per unit of rank of the source, for an odd-class bound `X`
with `log X ≤ D.b`. Summed over a finite set `T` of primes `l` with weights `log l`, the clearing
bounds and the `l`-adic valuations of the class number of `U(1)` at level `D.chosenLevel` are at
most `D.denominatorBudget = D.errorUnit / (m k)`. -/
lemma New.Selmer.sum_clearingBound_add_padicValNat_le {P : Parameters kBase} (D : Data P) {X : ℕ}
    (hX_log : log X ≤ D.b) (T : Finset ℕ) (hT : ∀ l ∈ T, l.Prime) :
    ∑ l ∈ T, (clearingBound D X l * log l +
      padicValNat l (Nat.card (StdClasses (n := Unit) D.chosenLevel)) * log l) ≤
        D.denominatorBudget :=
  sum_clearingBoundAtCost_add_padicValNat_le D _ T hT (sum_oddColumnCost_mul_log_le D hX_log T hT)

/-- A descent pair `O` consists of the data of a theta lift from a hermitian space `W` to one of
rank `#n`: a finite set of level places, a character of `U(1)` with its weight and tame part, and
the weight of the forms. Here `W` has rank one (index type `Unit`), and `O.ChosenIndex` indexes the
chosen places of `O`. The label of each chosen place, a polynomial over its residue field, is taken
to be `X - 1`. Then the trivial `ℓ`-adic representation of rank one satisfies `IsRepOfType`: it is
conjugate self-dual with the parameter `1`, meets the local conditions of `IsConjSelfDualOfLevel` at
all finite places (the level is `∅`) with the single jump `0` at each embedding of `D.E` in `ℂ`, and
inertia at each chosen place acts through the root of the label. -/
lemma New.Selmer.isRepOfType_one {P : Parameters kBase} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] {n : Type} [Fintype n] (O : DescentPair D.E Unit n) :
    IsRepOfType O (Fintype.card Unit) (fun _ : D.E →+* ℂ ↦ {0})
      (fun _ : O.ChosenIndex ↦ Polynomial.X - 1) ∅ (1 : GalRep ℓ D.E Unit) := by
  -- the local clauses are those of the trivial character
  have h_loc (A : ClosurePlace) : IsFiniteTypeAt (1 : GalRep ℓ D.E Unit) A ∧
      HasJumpsAt (1 : GalRep ℓ D.E Unit) A (fun _ : D.E →+* ℂ ↦ {0}) ∧
      ∀ s : AbsGal D, PolyKillsAt (1 : GalRep ℓ D.E Unit) A s (Polynomial.X - 1) := by
    simpa using
      localConditions_char_of_finite_image_inertia (E := D.E) (A := A) (μ := 1) (m := Unit)
        continuous_one (by simp)
  choose h_finite h_jumps h_kills using h_loc
  refine
    { continuous := continuous_one
      nondeg := by simp +contextual [IsTraceNondeg, Matrix.trace, ← Matrix.ext_iff]
      trace_conj := by simp
      local_conditions v _ A _ :=
        ⟨h_finite A, h_jumps A, fun _ ↦ isGoodAt_iff.2 ⟨h_finite A, fun s _ ↦ h_kills A s⟩⟩
      labelled i A s a _ := ?_ }
  -- the only root of the label `X - 1` is `1`
  rw [← C_1, aroots_X_sub_C]
  simpa using h_kills A s

/-- A critical pair `(ν, z)` is a main pair for an index `1 ≤ j ≤ m` if `m < z ≤ r`, the tame part
of `ν` is `D.chiMLocal ^ j`, and the weight `-c` of `ν` has `w + r - t ≤ c ≤ w` at each infinite
place, for `w = D.liftWeight j`. Here `m` is the number of lifts, `r = D.r`, `t = D.t`, and
`D.chiMLocal` is the fixed family of residue characters that is trivial off the chosen places. The
data `lValueData` describe the theta lift of `ν`, untwisted, from `U(1)` to `U(2 z)`. Then there is
an `ℓ`-adic representation `T` of rank one that is a main summand (`IsMainSummand`) for this lift
and the constant system `1` of Hecke eigenvalues: `T` satisfies `IsMainSummandLike`, and for every
twist of the lift the Galois representations attached to lifted eigenforms have, up to
normalisation, the trace of the twisted `T` plus a string of characters. -/
lemma New.Selmer.exists_isMainSummand_mainPair {P : Parameters kBase} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    {ι : PadicIso ℓ} (p : {p : D.CriticalPair × D.LiftIndex // p.1.IsMainPair p.2}) :
    ∃ T : GalRep ℓ D.E Unit,
      IsMainSummand (p.val.1.lValueData p.prop.hasLiftRank (1 : D.Twist)).descentPair 1 T := by
  obtain ⟨⟨q, j⟩, hq : q.IsMainPair j⟩ := p
  -- the main summand comes from the trivial representation, whose only jump is `0`
  refine exists_isMainSummand_of_isRepOfType ι (isLiftSetting_mainPair 1 hq) 1 (fun _ ↦ {0}) 1
    (isRepOfType_one _) (by simp) ?_
  -- the shifted jump is that of `isMainSummandWeights_mainPair`
  obtain ⟨h_card, hz_large⟩ : Fintype.card (RankOneIndex q.z) = 2 * q.z ∧ 2 ≤ q.z :=
    hq.hasLiftRank
  have h_weight (v : D.Φ) : q.negWeight v - q.z + 2 * q.z / 2 = q.negWeight v := by
    grind [q.le_negWeight v]
  have h_shift : ((1 : ℕ) - (2 * q.z - 1 : ℕ) : ℤ) / 2 = 1 - q.z := by omega
  have h_jump (s c z : ℤ) : 0 - (1 - z - s * -c) = z - 1 - s * c := by ring
  simpa only [DescentPair.rankDiff, Fintype.card_unit, h_card, h_weight, h_shift,
    Multiset.map_singleton, h_jump] using isMainSummandWeights_mainPair hq

/-- **Splitting, pairs of rank `r`.** Let `ϑ` be a twist and `1 ≤ j ≤ m`. The map `D.goodLift ϑ j`
is the theta lift, for the data `D.descentPair ϑ j`, of the good forms on the rank `r` space
`W_j = D.spaceW j`; good forms have principal level at the chosen places and lie in the image of the
idempotent `D.e₀`. Its range, the space of lifts, is spanned by its forms `y` with two properties.
* There is a tuple `c` of labels, one polynomial over the residue field at each chosen place, that
  satisfies `IsLiftSetting`: each label has degree `r`, some label over each level prime is
  primitive, and no twisted label has the root `1`. The form `y` lies in the image of the idempotent
  of `c` (`typeProjection`), which is contained in that of `D.e₀`.
* There is a system `q (w, i)` of Hecke eigenvalues, one for each finite place `w` and number `i` of
  the Hecke operator, that occurs in a good form on `W_m`, such that at the split places outside the
  level the Hecke polynomial of `y` is that of a lift of `q`. -/
theorem New.Selmer.range_goodLift_le_span_hasLiftHeckePolynomial {P : Parameters kBase} {D : Data P}
    (j : D.LiftIndex) (ϑ : D.Twist) :
    (D.goodLift ϑ j).range ≤ span ℂ {y ∈ (D.goodLift ϑ j).range |
      (∃ c : ∀ i : (D.descentPair ϑ j).ChosenIndex,
        (ResField ((D.descentPair ϑ j).chosenPlace i))[X],
        y ∈ (typeProjection (D.descentPair ϑ j) c).range ∧
        IsLiftSetting (D.descentPair ϑ j) c ϑ ∧
        (typeProjection (D.descentPair ϑ j) c).range ≤
          ((D.descentPair ϑ j).groupAlgAction D.e₀).range) ∧
      ∃ q : FinPlace D.E × ℕ → ℂ,
        D.goodForms (D.spaceW D.m) ⊓ D.eigenPart (D.spaceW D.m) q ≠ ⊥ ∧
        (D.descentPair ϑ j).HasLiftHeckePolynomial y fun (w : FinPlace D.E) (i : ℕ) ↦
          q (w, i)} := by
  -- the space of lifts is spanned by the lifts of good eigenforms `y` on `W_j`
  refine D.range_goodLift_le fun q y hy c hc hy_c ↦ ?_
  obtain rfl | hy_ne := eq_or_ne y 0
  · simp
  -- the eigensystem `q` of `y` also occurs on `W_m`
  let jmax : D.LiftIndex := ⟨D.m, D.nat_le_of_hasLogBound, le_rfl⟩
  have hq : D.goodForms (D.spaceW D.m) ⊓ D.eigenPart (D.spaceW D.m) q ≠ ⊥ := fun h_bot ↦
    hy_ne ((D.goodForms_inf_eigenPart_eq_bot_of_eq_bot (D.spaceW j) (D.spaceW jmax) h_bot).le hy)
  obtain ⟨hy_good : y ∈ D.goodForms (D.spaceW j), hy_eigen : y ∈ D.eigenPart (D.spaceW j) q⟩ := hy
  have h_range : D.singleLift ϑ j y ∈ (D.goodLift ϑ j).range := ⟨⟨y, hy_good⟩, rfl⟩
  have h_lifts : (D.descentPair ϑ j).HasLiftHeckePolynomial (D.singleLift ϑ j y) fun w i ↦
    q (w, i) :=
    D.hasLiftHeckePolynomial_singleLift _ hy_eigen
  exact subset_span ⟨h_range, ⟨c, hy_c, isLiftSetting_descentPair D ϑ j hc,
    D.range_tupleIdem_le hc⟩,
    q, hq, h_lifts⟩

/-- **The twisting theorem for two families of main summands.** Let `ℓ` be a prime,
`ι : ℂ ≃ ℚ̄_ℓ`, and `e = twistError ℓ D = (4 f + 3) r v_ℓ(D.chosenGroupOrder) + 2 ^ (-ℓ)`, where
`f` is the number of infinite places of `D.E` and `D.chosenGroupOrder` the order of a product of
general linear groups over residue fields. Let `R a` and `R₁ b` be finitely many Galois
representations of rank `r` and one, each satisfying the conditions `IsMainSummandLike` on main
summands for some self-duality parameter `t` and some multisets `J` of Hodge–Tate jumps. There is a
twist `τ`, whose tame part has nontrivial powers up to `m` at each place of its modulus
(`MFoldTwist`), such that each power `ϑ = τ ^ j`, `1 ≤ j ≤ m`, has the following properties, where
`ψ = ϑ.invAvatar` is the `ℓ`-adic Galois character of `ϑ⁻¹`.
* The modulus `ϑ.Q` is auxiliary for the places dividing `ℓ p₀ p₁ N`, for the two level primes
  `p₀, p₁` and the level `N` (`badPlaces`): its places have prime norm, avoid these places and
  their conjugates, and no two are conjugate. The character `ψ` comes from the norm-one torus, and
  the valuations of `ψ σ - 1`, for tame generators `σ` at the places of `ϑ.Q`, sum to at most `e`
  (`IsAuxTwist`).
* For each given representation, some Galois element `γ` acts on a lattice in its twist by `ψ` as a
  scalar `ζ`, and the crystalline Selmer group of that lattice with coefficients in `Frac O / O`
  has length at most `e`, normalised so that `O / ℓ` has length one, for all large coefficient
  rings `O` (`HasDivisibleSelmerLengthLe`).
* For each pair `p = (ν, z)` ramified exactly at the chosen places and each sign `s`, the inverse of
  `p.ratio ϑ s = |L(z, (ν ϑ ^ s)⁻¹)| / |L(z, ν⁻¹)|`, a ratio of partial `L`-values, has norm at most
  `ℓ ^ e` at `ι`. -/
lemma New.Selmer.exists_mFoldTwist_selmerLengthLe_inv_ratio_le {P : Parameters kBase} (D : Data P)
    (h_div : P.HasStandardDataIntegrality D.src) {ℓ : ℕ}
    [ThePrime ℓ] (ι : PadicIso ℓ) {A B : Type} [Finite A] [Finite B]
    {R : A → GalRep ℓ D.E D.RowIndex} {R₁ : B → GalRep ℓ D.E Unit}
    (hR : ∀ a : A, ∃ (t : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ), IsMainSummandLike D t J (R a))
    (hR₁ : ∀ b : B, ∃ (t : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ), IsMainSummandLike D t J (R₁ b)) :
    ∃ τ : D.MFoldTwist, ∀ j : D.LiftIndex,
      let ϑ : D.Twist := τ.powTwist j
      IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar (twistError ℓ D) ∧
      (∀ a : A, ∃ (γ : AbsGal D) (ζ : intQpBar ℓ),
        HasDivisibleSelmerLengthLe ϑ.invAvatar (R a) ϑ.Q γ ζ (twistError ℓ D)) ∧
      (∀ b : B, ∃ (γ : AbsGal D) (ζ : intQpBar ℓ),
        HasDivisibleSelmerLengthLe ϑ.invAvatar (R₁ b) ϑ.Q γ ζ (twistError ℓ D)) ∧
      ∀ (p : D.CriticalPair) (s : ℤˣ), p.IsRamified →
        ‖ι.ιℓ (p.ratio ϑ s)⁻¹‖ ≤ exp (twistError ℓ D * log ℓ) := by
  -- join the families over `A ⊕ B`; `SummandCoordIndex` is the index type `D.RowIndex` on the left
  -- summand and `Unit` on the right
  let r (i : A ⊕ B) : Type := SummandCoordIndex D.RowIndex (t := 1) (i.getRight?.map 0)
  let S : ∀ i : A ⊕ B, GalRep ℓ D.E (r i)
    | .inl a => R a
    | .inr b => R₁ b
  have hS : ∀ i : A ⊕ B, ∃ (t : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ), IsMainSummandLike D t J (S i) :=
    Sum.forall.2 ⟨hR, hR₁⟩
  obtain ⟨τ, hτ⟩ := exists_mFoldTwist_hasDivisibleSelmerLengthLe D h_div ℓ ι hS
  refine ⟨τ, fun j ↦ ?_⟩
  obtain ⟨h_aux, h_divisible, h_ratio⟩ := hτ j
  exact ⟨h_aux, fun a ↦ h_divisible (.inl a), fun b ↦ h_divisible (.inr b),
    fun p s hp ↦ norm_inv_le_exp_of_ellVal_le (h_ratio p s hp)⟩

/-- **Denominator for the space of lifts.** Let the modulus of the twist `ϑ` be auxiliary and its
ramification at most `twistError ℓ D` (`IsAuxTwist`). Suppose that every Hecke eigensystem `q` of
good forms on `W_m = D.spaceW D.m` has a main summand for the `j`-th descent pair of the trivial
twist `TameChar.one`. That is, there is a Galois representation `R` giving the traces attached to
all twisted lifts of `q` (`IsMainSummand`), and the twist of `R` by `ϑ⁻¹` has a short Selmer group
with divisible coefficients. Let `Z = (D.goodLift ϑ j).range` be the space of lifts for `ϑ` and `j`,
and let `r` be the size of `D.RowIndex`, the rank of `W_m`. Then some operator with determinant of
norm at least `ℓ ^ (-(dim Z · r · clearingBoundAtCost D b ℓ))` clears the denominators of the projection to
`Z` on integral forms orthogonal to the false lifts for the idempotent `D.e₀` of the good forms
(`DenominatorLe`). -/
lemma New.Selmer.denominatorLe_range_goodLift {P : Parameters kBase} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    (ι : PadicIso ℓ) {ϑ : D.Twist} (j : D.LiftIndex)
    (h_aux : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar (twistError ℓ D))
    (h_summand : ∀ q : FinPlace D.E × ℕ → ℂ,
      D.goodForms (D.spaceW D.m) ⊓ D.eigenPart (D.spaceW D.m) q ≠ ⊥ →
      ∃ R : GalRep ℓ D.E D.RowIndex,
        IsMainSummand (D.descentPair TameChar.one j) (fun (w : FinPlace D.E) (i : ℕ) ↦ q (w, i)) R ∧
        ∃ (γ : AbsGal D) (ζ : intQpBar ℓ),
          HasDivisibleSelmerLengthLe ϑ.invAvatar R ϑ.Q γ ζ (twistError ℓ D))
    {b : ℕ} (hX_odd : OddColumnCostLe D ℓ b) :
    DenominatorLe ι.ιℓ (D.descentPair ϑ j) D.e₀ (D.goodLift ϑ j).range
      (clearingBoundAtCost D b ℓ * log ℓ) := by
  have h_char : (D.descentPair ϑ j).u1Char = (D.descentPair TameChar.one j).u1Char *
    ϑ.toAutChar := by
    simp [descentPair, liftChar, toAutChar_one_and_toTwist_one_and_Q_one]
  refine denominatorLe_clearingBound ι ϑ h_aux
    ((range_goodLift_le_span_hasLiftHeckePolynomial j ϑ).trans (span_mono ?_)) hX_odd
  rintro y ⟨h_mem, h_labels, q, hq, h_lifts⟩
  obtain ⟨R, hR, h_selmer⟩ := h_summand q hq
  -- `y` is a lift generator, with the system `q` and the main summand `R`
  exact ⟨h_mem, h_labels, _, h_lifts, R, D.descentPair TameChar.one j, hR, h_char, h_selmer⟩

/-- **Denominator for the line of a main pair.** Let the modulus of the twist `ϑ` be auxiliary and
its ramification at most `twistError ℓ D` (`IsAuxTwist`). Let `p = (ν, z)` be a main pair for `j`
(`IsMainPair`), with `lValueData` the data of the theta lift of `ν ϑ` from `U(1)` to `U(2 z)` and
`trivialLift` the lifted form. Let `R` be a main summand for the untwisted lift and the trivial
eigensystem whose twist by `ϑ⁻¹` has a short Selmer group with divisible coefficients. Then for any
joint odd-column bound `b`, an operator with determinant of norm at least `ℓ ^ (-clearingBoundAtCost D b ℓ)`
clears the denominators of the projection to the line of `trivialLift` on integral forms orthogonal
to the false lifts for the idempotent of the labels `X - 1` at the chosen places
(`DenominatorLe`). -/
lemma New.Selmer.denominatorLe_span_trivialLift {P : Parameters kBase} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    (ι : PadicIso ℓ) {ϑ : D.Twist} {p : D.CriticalPair} {j : ℕ} (hp : p.IsMainPair j)
    (h_aux : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar (twistError ℓ D)) {R : GalRep ℓ D.E Unit}
    (hR : IsMainSummand (p.lValueData hp.hasLiftRank (1 : D.Twist)).descentPair 1 R)
    (h_selmer : ∃ (γ : AbsGal D) (ζ : intQpBar ℓ),
      HasDivisibleSelmerLengthLe ϑ.invAvatar R ϑ.Q γ ζ (twistError ℓ D))
    {b : ℕ} (hX_odd : OddColumnCostLe D ℓ b) :
    open scoped Classical in
    DenominatorLe ι.ιℓ (p.lValueData hp.hasLiftRank ϑ).descentPair
      (tupleIdem Unit fun _ : (p.lValueData hp.hasLiftRank ϑ).descentPair.ChosenIndex ↦
        Polynomial.X - 1)
      (ℂ ∙ (p.lValueData hp.hasLiftRank ϑ).trivialLift) (clearingBoundAtCost D b ℓ * log ℓ) := by
  have h_char : (p.lValueData hp.hasLiftRank ϑ).descentPair.u1Char =
      (p.lValueData hp.hasLiftRank (1 : D.Twist)).descentPair.u1Char * ϑ.toAutChar := by
    simp [toAutChar_one_and_toTwist_one_and_Q_one]
  refine denominatorLe_clearingBound ι ϑ h_aux (span_mono (Set.singleton_subset_iff.2 ?_)) hX_odd
  -- `trivialLift` has the labels `X - 1` and lifts the eigensystem `1`
  refine ⟨mem_span_singleton_self _, ⟨fun _ ↦ Polynomial.X - 1, ?_, isLiftSetting_mainPair ϑ hp,
    le_rfl⟩,
    1, LValueData.hasLiftHeckePolynomial_trivialLift _, R, _, hR, h_char, h_selmer⟩
  -- `convert`, as the two `DecidableEq` instances on the index type agree only propositionally
  convert trivialLift_mem_range_typeProjection ϑ hp

/-- Inputs at a particular selected twist and reading, before applying the joint Ribet
bound. The row and line fields specify the short twisted lattices on the actual powered
twist. Both denominator operators and the stabilizer charge are derived from these fields. -/
structure New.Selmer.SelectedTwistRibetInputs {P : Parameters kBase} (D : Data P)
    {ℓ : ℕ} [ThePrime ℓ] (ι : PadicIso ℓ) (τ : D.MFoldTwist) : Prop where
  /-- The powered twist is auxiliary with the selected tame allowance. -/
  auxiliary (j : D.LiftIndex) :
    IsAuxTwist (badPlaces D ℓ) (τ.powTwist j).Q (τ.powTwist j).invAvatar (twistError ℓ D)
  /-- A short twisted lattice for each occupied good-source system. -/
  row (j : D.LiftIndex) (q : FinPlace D.E × ℕ → ℂ)
      (hq : D.goodForms (D.spaceW D.m) ⊓ D.eigenPart (D.spaceW D.m) q ≠ ⊥) :
    ∃ R : GalRep ℓ D.E D.RowIndex,
      IsMainSummand (D.descentPair TameChar.one j) (fun w i ↦ q (w, i)) R ∧
      ∃ (γ : AbsGal D) (ζ : intQpBar ℓ),
        HasDivisibleSelmerLengthLe (τ.powTwist j).invAvatar R (τ.powTwist j).Q γ ζ (twistError ℓ D)
  /-- A short rank-one twisted lattice for each main pair. -/
  line (j : D.LiftIndex) (p : D.CriticalPair) (hp : p.IsMainPair j) :
    ∃ R : GalRep ℓ D.E Unit,
      IsMainSummand (p.lValueData hp.hasLiftRank (1 : D.Twist)).descentPair 1 R ∧
      ∃ (γ : AbsGal D) (ζ : intQpBar ℓ),
        HasDivisibleSelmerLengthLe (τ.powTwist j).invAvatar R (τ.powTwist j).Q γ ζ (twistError ℓ D)
  /-- The inverse ratio bound in each of the two sign directions. -/
  ratio (j : D.LiftIndex) (p : D.CriticalPair) (s : ℤˣ) (hp : p.IsRamified) :
    ‖ι.ιℓ (p.ratio (τ.powTwist j) s)⁻¹‖ ≤ exp (twistError ℓ D * log ℓ)

/-- Select one twist simultaneously for the row systems, the rank-one main pairs and both
signed analytic estimates. The odd-class bound first enters after this selection. -/
theorem New.Selmer.exists_selectedTwistRibetInputs {P : Parameters kBase} (D : Data P)
    (h_div : P.HasStandardDataIntegrality D.src) {ℓ : ℕ} [ThePrime ℓ] (ι : PadicIso ℓ) :
    ∃ τ : D.MFoldTwist, SelectedTwistRibetInputs D ι τ := by
  let systems : Set (FinPlace D.E × ℕ → ℂ) :=
    {q | D.goodForms (D.spaceW D.m) ⊓ D.eigenPart (D.spaceW D.m) q ≠ ⊥}
  have : Finite systems := D.finite_setOf_inf_eigenPart_ne_bot _ _
  have h_summands (a : D.LiftIndex × systems) : ∃ T : GalRep ℓ D.E D.RowIndex,
      IsMainSummand (D.descentPair TameChar.one a.1) (fun w i ↦ a.2.val (w, i)) T :=
    exists_isMainSummand_descentPair ι a.2.prop a.1
  choose R hR using h_summands
  choose R₁ hR₁ using exists_isMainSummand_mainPair (D := D) (ι := ι)
  obtain ⟨τ, hτ⟩ := exists_mFoldTwist_selmerLengthLe_inv_ratio_le D h_div ι (R := R) (R₁ := R₁)
    (fun a ↦ ⟨_, (hR a).left⟩) (fun b ↦ ⟨_, (hR₁ b).left⟩)
  choose h_aux h_selmer h_selmer₁ h_ratio using hτ
  refine ⟨τ, h_aux, fun j q hq ↦ ?_, fun j p hp ↦ ?_, h_ratio⟩
  · exact ⟨R (j, ⟨q, hq⟩), hR (j, ⟨q, hq⟩), h_selmer j (j, ⟨q, hq⟩)⟩
  · exact ⟨R₁ ⟨(p, j), hp⟩, hR₁ ⟨(p, j), hp⟩, h_selmer₁ j ⟨(p, j), hp⟩⟩

/-- The primewise analytic, projection and line estimates, indexed by the specified family. -/
def New.Data.HasSelectedEnvelopes {P : Parameters kBase} (D : Data P)
    (θ : PrimePadicIso → D.MFoldTwist) (e_rat γ_main γ_pair : ℕ → ℝ) : Prop :=
  (∀ κ : PrimePadicIso, Nat.Coprime κ.1 (θ κ).normQ) ∧
  (∀ T : Finset ℕ, (∀ ℓ ∈ T, ℓ.Prime) → ∑ ℓ ∈ T, e_rat ℓ * log ℓ ≤ D.x₁) ∧
  (∀ (κ : PrimePadicIso) (j : D.LiftIndex) (p : D.CriticalPair) (s : ℤˣ), p.IsRamified →
    ‖κ.2 (p.ratio ((θ κ).powTwist j) s)⁻¹‖ ≤ exp (e_rat κ.1 * log (κ.1 : ℕ))) ∧
  (∀ T : Finset ℕ, (∀ ℓ ∈ T, ℓ.Prime) →
    ∑ ℓ ∈ T, max (γ_main ℓ) (γ_pair ℓ +
      padicValNat ℓ (Nat.card (StdClasses (n := Unit) D.chosenLevel)) * log ℓ) ≤
      D.denominatorBudget) ∧
  (∀ (κ : PrimePadicIso) (j : D.LiftIndex),
    DenominatorLe κ.2 (D.descentPair ((θ κ).powTwist j) j) D.e₀
      (D.goodLift ((θ κ).powTwist j) j).range (γ_main κ.1)) ∧
  (∀ (κ : PrimePadicIso) (j : D.LiftIndex) (p : D.CriticalPair) (hp : p.IsMainPair j),
    open scoped Classical in
    DenominatorLe κ.2 (p.lValueData hp.hasLiftRank ((θ κ).powTwist j)).descentPair
      (tupleIdem Unit fun _ :
        (p.lValueData hp.hasLiftRank ((θ κ).powTwist j)).descentPair.ChosenIndex ↦
        Polynomial.X - 1)
      (ℂ ∙ (p.lValueData hp.hasLiftRank ((θ κ).powTwist j)).trivialLift) (γ_pair κ.1))

/-- **Minimal exact selected-family consumer inputs (`selected-family-consumer-audit.md` §§2–4):**
records strictly what `New.Data.IsRegularFamily` consumes at each reading `κ : PrimePadicIso`:
a reading-dependent `m`-fold twist `θ κ` coprime to `κ.1`, a primewise ratio envelope `e_rat`
summing to at most `D.x₁`, and primewise clearing envelopes `γ_main`, `γ_pair` for the raised-level
projection `D.goodLift` and main-pair lines `trivialLift` whose combined maximum sums to at most
`D.denominatorBudget`. No finite-range, conductor, candidate-count, field-degree, or raised-level
mixed-constituent bound is requested. -/
structure New.Data.SelectedFamilyConsumerInputs {P : Parameters kBase} (D : Data P) : Prop where
  /-- Reading-dependent choice of `m`-fold twist `θ κ` (`∀ κ ∃ τ`). -/
  exists_selected :
    ∃ (θ : PrimePadicIso → D.MFoldTwist) (e_rat γ_main γ_pair : ℕ → ℝ),
      (∀ κ : PrimePadicIso, Nat.Coprime κ.1 (θ κ).normQ) ∧
      (∀ T : Finset ℕ, (∀ ℓ ∈ T, ℓ.Prime) → ∑ ℓ ∈ T, e_rat ℓ * log ℓ ≤ D.x₁) ∧
      (∀ (κ : PrimePadicIso) (j : D.LiftIndex) (p : D.CriticalPair) (s : ℤˣ), p.IsRamified →
        ‖κ.2 (p.ratio ((θ κ).powTwist j) s)⁻¹‖ ≤ exp (e_rat κ.1 * log (κ.1 : ℕ))) ∧
      (∀ T : Finset ℕ, (∀ ℓ ∈ T, ℓ.Prime) →
        ∑ ℓ ∈ T, max (γ_main ℓ) (γ_pair ℓ +
          padicValNat ℓ (Nat.card (StdClasses (n := Unit) D.chosenLevel)) * log ℓ) ≤
          D.denominatorBudget) ∧
      (∀ (κ : PrimePadicIso) (j : D.LiftIndex),
        DenominatorLe κ.2 (D.descentPair ((θ κ).powTwist j) j) D.e₀
          (D.goodLift ((θ κ).powTwist j) j).range (γ_main κ.1)) ∧
      (∀ (κ : PrimePadicIso) (j : D.LiftIndex) (p : D.CriticalPair) (hp : p.IsMainPair j),
        open scoped Classical in
        DenominatorLe κ.2 (p.lValueData hp.hasLiftRank ((θ κ).powTwist j)).descentPair
          (tupleIdem Unit fun _ :
            (p.lValueData hp.hasLiftRank ((θ κ).powTwist j)).descentPair.ChosenIndex ↦
            Polynomial.X - 1)
          (ℂ ∙ (p.lValueData hp.hasLiftRank ((θ κ).powTwist j)).trivialLift) (γ_pair κ.1))

/-- The envelope proof preserves the twist at every reading. -/
theorem New.Data.HasSelectedEnvelopes.isRegularFamily {P : Parameters kBase} {D : Data P}
    {θ : PrimePadicIso → D.MFoldTwist} {e_rat γ_main γ_pair : ℕ → ℝ}
    (h : D.HasSelectedEnvelopes θ e_rat γ_main γ_pair) : D.IsRegularFamily θ := by
  obtain ⟨h_cop, h_rat_sum, h_rat_pt, h_den_sum, h_main, h_pair⟩ := h
  let γ (ℓ : ℕ) : ℝ :=
    max (γ_main ℓ)
      (γ_pair ℓ + padicValNat ℓ (Nat.card (StdClasses (n := Unit) D.chosenLevel)) * log ℓ)
  have h_free : ∀ g : Gf D.E Unit, classAut stdRatPoints D.chosenLevel g = ⊥ :=
    D.classAut_eq_bot_of_le_chosenLevel le_rfl
      (Fintype.card_unit.trans_le D.nat_le_of_hasLogBound)
  refine
    { coprime := h_cop
      height_le j p s hp := HeightLe.of_le h_rat_sum fun κ ↦ h_rat_pt κ j p s hp
      exists_denominator_bound j := ⟨γ, h_den_sum, fun κ ↦ ⟨?_, fun p hp Ξ Ξ' hΞ hΞ' ↦ ?_⟩⟩ }
  · exact (h_main κ j).clearsProjection (le_max_left _ _)
  · have h_le : γ_pair κ.1 +
        padicValNat κ.1 (Nat.card (StdClasses (n := Unit) D.chosenLevel)) * log (κ.1 : ℕ) ≤
        γ κ.1 := le_max_right _ _
    have h_line := h_pair κ j p hp
    have h_inner := h_line.norm_inner_starProjection_le _ h_free hΞ.1 hΞ'
    exact h_inner.trans (Real.exp_le_exp.2 h_le)

/-- **Consumer composition (`selected-family-consumer-audit.md` §3):**
`SelectedFamilyConsumerInputs D` directly produces `∃ θ, D.IsRegularFamily θ` with zero extra
conductor, candidate-count, or coefficient-degree charge. -/
theorem New.Data.SelectedFamilyConsumerInputs.exists_isRegularFamily {P : Parameters kBase}
    {D : Data P} (h : D.SelectedFamilyConsumerInputs) :
    ∃ θ : PrimePadicIso → D.MFoldTwist, D.IsRegularFamily θ := by
  obtain ⟨θ, e, γ, γ', hθ⟩ := h.exists_selected
  exact ⟨θ, HasSelectedEnvelopes.isRegularFamily (e_rat := e) (γ_main := γ) (γ_pair := γ') hθ⟩

/-- From short selected Selmer lattices to both native clearing estimates. Each invocation
of the denominator theorem uses the common element of `ribet_columns` on the full raised family:
there is no auxiliary cutoff across the selected systems. -/
theorem New.Data.selectedEnvelopes_of_jointOddCosts {P : Parameters kBase} (D : Data P)
    (θ : PrimePadicIso → D.MFoldTwist) (hθ : ∀ κ : PrimePadicIso, letI : ThePrime κ.1 := ⟨⟩
      SelectedTwistRibetInputs D ⟨κ.2⟩ (θ κ))
    {cost : ℕ → ℕ}
    (hcost : ∀ T : Finset ℕ, (∀ ℓ ∈ T, ℓ.Prime) →
      ∑ ℓ ∈ T, (cost ℓ : ℝ) * log ℓ ≤ D.t * D.b)
    (hX_odd : ∀ (ℓ : ℕ) [ThePrime ℓ], OddColumnCostLe D ℓ (cost ℓ)) :
    D.HasSelectedEnvelopes θ (fun ℓ ↦ twistError ℓ D)
      (fun ℓ ↦ clearingBoundAtCost D (cost ℓ) ℓ * log ℓ) (fun ℓ ↦ clearingBoundAtCost D (cost ℓ) ℓ * log ℓ) := by
  refine ⟨fun κ ↦ ?_, fun T hT ↦ ((isNegligible_twistError D).sum_mul_log_le T hT).trans
    D.le_of_hasLogBound, ?_, ?_, fun κ j ↦ ?_, fun κ j p hp ↦ ?_⟩
  · let : ThePrime κ.1 := ⟨⟩
    obtain ⟨h_auxiliary, -⟩ := (hθ κ).auxiliary ⟨1, le_rfl, D.nat_le_of_hasLogBound⟩
    exact (coprime_prod_q_of_isAuxiliary h_auxiliary).left
  · intro κ
    let : ThePrime κ.1 := ⟨⟩
    exact (hθ κ).ratio
  · intro T hT
    have h_max (ℓ : ℕ) :
        max (clearingBoundAtCost D (cost ℓ) ℓ * log ℓ)
          (clearingBoundAtCost D (cost ℓ) ℓ * log ℓ +
            padicValNat ℓ (Nat.card (StdClasses (n := Unit) D.chosenLevel)) * log ℓ) =
          clearingBoundAtCost D (cost ℓ) ℓ * log ℓ +
            padicValNat ℓ (Nat.card (StdClasses (n := Unit) D.chosenLevel)) * log ℓ :=
      max_eq_right (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg ℓ)))
    simp_rw [h_max]
    exact sum_clearingBoundAtCost_add_padicValNat_le D cost T hT (hcost T hT)
  · let : ThePrime κ.1 := ⟨⟩
    exact denominatorLe_range_goodLift ⟨κ.2⟩ j ((hθ κ).auxiliary j) ((hθ κ).row j) (hX_odd κ.1)
  · let : ThePrime κ.1 := ⟨⟩
    obtain ⟨R, hR, h_sel⟩ := (hθ κ).line j p hp
    exact denominatorLe_span_trivialLift ⟨κ.2⟩ hp ((hθ κ).auxiliary j) hR h_sel (hX_odd κ.1)

/-- The per-column integer allowance is a particular joint primewise charge. -/
theorem New.Data.selectedEnvelopes_of_ribet_columns {P : Parameters kBase} (D : Data P)
    (θ : PrimePadicIso → D.MFoldTwist) (hθ : ∀ κ : PrimePadicIso, letI : ThePrime κ.1 := ⟨⟩
      SelectedTwistRibetInputs D ⟨κ.2⟩ (θ κ))
    {X : ℕ} (hX_log : log X ≤ D.b)
    (hX_odd : ∀ (ℓ : ℕ) [ThePrime ℓ], OddColumnBudget D ℓ X) :
    D.HasSelectedEnvelopes θ (fun ℓ ↦ twistError ℓ D)
      (fun ℓ ↦ clearingBound D X ℓ * log ℓ) (fun ℓ ↦ clearingBound D X ℓ * log ℓ) :=
  D.selectedEnvelopes_of_jointOddCosts θ hθ (sum_oddColumnCost_mul_log_le D hX_log) hX_odd

/-- Regularity of the specified family from the joint Ribet estimates on its powers. -/
theorem New.Data.isRegularFamily_selectedTwists_of_ribet_columns {P : Parameters kBase} (D : Data P)
    (θ : PrimePadicIso → D.MFoldTwist) (hθ : ∀ κ : PrimePadicIso, letI : ThePrime κ.1 := ⟨⟩
      SelectedTwistRibetInputs D ⟨κ.2⟩ (θ κ))
    {X : ℕ} (hX_log : log X ≤ D.b)
    (hX_odd : ∀ (ℓ : ℕ) [ThePrime ℓ], OddColumnBudget D ℓ X) :
    D.IsRegularFamily θ :=
  (D.selectedEnvelopes_of_ribet_columns θ hθ hX_log hX_odd).isRegularFamily

private theorem exists_selectedRibetFamily {P : Parameters kBase} (D : Data P)
    (h_div : P.HasStandardDataIntegrality D.src) :
    ∃ θ : PrimePadicIso → D.MFoldTwist, ∀ κ : PrimePadicIso, letI : ThePrime κ.1 := ⟨⟩
      SelectedTwistRibetInputs D ⟨κ.2⟩ (θ κ) := by
  apply Classical.skolem.mp
  intro κ
  let : ThePrime κ.1 := ⟨⟩
  exact exists_selectedTwistRibetInputs D h_div ⟨κ.2⟩

/-- Construct the native selected-family record on the specified twists, with both
projection envelopes charged for the same joint odd-column cost. -/
theorem New.Data.selectedFamilyConsumerInputs_of_fixedRibetFamily {P : Parameters kBase} (D : Data P)
    (θ : PrimePadicIso → D.MFoldTwist) (hθ : ∀ κ : PrimePadicIso, letI : ThePrime κ.1 := ⟨⟩
      SelectedTwistRibetInputs D ⟨κ.2⟩ (θ κ))
    {cost : ℕ → ℕ} (hcost : ∀ T : Finset ℕ, (∀ ℓ ∈ T, ℓ.Prime) →
      ∑ ℓ ∈ T, (cost ℓ : ℝ) * log ℓ ≤ D.t * D.b)
    (h_odd : ∀ (ℓ : ℕ) [ThePrime ℓ],
      ∑ e ∈ range D.t, Module.length ℤ_[ℓ] (shaOdd ℓ D.E ℤ_[ℓ] e (cost ℓ + 1)) ≤ cost ℓ) :
    D.SelectedFamilyConsumerInputs ∧ D.IsRegularFamily θ := by
  have envelopes := D.selectedEnvelopes_of_jointOddCosts θ hθ hcost
    (fun ℓ _ ↦ oddColumnCostLe_iff_base.2 (h_odd ℓ))
  exact ⟨⟨⟨θ, _, _, _, envelopes⟩⟩, envelopes.isRegularFamily⟩

/-- The simultaneous selector from standard integrality fills the same native record. -/
theorem New.Data.selectedFamilyConsumerInputs_of_jointOddCosts {P : Parameters kBase} (D : Data P)
    (h_div : P.HasStandardDataIntegrality D.src) {cost : ℕ → ℕ}
    (hcost : ∀ T : Finset ℕ, (∀ ℓ ∈ T, ℓ.Prime) →
      ∑ ℓ ∈ T, (cost ℓ : ℝ) * log ℓ ≤ D.t * D.b)
    (h_odd : ∀ (ℓ : ℕ) [ThePrime ℓ],
      ∑ e ∈ range D.t, Module.length ℤ_[ℓ] (shaOdd ℓ D.E ℤ_[ℓ] e (cost ℓ + 1)) ≤ cost ℓ) :
    D.SelectedFamilyConsumerInputs := by
  obtain ⟨θ, hθ⟩ := exists_selectedRibetFamily D h_div
  exact (D.selectedFamilyConsumerInputs_of_fixedRibetFamily θ hθ hcost h_odd).1

/-- **Selected-family consumer inputs from an explicit odd-class bound:** for every totally real
`kBase`, `P.HasStandardDataIntegrality D.src` and an odd-class bound `X ≠ 0` with `log X ≤ D.b`
unconditionally supply `D.SelectedFamilyConsumerInputs` (strictly stronger than the superseded
`exists_mFoldTwist_hasDenominatorsLe`, keeping separate `DenominatorLe` witnesses for raised lifts
and main-pair lines). -/
theorem New.Data.selectedFamilyConsumerInputs_of_oddClassBound {P : Parameters kBase} (D : Data P)
    (h_div : P.HasStandardDataIntegrality D.src) {X : ℕ} (hX : X ≠ 0) (hX_log : log X ≤ D.b)
    (hX_odd : ∀ (ℓ : ℕ) [ThePrime ℓ], ∀ᶠ O : CoeffRing ℓ in Filter.atTop, ∀ e < D.t, ∀ ν : ℕ,
      Module.length O (shaOdd ℓ D.E O e ν) ≤ IsDiscreteValuationRing.addVal O X) :
    D.SelectedFamilyConsumerInputs :=
  D.selectedFamilyConsumerInputs_of_jointOddCosts h_div (sum_oddColumnCost_mul_log_le D hX_log)
    fun ℓ _ ↦ oddColumnBudget_iff_base.1 (oddColumnBudget_of_oddClassBound hX (hX_odd ℓ))

/-- Pay the total odd length at each prime exactly once. Any integral charges whose
logarithmic sum fits the selected-family budget suffice. -/
theorem New.exists_isRegularFamily_of_jointOddCosts {P : Parameters kBase} (D : Data P)
    (h_div : P.HasStandardDataIntegrality D.src) {cost : ℕ → ℕ}
    (hcost : ∀ T : Finset ℕ, (∀ ℓ ∈ T, ℓ.Prime) →
      ∑ ℓ ∈ T, (cost ℓ : ℝ) * log ℓ ≤ D.t * D.b)
    (h_odd : ∀ (ℓ : ℕ) [ThePrime ℓ],
      ∑ e ∈ range D.t, Module.length ℤ_[ℓ] (shaOdd ℓ D.E ℤ_[ℓ] e (cost ℓ + 1)) ≤ cost ℓ) :
    ∃ θ : PrimePadicIso → D.MFoldTwist, D.IsRegularFamily θ :=
  (D.selectedFamilyConsumerInputs_of_jointOddCosts h_div hcost h_odd).exists_isRegularFamily

/-- A joint arithmetic order `Y` of logarithm at most `D.t * D.b` pays its
valuation once at each prime. -/
theorem New.exists_isRegularFamily_of_jointOddClassOrder {P : Parameters kBase} (D : Data P)
    (h_div : P.HasStandardDataIntegrality D.src) {Y : ℕ} (hY_log : log Y ≤ D.t * D.b)
    (h_odd : ∀ (ℓ : ℕ) [ThePrime ℓ],
      ∑ e ∈ range D.t, Module.length ℤ_[ℓ] (shaOdd ℓ D.E ℤ_[ℓ] e (padicValNat ℓ Y + 1)) ≤
        padicValNat ℓ Y) :
    ∃ θ : PrimePadicIso → D.MFoldTwist, D.IsRegularFamily θ :=
  exists_isRegularFamily_of_jointOddCosts D h_div
    (fun T hT ↦ (sum_padicValNat_mul_log_le T hT le_rfl).trans hY_log) h_odd

/-- A single odd Selmer length sum over ℤ_ℓ per prime suffices to construct the selected
regular twist family. The depth is the available local budget plus one. -/
theorem New.exists_isRegularFamily_of_baseOddColumnBudget {P : Parameters kBase} (D : Data P)
    (h_div : P.HasStandardDataIntegrality D.src) {X : ℕ} (hX_log : log X ≤ D.b)
    (hX_odd : ∀ (ℓ : ℕ) [ThePrime ℓ], let b := D.t * padicValNat ℓ X
      ∑ e ∈ range D.t, Module.length ℤ_[ℓ] (shaOdd ℓ D.E ℤ_[ℓ] e (b + 1)) ≤ b) :
    ∃ θ : PrimePadicIso → D.MFoldTwist, D.IsRegularFamily θ :=
  exists_isRegularFamily_of_jointOddCosts D h_div (sum_oddColumnCost_mul_log_le D hX_log) hX_odd

/-- A single finite odd-class calculation per prime suffices for the regular family.
The test depth depends only on the available odd allowance and the prime. -/
theorem New.exists_isRegularFamily_of_finiteOddColumnBudget {P : Parameters kBase} (D : Data P)
    (h_div : P.HasStandardDataIntegrality D.src) {X : ℕ} (hX_log : log X ≤ D.b)
    (hX_odd : ∀ (ℓ : ℕ) [ThePrime ℓ], let b := D.t * padicValNat ℓ X
      ∃ᶠ O : CoeffRing ℓ in Filter.atTop,
        ∑ e ∈ range D.t, O.normLength (Module.length O (shaOdd ℓ D.E O e (b + 1))) ≤ b) :
    ∃ θ : PrimePadicIso → D.MFoldTwist, D.IsRegularFamily θ :=
  exists_isRegularFamily_of_baseOddColumnBudget D h_div hX_log fun ℓ _ ↦
    oddColumnBudget_iff_base.1 (oddColumnBudget_iff_at_succ.2 (hX_odd ℓ))

/-- Apply the simultaneous selector before spending the total odd-column budget at each
finite triangle depth. The large coefficient ring may depend on the depth. -/
theorem New.exists_isRegularFamily_of_oddColumnBudget {P : Parameters kBase} (D : Data P)
    (h_div : P.HasStandardDataIntegrality D.src) {X : ℕ} (hX_log : log X ≤ D.b)
    (hX_odd : ∀ (ℓ : ℕ) [ThePrime ℓ], OddColumnBudget D ℓ X) :
    ∃ θ : PrimePadicIso → D.MFoldTwist, D.IsRegularFamily θ :=
  exists_isRegularFamily_of_finiteOddColumnBudget D h_div hX_log
    fun ℓ _ ↦ oddColumnBudget_iff_at_succ.1 (hX_odd ℓ)

/-- **Twists with few congruences from an explicit odd-class bound.** Given any positive integer
`X` with `log X ≤ D.b` whose `ℓ`-adic valuation in large coefficient rings bounds the lengths of
the odd classes `shaOdd ℓ D.E O e ν` for all primes `ℓ`, all `e < D.t`, and all `ν`, the data `D`
have a regular family of `m`-fold twists `θ κ`. (Directly accepts `ERH.Target2_oddClasses` over
any totally real base `k`, via regularity of the selected Ribet family.) -/
lemma New.exists_isRegularFamily_of_oddClassBound {P : Parameters kBase} (D : Data P)
    (h_div : P.HasStandardDataIntegrality D.src) {X : ℕ}
    (hX : X ≠ 0) (hX_log : log X ≤ D.b)
    (hX_odd : ∀ (ℓ : ℕ) [ThePrime ℓ], ∀ᶠ O : CoeffRing ℓ in Filter.atTop, ∀ e < D.t, ∀ ν : ℕ,
      Module.length O (shaOdd ℓ D.E O e ν) ≤ IsDiscreteValuationRing.addVal O X) :
    ∃ θ : PrimePadicIso → D.MFoldTwist, D.IsRegularFamily θ :=
  (D.selectedFamilyConsumerInputs_of_oddClassBound h_div hX hX_log hX_odd).exists_isRegularFamily

/-- **Twists with few congruences at an explicit odd-class exponent `C`** (threshold-free whenever
`C ≤ D.logX`, which holds automatically for every datum `D` when `C ≤ 10 ^ 15`, e.g. `C = 28` at
`k = ℚ`). Twist measures are supplied unconditionally over every totally real `kBase` by
`New.Data.CriticalPair.exists_isTwistMeasure`. -/
lemma New.exists_isRegularFamily_of_exp {P : Parameters kBase} (D : Data P)
    (h_div : P.HasStandardDataIntegrality D.src) {C : ℕ}
    (hC_le : (C : ℝ) ≤ D.logX)
    (h_odd_C : ∃ X : ℕ, X ≠ 0 ∧
      Real.log X ≤ ((P.q₁ D.towerExp * P.d + D.t + 3 : ℕ) : ℝ) ^ C ∧
      ∀ (ℓ : ℕ) [ThePrime ℓ], ∀ᶠ O : CoeffRing ℓ in Filter.atTop, ∀ e < D.t, ∀ ν : ℕ,
        Module.length O (shaOdd ℓ D.E O e ν) ≤ IsDiscreteValuationRing.addVal O X) :
    ∃ θ : PrimePadicIso → D.MFoldTwist, D.IsRegularFamily θ := by
  obtain ⟨X, hX_ne, hX_log, hX_odd⟩ := h_odd_C
  have hX_le_b : log X ≤ D.b := by
    have h_base : ((P.q₁ D.towerExp * P.d + D.t + 3 : ℕ) : ℝ) ≤ D.x ^ 13 := by
      push_cast
      exact D.le_of_hasLogBound
    have h_logX_ge : 1 ≤ D.logX := by
      have := D.scale_inequalities
      have := Data.le_constantBound (P := P)
      linarith
    have h_exp_le : 13 * (C : ℝ) * D.logX ≤ D.logB := by
      have h_s := D.scale_inequalities
      have h_logX₁_pos : 0 < D.logX₁ := by linarith
      have h_logB_pos : 0 < D.logB := by linarith
      have h_pow6 : D.logX₁ ^ 6 ≤ D.logB := by
        have h_exp := exp_le_exp.2 h_s.2.2.2.2
        rwa [show (6 : ℝ) * log D.logX₁ = (6 : ℕ) * log D.logX₁ by norm_num,
          exp_nat_mul, exp_log h_logX₁_pos, exp_log h_logB_pos] at h_exp
      have h_sq : 13 * D.logX ^ 2 ≤ D.logX₁ ^ 6 := by
        have h_x1 : 13 * D.logX ≤ D.logX₁ := by linarith
        have h_x1_ge : 1 ≤ D.logX₁ := by linarith
        have h_pow2 : D.logX₁ ^ 2 ≤ D.logX₁ ^ 6 := pow_le_pow_right₀ h_x1_ge (by norm_num)
        nlinarith
      nlinarith
    calc log X ≤ ((P.q₁ D.towerExp * P.d + D.t + 3 : ℕ) : ℝ) ^ C := hX_log
      _ ≤ (D.x ^ 13) ^ C := pow_le_pow_left₀ (Nat.cast_nonneg _) h_base C
      _ = exp (13 * (C : ℝ) * D.logX) := by
          rw [← pow_mul, ← exp_nat_mul]
          congr 1
          push_cast
          ring
      _ ≤ exp D.logB := exp_le_exp.2 h_exp_le
      _ = D.b := rfl
  exact exists_isRegularFamily_of_oddClassBound D h_div hX_ne hX_le_b hX_odd

/-- **Twists with few congruences over a totally real field `kBase`** (Roadmap `thm:regular`, §9).
Assuming `P.HasStandardDataIntegrality` and `ERH.Target2_oddClasses kBase`, there is a threshold
`C : ℕ` (depending only on `kBase`, matching the existential exponent of `prob:odd`, Roadmap §10.2)
such that every datum `D : Data P` with `C ≤ D.logX` has a regular family of `m`-fold twists `θ κ`. -/
lemma New.exists_isRegularFamily
    {S : ∀ P : Parameters kBase, P.SourceProfile}
    (h_div : ∀ P : Parameters kBase, P.HasStandardDataIntegrality (S P))
    (h_odd : ERH.Target2_oddClasses kBase) :
    ∃ C : ℕ, ∀ {P : Parameters kBase} (D : Data P), D.src = S P → (C : ℝ) ≤ D.logX →
      ∃ θ : PrimePadicIso → D.MFoldTwist, D.IsRegularFamily θ := by
  obtain ⟨C, hC⟩ := h_odd
  exact ⟨C, fun {P} D hsrc hC_le ↦
    exists_isRegularFamily_of_exp D (hsrc ▸ h_div P) hC_le (hC P D.towerExp D.t)⟩
