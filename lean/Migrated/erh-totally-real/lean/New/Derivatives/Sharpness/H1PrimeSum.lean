import New.Reduction.Data.AdmissibleData
import New.Reduction.Lattices.Heights

/-!
# The exit sum of the datum and its prime-sum average (field (H1.b) of the H.1 supplier)

`ERH.GeometricSuppliers.H1LocalFormalModuleBound` asks for a number field `F ⊆ ℂ` and a function
`h : FinPlace F → ℝ` (the local exit sum) with

`2 * ∑ p ∈ T, avgOverPrimesAbove F p h * log p ≤ ∑ τ, D.primeSum (D.weight τ) τ`

for every finite set `T` of primes. This file constructs them from the datum and an exit weight:

* `New.Data.IsExitWeight W`: a nonnegative weight `W p e w` on the finite places `w` of
  `L⁺ = maximalRealSubfield (galoisClosureC P.F)` whose averages against every function of the place
  of the base field below `w` are those of the Frobenius partner weight
  `P.frobPartnerWeight p w e P.basePlace`;
* `New.Data.exitTerm`, `New.Data.exitSumMaxReal`: on a finite place `w` of `L⁺`, the sum over the
  marks `σ` and the prime powers `ν = p ^ e ≤ a` of the prime `p` below `w` of `W p e w` times the
  clipped difference `(κ_σ / ν - κ(partner))₊` — the summand of `D.primeSum` before averaging;
* `New.Data.exitSum`: its pull-back to the finite places of `L = galoisClosureC P.F ⊆ ℂ`;
* `New.Data.two_mul_sum_avg_exitSum_le`: the prime-sum average, for every finite set of primes;
* `New.Data.isExitWeight_frobPartnerWeight`: the Frobenius partner weight itself is an exit weight.

Which weight is the right one. At a prime unramified in the base field the Frobenius partner weight
is the exit fraction of the reading (`Parameters.frobPartnerWeight_eq_of_emb`: the exit indicator,
which does not depend on the lift, or `1 / 2` at the prime `(δ)` where inertia interchanges the two
roots), so the exit sum with `W = P.frobPartnerWeight` is the exit sum of every reading above `w`. At a prime `p ∣ discr k` the Frobenius partner weight is DEFINED as the mean `P.localWeight`,
constant on the places above a prime of `k`, while the exit fraction of a single reading (the
inertia average of its exit indicators) varies with the reading: there the weight to use is that
exit fraction, and `IsExitWeight` for it is the statement that its all-reading mean is
`P.localWeight` (the sign-flip pairing; `Parameters.existsUnique_signFlip_aut`). That statement is
NOT proved here.

Apart from `IsExitWeight` no hypothesis is used: `D.primeSum` is by definition the all-reading
average of these summands, a finite place lies above one rational prime, the summands are
nonnegative, and averages pull back along `L⁺ ⊆ L` (`avgOverPrimesAbove_comap`).
-/

noncomputable section

namespace New

open NumberField Finset
open scoped Classical

/-- A finite place above the prime `p` contains no other rational prime. -/
lemma eq_of_mem_finPlacesAbove_of_natCast_mem {K : Type} [Field K] [NumberField K] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) {w : FinPlace K} (hw : w ∈ finPlacesAbove K p)
    (hqw : (q : 𝓞 K) ∈ w.asIdeal) : q = p := by
  by_contra hne
  have hpw : (p : 𝓞 K) ∈ w.asIdeal := (mem_finPlacesAbove_iff hp).1 hw
  have hcop : IsCoprime (p : ℤ) (q : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hq).2 (Ne.symm hne))
  obtain ⟨a, b, hab⟩ := hcop
  have h1 : (1 : 𝓞 K) ∈ w.asIdeal := by
    have h := congrArg (Int.cast : ℤ → 𝓞 K) hab
    push_cast at h
    rw [← h]
    exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hpw) (w.asIdeal.mul_mem_left _ hqw)
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)

/-- The average over the places above `p` of a finite sum of functions is the sum of the
averages. -/
lemma avgOverPrimesAbove_finset_sum (K : Type) [Field K] [NumberField K] (p : ℕ) {ι : Type}
    (s : Finset ι) (g : ι → FinPlace K → ℝ) :
    avgOverPrimesAbove K p (fun w ↦ ∑ i ∈ s, g i w) = ∑ i ∈ s, avgOverPrimesAbove K p (g i) := by
  simp only [avgOverPrimesAbove, Finset.mul_sum]
  exact Finset.sum_comm

/-- The average over the places above `p` depends only on the values at those places. -/
lemma avgOverPrimesAbove_congr (K : Type) [Field K] [NumberField K] (p : ℕ)
    {g₁ g₂ : FinPlace K → ℝ} (h : ∀ w ∈ finPlacesAbove K p, g₁ w = g₂ w) :
    avgOverPrimesAbove K p g₁ = avgOverPrimesAbove K p g₂ :=
  Finset.sum_congr rfl fun w hw ↦ by rw [h w hw]

namespace Data

variable {kBase : Type} [Field kBase] [NumberField kBase] [IsTotallyReal kBase]
variable {P : Parameters kBase} (D : Data P)

/-- **Exit weights.** A weight `W p e w` on the finite places `w` of
`L⁺ = maximalRealSubfield (galoisClosureC P.F)` is an exit weight if it is nonnegative and, for
every prime `p`, exponent `e` and function `G` of the place of the base field below `w` (through the
base real place), its average against `G` over the places above `p` is that of the Frobenius
partner weight `P.frobPartnerWeight p w e P.basePlace`. -/
def IsExitWeight (P : Parameters kBase)
    (W : ℕ → ℕ → FinPlace (maximalRealSubfield (galoisClosureC P.F)) → ℝ) : Prop :=
  (∀ p e w, 0 ≤ W p e w) ∧
    ∀ (p e : ℕ) (G : FinPlace kBase → ℝ), p.Prime →
      avgOverPrimesAbove (maximalRealSubfield (galoisClosureC P.F)) p
          (fun w ↦ W p e w * G (FinPlace.comap (P.toMaxReal P.basePlace) w)) =
        avgOverPrimesAbove (maximalRealSubfield (galoisClosureC P.F)) p
          (fun w ↦ P.frobPartnerWeight p w e P.basePlace *
            G (FinPlace.comap (P.toMaxReal P.basePlace) w))

/-- The Frobenius partner weight is an exit weight. -/
lemma isExitWeight_frobPartnerWeight (P : Parameters kBase) :
    IsExitWeight P fun p e w ↦ P.frobPartnerWeight p w e P.basePlace :=
  ⟨fun _ _ _ ↦ P.frobPartnerWeight_nonneg _ _ _ _, fun _ _ _ _ ↦ rfl⟩

variable (W : ℕ → ℕ → FinPlace (maximalRealSubfield (galoisClosureC P.F)) → ℝ)

/-- The summand of the exit sum at a finite place `w` of `L⁺ = maximalRealSubfield
(galoisClosureC P.F)`, a number `ν` and a mark `σ`: zero unless `ν` is a power of the prime below
`w`; then the exit weight at `w` times the clipped difference `(κ_σ / ν - κ(partner))₊`. -/
def exitTerm (w : FinPlace (maximalRealSubfield (galoisClosureC P.F))) (ν : ℕ) (σ : D.Φ) : ℝ :=
  (if IsPrimePow ν ∧
      (ν.minFac : 𝓞 (maximalRealSubfield (galoisClosureC P.F))) ∈ w.asIdeal then
    W ν.minFac (padicValNat ν.minFac ν) w
  else 0) *
    ((D.weight σ : ℝ) / ν - D.partnerWeightAtDeg
      ((FinPlace.comap (P.toMaxReal P.basePlace) w).asIdeal.inertiaDeg ℤ) ν σ)⁺

/-- The exit sum of the datum at a finite place of `L⁺ = maximalRealSubfield (galoisClosureC P.F)`:
the sum of `D.exitTerm` over the marks and the numbers `1 ≤ ν ≤ a`. -/
def exitSumMaxReal (w : FinPlace (maximalRealSubfield (galoisClosureC P.F))) : ℝ :=
  ∑ σ : D.Φ, ∑ ν ∈ Finset.Icc 1 D.a, D.exitTerm W w ν σ

/-- The exit sum of the datum at a finite place of `L = galoisClosureC P.F ⊆ ℂ`: the pull-back of
`D.exitSumMaxReal W` along `L⁺ ⊆ L`. -/
def exitSum (v : FinPlace (galoisClosureC P.F)) : ℝ :=
  D.exitSumMaxReal W (FinPlace.comap (IsScalarTower.toAlgHom ℚ
    (maximalRealSubfield (galoisClosureC P.F)) (galoisClosureC P.F)).toRingHom v)

variable {W}

lemma exitTerm_nonneg (hW : IsExitWeight P W)
    (w : FinPlace (maximalRealSubfield (galoisClosureC P.F))) (ν : ℕ) (σ : D.Φ) :
    0 ≤ D.exitTerm W w ν σ := by
  unfold exitTerm
  refine mul_nonneg ?_ (posPart_nonneg _)
  split_ifs
  · exact hW.1 _ _ _
  · exact le_rfl

lemma exitSumMaxReal_nonneg (hW : IsExitWeight P W)
    (w : FinPlace (maximalRealSubfield (galoisClosureC P.F))) : 0 ≤ D.exitSumMaxReal W w :=
  Finset.sum_nonneg fun σ _ ↦ Finset.sum_nonneg fun ν _ ↦ D.exitTerm_nonneg hW w ν σ

lemma exitSum_nonneg (hW : IsExitWeight P W) (v : FinPlace (galoisClosureC P.F)) :
    0 ≤ D.exitSum W v :=
  D.exitSumMaxReal_nonneg hW _

/-- For one number `ν` and one mark `σ`: the sum over the primes of a finite set of the averages of
`D.exitTerm`, weighted by `2 log p`, is at most the summand of `D.primeSum` at `ν` (it is that
summand if `ν` is a power of a prime of the set, and zero otherwise). -/
lemma sum_avg_exitTerm_le (hW : IsExitWeight P W) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (ν : ℕ)
    (σ : D.Φ) :
    ∑ p ∈ T, 2 * (avgOverPrimesAbove (maximalRealSubfield (galoisClosureC P.F)) p
        (fun w ↦ D.exitTerm W w ν σ) * Real.log (p : ℝ)) ≤
      avgOverPrimesAbove (maximalRealSubfield (galoisClosureC P.F)) ν.minFac fun w ↦
        (if IsPrimePow ν then
          2 * P.frobPartnerWeight ν.minFac w (padicValNat ν.minFac ν) P.basePlace *
            Real.log ν.minFac
        else 0) *
          ((D.weight σ : ℝ) / ν - D.partnerWeightAtDeg
            ((FinPlace.comap (P.toMaxReal P.basePlace) w).asIdeal.inertiaDeg ℤ) ν σ)⁺ := by
  have hA_nn : 0 ≤ avgOverPrimesAbove (maximalRealSubfield (galoisClosureC P.F)) ν.minFac fun w ↦
      (if IsPrimePow ν then
        2 * P.frobPartnerWeight ν.minFac w (padicValNat ν.minFac ν) P.basePlace *
          Real.log ν.minFac
      else 0) *
        ((D.weight σ : ℝ) / ν - D.partnerWeightAtDeg
          ((FinPlace.comap (P.toMaxReal P.basePlace) w).asIdeal.inertiaDeg ℤ) ν σ)⁺ := by
    refine avgOverPrimesAbove_nonneg _ _ fun w ↦ mul_nonneg ?_ (posPart_nonneg _)
    split_ifs
    · exact mul_nonneg (mul_nonneg zero_le_two (P.frobPartnerWeight_nonneg _ _ _ _))
        (Real.log_natCast_nonneg _)
    · exact le_rfl
  by_cases hν : IsPrimePow ν
  · have hq : ν.minFac.Prime := Nat.minFac_prime hν.ne_one
    have h_zero : ∀ p ∈ T, p ≠ ν.minFac →
        2 * (avgOverPrimesAbove (maximalRealSubfield (galoisClosureC P.F)) p
          (fun w ↦ D.exitTerm W w ν σ) * Real.log (p : ℝ)) = 0 := by
      intro p hp hne
      have h0 : avgOverPrimesAbove (maximalRealSubfield (galoisClosureC P.F)) p
          (fun w ↦ D.exitTerm W w ν σ) = 0 := by
        unfold avgOverPrimesAbove
        refine Finset.sum_eq_zero fun w hw ↦ ?_
        have hnot : ¬((ν.minFac : 𝓞 (maximalRealSubfield (galoisClosureC P.F))) ∈ w.asIdeal) :=
          fun hmem ↦ hne (eq_of_mem_finPlacesAbove_of_natCast_mem (hT p hp) hq hw hmem).symm
        simp [exitTerm, hnot]
      rw [h0, zero_mul, mul_zero]
    by_cases hqT : ν.minFac ∈ T
    · rw [Finset.sum_eq_single_of_mem ν.minFac hqT h_zero]
      refine le_of_eq ?_
      -- on the places above `ν.minFac` the term is the weight times a function of the place below
      have h_W : avgOverPrimesAbove (maximalRealSubfield (galoisClosureC P.F)) ν.minFac
          (fun w ↦ D.exitTerm W w ν σ) =
          avgOverPrimesAbove (maximalRealSubfield (galoisClosureC P.F)) ν.minFac
            (fun w ↦ W ν.minFac (padicValNat ν.minFac ν) w *
              (fun q : FinPlace kBase ↦ ((D.weight σ : ℝ) / ν -
                D.partnerWeightAtDeg (q.asIdeal.inertiaDeg ℤ) ν σ)⁺)
                (FinPlace.comap (P.toMaxReal P.basePlace) w)) :=
        avgOverPrimesAbove_congr _ _ fun w hw ↦ by
          have hmem : (ν.minFac : 𝓞 (maximalRealSubfield (galoisClosureC P.F))) ∈ w.asIdeal :=
            (mem_finPlacesAbove_iff hq).1 hw
          simp only [exitTerm, hν, hmem, and_self, ite_true]
      rw [h_W, hW.2 ν.minFac (padicValNat ν.minFac ν)
        (fun q : FinPlace kBase ↦ ((D.weight σ : ℝ) / ν -
          D.partnerWeightAtDeg (q.asIdeal.inertiaDeg ℤ) ν σ)⁺) hq, ← mul_assoc, mul_comm (2 : ℝ),
        mul_assoc, mul_comm, ← avgOverPrimesAbove_const_mul]
      refine avgOverPrimesAbove_congr _ _ fun w _ ↦ ?_
      simp only [hν, ite_true]
      ring
    · rw [Finset.sum_eq_zero fun p hp ↦ h_zero p hp fun h ↦ hqT (h ▸ hp)]
      exact hA_nn
  · have h_zero : ∀ p ∈ T,
        2 * (avgOverPrimesAbove (maximalRealSubfield (galoisClosureC P.F)) p
          (fun w ↦ D.exitTerm W w ν σ) * Real.log (p : ℝ)) = 0 := by
      intro p _
      have h0 : avgOverPrimesAbove (maximalRealSubfield (galoisClosureC P.F)) p
          (fun w ↦ D.exitTerm W w ν σ) = 0 := by
        unfold avgOverPrimesAbove
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        simp [exitTerm, hν]
      rw [h0, zero_mul, mul_zero]
    rw [Finset.sum_eq_zero h_zero]
    exact hA_nn

/-- **The prime-sum average of the exit sum of the datum** (field (H1.b)): for every finite set
`T` of primes,
`2 * ∑ p ∈ T, avgOverPrimesAbove (galoisClosureC P.F) p (D.exitSum W) * log p ≤
∑ τ, D.primeSum (D.weight τ) τ`, for every exit weight `W`. -/
theorem two_mul_sum_avg_exitSum_le (hW : IsExitWeight P W) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime) :
    2 * ∑ p ∈ T, avgOverPrimesAbove (galoisClosureC P.F) p (D.exitSum W) * Real.log (p : ℝ) ≤
      ∑ τ : D.Φ, D.primeSum (D.weight τ) τ := by
  have h_avg (p : ℕ) : avgOverPrimesAbove (galoisClosureC P.F) p (D.exitSum W) =
      ∑ σ : D.Φ, ∑ ν ∈ Finset.Icc 1 D.a,
        avgOverPrimesAbove (maximalRealSubfield (galoisClosureC P.F)) p
          (fun w ↦ D.exitTerm W w ν σ) := by
    have h1 : avgOverPrimesAbove (galoisClosureC P.F) p (D.exitSum W) =
        avgOverPrimesAbove (maximalRealSubfield (galoisClosureC P.F)) p (D.exitSumMaxReal W) :=
      avgOverPrimesAbove_comap _ p (D.exitSumMaxReal W)
    have h2 : D.exitSumMaxReal W = fun w ↦ ∑ σ : D.Φ, ∑ ν ∈ Finset.Icc 1 D.a, D.exitTerm W w ν σ :=
      rfl
    rw [h1, h2, avgOverPrimesAbove_finset_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ avgOverPrimesAbove_finset_sum _ p _ _
  calc 2 * ∑ p ∈ T, avgOverPrimesAbove (galoisClosureC P.F) p (D.exitSum W) * Real.log (p : ℝ)
      = ∑ σ : D.Φ, ∑ ν ∈ Finset.Icc 1 D.a, ∑ p ∈ T,
          2 * (avgOverPrimesAbove (maximalRealSubfield (galoisClosureC P.F)) p
            (fun w ↦ D.exitTerm W w ν σ) * Real.log (p : ℝ)) := by
        simp_rw [h_avg, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_comm
    _ ≤ ∑ σ : D.Φ, D.primeSum (D.weight σ) σ :=
        Finset.sum_le_sum fun σ _ ↦ Finset.sum_le_sum fun ν _ ↦ D.sum_avg_exitTerm_le hW T hT ν σ

end Data

end New

end
