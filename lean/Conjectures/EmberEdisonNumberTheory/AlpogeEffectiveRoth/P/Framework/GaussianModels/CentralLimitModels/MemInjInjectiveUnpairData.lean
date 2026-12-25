module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.CentralLimitModels.CastGtNeSec

@[expose] public section

open Filter Finset
noncomputable section
namespace ArithmeticProofFramework.PairwiseDisjointMemSigmaTheory

def filterInProof_33 (F : Finset ℕ) (q : ℕ) : Finset ℕ := F.filter fun d => d * q ∉ F

theorem filterBound_12 (F : Finset ℕ) {q : ℕ} (hq : q ≠ 0) (q' : ℕ) :
    #(filterInProof_33 F (q * q')) ≤ #(filterInProof_33 F q) + #(filterInProof_33 F q') := by
  have inj : #(filterInProof_33 F (q * q') \ filterInProof_33 F q) ≤ #(filterInProof_33 F q') := by
    refine card_le_card_of_injOn (· * q) (fun d hd => ?_) fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hq.bot_lt e
    simp only [filterInProof_33, coe_sdiff, coe_filter, Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_not] at hd ⊢
    exact ⟨hd.2 hd.1.1, by rw [mul_assoc]; exact hd.1.2⟩
  have := le_card_sdiff (filterInProof_33 F q) (filterInProof_33 F (q * q'))
  omega

theorem filterLeDivisors {N p n : ℕ} (hp : p.Prime) (h : p ^ n ∣ N) :
    #(filterInProof_33 N.divisors p) * (n + 1) ≤ #N.divisors := by
  have mem : ∀ {d}, d ∈ filterInProof_33 N.divisors p → d ∣ N ∧ N ≠ 0 ∧ ¬d * p ∣ N := fun hd => by
    simp only [filterInProof_33, mem_filter, Nat.mem_divisors, not_and, not_not] at hd
    exact ⟨hd.1.1, hd.1.2, fun e => hd.1.2 (hd.2 e)⟩
  have dvd : ∀ {d k}, d ∈ filterInProof_33 N.divisors p → k < n + 1 → p ^ k ∣ d := fun {d k} hd hk => by
    obtain ⟨⟨e, rfl⟩, -, out⟩ := mem hd
    have isRelPrimeBind : Nat.Coprime p e := hp.coprime_iff_not_dvd.2 fun h => out (mul_dvd_mul_left d h)
    exact (pow_dvd_pow p (Nat.lt_succ_iff.1 hk)).trans ((isRelPrimeBind.pow_left n).dvd_of_dvd_mul_right h)
  have le : ∀ {c k k'}, p ^ k * c ∈ filterInProof_33 N.divisors p → p ^ k' * c ∈ filterInProof_33 N.divisors p → k' ≤ k :=
    fun {c k k'} hk hk' => not_lt.1 fun lt => (mem hk).2.2 (Dvd.dvd.trans (by
      rw [mul_right_comm, ← pow_succ]
      exact mul_dvd_mul_right (pow_dvd_pow p lt) c) (mem hk').1)
  rw [← card_range (n + 1), ← card_product]
  refine card_le_card_of_injOn (fun z => z.1 / p ^ z.2) ?_ ?_
  · rintro ⟨d, k⟩ hz
    obtain ⟨hd, hk⟩ := mem_product.1 hz
    exact Nat.mem_divisors.2 ⟨(Nat.div_dvd_of_dvd (dvd hd (mem_range.1 hk))).trans (mem hd).1, (mem hd).2.1⟩
  · rintro ⟨d, k⟩ hz ⟨d', k'⟩ hz' e
    obtain ⟨hd, hk⟩ := mem_product.1 hz
    obtain ⟨hd', hk'⟩ := mem_product.1 hz'
    obtain ⟨c, rfl⟩ : p ^ k ∣ d := dvd hd (mem_range.1 hk)
    obtain ⟨c', rfl⟩ : p ^ k' ∣ d' := dvd hd' (mem_range.1 hk')
    simp only [Nat.mul_div_cancel_left _ (pow_pos hp.pos _)] at e
    subst e
    rw [le_antisymm (le hd hd') (le hd' hd)]

def factorialDivisors (i : ℕ) : Finset ℕ := (i.factorial ^ i).divisors

theorem oneMemFactorialDivisors (i : ℕ) : 1 ∈ factorialDivisors i := Nat.one_mem_divisors.2 (by positivity)

theorem dPos {i d : ℕ} (h : d ∈ factorialDivisors i) : 0 < d := Nat.pos_of_mem_divisors h

private theorem filterLeFactorialDivisors {p i : ℕ} (hp : p.Prime) (hi : p ≤ i) :
    #(filterInProof_33 (factorialDivisors i) p) * (i + 1) ≤ #(factorialDivisors i) :=
  filterLeDivisors hp (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hi) i)

theorem filterLeFactorialDivisors_2 {q : ℕ} (hq : q ≠ 0) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, (#(filterInProof_33 (factorialDivisors i) q) : ℝ) ≤ δ * #(factorialDivisors i) := by
  induction q using Nat.recOnMul with
  | zero => exact absurd rfl hq
  | one =>
    refine fun δ hδ => .of_forall fun i => ?_
    rw [filterInProof_33, filter_false_of_mem (by simp), card_empty, Nat.cast_zero]
    positivity
  | prime p hp =>
    intro δ hδ
    filter_upwards [eventually_ge_atTop p, tendsto_natCast_atTop_atTop.eventually_ge_atTop δ⁻¹] with i hi hi'
    have bound : (#(filterInProof_33 (factorialDivisors i) p) : ℝ) * (i + 1) ≤ #(factorialDivisors i) := by exact_mod_cast filterLeFactorialDivisors hp hi
    have factorialBound : 1 ≤ δ * (i + 1) := by
      rw [← inv_le_iff_one_le_mul₀' hδ]
      linarith
    calc (#(filterInProof_33 (factorialDivisors i) p) : ℝ) ≤ δ * (i + 1) * #(filterInProof_33 (factorialDivisors i) p) :=
          le_mul_of_one_le_left (Nat.cast_nonneg _) factorialBound
      _ ≤ δ * #(factorialDivisors i) := by
          rw [mul_assoc, mul_comm (i + 1 : ℝ)]
          exact mul_le_mul_of_nonneg_left bound hδ.le
  | mul q q' ih ih' =>
    intro δ hδ
    filter_upwards [ih (left_ne_zero_of_mul hq) _ (half_pos hδ), ih' (right_ne_zero_of_mul hq) _ (half_pos hδ)]
      with i h h'
    have sub : (#(filterInProof_33 (factorialDivisors i) (q * q')) : ℝ) ≤ #(filterInProof_33 (factorialDivisors i) q) + #(filterInProof_33 (factorialDivisors i) q') := by
      exact_mod_cast filterBound_12 _ (left_ne_zero_of_mul hq) q'
    linarith

theorem oneLeFactorialDivisors {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ i in atTop, 1 ≤ δ * #(factorialDivisors i) := by
  filter_upwards [filterLeFactorialDivisors_2 two_ne_zero δ hδ] with i hi
  refine le_trans ?_ hi
  have ne : (factorialDivisors i).Nonempty := ⟨1, oneMemFactorialDivisors i⟩
  have top : (factorialDivisors i).max' ne ∈ filterInProof_33 (factorialDivisors i) 2 := mem_filter.2 ⟨max'_mem _ _, fun h => by
    have := le_max' _ _ h
    have := dPos (max'_mem _ ne)
    omega⟩
  exact_mod_cast card_pos.2 ⟨_, top⟩

def onePointInfinite (F : Finset ℕ) : Finset ℕ := (F.sigma range).image fun z => Nat.pair z.1 z.2

theorem unpairIff {F : Finset ℕ} {c : ℕ} : c ∈ onePointInfinite F ↔ c.unpair.1 ∈ F ∧ c.unpair.2 < c.unpair.1 := by
  simp only [onePointInfinite, mem_image, mem_sigma, mem_range]
  refine ⟨?_, fun h => ⟨⟨_, _⟩, h, Nat.pair_unpair c⟩⟩
  rintro ⟨z, h, rfl⟩
  simpa only [Nat.unpair_pair] using h

def expBound (i c : ℕ) : ℝ := 1 / √(#(factorialDivisors i) * c.unpair.1)

theorem expBoundEqFactorialDivisors (i : ℕ) {F : Finset ℕ} (hF : F ⊆ factorialDivisors i) :
    ∑ c ∈ onePointInfinite F, expBound i c ^ 2 = #F / #(factorialDivisors i) := by
  rw [onePointInfinite, sum_image fun z _ z' _ e => by
    obtain ⟨e₁, e₂⟩ := Nat.pair_eq_pair.1 e
    exact Sigma.ext e₁ (heq_of_eq e₂), sum_sigma, card_eq_sum_ones F, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun d hd => ?_
  have pos : (0 : ℝ) < d := Nat.cast_pos.2 (dPos (hF hd))
  simp only [expBound, Nat.unpair_pair, sum_const, card_range, nsmul_eq_mul]
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp
  simp

private theorem factorialDivisorsStrictBound (i : ℕ) : (0 : ℝ) < #(factorialDivisors i) := Nat.cast_pos.2 (card_pos.2 ⟨1, oneMemFactorialDivisors i⟩)

theorem logPos_5 {i c : ℕ} (hc : c ∈ onePointInfinite (factorialDivisors i)) : 0 < expBound i c := by
  have := factorialDivisorsStrictBound i
  have : (0 : ℝ) < c.unpair.1 := Nat.cast_pos.2 (dPos (unpairIff.1 hc).1)
  rw [expBound]
  positivity

def matrixNeNatAbs (i : ℕ) : PosMoveAddData where
  s := onePointInfinite (factorialDivisors i)
  w := expBound i
  pos _ := logPos_5
  sq := by rw [expBoundEqFactorialDivisors i Subset.rfl, div_self (factorialDivisorsStrictBound i).ne']

theorem filterUpwardsPowPos : PosMoveAddData.AtTopMeasureCondition matrixNeNatAbs := by
  intro ε hε
  filter_upwards [oneLeFactorialDivisors (pow_pos hε 2)] with i hi c hc
  have one : (1 : ℝ) ≤ c.unpair.1 := Nat.one_le_cast.2 (dPos (unpairIff.1 hc).1)
  have pos := factorialDivisorsStrictBound i
  refine le_of_sq_le_sq ?_ hε.le
  change expBound i c ^ 2 ≤ _
  rw [expBound, div_pow, Real.sq_sqrt (by positivity), one_pow, div_le_iff₀ (by positivity), ← mul_assoc]
  exact hi.trans (le_mul_of_one_le_right (by positivity) one)

structure MemInjInjectiveUnpairData (W : PosMoveAddData) (q : ℕ) (δ : ℝ) (T : Finset ℕ) (e : Fin q × ℕ → ℕ) : Prop where
  sub : T ⊆ W.s
  mem : ∀ k, ∀ c ∈ T, e (k, c) ∈ W.s
  inj : Function.Injective e
  weight : ∀ k, ∀ c ∈ T, W.w (e (k, c)) = W.w c * (1 / √q)
  sumMemSubmodule_2 : ∑ c ∈ W.s \ T, W.w c ^ 2 ≤ δ

theorem atTopInProof_8 {q : ℕ} (hq : 0 < q) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∃ T e, MemInjInjectiveUnpairData (matrixNeNatAbs i) q δ T e := by
  filter_upwards [filterLeFactorialDivisors_2 hq.ne' δ hδ] with i hi
  refine ⟨(matrixNeNatAbs i).s \ onePointInfinite (filterInProof_33 (factorialDivisors i) q),
    fun z => Nat.pair (z.2.unpair.1 * q) (z.2.unpair.2 * q + z.1), sdiff_subset, fun k c hc => ?_, ?_,
    fun k c _ => ?_, ?_⟩
  · simp only [matrixNeNatAbs, Finset.mem_sdiff, unpairIff, filterInProof_33, mem_filter, Nat.unpair_pair] at hc ⊢
    refine ⟨by tauto, ?_⟩
    calc c.unpair.2 * q + k < (c.unpair.2 + 1) * q := by rw [add_one_mul]; exact Nat.add_lt_add_left k.2 _
      _ ≤ c.unpair.1 * q := Nat.mul_le_mul_right q hc.1.2
  · rintro ⟨k, c⟩ ⟨k', c'⟩ e
    obtain ⟨e₁, e₂⟩ := Nat.pair_eq_pair.1 e
    have hk : k = k' := Fin.ext (by
      simpa only [Nat.mul_add_mod_of_lt k.2, Nat.mul_add_mod_of_lt k'.2] using congrArg (· % q) e₂)
    subst hk
    have hc : c.unpair = c'.unpair := Prod.ext (Nat.eq_of_mul_eq_mul_right hq e₁)
      (Nat.eq_of_mul_eq_mul_right hq (Nat.add_right_cancel e₂))
    rw [← Nat.pair_unpair c, hc, Nat.pair_unpair]
  · simp only [matrixNeNatAbs, expBound, Nat.unpair_pair, Nat.cast_mul]
    rw [← mul_assoc, Real.sqrt_mul' _ (Nat.cast_nonneg q), one_div_mul_one_div]
  · have sub : onePointInfinite (filterInProof_33 (factorialDivisors i) q) ⊆ (matrixNeNatAbs i).s := fun c hc =>
      unpairIff.2 ⟨filter_subset _ _ (unpairIff.1 hc).1, (unpairIff.1 hc).2⟩
    rw [Finset.sdiff_sdiff_eq_self sub]
    exact (expBoundEqFactorialDivisors i (filter_subset _ _)).trans_le ((div_le_iff₀ (factorialDivisorsStrictBound i)).2 hi)

end ArithmeticProofFramework.PairwiseDisjointMemSigmaTheory
