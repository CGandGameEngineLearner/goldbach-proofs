module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittGroupRepresentations.AffineHeight
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ArtinHasseExponentials.ComapSubmodule

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ProdEqOneDepTheory

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem castPosOutLt : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos

theorem pStrictBound : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt

omit [Fact p.Prime] [DecidableEq ι] in
theorem expBoundEqIci (w : elimInr dep → ℝ) (s : ProjectiveVarietiesCondition dep) : Finsupp.weight w s = ∑ β, s β * w β := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem addIdentity_292 (ω : ι → ℝ) (s s' : ProjectiveVarietiesCondition dep) : finsuppWeight p ω (s + s') = finsuppWeight p ω s + finsuppWeight p ω s' := map_add _ _ _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem affineHeightIdentity_9 (s s' : ProjectiveVarietiesCondition dep) : affineHeightImpl p (s + s') = affineHeightImpl p s + affineHeightImpl p s' := map_add _ _ _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem finsuppEqPow_5 (ω : ι → ℝ) (β : elimInr dep) (e : ℕ) :
    finsuppWeight p ω (Finsupp.single β e) = e * (ω β.1.1 / (p : ℝ) ^ β.1.2) := by
  simp [finsuppWeight, Finsupp.weight_single]

omit [Fact p.Prime] [Fintype ι] in
theorem depEq (l l' : ι) : valuationLtOne_2 {l} l' = if l' = l then 1 else 0 := by simp [valuationLtOne_2]

omit [Fact p.Prime] [Fintype ι] in
theorem valueNonneg_21 (l l' : ι) : 0 ≤ valuationLtOne_2 {l} l' := by
  rw [depEq]
  split_ifs <;> norm_num

theorem powBoundInProof_687 {s : ProjectiveVarietiesCondition dep} {β : elimInr dep} (h : s β ≠ 0) : 1 / (p : ℝ) ^ β.1.2 ≤ finsuppWeight p (valuationLtOne_2 {β.1.1}) s := by
  have hp := castPosOutLt (p := p)
  rw [finsuppWeight, expBoundEqIci]
  refine le_trans ?_ (Finset.single_le_sum (f := fun γ : elimInr dep => s γ * (valuationLtOne_2 {β.1.1} γ.1.1 / (p : ℝ) ^ γ.1.2))
    (fun γ _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (valueNonneg_21 _ _) (by positivity))) (Finset.mem_univ β))
  rw [depEq, ite_eq_left rfl]
  exact le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (Nat.pos_of_ne_zero h))

variable (p) in
def DepCondition (u : ι → ℕ) (s : ProjectiveVarietiesCondition dep) : Prop := ∀ l, finsuppWeight p (valuationLtOne_2 {l}) s = (u l : ℝ) * p / (p : ℝ) ^ dep l

variable (p) in
def DepConditionDegreeCondition (u : ι → ℕ) (s : ProjectiveVarietiesCondition dep) : Prop := DepCondition p u s ∧ 2 ≤ s.degree

omit [Fact p.Prime] [Fintype ι] in
theorem depConditionDep : AddCommMonoidData (DepCondition p (dep := dep)) where
  zero l := by simp [finsuppWeight]
  add u u' s s' h h' l := by
    rw [addIdentity_292, h l, h' l, Pi.add_apply, Nat.cast_add]
    ring

omit [Fintype ι] in
theorem DepCondition.finrankBound_28 {u : ι → ℕ} {s : ProjectiveVarietiesCondition dep} (h : DepCondition p u s) (hu : u ≠ 0) : 1 ≤ s.degree := by
  have hp := castPosOutLt (p := p)
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hu
  rw [Nat.one_le_iff_ne_zero, Ne, Finsupp.degree_eq_zero_iff]
  rintro rfl
  have h1 : (0 : ℝ) < (u l : ℝ) * p / (p : ℝ) ^ dep l := by
    have : (0 : ℝ) < u l := Nat.cast_pos.2 (Nat.pos_of_ne_zero hl)
    positivity
  rw [← h l] at h1
  simp [finsuppWeight] at h1

omit [Fintype ι] in
theorem mapAddAddLeAdd (u u' : ι → ℕ) (s s' : ProjectiveVarietiesCondition dep) (hu : u ≠ 0) (hu' : u' ≠ 0) (h : DepCondition p u s) (h' : DepCondition p u' s') :
    DepConditionDegreeCondition p (u + u') (s + s') :=
  ⟨depConditionDep.add _ _ _ _ h h', by
    rw [map_add]
    exact add_le_add (h.finrankBound_28 hu) (h'.finrankBound_28 hu')⟩

omit [Fintype ι] in
theorem depConditionSingle (β : elimInr dep) {k : ℕ} (hk : k ≤ β.1.2) :
    DepCondition p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - k))) (Finsupp.single β (p ^ (β.1.2 - k))) := by
  have hp := castPosOutLt (p := p)
  intro l
  rw [finsuppEqPow_5, depEq]
  split_ifs with h
  · subst h
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hk
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_lt β.2
    have e1 : β.1.2 - k = a := by omega
    have e2 : dep β.1.1 - 1 - k = a + b := by omega
    rw [Pi.single_eq_same, e1, e2, hb, ha]
    push_cast
    field_simp
    ring
  · rw [Pi.single_eq_of_ne' h]
    simp

variable (p) in
def subInProof_13 (a s : ProjectiveVarietiesCondition dep) : Prop := (∀ l, finsuppWeight p (valuationLtOne_2 {l}) s = finsuppWeight p (valuationLtOne_2 {l}) a) ∧ affineHeightImpl p a ≤ affineHeightImpl p s

variable (p) in
def AffineHeightCondition (a s : ProjectiveVarietiesCondition dep) : Prop := (∀ l, finsuppWeight p (valuationLtOne_2 {l}) s = finsuppWeight p (valuationLtOne_2 {l}) a) ∧ affineHeightImpl p a < affineHeightImpl p s

omit [Fact p.Prime] [Fintype ι] in
theorem depInProof_63 : AddCommMonoidData (subInProof_13 p (dep := dep)) where
  zero := ⟨fun _ => rfl, le_rfl⟩
  add a b s s' h h' := ⟨fun l => by rw [addIdentity_292, addIdentity_292, h.1, h'.1], by
    rw [affineHeightIdentity_9, affineHeightIdentity_9]
    exact add_le_add h.2 h'.2⟩

omit [Fact p.Prime] [Fintype ι] in
theorem addIdentityAddLtAddOfLtOfLe (a b s s' : ProjectiveVarietiesCondition dep) (h : AffineHeightCondition p a s) (h' : subInProof_13 p b s') : AffineHeightCondition p (a + b) (s + s') :=
  ⟨fun l => by rw [addIdentity_292, addIdentity_292, h.1, h'.1], by
    rw [affineHeightIdentity_9, affineHeightIdentity_9]
    exact add_lt_add_of_lt_of_le h.2 h'.2⟩

theorem DepConditionDegreeCondition.finsuppSingle_18 {β : elimInr dep} {s : ProjectiveVarietiesCondition dep} (h : DepConditionDegreeCondition p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - β.1.2))) s) :
    AffineHeightCondition p (Finsupp.single β 1) s := by
  have hp := castPosOutLt (p := p)
  have hdegImpl : ∀ l, finsuppWeight p (valuationLtOne_2 {l}) s = finsuppWeight p (valuationLtOne_2 {l}) (Finsupp.single β 1) := fun l => by
    have := depConditionSingle (p := p) β le_rfl l
    rw [Nat.sub_self, pow_zero] at this
    rw [h.1 l, this]
  have hβ : finsuppWeight p (valuationLtOne_2 {β.1.1}) s = 1 / (p : ℝ) ^ β.1.2 := by
    rw [hdegImpl, finsuppEqPow_5, depEq, ite_eq_left rfl, Nat.cast_one, one_mul]
  have hEquivFinIff : ∀ γ, s γ ≠ 0 → γ.1.1 = β.1.1 ∧ β.1.2 ≤ γ.1.2 := fun γ hγ => by
    have h1 := powBoundInProof_687 (p := p) hγ
    have hl : γ.1.1 = β.1.1 := by
      by_contra hNeInProof
      rw [hdegImpl, finsuppEqPow_5, depEq, ite_eq_right (Ne.symm hNeInProof), zero_div, mul_zero] at h1
      exact absurd h1 (not_le.2 (by positivity))
    rw [hl, hβ, one_div_le_one_div (by positivity) (by positivity), pow_le_pow_iff_right₀ pStrictBound] at h1
    exact ⟨hl, h1⟩
  obtain ⟨γ, hγ, hlt⟩ : ∃ γ, s γ ≠ 0 ∧ β.1.2 < γ.1.2 := by
    by_contra hn
    have hs : s = Finsupp.single β (s β) := by
      ext γ
      by_cases e : γ = β
      · simp [e]
      · rw [Finsupp.single_eq_of_ne e]
        by_contra hγ
        exact e (Subtype.ext (Prod.ext (hEquivFinIff γ hγ).1 (le_antisymm (not_lt.1 fun hlt => hn ⟨γ, hγ, hlt⟩)
          (hEquivFinIff γ hγ).2)))
    have h2 := h.2
    rw [hs, Finsupp.degree_single] at h2
    rw [hs, finsuppEqPow_5, depEq, ite_eq_left rfl, mul_eq_right₀ (by positivity), Nat.cast_eq_one] at hβ
    omega
  refine ⟨hdegImpl, ?_⟩
  have e : affineHeightImpl p (Finsupp.single β 1) = β.1.2 * finsuppWeight p (valuationLtOne_2 {β.1.1}) s := by
    rw [hβ, affineHeightImpl, Finsupp.weight_single, one_smul, mul_one_div]
  have key : ∀ γ : elimInr dep, s γ ≠ 0 → (β.1.2 : ℝ) * (s γ * (valuationLtOne_2 {β.1.1} γ.1.1 / (p : ℝ) ^ γ.1.2)) =
      s γ * (β.1.2 / (p : ℝ) ^ γ.1.2) := fun γ hγ => by
    rw [depEq, ite_eq_left (hEquivFinIff γ hγ).1]
    ring
  rw [e, finsuppWeight, affineHeightImpl, expBoundEqIci, expBoundEqIci, Finset.mul_sum]
  refine Finset.sum_lt_sum (fun γ _ => ?_) ⟨γ, Finset.mem_univ _, ?_⟩
  · by_cases h0 : s γ = 0
    · simp [h0]
    · rw [key γ h0]
      gcongr
      exact (hEquivFinIff γ h0).2
  · rw [key γ hγ]
    have : (0 : ℝ) < s γ := Nat.cast_pos.2 (Nat.pos_of_ne_zero hγ)
    gcongr

theorem DepCondition.logBound_12 {l : ι} {n : ℕ} {s : ProjectiveVarietiesCondition dep} (h : DepCondition p (Pi.single l n) s) (hn : p ^ dep l ≤ n) (D : ℕ) :
    (p : ℝ) ≤ ∑ β, ((p ^ D * s β : ℕ) : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
  have hp := castPosOutLt (p := p)
  have h1 : (p : ℝ) ≤ finsuppWeight p (valuationLtOne_2 {l}) s := by
    rw [h l, Pi.single_eq_same, le_div_iff₀ (by positivity), mul_comm]
    gcongr
    exact_mod_cast hn
  rw [finsuppWeight, expBoundEqIci] at h1
  refine h1.trans (Finset.sum_le_sum fun β _ => ?_)
  have e : ((p ^ D * s β : ℕ) : ℝ) / (p : ℝ) ^ (D + β.1.2) = s β * (1 / (p : ℝ) ^ β.1.2) := by
    push_cast
    rw [pow_add]
    field_simp
  rw [e, depEq]
  gcongr
  split_ifs <;> norm_num

theorem rangeLePow_5 (D j : ℕ) : ∑ i ∈ Finset.range D, p ^ (j + 1) * p ^ i ≤ 2 * p ^ (D + j) := by
  induction D with
  | zero => simp
  | succ D ih =>
    have h2 : 2 * p ^ (D + j) ≤ p * p ^ (D + j) := Nat.mul_le_mul_right _ (Fact.out : p.Prime).two_le
    have e1 : p ^ (j + 1) * p ^ D = p * p ^ (D + j) := by ring
    have e2 : p ^ (D + 1 + j) = p * p ^ (D + j) := by ring
    rw [Finset.sum_range_succ, e1, e2]
    omega

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ProdEqOneDepTheory
