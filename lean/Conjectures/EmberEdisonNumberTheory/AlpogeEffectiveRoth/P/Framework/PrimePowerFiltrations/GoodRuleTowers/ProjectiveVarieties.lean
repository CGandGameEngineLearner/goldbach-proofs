module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisReductionEstimates.UniformModularVariables.FoundationsLemmas

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits

export ArithmeticProofFramework.ResidueGeometry (MixedSampleSpace productUniformMeasure Loc eventProbability IsUniformLocal Indep moveVar)
abbrev subgroupEquiv := ArithmeticProofFramework.renamingGroup MixedAlphabetIndex
noncomputable def fderivEqAdd {α : Type*} [MeasurableSpace α] (p q : Measure α) : ℝ := ⨆ A : Set α, |p.real A - q.real A|
noncomputable def measureInProof_4 (z : ℝ) : Measure ℤ := ProbabilityTheory.uniformOn (Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋)

structure UltrafilterFilterAtTopUniformOnData where
  U : Ultrafilter ℕ
  hU : (U : Filter ℕ) ≤ atTop
  J : ℕ → ℝ
  hJImpl : Tendsto J atTop atTop
  n : ℕ

noncomputable def UltrafilterFilterAtTopUniformOnData.P₀ (R : UltrafilterFilterAtTopUniformOnData) (i : ℕ) : ℕ := ⌈R.J i ^ 10⌉₊
noncomputable def UltrafilterFilterAtTopUniformOnData.logInProof_17 (R : UltrafilterFilterAtTopUniformOnData) (i : ℕ) : ℝ := Real.log (R.J i) ^ 2

abbrev submoduleProjectiveVarieties := ℕ → MixedSampleSpace → ℤ
abbrev ProjectiveVarietiesImpl := ℕ → subgroupEquiv
abbrev uniformOnInProof := ℕ → ℤ

@[simp] theorem mulIdentity_127 (u : uniformOnInProof) (Z : submoduleProjectiveVarieties) (i : ℕ) (ω : MixedSampleSpace) : (u • Z) i ω = u i * Z i ω := rfl
instance : MulAction ProjectiveVarietiesImpl submoduleProjectiveVarieties where
  smul g Z i := moveVar (g i) (Z i)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
abbrev coeffEqSupport (u : ℕ → ℕ) : uniformOnInProof := fun i => (u i : ℤ)
instance (P : Nat.Primes) : Fact (P : ℕ).Prime := ⟨P.2⟩
instance (P : Nat.Primes) (n : ℕ) : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩

namespace UltrafilterFilterAtTopUniformOnData
variable (R : UltrafilterFilterAtTopUniformOnData)

noncomputable def mvPolynomialIffHyperfilter (f : ℕ → ℝ) : ℝ := limUnder (R.U : Filter ℕ) f
def FilterRealCondition (δ : ℕ → ℝ) : Prop := δ =O[(R.U : Filter ℕ)] fun i => 1 / R.J i
def RealCondition_2 (Z Z' : submoduleProjectiveVarieties) : Prop := R.FilterRealCondition fun i => productUniformMeasure.real {ω | Z i ω ≠ Z' i ω}
def FilterLogCondition_2 {σ : Type} [Fintype σ] (Z Z' : σ → submoduleProjectiveVarieties) : Prop :=
  R.FilterRealCondition fun i => fderivEqAdd (productUniformMeasure.map fun ω α => Z α i ω) (productUniformMeasure.map fun ω α => Z' α i ω)
noncomputable def logHeightLeFinrank_2 (z : ℕ → ℝ) : ℝ := R.mvPolynomialIffHyperfilter fun i => z i / R.J i
def FilterLogCondition (z : ℕ → ℝ) : Prop :=
  (∀ᶠ i in (R.U : Filter ℕ), R.logInProof_17 i ≤ z i) ∧ ∃ c < 2, ∀ᶠ i in (R.U : Filter ℕ), z i ≤ c * R.J i
def LocMeasureCondition_2 {σ : Type} [Fintype σ] (Z : σ → submoduleProjectiveVarieties) (z : σ → ℕ → ℝ) : Prop :=
  (∀ α i, Loc (Z α i)) ∧ (∀ α, R.FilterLogCondition (z α)) ∧
    R.FilterRealCondition fun i => fderivEqAdd (productUniformMeasure.map fun ω α => Z α i ω) (Measure.pi fun α => measureInProof_4 (z α i))
def MeasureUniformOnCondition (Z : submoduleProjectiveVarieties) (z : ℕ → ℝ) : Prop := R.LocMeasureCondition_2 (fun _ : Unit => Z) fun _ => z
def MeasureUniformOnCondition_3 {σ : Type} [Fintype σ] (Z : σ → submoduleProjectiveVarieties) (Q : σ → ℕ → ℕ) : Prop :=
  R.FilterRealCondition fun i => fderivEqAdd (productUniformMeasure.map fun ω α => Z α i ω % Q α i)
    (Measure.pi fun α => ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) (Q α i)))
def FilterExpCondition_2 (u : uniformOnInProof) : Prop := ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), (|u i| : ℝ) ≤ Real.exp (C * R.J i)
def BelowInProof (Y : submoduleProjectiveVarieties) (N : ℕ → ℝ) : Prop := R.FilterRealCondition fun i => productUniformMeasure.real {ω | N i < |(Y i ω : ℝ)|}

noncomputable def subInProof (i : ℕ) : Finset ℕ := (Finset.Icc (R.P₀ i) ⌊2 * R.J i ^ 10⌋₊).filter Nat.Prime
noncomputable def ncardCard (A : Set (ℕ × ℕ)) (i : ℕ) : ℝ :=
  (({P | P ∈ R.subInProof i ∧ (i, P) ∉ A} : Set ℕ).ncard : ℝ) / (R.subInProof i).card
theorem tendstoNcardCard_2 : Tendsto (R.ncardCard Set.univ) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.congr fun i => by simp [ncardCard]
theorem tendstoNcardCard_3 {A B : Set (ℕ × ℕ)} (h : Tendsto (R.ncardCard A) (R.U : Filter ℕ) (𝓝 0)) (hAB : A ⊆ B) :
    Tendsto (R.ncardCard B) (R.U : Filter ℕ) (𝓝 0) := by
  refine squeeze_zero (fun i => by unfold ncardCard; positivity) (fun i => ?_) h
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (Nat.cast_nonneg _)
  exact Set.ncard_le_ncard (fun P hP => ⟨hP.1, fun hA => hP.2 (hAB hA)⟩)
    ((R.subInProof i).finite_toSet.subset fun P hP => hP.1)
theorem tendstoNcardCard {A B : Set (ℕ × ℕ)} (h : Tendsto (R.ncardCard A) (R.U : Filter ℕ) (𝓝 0))
    (h' : Tendsto (R.ncardCard B) (R.U : Filter ℕ) (𝓝 0)) : Tendsto (R.ncardCard (A ∩ B)) (R.U : Filter ℕ) (𝓝 0) := by
  refine squeeze_zero (fun i => by unfold ncardCard; positivity) (fun i => ?_) (by simpa using h.add h')
  have hsplit : ({P | P ∈ R.subInProof i ∧ (i, P) ∉ A ∩ B} : Set ℕ) =
      {P | P ∈ R.subInProof i ∧ (i, P) ∉ A} ∪ {P | P ∈ R.subInProof i ∧ (i, P) ∉ B} := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union]
    tauto
  unfold ncardCard
  rw [← add_div, hsplit]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Set.ncard_union_le _ _
def algebraMapGt : Filter (ℕ × ℕ) where
  sets := {A | Tendsto (R.ncardCard A) (R.U : Filter ℕ) (𝓝 0)}
  univ_sets := R.tendstoNcardCard_2
  sets_of_superset := R.tendstoNcardCard_3
  inter_sets := R.tendstoNcardCard
def filterPrimes : Filter (ℕ × Nat.Primes) := R.algebraMapGt.comap fun p => (p.1, p.2.1)
def MeasureUniformOnCondition_2 {σ : Type} [Fintype σ] (Z : σ → submoduleProjectiveVarieties) : Prop :=
  (fun p : ℕ × ℕ => fderivEqAdd (productUniformMeasure.map fun ω α => Z α p.1 ω % (p.2 : ℤ) ^ R.n)
    (Measure.pi fun _ => ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) ((p.2 : ℤ) ^ R.n)))) =O[R.algebraMapGt]
    fun p => 1 / R.J p.1

def ProdRealCondition {τ : Type} [Fintype τ] (Z : submoduleProjectiveVarieties) (V : τ → submoduleProjectiveVarieties) : Prop :=
  R.FilterRealCondition fun i => fderivEqAdd (productUniformMeasure.map fun ω => (Z i ω, fun β => V β i ω)) ((productUniformMeasure.map (Z i)).prod (productUniformMeasure.map fun ω β => V β i ω))
def RealZMODCondition (Q : ℕ → ℕ) (Z Z' : submoduleProjectiveVarieties) : Prop := R.FilterRealCondition fun i => productUniformMeasure.real {ω | ¬ Z i ω ≡ Z' i ω [ZMOD Q i]}
def subfieldInProof_2 {σ : Type} [Fintype σ] (Z : σ → submoduleProjectiveVarieties) (t : σ → ℝ) : Prop :=
  ∀ Q : σ → ℕ → ℕ, (∀ α i, 1 ≤ Q α i) → (∀ α, R.FilterExpCondition_2 (coeffEqSupport (Q α))) →
    (∀ α, Q α = 1 ∨ R.logHeightLeFinrank_2 (fun i => Real.log (Q α i)) < t α) → R.MeasureUniformOnCondition_3 Z Q
def FilterPrimesPrimesCondition {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → submoduleProjectiveVarieties)
    (E : ∀ p : ℕ × Nat.Primes, σ → MixedSampleSpace → ZMod ((p.2 : ℕ) ^ R.n)) : Prop :=
  (∀ᶠ p in R.filterPrimes, IsUniformLocal fun ω α => E p α ω) ∧
    (fun p : ℕ × Nat.Primes => eventProbability fun ω => ∃ α, E p α ω ≠ (Z α p.1 ω : ZMod ((p.2 : ℕ) ^ R.n))) =O[R.filterPrimes]
      fun p => 1 / R.J p.1

def ProjectiveVarietiesPairwiseCondition {ι : Type} (H : ι → Set ProjectiveVarietiesImpl) : Prop :=
  ∃ (g : ProjectiveVarietiesImpl) (I : ι → ℕ → Finset MixedAlphabetIndex), (∀ i, Pairwise fun a b => Disjoint (I a i) (I b i)) ∧
    ∀ a, H a = {h | ∀ i ω, ∀ m ∈ I a i, ((g i)⁻¹ * h i * g i : subgroupEquiv).1 ω m = ω m}
end UltrafilterFilterAtTopUniformOnData

end ArithmeticProofFramework.Ultralimits
