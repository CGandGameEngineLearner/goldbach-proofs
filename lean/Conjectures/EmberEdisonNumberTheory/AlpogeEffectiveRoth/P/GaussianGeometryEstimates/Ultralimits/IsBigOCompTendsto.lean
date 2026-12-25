module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.RandomIntegerVariables.PairwiseGtDisjoint
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.RandomIntegerVariables.Polynomial

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits

namespace UltrafilterFilterAtTopUniformOnData
open IndexOfDiscreteTheory
variable {R : UltrafilterFilterAtTopUniformOnData} {σ τ : Type} [Fintype σ] [Fintype τ]
theorem addGt_9 {Z : submoduleProjectiveVarieties} {z} {V : τ → submoduleProjectiveVarieties} (h : R.MeasureUniformOnCondition Z z) (l : ∀ β i, Loc (V β i)) (hi : R.ProdRealCondition Z V)
    (f : ℕ → (τ → ℤ) → ℤ)
    (hb : ∃ C : ℝ, R.BelowInProof (fun i ω => f i fun β => V β i ω) fun i => C * Real.exp (z i) / R.J i) :
    R.MeasureUniformOnCondition (fun i ω => Z i ω + f i fun β => V β i ω) z ∧ R.ProdRealCondition (fun i ω => Z i ω + f i fun β => V β i ω) V := by
  obtain ⟨C, hb⟩ := hb
  obtain ⟨locInProof_68, hz, -⟩ := locIff_2.1 h
  have locFinrankCondition := fun i => ResidueGeometry.Loc.productSubmodules fun β => l β i
  refine MeasureProdCondition.measureFIdentity ?_ (fun i => ((locInProof_68 i).evalEqZero (locFinrankCondition i)).comp fun c => c.1 + f i c.2) l hz
  refine fIdentity_5 (IsBigO.add (fIdentityLocIff h hi) (IsBigO.add (mulOneDivIsBigOReflGt (2 * |C|)) hb)) (fun _ => valueNonneg_27 _ _) ?_
  filter_upwards [valuePos_18] with i hJImpl
  refine (measureBound_3 (locInProof_68 i) (locFinrankCondition i) (z i) (f i) (C * Real.exp (z i) / R.J i)).trans (le_of_eq ?_)
  rw [abs_div, abs_mul, abs_of_pos hJImpl, abs_of_pos (Real.exp_pos _)]
  congr 2
  field_simp
theorem updateGt_3 [DecidableEq σ] {Z : σ → submoduleProjectiveVarieties} {z : σ → ℕ → ℝ} (h : R.LocMeasureCondition_2 Z z) (α : σ)
    (f : ℕ → (σ → ℤ) → ℤ) (hf : ∀ i, DependsOn (f i) {α}ᶜ)
    (hb : ∃ C : ℝ, R.BelowInProof (fun i ω => f i fun β => Z β i ω) fun i => C * Real.exp (z α i) / R.J i) :
    R.LocMeasureCondition_2 (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z ∧
      R.FilterLogCondition_2 Z (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) := by
  let e : {β // β ≠ α} ↪ σ := Function.Embedding.subtype _
  let g : ℕ → ({β // β ≠ α} → ℤ) → ℤ := fun i v => f i fun β => if hβ : β = α then 0 else v ⟨β, hβ⟩
  have hg : ∀ i ω, (g i fun β => (Z ∘ e) β i ω) = f i fun β => Z β i ω := fun i ω =>
    hf i fun β hβ => dite_eq_right hβ
  have h₁ := addGt_9 (h.addGtLog α) (V := Z ∘ e) (fun β i => h.1 _ i) (h.measureGtMono α e fun β => β.2) g
    (by simpa only [hg] using hb)
  simp only [hg] at h₁
  have h₂ := ((h.comp e).option h₁.1 h₁.2).comp (Equiv.optionSubtypeNe α).symm.toEmbedding
  have h₃ : R.LocMeasureCondition_2 (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z := by
    convert h₂ using 1 <;> funext β <;> by_cases hβ : β = α
    · simp [hβ]
    · simp [hβ, e]
    · simp [hβ]
    · simp [hβ, e]
  exact ⟨h₃, h.monoValueNonneg h₃⟩
theorem measureFIdentityFIdentity {Z₁ Z₀ : submoduleProjectiveVarieties} {z} {V : τ → submoduleProjectiveVarieties} (l₁ : ∀ i, Loc (Z₁ i)) (l₀ : ∀ i, Loc (Z₀ i)) (l : ∀ β i, Loc (V β i))
    (hz : R.FilterLogCondition z) (u : ℕ → ℕ) (hu : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧ R.J i * u i ≤ Real.exp (z i))
    (h : R.FilterRealCondition fun i => fderivEqAdd (productUniformMeasure.map fun ω => ((Z₁ i ω, Z₀ i ω), fun β => V β i ω))
      (((measureInProof_4 (z i - Real.log (u i))).prod (ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) (u i)))).prod
        (productUniformMeasure.map fun ω β => V β i ω))) :
    R.MeasureUniformOnCondition (coeffEqSupport u • Z₁ + Z₀) z ∧ R.ProdRealCondition (coeffEqSupport u • Z₁ + Z₀) V := by
  refine MeasureProdCondition.measureFIdentity ?_ (fun i => ((l₁ i).evalEqZero (l₀ i)).comp fun c => u i * c.1 + c.2) l hz
  refine fIdentity_5 (IsBigO.add h (expGt_6 (hu.mono fun _ h => h.2))) (fun _ => valueNonneg_27 _ _) ?_
  filter_upwards [hu] with i hu
  have := isProbabilityMeasureMeasure_2 (z i) hu.1
  exact (prodBound_5 ((l₁ i).evalEqZero (l₀ i)) (ResidueGeometry.Loc.productSubmodules fun β => l β i) _ _ fun c => (u i : ℤ) * c.1 + c.2).trans
    (add_le_add le_rfl (measureLeExp_3 _ hu.1))
theorem LocMeasureCondition_2.detNeAlgebraMap {Z : σ → submoduleProjectiveVarieties} {z} (h : R.LocMeasureCondition_2 Z z) : R.subfieldInProof_2 Z fun α => R.logHeightLeFinrank_2 (z α) := by
  intro Q h1 hE hQ
  have hα : ∀ α, R.FilterRealCondition fun i => fderivEqAdd ((measureInProof_4 (z α i)).map fun x => x % (Q α i : ℤ)) (measureInProof_6 (Q α i)) := fun α => by
    rcases hQ α with hQ | hQ
    · simp only [hQ, Pi.one_apply, Nat.cast_one, measureIdentity_14, valueEqZero_39]
      exact isBigO_zero _ _
    · exact fIdentity_5 (expGt_6 (mulLeExp_5 (h.2.1 α) (h1 α) (hE α) hQ)) (fun _ => valueNonneg_27 _ _)
        (Eventually.of_forall fun i => measureLeExp _ (h1 α i))
  refine fIdentity_5 (IsBigO.add h.2.2 (IsBigO.sum (s := Finset.univ) fun α _ => hα α)) (fun _ => valueNonneg_27 _ _)
    (Eventually.of_forall fun i => ?_)
  exact (measureBound_2 (fun α => h.1 α i) _ (fun α => by exact_mod_cast h1 α i) _).trans
    (add_le_add le_rfl ((measureBound _ _ fun α => h1 α i).trans_eq (by rw [Finset.sum_apply])))
theorem subfieldInProof_2.comp {Z : σ → submoduleProjectiveVarieties} {t} (h : R.subfieldInProof_2 Z t) (l : ∀ α i, Loc (Z α i)) (e : τ ↪ σ) : R.subfieldInProof_2 (Z ∘ e) (t ∘ e) := by
  intro Q h1 hE hQ
  let Q' : σ → ℕ → ℕ := Function.extend e Q 1
  have hinImpl : ∀ β, Q' (e β) = Q β := fun β => e.injective.extend_apply _ _ β
  have hcaseImpl : ∀ α, (∃ β, α = e β) ∨ Q' α = 1 := fun α => by
    by_cases hα : ∃ β, e β = α
    · exact Or.inl (hα.imp fun _ => Eq.symm)
    · exact Or.inr (Function.extend_apply' _ _ _ hα)
  have h1Impl : ∀ α i, 1 ≤ Q' α i := fun α i => by
    rcases hcaseImpl α with ⟨β, rfl⟩ | hα
    · rw [hinImpl]
      exact h1 β i
    · simp [hα]
  have h' := h Q' h1Impl (fun α => ?_) fun α => ?_
  · refine fIdentity_5 h' (fun _ => valueNonneg_27 _ _) (Eventually.of_forall fun i => ?_)
    have := fun α => isProbabilityMeasureMeasure (u := Q' α i) (by exact_mod_cast h1Impl α i)
    have hle := discreteMeasurableSpaceLe ((ResidueGeometry.Loc.productSubmodules fun α => l α i).comp fun x α => x α % (Q' α i : ℤ)) (fun x β => x (e β))
      (Measure.pi fun α => measureInProof_6 (Q' α i))
    rw [measureIdentity_11] at hle
    simpa only [Function.comp_def, hinImpl] using hle
  · rcases hcaseImpl α with ⟨β, rfl⟩ | hα
    · rw [hinImpl]
      exact hE β
    · rw [hα]
      exact cGt 1
  · rcases hcaseImpl α with ⟨β, rfl⟩ | hα
    · rw [hinImpl]
      exact hQ β
    · exact Or.inl hα
theorem existsRealZMODCondition {X Y X₂ Y₂ : submoduleProjectiveVarieties} {x y} (h : R.LocMeasureCondition_2 ![X, Y] ![x, y]) (h₂ : R.LocMeasureCondition_2 ![X₂, Y₂] ![x, y])
    (Q : ℕ → ℕ) (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i)) (hX : R.RealZMODCondition Q X X₂) :
    ∃ X₃, R.LocMeasureCondition_2 ![X₃, Y] ![x, y] ∧ R.LocMeasureCondition_2 ![X₃, Y₂] ![x, y] ∧ R.RealZMODCondition Q X X₃ ∧ R.RealZMODCondition Q X₃ X₂ := by
  have naturalInProof_3 : ∀ i, Loc (X i) := h.1 0
  have naturalInProof_2 : ∀ i, Loc (Y i) := h.1 1
  have hLocIdentity_29 : ∀ i, Loc (X₂ i) := h₂.1 0
  have hLocIdentity_62 : ∀ i, Loc (Y₂ i) := h₂.1 1
  have hx : R.FilterLogCondition x := h.2.1 0
  have l : ∀ α i, Loc (![X, Y, X₂, Y₂] α i) := fun α => by fin_cases α <;> assumption
  obtain ⟨W, hW, hi⟩ := indepFunGt l hx
  have liftInProof := (locIff_2.1 hW).1
  have key : ∀ {A B : submoduleProjectiveVarieties}, R.LocMeasureCondition_2 ![A, B] ![x, y] →
      (∀ i, ProbabilityTheory.IndepFun (W i) (fun ω => (A i ω, fun _ : Unit => B i ω)) productUniformMeasure) →
      R.LocMeasureCondition_2 ![fun i ω => Q i * (W i ω / Q i) + A i ω % Q i, B] ![x, y] := fun {A B} hAB hind => by
    have hj : MeasureProdCondition R A x fun _ : Unit => B := fIdentityLocIff (hAB.addGtLog 0) (hAB.measureGtMono 0 (fun _ => 1) (by simp))
    have hn := expGt_6 (hQ.mono fun _ h => h.2)
    have h₃ := measureFIdentityFIdentity (Z₁ := fun i ω => W i ω / Q i) (Z₀ := fun i ω => A i ω % Q i) (V := fun _ : Unit => B)
      (fun i => (liftInProof i).comp (· / (Q i : ℤ))) (fun i => (hAB.1 0 i).comp (· % (Q i : ℤ))) (fun _ => hAB.1 1) hx Q hQ
      (fIdentity_5 (((locIff_2.1 hW).2.2.add hn).add (IsBigO.add hj hn)) (fun _ => valueNonneg_27 _ _)
        (hQ.mono fun i hQ => prodLeMeasure (liftInProof i) (hAB.1 0 i) ((hAB.1 1 i).comp fun b _ => b) (x i) hQ.1 (hind i)))
    exact optionFinCases_2 h₃.1 (hAB.addGtLog 1) h₃.2
  have c₁ := key h fun i => (hi i).comp (φ := id) (ψ := fun v : Fin 4 → ℤ => (v 0, fun _ : Unit => v 1))
    measurable_id Measurable.of_discrete
  have c₂ := key h₂ fun i => (hi i).comp (φ := id) (ψ := fun v : Fin 4 → ℤ => (v 2, fun _ : Unit => v 3))
    measurable_id Measurable.of_discrete
  have hmodImpl : ∀ i ω, X i ω ≡ Q i * (W i ω / Q i) + X i ω % Q i [ZMOD Q i] := fun i ω => by simp [Int.ModEq]
  have l₃ : ∀ α i, Loc (![fun i ω => Q i * (W i ω / Q i) + X i ω % Q i, Y₂] α i) := fun α => by
    fin_cases α
    exacts [c₁.1 0, hLocIdentity_62]
  refine ⟨_, c₁, c₂.monoValueNonneg_2 l₃ (monoValueNonneg_3 c₂.1 l₃ fun α => ?_), ?_, ?_⟩
  · fin_cases α
    · refine fIdentity_5 hX (fun _ => measureReal_nonneg)
        (Eventually.of_forall fun i => measureReal_mono fun ω hω hc => hω ?_)
      exact congrArg (Q i * (W i ω / Q i) + ·) hc.symm
    · exact RealCondition_2.reflImpl _
  · simp only [RealZMODCondition, hmodImpl, not_true, Set.ofPred_false, measureReal_empty]
    exact isBigO_zero _ _
  · exact fIdentity_5 hX (fun _ => measureReal_nonneg)
      (Eventually.of_forall fun i => measureReal_mono fun ω hω hc => hω ((hmodImpl i ω).symm.trans hc))

section SubmoduleCondition_2
variable [DecidableEq σ] [DecidableEq τ]
theorem zModLePow {Z : σ → submoduleProjectiveVarieties} (l : ∀ α i, Loc (Z α i)) (h : R.MeasureUniformOnCondition_2 Z) : ∃ E, R.FilterPrimesPrimesCondition Z E := by
  choose E hE hEImpl using fun p : ℕ × Nat.Primes =>
    zModLeMeasure (q := (p.2 : ℕ) ^ R.n) (Z := fun α => Z α p.1) fun α => l α p.1
  exact ⟨E, Eventually.of_forall hE,
    fIdentity_5 (primesIff.1 h) (fun _ => valueNonneg_6 _) (Eventually.of_forall hEImpl)⟩
theorem FilterPrimesPrimesCondition.primesIffFIdentity {Z : σ → submoduleProjectiveVarieties} {E} (h : R.FilterPrimesPrimesCondition Z E) (l : ∀ α i, Loc (Z α i)) : R.MeasureUniformOnCondition_2 Z :=
  primesIff.2 (fIdentity_5 h.2 (fun _ => valueNonneg_27 _ _) (h.1.mono fun p hp => measureNeZMod (fun α => l α p.1) hp))
theorem FilterPrimesPrimesCondition.comp {Z : σ → submoduleProjectiveVarieties} {E} (h : R.FilterPrimesPrimesCondition Z E) (e : τ ↪ σ) : R.FilterPrimesPrimesCondition (Z ∘ e) fun p => E p ∘ e :=
  fIdentityValueNonnegGt h (fun _ => AddMonoidHom.pi fun β => Pi.evalAddMonoidHom _ (e β))
    (Eventually.of_forall fun _ => e.injective.surjective_comp_right) fun _ _ => rfl
theorem FilterPrimesPrimesCondition.smul {Z : σ → submoduleProjectiveVarieties} {E} (h : R.FilterPrimesPrimesCondition Z E) (l : ∀ α i, Loc (Z α i)) (g : ProjectiveVarietiesImpl) :
    R.FilterPrimesPrimesCondition (fun α => g • Z α) fun p α => moveVar (g p.1) (E p α) := by
  refine ⟨h.1.mono fun p hp => hp.locInProof (g p.1), fIdentity_5 h.2 (fun _ => valueNonneg_6 _) (h.1.mono fun p hp => ?_)⟩
  exact (ResidueGeometry.locIdentity_2 (g p.1) ((hp.1.evalEqZero (ResidueGeometry.Loc.productSubmodules fun α => l α p.1)).comp
    fun c => ∃ α, c.1 α ≠ (c.2 α : ZMod _))).le
theorem FilterPrimesPrimesCondition.fIdentityIsBigO {Z Z' : σ → submoduleProjectiveVarieties} {E} (h : R.FilterPrimesPrimesCondition Z E) (e : ∀ α, R.RealCondition_2 (Z α) (Z' α)) : R.FilterPrimesPrimesCondition Z' E := by
  refine ⟨h.1, fIdentity_5 (h.2.add (IsBigO.sum (s := Finset.univ) fun α _ => IsBigO.comp_tendsto (e α) R.tendstoFilterPrimes))
    (fun _ => valueNonneg_6 _) (Eventually.of_forall fun p => ?_)⟩
  have hsub : {ω | ∃ α, E p α ω ≠ (Z' α p.1 ω : ZMod _)} ⊆
      {ω | ∃ α, E p α ω ≠ (Z α p.1 ω : ZMod _)} ∪ ⋃ α, {ω | Z α p.1 ω ≠ Z' α p.1 ω} := by
    rintro ω ⟨α, hα⟩
    by_cases hZImpl : Z α p.1 ω = Z' α p.1 ω
    · exact Or.inl ⟨α, by rwa [hZImpl]⟩
    · exact Or.inr (Set.mem_iUnion.2 ⟨α, hZImpl⟩)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_))
  exact (measureReal_iUnion_fintype_le _).trans_eq (by rw [Finset.sum_apply]; rfl)
theorem FilterPrimesPrimesCondition.mvPolynomialDvdAeval {Z : σ → submoduleProjectiveVarieties} {E} (h : R.FilterPrimesPrimesCondition Z E) {α γ : σ} (hNeInProof : α ≠ γ) {β χ : uniformOnInProof} (hβ : R.FilterExpCondition_2 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) : R.FilterPrimesPrimesCondition (Function.update Z α (β • Z α + χ • Z γ)) fun p =>
      Function.update (E p) α fun ω => (β p.1 : ZMod _) * E p α ω + (χ p.1 : ZMod _) * E p γ ω := by
  have := fIdentityValueNonnegGt h (Z' := Function.update Z α (β • Z α + χ • Z γ))
    (fun p => polynomialInProof_8 α γ (β p.1 : ZMod _) (χ p.1 : ZMod _))
    ((filterPrimesIsUnit hβ h0).mono fun p hp => surjectivePolynomial hNeInProof hp _) fun p ω => by
      funext δ
      by_cases hδ : δ = α <;> simp [polynomialInProof_8, hδ]
  convert this using 1
  funext p δ ω
  by_cases hδ : δ = α
  · subst hδ
    simp [polynomialInProof_8]
  · simp [polynomialInProof_8, hδ]
end SubmoduleCondition_2

theorem LocMeasureCondition_2.cardCompTendsto {Z : σ → submoduleProjectiveVarieties} {z : σ → ℕ → ℝ} (h : R.LocMeasureCondition_2 Z z) : R.MeasureUniformOnCondition_2 Z := by
  have hn := (h.2.2.add (mulOneDivIsBigOReflGt (Fintype.card σ * 2))).comp_tendsto R.tendstoFilterPrimes
  refine primesIff.2 (fIdentity_5 hn (fun _ => valueNonneg_27 _ _) ?_)
  filter_upwards [powLeExp_9, R.tendstoFilterPrimes.eventually (eventually_all.2 fun α => (h.2.1 α).1),
    R.tendstoFilterPrimes.eventually valuePos_18] with p hp hz hJImpl
  have h1 : 1 ≤ (p.2 : ℕ) ^ R.n := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  refine (measureBound_2 (fun α => h.1 α p.1) _ (fun _ => by exact_mod_cast h1) _).trans
    (add_le_add le_rfl ((measureBound _ _ fun _ => h1).trans ?_))
  rw [mul_div_assoc, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun α _ => (measureLeExp _ h1).trans ?_
  rw [div_le_div_iff₀ (Real.exp_pos _) hJImpl]
  linarith [Real.exp_le_exp.2 (hz α)]
theorem MeasureUniformOnCondition_2.comp {Z : σ → submoduleProjectiveVarieties} (h : R.MeasureUniformOnCondition_2 Z) (l : ∀ α i, Loc (Z α i)) (e : τ ↪ σ) :
    R.MeasureUniformOnCondition_2 (Z ∘ e) := by
  classical
  obtain ⟨E, hE⟩ := zModLePow l h
  exact (hE.comp e).primesIffFIdentity fun β => l (e β)
theorem MeasureUniformOnCondition_2.monoValueNonneg_2 {Z Z' : σ → submoduleProjectiveVarieties} (h : R.MeasureUniformOnCondition_2 Z) (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i))
    (hl : R.FilterLogCondition_2 Z Z') : R.MeasureUniformOnCondition_2 Z' := by
  refine primesIff.2 (fIdentity_5 ((IsBigO.comp_tendsto hl.symm R.tendstoFilterPrimes).add (primesIff.1 h))
    (fun _ => valueNonneg_27 _ _) (Eventually.of_forall fun p => ?_))
  have h1 : 1 ≤ (p.2 : ℕ) ^ R.n := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have := measureBound_2 (fun α => l' α p.1) (fun _ => (((p.2 : ℕ) ^ R.n : ℕ) : ℤ)) (fun _ => by exact_mod_cast h1)
    (productUniformMeasure.map fun ω α => Z α p.1 ω)
  rwa [measureMapMapGt (ResidueGeometry.Loc.productSubmodules fun α => l α p.1)] at this
theorem MeasureUniformOnCondition_2.mvPolynomialDvdAeval [DecidableEq σ] {Z : σ → submoduleProjectiveVarieties} (h : R.MeasureUniformOnCondition_2 Z) (l : ∀ α i, Loc (Z α i)) {α γ : σ}
    (hNeInProof : α ≠ γ) {β χ : uniformOnInProof} (hβ : R.FilterExpCondition_2 β) (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) :
    R.MeasureUniformOnCondition_2 (Function.update Z α (β • Z α + χ • Z γ)) := by
  obtain ⟨E, hE⟩ := zModLePow l h
  refine (hE.mvPolynomialDvdAeval hNeInProof hβ h0).primesIffFIdentity fun δ i => ?_
  by_cases hδ : δ = α
  · rw [hδ, Function.update_self]
    exact ((l α i).evalEqZero (l γ i)).comp fun c => β i * c.1 + χ i * c.2
  · rw [Function.update_of_ne hδ]
    exact l δ i
end UltrafilterFilterAtTopUniformOnData

end ArithmeticProofFramework.Ultralimits
