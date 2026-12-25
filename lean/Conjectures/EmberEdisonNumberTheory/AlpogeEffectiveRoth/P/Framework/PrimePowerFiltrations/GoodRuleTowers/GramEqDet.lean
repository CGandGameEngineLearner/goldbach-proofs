module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.LeShift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction

theorem matrixIdentity_183 {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense] {σ : Type} [Fintype σ] {Γ : σ → Type}
    {Z : ∀ α, MixedSampleSpace → Γ α} (h : MutuallyIndependent Z) {𝒦 : σ → Set W.M.F} (flat : ∀ α, SmulBoxMatrixInfixlData (𝒦 α))
    (hN : ∀ α, ∀ x ∈ 𝒦 α, IsPolarToInvariants x ∧ IsFixedByStabilizer (Z α) x) : ∃ ℒ : Set W.M.F, SmulBoxMatrixInfixlData ℒ ∧ (∀ α, 𝒦 α ⊆ ℒ) ∧
      (∀ x ∈ ℒ, IsPolarToInvariants x ∧ IsFixedByStabilizer (fun ω α => Z α ω) x) ∧ ∀ x x' : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) → (∀ α, x' α ∈ 𝒦 α) →
        conePairing (boxSum Finset.univ x) (boxSum Finset.univ x') = ∑ α, conePairing (x α) (x' α) := by
  classical
  obtain ⟨Z', -, ind⟩ := isRatLeSqrt Unit (Loc.productSubmodules h.1)
  have prod := fun {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) =>
    matrixConditionEqDist h ind.symm (fun α => (flat α).coneGen) hN hx hx' (submoduleMatrixIsClosed Z').1.zero (submoduleMatrixIsClosed Z').1.zero
  simp only [boxEqTop, matrixEqZero_2, add_zero] at prod
  refine ⟨{y | ∃ x : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = boxSum Finset.univ x}, ⟨?_, ?_, ?_, ?_⟩, fun α x hx => ?_, ?_,
    fun x x' hx hx' => (prod hx hx').2.2.1⟩
  · exact ⟨fun _ => 0, fun α => (flat α).zero, (spanEqZero_3 fun _ _ => rfl).symm⟩
  · rintro c _ ⟨x, hx, rfl⟩
    exact ⟨_, fun α => (flat α).smul c _ (hx α), spanIdentity_3 c _ x⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact ⟨_, fun α => (flat α).box _ (hx α) _ (hx' α), (prod hx hx').2.2.2⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ _ ⟨z, hz, rfl⟩
    rw [(prod hx hx').2.2.2, (prod hz fun α => (flat α).box _ (hx α) _ (hx' α)).2.2.1, (prod hz hx).2.2.1,
      (prod hz hx').2.2.1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => (flat α).add _ (hx α) _ (hx' α) _ (hz α)
  · refine ⟨fun β => if β = α then x else 0, fun β => ?_, ?_⟩
    · beta_reduce
      split_ifs with e
      exacts [e ▸ hx, (flat β).zero]
    · rw [(flat α).spanIdentity_9 (Finset.mem_univ α) (by simpa using hx) fun β _ e => ite_eq_right e, ite_eq_left rfl]
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(prod hx hx).1, (submoduleMatrixIsClosed _).1.spanInProof fun α _ => (hN α _ (hx α)).2.mono fun _ _ e => congrFun e α⟩

namespace IsDenseHjTheory
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
  (T : ∀ l : Λ, SubReadSurjReadData D n η l) {σ : Type} [Fintype σ]

def gramEqDet (E : σ → MixedSampleSpace → ZMod (p ^ n)) (a : σ × Λ × Fin n → ℝ≥0) : W.M.F :=
  boxSum Finset.univ fun α => spanUniv_10 T (fun q => a (α, q)) (E α)

theorem submoduleIdentityUnivUniqueGt (E : MixedSampleSpace → ZMod (p ^ n)) (a : Unit × Λ × Fin n → ℝ≥0) :
    gramEqDet T (fun _ : Unit => E) a = spanUniv_10 T (fun q => a ((), q)) E := by
  rw [gramEqDet, Finset.univ_unique, spanIdentity_8]

variable [DecidableEq σ] [W.IsDense] (h : ParDisjointSpanSpanData p η Λ) {E : σ → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω α => E α ω)
include h hE

theorem spanUnivEqMatrix : ∃ ℒ : Set W.M.F, SmulBoxMatrixInfixlData ℒ ∧ (∀ α a, spanUniv_10 T a (E α) ∈ ℒ) ∧
    (∀ x ∈ ℒ, IsPolarToInvariants x ∧ IsFixedByStabilizer (fun ω α => E α ω) x) ∧
    ∀ a b, conePairing (gramEqDet T E a) (gramEqDet T E b) = ∑ α, conePairing (spanUniv_10 T (fun q => a (α, q)) (E α))
      (spanUniv_10 T (fun q => b (α, q)) (E α)) := by
  obtain ⟨valuationIdentity_2, ind⟩ := iffCardSubmoduleIndep.1 hE
  obtain ⟨ℒ, flat, sub, hN, prod⟩ :=
    matrixIdentity_183 ind (fun α => coneInProof_14 T (valuationIdentity_2 α) h) fun α x hx => matrixConditionSubmoduleMatrix (valuationIdentity_2 α) h hx
  exact ⟨ℒ, flat, fun α a => sub α (addMemIcc T _ a), hN, fun a b =>
    prod _ _ (fun α => addMemIcc T _ _) fun α => addMemIcc T _ _⟩

theorem addIdentity_18 (a b : σ × Λ × Fin n → ℝ≥0) : gramEqDet T E (a + b) = gramEqDet T E a ⊞₂ gramEqDet T E b := by
  obtain ⟨ℒ, flat, mem, -⟩ := spanUnivEqMatrix T h hE
  rw [gramEqDet, gramEqDet, gramEqDet, ← flat.spanIdentity_5 (fun α _ => mem α _) fun α _ => mem α _]
  exact spanIdentity fun α _ => addIdentity_7 T ((iffCardSubmoduleIndep.1 hE).1 α) h _ _

theorem matrixEqMin_5 (a b : σ × Λ × Fin n → ℝ≥0) : conePairing (gramEqDet T E a) (gramEqDet T E b) =
    ∑ α, ∑ l, ∑ j, ∑ j', (a (α, l, j) * b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * windowMass η := by
  obtain ⟨ℒ, -, -, -, prod⟩ := spanUnivEqMatrix T h hE
  rw [prod]
  exact Finset.sum_congr rfl fun α _ => matrixEqMin_6 T ((iffCardSubmoduleIndep.1 hE).1 α) h _ _

theorem flatMemGt {τ : Type} [Fintype τ] (i : τ ↪ σ) {a : σ × Λ × Fin n → ℝ≥0}
    (ha : ∀ q, q.1 ∉ Set.range i → a q = 0) : gramEqDet T E a = gramEqDet T (E ∘ i) fun q => a (i q.1, q.2) := by
  obtain ⟨ℒ, flat, mem, -⟩ := spanUnivEqMatrix T h hE
  exact flat.spanIdentity_19 i (fun α => mem α _) fun α hα => by
    rw [show (fun q => a (α, q)) = 0 from funext fun q => ha (α, q) hα, combEqZero]

theorem matrixConditionGt (a : σ × Λ × Fin n → ℝ≥0) : IsPolarToInvariants (gramEqDet T E a) ∧ IsFixedByStabilizer (fun ω α => E α ω) (gramEqDet T E a) :=
  let ⟨_, flat, mem, hN, _⟩ := spanUnivEqMatrix T h hE
  hN _ (flat.spanMembership fun α _ => mem α _)

theorem spanUnivIdentity_2 {α γ : σ} (e : α ≠ γ) (a : σ × Λ × Fin n → ℝ≥0) : gramEqDet T E a =
    (spanUniv_10 T (fun q => a (α, q)) (E α) ⊞₂ spanUniv_10 T (fun q => a (γ, q)) (E γ)) ⊞₂
      boxSum ((Finset.univ.erase α).erase γ) fun δ => spanUniv_10 T (fun q => a (δ, q)) (E δ) :=
  let ⟨_, flat, mem, _⟩ := spanUnivEqMatrix T h hE
  flat.spanIdentity_6 e fun δ => mem δ _

omit h [W.IsDense] in
theorem coordGt_2 {α γ : σ} (e : α ≠ γ) : IsUniformLocal (pairVariables (E α) (E γ)) :=
  hE.comp (cardEqFintypeCardCardSubtype ((Pi.evalAddMonoidHom (fun _ => ZMod (p ^ n)) α).prod (Pi.evalAddMonoidHom _ γ))
    fun y => ⟨Pi.single α y.1 + Pi.single γ y.2, by simp [e, e.symm]⟩)

omit h [W.IsDense] in
theorem updateGt_2 {α γ : σ} (e : α ≠ γ) (β : (ZMod (p ^ n))ˣ) (κ : ZMod (p ^ n)) :
    IsUniformLocal fun ω δ => Function.update E α (fun ω => β * E α ω + κ * E γ ω) δ ω := by
  let f : (σ → ZMod (p ^ n)) →+ σ → ZMod (p ^ n) :=
    { toFun := fun x => Function.update x α (β * x α + κ * x γ)
      map_zero' := by simp
      map_add' := fun x y => funext fun δ => by
        rcases eq_or_ne δ α with rfl | hδ
        · simp only [Function.update_self, Pi.add_apply]; ring
        · simp [hδ] }
  have surj : Function.Surjective f := fun y =>
    ⟨Function.update y α (β⁻¹ * (y α - κ * y γ)), by simp [f, e.symm]⟩
  convert hE.comp (cardEqFintypeCardCardSubtype f surj) using 3 with ω δ
  rcases eq_or_ne δ α with rfl | hδ
  · simp [f]
  · simp [f, hδ]

theorem updateIdentity (a : σ × Λ × Fin n → ℝ≥0) {α γ : σ} (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n)) (i : Fin 2)
    (e : α ≠ γ) (ha : ∀ l m, computableGtTail (fun q => a (α, q)) l (m + i) ≤ computableGtTail (fun q => a (γ, q)) l m) :
    gramEqDet T (Function.update E α fun ω => β * E α ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E γ ω) a = gramEqDet T E a := by
  have two := coordGt_2 hE e
  rw [spanUnivIdentity_2 T h (updateGt_2 hE e β _) e, spanUnivIdentity_2 T h hE e, Function.update_self, Function.update_of_ne e.symm,
    submoduleZMod_70 T h i χ ha _ _ (by simpa using updateGt two β 0), mulIdentity_97 T _ β (indepIff.1 two).1]
  refine congrArg _ (spanIdentity fun δ hδ => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

theorem distIdentity_52 {Δ : Type} {Z : MixedSampleSpace → Δ} (ind : Indep (fun ω α => E α ω) Z) (a b : σ × Λ × Fin n → ℝ≥0)
    {y y' : W.M.F} (hy : IsFixedByStabilizer Z y) (hy' : IsFixedByStabilizer Z y') :
    dist (gramEqDet T E a ⊞₂ y) (gramEqDet T E b ⊞₂ y') ^ 2 = dist (gramEqDet T E a) (gramEqDet T E b) ^ 2 + dist y y' ^ 2 :=
  (distIdentity_2 ind (matrixConditionGt T h hE a).1 (matrixConditionGt T h hE b).1 (addIdentity_18 T h hE a b ▸ (matrixConditionGt T h hE _).1)
    (matrixConditionGt T h hE a).2 (matrixConditionGt T h hE b).2 hy hy').1

private theorem spanGe (hp : 3 ≤ p) (a : σ × Λ × Fin n → ℝ≥0) : ∃ (Ξ : W.M.F) (γ : σ → ℕ → ℝ → ℝ≥0),
    (∀ α i, IsBoundedWeight p (γ α i)) ∧ IsAsymptotic Ξ (gramEqDet T E a) (boxSum Finset.univ fun α => digitFiltration D n (γ α) (E α)) := by
  have valuationIdentity_2 := (iffCardSubmoduleIndep.1 hE).1
  cases n with
  | zero =>
    refine ⟨0, 0, fun _ _ => constMeasure, iffDistMeasureHy.2 (spanIdentity fun α _ => ?_)⟩
    rw [spanUniv_10, digitFiltration, Finset.univ_eq_empty, spanEqZero, Finset.range_zero, spanEqZero]
  | succ m =>
    have one : ∀ α, natDegreeNeEval ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = E α := fun α => funext fun ω => by
      simp [natDegreeNeEval, Matrix.one_apply]
    have zModEqOne_2 : ∀ α i, submoduleZMod_14 i ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = digitAt p i ∘ E α := fun α i => by
      have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow m.succ_ne_zero (by omega)⟩
      have d₀ : digitAt p 0 (0 : ZMod (p ^ (m + 1))) = 0 := by simp [digitAt]
      have d₁ : digitAt p 0 (1 : ZMod (p ^ (m + 1))) = 1 := by simp [digitAt, ZMod.val_one]
      funext ω
      simp [submoduleZMod_14, natDegreeNeEval, Matrix.one_apply, apply_ite (digitAt p 0), d₀, d₁]
    have coneAckMembershipNe : ∀ α i, IsBoundedWeight p (∑ q : Λ × Fin (m + 1), if i ≤ (q.2 : ℕ) then a (α, q) • windowIndicator η q.1 else 0) :=
      fun α i => sumMembership_2 fun q _ => by
        split_ifs
        exacts [(indicatorBase_2 _ _).smul _, constMeasure]
    have := chartImpl hE 1 isUnit_one _ coneAckMembershipNe (fun α => spanUniv_10 T (fun q => a (α, q)) (E α))
      (fun α => by rw [one]; exact (eqvSpanIdentity T h _).eqv.aevalEqU (valuationIdentity_2 α))
      (fun α => by rw [one]; exact matrixGtIndicatorBase_2 T (valuationIdentity_2 α) h _) hp
    simp only [zModEqOne_2] at this
    exact ⟨_, _, coneAckMembershipNe, this⟩

theorem integrableLeDoubleFactorial (hp : 3 ≤ p) (a : σ × Λ × Fin n → ℝ≥0) : IntegrableDoubleFactorialCondition (gramEqDet T E a) := by
  obtain ⟨Ξ, γ, hγ, isOpenMemTarget⟩ := spanGe T h hE hp a
  have digits := zModGt hE
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun q : σ × Fin n => digitAt p q.2 ∘ E q.1) digits
  have sub := D.spanGtIndicatorIdentity hp (E := fun q : σ × Fin n => digitAt p q.2 ∘ E q.1) digits (fun q => γ q.1 q.2) fun q => hγ _ _
  rw [flat.spanIdentity_15 fun q => mem _ q (hγ _ _)] at sub
  rw [spanIdentity (u := fun α => digitFiltration D n (γ α) (E α)) fun α _ =>
    flat.spanIdentity_38 fun i hi => mem _ (α, ⟨i, hi⟩) (hγ α i)] at isOpenMemTarget
  rwa [IntegrableDoubleFactorialCondition, isOpenMemTarget.castGtNeSec.1, isOpenMemTarget.castGtNeSec.2.1]

end IsDenseHjTheory
end ArithmeticProofFramework.ResidueGeometry
