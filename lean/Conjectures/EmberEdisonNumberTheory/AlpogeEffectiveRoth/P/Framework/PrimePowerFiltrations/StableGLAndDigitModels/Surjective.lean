module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.ZModOnePoint
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanIdentity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

section ArithmeticRelativeFormCarrier
variable {τ Γ Δ Θ : Type} [Fintype τ] [DecidableEq τ] [Fintype Γ] {e : τ → MixedSampleSpace → Γ}

omit [Fintype τ] [DecidableEq τ] in
theorem IsUniformLocal.surjective {Z : MixedSampleSpace → Γ} (h : IsUniformLocal Z) : Function.Surjective Z := fun c => by
  by_contra hc
  have : Nonempty Γ := ⟨c⟩
  have e := h.2 c
  rw [eventProbability, Set.eq_empty_of_forall_notMem (s := {ω | Z ω = c}) fun ω hω => hc ⟨ω, hω⟩, measureReal_empty] at e
  exact (one_div_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne e

omit [Fintype τ] [DecidableEq τ] in
theorem IsUniformLocal.surjectiveHasRightInverse {Z Z' : MixedSampleSpace → Γ} (h : IsUniformLocal Z) (e : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') : IsUniformLocal Z' := by
  obtain ⟨r, hr⟩ := h.surjective.hasRightInverse
  have inj : Function.Injective (Z' ∘ r) := fun a b hab => by rw [← hr a, ← hr b]; exact (e _ _).2 hab
  have : Z' = Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj) ∘ Z :=
    funext fun ω => (e _ _).1 (hr (Z ω)).symm
  rw [this]
  exact h.comp (uniqueApplySymmApply _)

theorem zModGt_3 (he : IsUniformLocal fun ω a => e a ω) (P : τ → Prop) [DecidablePred P] :
    IsUniformLocal (pairVariables (fun ω (a : {a // P a}) => e a ω) fun ω (a : {a // ¬P a}) => e a ω) :=
  he.comp (uniqueApplySymmApply (Equiv.piEquivPiSubtypeProd P fun _ => Γ))

theorem indepGt_3 (he : IsUniformLocal fun ω a => e a ω) (P : τ → Prop) {Z : MixedSampleSpace → Δ} {Z' : MixedSampleSpace → Θ}
    (hZImpl : ∀ ω ω', (∀ a, P a → e a ω = e a ω') → Z ω = Z ω')
    (hZ' : ∀ ω ω', (∀ a, ¬P a → e a ω = e a ω') → Z' ω = Z' ω') : Indep Z Z' := by
  classical
  exact (indepIff.1 (zModGt_3 he P)).2.2.mono (fun ω ω' h => hZImpl ω ω' fun a ha => congrFun h ⟨a, ha⟩)
    fun ω ω' h => hZ' ω ω' fun a ha => congrFun h ⟨a, ha⟩

omit [Fintype τ] [DecidableEq τ] in
theorem coordGt_2 {E₁ E₂ : MixedSampleSpace → Γ} : (IsUniformLocal fun ω α => ![E₁, E₂] α ω) ↔ IsUniformLocal (pairVariables E₁ E₂) := by
  refine ⟨fun h => h.comp (uniqueApplySymmApply (finTwoArrowEquiv Γ)), fun h => ?_⟩
  convert h.comp (uniqueApplySymmApply (finTwoArrowEquiv Γ).symm) using 1
  funext ω α
  fin_cases α <;> rfl

variable {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense]
theorem spanIdentity_18 (he : IsUniformLocal fun ω a => e a ω) (s : Finset τ) {Z : MixedSampleSpace → Δ}
    (hZImpl : ∀ ω ω', Z ω = Z ω' ↔ ∀ a ∈ s, e a ω = e a ω') : entropyFiltration W Z = boxSum s fun a => entropyFiltration W (e a) := by
  obtain ⟨valuationIdentity_2, ind⟩ := iffCardSubmoduleIndep.1 he
  obtain ⟨𝒦, flat, mem, -⟩ := matrixConditionMembership (W := W) ind fun a => ⟨matrixCondition (valuationIdentity_2 a).1, submoduleMatrix_3 (valuationIdentity_2 a).1⟩
  have key : entropyFiltration W (fun ω (a : s) => e a ω) = boxSum s fun a => entropyFiltration W (e a) := by
    clear hZImpl
    induction s using Finset.induction_on with
    | empty =>
      rw [spanEqZero, ← valueEqZero_20 (W := W) ()]
      exact leAntisymmSetoidBoundEq (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl
    | insert a s ha ih =>
      rw [spanIdentity_4 flat ha fun b _ => mem b, ← ih, ← (entropyFiltration_pair_and_orthogonal_of_indep (indepGt_3 he (· = a) (fun _ _ h => h a rfl)
        fun _ _ h => funext fun b : s => h b fun hb => ha (hb ▸ b.2))).1]
      refine leAntisymmSetoidBoundEq (fun ω ω' h => funext fun b => ?_) fun ω ω' h => Prod.ext
        (congrFun h ⟨a, Finset.mem_insert_self a s⟩) (funext fun b => congrFun h ⟨b, Finset.mem_insert_of_mem b.2⟩)
      rcases Finset.mem_insert.1 b.2 with hb | hb
      · rw [hb]; exact congrArg Prod.fst h
      · exact congrFun (congrArg Prod.snd h) ⟨b, hb⟩
  rw [← key]
  exact leAntisymmSetoidBoundEq (fun ω ω' h => (hZImpl ω ω').2 fun a ha => congrFun h ⟨a, ha⟩)
    fun ω ω' h => funext fun a => (hZImpl ω ω').1 h a a.2

omit [Fintype τ] [DecidableEq τ] [Fintype Γ] in
theorem matrixIdentity_19 {Z : MixedSampleSpace → Δ} {Z' : MixedSampleSpace → Θ} (h : Indep Z Z') {y : W.M.F} (hy : IsFixedByStabilizer Z y) :
    conePairing y (entropyFiltration W (pairVariables Z Z')) = conePairing y (entropyFiltration W Z) ∧ conePairing y (entropyFiltration W Z') = 0 := by
  have zero : IsPolarToInvariants (0 : W.M.F) := fun u _ => (matrixEqZero_2 u).le
  have prod := (distIdentity_2 h.symm (matrixCondition h.2.1) zero (by simpa using matrixCondition h.2.1) (submoduleMatrix_3 h.2.1)
    (submoduleMatrixIsClosed Z').1.zero (submoduleMatrix_3 h.1) hy).2.1
  refine ⟨?_, by rw [matrixIdentity, matrixEqZero_3 h.symm (matrixCondition h.2.1) (submoduleMatrix_3 h.2.1) hy]⟩
  rw [(entropyFiltration_pair_and_orthogonal_of_indep h).1, boxMidIdentityEq, matrixIdentity, matrixIdentity y]
  simpa using prod
end ArithmeticRelativeFormCarrier

section Frames
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] {n : ℕ}

theorem polynomialIdentityIffZMod_2 {i : ℕ} (hi : i ≤ n) (x y : ZMod (p ^ n)) :
    lowDigits p i x = lowDigits p i y ↔ ∀ k < i, digitAt p k x = digitAt p k y := by
  refine ⟨fun h k hk => by rw [← zModIdentity_7 hk hi, h, zModIdentity_7 hk hi], fun h => (bijectiveGtZMod i).1 ?_⟩
  funext k
  simp only [zModIdentity_7 k.2 hi, h k k.2]

def submoduleZMod_33 (a : σ → ZMod (p ^ n)) (E : σ → MixedSampleSpace → ZMod (p ^ n)) : MixedSampleSpace → ZMod (p ^ n) := fun ω =>
  (Equiv.ofBijective _ (bijectiveGtZMod n)).symm fun i : Fin n => submoduleZMod_14 i a E ω
theorem zModEqSubmoduleZMod (a : σ → ZMod (p ^ n)) (E : σ → MixedSampleSpace → ZMod (p ^ n)) {i : ℕ} (hi : i < n) :
    digitAt p i ∘ submoduleZMod_33 a E = submoduleZMod_14 i a E := funext fun ω =>
  congrFun ((Equiv.ofBijective _ (bijectiveGtZMod n)).apply_symm_apply fun i : Fin n => submoduleZMod_14 i a E ω) ⟨i, hi⟩

def PolynomialIdentityCondition_2 (E L : σ → MixedSampleSpace → ZMod (p ^ n)) : Prop := ∀ i ≤ n, ∀ ω ω',
  (∀ α, lowDigits p i (E α ω) = lowDigits p i (E α ω')) ↔ ∀ α, lowDigits p i (L α ω) = lowDigits p i (L α ω')

variable [DecidableEq σ] {E L : σ → MixedSampleSpace → ZMod (p ^ n)}
omit [Fintype σ] [DecidableEq σ] in
theorem PolynomialIdentityCondition_2.cardEqLinearMap (h : PolynomialIdentityCondition_2 E L) (ω ω' : MixedSampleSpace) :
    (fun α => E α ω) = (fun α => E α ω') ↔ (fun α => L α ω) = fun α => L α ω' := by
  simpa only [polynomialIdentityEqX, funext_iff] using h n le_rfl ω ω'
theorem PolynomialIdentityCondition_2.valuationIdentity_2 (h : PolynomialIdentityCondition_2 E L) (hE : IsUniformLocal fun ω α => E α ω) : IsUniformLocal fun ω α => L α ω := hE.surjectiveHasRightInverse h.cardEqLinearMap

private theorem sumIff_11 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {g : Matrix σ σ R} (hg : IsUnit g)
    (x y : σ → S) : (∀ α, x α = y α) ↔ ∀ α, ∑ β, φ (g α β) * x β = ∑ β, φ (g α β) * y β :=
  ⟨fun h α => by simp only [h], fun h => congrFun
    (Matrix.mulVec_injective_of_isUnit (hg.map φ.mapMatrix) (funext h))⟩

theorem mapSumMapMulGt (E : σ → MixedSampleSpace → ZMod (p ^ n)) {g : Matrix σ σ (ZMod (p ^ n))} (hg : IsUnit g) :
    PolynomialIdentityCondition_2 E fun α => natDegreeNeEval (g α) E := fun i hi ω ω' => by
  simpa only [polynomialIdentityEqZMod hi, natDegreeNeEval, map_sum, map_mul] using sumIff_11 (ZMod.castHom (pow_dvd_pow p hi) _) hg _ _

theorem zModIdentity_12 (x : ZMod (p ^ (n + 1))) :
    digitAt p 0 x = ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p) x := by
  simp [digitAt]

theorem submoduleZModGt_4 (E : σ → MixedSampleSpace → ZMod (p ^ (n + 1))) {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) :
    PolynomialIdentityCondition_2 E fun α => submoduleZMod_33 (g α) E := fun i hi ω ω' => by
  simp only [polynomialIdentityIffZMod_2 hi]
  rw [forall_comm, forall_comm (α := σ)]
  refine forall_congr' fun k => ?_
  rw [forall_comm, forall_comm (α := σ)]
  refine forall_congr' fun hk => ?_
  have dg := fun α ω => congrFun (zModEqSubmoduleZMod (g α) E (hk.trans_le hi)) ω
  simp only [Function.comp_apply] at dg
  simpa only [dg, submoduleZMod_14, natDegreeNeEval, zModIdentity_12, Function.comp_apply] using sumIff_11 _ hg _ _

theorem zModGt (hE : IsUniformLocal fun ω α => E α ω) :
    IsUniformLocal fun ω (a : σ × Fin n) => (digitAt p a.2 ∘ E a.1) ω :=
  hE.comp (uniqueApplySymmApply ((Equiv.arrowCongr (Equiv.refl σ) (Equiv.ofBijective _ (bijectiveGtZMod n))).trans
    (Equiv.curry σ (Fin n) (ZMod p)).symm))
end Frames

end ArithmeticProofFramework.ResidueGeometry
