module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.ExistsLift
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.FixFlat

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ}

namespace SupportSingleSubsetIsDenseTheory
def mvPolynomialEqAeval (G : PrimePowerFiltrationRule W j) (c : Prop) [Decidable c] : PrimePowerFiltrationRule W (j + 1) := fun L => if c then lowDigitExtension G L else G.up (j + 1) L
theorem spanIdentity_24 (G : PrimePowerFiltrationRule W j) (g : stableGLModPow p j) (s : Finset ℕ) (d : ℕ) :
    adaptedBoxSum G g s d = boxSum (Finset.range d) fun l => mvPolynomialEqAeval G (l ∈ s) (evenForm (column g l)) := rfl
theorem iteEqLeftIteEqRightEq (G : PrimePowerFiltrationRule W j) {c : Prop} [Decidable c] (hc : c) : mvPolynomialEqAeval G c = lowDigitExtension G := funext fun _ => ite_eq_left hc
theorem addIdentity_53 (G : PrimePowerFiltrationRule W j) {c : Prop} [Decidable c] (hc : ¬c) : mvPolynomialEqAeval G c = G.up (j + 1) :=
  funext fun _ => ite_eq_right hc

theorem submoduleZModFinrankIdentity_3 (g : stableGLModPow p j) (l : ℕ) : IsUniformLocal (evenForm (column g l)) := submoduleZMod_15 (zModNeZero g l)
theorem linearIndependentZMod (g : stableGLModPow p j) (s : Finset ℕ) : MutuallyIndependent fun i : s => evenForm (column g i) :=
  (iffCardSubmoduleIndep.1 (submoduleZModGt g (Function.Embedding.subtype (· ∈ s)))).2
theorem univGt_3 {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → MixedSampleSpace → Γ}
    (hE : IsUniformLocal fun ω α => E α ω) : MutuallyIndependent fun i : (Finset.univ : Finset σ) => E i :=
  (iffCardSubmoduleIndep.1 (hE.comp (uniqueApplySymmApply (Equiv.arrowCongr (Equiv.subtypeUnivEquiv Finset.mem_univ).symm
    (Equiv.refl Γ))))).2
theorem coordGt_2 {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] [AddCommGroup Γ] {E : σ → MixedSampleSpace → Γ}
    (hE : IsUniformLocal fun ω α => E α ω) {a b : σ} (hab : a ≠ b) : IsUniformLocal (pairVariables (E a) (E b)) :=
  hE.comp (cardEqFintypeCardCardSubtype ((Pi.evalAddMonoidHom (fun _ => Γ) a).prod (Pi.evalAddMonoidHom (fun _ => Γ) b))
    fun x => ⟨Function.update (fun _ => x.2) a x.1, by simp [hab.symm]⟩)
theorem updateGt_2 {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → MixedSampleSpace → Γ}
    (hE : IsUniformLocal fun ω α => E α ω) (a : σ) (φ : (σ → Γ) → Γ)
    (hφ : ∀ v w, (∀ i ≠ a, v i = w i) → φ v = φ w → v a = w a) :
    IsUniformLocal fun ω α => Function.update E a (fun ω => φ fun β => E β ω) α ω := by
  have inj : Function.Injective fun v : σ → Γ => Function.update v a (φ v) := fun v w e => by
    have off : ∀ i ≠ a, v i = w i := fun i hi => by simpa [hi] using congrFun e i
    funext i
    rcases eq_or_ne i a with rfl | hi
    exacts [hφ v w off (by simpa using congrFun e i), off i hi]
  convert hE.comp (uniqueApplySymmApply (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj))) using 3 with ω α
  rcases eq_or_ne α a with rfl | hα
  · simp
  · simp [hα]

theorem fromBlocksIdentity_3 {q : ℕ} (ι : ℕ ↪ ℕ) {σ : Type} [Fintype σ] (c : σ → ZMod q) (a : σ → ℕ →₀ ZMod q) :
    linearForm q ι (∑ β, c β • a β) = natDegreeNeEval c fun β => linearForm q ι (a β) := by
  classical
  funext ω
  rw [natDegreeNeEval]
  induction (Finset.univ : Finset σ) using Finset.induction_on with
  | empty => simp [linearForm]
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, formEqSym, mulEqMvPolynomial, ← ih]
theorem updateRowEqUpdate {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] (M : Matrix σ σ R) (E : σ → MixedSampleSpace → R)
    (a : σ) (r : σ → R) :
    (fun α => natDegreeNeEval (M.updateRow a r α) E) = Function.update (fun α => natDegreeNeEval (M α) E) a (natDegreeNeEval r E) := by
  funext α
  rcases eq_or_ne α a with rfl | hα
  · simp
  · simp [hα]

variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l) {G : PrimePowerFiltrationRule W j} (hG : IsGoodRule D η l j G)
  {c c' : Prop} [Decidable c] [Decidable c'] {L L' : MixedSampleSpace → ZMod (p ^ (j + 1))}
include h hG
theorem exactsAddIdentity : IsCenteredEquivariant (mvPolynomialEqAeval G c) := by
  by_cases hc : c
  exacts [iteEqLeftIteEqRightEq G hc ▸ hG.eqvReflInd h, addIdentity_53 G hc ▸ (hG.matrixGtIndicatorBase h j.le_succ).1]
theorem valuationEqOne_23 (β : (ZMod (p ^ (j + 1)))ˣ) (hL : IsUniformLocal L) : mvPolynomialEqAeval G c (fun ω => β * L ω) = mvPolynomialEqAeval G c L := by
  by_cases hc : c
  exacts [iteEqLeftIteEqRightEq G hc ▸ hG.valuationEqOne_28 h β hL, addIdentity_53 G hc ▸ (hG.matrixGtIndicatorBase h j.le_succ).2.2.2.1 β L hL]
theorem iioLePow (hc : c → c') : Le (mvPolynomialEqAeval G c) (mvPolynomialEqAeval G c') := by
  by_cases h₁ : c
  · rw [iteEqLeftIteEqRightEq G h₁, iteEqLeftIteEqRightEq G (hc h₁)]
    exact hG.eqvReflEqv_2 h
  by_cases h₂ : c'
  · rw [addIdentity_53 G h₁, iteEqLeftIteEqRightEq G h₂]
    exact hG.le_lowDigitExtension
  · rw [addIdentity_53 G h₁, addIdentity_53 G h₂]
    exact (hG.matrixGtIndicatorBase h j.le_succ).2.1
theorem exactsAddIdentity_2 : Le (mvPolynomialEqAeval G c) (entropyFiltration W) := by
  by_cases hc : c
  exacts [iteEqLeftIteEqRightEq G hc ▸ hG.eqvReflEqv h, addIdentity_53 G hc ▸ (hG.matrixGtIndicatorBase h j.le_succ).2.2.1]
theorem addIdentity_287 (hL : IsUniformLocal (pairVariables L L')) :
    mvPolynomialEqAeval G c (fun ω => L ω + p * L' ω) ⊞₂ mvPolynomialEqAeval G c' L' = mvPolynomialEqAeval G c L ⊞₂ mvPolynomialEqAeval G c' L' := by
  by_cases hc : c → c'
  · simpa only [nsmul_eq_mul] using (iioLePow h hG hc).valuationLeSize (exactsAddIdentity h hG).eqv (exactsAddIdentity h hG).eqv p hL
  · rw [iteEqLeftIteEqRightEq G (Classical.not_imp.1 hc).1, addIdentity_53 G (Classical.not_imp.1 hc).2]
    exact hG.addIdentity_44 h hL
theorem elimMemRange (hL : IsUniformLocal L) : IsPolarToInvariants (mvPolynomialEqAeval G c L) ∧ IsFixedByStabilizer L (mvPolynomialEqAeval G c L) := ⟨(exactsAddIdentity h hG).isCentered L hL, (exactsAddIdentity h hG).eqv.aevalEqU hL⟩

theorem spanIdentity_85 {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ) {E : σ → MixedSampleSpace → ZMod (p ^ (j + 1))}
    (hE : IsUniformLocal fun ω α => E α ω) {a b : σ} (hab : a ≠ b) (m : ZMod (p ^ (j + 1)))
    (e : mvPolynomialEqAeval G (a ∈ s) (fun ω => E a ω + m * E b ω) ⊞₂ mvPolynomialEqAeval G (b ∈ s) (E b) = mvPolynomialEqAeval G (a ∈ s) (E a) ⊞₂ mvPolynomialEqAeval G (b ∈ s) (E b))
    {E' : σ → MixedSampleSpace → ZMod (p ^ (j + 1))} (hEImpl : E' = Function.update E a fun ω => E a ω + m * E b ω) :
    IsUniformLocal (fun ω α => E' α ω) ∧
      boxSum Finset.univ (fun α => mvPolynomialEqAeval G (α ∈ s) (E' α)) = boxSum Finset.univ fun α => mvPolynomialEqAeval G (α ∈ s) (E α) := by
  have u : IsUniformLocal fun ω α => E' α ω :=
    hEImpl ▸ updateGt_2 hE a (fun v => v a + m * v b) fun v w off e => by simpa [off b hab.symm] using e
  have flat : ∀ {E : σ → MixedSampleSpace → ZMod (p ^ (j + 1))}, IsUniformLocal (fun ω α => E α ω) →
      FixCondition Finset.univ fun α => mvPolynomialEqAeval G (α ∈ s) (E α) := fun hE =>
    flatMem (univGt_3 hE) fun α _ => elimMemRange h hG ((iffCardSubmoduleIndep.1 hE).1 α)
  refine ⟨u, ?_⟩
  rw [(flat u).spanIdentity_39 (Finset.mem_univ a) (Finset.mem_univ b) hab,
    (flat hE).spanIdentity_39 (Finset.mem_univ a) (Finset.mem_univ b) hab, hEImpl, Function.update_self,
    Function.update_of_ne hab.symm, e]
  refine congrArg _ (spanIdentity fun α hα => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hα))]

theorem spanIdentity_98 {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ) {E : σ → MixedSampleSpace → ZMod (p ^ (j + 1))}
    (hE : IsUniformLocal fun ω α => E α ω) {M : Matrix σ σ (ZMod (p ^ (j + 1)))} (hM : IsUnit M)
    (hs : ∀ a ∈ s, ∀ b ∉ s, digitAt p 0 (M a b) = 0) :
    boxSum Finset.univ (fun α => mvPolynomialEqAeval G (α ∈ s) (natDegreeNeEval (M α) E)) = boxSum Finset.univ fun α => mvPolynomialEqAeval G (α ∈ s) (E α) := by
  refine (zModIsUnit s (fun M => IsUniformLocal (fun ω α => natDegreeNeEval (M α) E ω) ∧
    boxSum Finset.univ (fun α => mvPolynomialEqAeval G (α ∈ s) (natDegreeNeEval (M α) E)) = boxSum Finset.univ fun α => mvPolynomialEqAeval G (α ∈ s) (E α))
    ?_ ?_ ?_ ?_ M hM hs).2
  · have one : ∀ α, natDegreeNeEval ((1 : Matrix σ σ (ZMod (p ^ (j + 1)))) α) E = E α := fun α => by
      funext ω
      simp [natDegreeNeEval, Matrix.one_apply]
    simpa only [one] using ⟨hE, trivial⟩
  · rintro M a β ⟨u, e⟩
    have row : natDegreeNeEval ((β : ZMod (p ^ (j + 1))) • M a) E = fun ω => β * natDegreeNeEval (M a) E ω := by
      funext ω
      simp [natDegreeNeEval, Finset.mul_sum, mul_assoc]
    have valuationEqOne_6 := updateRowEqUpdate M E a ((β : ZMod (p ^ (j + 1))) • M a)
    rw [row] at valuationEqOne_6
    refine ⟨?_, Eq.trans (spanIdentity fun α _ => ?_) e⟩
    · simpa only [← valuationEqOne_6] using updateGt_2 u a (fun v => β * v a) fun v w _ e => by simpa using e
    · rw [congrFun valuationEqOne_6 α]
      rcases eq_or_ne α a with rfl | hα
      · rw [Function.update_self, valuationEqOne_23 h hG β ((iffCardSubmoduleIndep.1 u).1 α)]
      · rw [Function.update_of_ne hα]
  · rintro M a b hab hs ⟨u, e⟩
    have := spanIdentity_85 h hG s u hab 1 (by simpa only [one_mul] using iioLePow h hG (by tauto) _ _ (coordGt_2 u hab))
      ((updateRowEqUpdate M E a (M a + M b)).trans (congrArg _ (by
        funext ω
        simp [natDegreeNeEval, add_mul, Finset.sum_add_distrib])))
    exact ⟨this.1, this.2.trans e⟩
  · rintro M a b hab ⟨u, e⟩
    have := spanIdentity_85 h hG s u hab p (addIdentity_287 h hG (coordGt_2 u hab))
      ((updateRowEqUpdate M E a (M a + (p : ZMod (p ^ (j + 1))) • M b)).trans (congrArg _ (by
        funext ω
        simp [natDegreeNeEval, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc])))
    exact ⟨this.1, this.2.trans e⟩

theorem submoduleZModGt_2 (g : stableGLModPow p j) (s : Finset ℕ) (c : ℕ → Prop) [DecidablePred c] :
    FixCondition s fun l => mvPolynomialEqAeval G (c l) (evenForm (column g l)) :=
  flatMem (Z := fun l => evenForm (column g l)) (linearIndependentZMod g s) fun l _ => elimMemRange h hG (submoduleZModFinrankIdentity_3 g l)

theorem spanIdentity_84 (g : stableGLModPow p j) (s : Finset ℕ) {d : ℕ} (π : Equiv.Perm (Fin d)) :
    adaptedBoxSum G g s d = boxSum Finset.univ fun α : Fin d => mvPolynomialEqAeval G ((π α : ℕ) ∈ s) (evenForm (column g (π α))) := by
  have e : Finset.univ.map (π.toEmbedding.trans Fin.valEmbedding) = Finset.range d := by
    rw [← Finset.map_map, Finset.map_univ_equiv, Fin.map_valEmbedding_univ, Nat.Iio_eq_range]
  rw [spanIdentity_24, ← e]
  exact FixCondition.map _ (submoduleZModGt_2 h hG g _ _)

theorem rowHaEq {g g' : stableGLModPow p j} {s s' : Finset ℕ} {d : ℕ} {BsImpl : Submodule (ZMod p) (FpSpace p)}
    (ha : IsAdaptedBasis g s d BsImpl) (ha' : IsAdaptedBasis g' s' d BsImpl) : adaptedBoxSum G g' s' d = adaptedBoxSum G g s d := by
  obtain ⟨π, M, hM, hπ, hs, row⟩ := isUnitEqFinsupp ha ha'
  have := spanIdentity_98 h hG (Finset.univ.filter fun α : Fin d => (α : ℕ) ∈ s) (submoduleZModGt g Fin.valEmbedding) hM
    fun a ha b hb => hs a b (by simpa using ha) (by simpa using hb)
  rw [spanIdentity_84 h hG g' s' π, spanIdentity_84 h hG g s 1]
  refine (spanIdentity fun α _ => ?_).trans (this.trans (spanIdentity fun α _ => ?_))
  · simp only [mvPolynomialEqAeval, hπ, row, evenForm, fromBlocksIdentity_3, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
  · exact if_congr (by simp) rfl rfl
end SupportSingleSubsetIsDenseTheory
open SupportSingleSubsetIsDenseTheory

variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l) {G : PrimePowerFiltrationRule W j} (hG : IsGoodRule D η l j G)
  {BsImpl finrankZModSubmodule : Submodule (ZMod p) (FpSpace p)} {d : ℕ}
include h hG
theorem onePointIdentity_3 {g : stableGLModPow p j} {s} (ha : IsAdaptedBasis g s d BsImpl) : subspaceFiltration G BsImpl d = adaptedBoxSum G g s d := by
  have ex : ∃ valuationLtIsAlgebraic : stableGLModPow p j × Finset ℕ, IsAdaptedBasis valuationLtIsAlgebraic.1 valuationLtIsAlgebraic.2 d BsImpl := ⟨(g, s), ha⟩
  rw [subspaceFiltration, dite_eq_left ex]
  exact rowHaEq h hG ha ex.choose_spec

end ArithmeticProofFramework.ResidueGeometry
