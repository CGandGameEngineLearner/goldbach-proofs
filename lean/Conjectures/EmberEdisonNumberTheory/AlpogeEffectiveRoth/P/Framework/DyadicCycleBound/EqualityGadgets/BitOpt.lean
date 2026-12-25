module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.FinInf
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.CardGt
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.GaussianRealDistConditionMono

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction.DualNumberInProof
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {𝒜 : SubmoduleFinAttributeCandData} {D IsSymmSubCondition X Λ R : Type} [Fintype D] [Fintype IsSymmSubCondition] [Fintype X] [Fintype Λ] [Fintype R]
  {π : D → Equiv.Perm X} {cl : intermediateFieldInProof_6 D IsSymmSubCondition → Bool → Fin 𝒜.z → Λ} {c c₁ N K B : ℕ}
  {n : intermediateFieldInProof_6 D IsSymmSubCondition → X → (R → F) → ℕ} {V : (R → F) → (𝒜.submoduleInProof_23 → 𝒜.W) → submoduleInProof_3}

section data
variable {z : ℕ} [Fact (2 ≤ z)] (n) (bit : (TwoFamGenSymData D IsSymmSubCondition × X) × Fin z → Bool ⊕ Unit → R) (o : X) (ω : R → F) (g : TwoFamGenSymData D IsSymmSubCondition)
def submoduleCard_2 (j : Fin z) : dualNumber := fun b => ω (bit ((g, o), j) b)
def evalGtIdentity : submoduleInProof_69 :=
  (injectiveInjective (n · · ω) o g, fun row => subgroupEquivEval (RowSubmoduleCondition row (toAffinePoint (injectiveInjective (n · · ω) o g)) fun j => encodeBound_2 (submoduleCard_2 bit o ω g j)))
def inlInProof_11 : ℕ := subgroupEquivEval fun j : Fin z => j < toAffinePoint (injectiveInjective (n · · ω) o g) ∧ (encodeBound_2 (submoduleCard_2 bit o ω g j)).isRight

variable {n} {Γ : RealDepData (Fin z) z}
lemma monoConditionCard (hn : ∀ k o, MonoCondition Γ c (n k o)) :
    MonoCondition Γ (card (TwoFamGenSymData D IsSymmSubCondition) * (14 * c + 1400 + 2) + (14 * c + 1400)) (evalGtIdentity n bit o) := by
  refine MonoCondition.productSubmodules fun g => ?_
  have len : MonoCondition Γ _ fun ω => injectiveInjective (n · · ω) o g := (hn (toAffinePoint_6 g) o).evalEqZero (hn (expIdentity_5 g) o)
  exact (len.evalEqZero (MonoCondition.productSubmodules fun row => len.cardGt_12 (fun t : Fin z × Fin 8 => bit ((g, o), t.1))
    (fun t s b => t.1 < toAffinePoint s ∧ t.2 < elimRow row (encodeBound_2 b)) (subringInProof_5.fin.inlMemInr (subringInProof_5.coeffEqSupport _)))).mono (by simp; omega)
end data

def submoduleInProof_303 (π : D → Equiv.Perm X) (cl : intermediateFieldInProof_6 D IsSymmSubCondition → Bool → Fin 𝒜.z → Λ) (n : intermediateFieldInProof_6 D IsSymmSubCondition → X → (R → F) → ℕ)
    (bit : (TwoFamGenSymData D IsSymmSubCondition × X) × Fin 𝒜.z → Bool ⊕ Unit → R) (ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → submoduleInProof_3)
    (ω : R → F) (a : X × FrameCondition D IsSymmSubCondition → Λ → 𝒜.W) : submoduleInProof_3 :=
  adjoinEqTop (sumMemSubmodule_2 π cl (n · · ω) a) * ∏ g, ∏ o, mulIdentity_50 (𝓦 := 𝒜.relativeInequalityAt_3) ψ (toAffinePoint (injectiveInjective (n · · ω) o g))
    (ofNatCond_2 cl g (injectiveInjective (n · · ω) o g)) (fun j => encodeBound_2 (submoduleCard_2 bit o ω g j))
    (∀ j : Fin 𝒜.z, ActValidCondition (j < toAffinePoint (injectiveInjective (n · · ω) o g)) (submoduleCard_2 bit o ω g j)) fun v => a (injectiveInjective_2 π g v o)

abbrev lab' {U : Type} (lab : R → Option (ℕ × Bool)) (i : ℕ) : R ⊕ U × (Bool ⊕ Unit) → Option (ℕ × Bool) :=
  Sum.elim lab fun r => r.2.elim (fun c => some (i, c)) fun _ => none

lemma powerSeriesExpand {lab : R → Option (ℕ × Bool)} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → submoduleInProof_3} (ok : 𝒜.SubringLamCondition)
    (hk : 𝒜.k < 𝒜.km) (hψ : ∀ x, ConstVarSaturationData 𝒜.𝓕.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p (x 0 = x 2 ∧ x 1 = x 3) fun s =>
      s.elim (ψ (.inl false) x + ψ (.inl true) x) fun b => ψ (.inr b) x)
    (hR : DepSubmoduleSubgroupEquivDepData 𝒜.P 𝒜.k 𝒜.f lab V) (hn : ∀ k o ω, n k o ω ≤ 𝒜.z) (h1 : card R ≤ 𝒜.nb)
    (h2 : card (X × FrameCondition D IsSymmSubCondition) * 𝒜.Γ.logHeightLeFinrank_2 c ≤ 𝒜.nb) (h3 : card ((TwoFamGenSymData D IsSymmSubCondition × X) × Fin 𝒜.z) ≤ 𝒜.nb)
    (h : mvPolynomialInProof_2 𝒜 c N (ValuationCondition 𝒜.σ₁ lab) V fun ω (a : X × FrameCondition D IsSymmSubCondition → Λ → 𝒜.W) => adjoinEqTop (∀ k o (j : Fin 𝒜.z), j < n k o ω →
      a (valuationLtOne_3 π k.1 false o, cond false k.2.2 k.2.1) (cl k false j) =
        a (valuationLtOne_3 π k.1 true o, cond true k.2.2 k.2.1) (cl k true j))) :
    ∃ V', DepSubmoduleSubgroupEquivDepData 𝒜.P (𝒜.k + 1) 𝒜.f (lab' (U := (TwoFamGenSymData D IsSymmSubCondition × X) × Fin 𝒜.z) lab (𝒜.P.i₀ + 𝒜.k)) V' ∧
      mvPolynomialInProof_2 (𝒜.next 1) c N (ValuationCondition 𝒜.σ₁ (lab' lab (𝒜.P.i₀ + 𝒜.k))) V'
        (submoduleInProof_303 (𝒜 := 𝒜.next 1) π cl (fun k o ω => n k o fun r => ω (.inl r)) (fun u b => .inr (u, b)) ψ) := by
  obtain ⟨V', hV, hS⟩ := mvPolynomialInProof_2.polynomialIdentity_2 (U := (TwoFamGenSymData D IsSymmSubCondition × X) × Fin 𝒜.z) (B := Unit) ok hk hR
    (fun κ a => sumMemSubmodule_2 π cl (n · · κ) a) _
    (fun κ a u => matrixInProof_30 (ψ · (uniformMordellCountSharpEqRoot π cl (n · · κ) a u.1.1 u.1.2 u.2)) (u.2 < toAffinePoint (injectiveInjective (n · · κ) u.1.2 u.1.1)))
    (fun κ a u => submoduleInProof_41 (ψ · (uniformMordellCountSharpEqRoot π cl (n · · κ) a u.1.1 u.1.2 u.2)) (u.2 < toAffinePoint (injectiveInjective (n · · κ) u.1.2 u.1.1)))
    (fun κ a u => actMatrix (ok.1 ▸ hψ _)) (fun κ a u => matrixEqInl_5) (fun κ a u b => submoduleEqZero_6) h1 h2 h3
    (h.congr fun κ a => by rw [prodIdentity, mulIdentity_11]; exact (propextExactsEq (condIffInjectiveInjective (hn · · κ) a)).symm)
  refine ⟨V', hV, hS.congr fun ω a => ?_⟩
  rw [submoduleInProof_303, Fintype.prod_prod_type (α₁ := TwoFamGenSymData D IsSymmSubCondition × X), Fintype.prod_prod_type (α₂ := X)]
  exact congrArg _ (prod_congr rfl fun g _ => prod_congr rfl fun o _ => (submoduleEqMulIdentity _).symm)

variable {bit : (TwoFamGenSymData D IsSymmSubCondition × X) × Fin 𝒜.z → Bool ⊕ Unit → R} {G : (R → F) → Prop}

lemma monoConditionGtSubmodule (A : IsCompactIsOpenCondition 𝒜.W) (o : X) (hμ : MonoCondition 𝒜.Γ c₁ (evalGtIdentity n bit o)) (g : TwoFamGenSymData D IsSymmSubCondition) (v : Fin 4) (j : Option (Fin 𝒜.z)) :
    MonoCondition 𝒜.Γ (19 * c₁ + 6000) fun ω => submoduleInProof_256 (𝓦 := 𝒜.relativeInequalityAt_3) A (!opt (evalGtIdentity n bit o ω)) (toAffinePoint (injectiveInjective (n · · ω) o g))
      (ofNatCond_2 cl g (injectiveInjective (n · · ω) o g)) (fun j => encodeBound_2 (submoduleCard_2 bit o ω g j))
      (∀ j : Fin 𝒜.z, ActValidCondition (j < toAffinePoint (injectiveInjective (n · · ω) o g)) (submoduleCard_2 bit o ω g j)) v j := by
  rcases j with _ | j
  · refine (((hμ.cardGt_12 (fun j => bit ((g, o), j)) (fun j s b => ¬ ActValidCondition (j < toAffinePoint (s g).1) b) subringInProof_5.fin).map
      fun m _ => adjoinEqTop (m = 0)).mono (by simp; omega)).congr fun ω => ?_
    simp only [card_eq_zero, filter_eq_empty_iff, mem_univ, forall_true_left, not_not]; rfl
  · have maximalIdealEqLog := MonoCondition.productSubmodules fun i : Fin 8 => hμ.cardGt_12 (fun t : Fin 𝒜.z × Fin 8 => bit ((g, o), t.1))
      (fun t s b => (t.1 < toAffinePoint (s g).1 ∧ t.2 < elimRow (!opt s) (encodeBound_2 b)) ∧
        Fintype.equivFin _ t < Fintype.equivFin _ (j, i)) (subringInProof_5.fin.inlMemInr (subringInProof_5.coeffEqSupport _))
    refine ((((hμ.evalEqZero (MonoCondition.cardGt_9 (bit ((g, o), j)))).evalEqZero maximalIdealEqLog).map fun s => submoduleInProof_262 (𝓦 := 𝒜.relativeInequalityAt_3) A (!opt s.1.1)
      (toAffinePoint (s.1.1 g).1) (ofNatCond_2 cl g (s.1.1 g).1) v j (encodeBound_2 s.1.2) s.2).mono (by simp; omega)).congr fun ω => ?_
    simp only [submoduleInProof_256, Option.elim, finrankLeMinpoly, ← depIdentity_3]; rfl

lemma mvPolynomialGtBit {A : IsCompactIsOpenCondition 𝒜.W} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → submoduleInProof_3} (hA : ∀ row s side, 𝒜.RelativeInequalityAt _ (A row s side))
    (hψ : ∀ row s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (condSide row side p.1) p.2) θ))
    (hμ : ∀ o, MonoCondition 𝒜.Γ c₁ (evalGtIdentity n bit o)) (hn : ∀ k o ω, n k o ω ≤ K) (hK : 2 * K ≤ 𝒜.z)
    (hB : ∀ ω, G ω → ∑ k, ∑ o, n k o ω ≤ B) (h : mvPolynomialInProof_2 𝒜 c N G V (submoduleInProof_303 π cl n bit ψ)) :
    mvPolynomialInProof_2 𝒜 (c + card (TwoFamGenSymData D IsSymmSubCondition × Fin 4) + (19 * c₁ + 6000) + 3 + 2) (N + (13 * B + 4 * card (TwoFamGenSymData D IsSymmSubCondition) * card X)) G V
      fun ω a => adjoinEqTop (InlInjectiveInjectiveCondition π cl (n · · ω) (evalGtIdentity n bit · ω) (fun o => opt (evalGtIdentity n bit o ω)) a) := by
  refine (mvPolynomialInProof_2.opMvPolynomial_2 (SubmoduleParSubalgebraMatrixBindData := fun ω a => adjoinEqTop (sumMemSubmodule_2 π cl (n · · ω) a)) ((subringInProof_5.coeffEqSupport Bool).inlMemInr subringInProof_5.fin) ?_ (injectiveInjective_2 π) (injectiveInjectiveInjective π)
    (fun g o v u => ?_) (fun g o => monoConditionGtSubmodule A o (hμ o) g)
    (fun g o ω => mulIdentityRow (𝓦 := 𝒜.relativeInequalityAt_3) (hA _) (hψ _) ?_ _ _ _) (fun ω hω => ?_) h).congr fun ω a => (mulIdentity_11 ..).symm
  · have := 𝒜.hz.out; simp [subringInProof_5]; nlinarith [sq_nonneg 𝒜.z]
  · exact ((hμ o).map fun s => CondLenCondition (toAffinePoint (s g).1) ((s g).2 !opt s) v u).mono (by omega)
  · have := injectiveInjectiveBound (n := (n · · ω)) o g; have := hn (toAffinePoint_6 g) o ω; omega
  · have h1 : ∑ g, ∑ o, n (toAffinePoint_6 g) o ω ≤ B := le_trans (by rw [sumIdentity_117]; omega) (hB ω hω)
    have h2 : ∑ g, ∑ o, toAffinePoint (injectiveInjective (n · · ω) o g) * 4 ≤ ∑ g, ∑ o, n (toAffinePoint_6 g) o ω :=
      sum_le_sum fun g _ => sum_le_sum fun o _ => (injectiveInjectiveBound (n := (n · · ω)) o g).1
    simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ, smul_eq_mul] at h2 ⊢
    nlinarith

lemma monoConditionGt {μ : X → (R → F) → TwoFamGenSymData D IsSymmSubCondition → submoduleInProof_69} {op : X → (R → F) → Bool} (hn : ∀ k o, MonoCondition 𝒜.Γ c₁ (n k o))
    (hμ : ∀ o, MonoCondition 𝒜.Γ c₁ (μ o)) (ho : ∀ o, MonoCondition 𝒜.Γ c₁ (op o)) (q p o) :
    MonoCondition 𝒜.Γ (card (isLeftIsRight D IsSymmSubCondition) * (c₁ + 2) + 3 * c₁ + 4) fun ω => valuationLePow π cl (n · · ω) (μ · ω) (op · ω) q p o := by
  rcases q with k | g
  · exact (((MonoCondition.productSubmodules fun k : isLeftIsRight D IsSymmSubCondition => hn k o).evalEqZero ((ho o).evalEqZero (ho (π k.1.1 o)))).mono (by omega)).map
      fun s => condInl cl s.1 s.2.1 s.2.2 k p
  · exact (((hμ o).evalEqZero (ho o)).mono (by omega)).map fun s => condInProof_4 cl s.1 s.2 g p

lemma mvPolynomialCard {μ : X → (R → F) → TwoFamGenSymData D IsSymmSubCondition → submoduleInProof_69} {op : X → (R → F) → Bool} (ho : ∀ o, MonoCondition 𝒜.Γ c₁ (op o))
    (hμ : ∀ o ω g, (μ o ω g).1 = injectiveInjective (n · · ω) o g)
    (h : mvPolynomialInProof_2 𝒜 c N G V fun ω a => adjoinEqTop (InlInjectiveInjectiveCondition π cl (n · · ω) (μ · ω) (op · ω) a)) :
    mvPolynomialInProof_2 𝒜 (card (FrameCondition D IsSymmSubCondition × FrameCondition D IsSymmSubCondition) + c + 2 * c₁ + 414) N G V fun ω (a : X → subringMvPolynomial_2 D IsSymmSubCondition Λ 𝒜.z → 𝒜.W) =>
      adjoinEqTop (∀ q o p (j : Fin 𝒜.z), j < (valuationLePow π cl (n · · ω) (μ · ω) (op · ω) q p o).1 →
        a (sumLeIsNonarchimedean π q (valuationLePow π cl (n · · ω) (μ · ω) (op · ω) q p o).2.1.1 o)
            ((valuationLePow π cl (n · · ω) (μ · ω) (op · ω) q p o).2.2 false j) =
          a (sumLeIsNonarchimedean π q (valuationLePow π cl (n · · ω) (μ · ω) (op · ω) q p o).2.1.2 o)
            ((valuationLePow π cl (n · · ω) (μ · ω) (op · ω) q p o).2.2 true j)) :=
  (h.surjectiveIffValuation (fun ω x => subalgebraMatrixInl π (op x.1 ω) x) (fun y => ((degreeEqValuation π y.2.2)⁻¹ y.1, y.2.1)) (fun _ _ => by simp [subalgebraMatrixInl])
    fun y => (ho ((degreeEqValuation π y.2.2)⁻¹ y.1)).map fun s => subalgebraMatrixInl π s ((degreeEqValuation π y.2.2)⁻¹ y.1, y.2.1) = y).congr
    fun ω a => propextExactsEq (iffAndAssocAndCongr (hμ · ω) a)

section good
variable {U : Type} [Fintype U] {lab : R → Option (ℕ × Bool)} {i σ : ℕ} {ω : R ⊕ U × (Bool ⊕ Unit) → F}
lemma valuationConditionGtInl (h : ValuationCondition σ (lab' lab i) ω) : ValuationCondition σ lab fun r => ω (.inl r) := fun j =>
  le_trans (card_le_card_of_injOn Sum.inl (fun r hr => by simpa using hr) Sum.inl_injective.injOn) (h j)
lemma inrBound_4 (h : ValuationCondition σ (lab' lab i) ω) (b : Bool) : subgroupEquivEval (fun u => ω (.inr (u, .inl b)) = 1) ≤ σ :=
  le_trans (card_le_card_of_injOn (fun u => .inr (u, .inl b)) (fun r hr => by simpa using hr)
    fun _ _ _ _ e => by simpa using e) (h (i, b))
end good

lemma inlLeCard {σ : ℕ} {ω : R → F} (h : ∀ b, subgroupEquivEval (fun u => ω (bit u (.inl b)) = 1) ≤ σ) :
    ∑ o, ∑ g, inlInProof_11 n bit o ω g ^ 2 ≤ 2 * (𝒜.z * σ) := by
  have one : ∀ o g, inlInProof_11 n bit o ω g ≤ ∑ b, subgroupEquivEval fun j => ω (bit ((g, o), j) (.inl b)) = 1 := fun o g => by
    simp only [inlInProof_11, sumIdentity_17, Fintype.sum_bool, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    split_ifs with h0 h1 h2 <;> first | omega | exact absurd (inlIdentity_33 h0.2) (by simp [submoduleCard_2, *])
  have all : ∑ o, ∑ g, inlInProof_11 n bit o ω g ≤ 2 * σ := calc
    _ ≤ ∑ b, subgroupEquivEval fun u => ω (bit u (.inl b)) = 1 := by
      simp only [sumIdentity_30 (α := TwoFamGenSymData D IsSymmSubCondition × X), Fintype.sum_prod_type (α₂ := X)]
      rw [sum_comm, sum_comm (γ := Bool)]
      exact sum_le_sum fun g _ => by rw [sum_comm]; exact sum_le_sum fun o _ => one o g
    _ ≤ 2 * σ := by simpa [two_mul] using add_le_add (h true) (h false)
  calc _ ≤ ∑ o, ∑ g, 𝒜.z * inlInProof_11 n bit o ω g := sum_le_sum fun o _ => sum_le_sum fun g _ => by
        rw [sq]; exact Nat.mul_le_mul_right _ ((candLe fun _ _ => trivial).trans (by simp))
    _ ≤ _ := by simp only [← mul_sum]; nlinarith

lemma bitLeCard {δ Ψ : ℝ} (hδ : 0 < δ) {σ : ℕ} {ω : R → F} (hn : ∀ k o, n k o ω ≤ 𝒜.z)
    (h : ∀ b, subgroupEquivEval (fun u => ω (bit u (.inl b)) = 1) ≤ σ) (hΨ : ∑ k, ∑ o, (n k o ω : ℝ) ^ 2 ≤ Ψ) :
    ∑ q, ∑ o, (∑ p, ((valuationLePow π cl (n · · ω) (evalGtIdentity n bit · ω) (fun o => opt (evalGtIdentity n bit o ω)) q p o).valuationInProof_2 : ℝ)) ^ 2 / finInf q ≤
      (1 + δ) * (Ψ / 640 + card (TwoFamGenSymData D IsSymmSubCondition) * card X) + (1 + δ⁻¹) * (2 * (𝒜.z * σ)) := by
  have node : ∀ o, ∑ q, (∑ p, ((valuationLePow π cl (n · · ω) (evalGtIdentity n bit · ω) (fun o => opt (evalGtIdentity n bit o ω)) q p o).valuationInProof_2 : ℝ)) ^ 2 /
      finInf q ≤ (1 + δ) * ((∑ k, (n k o ω : ℝ) ^ 2) / 640 + card (TwoFamGenSymData D IsSymmSubCondition)) +
        (1 + δ⁻¹) * ∑ g, (inlInProof_11 n bit o ω g : ℝ) ^ 2 := fun o => by
    have h1 := dimLeCard hδ (evalGtIdentity n bit o ω) (inlInProof_11 n bit o ω) fun g =>
      addEqIsRight (c := toAffinePoint (injectiveInjective (n · · ω) o g))
        (by have := injectiveInjectiveBound (n := (n · · ω)) o g; have := hn (toAffinePoint_6 g) o; omega) _
    have h2 : 0 ≤ δ * ∑ k : isLeftIsRight D IsSymmSubCondition, (n k o ω : ℝ) ^ 2 := by positivity
    rw [finInfEqDim, sumIdentity_117]
    simp only [evalGtIdentity, injectiveInjective] at h1 ⊢
    linarith
  have mvPolynomialLeFinrank : ∑ o, ∑ g, (inlInProof_11 n bit o ω g : ℝ) ^ 2 ≤ 2 * (𝒜.z * σ) := by exact_mod_cast inlLeCard h
  rw [sum_comm] at hΨ ⊢
  refine (sum_le_sum fun o _ => node o).trans ?_
  simp only [sum_add_distrib, ← mul_sum, ← sum_div, sum_const, card_univ, nsmul_eq_mul, mul_comm (card X : ℝ)]
  gcongr

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction.DualNumberInProof
