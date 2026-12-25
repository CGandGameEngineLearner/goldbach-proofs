module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.DepthConj
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.SubApp

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.ElimCompMapPullTheory
open SubmoduleSystem Function Set
universe u
set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {c : M.RealZMODCondition} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem elimInrEqInjective {n : ℕ} (x : Fin n → elimInr M) (T : M.Sub (Fin n ⊕ ι)) : ∃ (g : SubmoduleSystemSubElimInrDepthData M) (y : ι → elimInr M),
    g.n = n ∧ Injective y ∧ range y ⊆ range g.elimBound ∧ g.natDegreeIdentity = pull (Sum.elim x y) T ∧
      g.pre = pull x (T.map (selImpl R Sum.inl)) := by
  let e := Fintype.equivFin ι
  let g : SubmoduleSystemSubElimInrDepthData M := ⟨n, Fintype.card ι, T.comap (selImpl R (Sum.map id e)), x⟩
  refine ⟨g, g.elimBound ∘ e, rfl, g.injectiveElimBound.comp e.injective, range_comp_subset_range _ _, ?_, ?_⟩
  · rw [SubmoduleSystemSubElimInrDepthData.natDegreeIdentity, ← pullIdentity_9, Sum.elim_comp_map]
    rfl
  · have h := comapSubmoduleEqS (f := Sum.map (id : Fin n → Fin n) e) (injective_id.sumMap e.injective) T
    rw [← congrArg (Sub.map (selImpl R Sum.inl)) h, Sub.hIdentity, selIdentity]
    rfl

def mvPolynomialDistinct_8 (c : M.RealZMODCondition) {α : Type} (S : M.Sub α) : Submodule R (α → elimInr M →₀ R) where
  carrier := {v | ValuationConditionConjCondition c (intermediateFieldGt v S)}
  zero_mem' := valuationSubringInProof_33.mono fun ω _ => iffInterIdentityInterSelf.2 (by rw [depEqConstantCoeff]; exact zero_mem _)
  add_mem' h h' := (ValuationConditionConjCondition.degreeOfLeN h h').mono fun ω hω => iffInterIdentityInterSelf.2 (by rw [addIdentity_16]; exact add_mem hω.1 hω.2)
  smul_mem' r _ h := ValuationConditionConjCondition.mono h fun ω hω => iffInterIdentityInterSelf.2 (by rw [mvPolynomialIdentity_11]; exact S.1.smul_mem r hω)

theorem iffIff_9 {α : Type} {S : M.Sub α} {v : α → elimInr M →₀ R} : v ∈ mvPolynomialDistinct_8 c S ↔ ValuationConditionConjCondition c (intermediateFieldGt v S) := Iff.rfl

theorem submoduleMonoEq (A B : M.Sub ι) : mvPolynomialDistinct_8 c (A ⊓ B) = mvPolynomialDistinct_8 c A ⊓ mvPolynomialDistinct_8 c B :=
  Submodule.ext fun _ =>
    ⟨fun h => ⟨ValuationConditionConjCondition.mono h fun _ hω => hω.1, ValuationConditionConjCondition.mono h fun _ hω => hω.2⟩, fun h => ValuationConditionConjCondition.degreeOfLeN h.1 h.2⟩

theorem comapSubmoduleEqComap_4 (t : Matrix κ ι R) (B : M.Sub κ) :
    mvPolynomialDistinct_8 c (B.comap t) = (mvPolynomialDistinct_8 c B).comap (arithmeticAction (elimInr M →₀ R) t) :=
  Submodule.ext fun v => by rw [Submodule.mem_comap, iffIff_9, iffIff_9, arithmeticActionEqComapSubmodule]

theorem arithmeticActionBound_2 (t : Matrix κ ι R) (A : M.Sub ι) :
    mvPolynomialDistinct_8 c (A.map t) ≤ (mvPolynomialDistinct_8 c A).map (arithmeticAction (elimInr M →₀ R) t) ⊔ mvPolynomialDistinct_8 c (⊥ : M.Sub κ) := by
  intro v hvImpl
  obtain ⟨n, x, V, rfl⟩ := isUnitEqFinsupp v
  let T : M.Sub (Fin n ⊕ ι) := A.comap (selImpl R Sum.inr) ⊓ (⊥ : M.Sub κ).comap (Matrix.fromCols V (-t))
  have hT : ∀ a, a ∈ T.1 ↔ a ∘ Sum.inr ∈ A.1 ∧ arithmeticAction M.W V (a ∘ Sum.inl) - arithmeticAction M.W t (a ∘ Sum.inr) = 0 := fun a => by
    refine and_congr Sub.comapSubmoduleIff_2 ?_
    rw [SetLike.mem_coe, Sub.submoduleSystemIffArithmeticAction, arithmeticActionIdentity_6, arithmeticActionIdentity_11, sub_eq_add_neg]
    rfl
  obtain ⟨g, y, -, -, -, hform, hpre⟩ := elimInrEqInjective x T
  have hg : ValuationConditionConjCondition c g.pre := ValuationConditionConjCondition.mono hvImpl fun ω hω => by
    rw [iffInterIdentityInterSelf, arithmeticActionIdentity_61, liftIdentity_14] at hω
    obtain ⟨b, hb, e⟩ := Sub.specIffTop.1 hω
    rw [hpre, frameIff]
    exact Sub.selIff.2 ⟨Sum.elim (ω ∘ x) b, (hT _).2 ⟨hb, sub_eq_zero.2 e.symm⟩, rfl⟩
  have hy := hform ▸ hg.natDegreeIdentity
  refine Submodule.mem_sup.2 ⟨_, ⟨liftInProof_4 R y, hy.mono fun ω hω => ?_, rfl⟩, _, hy.mono fun ω hω => ?_,
    add_sub_cancel _ _⟩
  · rw [liftEqPull]
    exact ((hT _).1 hω).1
  · rw [iffInterIdentityInterSelf, evalIdentity_16, arithmeticActionIdentity_61, arithmeticActionIdentity_61, liftIdentity_14, liftIdentity_14]
    exact ((hT _).1 hω).2

def elimInr_67 (c : M.RealZMODCondition) : SubmoduleSystemSubSubmoduleData M (elimInr M →₀ R) where
  ψ := mvPolynomialDistinct_8 c
  subInProof_121 := submoduleMonoEq
  hComapSubmoduleEqComap := comapSubmoduleEqComap_4
  matrixSub_12 := arithmeticActionBound_2

theorem iffHformComapSubmodule {A B : M.Sub ι} : mvPolynomialDistinct_8 c A ≤ mvPolynomialDistinct_8 c B ↔ c.le A B := by
  refine ⟨fun h => ?_, fun h v hvImpl => ValuationConditionConjCondition.depthInProof_13 hvImpl (pullComap v h)⟩
  obtain ⟨g, y, hn, hy, hyg, hform, hpre⟩ := elimInrEqInjective (M := M) Fin.elim0 (A.comap (selImpl R Sum.inr))
  have hCoeffIdentity_5 : g.natDegreeIdentity = pull y A := by rw [hform, ← pullIdentity_9, Sum.elim_comp_inr]
  have hg : ValuationConditionConjCondition c g.pre := valuationSubringInProof_33.mono fun ω _ => by
    rw [hpre, frameIff, Subsingleton.elim (ω ∘ Fin.elim0) 0]
    exact zero_mem _
  have hA : liftInProof_4 R y ∈ mvPolynomialDistinct_8 c A := by rw [iffIff_9, liftEqPull, ← hCoeffIdentity_5]; exact hg.natDegreeIdentity
  have hB : ValuationConditionConjCondition c (pull y B) := liftEqPull y B ▸ iffIff_9.1 (h hA)
  exact (hCoeffIdentity_5 ▸ hB.aevalIdentity_74 hn (subringPull hyg B)).congr hy

theorem surjectiveIff (M : SubmoduleSystem.{u} R) (c : M.RealZMODCondition) : ∃ (N : SubmoduleSystem.{u} R) (φ : M.Hom N),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.Sub ι), φ.app ι A ≤ φ.app ι B ↔ c.le A B :=
  ⟨(elimInr_67 c).cardIdentity, (elimInr_67 c).hom, fun _ _ => (elimInr_67 c).surjectiveApp,
    fun _ _ _ _ => (elimInr_67 c).appIff.trans iffHformComapSubmodule⟩

end ArithmeticProofFramework.ElimCompMapPullTheory
