module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.Reindex
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.Split2

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IsModularLatticeSupLeSupRightTheory

def subInProof_129 (M : CompleteMeasuredSubmoduleSystem.{0} ℚ) : LatticeRelOfLeOfDualData (M.toSubmoduleSystem.Sub Unit) where
  rel := M.rel
  of_le := M.rel_eq_zero_of_le
  inf := M.rel_inf
  sup A B := by simpa only [SubmoduleSystem.Sub.matrixEqS, SubmoduleSystem.Sub.comapIffValuation_4] using M.rel_map 1 A B
  add := M.rel_add
  strict := M.strict

section uniformMordellCountSharpEqRoot
variable {C R : Type} [Preorder C] [Preorder R] {r r' : PreorderMatrixColTagData C R} {ι κ infinitePlaceInProof : Type}
  [Fintype ι] [Fintype κ] [Fintype infinitePlaceInProof]

theorem matrixEqUniv {M : SubmoduleSystem.{0} ℚ} (U : ι → M.Sub Unit) : detNeZero_2 (fun _ _ => 1) U = univ.sup U := by
  have e : (fun _ _ => 1 : Matrix Unit Unit ℚ) = 1 := by ext; simp
  exact congrArg _ (funext fun i => (congrArg (SubmoduleSystem.Sub.map · (U i)) e).trans (SubmoduleSystem.Sub.matrixEqS _))

theorem matrixEqUniv_2 {M : SubmoduleSystem.{0} ℚ} (K : κ → M.Sub Unit) : mvPolynomialIffEval (fun _ _ => 1) K = univ.inf K := by
  have e : (fun _ _ => 1 : Matrix Unit Unit ℚ) = 1 := by ext; simp
  exact congrArg _ (funext fun k => (congrArg (SubmoduleSystem.Sub.comap · (K k)) e).trans (SubmoduleSystem.Sub.comapIffValuation_4 _))

theorem lowInProof_5 (ρ : PreorderSubMonotoneTagData r) (ρ' : PreorderSubMonotoneTagData r') (b₀ : infinitePlaceInProof → R) (a : ι → C) (b : κ → R) :
    ρ.SubInfinitePlaceBasicTagCases ρ' b₀ Unit (ρ.high a ⊓ ρ.low b ⊔ ρ.low b₀) (ρ'.high a ⊓ ρ'.low b ⊔ ρ'.low b₀) := by
  have h := PreorderSubMonotoneTagData.SubInfinitePlaceBasicTagCases.basic (ρ := ρ) (ρ' := ρ') (b₀ := b₀) a b (fun (_ : Unit) _ => 1) (fun _ _ => 1)
    (1 : Matrix Unit Unit ℚ)
  rwa [matrixEqUniv, matrixEqUniv, matrixEqUniv_2, matrixEqUniv_2, SubmoduleSystem.Sub.matrixEqS, SubmoduleSystem.Sub.matrixEqS, SubmoduleSystem.Sub.nIdentity,
    SubmoduleSystem.Sub.nIdentity] at h

theorem lowInProof_7 (ρ : PreorderSubMonotoneTagData r) (ρ' : PreorderSubMonotoneTagData r') (b₀ : infinitePlaceInProof → R) (u : C) :
    ρ.SubInfinitePlaceBasicTagCases ρ' b₀ Unit (ρ.U u ⊔ ρ.low b₀) (ρ'.U u ⊔ ρ'.low b₀) := by
  simpa [PreorderSubMonotoneTagData.high, PreorderSubMonotoneTagData.low] using lowInProof_5 ρ ρ' b₀ (fun _ : Unit => u) (Empty.elim : Empty → R)

theorem lowInProof_8 (ρ : PreorderSubMonotoneTagData r) (ρ' : PreorderSubMonotoneTagData r') (b₀ : infinitePlaceInProof → R) (a : ι → C) (k : R) :
    ρ.SubInfinitePlaceBasicTagCases ρ' b₀ Unit (ρ.high a ⊓ ρ.K k ⊔ ρ.low b₀) (ρ'.high a ⊓ ρ'.K k ⊔ ρ'.low b₀) := by
  simpa [PreorderSubMonotoneTagData.low] using lowInProof_5 ρ ρ' b₀ a (fun _ : Unit => k)

theorem elimIdentity_27 (ρ : PreorderSubMonotoneTagData r) (u : C) (a : ι → C) : ρ.high (fun o : Option ι => o.elim u a) = ρ.U u ⊔ ρ.high a :=
  le_antisymm
    (Finset.sup_le fun o _ => o.rec le_sup_left fun i => le_sup_of_le_right (le_sup (f := ρ.U ∘ a) (mem_univ i)))
    (sup_le (le_sup (f := ρ.U ∘ fun o : Option ι => o.elim u a) (mem_univ none))
      (Finset.sup_le fun i _ => le_sup (f := ρ.U ∘ fun o : Option ι => o.elim u a) (mem_univ (some i))))

theorem lowIdentity_9 (ρ : PreorderSubMonotoneTagData r) (k : R) (b : κ → R) : ρ.low (fun o : Option κ => o.elim k b) = ρ.K k ⊓ ρ.low b :=
  le_antisymm (le_inf (inf_le (f := ρ.K ∘ fun o : Option κ => o.elim k b) (mem_univ none))
      (Finset.le_inf fun i _ => inf_le (f := ρ.K ∘ fun o : Option κ => o.elim k b) (mem_univ (some i))))
    (Finset.le_inf fun o _ => o.rec inf_le_left fun i => inf_le_of_right_le (inf_le (mem_univ i)))

theorem tagEq_2 (ρ : PreorderSubMonotoneTagData r) (u u' : C) : ρ.high ![u, u'] = ρ.U u ⊔ ρ.U u' := by
  simp [PreorderSubMonotoneTagData.high, Finset.univ_fin2]

theorem lowIdentity_12 (ρ : PreorderSubMonotoneTagData r) (k k' : R) : ρ.low ![k, k'] = ρ.K k ⊓ ρ.K k' := by
  simp [PreorderSubMonotoneTagData.low, Finset.univ_fin2]

theorem matrixNonneg_24 (r : PreorderMatrixColTagData C R) (b : κ → R) (a : ι → C) : 0 ≤ r.matrixInProof_112 b a := NNReal.coe_nonneg _

theorem matrixIdentity_325 (ρ : PreorderSubMonotoneTagData r) (b : κ → R) (a : ι → C) (i : ι) :
    r.matrixInProof_112 b (fun o : Option ι => o.elim (a i) a) = r.matrixInProof_112 b a := by
  refine (ENNReal.ofReal_eq_ofReal_iff (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)).1
    ((ρ.relEqENNReal_7 _ _).symm.trans (Eq.trans ?_ (ρ.relEqENNReal_7 _ _)))
  rw [elimIdentity_27, sup_eq_right.2 (show ρ.U (a i) ≤ ρ.high a from le_sup (f := ρ.U ∘ a) (mem_univ i))]

theorem matrixIdentity_356 (ρ : PreorderSubMonotoneTagData r) (b : κ → R) (a : ι → C) (k : κ) :
    r.matrixInProof_112 (fun o : Option κ => o.elim (b k) b) a = r.matrixInProof_112 b a := by
  refine (ENNReal.ofReal_eq_ofReal_iff (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)).1
    ((ρ.relEqENNReal_7 _ _).symm.trans (Eq.trans ?_ (ρ.relEqENNReal_7 _ _)))
  rw [lowIdentity_9, inf_eq_right.2 (show ρ.low b ≤ ρ.K (b k) from inf_le (mem_univ k))]

variable (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
  r'.N b a m = 1 * r.N b a m) (ρ : PreorderSubMonotoneTagData r) (ρ' : PreorderSubMonotoneTagData r')
include hN

theorem relIdentity_40 (u₀ u₁ u : C) (k : R) (b : κ → R) (i : κ) (hi : b i ≤ k) :
    ρ'.M.rel ((ρ'.U u₀ ⊔ ρ'.low b) ⊓ (ρ'.U u₁ ⊔ ρ'.low b)) (ρ'.U u ⊔ ρ'.K k) =
      ρ.M.rel ((ρ.U u₀ ⊔ ρ.low b) ⊓ (ρ.U u₁ ⊔ ρ.low b)) (ρ.U u ⊔ ρ.K k) := by
  have word : ∀ {r : PreorderMatrixColTagData C R} (ρ : PreorderSubMonotoneTagData r),
      ρ.M.rel ((ρ.U u₀ ⊔ ρ.low b) ⊓ (ρ.U u₁ ⊔ ρ.low b)) (ρ.U u ⊔ ρ.K k) =
        ρ.M.rel ((ρ.U u₀ ⊔ ρ.low b) ⊓ (ρ.U u₁ ⊔ ρ.low b))
          (ρ.U u ⊔ ρ.low b ⊔ (ρ.high ![u₀, u] ⊓ ρ.K k ⊔ ρ.low b)) := fun ρ =>
    (subInProof_129 ρ.M).relIdentity_22
      (inf_le_left.trans (sup_le_sup_right (le_sup (f := ρ.U ∘ ![u₀, u]) (mem_univ 0)) _))
      (le_sup (f := ρ.U ∘ ![u₀, u]) (mem_univ 1)) ((inf_le (mem_univ i)).trans (ρ.monotoneInProof_10 hi))
  rw [word, word, PreorderSubMonotoneTagData.SubInfinitePlaceBasicTagCases.idealIdentity_5 hN ((lowInProof_7 ρ ρ' b u₀).inf (lowInProof_7 ρ ρ' b u₁))
    ((lowInProof_7 ρ ρ' b u).sup (lowInProof_8 ρ ρ' b _ k)), ENNReal.coe_one, one_mul]

theorem relIdentity_44 (k₀ k₁ k : R) (u : C) (a : ι → C) (i : ι) (hi : u ≤ a i) :
    ρ'.M.rel (ρ'.K k ⊓ ρ'.U u) (ρ'.K k₀ ⊓ ρ'.high a ⊔ ρ'.K k₁ ⊓ ρ'.high a) =
      ρ.M.rel (ρ.K k ⊓ ρ.U u) (ρ.K k₀ ⊓ ρ.high a ⊔ ρ.K k₁ ⊓ ρ.high a) := by
  let b : Unit → R := fun _ => k₀
  have word : ∀ {r : PreorderMatrixColTagData C R} (ρ : PreorderSubMonotoneTagData r),
      ρ.M.rel (ρ.K k ⊓ ρ.U u) (ρ.K k₀ ⊓ ρ.high a ⊔ ρ.K k₁ ⊓ ρ.high a) =
        ρ.M.rel (ρ.high (fun _ : Unit => u) ⊓ ρ.K k ⊔ ρ.low b)
          ((ρ.high a ⊓ ρ.K k₀ ⊔ ρ.low b) ⊔ (ρ.high a ⊓ ρ.K k₁ ⊔ ρ.low b)) := fun ρ => by
    have e : ρ.high (fun _ : Unit => u) = ρ.U u := by simp [PreorderSubMonotoneTagData.high]
    rw [e, ← sup_sup_distrib_right, inf_comm (ρ.U u), inf_comm (ρ.high a), inf_comm (ρ.high a)]
    exact (subInProof_129 ρ.M).relIdentity_37 (S := ρ.high a)
      (inf_le_right.trans ((ρ.monotoneInProof_7 hi).trans (le_sup (f := ρ.U ∘ a) (mem_univ i))))
      (sup_le inf_le_right inf_le_right) (le_sup_of_le_left (inf_le_inf_right _ (inf_le (mem_univ ()))))
  rw [word, word, PreorderSubMonotoneTagData.SubInfinitePlaceBasicTagCases.idealIdentity_5 hN (lowInProof_8 ρ ρ' b _ k) ((lowInProof_8 ρ ρ' b a k₀).sup (lowInProof_8 ρ ρ' b a k₁)),
    ENNReal.coe_one, one_mul]
end uniformMordellCountSharpEqRoot

def tagInProof_5 (C : Type) (c : ℝ) : Tag C →o Tag C := ⟨Tag.up c, fun _ _ h => ⟨h.1, add_le_add_left h.2 c⟩⟩

theorem tagNegAddEq {C : Type} (c : ℝ) (t : Tag C) : (t.up c).existsCharZeroIsAlgClosed = t.existsCharZeroIsAlgClosed.up (-c) := Tag.ext rfl (neg_add _ _)

variable {C R : Type} {r : CardMonoCondition C R} (h : r.LocSubmoduleCondition_2) (ρ : PreorderSubMonotoneTagData r) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem pullEqMul_2 (c : ℝ) (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) :
    (r.pull (tagInProof_5 C c) (tagInProof_5 R c)).N b a m = 1 * r.N b a m := by
  refine NNReal.eq ?_
  change (r.N (Tag.up c ∘ b) (Tag.up c ∘ a) m : ℝ) = _
  rw [h.col, h.row, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, one_mul]

theorem relEqOfReal (c : ℝ) (a : ι → Tag C) (b : κ → Tag R) :
    ρ.M.rel (ρ.high (Tag.up c ∘ a)) (ρ.low b) = .ofReal (Real.exp c) * ρ.M.rel (ρ.high a) (ρ.low b) := by
  rw [ρ.relEqENNReal_7, ρ.relEqENNReal_7, ← ENNReal.ofReal_mul (Real.exp_pos c).le]
  exact congrArg _ (h.col _ _ _ _)

theorem relEqOfReal_2 (c : ℝ) (a : ι → Tag C) (b : κ → Tag R) :
    ρ.M.rel (ρ.high a) (ρ.low (Tag.up c ∘ b)) = .ofReal (Real.exp (-c)) * ρ.M.rel (ρ.high a) (ρ.low b) := by
  rw [ρ.relEqENNReal_7, ρ.relEqENNReal_7, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact congrArg _ (h.row _ _ _ _)

end ArithmeticProofFramework.FlatRealization.IsModularLatticeSupLeSupRightTheory
