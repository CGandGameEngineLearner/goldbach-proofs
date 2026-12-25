module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.Left
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.Reindex

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TagReadTheory
open SubmoduleSystem.Sub

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

section logPos
variable {M : CompleteMeasuredSubmoduleSystem.{0} ℚ} {A B : M.toSubmoduleSystem.Sub Unit} (W : SubReadSurjReadData M A B) (hBA : B ≤ A)
include hBA

theorem readEqRel_3 {S : M.toSubmoduleSystem.Sub μ} (hB : pow μ B ≤ S) (hA : S ≤ pow μ A) :
    FiniteMassSubmoduleSystem.rank (W.read μ S) = (M.rel S (pow μ B)).toReal := by
  rw [FiniteMassSubmoduleSystem.rank, ← W.hReadEqBot, W.relIdentity_15 μ S _ hB hA le_rfl (spanBound_2 hBA)]

theorem readEqScalarColumnImage (v : μ → ℚ) {U : M.toSubmoduleSystem.Sub Unit} (hU : U ≤ A) :
    W.read μ (columnImage v U ⊔ pow μ B) = columnImage v (W.read Unit (U ⊔ B)) := by
  have h := W.matrixSub_6 (fun i (_ : Unit) => v i) (U ⊔ B) ((nIdentity B).le.trans le_sup_right)
    ((sup_le hU hBA).trans (nIdentity A).ge)
  have e : columnImage v (U ⊔ B) ⊔ pow μ B = columnImage v U ⊔ pow μ B := by
    rw [scalarColumnImageIdentity, sup_assoc, sup_eq_right.2 (scalarColumnImageBound v B)]
  exact (congrArg _ e.symm).trans h

theorem readIdentity_3 (q : Matrix μ ι ℚ) {U : ι → M.toSubmoduleSystem.Sub Unit} (hU : ∀ i, U i ≤ A) :
    W.read μ (detNeZero_2 q U ⊔ pow μ B) = detNeZero_2 q fun i => W.read Unit (U i ⊔ B) := by
  classical
  have hle : ∀ i, columnImage (fun m => q m i) (U i) ≤ pow μ A := fun i => (scalarColumnImageBound _ _).trans (spanBound_2 (hU i))
  unfold detNeZero_2
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simpa using W.hReadEqBot μ
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert, sup_sup_distrib_right, W.hTBound μ _ _ le_sup_right
      (sup_le (hle i) (spanBound_2 hBA)) le_sup_right (sup_le (Finset.sup_le fun j _ => hle j) (spanBound_2 hBA)), ih,
      readEqScalarColumnImage W hBA _ (hU i)]

theorem readIdentity_4 (p : Matrix κ μ ℚ) {K : κ → M.toSubmoduleSystem.Sub Unit} (hB : ∀ k, B ≤ K k) (hA : ∀ k, K k ≤ A) :
    W.read μ (pow μ A ⊓ mvPolynomialIffEval p K) = mvPolynomialIffEval p fun k => W.read Unit (K k) := by
  classical
  have hle : ∀ k, pow μ B ≤ (K k).comap fun _ m => p k m := fun k =>
    comapSubmoduleIff_3.1 ((arithmeticActionSumMemLe _ B).trans ((nIdentity B).le.trans (hB k)))
  unfold mvPolynomialIffEval
  induction (univ : Finset κ) using Finset.induction_on with
  | empty => simpa using W.hReadEqTop μ
  | insert k s hk ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_inf_distrib_left, W.readIdentity μ _ _
      (le_inf (spanBound_2 hBA) (hle k)) inf_le_left (le_inf (spanBound_2 hBA) (Finset.le_inf fun j _ => hle j))
      inf_le_left, ih]
    exact congrArg (· ⊓ _) (W.matrixSub_8 _ _ ((nIdentity B).le.trans (hB k)) ((hA k).trans (nIdentity A).ge))
end logPos

def subMembership {C ι : Type} (h : ℝ) (a : ι → C) : ι → Tag C := fun i => ⟨a i, h⟩

section readInProof
variable {C R : Type} {r : CardMonoCondition C R} (ρ : PreorderSubMonotoneTagData r) {c₀ : C} {r₀ : R}

theorem leRfl_13 (u : C) : r.TagMatrixCondition u u := fun _ _ _ _ => le_rfl
theorem leRfl_15 (τ : R) : r.TagMatrixCondition_2 τ τ := fun _ _ _ _ => le_rfl

theorem relIdentity_27 [DecidableEq μ] (a : ι → Tag C) (k₀ : Tag R) (q : Matrix μ ι ℚ) :
    ρ.M.rel (detNeZero_2 q (ρ.U ∘ a)) (pow μ (ρ.K k₀)) = r.N (fun _ => k₀) a q := by
  have h := ρ.rel_eq a (fun _ : μ => k₀) 1 q
  rwa [Matrix.one_mul, show ρ.K ∘ (fun _ : μ => k₀) = fun _ => ρ.K k₀ from rfl, matrixIdentity_109] at h

theorem leSupMemUnivLe_4 (a : ι → Tag C) (i : ι) : ρ.U (a i) ≤ ρ.high a := Finset.le_sup (f := ρ.U ∘ a) (mem_univ i)

theorem lowBound (b : κ → Tag R) (k : κ) : ρ.low b ≤ ρ.K (b k) := Finset.inf_le (f := ρ.K ∘ b) (mem_univ k)

theorem lowBoundSupLeSupLeftLe {u : C} (h : r.TagMatrixCondition u c₀) (c : ℝ) (k₀ : Tag R) : ρ.U ⟨u, c⟩ ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K k₀ :=
  (ρ.lowBound_2 h c fun _ : Unit => k₀).trans (sup_le_sup_left (lowBound ρ (fun _ : Unit => k₀) ()) _)

theorem arithmeticActionMembership_6 (a : ι → Tag C) (q : Matrix μ ι ℚ) (p : Matrix κ μ ℚ) (k : κ) {x}
    (hx : x ∈ (detNeZero_2 q (ρ.U ∘ a)).1) : (fun _ => arithmeticAction _ p x k) ∈ (ρ.high a).1 :=
  aevalMemSubmodule_3.1 (arithmeticActionSumMemLe p _ ⟨x, bBoundSpanBoundLe q (leSupMemUnivLe_4 ρ a) hx, rfl⟩) k

variable {a : ι → C} {b : κ → R} (ha : ∀ i, r.TagMatrixCondition (a i) c₀) (hb : ∀ k, r.TagMatrixCondition_2 (b k) r₀)
  (q : Matrix μ ι ℚ) (p : Matrix κ μ ℚ)

include hb in
theorem subMembershipBound_8 :
    detNeZero_2 q (ρ.U ∘ subMembership 0 a) ⊓ pow μ (ρ.K ⟨r₀, 0⟩) ≤ mvPolynomialIffEval p (ρ.K ∘ subMembership 0 b) := fun x hx =>
  subIff_7.2 fun k => ρ.tagIsGLBLe (hb k) 0 (subMembership 0 a)
    ⟨aevalMemSubmodule_3.1 (arithmeticActionSumMemLe p _ ⟨x, hx.2, rfl⟩) k, arithmeticActionMembership_6 ρ _ q p k hx.1⟩

include hb in
theorem subMembershipIdentity_26 [DecidableEq μ] :
    r.N (subMembership 0 b) (subMembership 0 a) (p * q) +
      ρ.M.rel (detNeZero_2 q (ρ.U ∘ subMembership 0 a) ⊓ mvPolynomialIffEval p (ρ.K ∘ subMembership 0 b)) (pow μ (ρ.K ⟨r₀, 0⟩)) =
      r.N (subMembership 0 fun _ => r₀) (subMembership 0 a) q := by
  have h₀ := subMembershipBound_8 ρ (a := a) hb q p
  rw [← ρ.rel_eq, show subMembership 0 (fun _ : μ => r₀) = fun _ => ⟨r₀, 0⟩ from rfl, ← relIdentity_27 ρ,
    ← ρ.M.rel_inf (detNeZero_2 q _) (pow μ _), ρ.M.rel_add (le_inf inf_le_left h₀) inf_le_left, ρ.M.rel_inf]
  congr 1
  refine ρ.M.relIdentity_3 (le_antisymm ?_ (inf_le_inf_left _ inf_le_right))
  exact le_inf inf_le_left (le_inf (inf_le_left.trans inf_le_left) inf_le_right)

include ha hb in
theorem subMembershipIdentity_27 :
    (detNeZero_2 q (ρ.U ∘ subMembership 0 a) ⊔ pow μ (ρ.K ⟨r₀, 0⟩)) ⊓ mvPolynomialIffEval p (fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) =
      detNeZero_2 q (ρ.U ∘ subMembership 0 a) ⊓ mvPolynomialIffEval p (ρ.K ∘ subMembership 0 b) ⊔ pow μ (ρ.K ⟨r₀, 0⟩) := by
  have hK : pow μ (ρ.K ⟨r₀, 0⟩) ≤ mvPolynomialIffEval p fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := fun x hx =>
    subIff_7.2 fun k => (le_sup_right : ρ.K ⟨r₀, 0⟩ ≤ _) (aevalMemSubmodule_3.1 (arithmeticActionSumMemLe p _ ⟨x, hx, rfl⟩) k)
  rw [sup_comm, sup_inf_assoc_of_le _ hK, sup_comm]
  congr 1
  refine aEqB fun x => and_congr_right fun hx => subIff_7.trans (Iff.trans (forall_congr' fun k => ?_) subIff_7.symm)
  have hy := arithmeticActionMembership_6 ρ _ q p k hx
  revert hy
  generalize (fun _ : Unit => arithmeticAction _ p x k) = y
  intro hy
  constructor
  · intro h
    obtain ⟨u, hu, z, hz, rfl⟩ := addIff_3.1 h
    refine (ρ.K ⟨b k, 0⟩).1.add_mem hu.2
      (ρ.tagIsGLBLe (hb k) 0 (fun o : Option ι => o.elim ⟨c₀, 0⟩ (subMembership 0 a)) ⟨hz, ?_⟩)
    have h₁ : ρ.high (subMembership 0 a) ≤ ρ.high fun o : Option ι => o.elim ⟨c₀, 0⟩ (subMembership 0 a) :=
      Finset.sup_le fun i _ => leSupMemUnivLe_4 ρ (fun o : Option ι => o.elim ⟨c₀, 0⟩ (subMembership 0 a)) (some i)
    have h₂ := leSupMemUnivLe_4 ρ (fun o : Option ι => o.elim ⟨c₀, 0⟩ (subMembership 0 a)) none hu.1
    simpa using Submodule.sub_mem _ (h₁ hy) h₂
  · intro h
    let β : Bool → Tag R := fun o => if o then ⟨r₀, 0⟩ else ⟨b k, 0⟩
    have h₁ : ρ.high (subMembership 0 a) ≤ ρ.U ⟨c₀, 0⟩ ⊔ ρ.low β := Finset.sup_le fun i _ => ρ.lowBound_2 (ha i) 0 β
    obtain ⟨u, hu, z, hz, rfl⟩ := addIff_3.1 (h₁ hy)
    refine addIff_3.2 ⟨u, ⟨hu, ?_⟩, z, lowBound ρ β true hz, rfl⟩
    simpa using Submodule.sub_mem (ρ.K ⟨b k, 0⟩).1 h (lowBound ρ β false hz)

abbrev AddMonoidAlgebraCondition (c₀ : C) (r₀ : R) := SubReadSurjReadData ρ.M (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩)

variable {ρ} (W : AddMonoidAlgebraCondition ρ c₀ r₀)

def evalDistinct (u : C) : W.N.Sub Unit := W.read Unit (ρ.U ⟨u, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)
def cardEqLinearMap (τ : R) : W.N.Sub Unit := W.read Unit (ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)

theorem evalDistinctEqTop : evalDistinct W c₀ = ⊤ := by rw [evalDistinct, ← W.hReadEqTop Unit, nIdentity]

theorem botIdentity_18 : cardEqLinearMap W r₀ = ⊥ := 
  (congrArg _ ((sup_eq_right.2 inf_le_right).trans (nIdentity _).symm)).trans (W.hReadEqBot Unit)

include ha hb in
theorem evalDistinctSubMembership_2 :
    FiniteMassSubmoduleSystem.rank (M := W.N) (detNeZero_2 q (fun i => evalDistinct W (a i)) ⊓ mvPolynomialIffEval p fun k => cardEqLinearMap W (b k)) =
      r.N (subMembership 0 fun _ => r₀) (subMembership 0 a) q - r.N (subMembership 0 b) (subMembership 0 a) (p * q) := by
  classical
  have hU : ∀ i, (ρ.U ∘ subMembership 0 a) i ≤ ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := fun i => lowBoundSupLeSupLeftLe ρ (ha i) 0 _
  have hX := sup_le (bBoundSpanBoundLe q hU) (spanBound_2 le_sup_right)
  have hK : pow μ (ρ.K ⟨r₀, 0⟩) ≤ mvPolynomialIffEval p fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := fun x hx =>
    subIff_7.2 fun k => (le_sup_right : ρ.K ⟨r₀, 0⟩ ≤ _) (aevalMemSubmodule_3.1 (arithmeticActionSumMemLe p _ ⟨x, hx, rfl⟩) k)
  have h₁ := readIdentity_3 W le_sup_right q hU
  have h₂ := readIdentity_4 W le_sup_right p (K := fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)
    (fun _ => le_sup_right) fun _ => sup_le_sup_right inf_le_left _
  have h₃ := subMembershipIdentity_26 ρ (a := a) hb q p
  unfold evalDistinct cardEqLinearMap
  erw [← h₁]
  rw [← h₂, ← W.readIdentity μ _ _ le_sup_right hX (le_inf (spanBound_2 le_sup_right) hK) inf_le_left, ← inf_assoc,
    inf_eq_left.2 hX, subMembershipIdentity_27 ρ ha hb, readEqRel_3 W le_sup_right le_sup_right
      ((sup_le_sup_right inf_le_left _).trans hX), ρ.M.relIdentity, eq_sub_iff_add_eq']
  have hfin := (ENNReal.add_ne_top.1 (h₃.trans_ne ENNReal.coe_ne_top)).2
  rw [← ENNReal.coe_toReal, ← ENNReal.coe_toReal, ← h₃, ENNReal.toReal_add ENNReal.coe_ne_top hfin]

include ha in
theorem evalDistinctSubMembership : FiniteMassSubmoduleSystem.rank (M := W.N) (detNeZero_2 q fun i => evalDistinct W (a i)) = r.N (subMembership 0 fun _ => r₀) (subMembership 0 a) q := by
  have h := evalDistinctSubMembership_2 (b := (Empty.elim : Empty → R)) ha (fun k => k.elim) q 0 W
  rwa [topIdentity_7, inf_top_eq, Matrix.zero_mul, r.zero, NNReal.coe_zero, sub_zero] at h

include hb in
theorem subMembershipMatrix [DecidableEq μ] : FiniteMassSubmoduleSystem.rank (M := W.N) (mvPolynomialIffEval p fun k => cardEqLinearMap W (b k)) =
    r.N (subMembership 0 fun _ => r₀) (subMembership 0 fun _ => c₀) (1 : Matrix μ μ ℚ) - r.N (subMembership 0 b) (subMembership 0 fun _ => c₀) p := by
  have h := evalDistinctSubMembership_2 (a := fun _ : μ => c₀) (fun _ => leRfl_13 c₀) hb 1 p W
  rwa [evalDistinctEqTop, matrixIdentity_65, matrixIdentity_109, subEqTop_3, top_inf_eq, Matrix.mul_one] at h
end readInProof

end ArithmeticProofFramework.FlatRealization.TagReadTheory
