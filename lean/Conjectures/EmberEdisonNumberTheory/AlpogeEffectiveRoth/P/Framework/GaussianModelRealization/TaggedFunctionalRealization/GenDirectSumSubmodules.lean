module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.GeneralPosition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.RelInfComm

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework
universe u
variable {R : Type} [CommRing R] {A B : Type} {ι κ : Type} [Fintype ι] [Fintype κ]
open SubmoduleSystem SubmoduleSystem.Sub

omit [Fintype κ] in
theorem matrixIff_11 [DecidableEq κ] {t : Matrix κ ι R} : ValuationSubringFintyCondition t ↔ ∃ s : Matrix ι κ R, t * s = 1 := by
  refine exists_congr fun s => ?_
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun j j' => ?_
  rw [Matrix.one_apply]
  congr!

omit [Fintype κ] in
theorem matrixInProof_642 {f : κ → ι} (hf : Function.Injective f) : ValuationSubringFintyCondition (matrixInProof_76 R f) := by
  classical
  exact ⟨(matrixInProof_76 R f).transpose, fun j j' => by rw [matrixEqOne_21 hf, Matrix.one_apply]⟩

theorem matrixFromCols [DecidableEq κ] (t : Matrix κ ι R) : ValuationSubringFintyCondition (Matrix.fromCols t (1 : Matrix κ κ R)) :=
  matrixIff_11.2 ⟨Matrix.fromRows 0 1, by simp [Matrix.fromCols_mul_fromRows]⟩

theorem SubmoduleSystem.Sub.matrixIffEq {M : SubmoduleSystem.{u} R} {t : Matrix κ ι R} (h : ValuationSubringFintyCondition t) (U : M.Sub Unit) :
    (pow ι U).map t = pow κ U := by
  classical
  obtain ⟨s, hs⟩ := matrixIff_11.1 h
  exact powEqObj hs U

namespace GenDirectSumSubmodulesMatrixSubCases

def genDirectSumSubmodules (f : A → B) : ∀ {ι : Type} [Fintype ι], GenDirectSumSubmodulesMatrixSubCases R A ι → GenDirectSumSubmodulesMatrixSubCases R B ι
  | _, _, .gen a => .gen (f a)
  | _, _, @GenDirectSumSubmodulesMatrixSubCases.directSumSubmodules _ _ _ _ _ _ _ e e' => .directSumSubmodules (e.genDirectSumSubmodules f) (e'.genDirectSumSubmodules f)
  | _, _, @GenDirectSumSubmodulesMatrixSubCases.map _ _ _ _ _ _ _ t h e => .map t h (e.genDirectSumSubmodules f)
  | _, _, @GenDirectSumSubmodulesMatrixSubCases.elimFromRows _ _ _ _ _ _ _ t e e' => .elimFromRows t (e.genDirectSumSubmodules f) (e'.genDirectSumSubmodules f)

variable {M : SubmoduleSystem.{u} R}

theorem evalIdentity_73 (f : A → B) (U : B → M.Sub Unit) (e : GenDirectSumSubmodulesMatrixSubCases R A ι) : (e.genDirectSumSubmodules f).eval U = e.eval (U ∘ f) := by
  induction e with
  | gen a => rfl
  | directSumSubmodules e e' ih ih' => simp only [genDirectSumSubmodules, eval, ih, ih']
  | map t h e ih => simp only [genDirectSumSubmodules, eval, ih]
  | elimFromRows t e e' ih ih' => simp only [genDirectSumSubmodules, eval, ih, ih']

theorem evalBoundInProof_7 {U V : A → M.Sub Unit} (h : ∀ a, U a ≤ V a) (e : GenDirectSumSubmodulesMatrixSubCases R A ι) : e.eval U ≤ e.eval V := by
  induction e with
  | gen a => exact h a
  | directSumSubmodules e e' ih ih' => exact directSumSubmodulesBound ih ih'
  | map t _ e ih => exact monoIdentity t ih
  | elimFromRows t e e' ih ih' => exact inf_le_inf ih (monotoneSetoid t ih')

theorem evalIdentity_101 (V : M.Sub Unit) (e : GenDirectSumSubmodulesMatrixSubCases R A ι) : e.eval (fun _ => V) = V.pow ι := by
  induction e with
  | gen a => exact (nIdentity V).symm
  | directSumSubmodules e e' ih ih' => rw [eval, ih, ih', directSumSubmodulesIdentity_2]
  | map t h e ih => rw [eval, ih, matrixIffEq h]
  | elimFromRows t e e' ih ih' => rw [eval, ih, ih', inf_eq_left.2 (comapSubmoduleIff.1 (arithmeticActionSumMemLe t V))]

theorem inductionEmptyOptionOfEquiv (a : A) (ι : Type) [Fintype ι] : Nonempty (GenDirectSumSubmodulesMatrixSubCases R A ι) := by
  refine Fintype.induction_empty_option (P := fun ι _ => Nonempty (GenDirectSumSubmodulesMatrixSubCases R A ι)) ?_ ?_ ?_ ι
  · intro α β _ e ⟨x⟩
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    exact ⟨x.map _ (matrixInProof_642 e.symm.injective)⟩
  · exact ⟨(GenDirectSumSubmodulesMatrixSubCases.gen a).map _ (matrixInProof_642 (f := PEmpty.elim) fun x => x.elim)⟩
  · intro α _ ⟨x⟩
    exact ⟨(x.directSumSubmodules (.gen a)).map _ (matrixInProof_642 (Equiv.optionEquivSumPUnit.{0} α).injective)⟩

theorem evalIdentity_21 (a : A) (ι : Type) [Fintype ι] :
    ∃ e : GenDirectSumSubmodulesMatrixSubCases R A ι, ∀ (M : SubmoduleSystem.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow ι := by
  obtain ⟨e⟩ := inductionEmptyOptionOfEquiv (R := R) a ι
  exact ⟨e.genDirectSumSubmodules fun _ => a, fun M U => by rw [evalIdentity_73]; exact evalIdentity_101 (U a) e⟩

theorem subLeRel_3 (e : GenDirectSumSubmodulesMatrixSubCases R A ι) : ∃ l : List A, ∀ (M : MeasuredSubmoduleSystem.{u} R) (U V : A → M.toSubmoduleSystem.Sub Unit),
    M.rel (e.eval U) (e.eval V) ≤ (l.map fun a => M.rel (U a) (V a)).sum := by
  induction e with
  | gen a => exact ⟨[a], fun M U V => by simp [eval]⟩
  | directSumSubmodules e e' ih ih' =>
    obtain ⟨l, h⟩ := ih
    obtain ⟨l', h'⟩ := ih'
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append, eval, eval, M.relIdentity_13]
    exact add_le_add (h M U V) (h' M U V)
  | map t _ e ih =>
    obtain ⟨l, h⟩ := ih
    exact ⟨l, fun M U V => (M.relBound_5 t _ _).trans (h M U V)⟩
  | elimFromRows t e e' ih ih' =>
    obtain ⟨l, h⟩ := ih
    obtain ⟨l', h'⟩ := ih'
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append]
    exact (M.relBound_15 _ _ _ _).trans (add_le_add (h M U V) ((M.relBound_8 t _ _).trans (h' M U V)))

variable {M : MeasuredSubmoduleSystem.{u} R}

theorem relDistinct_12 {U V : A → M.toSubmoduleSystem.Sub Unit} (h : ∀ a, M.rel (U a) (V a) ≠ ∞) (e : GenDirectSumSubmodulesMatrixSubCases R A ι) :
    M.rel (e.eval U) (e.eval V) ≠ ∞ := by
  obtain ⟨l, hl⟩ := e.subLeRel_3
  refine ne_top_of_le_ne_top ?_ (hl M U V)
  clear hl
  induction l with
  | nil => simp
  | cons a l ih => simpa using ⟨h a, ih⟩

theorem evalGt_12 {α : Type} {l : Filter α} {U V : α → A → M.toSubmoduleSystem.Sub Unit}
    (h : ∀ a, M.CondSuccCondition l (fun x => U x a) fun x => V x a) (e : GenDirectSumSubmodulesMatrixSubCases R A ι) :
    M.CondSuccCondition l (fun x => e.eval (U x)) fun x => e.eval (V x) := by
  obtain ⟨s, hs⟩ := e.subLeRel_3
  refine .tendstoOfTendstoOfTendstoOfLeOfLe ?_ (.of_forall fun x => hs M (U x) (V x))
  simpa using tendsto_list_sum s fun a _ => h a

theorem evalBoundInProof_8 {M : SubmoduleSystem.{u} R} {α : Type} {l : Filter α} {V : α → M.Sub Unit}
    {U : α → A → M.Sub Unit} (h : ∀ a, ∀ᶠ x in l, V x ≤ U x a) (e : GenDirectSumSubmodulesMatrixSubCases R A ι) :
    ∀ᶠ x in l, (V x).pow ι ≤ e.eval (U x) := by
  induction e with
  | gen a => exact (h a).mono fun x hx => (nIdentity _).trans_le hx
  | directSumSubmodules e e' ih ih' => exact (ih.and ih').mono fun x hx => (directSumSubmodulesIdentity_2 _).trans_le (directSumSubmodulesBound hx.1 hx.2)
  | map t ht e ih => exact ih.mono fun x hx => (matrixIffEq ht _).symm.trans_le (monoIdentity t hx)
  | elimFromRows t e e' ih ih' =>
    exact (ih.and ih').mono fun x hx => le_inf hx.1 ((comapSubmoduleIff.1 (arithmeticActionSumMemLe t _)).trans (monotoneSetoid t hx.2))
end GenDirectSumSubmodulesMatrixSubCases

theorem MeasuredSubmoduleSystem.relIdentity_34 (M : MeasuredSubmoduleSystem.{u} R) {μ : Type} [Fintype μ] {k : Matrix μ ι R} {p : Matrix κ ι R}
    (h : ValuationSubringFintyCondition (Matrix.fromRows k p)) {P : M.toSubmoduleSystem.Sub ι} {V : M.toSubmoduleSystem.Sub Unit} (hV : V.pow ι ≤ P) :
    M.rel (P.map (Matrix.fromRows k p)) (V.pow _) =
      M.rel (P.map k) (V.pow μ) + M.rel ((P ⊓ Sub.comap k ⊥).map p) (V.pow κ) := by
  classical
  have hle : V.pow (μ ⊕ κ) ≤ P.map (Matrix.fromRows k p) := (matrixIffEq h V).symm.trans_le (monoIdentity _ hV)
  have hfst : (P.map (Matrix.fromRows k p)).map (matrixInProof_76 R Sum.inl) = P.map k := by
    rw [Sub.hIdentity, matrixEqSubmatrix]; rfl
  have hkerImpl : P.map (Matrix.fromRows k p) ⊓ Sub.comap (matrixInProof_76 R Sum.inl) ⊥ =
      ((P ⊓ Sub.comap k ⊥).map p).map (Matrix.fromRows 0 1) := by
    rw [← comapSubmoduleIdentity_2, Sub.comapEqV, matrixEqSubmatrix, Sub.hIdentity, Matrix.fromRows_mul, Matrix.zero_mul,
      Matrix.one_mul]
    refine aEqB fun y => exists_congr fun x => and_congr_right fun hx => ?_
    rw [arithmeticActionEqElim, arithmeticActionEqElim, arithmeticActionEqZero, show arithmeticAction M.W k x = 0 from hx.2]
  have hsplit : Matrix.fromCols (0 : Matrix κ μ R) (1 : Matrix κ κ R) *
      Matrix.fromRows (0 : Matrix μ κ R) (1 : Matrix κ κ R) = 1 := by
    simp [Matrix.fromCols_mul_fromRows]
  rw [M.relIdentity_8 (matrixInProof_76 R Sum.inl) hle, hfst, matrixIffEq (matrixInProof_642 Sum.inl_injective), hkerImpl,
    M.relIdentity_6 (Matrix.fromRows 0 1), comapSubmoduleIdentity_16 hsplit]

end ArithmeticProofFramework
