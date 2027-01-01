
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.WeightsChebotarev.Characters
import Mathlib.RepresentationTheory.Character
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.FieldTheory.Separable


/-! Bridge from a list of actual complex irreducible representations.
Finite order supplies the unit circle bound and inversion by conjugation. -/
noncomputable section
namespace LanglandsGaloisGeo.WeightsChebotarev.Artin
open scoped ComplexConjugate
open Finset
variable {G I : Type*} [Group G] [Fintype G] [DecidableEq I]
open Module LinearMap
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem finiteOrderChar (ρ : Representation ℂ G V) (g : G) :
    ‖ρ.character g‖ ≤ finrank ℂ V ∧ ρ.character g⁻¹ = conj (ρ.character g) := by
  classical
  have hn : (orderOf g : ℂ) ≠ 0 := by exact_mod_cast (orderOf_pos g).ne'
  have h : Module.End.IsSemisimple (ρ g) := by
    apply End.isSemisimple_of_squarefree_aeval_eq_zero
      (Polynomial.separable_X_pow_sub_C 1 hn one_ne_zero).squarefree
    rw [map_sub, map_pow, Polynomial.aeval_X, ← map_pow, pow_orderOf_eq_one]
    simp
  let S := ⋃ a : ℂ, (Module.End.eigenspace (ρ g) a : Set V)
  have hs : Submodule.span ℂ S = ⊤ := by
    simp only [S, Submodule.span_iUnion, Submodule.span_eq, h.iSup_eigenspace_eq_top]
  obtain ⟨s, hsub, hsp, hlin⟩ := exists_linearIndependent ℂ S
  have ht : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val : s → V)) := by
    have hr : Set.range (Subtype.val : s → V) = s := by ext; simp
    rw [hr,hsp,hs]
  let b := Basis.mk hlin ht
  let := Module.Finite.finite_basis b
  let := Fintype.ofFinite s
  have eig (i : s) : ∃ a, Module.End.HasEigenvector (ρ g) a (b i) := by
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp (hsub i.property)
    exact ⟨a,by rw [show b i = i.val from Basis.mk_apply _ _ _]; exact ha,b.ne_zero i⟩
  choose a ha using eig
  have hu (i : s) : ‖a i‖ = 1 := by
    apply Complex.norm_eq_one_of_pow_eq_one _ (orderOf_pos g).ne'
    apply smul_left_injective ℂ (b.ne_zero i)
    dsimp only
    rw [← (ha i).pow_apply, ← map_pow, pow_orderOf_eq_one, map_one, one_apply_eq_self, one_smul]
  have ev (i : s) := End.mem_eigenspace_iff.mp (ha i).1
  have ei (i : s) : ρ g⁻¹ (b i) = conj (a i) • b i := by
    have hnz : a i ≠ 0 := by intro h0; simpa [h0] using hu i
    have e := congrArg (ρ g⁻¹) (ev i)
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self, map_smul] at e
    rw [← Complex.inv_eq_conj (hu i)]
    exact (inv_smul_smul₀ hnz _).symm.trans (congrArg ((a i)⁻¹ • ·) e.symm)
  have tr (x : G) (v : s → ℂ) (he : ∀ i, ρ x (b i) = v i • b i) :
      ρ.character x = ∑ i, v i := by
    rw [Representation.character, trace_eq_matrix_trace ℂ b, Matrix.trace]
    refine sum_congr rfl fun i _ => ?_
    simp [Matrix.diag_apply, LinearMap.toMatrix_apply, he]
  rw [tr g a ev, tr g⁻¹ _ ei, map_sum, finrank_eq_card_basis b]
  refine ⟨(norm_sum_le _ _).trans ?_,rfl⟩
  simp [hu]

/-- Once irreducibles and classes are enumerated, the two orthogonality
relations do not require character table hypotheses. -/
def Table.ofIrreducibles (E : I → Type*) [∀ i, AddCommGroup (E i)]
    [∀ i, Module ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)]
    (ρ : ∀ i, Representation ℂ G (E i)) [∀ i, (ρ i).IsIrreducible]
    (distinct : ∀ i j, Nonempty ((ρ j).Equiv (ρ i)) ↔ i = j)
    (t : I) (triv : ∀ g, (ρ t).character g = 1)
    (cl : G → I) (rep : I → G) (sec : ∀ i, cl (rep i) = i)
    (classes : ∀ g h, cl g = cl h ↔ IsConj g h) : Table G I where
  cl := cl
  rep := rep
  sectionRep := sec
  classes := classes
  χ i := (ρ i).character
  classFun i g := by
    obtain ⟨a,ha⟩ := isConj_iff.mp ((classes g (rep (cl g))).mp (sec _).symm)
    rw [← ha, Representation.char_conj]
  dim i := finrank ℂ (E i)
  identity i := (ρ i).char_one
  bound i g := (finiteOrderChar (ρ i) g).1
  trivialRow := t
  trivialChar := triv
  row i j := by
    classical
    let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by
      exact_mod_cast (Nat.card_pos (α := G)).ne')
    have h := Representation.char_orthonormal (ρ i) (ρ j)
    simpa only [Nat.card_eq_fintype_card, distinct, (fun g => (finiteOrderChar (ρ j) g).2)]
      using h

end LanglandsGaloisGeo.WeightsChebotarev.Artin
