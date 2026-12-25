module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.AppBot

@[expose] public section

open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace SubmoduleSystem
variable {R : Type} [CommRing R]

theorem Sub.subIdentity_33 {M : SubmoduleSystem.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (p : Matrix ι μ R)
    (k : Matrix κ μ R) : Sub.comap (Matrix.fromRows p k) (⊥ : M.Sub _) = Sub.comap k ⊥ ⊓ Sub.comap p ⊥ :=
  Sub.ext fun x => by
    simp only [Sub.subMatrixEq, Submodule.mem_inf, Sub.submoduleSystemIffArithmeticAction, Sub.subEqBot_3, Submodule.mem_bot, arithmeticActionEqElim,
      funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, and_comm]

theorem algebraMapEqMatrixDependent (M N : SubmoduleSystem.{u} R) : ∃ (P : SubmoduleSystem.{u} R) (φ : P.Hom M) (ψ : P.Hom N),
    ∀ (A : M.Sub Unit) (B : N.Sub Unit), ∃ C, φ.app Unit C = A ∧ ψ.app Unit C = B := by
  obtain ⟨φ, hφ⟩ := appIdentity_19 (N := fun b => cond b M N) true
  obtain ⟨ψ, hψ⟩ := appIdentity_19 (N := fun b => cond b M N) false
  exact ⟨_, φ, ψ, fun A B => ⟨productSubmodulesSub (M := fun b => cond b M N) (Bool.rec B A), hφ _ _, hψ _ _⟩⟩
end SubmoduleSystem

namespace FiniteMassSubmoduleSystem
open SubmoduleSystem
variable {R : Type} [CommRing R] {M N : FiniteMassSubmoduleSystem.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem subEqMatrix (S : M.Sub μ) (p : Matrix ι μ R) (k : Matrix κ μ R) :
    rank ((S ⊓ Sub.comap k ⊥).map p : M.Sub ι) =
      rank (S.map (Matrix.fromRows p k) : M.Sub _) - rank (S.map k : M.Sub κ) := by
  have h₁ := rank_eq_rank_map_add_rank_inf_ker k S
  have h₂ := rank_eq_rank_map_add_rank_inf_ker (Matrix.fromRows p k) S
  have h₃ := rank_eq_rank_map_add_rank_inf_ker p (S ⊓ Sub.comap k ⊥)
  rw [Sub.subIdentity_33, ← inf_assoc] at h₂
  linarith

theorem subIdentity_61 (t : Matrix κ (Unit × ι) R) (U : ι → M.Sub Unit) :
    (Sub.pi U).map t = (⨆ i, Sub.columnImage (fun k => t k ((), i)) (U i) : M.Sub κ) :=
  (submoduleSystemIdentity_2 (Matrix.of fun k i => t k ((), i)) U).symm

section Tagged
variable {T : Type} {U : Option T → M.Sub Unit} {V : Option T → N.Sub Unit} (hU : U none = ⊤) (hV : V none = ⊤)
  (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
    rank (M := M) (⨆ i, Sub.columnImage (fun k => t k i) (U (a i))) = rank (M := N) (⨆ i, Sub.columnImage (fun k => t k i) (V (a i))))
include hU hV h

theorem appTag {P : SubmoduleSystem.{u} R} (φ : P.Hom M.toSubmoduleSystem) (ψ : P.Hom N.toSubmoduleSystem) {W : Option T → P.Sub Unit}
    (hφ : ∀ j, φ.app Unit (W j) = U j) (hψ : ∀ j, ψ.app Unit (W j) = V j) {A : P.Sub ι}
    (hA : GeneratedBy (Set.range W) ι A) : rank (M := N) (ψ.app ι A) = rank (M := M) (φ.app ι A) := by
  obtain ⟨n, m, S, k, p, hS, rfl⟩ := hA.subEqSubmoduleSystem
  have tag : ∀ i, ∃ j, φ.app Unit (S i) = U j ∧ ψ.app Unit (S i) = V j := fun i => by
    rcases hS i with ⟨j, e⟩ | e
    · exact ⟨j, e ▸ hφ j, e ▸ hψ j⟩
    · exact ⟨none, by rw [e, φ.appEqTop, hU], by rw [e, ψ.appEqTop, hV]⟩
  choose a ha ha' using tag
  simp only [Hom.app_map, Hom.appIdentity, Hom.app_comap, Hom.appEqBot, Hom.appEqSub, ha, ha', subEqMatrix,
    subIdentity_61]
  exact congrArg₂ (· - ·) (h a (Matrix.of fun r i => Matrix.fromRows p k r ((), i))).symm
    (h a (Matrix.of fun r i => k r ((), i))).symm

theorem subRange (hgen : ∀ (ι : Type) [Fintype ι],
      RealValuedLattice.isAlgClosedIsLocalRing (L := M.Sub ι) {A | GeneratedBy (Set.range U) ι A} = Set.univ) :
    ∃ χ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem, (∀ j, χ.app Unit (U j) = V j) ∧ SubAppCondition χ := by
  obtain ⟨P, φ, ψ, pair⟩ := algebraMapEqMatrixDependent M.toSubmoduleSystem N.toSubmoduleSystem
  choose W hφ hψ using fun j => pair (U j) (V j)
  have uniformMordellCountSharpEqRoot := botInfGt (Set.range W)
  have word : ∀ ι [Fintype ι] A, GeneratedBy (Set.range W) ι (uniformMordellCountSharpEqRoot.mvPolynomialIdentity_12.app ι A) := fun ι _ A =>
    uniformMordellCountSharpEqRoot.rangeIdentity_16.le ⟨A, rfl⟩
  have dense : Hom.OverValuationCondition_2 (N := M.toMeasuredSubmoduleSystem) (φ.comp uniformMordellCountSharpEqRoot.mvPolynomialIdentity_12) := fun ι _ B ε hε => by
    obtain ⟨δ, hδ, hMvPolynomialEqMul⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < ε := by
      obtain ⟨δ, -, h₁, h₂⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
      exact ⟨δ, ENNReal.ofReal_pos.1 h₁, h₂⟩
    obtain ⟨A, hA, d⟩ := (hgen ι).ge (Set.mem_univ B) δ hδ
    obtain ⟨A', hA', rfl⟩ := φ.powIdentity_17 (𝒱 := Set.range W) (by rintro _ ⟨j, rfl⟩; exact ⟨_, ⟨j, rfl⟩, hφ j⟩) hA
    obtain ⟨A'', rfl⟩ := uniformMordellCountSharpEqRoot.rangeIdentity_16.ge hA'
    refine ⟨A'', lt_trans ?_ hMvPolynomialEqMul⟩
    rw [relEqENNReal_2, relEqENNReal_2, ← ENNReal.ofReal_add (RealValuedLattice.relNonneg ..) (RealValuedLattice.relNonneg ..),
      ENNReal.ofReal_lt_ofReal_iff hδ, ← RealValuedLattice.relIdentity_2, RealValuedLattice.supCommInfCommEq]
    exact d
  have statement_eq_proof_type : ∀ ι [Fintype ι] A B, N.rel ((ψ.comp uniformMordellCountSharpEqRoot.mvPolynomialIdentity_12).app ι A) ((ψ.comp uniformMordellCountSharpEqRoot.mvPolynomialIdentity_12).app ι B) =
      (1 : NNReal) * M.rel ((φ.comp uniformMordellCountSharpEqRoot.mvPolynomialIdentity_12).app ι A) ((φ.comp uniformMordellCountSharpEqRoot.mvPolynomialIdentity_12).app ι B) := fun ι _ A B => by
    rw [ENNReal.coe_one, one_mul, relEqENNReal_2, relEqENNReal_2, RealValuedLattice.rel, RealValuedLattice.rel, ← Hom.appIdentity,
      ← Hom.appIdentity]
    simp only [subCardEq, Hom.appIdentity_10, appTag hU hV h φ ψ hφ hψ (word ι _)]
  obtain ⟨χ, ⟨ext, rel⟩, -⟩ := Hom.OverValuationCondition_2.castSuccEqLast (N := M.toCompleteMeasuredSubmoduleSystem) (P := N.toCompleteMeasuredSubmoduleSystem) dense (ψ.comp uniformMordellCountSharpEqRoot.mvPolynomialIdentity_12) 1 statement_eq_proof_type
  refine ⟨χ, fun j => ?_, coneSub fun ι _ A B => by rw [rel, ENNReal.coe_one, one_mul]⟩
  obtain ⟨A, hA⟩ := uniformMordellCountSharpEqRoot.rangeIdentity_16.ge (GeneratedBy.gen ⟨j, rfl⟩)
  have := ext Unit A
  rwa [Hom.appIdentity_10, Hom.appIdentity_10, hA, hφ, hψ] at this
end Tagged
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
