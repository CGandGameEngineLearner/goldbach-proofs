module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.ComapSubmodule2
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.MapRelIffMapInfTheory
universe u
open SubmoduleSystem SubmoduleSystem.Sub
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι ι' κ J : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype J]

open Classical in
abbrev supportLeCard (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)

omit [Fintype ι'] in
theorem arithmeticActionIdentity_65 (t : Matrix ι' ι R) (x : ι × κ → M.W) :
    arithmeticAction M.W (supportLeCard κ t) x = fun p => arithmeticAction M.W t (fun i => x (i, p.2)) p.1 := by
  classical
  funext p
  simp [arithmeticActionEqSum, Fintype.sum_prod_type, Matrix.one_apply]

theorem subIdentity_59 (t : Matrix ι' ι R) (Y : J → M.Sub ι) :
    (Sub.pi Y).map (supportLeCard J t) = Sub.pi fun j => (Y j).map t := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact submoduleSystemIff.2 fun j => ⟨_, submoduleSystemIff.1 hx j, by rw [arithmeticActionIdentity_65]⟩
  · choose x hx e using fun j => specIffTop.1 (submoduleSystemIff.1 hy j)
    refine ⟨fun p => x p.2 p.1, submoduleSystemIff.2 hx, ?_⟩
    rw [arithmeticActionIdentity_65]
    exact funext fun p => congrFun (e p.2) p.1

theorem subIdentity_120 (t : Matrix ι' ι R) (Y : J → M.Sub ι') :
    (Sub.pi Y).comap (supportLeCard J t) = Sub.pi fun j => (Y j).comap t :=
  Sub.ext fun x => by simp only [submoduleSystemIffArithmeticAction, submoduleSystemIff, arithmeticActionIdentity_65]

theorem subIffLe {A B : M.Sub κ} (h : B ≤ A) : B.mvPolynomialIffEval ι ≤ A.mvPolynomialIffEval ι :=
  fun _ hx => subIff_7.2 fun i => h (subIff_7.1 hx i)

theorem directSumSubmodulesIdentity_2 (U : M.Sub Unit) : U.pow (ι ⊕ κ) = (U.pow ι).directSum (U.pow κ) :=
  Sub.ext fun x => by simp only [aevalMemSubmodule_3, directSumSubmodulesIffInl, Sum.forall]

omit [Fintype ι] in
theorem selEqOne_2 [DecidableEq ι] (e : ι ≃ κ) : selImpl R e * selImpl R e.symm = 1 := by
  rw [selIdentity, e.symm_comp_self, oneIdentity_6]

theorem comapSubmoduleEqSel (e : ι ≃ κ) (A : M.Sub ι) : A.comap (selImpl R e) = A.map (selImpl R e.symm) := by
  classical
  exact (comapSubmoduleIdentity (selEqOne_2 e.symm) (selEqOne_2 e) A).symm

theorem comapSubmoduleEqA_3 (e : ι ≃ κ) (A : M.Sub ι) : (A.comap (selImpl R e)).comap (selImpl R e.symm) = A := by
  classical rw [comapEqV, selEqOne_2, comapIffValuation_4]

theorem comapSubmoduleIff_6 (e : ι ≃ κ) {A B : M.Sub ι} : A.comap (selImpl R e) ≤ B.comap (selImpl R e) ↔ A ≤ B :=
  ⟨fun h => by simpa only [comapSubmoduleEqA_3] using monotoneSetoid (selImpl R e.symm) h, monotoneSetoid _⟩

def supportEqAlgebraMap (e : ι ≃ κ) : M.Sub ι ≃o M.Sub κ where
  toFun A := A.comap (selImpl R e)
  invFun B := B.comap (selImpl R e.symm)
  left_inv := comapSubmoduleEqA_3 e
  right_inv := comapSubmoduleEqA_3 e.symm
  map_rel_iff' := comapSubmoduleIff_6 e

theorem iffSub_5 {e : ι ≃ κ} {A : M.Sub ι} {x} : x ∈ (supportEqAlgebraMap e A).1 ↔ (fun i => x (e i)) ∈ A.1 := comapSubmoduleIff_2
theorem iffSub_4 {e : ι ≃ κ} {A : M.Sub κ} {x} : x ∈ ((supportEqAlgebraMap e).symm A).1 ↔ (fun i => x (e.symm i)) ∈ A.1 :=
  comapSubmoduleIff_2

theorem relIdentity_57 (N : MeasuredSubmoduleSystem.{u} R) (e : ι ≃ κ) (A B : N.toSubmoduleSystem.Sub ι) : N.rel (supportEqAlgebraMap e A) (supportEqAlgebraMap e B) = N.rel A B := by
  classical
  change N.rel (A.comap (selImpl R e)) (B.comap (selImpl R e)) = _
  rw [comapSubmoduleEqSel, comapSubmoduleEqSel, N.relIdentity_10 (selEqOne_2 e)]

def up (ι : Type) [Fintype ι] : M.Sub ι ≃o M.Sub (ι × Unit) := supportEqAlgebraMap (Equiv.prodPUnit ι).symm
theorem mvPolynomialIffEven {A : M.Sub ι} {x} : x ∈ (up ι A).1 ↔ (fun i => x (i, ())) ∈ A.1 := iffSub_5
theorem subIdentity_160 (A : M.Sub ι) : up ι A = Sub.pi fun _ : Unit => A :=
  Sub.ext fun _ => mvPolynomialIffEven.trans ⟨fun h => submoduleSystemIff.2 fun _ => h, fun h => submoduleSystemIff.1 h ()⟩
theorem powLeAdd_3 (U : M.Sub Unit) : up ι (U.pow ι) = U.mvPolynomialIffEval ι :=
  Sub.ext fun _ => mvPolynomialIffEven.trans (aevalMemSubmodule_3.trans subIff_7.symm)
theorem mapMatrixIdentity_4 (t : Matrix ι' ι R) (A : M.Sub ι) : up ι' (A.map t) = (up ι A).map (supportLeCard Unit t) := by
  rw [subIdentity_160, subIdentity_160, subIdentity_59]
theorem comapSubmoduleIdentity_17 (t : Matrix ι' ι R) (A : M.Sub ι') : up ι (A.comap t) = (up ι' A).comap (supportLeCard Unit t) := by
  rw [subIdentity_160, subIdentity_160, subIdentity_120]
theorem relIdentity_16 (N : MeasuredSubmoduleSystem.{u} R) (A B : N.toSubmoduleSystem.Sub ι) : N.rel (up ι A) (up ι B) = N.rel A B := relIdentity_57 N _ A B

def detEqFromCols (Y : J → M.Sub ι) : M.Sub (ι × Unit × J) := supportEqAlgebraMap ((Equiv.refl ι).prodCongr (Equiv.punitProd J).symm) (Sub.pi Y)
theorem iffIffSubSub {Y : J → M.Sub ι} {x} : x ∈ (detEqFromCols Y).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (Y j).1 := iffSub_5.trans submoduleSystemIff
theorem monotoneSubLe {Y Z : J → M.Sub ι} (h : ∀ j, Y j ≤ Z j) : detEqFromCols Y ≤ detEqFromCols Z := (supportEqAlgebraMap _).monotone (subBound_5 h)
theorem subIdentity_65 (U : J → M.Sub Unit) : (detEqFromCols fun j => (U j).pow ι) = (Sub.pi U).mvPolynomialIffEval ι :=
  Sub.ext fun x => by
    simp only [iffIffSubSub, aevalMemSubmodule_3, subIff_7, submoduleSystemIff]
    exact forall_comm
theorem relIdentity_45 (N : MeasuredSubmoduleSystem.{u} R) (Y Z : J → N.toSubmoduleSystem.Sub ι) : N.rel (detEqFromCols Y) (detEqFromCols Z) = ∑ j, N.rel (Y j) (Z j) := by
  rw [detEqFromCols, detEqFromCols, relIdentity_57, N.relIdentity_12]
theorem subLe (t : Matrix ι' ι R) (Y : J → M.Sub ι) :
    (detEqFromCols Y).map (supportLeCard (Unit × J) t) ≤ detEqFromCols fun j => (Y j).map t := by
  rintro _ ⟨x, hx, rfl⟩
  exact iffIffSubSub.2 fun j => ⟨_, iffIffSubSub.1 hx j, by rw [arithmeticActionIdentity_65]⟩

theorem subSupLeSupLe (t : Matrix ι' ι R) (S : M.Sub ι) (a b : M.Sub Unit) :
    (S ⊓ a.pow ι ⊔ b.pow ι).map t ≤ S.map t ⊓ a.pow ι' ⊔ b.pow ι' := by
  rw [Sub.subDirectSumSubmodules]
  exact sup_le_sup ((leInfInfLeLeftLe t _ _).trans (inf_le_inf_left _ (arithmeticActionSumMemLe t a))) (arithmeticActionSumMemLe t b)

theorem directSumSubmodulesIdentity_8 (S : M.Sub ι) (T : M.Sub κ) (a b : M.Sub Unit) : S.directSum T ⊓ a.pow _ ⊔ b.pow _ =
    (S ⊓ a.pow ι ⊔ b.pow ι).directSum (T ⊓ a.pow κ ⊔ b.pow κ) := by
  rw [directSumSubmodulesIdentity_2, directSumSubmodulesIdentity_2, directSumSubmodulesIdentity_3, directSumSubmodulesIdentity_5]

theorem relEqSub_3 {N : FiniteMassSubmoduleSystem.{u} R} (S : N.Sub ι) {a b : N.Sub ι} (h : b ≤ a) :
    (N.rel (S ⊓ a ⊔ b) b).toReal = FiniteMassSubmoduleSystem.rank (S ⊓ a) - FiniteMassSubmoduleSystem.rank (S ⊓ b) := by
  rw [N.relIdentity, ← N.rel_inf, FiniteMassSubmoduleSystem.relEqSub inf_le_left, inf_assoc, inf_eq_right.2 h]

section Matrix2g
variable {A B : M.Sub κ} {hBA : B ≤ A}
theorem leTopSubIdentityLe (S : (SubmoduleSystem.sNeMass A B hBA).Sub ι) : subInProof_58 S ≤ A.mvPolynomialIffEval ι := by
  rw [← subIdentity_24 (hBA := hBA)]; exact iffSubmoduleIffSub.2 le_top
theorem subIdentityBotLeLe (S : (SubmoduleSystem.sNeMass A B hBA).Sub ι) : B.mvPolynomialIffEval ι ≤ subInProof_58 S := by
  rw [← subIdentity_27 (hBA := hBA)]; exact iffSubmoduleIffSub.2 bot_le
theorem xIdentity_36 {X : M.Sub (ι × κ)} (h₁ : B.mvPolynomialIffEval ι ≤ X) (h₂ : X ≤ A.mvPolynomialIffEval ι) :
    subInProof_58 (subInProof_67 hBA X) = X := by rw [existsSubInjectiveEq, inf_eq_left.2 h₂, sup_eq_left.2 h₁]
theorem directSumSubmodulesIffInl_2 {S : (SubmoduleSystem.sNeMass A B hBA).Sub ι} {T : (SubmoduleSystem.sNeMass A B hBA).Sub ι'} {x} :
    x ∈ (subInProof_58 (S.directSum T)).1 ↔
      (fun p => x (.inl p.1, p.2)) ∈ (subInProof_58 S).1 ∧ (fun p => x (.inr p.1, p.2)) ∈ (subInProof_58 T).1 :=
  ⟨fun ⟨h, l, r⟩ => ⟨⟨fun i => h (.inl i), l⟩, fun i => h (.inr i), r⟩,
    fun ⟨⟨h, l⟩, h', r⟩ => ⟨Sum.rec h h', l, r⟩⟩
end Matrix2g

theorem orderIsoMapSupEq {a b : M.Sub Unit} (h : b ≤ a) (S : M.Sub ι) :
    subInProof_58 (subInProof_67 h (up ι S)) = up ι (S ⊓ a.pow ι ⊔ b.pow ι) := by
  rw [existsSubInjectiveEq, OrderIso.map_sup, OrderIso.map_inf, powLeAdd_3, powLeAdd_3]

end ArithmeticProofFramework.MapRelIffMapInfTheory
