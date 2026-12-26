/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Diagonal.DiagonalEvaluationUnit
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Kummer.KummerStrictAdjunctData
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SixFunctors.PureKernelTriangleComparison

/-! # Lifting an underlying finite-torsion isomorphism to p-adic scalars -/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
universe u
open CategoryTheory CategoryTheory.Limits Opposite
namespace AlgebraicGeometry.ProEtale

private theorem padic_additive_map_linear (ℓ n : ℕ) [Fact ℓ.Prime]
    {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module (ULift.{u + 1} ℤ_[ℓ]) M] [Module (ULift.{u + 1} ℤ_[ℓ]) N]
    (f : M →+ N) (hM : ∀ x : M, ℓ ^ (n + 1) • x = 0)
    (hN : ∀ y : N, ℓ ^ (n + 1) • y = 0)
    (a : ULift.{u + 1} ℤ_[ℓ]) (x : M) : f (a • x) = a • f x := by
  let z := a.down.appr (n + 1)
  have hd : (ℓ : ℤ_[ℓ]) ^ (n + 1) ∣ a.down - (z : ℤ_[ℓ]) :=
    Ideal.mem_span_singleton.mp (PadicInt.appr_spec (n + 1) a.down)
  obtain ⟨c, hc⟩ := hd
  have ha : a = (z : ULift.{u + 1} ℤ_[ℓ]) +
      (ℓ ^ (n + 1) : ℕ) • (ULift.up c : ULift.{u + 1} ℤ_[ℓ]) := by
    apply ULift.ext
    change a.down = (z : ℤ_[ℓ]) + (ℓ ^ (n + 1) : ℕ) • c
    rw [nsmul_eq_mul, Nat.cast_pow]
    exact (sub_eq_iff_eq_add.mp hc).trans (add_comm _ _)
  rw [ha, add_smul, add_smul, smul_assoc, smul_assoc, hM, hN, add_zero, add_zero,
    Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, f.map_nsmul]

private def lift_padic_hom (ℓ n : ℕ) [Fact ℓ.Prime] (W : Scheme.{u})
    (M N : DiagonalMod ℓ W)
    (f : (diagonalForget ℓ W).obj M ⟶ (diagonalForget ℓ W).obj N)
    (hM : ∀ (X : W.ProEtᵒᵖ) (x : M.obj.obj X), ℓ ^ (n + 1) • x = 0)
    (hN : ∀ (X : W.ProEtᵒᵖ) (x : N.obj.obj X), ℓ ^ (n + 1) • x = 0) : M ⟶ N :=
  ⟨{ app := fun X ↦ ModuleCat.ofHom
        { toFun := f.hom.app X
          map_add' := (f.hom.app X).hom.map_add
          map_smul' := padic_additive_map_linear ℓ n
            (M := M.obj.obj X) (N := N.obj.obj X) (f.hom.app X).hom (hM X) (hN X) }
     naturality := by
       intro X Y g
       ext x
       exact ConcreteCategory.congr_hom (f.hom.naturality g) x }⟩

/-- An additive isomorphism to a residue-module sheaf uniquely lifts to a p-adic
linear isomorphism. There are no derived categories or Kummer classes in this fact. -/
theorem diagonal_finite_underlying_iso_lift (ℓ n : ℕ) [Fact ℓ.Prime] (W : Scheme.{u})
    (N : DiagonalMod ℓ W)
    (Q : Sheaf (Scheme.ProEt.topology W) (ModuleCat.{u + 1} (diagonalResidue.{u} ℓ n)))
    (e : (diagonalForget ℓ W).obj N ≅
      (cartierForget (diagonalResidue.{u} ℓ n) W).obj Q) :
    ∃ t : N ≅ (diagonalFiniteToPadic ℓ n W).obj Q,
      (diagonalForget ℓ W).map t.hom ≫ (diagonalFiniteForgetIso ℓ n W).inv.app Q =
        e.hom ∧ HEq ((diagonalForget ℓ W).map t.hom) e.hom := by
  let Q' := (diagonalFiniteToPadic ℓ n W).obj Q
  let e' := e ≪≫ (diagonalFiniteForgetIso ℓ n W).app Q
  have hQ : ∀ (X : W.ProEtᵒᵖ) (x : Q'.obj.obj X), ℓ ^ (n + 1) • x = 0 := by
    intro X x
    have h (y : Q.obj.obj X) : ℓ ^ (n + 1) • y = 0 := by
      rw [← Nat.cast_smul_eq_nsmul (diagonalResidue.{u} ℓ n),
        cartierResidue_cast ℓ (n + 1), zero_smul]
    exact h x
  have hN : ∀ (X : W.ProEtᵒᵖ) (x : N.obj.obj X), ℓ ^ (n + 1) • x = 0 := by
    intro X x
    have hf : IsIso (e'.hom.hom.app X) := by
      change IsIso (((sheafToPresheaf (Scheme.ProEt.topology W) AddCommGrpCat).mapIso e').hom.app X)
      infer_instance
    apply (AddCommGrpCat.mono_iff_injective (e'.hom.hom.app X)).1 inferInstance
    change (e'.hom.hom.app X) (ℓ ^ (n + 1) • x) = (e'.hom.hom.app X) 0
    exact ((e'.hom.hom.app X).hom.map_nsmul _ x).trans
      ((hQ X _).trans (e'.hom.hom.app X).hom.map_zero.symm)
  let f := lift_padic_hom ℓ n W N Q' e'.hom hN hQ
  let g := lift_padic_hom ℓ n W Q' N e'.inv hQ hN
  have hfg : f ≫ g = 𝟙 N := by
    ext X x
    exact congrArg (fun z : (diagonalForget ℓ W).obj N ⟶ (diagonalForget ℓ W).obj N ↦
      (z.hom.app X).hom x) e'.hom_inv_id
  have hgf : g ≫ f = 𝟙 Q' := by
    ext X x
    exact congrArg (fun z : (diagonalForget ℓ W).obj Q' ⟶ (diagonalForget ℓ W).obj Q' ↦
      (z.hom.app X).hom x) e'.inv_hom_id
  refine ⟨⟨f, g, hfg, hgf⟩, ?_, ?_⟩
  · change e'.hom ≫ (diagonalFiniteForgetIso ℓ n W).inv.app Q = e.hom
    simp only [e', Iso.trans_hom, Iso.app_hom, Category.assoc,
      Iso.hom_inv_id_app, Category.comp_id]
  · change HEq (e.hom ≫ (diagonalFiniteForgetIso ℓ n W).hom.app Q) e.hom
    unfold diagonalFiniteForgetIso
    change HEq (e.hom ≫ 𝟙 _) e.hom
    exact heq_of_eq (Category.comp_id e.hom)

attribute [local irreducible] CategoryTheory.Abelian.Ext DerivedCategory.singleFunctors
  DerivedCategory.singleFunctorIsoCompQ HasDerivedCategory.standard
  comparisonUpperStar cartierUnitsComparison cartierRootsComparison cartierRootsIso
  cartierProKummerUnit cartierProRootMap diagonalFiniteToPadic diagonalForget
  diagonalScalarExtension diagonalScalarAdjunction

/-- The finite scalar lift supplies the full root-normalized coefficient-lifting property. -/
theorem kummer_finite_kernel_lift (ℓ : ℕ) [Fact ℓ.Prime] (W : Scheme.{u})
    (hW : IsUnit (ℓ : Γ(W, ⊤)))
    : FiniteKernelLift (diagonalForget ℓ W)
      (Scheme.proEtaleRootsOfUnityTower W ℓ (Fact.out : ℓ.Prime))
      (fun n ↦ Sheaf (Scheme.ProEt.topology W)
        (ModuleCat.{u + 1} (diagonalResidue.{u} ℓ n)))
      (fun n ↦ diagonalFiniteToPadic ℓ n W)
      (fun n ↦ cartierForget (diagonalResidue.{u} ℓ n) W)
      (fun n ↦ geoCartierLine (diagonalResidue.{u} ℓ n) (ℓ ^ (n + 1))
        (cartierResidue_cast ℓ (n + 1)) W)
      (fun n ↦ diagonalFiniteForgetIso ℓ n W)
      (fun n ↦ cartierProRootMap (diagonalResidue.{u} ℓ n) (ℓ ^ (n + 1))
        (cartierResidue_cast ℓ (n + 1)) W (pow_pos (Fact.out : ℓ.Prime).pos _)
        (by simpa using hW.pow (n + 1)))
      (kummerRootNormalization ℓ W hW) := by
  classical
  unfold FiniteKernelLift
  intro r hr H roots a he
  have hlift (n : ℕ) := diagonal_finite_underlying_iso_lift ℓ n W (H.obj (op n))
    (geoCartierLine (diagonalResidue.{u} ℓ n) (ℓ ^ (n + 1))
      (cartierResidue_cast ℓ (n + 1)) W) (a n)
  choose t ht hheq using hlift
  refine ⟨t, ?_, ht⟩
  intro n
  unfold kummerRootNormalization
  have hroot := congrArg (fun f ↦ roots.hom.app (op n) ≫ f) (hr n)
  have hc := hroot.symm.trans (he n)
  exact (hheq n).trans (heq_of_eq hc.symm)

end AlgebraicGeometry.ProEtale
