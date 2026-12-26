import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.AffineSpace.PuncturedLine
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Sites.GmPicard
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Sites.RootsOfUnity
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Sites.Kummer
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Colimit.Finiteness
import Mathlib.Algebra.Category.ModuleCat.Limits
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Sites.CohomologyFilteredColimit

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraCyclic
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
namespace AstraKummer
noncomputable section

variable (k : Type) [Field k] (r : ℕ)
set_option maxHeartbeats 800000 in
abbrev V := Spec (.of (MvPolynomial (Fin r) k))
set_option maxHeartbeats 800000 in
def e : Γ(V k r, ⊤) ≃+* MvPolynomial (Fin r) k :=
  (Scheme.ΓSpecIso (.of (MvPolynomial (Fin r) k))).commRingCatIsoToRingEquiv
set_option maxHeartbeats 800000 in
lemma pic : Subsingleton (V k r).CohomologicalPicardGroup := by
  have : IsDomain Γ(V k r, ⊤) := (e k r).injective.isDomain _ 
  have : UniqueFactorizationMonoid Γ(V k r, ⊤) := (e k r).symm.toMulEquiv.uniqueFactorizationMonoid inferInstance
  have := Scheme.Pic.subsingleton_of_isAffine (V k r)
  exact (Pic.toCohomologicalPicardGroup _).symm.subsingleton

variable [IsAlgClosed k]
set_option maxHeartbeats 800000 in
lemma power (n : ℕ) (hn : 0 < n) (u : Γ(V k r, ⊤)ˣ) : ∃ v, v ^ n = u := by
  obtain ⟨c,hc,h⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp (u.isUnit.map (e k r))
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq c hn
  have h0 : d ≠ 0 := by
    intro hz
    exact hc.ne_zero (by rw [← hd, hz, zero_pow hn.ne'])
  let v : Γ(V k r, ⊤)ˣ := (h0.isUnit.map ((e k r).symm.toRingHom.comp MvPolynomial.C)).unit
  refine ⟨v, Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val]
  change (e k r).symm (MvPolynomial.C d) ^ n = _
  apply (e k r).injective
  rw [map_pow, RingEquiv.apply_symm_apply, ← map_pow, hd, h]

set_option maxHeartbeats 800000 in
theorem cyclic (n : ℕ) (hn : (n : k) ≠ 0) :
    Subsingleton (Sheaf.H ((V k r).constantZMod n) 1) := by
  let f : V k r ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom MvPolynomial.C)
  have : NeZero (n : k) := ⟨hn⟩
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  obtain ⟨-, -, ζ, hζ, -⟩ := IsSepClosed.exists_isPrimitiveRoot.{0,0} k n
  let z := (V k r).constantZModIsoRootsOfUnitySheaf n f hζ
  have hu : IsUnit (n : Γ(V k r, ⊤)) := by
    simpa using hn.isUnit.map ((e k r).symm.toRingHom.comp MvPolynomial.C)
  obtain ⟨eqv⟩ := Scheme.nonempty_addEquiv_sheafH_rootsOfUnitySheaf_one (V k r) n hu
    (power k r n (Nat.pos_of_ne_zero (NeZero.ne n)))
  have := pic k r
  have := eqv.toEquiv.subsingleton
  exact @Equiv.subsingleton _ _ ((Sheaf.functorH _ 1).mapIso z).addCommGroupIsoToAddEquiv.toEquiv this

end
end AstraKummer

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFinite
section
section
universe u v w

open CategoryTheory Limits
namespace AddCommGrpCat



theorem astra_iso_biproduct_zmod (A : AddCommGrpCat.{v}) [Finite A] (n : ℕ)
    (hA : ∀ a : A, n • a = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (m : ι → ℕ), (∀ i, m i ∣ n) ∧
      Nonempty (A ≅ ⨁ fun i ↦ AddCommGrpCat.of (ULift.{v} (ZMod (m i)))) := by
  classical
  obtain ⟨ι, _, p, -, e, ⟨φ⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite A
  refine ⟨ι, inferInstance, fun i ↦ p i ^ e i, fun i ↦ ?_, ⟨?_⟩⟩
  · have h := congrArg (fun x ↦ φ x i) (hA (φ.symm (DirectSum.of _ i 1)))
    simp only [map_nsmul, AddEquiv.apply_symm_apply, map_zero, DirectSum.zero_apply] at h
    rw [DirectSum.smul_apply, DirectSum.of_eq_same, nsmul_eq_mul, mul_one] at h
    exact (ZMod.natCast_eq_zero_iff _ _).1 h
  · refine (φ.trans ((DirectSum.linearEquivFunOnFintype ℤ ι _).toAddEquiv.trans
      (AddEquiv.piCongrRight fun i ↦ AddEquiv.ulift.symm))).toAddCommGrpIso ≪≫
      (biproductIsoPi _).symm

end AddCommGrpCat


lemma CategoryTheory.Functor.astra_subsingleton_obj_biproduct {C : Type*} [Category* C]
    [Preadditive C] (F : C ⥤ AddCommGrpCat.{u}) [F.Additive] {ι : Type} [Finite ι] (B : ι → C)
    [HasBiproduct B] (h : ∀ i, Subsingleton (F.obj (B i))) : Subsingleton (F.obj (⨁ B)) :=
  have : ∀ i, Subsingleton ((F.obj ∘ B) i) := h
  have : Subsingleton (∀ i, (F.obj ∘ B) i) := inferInstance
  ((F.mapBiproduct B ≪≫
    AddCommGrpCat.biproductIsoPi _).addCommGroupIsoToAddEquiv).toEquiv.subsingleton


theorem CategoryTheory.Functor.astra_subsingleton_obj_of_zmod
    (F : AddCommGrpCat.{u + 1} ⥤ AddCommGrpCat.{u + 1}) [F.Additive]
    (n : ℕ) (h : ∀ m, m ∣ n → Subsingleton (F.obj (.of (ULift.{u + 1} (ZMod m)))))
    (A : AddCommGrpCat.{u + 1}) [Finite A] (hA : ∀ a : A, n • a = 0) :
    Subsingleton (F.obj A) := by
  obtain ⟨ι, _, m, hm, ⟨e⟩⟩ := AddCommGrpCat.astra_iso_biproduct_zmod A n hA
  have := F.astra_subsingleton_obj_biproduct _ fun i ↦ h (m i) (hm i)
  exact (F.mapIso e).addCommGroupIsoToAddEquiv.toEquiv.subsingleton
open AlgebraicGeometry
namespace AstraKummer
theorem finiteH1 (k : Type) [Field k] [IsAlgClosed k] (r : ℕ)
    (A : AddCommGrpCat.{1}) [Finite A] {n : ℕ}
    (hn : (n : k) ≠ 0) (hA : ∀ a : A, n • a = 0) :
    Subsingleton (Sheaf.H ((constantSheaf (V k r).smallEtaleTopology AddCommGrpCat.{1}).obj A) 1) :=
  (constantSheaf _ AddCommGrpCat.{1} ⋙ Sheaf.functorH _ 1).astra_subsingleton_obj_of_zmod n
    (fun m hm ↦ by
      apply cyclic k r m
      obtain ⟨c, rfl⟩ := hm
      intro h
      exact hn (by simp [h])) A hA

end AstraKummer

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraAll
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace AstraKummer

set_option maxHeartbeats 1400000 in
theorem allH1 (k : Type) [Field k] [IsAlgClosed k] (r : ℕ)
    (Λ : Type 1) [CommRing Λ] [Finite Λ] (M : ModuleCat.{1} Λ) {n : ℕ}
    (hn : (n : k) ≠ 0) (hΛ : (n : Λ) = 0) :
    Subsingleton (Sheaf.H ((constantSheaf (V k r).smallEtaleTopology AddCommGrpCat.{1}).obj
      ((forget₂ (ModuleCat.{1} Λ) AddCommGrpCat.{1}).obj M)) 1) := by
  classical
  let G := forget₂ (ModuleCat.{1} Λ) AddCommGrpCat.{1}
  let C := constantSheaf (V k r).smallEtaleTopology AddCommGrpCat.{1}
  have : PreservesColimitsOfSize.{1,1} C :=
    (constantSheafAdj _ AddCommGrpCat.{1} terminalIsTerminal).leftAdjoint_preservesColimits
  have : Nonempty {N : Submodule Λ M // N.FG} := ⟨⟨⊥, Submodule.fg_bot⟩⟩
  have hc := isColimitOfPreserves (G ⋙ C)
    (ModuleCat.directLimitIsColimit (fun N : {N : Submodule Λ M // N.FG} ↦ N.1)
      (Module.fgSystem Λ M))
  refine @Equiv.subsingleton _ _ (((G ⋙ C ⋙ Sheaf.functorH _ 1).mapIso
    (Module.fgSystem.equiv Λ M).toModuleIso.symm).addCommGroupIsoToAddEquiv.toEquiv) ?_
  refine ⟨fun x y => sub_eq_zero.mp ?_⟩
  obtain ⟨N,z,hz⟩ := ((V k r).H_map_isColimit_of_isFiltered hc 1).1 (x-y)
  have : Module.Finite Λ N.1 := Module.Finite.iff_fg.2 N.2
  have : Finite N.1 := Module.finite_of_finite Λ
  have : Finite (AddCommGrpCat.of N.1) := this
  have h := finiteH1 k r (AddCommGrpCat.of N.1) hn (fun a => by
    revert a
    change ∀ a : N.1, n • a = 0
    intro a
    rw [← Nat.cast_smul_eq_nsmul Λ, hΛ, zero_smul])
  exact hz.symm.trans ((congrArg _ (h.elim z 0)).trans (map_zero _))

end AstraKummer

end
end
