import Mathlib
import Conjectures.CenterManuscripts.FieldMordellWeil
import Conjectures.CenterManuscripts.FieldSelmerFinite
import Conjectures.CenterManuscripts.FieldKummerFibres
import Conjectures.CenterManuscripts.MordellWeilIndex

theorem Conjectures.CenterManuscripts.FieldSelmerCardinality : (
by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic], ∀ m : ℕ, 2 ≤ m → let L := AlgebraicClosure K; let G := L ≃ₐ[K] L; let B := (E.toAffine.baseChange L).Point; let act := fun σ : G => WeierstrassCurve.Affine.Point.map (W' := E.toAffine) σ.toAlgHom; let lc := fun (z : G → B) (V : Type) [Field V] [Algebra K V] => ∀ ι : L →ₐ[K] AlgebraicClosure V, ∃ P : (E.toAffine.baseChange (AlgebraicClosure V)).Point, ∀ (τ : AlgebraicClosure V ≃ₐ[V] AlgebraicClosure V) (σ : G), (∀ x, τ (ι x) = ι (σ x)) → WeierstrassCurve.Affine.Point.map (W' := E.toAffine) ι (z σ) = WeierstrassCurve.Affine.Point.map (W' := E.toAffine) τ.toAlgHom P - P; let Z := fun z : G → B => IsLocallyConstant z ∧ (∀ σ τ, z (σ * τ) = z σ + act σ (z τ)) ∧ (∀ v : NumberField.InfinitePlace K, lc z v.Completion) ∧ ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K), lc z (v.adicCompletion K); let C := {z : G → B // Z z ∧ ∀ σ, m • z σ = 0}; let S := Quot (fun z w : C => ∃ T : B, m • T = 0 ∧ ∀ σ, z.val σ - w.val σ = act σ T - T); let D := {z : G → B // Z z ∧ ∃ P : B, ∀ σ, m • z σ = act σ P - P}; let X := Quot (fun z w : D => ∃ T : B, ∀ σ, z.val σ - w.val σ = act σ T - T); Finite S ∧ Finite X ∧ Nat.card S = m ^ Module.finrank ℤ E.toAffine.Point * Nat.card {P : E.toAffine.Point // m • P = 0} * Nat.card X
) := by
  classical
  intro K _ _ E _ m hm L G B act lc Z C S D X
  let A := E.toAffine.Point
  let M := nsmulAddMonoidHom (α := A) m
  let H := M.range
  haveI : Module.Finite ℤ A := Conjectures.CenterManuscripts.FieldMordellWeil K E
  haveI : Finite S := Conjectures.CenterManuscripts.FieldSelmerFinite K E m hm
  obtain ⟨f,_,hf⟩ := Conjectures.CenterManuscripts.FieldKummerFibres K E m hm
  let e : ∀ x : X, {s : S // f s = x} ≃ (A ⧸ H) := fun x => Classical.choice (hf x)
  have surj : Function.Surjective f := fun x => ⟨((e x).symm 0).val, ((e x).symm 0).property⟩
  haveI : Finite X := Finite.of_surjective f surj
  refine ⟨inferInstance,inferInstance,?_⟩
  let equiv : S ≃ (A ⧸ H) × X := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight e).trans
      ((Equiv.sigmaEquivProd X (A ⧸ H)).trans (Equiv.prodComm _ _)))
  rw [Nat.card_congr equiv,Nat.card_prod]
  have hc : Nat.card (A ⧸ H) = m ^ Module.finrank ℤ A * Nat.card M.ker :=
    (Conjectures.CenterManuscripts.MordellWeilIndex A m (by omega)).2
  rw [hc]
  rfl

