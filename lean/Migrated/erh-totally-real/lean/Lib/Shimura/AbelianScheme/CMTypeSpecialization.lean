import Lib.General.Algebra.MultivariatePolynomials
import Lib.Shimura.AbelianScheme.CMModuliDescent
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Specializing a family while preserving the entire marked tangent type

The eigenframe and its inverse require finitely many coefficients. Adjoining
both to a finite-type algebra over the field of algebraic numbers, then taking
a closed point, preserves the same ordered character on each basis vector.
-/

noncomputable section
namespace ERH.CMReduction

open Matrix Algebra

/-- A simultaneous change of basis to a given representation over an
algebraically closed field survives specialization of a finite-type family.
For a CM tangent action the target matrices are the diagonals of its specified
embeddings. The point and the new eigenbasis are constructed together. -/
theorem exists_specialization_preserving_type {F C R J O : Type}
    [Field F] [IsAlgClosed F] [Field C] [Algebra F C] [CommRing R] [Algebra F R]
    [FiniteType F R] [Fintype J] [DecidableEq J] (f : R →ₐ[F] C)
    (M : O → Matrix J J R) (D : O → Matrix J J F) (U : Matrix J J C) (unit : IsUnit U)
    (compatible : ∀ a, (M a).map f * U = U * (D a).map (algebraMap F C)) :
    ∃ (s : R →ₐ[F] F) (V : Matrix J J F), IsUnit V ∧
      ∀ a, (M a).map s * V = V * D a := by
  classical
  let _ : Algebra R C := f.toRingHom.toAlgebra
  have : IsScalarTower F R C := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun t ↦ (f.commutes t).symm)
  let entries (X : Matrix J J C) (ij : J × J) := X ij.1 ij.2
  let A := Algebra.adjoin R (Set.range (entries U) ∪ Set.range (entries U⁻¹))
  have hfinite : (Set.range (entries U) ∪ Set.range (entries U⁻¹)).Finite :=
    (Set.finite_range _).union (Set.finite_range _)
  have fg : A.FG := ⟨hfinite.toFinset,by rw [Set.Finite.coe_toFinset]⟩
  have : FiniteType F A := (inferInstance : FiniteType F R).trans ((Subalgebra.fg_iff_finiteType A).mp fg)
  let X : Matrix J J A := of fun i j ↦ ⟨U i j,Algebra.subset_adjoin (Or.inl (Set.mem_range_self (i,j)))⟩
  let Y : Matrix J J A := of fun i j ↦ ⟨U⁻¹ i j,Algebra.subset_adjoin (Or.inr (Set.mem_range_self (i,j)))⟩
  let inc := A.val.toRingHom
  have faithful : Function.Injective (inc.mapMatrix : Matrix J J A →+* Matrix J J C) := fun B D h ↦
    Matrix.ext fun i j ↦ Subtype.ext (congrFun (congrFun h i) j)
  have xU : inc.mapMatrix X = U := rfl
  have yU : inc.mapMatrix Y = U⁻¹ := rfl
  have ux : IsUnit X := by
    refine ⟨⟨X,Y,faithful ?_,faithful ?_⟩,rfl⟩
    · rw [map_mul,xU,yU,map_one,U.mul_nonsing_inv (U.isUnit_iff_isUnit_det.mp unit)]
    · rw [map_mul,xU,yU,map_one,U.nonsing_inv_mul (U.isUnit_iff_isUnit_det.mp unit)]
  have preserve (a) : (algebraMap R A).mapMatrix (M a) * X = X * (algebraMap F A).mapMatrix (D a) := by
    apply faithful
    rw [map_mul,map_mul,xU]
    exact compatible a
  obtain ⟨t,_⟩ := New.nullstellensatz_exists_le_ker (k := F) (A := A) (J := ⊥) bot_ne_top
  let s := t.comp (IsScalarTower.toAlgHom F R A)
  let h (a) := congrArg t.toRingHom.mapMatrix (preserve a)
  refine ⟨s,t.toRingHom.mapMatrix X,ux.map _,fun a ↦ ?_⟩
  have diag : t.toRingHom.mapMatrix ((algebraMap F A).mapMatrix (D a)) = D a :=
    Matrix.ext fun i j ↦ t.commutes ((D a) i j)
  have src : t.toRingHom.mapMatrix ((algebraMap R A).mapMatrix (M a)) = (M a).map s := by
    ext i j
    rfl
  simpa only [map_mul,diag,src] using h a

/-- A complex point of an affine scheme of finite type over the rationals
has a number-field specialization which keeps *every* algebraic value of
its regular functions. In a CM family this simultaneously keeps the traces
of all endomorphisms on the tangent space. -/
theorem exists_specialization_fixing_algebraic_values {R : Type} [CommRing R] [Algebra ℚ R]
    [FiniteType ℚ R] (f : R →ₐ[ℚ] ℂ) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ K) (s : R →+* K),
      ∀ x, IsAlgebraic ℚ (f x) → (s x : ℂ) = f x := by
  classical
  let F := algebraicClosure ℚ ℂ
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨t,ht⟩ := FiniteType.out (R := ℚ) (A := R)
  let B := Algebra.adjoin F (f '' (t : Set R))
  have gen : B.FG := ⟨(t.image f), by simp [B]⟩
  have : FiniteType F B := (Subalgebra.fg_iff_finiteType B).mp gen
  have memB (x : R) : f x ∈ B := by
    have hx : x ∈ Algebra.adjoin ℚ (t : Set R) := ht ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem y hy => exact Algebra.subset_adjoin ⟨y,hy,rfl⟩
    | algebraMap q => rw [f.commutes, IsScalarTower.algebraMap_apply ℚ F ℂ]; exact B.algebraMap_mem _
    | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mul _ _ _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  let fB : R →+* B := f.toRingHom.codRestrict B memB
  obtain ⟨p,_⟩ := New.nullstellensatz_exists_le_ker (k := F) (A := B) (J := ⊥) bot_ne_top
  let g := ((algebraMap F ℂ).comp p.toRingHom).comp fB
  have fixed (x : R) (hx : IsAlgebraic ℚ (f x)) : g x = f x := by
    let c : F := ⟨f x, mem_algebraicClosure_iff.mpr hx⟩
    have eqn : fB x = algebraMap F B c := Subtype.ext rfl
    change (p (fB x) : ℂ) = _
    rw [eqn, p.commutes]
    rfl
  let k : IntermediateField ℚ ℂ := ⊥
  have alg (x : R) : IsAlgebraic k (g x) :=
    (mem_algebraicClosure_iff.mp (p (fB x)).2).isIntegral.tower_top.isAlgebraic
  obtain ⟨K,_,s,fin,_,fac⟩ := exists_numberField_factor k (algebraMap ℚ k)
    (algebraMap ℚ R) (RingHom.finiteType_algebraMap.mpr inferInstance) g
    (fun q ↦ RingHom.congr_fun (Subsingleton.elim (g.comp (algebraMap ℚ R)) ((algebraMap k ℂ).comp (algebraMap ℚ k))) q) alg
  exact ⟨K,fin,s,fun x hx ↦ (RingHom.congr_fun fac x).trans (fixed x hx)⟩

end ERH.CMReduction
