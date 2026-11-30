import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Basic.Complex.Basic

/-!
# Descent from the normalized integral Fourier lattice

Dasgupta–Kakde §7.2.8 defines the integral lattice inside the complex
space by integrality of all normalized coefficients (the components'
constants included), then defines forms with coefficients in an abelian
group by tensoring that lattice. For this definition, coefficientwise
descent along a subgroup inclusion follows from Smith normal form over
the integers. The argument works for infinitely many Fourier indices
and over coefficient groups with torsion.

Given a finite presentation of a tensor, take the integer lattice of
rows of its coefficient matrix. The coordinates of those rows on a
Smith basis are themselves integral expansions in the given complex
space: a nonzero integer times each one is an integer combination of
the original expansions. Rewriting the tensor on those coordinates
replaces its coefficient scalars by integer combinations of the actual
Fourier coefficients. This proves descent without assuming a splitting,
a Sturm bound, or any change-of-coefficients principle.
-/

noncomputable section
open scoped Classical TensorProduct
open Module TensorProduct

namespace New.BrumerStark

variable {J : Type*} (V : Submodule ℂ (J → ℂ))

/-- The lattice of all integral normalized expansions in the complex
coefficient image of the space of forms. -/
def integralFourierLattice : Submodule ℤ (J → ℤ) :=
  (V.restrictScalars ℤ).comap (LinearMap.pi fun j ↦
    (Algebra.linearMap ℤ ℂ).comp (LinearMap.proj j))

/-- Read one normalized Fourier coefficient after tensoring the integral
forms with an arbitrary abelian coefficient group. -/
def tensorFourierCoeff (A : Type*) [AddCommGroup A] (j : J) :
    integralFourierLattice V ⊗[ℤ] A →ₗ[ℤ] A :=
  (TensorProduct.lid ℤ A).toLinearMap.comp
    (((LinearMap.proj j).comp (integralFourierLattice V).subtype).rTensor A)

@[simp] theorem tensorFourierCoeff_tmul {A : Type*} [AddCommGroup A] (j : J)
    (f : integralFourierLattice V) (a : A) :
    tensorFourierCoeff V A j (f ⊗ₜ[ℤ] a) = f.val j • a := rfl

private theorem linear_combination_mem {k : ℕ} (f : Fin k → integralFourierLattice V)
    (l : (Fin k → ℤ) →ₗ[ℤ] ℤ) :
    (fun j ↦ (l (fun i ↦ (f i).val j) : ℂ)) ∈ V := by
  let B := Pi.basisFun ℤ (Fin k)
  have h (j : J) : l (fun i ↦ (f i).val j) = ∑ i, l (B i) * (f i).val j := by
    conv_lhs => rw [← B.sum_repr (fun i ↦ (f i).val j)]
    simp only [map_sum, map_smul, B, Pi.basisFun_repr, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  have hv := V.sum_mem (t := Finset.univ) fun i _ ↦
    V.smul_mem (l (B i) : ℂ) (show (fun j ↦ ((f i).val j : ℂ)) ∈ V from (f i).property)
  convert hv using 1
  funext j
  simp [h, Finset.sum_apply, Pi.smul_apply]

private theorem split_integral_rows {k : ℕ} (f : Fin k → integralFourierLattice V) :
    ∃ (r : ℕ) (g : Fin r → integralFourierLattice V) (v : Fin r → Fin k → ℤ),
      (∀ i, f i = ∑ a, v a i • g a) ∧
      ∀ a, v a ∈ Submodule.span ℤ (Set.range fun j i ↦ (f i).val j) := by
  let row (j : J) (i : Fin k) := (f i).val j
  let H := Submodule.span ℤ (Set.range row)
  let ρ (j : J) : H := ⟨row j, Submodule.subset_span (Set.mem_range_self _)⟩
  obtain ⟨r,b⟩ := H.smithNormalForm (Pi.basisFun ℤ (Fin k))
  let g (a : Fin r) (j : J) := b.bN.repr (ρ j) a
  have hV (a : Fin r) : g a ∈ integralFourierLattice V := by
    have ha : b.a a ≠ 0 := by
      intro h
      have hz := b.snf a
      rw [h, zero_smul] at hz
      exact b.bN.ne_zero a (Subtype.ext hz)
    have hv := linear_combination_mem V f (b.bM.coord (b.f a))
    have he (j : J) : b.bM.coord (b.f a) (row j) = b.a a * g a j := by
      have h := b.repr_apply_embedding_eq_repr_smul (ρ j) (i := a)
      change b.bM.repr (ρ j).val (b.f a) = _
      simpa only [g, map_smul, Finsupp.smul_apply, smul_eq_mul] using h
    have inv : (b.a a : ℂ) ≠ 0 := by exact_mod_cast ha
    change (fun j ↦ (g a j : ℂ)) ∈ V
    convert V.smul_mem (b.a a : ℂ)⁻¹ hv using 1
    funext j
    change _ = (b.a a : ℂ)⁻¹ * (b.bM.coord (b.f a) (row j) : ℤ)
    rw [he, Int.cast_mul, inv_mul_cancel_left₀ inv]
  refine ⟨r, fun a ↦ ⟨g a, hV a⟩, fun a ↦ (b.bN a).val, ?_, fun a ↦ (b.bN a).property⟩
  intro i
  apply Subtype.ext
  funext j
  have h := congrArg (fun x : H ↦ x.val i) (b.bN.sum_repr (ρ j))
  simpa only [g, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_comm] using h.symm

variable {A : Type*} [AddCommGroup A]

/-- Coefficientwise membership in any subgroup descends the tensor to
that subgroup. -/
theorem exists_tensorFourier_lift (S : Submodule ℤ A) (t : integralFourierLattice V ⊗[ℤ] A)
    (hc : ∀ j, tensorFourierCoeff V A j t ∈ S) :
    ∃ u : integralFourierLattice V ⊗[ℤ] S, S.subtype.lTensor _ u = t := by
  obtain ⟨k,f,d,rfl⟩ := TensorProduct.exists_sum_tmul_eq t
  obtain ⟨r,g,v,hf,hv⟩ := split_integral_rows V f
  let ev (w : Fin k → ℤ) := ∑ i, w i • d i
  have hS (w) (hw : w ∈ Submodule.span ℤ (Set.range fun j i ↦ (f i).val j)) : ev w ∈ S := by
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,rfl⟩ := hx
      simpa [ev] using hc j
    | zero => simp [ev]
    | add x y _ _ hx hy =>
      simpa [ev, add_smul, Finset.sum_add_distrib] using S.add_mem hx hy
    | smul a x _ hx =>
      simpa [ev, Finset.smul_sum, mul_smul] using S.smul_mem a hx
  refine ⟨∑ a, g a ⊗ₜ[ℤ] (⟨ev (v a), hS _ (hv a)⟩ : S), ?_⟩
  simp only [map_sum, LinearMap.lTensor_tmul, Submodule.subtype_apply, ev, TensorProduct.tmul_sum]
  rw [Finset.sum_comm]
  simp_rw [hf, TensorProduct.sum_tmul, TensorProduct.smul_tmul]

/-- Coefficient evaluation commutes with the coefficient inclusion. -/
theorem tensorFourierCoeff_lTensor {B : Type*} [AddCommGroup B] (i : A →ₗ[ℤ] B)
    (j : J) (t : integralFourierLattice V ⊗[ℤ] A) :
    tensorFourierCoeff V B j (i.lTensor _ t) = i (tensorFourierCoeff V A j t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp
  | add x y hx hy => simp [hx,hy]

/-- The coefficientwise descent criterion, including uniqueness, for the
tensor definition of forms over a coefficient group in DK (94). -/
theorem tensorFourier_descent_iff (S : Submodule ℤ A) (t : integralFourierLattice V ⊗[ℤ] A) :
    (∀ j, tensorFourierCoeff V A j t ∈ S) ↔
      ∃! u : integralFourierLattice V ⊗[ℤ] S, S.subtype.lTensor _ u = t := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := exists_tensorFourier_lift V S t h
    refine ⟨u,hu,fun y hy ↦ ?_⟩
    exact Module.Flat.lTensor_preserves_injective_linearMap S.subtype S.injective_subtype (hy.trans hu.symm)
  · rintro ⟨u,rfl,_⟩ j
    rw [tensorFourierCoeff_lTensor]
    exact Subtype.property _

/-- The tensor-valued Fourier expansion detects zero even for a
coefficient group with torsion. -/
theorem tensorFourierCoeff_eq_zero_iff (t : integralFourierLattice V ⊗[ℤ] A) :
    (∀ j, tensorFourierCoeff V A j t = 0) ↔ t = 0 := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := exists_tensorFourier_lift V ⊥ t (fun j ↦ (Submodule.mem_bot ℤ).mpr (h j))
    rw [Subsingleton.elim u 0, map_zero] at hu
    exact hu.symm
  · rintro rfl j
    exact map_zero _

section CharacterFamilies

variable {ψ : Type*} [Fintype ψ] {O : Type*} [CommRing O]

private theorem piRight_at (t : integralFourierLattice V ⊗[ℤ] (ψ → O)) (c : ψ) :
    TensorProduct.piRight ℤ ℤ _ (fun _ : ψ ↦ O) t c =
      (LinearMap.proj c).lTensor (integralFourierLattice V) t := by
  induction t with
  | tmul x y => rfl
  | add x y hx hy => simpa using congrArg₂ (· + ·) hx hy

/-- The descent statement of DK Lemma 7.2 for the coefficient lattice.
A finite tuple of `O`-valued forms whose normalized coefficients all
lie in the image ring comes from exactly one form with those coefficients. -/
theorem existsUnique_characterFamily (R : Subring (ψ → O))
    (f : ψ → integralFourierLattice V ⊗[ℤ] O)
    (hc : ∀ j, (fun c ↦ tensorFourierCoeff V O j (f c)) ∈ R) :
    ∃! u : integralFourierLattice V ⊗[ℤ] R.toAddSubgroup.toIntSubmodule,
      ∀ c : ψ, (((LinearMap.proj c : (ψ → O) →ₗ[ℤ] O).comp
        R.toAddSubgroup.toIntSubmodule.subtype).lTensor _ u) = f c := by
  let E := TensorProduct.piRight ℤ ℤ (integralFourierLattice V) (fun _ : ψ ↦ O)
  let t := E.symm f
  let S := R.toAddSubgroup.toIntSubmodule
  have he (c : ψ) : (LinearMap.proj c).lTensor _ t = f c := by
    rw [← piRight_at]
    exact congrFun (E.apply_symm_apply f) c
  have hcoeff (j : J) : tensorFourierCoeff V (ψ → O) j t ∈ S := by
    have hval (c : ψ) : tensorFourierCoeff V (ψ → O) j t c = tensorFourierCoeff V O j (f c) := by
      rw [← he c, tensorFourierCoeff_lTensor]
      rfl
    rw [funext hval]
    exact hc j
  obtain ⟨u,hu,huniq⟩ := (tensorFourier_descent_iff V S t).mp hcoeff
  refine ⟨u,fun c ↦ ?_,fun v hv ↦ huniq v ?_⟩
  · rw [LinearMap.lTensor_comp, LinearMap.comp_apply, hu]
    exact he c
  · apply E.injective
    ext1 c
    rw [show E t = f from E.apply_symm_apply f]
    change TensorProduct.piRight ℤ ℤ _ _ (S.subtype.lTensor _ v) c = f c
    rw [piRight_at]
    have h := hv c
    rw [LinearMap.lTensor_comp] at h
    exact h

end CharacterFamilies

end New.BrumerStark
