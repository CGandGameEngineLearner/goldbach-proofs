
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.EndoscopyLGroup.Laurent
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Tactic.FinCases

noncomputable section
namespace LanglandsGroups.EndoscopyLGroup

open Matrix
open scoped Kronecker

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

abbrev GLc (I : Type) [Fintype I] [DecidableEq I] := Matrix.GeneralLinearGroup I ℂ

def diag : Tor I →* GLc I :=
  MonoidHom.toHomUnits
    { toFun := fun t => diagonal (fun i => (t i : ℂ))
      map_one' := diagonal_one
      map_mul' := fun _ _ => (diagonal_mul_diagonal _ _).symm }

theorem diag_val (t : Tor I) : (diag t).val = diagonal (fun i => (t i : ℂ)) := rfl

theorem diag_faithful : Function.Injective (diag (I := I)) := by
  intro x y h
  funext i
  apply Units.ext
  simpa only [diag_val, diagonal_apply_eq] using congrArg (fun a : GLc I => a.val i i) h

def tensor : GLc I × GLc J →* GLc (I × J) :=
  MonoidHom.toHomUnits
    { toFun := fun g => g.1.val ⊗ₖ g.2.val
      map_one' := one_kronecker_one
      map_mul' := fun _ _ => mul_kronecker_mul _ _ _ _ }

def products (t : Tor (I ⊕ J)) : Tor (I × J) :=
  fun p => t (.inl p.1) * t (.inr p.2)

def pairDiag (t : Tor (I ⊕ J)) : GLc I × GLc J :=
  (diag (t ∘ Sum.inl), diag (t ∘ Sum.inr))

theorem tensor_weights (t : Tor (I ⊕ J)) : tensor (pairDiag t) = diag (products t) :=
  Units.ext (diagonal_kronecker_diagonal _ _)

def productSpec (I J : Type) := spectra (I ⊕ J)
  (Set.range fun w : Equiv.Perm I × Equiv.Perm J =>
    fun t => t ∘ Equiv.sumCongr w.1 w.2)

def tensorTransfer (I J : Type) : SpectralMap (productSpec I J) (glSpec (I × J)) :=
  toGL products (fun i => (coord (I := I ⊕ J) (.inl i.1)).mul (coord (I := I ⊕ J) (.inr i.2))) (by
    rintro _ ⟨⟨a,b⟩,rfl⟩ t
    exact ⟨Equiv.prodCongr a b,rfl⟩)

def rankinSelberg {Γ : Type} [Group Γ] (σ : Γ) :
    Unramified (LHom.split Γ tensor) σ pairDiag diag (productSpec I J) (glSpec (I × J)) where
  toSpectralMap := tensorTransfer I J
  restrict t := by
    change tensor (pairDiag t) * tensor (1 : GLc I × GLc J) = diag (products t)
    rw [map_one, mul_one, tensor_weights]

omit [DecidableEq I] [DecidableEq J] in
theorem tensor_trace (t : Tor (I ⊕ J)) :
    ((tensorTransfer I J).pull (e₁ _)).val t =
      traceFn (t ∘ Sum.inl) * traceFn (t ∘ Sum.inr) := by
  change traceFn (products t) = _
  simp only [traceFn, products, Units.val_mul, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum, Function.comp_apply]
  rw [Finset.sum_comm]

def weights (k : ℕ) (t : Tor (Fin 2)) : Tor (Fin (k+1)) :=
  fun i => t 0 ^ (k-i.val) * t 1 ^ i.val

theorem two_perm (w : Equiv.Perm (Fin 2)) :
    (w 0 = 0 ∧ w 1 = 1) ∨ (w 0 = 1 ∧ w 1 = 0) := by
  have h := w.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
  generalize w 0 = i, w 1 = j at *
  fin_cases i <;> fin_cases j <;> simp_all

def symTransfer (k : ℕ) : SpectralMap (glSpec (Fin 2)) (glSpec (Fin (k+1))) :=
  toGL (weights k) (fun i => ((coord 0).pow _).mul ((coord 1).pow _)) (by
    rintro _ ⟨w,rfl⟩ t
    rcases two_perm w with ⟨a,b⟩ | ⟨a,b⟩
    · refine ⟨Equiv.refl _,?_⟩
      funext i
      simp [weights,a,b]
    · refine ⟨Fin.revPerm,?_⟩
      funext i
      have hi : i.val ≤ k := Nat.le_of_lt_succ i.isLt
      simp [weights,a,b,Fin.revPerm,Fin.rev, Nat.sub_sub_self hi, mul_comm])

theorem sym_e₁ (k : ℕ) (t : Tor (Fin 2)) :
    ((symTransfer k).pull (e₁ _)).val t =
      ∑ i : Fin (k+1), (t 0 : ℂ)^(k-i.val) * (t 1 : ℂ)^i.val := by
  change traceFn (weights k t) = _
  simp [traceFn, weights]

theorem sym_e₂ (k : ℕ) (t : Tor (Fin 2)) :
    ((symTransfer k).pull (e₂ _)).val t =
      (((∑ i : Fin (k+1), (t 0 : ℂ)^(k-i.val) * (t 1 : ℂ)^i.val)^2 -
        ∑ i : Fin (k+1), ((t 0 : ℂ)^(k-i.val) * (t 1 : ℂ)^i.val)^2) / 2) := by
  change (e₂ _).val (weights k t) = _
  rw [e₂_eval]
  simp [traceFn,squareFn,weights]

end LanglandsGroups.EndoscopyLGroup
