
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.EndoscopyLGroup.Functoriality
import Mathlib.RingTheory.MvPolynomial.Homogeneous

noncomputable section
namespace LanglandsGroups.EndoscopyLGroup

namespace SymmetricPower
open MvPolynomial
abbrev Binary := MvPolynomial (Fin 2) ℂ
abbrev M₂ := Matrix (Fin 2) (Fin 2) ℂ

variable {k : ℕ}

def degreePair (i : Fin (k+1)) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => if j = 0 then k-i.val else i.val)

theorem pair_zero (i : Fin (k+1)) : degreePair i 0 = k-i.val := by simp [degreePair]
theorem pair_one (i : Fin (k+1)) : degreePair i 1 = i.val := by simp [degreePair]

theorem total (i : Fin (k+1)) : (degreePair i).degree = k := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two, pair_zero, pair_one]
  exact Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)

theorem pair_inj {i j : Fin (k+1)} : degreePair i = degreePair j ↔ i = j :=
  ⟨fun h => Fin.ext (by rw [← pair_one, ← pair_one, h]), congrArg _⟩

theorem enumerate (d : Fin 2 →₀ ℕ) (h : d.degree = k) : ∃ i : Fin (k+1), degreePair i = d := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h
  refine ⟨⟨d 1,by omega⟩,?_⟩
  ext j
  fin_cases j
  · simp [degreePair]; omega
  · exact pair_one _

def basis (i : Fin (k+1)) : Binary := monomial (degreePair i) 1

theorem expand {p : Binary} (hp : p.IsHomogeneous k) :
    p = ∑ i : Fin (k+1), C (p.coeff (degreePair i)) * basis i := by
  apply MvPolynomial.ext
  intro d
  simp only [coeff_sum, coeff_C_mul, basis, coeff_monomial]
  by_cases h : d.degree = k
  · obtain ⟨j,rfl⟩ := enumerate d h
    simp [pair_inj]
  · have ne : ∀ i : Fin (k+1), degreePair i ≠ d := fun i e => h (e ▸ total i)
    simp [ne, hp.coeff_eq_zero h]

def linear (A : M₂) (j : Fin 2) : Binary := ∑ i, C (A i j) * X i

def act (A : M₂) : Binary →ₐ[ℂ] Binary := aeval (linear A)

theorem act_X (A : M₂) (i : Fin 2) : act A (X i) = linear A i := aeval_X _ _
theorem act_C (A : M₂) (c : ℂ) : act A (C c) = C c := aeval_C _ _

theorem act_one : act 1 = AlgHom.id ℂ Binary := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [act_X,linear,Matrix.one_apply,ite_mul]

theorem act_mul (A B : M₂) : act (A*B) = (act A).comp (act B) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, act_X, linear, Matrix.mul_apply, Fin.sum_univ_two,
    map_add, map_mul, act_C]
  ring

theorem homogeneous (A : M₂) (i : Fin (k+1)) : (act A (basis i)).IsHomogeneous k := by
  have lin : ∀ j, (linear A j).IsHomogeneous 1 := fun j =>
    IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _
  simpa only [one_mul,act,basis] using
    (isHomogeneous_monomial (1 : ℂ) (total i)).aeval (linear A) lin

def matrix (k : ℕ) (A : M₂) : Matrix (Fin (k+1)) (Fin (k+1)) ℂ :=
  Matrix.of fun i j => (act A (basis j)).coeff (degreePair i)

theorem matrix_mul (A B : M₂) : matrix k (A*B) = matrix k A * matrix k B := by
  ext i j
  simp only [matrix, Matrix.of_apply, Matrix.mul_apply, act_mul, AlgHom.comp_apply]
  conv_lhs => rw [expand (homogeneous B j), map_sum, coeff_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_mul, act_C, coeff_C_mul, mul_comm]

def sym (k : ℕ) : GLc (Fin 2) →* GLc (Fin (k+1)) :=
  MonoidHom.toHomUnits
    { toFun := fun g => matrix k g.val
      map_one' := by
        change matrix k 1 = 1
        ext i j
        simp [matrix, act_one, basis, coeff_monomial, pair_inj, Matrix.one_apply, eq_comm]
      map_mul' := fun g h => matrix_mul g.val h.val }

theorem basis_formula (i : Fin (k+1)) :
    basis i = X 0 ^ (k-i.val) * X 1 ^ i.val := by
  rw [basis, monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
    pair_zero, pair_one, map_one, one_mul]

theorem act_diag (t : Tor (Fin 2)) (i : Fin (k+1)) :
    act (diag t).val (basis i) = C (weights k t i : ℂ) * basis i := by
  have e (j : Fin 2) : act (diag t).val (X j) = C (t j : ℂ) * X j := by
    fin_cases j <;> simp [act_X, diag_val, linear]
  rw [basis_formula]
  simp only [map_mul, map_pow, e, weights, Units.val_mul, Units.val_pow_eq_pow_val]
  ring

theorem diagonal (t : Tor (Fin 2)) : sym k (diag t) = diag (weights k t) := by
  apply Units.ext
  change matrix k (diag t).val = _
  ext i j
  rw [matrix, Matrix.of_apply, act_diag, coeff_C_mul]
  simp only [basis, coeff_monomial,
    pair_inj, diag_val, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst j; simp
  · simp [h, Ne.symm h]

def functoriality {Γ : Type} [Group Γ] (σ : Γ) (k : ℕ) :
    Unramified (LHom.split Γ (sym k)) σ diag diag (glSpec (Fin 2)) (glSpec (Fin (k+1))) where
  toSpectralMap := symTransfer k
  restrict t := by
    change sym k (diag t) * sym k 1 = diag (weights k t)
    rw [map_one, mul_one, diagonal]

end SymmetricPower

end LanglandsGroups.EndoscopyLGroup
