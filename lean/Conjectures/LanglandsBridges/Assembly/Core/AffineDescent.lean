import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.Basic
noncomputable section
namespace LiuTrace
open Polynomial
variable (k : Type) [Field k] [Fintype k] {K : Type} [Field K] [Algebra k K]

theorem rational_value (z : K) (h : z ^ Fintype.card k = z) :
    ∃ a : k, algebraMap k K a = z := by
  classical
  have hs : Splits ((X : k[X]) ^ Fintype.card k - X) := by
    rw [splits_iff_card_roots, natDegree_X_pow_sub_X Fintype.one_lt_card,
      FiniteField.roots_X_pow_card_sub_X, Finset.card_val, Finset.card_univ]
  have mem : z ∈ ((X ^ Fintype.card k - X : k[X]).map (algebraMap k K)).roots := by
    rw [Polynomial.map_sub,Polynomial.map_pow,map_X,mem_roots]
    · simp [IsRoot,h]
    · exact X_pow_sub_X_ne_zero Fintype.one_lt_card
  rw [hs.roots_map,Multiset.mem_map] at mem
  obtain ⟨a,_,ha⟩ := mem
  exact ⟨a,ha⟩

variable {R : Type} [CommRing R] [Algebra k R] [Algebra.IsAlgebraic k K]
def geo (x : R →ₐ[k] K) : R →ₐ[k] K :=
  (FiniteField.frobeniusAlgEquivOfAlgebraic k K).symm.toAlgHom.comp x

def basePoint (K : Type) [Field K] [Algebra k K] (x : R →ₐ[k] k) : R →ₐ[k] K :=
  (Algebra.ofId k K).comp x

theorem rational_point (x : R →ₐ[k] K) (h : geo k x = x) :
    ∃ y : R →ₐ[k] k, basePoint k K y = x := by
  have hpow (a : R) : (x a) ^ Fintype.card k = x a := by
    have e : (FiniteField.frobeniusAlgEquivOfAlgebraic k K).symm (x a) = x a :=
      DFunLike.congr_fun h a
    exact ((FiniteField.frobeniusAlgEquivOfAlgebraic k K).symm_apply_eq.mp e).symm
  choose f hf using fun a => rational_value k (x a) (hpow a)
  have inj := (algebraMap k K).injective
  let y : R →ₐ[k] k :=
    { toFun := f
      map_zero' := inj (by simp [hf])
      map_one' := inj (by simp [hf])
      map_add' := fun a b => inj (by simp [hf])
      map_mul' := fun a b => inj (by simp [hf])
      commutes' := fun a => inj (by simp [hf]) }
  exact ⟨y,AlgHom.ext hf⟩
end LiuTrace
#print axioms LiuTrace.rational_point
