
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.LLCGL2Hitchin.WD2DClassification
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.FieldTheory.Separable



/-! Reduce the standard semisimple, finite order and nilpotent hypotheses to
the elementary normal form calculation. -/

namespace LanglandsGaloisGeo.LLCGL2Hitchin.WD

open Module Polynomial

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {F T N : End K V} {m q : ℕ}

lemma nilpotent_square (d : finrank K V = 2) (h : IsNilpotent N) :
    ∀ x, N (N x) = 0 := by
  have : FiniteDimensional K V := .of_finrank_eq_succ d
  obtain ⟨k, hk⟩ := h
  have le := End.ker_pow_le_ker_pow_finrank N k
  rw [hk, LinearMap.ker_zero, d, pow_two] at le
  intro x
  exact le (Submodule.mem_top (x := x))

lemma diagonalize [IsAlgClosed K] (d : finrank K V = 2) (h : F.IsSemisimple) :
    Diagonalizable F := by
  have : FiniteDimensional K V := .of_finrank_eq_succ d
  have : Nontrivial V := (finrank_pos_iff (R := K)).mp (by simp [d])
  obtain ⟨a, ha⟩ := F.exists_eigenvalue
  obtain ⟨x, hx, nx⟩ := ha.exists_hasEigenvector
  have ex := End.mem_eigenspace_iff.mp hx
  by_contra bad
  have le : (⨆ b : K, F.eigenspace b) ≤ Submodule.span K {x} := by
    refine iSup_le fun b y hy => ?_
    by_contra ne
    refine bad ⟨y, x, b, a, linearIndependent_fin2.mpr ⟨nx, ?_⟩,
      End.mem_eigenspace_iff.mp hy, ex⟩
    intro r eq
    exact ne (Submodule.mem_span_singleton.mpr ⟨r, eq⟩)
  rw [h.iSup_eigenspace_eq_top, top_le_iff] at le
  have e : finrank K (Submodule.span K {x}) = 1 := finrank_span_singleton nx
  rw [le, finrank_top, d] at e
  contradiction

lemma finite_order_semisimple [CharZero K] (hm : 0 < m) (ht : T ^ m = 1) :
    T.IsSemisimple := by
  have ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  apply End.isSemisimple_of_squarefree_aeval_eq_zero
    (separable_X_pow_sub_C (1 : K) ne one_ne_zero).squarefree
  simp [ht]

lemma injective_finite_order (hm : 0 < m) (ht : T ^ m = 1) : Function.Injective T := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  intro x y h
  have eq := congrArg (T ^ k) h
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_succ, ht] at eq
  exact eq

/-- Entry point over an algebraically closed field of characteristic zero.
Only the Frobenius needs a separate semisimplicity hypothesis. -/
def ofGenerators [CharZero K] [IsAlgClosed K] (d : finrank K V = 2) (hq : 1 < q)
    (hf : Function.Injective F) (hs : F.IsSemisimple)
    (hm : 0 < m) (hc : Nat.Coprime q m) (ht : T ^ m = 1) (hn : IsNilpotent N)
    (ft : ∀ v, T (F v) = F ((T ^ q) v)) (fn : ∀ v, F (N v) = (q : K)⁻¹ • N (F v))
    (tn : ∀ v, T (N v) = N (T v)) : Datum K V q where
  dim := d
  size := hq
  F := F
  T := T
  N := N
  frob := hf
  inertia := injective_finite_order hm ht
  tame := ⟨m, hm, hc, ht⟩
  semisimple := diagonalize d hs
  inertiaSplit := diagonalize d (finite_order_semisimple hm ht)
  frob_inertia := ft
  frob_monodromy := fn
  inertia_monodromy := tn
  nil := nilpotent_square d hn

end LanglandsGaloisGeo.LLCGL2Hitchin.WD
