import Conjectures.Bsd.ClosureRcCoreP331V1

open Matrix Finset Conjectures.Bsd.RcCoreP331V1.SpdGrid

namespace GridSize
lemma cell {I J : Type} [Fintype I] [Fintype J] (A : Matrix I J ℝ) (i : I) (j : J) :
    |A i j| ≤ matMaxNorm A :=
  le_ciSup (f:=fun p : I × J => |A p.1 p.2|) (Set.finite_range _).bddAbove (i,j)

lemma bound {I J : Type} [Fintype I] [Fintype J] (A : Matrix I J ℝ) :
    0 ≤ matMaxNorm A ∧ matMaxNorm A ^ 2 ≤ matFrobSq A ∧
      matFrobSq A ≤ (Fintype.card I * Fintype.card J : ℝ) * matMaxNorm A ^ 2 := by
  classical
  have empty [IsEmpty (I × J)] : matMaxNorm A = 0 := by
    have e : Set.range (fun p : I × J => |A p.1 p.2|) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨p,rfl⟩
      exact isEmptyElim p
    unfold matMaxNorm iSup
    rw [e,Real.sSup_empty]
  rcases isEmpty_or_nonempty I with hI|hI
  · simp [empty,matFrobSq]
  rcases isEmpty_or_nonempty J with hJ|hJ
  · simp [empty,matFrobSq]
  obtain ⟨p,_,hp⟩ := exists_max_image (univ : Finset (I × J))
    (fun q => |A q.1 q.2|) univ_nonempty
  have e : matMaxNorm A = |A p.1 p.2| :=
    le_antisymm (ciSup_le fun q => hp q (mem_univ _)) (cell A _ _)
  refine ⟨e.symm ▸ abs_nonneg _,?_,?_⟩
  · rw [e,sq_abs]
    unfold matFrobSq
    exact le_trans (single_le_sum (f:=fun j => (A p.1 j)^2)
      (fun j _ => sq_nonneg _) (mem_univ p.2))
      (single_le_sum (f:=fun i => ∑ j, (A i j)^2)
        (fun i _ => sum_nonneg fun j _ => sq_nonneg _) (mem_univ p.1))
  calc
    matFrobSq A ≤ ∑ _i : I, ∑ _j : J, matMaxNorm A ^ 2 := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      rw [←sq_abs (A i j)]
      exact pow_le_pow_left₀ (abs_nonneg _) (cell A i j) 2
    _ = _ := by simp [mul_assoc]

lemma multiply {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) :
    matFrobSq (A * B) ≤ matFrobSq A * matFrobSq B := by
  unfold matFrobSq
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [sum_comm (s:= (univ : Finset J)) (t:= (univ : Finset K)),mul_sum]
  apply sum_le_sum
  intro k _
  rw [Matrix.mul_apply]
  exact sum_mul_sq_le_sq_mul_sq univ (fun j => A i j) (fun j => B j k)
end GridSize

theorem Conjectures.Bsd.RcCoreP331GridMatrixGl : (Conjectures.Bsd.RcCoreP331V1.SpdGrid.GridMatrixSpdNormProp) := by
  refine ⟨fun _ _ _ _ A => GridSize.bound A,
    fun _ _ _ _ _ _ A B => GridSize.multiply A B,?_,?_⟩
  · intro n m _ _ _ _ g h
    exact Matrix.det_fromBlocks_zero₂₁ g.val 0 h.val
  · intro n m _ _ _ _ X Y
    apply Units.ext
    simp [upperGL,Matrix.fromBlocks_multiply,add_comm]
