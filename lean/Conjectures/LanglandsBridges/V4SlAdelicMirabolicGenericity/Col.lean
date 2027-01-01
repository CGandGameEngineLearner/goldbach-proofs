import Conjectures.LanglandsBridges.V4SlAdelicMirabolicGenericity.Base

open Matrix
namespace MG
variable {A : Type} [CommRing A] {n : ℕ}

theorem oneN : N (1 : G A n) := by intros i j _; rfl

theorem colVal (j : Fin n) (x : Fin j.val → A) (i h : Fin n) :
    (col j x).val i h = (1 : Mat A n) i h + if h = j then pad j x i else 0 := by
  change (Cmat j x) i h = _
  simp [Cmat,vecMulVec_apply,Pi.single_apply]

theorem colN (j : Fin n) (x : Fin j.val → A) : N (col j x) := by
  intro i h hle
  rw [colVal]
  by_cases hh : h = j
  · subst h; simp [pad, show ¬ i.val < j.val by omega]
  simp [hh]

theorem colZero (j : Fin n) : col j (0 : Fin j.val → A) = 1 := by
  apply Units.ext; ext i h
  rw [colVal]
  simp [pad]

theorem colAdd (j : Fin n) (x y : Fin j.val → A) : col j (x+y) = col j x * col j y := by
  apply Units.ext
  change Cmat _ _ = Cmat _ _ * Cmat _ _
  unfold Cmat
  rw [add_mul,one_mul,mul_add,mul_one,vecMulVec_mul_vecMulVec,
    single_dotProduct,show pad j y j = 0 by simp [pad],mul_zero,zero_smul,
    vecMulVec_zero,show pad j (x+y) = pad j x + pad j y by funext i; simp [pad];split <;> simp,
    Matrix.add_vecMulVec]
  abel

theorem colAdj (j : Fin n) (x : Fin j.val → A) (r : ℕ) (hj : 0 < j.val) :
    adj r (col j x) = if r ≤ j.val then x ⟨j.val-1,by omega⟩ else 0 := by
  let i : Fin n := ⟨j.val-1,by omega⟩
  have iv : i.val = j.val-1 := rfl
  unfold adj
  rw [Finset.sum_eq_single i,Finset.sum_eq_single j]
  · have hij : i ≠ j := by omega
    have hs : i.val + 1 = j.val := by omega
    simp [hs, colVal,one_apply,hij,pad,i, show j.val-1<j.val by omega, show j.val-1≠j.val by omega]
  · intro t _ ht
    split
    · rename_i h
      simp [colVal, ht,one_apply, show i ≠ t by omega]
    · rfl
  · simp
  · intro t _ ht
    apply Finset.sum_eq_zero
    intro u _
    split
    · rename_i h
      simp [colVal, one_apply, show t ≠ u by omega, show u ≠ j by omega]
    · rfl
  · simp

theorem colRows (j : Fin n) (x : Fin j.val → A) : Rows j.val (col j x) := by
  intro i h hi
  simp [colVal,pad,show ¬ i.val < j.val by omega]

theorem colRat (F : Type) [Field F] [Algebra F A] (j : Fin n) (x : Fin j.val → F) :
    Rat F (col j (fun i => algebraMap F A (x i))) := by
  intro i h
  refine ⟨(col j x).val i h,?_⟩
  simp only [colVal,one_apply,pad,map_add]
  by_cases e : i = h <;> split_ifs <;> simp [Mat,Matrix.one_apply,e]

theorem rootVal (j : Fin n) (i : Fin j.val) (x : A) :
    (root j i x).val = 1 + Matrix.single (tag j i) j x := by
  ext a b
  rw [root,colVal, Matrix.add_apply]
  congr 1
  by_cases ha : a = tag j i
  · subst a
    simp [Matrix.single_apply,pad,tag,eq_comm]
  · have hne : a.val ≠ i.val := by intro h; exact ha (Fin.ext h)
    simp [Matrix.single_apply, ha,Ne.symm ha,pad,Pi.single_apply, Fin.ext_iff,hne,hne.symm]

theorem colCont [TopologicalSpace A] [IsTopologicalRing A] (j : Fin n) :
    Continuous (fun x : Fin j.val → A => (col j x).val) := by
  refine continuous_pi fun i => continuous_pi fun t => ?_
  simp only [colVal,pad]
  split_ifs <;> fun_prop

end MG