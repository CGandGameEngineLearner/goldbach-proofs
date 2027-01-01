import Conjectures.LanglandsBridges.V4SlAdelicMirabolicGenericity.Base

open Matrix
namespace MG

variable {A : Type} [CommRing A] {n : ℕ}

private lemma padTag (j : Fin n) (a : Fin j.val → A) (i : Fin j.val) :
    pad j a (tag j i) = a i := by simp [pad,tag]

private lemma padProd (j : Fin n) (u : Fin n → A) (v : Fin j.val → A) :
    u ⬝ᵥ pad j v = (fun i => u (tag j i)) ⬝ᵥ v := by
  symm
  unfold dotProduct
  refine Finset.sum_of_injOn (tag j) ?_ (fun _ _ => Finset.mem_univ _) ?_ ?_
  · exact fun _ _ _ _ e => Fin.ext (congrArg (fun i : Fin n => i.val) e)
  · intro i _ he
    have hi : ¬ i.val < j.val := fun h => he ⟨⟨i.val,h⟩,Finset.mem_univ _,rfl⟩
    simp [pad,hi]
  · intro t _
    rw [padTag]

private def truncate (j : Fin n) (g : G A n) (x : Fin j.val → A) : Fin j.val → A :=
  fun i => (g.val *ᵥ pad j x) (tag j i)

private lemma invRow {r : ℕ} (g : G A n) (h : Rows r g) : Rows r g⁻¹ := by
  intro i l hi
  have e : (g.val * (g⁻¹).val) i l = (g⁻¹).val i l := by
    simp [Matrix.mul_apply, fun b => h i b hi,Matrix.one_apply]
  rw [Units.mul_inv] at e
  exact e.symm

private lemma padTrunc (j : Fin n) (g : G A n) (h : Rows j.val g) (x : Fin j.val → A) :
    pad j (truncate j g x) = g.val *ᵥ pad j x := by
  funext i
  by_cases hi : i.val < j.val
  · exact padTag j (truncate j g x) ⟨i.val,hi⟩
  have e : g.val i = Pi.single i 1 := by
    funext b
    rw [h i b (not_lt.mp hi),Matrix.one_apply,Pi.single_apply]
    simp [eq_comm]
  rw [Matrix.mulVec,e,single_dotProduct,one_mul]
  simp [pad,hi]

private lemma truncInv (j : Fin n) (g : G A n) (h : Rows j.val g) :
    Function.LeftInverse (truncate j g⁻¹) (truncate j g) := by
  intro x
  funext i
  rw [truncate, padTrunc j g h, mulVec_mulVec, Units.inv_mul,one_mulVec,padTag]

private lemma pivot {F : Type} [Field F] {r : ℕ} (z : Fin r) (a : Fin r → F) (ha : a ≠ 0) :
    ∃ v : Fin r → F, v z = 1 ∧ a ⬝ᵥ v ≠ 0 := by
  by_cases h : a z = 0
  · obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! e
      exact ha (funext e)
    have ne : z ≠ i := by rintro rfl; contradiction
    refine ⟨Pi.single z 1 + Pi.single i 1,?_,?_⟩
    · rw [Pi.add_apply,Pi.single_eq_of_ne ne,Pi.single_eq_same,add_zero]
    · rw [dotProduct_add, dotProduct_single_one, dotProduct_single_one, h, zero_add]
      exact hi
  exact ⟨Pi.single z 1, Pi.single_eq_same _ _,by rw [dotProduct_single_one]; exact h⟩

theorem change {F A : Type} [Field F] [CommRing A] [Algebra F A] {n : ℕ} (j : Fin n)
    (hj : 0 < j.val) (a : Fin j.val → F) (ha : a ≠ 0) :
    ∃ (h : G A n) (f : (Fin j.val → A) ≃+ (Fin j.val → A)), Rat F h ∧
      Rows j.val h ∧ Rows j.val h⁻¹ ∧
      (∀ x, h * col j x = col j (f x) * h) ∧
      ∀ x, f x ⟨j.val-1,by omega⟩ = ∑ i, algebraMap F A (a i) * x i := by
  classical
  let z : Fin j.val := ⟨j.val-1,by omega⟩
  obtain ⟨v,hv,d⟩ := pivot z a ha
  let u := pad j v
  let b := pad j a - Pi.single (tag j z) 1
  let M : Mat F n := 1 + vecMulVec u b
  have hu : u (tag j z) = 1 := (padTag j v z).trans hv
  have hb : pad j a ⬝ᵥ u = a ⬝ᵥ v := by
    rw [show u = pad j v from rfl, padProd j]
    simp only [padTag]
  have hd : M.det ≠ 0 := by
    have e : vecMulVec u b = replicateCol Unit u * replicateRow Unit b := by
      ext i l
      rw [Matrix.vecMulVec_apply, Matrix.mul_apply, Fintype.sum_unique]
      rfl
    rw [show M = 1 + vecMulVec u b from rfl,e,
      Matrix.det_one_add_replicateCol_mul_replicateRow]
    unfold b
    rw [sub_dotProduct,single_dotProduct,hu,one_mul,hb,add_sub_cancel]
    exact d
  let g : G F n := Matrix.GeneralLinearGroup.mkOfDetNeZero M hd
  let h : G A n := Units.map (algebraMap F A).mapMatrix.toMonoidHom g
  have hm (i l : Fin n) : h.val i l = algebraMap F A (M i l) := rfl
  have hrow : Rows j.val h := by
    intro i l hi
    rw [hm]
    change algebraMap F A ((1 + vecMulVec u b) i l) = _
    rw [Matrix.add_apply, Matrix.vecMulVec_apply, show u i = 0 by simp [u,pad,not_lt.mpr hi],
      zero_mul, add_zero]
    by_cases eq : i = l <;> simp [Matrix.one_apply,eq]
  let f : (Fin j.val → A) ≃+ (Fin j.val → A) :=
    { toFun := truncate j h
      invFun := truncate j h⁻¹
      left_inv := truncInv j h hrow
      right_inv := by
        intro x
        simpa only [inv_inv] using truncInv j h⁻¹ (invRow h hrow) x
      map_add' := by
        intro x y
        have e : pad j (x+y) = pad j x + pad j y := by
          funext i
          simp only [pad,Pi.add_apply]
          split <;> simp
        funext i
        rw [truncate,e,mulVec_add,Pi.add_apply]
        rfl }
  refine ⟨h,f,fun i l => ⟨M i l,(hm i l).symm⟩,hrow,invRow h hrow,?_,?_⟩
  · intro x
    have e : h.val.row j = Pi.single j 1 := by
      funext l
      rw [Matrix.row_apply,hrow _ _ le_rfl, Matrix.one_apply,Pi.single_apply]
      simp [eq_comm]
    apply Units.ext
    change h.val * Cmat j x = Cmat j (truncate j h x) * h.val
    unfold Cmat
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_vecMulVec,
      Matrix.vecMulVec_mul, single_one_vecMul,e,padTrunc j h hrow]
  · intro x
    change h.val (tag j z) ⬝ᵥ pad j x = _
    rw [padProd]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only
    rw [hm]
    have e : M (tag j z) (tag j i) = a i := by
      rw [show M = 1 + vecMulVec u b from rfl,Matrix.add_apply,Matrix.vecMulVec_apply,hu,one_mul]
      unfold b
      rw [Pi.sub_apply,padTag]
      by_cases eq : tag j i = tag j z
      · rw [eq, Matrix.one_apply_eq,Pi.single_eq_same]
        ring
      · rw [Matrix.one_apply_ne (Ne.symm eq),Pi.single_eq_of_ne eq,sub_zero,zero_add]
    rw [e]

end MG
