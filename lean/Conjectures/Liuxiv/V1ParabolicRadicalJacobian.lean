import Mathlib

set_option maxHeartbeats 3000000 in

theorem Conjectures.Liuxiv.V1ParabolicRadicalJacobian : (∀ (K : Type) [Field K] (n r : ℕ) (b : Fin n → Fin r)
    (g : Matrix.GeneralLinearGroup (Fin n) K),
  g.val.BlockTriangular b →
  let J := {p : Fin n × Fin n // b p.1 < b p.2}
  let I := fun a : Fin r => {i : Fin n // b i = a}
  let d := fun a => (g.val.submatrix (fun i : I a => i.val) (fun i : I a => i.val)).det
  let C : Matrix J J K := Matrix.of fun p q =>
    g.val p.val.1 q.val.1 * (g⁻¹).val q.val.2 p.val.2
  (∀ a, d a ≠ 0) ∧
  C.det = ∏ a : Fin r, ∏ c : Fin r,
    if a < c then d a ^ Nat.card (I c) / d c ^ Nat.card (I a) else 1) := by
  classical
  intro K _ n r b g h J I d C
  letI : Invertible g.val := Units.invertible g
  have hi : (g⁻¹).val.BlockTriangular b := by
    rw [Matrix.GeneralLinearGroup.coe_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular h
  let B := fun c => g.val.toSquareBlock b c
  let A := fun c => (g⁻¹).val.toSquareBlock b c
  have hb (a : Fin r) : B a * A a = 1 := by
    ext i j
    let f := fun z => g.val i.val z * (g⁻¹).val z j.val
    rw [Matrix.mul_apply]
    change (∑ z : I a, f z.val) = _
    rw [← Finset.sum_subtype (Finset.univ.filter (fun z => b z = a))
      (p := fun z => b z = a) (by simp) f, Finset.sum_filter_of_ne]
    · have hg : g.val * (g⁻¹).val = 1 := g.val_inv
      have t := congrArg (fun m : Matrix (Fin n) (Fin n) K => m i.val j.val) hg
      simpa [Matrix.mul_apply,Matrix.one_apply,f,Subtype.ext_iff] using t
    · intro z _ hz
      rcases lt_trichotomy (b z) a with l|l|l
      · exact (hz (by unfold f; rw [h (show b z < b i.val by rw [i.property]; exact l),zero_mul])).elim
      · exact l
      · exact (hz (by unfold f; rw [hi (show b j.val < b z by rw [j.property]; exact l),mul_zero])).elim
  have hd (a : Fin r) : d a * (A a).det = 1 := by
    change (B a).det * _ = _
    rw [← Matrix.det_mul, hb, Matrix.det_one]
  refine ⟨fun a => left_ne_zero_of_mul (by rw [hd]; exact one_ne_zero),?_⟩
  let l := fun p : J => b p.val.1
  have ht : C.BlockTriangular l := by
    intro i j hji
    change g.val _ _ * _ = 0
    rw [h hji,zero_mul]
  rw [ht.det_fintype]
  apply Finset.prod_congr rfl
  intro a _
  let P := {p : J // l p = a}
  let u := fun p : P => OrderDual.toDual (b p.val.val.2)
  have hu : (C.toSquareBlock l a).BlockTriangular u := by
    intro i j hji
    change g.val i.val.val.1 j.val.val.1 * (g⁻¹).val j.val.val.2 i.val.val.2 = 0
    rw [hi (show b i.val.val.2 < b j.val.val.2 from hji),mul_zero]
  rw [hu.det_fintype]
  apply Fintype.prod_equiv (OrderDual.ofDual : (Fin r)ᵒᵈ ≃ Fin r)
  intro c
  let Q := {p : P // u p = c}
  split_ifs with hac
  · let e : I a × I (OrderDual.ofDual c) ≃ Q :=
      { toFun := fun p => ⟨⟨⟨(p.1.val,p.2.val),by simpa [p.1.property,p.2.property]⟩,p.1.property⟩,p.2.property⟩
        invFun := fun p => (⟨p.val.val.val.1,p.val.property⟩,⟨p.val.val.val.2,p.property⟩)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Matrix.det_submatrix_equiv_self e]
    change (Matrix.kroneckerMap (fun x y : K => x*y) (B a) (A (OrderDual.ofDual c)).transpose).det = _
    rw [Matrix.det_kronecker,Matrix.det_transpose,← inv_eq_of_mul_eq_one_right (hd _),
      inv_pow,div_eq_mul_inv,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    rfl
  · letI : IsEmpty Q := ⟨fun p => hac (by
      have x : b p.val.val.val.1 = a := p.val.property
      have y : b p.val.val.val.2 = OrderDual.ofDual c := p.property
      rw [← x,← y]
      exact p.val.val.property)⟩
    exact Matrix.det_isEmpty
