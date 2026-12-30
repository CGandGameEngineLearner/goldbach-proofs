import Mathlib

theorem Conjectures.LanglandsBridges.V2GradedTorusMinorTrace : (by
  classical
  exact
    ∀ (k I T : Type) [Field k] [Fintype I] [CommGroup T]
      (α : MulAut T) (χ : I → T →* kˣ) (A B : Matrix I I k),
      Function.Surjective (fun t => α t * t⁻¹) → A * B = 1 → B * A = 1 →
      (∀ t i j, A i j * (χ j t : k) = (χ i (α t) : k) * A i j) →
      let wt := fun s : Finset I => ∏ i ∈ s, χ i
      let minor := fun (M : Matrix I I k) (s : Finset I) =>
        (M.submatrix (fun i : ↥s => i.val) (fun i : ↥s => i.val)).det
      ∀ M ∈ ({A, B} : Set (Matrix I I k)),
        (∀ s, wt s ≠ 1 → minor M s = 0) ∧
        ∀ n : ℕ, (∑ s : Finset I, if s.card = n ∧ wt s = 1 then minor M s else 0) =
          ∑ s : Finset I, if s.card = n then minor M s else 0) := by
  classical
  intro k I T _ _ _ α χ A B hs hab hba hA wt minor M hM
  let D (t : T) := Matrix.diagonal (fun i => (χ i t : k))
  have ha (t : T) : A * D t = D (α t) * A := by
    ext i j
    unfold D
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,hA]
  have hb (t : T) : B * D (α t) = D t * B := by
    calc
      B * D (α t) = B * (D (α t) * A) * B := by rw [mul_assoc, mul_assoc, hab, mul_one]
      _ = D t * B := by rw [← ha, ← mul_assoc, hba, one_mul]
  have hw (s : Finset I) (t : T) : (wt s t : k) = ∏ i : s, (χ i.val t : k) := by
    rw [Finset.prod_coe_sort s (fun i => (χ i t : k))]
    unfold wt
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.prod_insert hi,MonoidHom.mul_apply,
        Units.val_mul,ih]
  have hz (s : Finset I) (hw' : wt s ≠ 1) : minor M s = 0 := by
    by_contra hn
    have aux (t u : T) (h : M * D t = D u * M) : wt s t = wt s u := by
      let N := M.submatrix (fun i : s => i.val) (fun i : s => i.val)
      let d (v : T) := Matrix.diagonal (fun i : s => (χ i.val v : k))
      have he : N * d t = d u * N := by
        ext i j
        have hh := congrArg (fun m : Matrix I I k => m i.val j.val) h
        simpa [N,d,D,Matrix.mul_diagonal,Matrix.diagonal_mul] using hh
      have hd := congrArg Matrix.det he
      unfold d at hd
      rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal,
        mul_comm _ N.det] at hd
      apply Units.ext
      rw [hw,hw]
      exact mul_left_cancel₀ (show N.det ≠ 0 from hn) hd
    have fix (t : T) : wt s (α t) = wt s t := by
      rcases hM with rfl|h
      · exact (aux _ _ (ha t)).symm
      · have h' : M = B := h
        subst M
        exact aux _ _ (hb t)
    apply hw'
    apply MonoidHom.ext
    intro t
    obtain ⟨r,rfl⟩ := hs t
    rw [map_mul,map_inv,fix,mul_inv_cancel]
    rfl
  refine ⟨hz, fun n => Finset.sum_congr rfl ?_⟩
  intro s _
  by_cases h : wt s = 1
  · simp [h]
  · simp [h,hz s h]
