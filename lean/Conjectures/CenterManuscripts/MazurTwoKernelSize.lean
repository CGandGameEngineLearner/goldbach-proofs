import Mathlib

theorem Conjectures.CenterManuscripts.MazurTwoKernelSize : (by
  classical
  exact ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], let T := {P : E.toAffine.Point | 2 • P = 0}; T.Finite ∧ T.ncard ≤ 4) := by
  classical
  intro E _ T
  let p := E.twoTorsionPolynomial.toPoly
  have hd : p.natDegree = 3 := Cubic.natDegree_of_a_ne_zero
    (show E.twoTorsionPolynomial.a ≠ 0 from (by change (4:ℚ) ≠ 0; norm_num))
  have nz : p ≠ 0 := by intro h; simp [h] at hd
  let y (x : ℚ) := -(E.a₁*x + E.a₃)/2
  let f (x : ℚ) : E.toAffine.Point :=
    if h : E.toAffine.Nonsingular x (y x) then .some x (y x) h else 0
  let s := insert (0 : E.toAffine.Point) (p.roots.toFinset.image f)
  have sub : T ⊆ (↑s : Set E.toAffine.Point) := by
    intro P h
    change 2 • P = 0 at h
    rw [two_smul] at h
    cases P with
    | zero => exact Finset.mem_insert_self _ _
    | some x z hz =>
      have root : x ∈ p.roots := (Polynomial.mem_roots nz).mpr
        (WeierstrassCurve.Affine.Point.isRoot_twoTorsionPolynomial_of_add_self hz h)
      have neg : z = E.toAffine.negY x z := by
        by_contra hn
        rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hn] at h
        cases h
      have eq : z = y x := by
        unfold WeierstrassCurve.Affine.negY at neg
        unfold y
        linarith
      subst z
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨x,Multiset.mem_toFinset.mpr root,by simp [f,hz]⟩)
  refine ⟨s.finite_toSet.subset sub,(Set.ncard_le_ncard sub s.finite_toSet).trans ?_⟩
  rw [Set.ncard_coe_finset]
  have cr : p.roots.toFinset.card ≤ 3 := by
    exact (Multiset.toFinset_card_le _).trans (p.card_roots'.trans hd.le)
  exact (Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ (Finset.card_image_le.trans cr))
