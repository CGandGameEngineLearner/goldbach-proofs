import Mathlib

theorem Conjectures.LanglandsBridges.V2IntegralWeylWitness : (by
  classical
  exact
    ∀ (L W I : Type) [AddCommGroup L] [Group W] [Finite W] [Finite I]
      (r : W →* (L ≃ₗ[ℤ] L)) (β : I → L) (b : ℕ) (t : L →+ (Fin b → ℤ)),
      ∃ a : Fin b → ℤ,
        let y := fun l => ∑ j, a j * t l j
        (∀ w : W, ((∀ l, y (r w l) = y l) ↔ ∀ l, t (r w l) = t l)) ∧
        (∀ i : I, (y (β i) = 0 ↔ t (β i) = 0)) ∧
        ∀ i j, (y (β i) = y (β j) ↔ t (β i) = t (β j))) := by
  classical
  intro L W I _ _ _ _ r β b t
  let J := {w : W // ¬ ∀ l, t (r w l) = t l}
  have hx (w : J) : ∃ l, t (r w.val l) ≠ t l := not_forall.mp w.property
  choose x he using hx
  let S := Set.range (fun i => t (β i)) ∪
    Set.range (fun ij : I × I => t (β ij.1) - t (β ij.2)) ∪
    Set.range (fun w : J => t (r w.val (x w)) - t (x w))
  have hf : S.Finite := ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)
  let T := hf.toFinset.erase 0
  let P (v : Fin b → ℤ) : MvPolynomial (Fin b) ℤ := ∑ j, MvPolynomial.X j * MvPolynomial.C (v j)
  have hp (v a) : MvPolynomial.eval a (P v) = ∑ j, a j * v j := by simp [P]
  have hn : ∏ v ∈ T, P v ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro v hv h
    apply (Finset.mem_erase.mp hv).1
    ext i
    have hh := hp v (Pi.single i 1)
    rw [h,map_zero] at hh
    simpa [Pi.single_apply,ite_mul] using hh.symm
  have hh : ∃ a, MvPolynomial.eval a (∏ v ∈ T, P v) ≠ 0 := by
    by_contra! h
    exact hn (MvPolynomial.funext fun a => by rw [h,map_zero])
  obtain ⟨a,ha⟩ := hh
  rw [map_prod,Finset.prod_ne_zero_iff] at ha
  have aux (v) (hv : v ∈ S) (hz : ∑ j, a j * v j = 0) : v = 0 := by
    by_contra h
    exact ha v (Finset.mem_erase.mpr ⟨h,hf.mem_toFinset.mpr hv⟩) ((hp _ _).trans hz)
  refine ⟨a,?_,?_,?_⟩
  · intro w
    refine ⟨fun hw => ?_,fun hw l => by dsimp; rw [hw]⟩
    by_contra h
    let z : J := ⟨w,h⟩
    apply he z
    apply sub_eq_zero.mp
    apply aux _ (Or.inr ⟨z,rfl⟩)
    simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (hw _)
  · intro i
    exact ⟨aux _ (Or.inl (Or.inl ⟨i,rfl⟩)),fun h => by simp [h]⟩
  · intro i j
    refine ⟨fun h => ?_,fun h => by dsimp; rw [h]⟩
    apply sub_eq_zero.mp
    apply aux _ (Or.inl (Or.inr ⟨(i,j),rfl⟩))
    simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h
