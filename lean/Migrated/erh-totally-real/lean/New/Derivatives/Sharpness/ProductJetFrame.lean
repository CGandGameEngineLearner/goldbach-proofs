import New.Derivatives.Sharpness.LevelPrimeJetImage

/-!
# Products of finite jet frames

The finite jet span of the product of the original indicators depends only on each
one-copy jet span. Monomials in the common truncated frame split along the copies.
-/

noncomputable section

namespace New.LevelPrimeJetImage

open JetModuleCriterion MvPowerSeries

private theorem product_span_mono {R K X Y I J : Type*} [CommRing R] [CommRing K] [Algebra R K]
    [Fintype J] {t : ℕ} (d : ℕ) (emb : Fin t → X ↪ Y)
    (v : I → MvPowerSeries X K) (w : J → MvPowerSeries X K)
    (h : Submodule.span R (Set.range fun i ↦ jetTrunc d (v i)) ≤
      Submodule.span R (Set.range fun j ↦ jetTrunc d (w j))) :
    Submodule.span R (Set.range fun i : Fin t → I ↦ jetTrunc d (∏ b, rename (emb b) (v (i b)))) ≤
      Submodule.span R (Set.range fun j : Fin t → J ↦ jetTrunc d (∏ b, rename (emb b) (w (j b)))) := by
  classical
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  simpa using jetTrunc_prod_rename_mem_span (S := R) d emb (u := fun _ ↦ w)
    (a := fun _ ↦ 1) (c := fun _ ↦ 1) (m := fun b ↦ v (i b))
    (fun b ↦ by simpa using h (Submodule.subset_span ⟨i b, rfl⟩))

/-- Equality of one-copy finite jet spans yields equality with the full product frame.
The scalar is raised to the number of copies. The coordinate maps can have singular
linear part and the integral coefficient ring can be arbitrary. -/
theorem product_jetFrame_exact {R K X J : Type*} [CommRing R] [CommRing K] [Algebra R K]
    [Fintype X] [Fintype J] (t d : ℕ) (v : J → MvPowerSeries X K) (c : K)
    (f : MvPowerSeries X K) {T : X → MvPowerSeries X K} (hT : ∀ x, constantCoeff (T x) = 0)
    (one : Submodule.span R (Set.range fun j ↦ jetTrunc d (v j)) =
      (jetFrameLattice (R := R) d f hT).map ((LinearMap.lsmul K _ c).restrictScalars R)) :
    let emb (b : Fin t) : X ↪ X × Fin t × Unit := ⟨fun x ↦ (x,b,()), fun _ _ h ↦ congrArg Prod.fst h⟩
    let F := ∏ b, rename (emb b) f
    let Y := fun y : X × Fin t × Unit ↦ rename (emb y.2.1) (T y.1)
    Submodule.span R (Set.range fun j : Fin t → J ↦ jetTrunc d (∏ b, rename (emb b) (v (j b)))) =
      (jetFrameLattice (R := R) d F (T := Y) (fun y ↦ by simp [Y, hT])).map
        ((LinearMap.lsmul K _ (c ^ t)).restrictScalars R) := by
  classical
  intro emb F Y
  let m (α : X →₀ ℕ) := f * α.prod fun x n ↦ T x ^ n
  let w (α : JetIdx X d) := c • m α.1
  have hspan : Submodule.span R (Set.range fun j ↦ jetTrunc d (v j)) =
      Submodule.span R (Set.range fun α ↦ jetTrunc d (w α)) := by
    rw [one, jetFrameLattice_eq_span_basis, Submodule.map_span, ← Set.range_comp]
    congr 1
  rw [le_antisymm (product_span_mono d emb v w hspan.le) (product_span_mono d emb w v hspan.ge)]
  let whole (α : (X × Fin t × Unit) →₀ ℕ) := F * α.prod fun y n ↦ Y y ^ n
  have split (α : (X × Fin t × Unit) →₀ ℕ) (parts : Fin t → JetIdx X d)
      (hα : ∀ x b, α (x,b,()) = (parts b).1 x) :
      ∏ b, rename (emb b) (w (parts b)) = c ^ t • whole α := by
    have factor (b : Fin t) : rename (emb b) (w (parts b)) =
        C c * (rename (emb b) f * ∏ x : X, Y (x,b,()) ^ (parts b).1 x) := by
      simp [w, m, Y, smul_eq_C_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    have prod_eq : (∏ b : Fin t, ∏ x : X, Y (x,b,()) ^ (parts b).1 x) =
        α.prod (fun y n ↦ Y y ^ n) := by
      rw [Finset.prod_comm, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_prod_type]
      exact Finset.prod_congr rfl fun x _ ↦ by simp [Fintype.prod_prod_type, hα]
    simp_rw [factor, Finset.prod_mul_distrib]
    simp [whole, F, prod_eq, smul_eq_C_mul]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨parts, rfl⟩
    let α := Finsupp.equivFunOnFinite.symm fun y : X × Fin t × Unit ↦ (parts y.2.1).1 y.1
    change jetTrunc d (∏ b, rename (emb b) (w (parts b))) ∈ _
    rw [split α parts (by simp [α]), map_smul]
    refine ⟨jetTrunc d (whole α), ⟨monomial α (1 : R), ?_⟩, rfl⟩
    change jetTrunc d (F * ((monomial α (1 : R)).map (algebraMap R K)).subst Y) = _
    rw [map_monomial, map_one, ← MvPolynomial.coe_monomial, subst_coe, MvPolynomial.aeval_monomial, map_one, one_mul]
  · rw [jetFrameLattice_eq_span_basis, Submodule.map_span, Submodule.span_le, ← Set.range_comp]
    rintro _ ⟨α, rfl⟩
    let part (b : Fin t) : X →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x ↦ α.1 (x,b,())
    have bound (b : Fin t) : (part b).degree ≤ d := by
      refine le_trans ?_ α.2
      rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      simpa [part, Fintype.sum_prod_type] using
        Finset.single_le_sum (f := fun b : Fin t ↦ α.1 (x,b,())) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b)
    let parts := fun b ↦ (⟨part b, bound b⟩ : JetIdx X d)
    apply Submodule.subset_span
    refine ⟨parts, ?_⟩
    change jetTrunc d (∏ b, rename (emb b) (w (parts b))) = _
    rw [split α.1 parts (by simp [parts, part]), map_smul]
    rfl

end New.LevelPrimeJetImage
