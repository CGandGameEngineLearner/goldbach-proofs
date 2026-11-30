import Lib.CM.Colmez.FaltingsHeightFrame

/-!
# The index of the image of a lattice under a diagonal map

Let `S = 𝓞_K^ι ⊆ K^ι` be the standard lattice and `T = diag (C i)` with `C i` nonzero integers of
`K`.

* `relIndex_map_diagonal_stdLattice`: `[S : T S] = ∏ i, |N_{K/ℚ} (C i)|`;
* `relIndex_map_diagonal_mul`: for lattices `L_A`, `L_B` containing `S` with `T L_A ⊆ L_B`,
  `[L_B : T L_A] · [L_A : S] = [L_B : S] · ∏ i, |N_{K/ℚ} (C i)|`.

This is the index in the isogeny formula for the Faltings height when the tangent map is diagonal
in eigen-charts whose coordinate vectors are integral.
-/

noncomputable section

namespace New.Arakelov

open NumberField Module

variable (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] [DecidableEq ι]

/-- The standard lattice `𝓞_K^ι` in `K^ι`. -/
abbrev stdLattice : Submodule (𝓞 K) (ι → K) :=
  Submodule.span (𝓞 K) (Set.range fun i : ι ↦ (Pi.single i 1 : ι → K))

variable {K ι}

/-- The diagonal map with integral entries, as a `K`-linear map. -/
abbrev diagLin (C : ι → 𝓞 K) : (ι → K) →ₗ[K] (ι → K) :=
  Matrix.toLin' (Matrix.diagonal fun i ↦ (C i : K))

omit [NumberField K] in
lemma diagLin_single (C : ι → 𝓞 K) (i : ι) (x : K) :
    diagLin C (Pi.single i x) = Pi.single i ((C i : K) * x) := by
  funext j
  change (Matrix.diagonal (fun i ↦ (C i : K))).mulVec (Pi.single i x) j = _
  rw [Matrix.mulVec_diagonal]
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

omit [NumberField K] in
lemma diagLin_injective (C : ι → 𝓞 K) (hC : ∀ i, C i ≠ 0) : Function.Injective (diagLin C) := by
  intro x y hxy
  funext i
  have h := congrFun hxy i
  change (Matrix.diagonal (fun i ↦ (C i : K))).mulVec x i =
    (Matrix.diagonal (fun i ↦ (C i : K))).mulVec y i at h
  rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal] at h
  exact mul_left_cancel₀ (by exact_mod_cast hC i) h

omit [NumberField K] in
/-- The image of the standard lattice under a diagonal map with integral entries. -/
lemma map_diagLin_stdLattice (C : ι → 𝓞 K) :
    (stdLattice K ι).map ((diagLin C).restrictScalars (𝓞 K)) =
      Submodule.span (𝓞 K) (Set.range fun i : ι ↦ C i • (Pi.single i 1 : ι → K)) := by
  rw [Submodule.map_span, ← Set.range_comp]
  congr 2
  funext i
  change diagLin C (Pi.single i 1) = _
  rw [diagLin_single]
  funext j
  by_cases h : j = i
  · subst h
    simp [Algebra.smul_def]
  · simp [h]

omit [NumberField K] in
lemma map_diagLin_stdLattice_le (C : ι → 𝓞 K) :
    (stdLattice K ι).map ((diagLin C).restrictScalars (𝓞 K)) ≤ stdLattice K ι := by
  rw [map_diagLin_stdLattice, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **The index of `diag C · 𝓞^ι` in `𝓞^ι`.** -/
theorem relIndex_map_diagonal_stdLattice (C : ι → 𝓞 K) (hC : ∀ i, C i ≠ 0) :
    ((stdLattice K ι).map ((diagLin C).restrictScalars (𝓞 K))).toAddSubgroup.relIndex
        (stdLattice K ι).toAddSubgroup = ∏ i, (Algebra.norm ℤ (C i)).natAbs := by
  let e := Fintype.equivFin ι
  let g : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) (𝓞 K) :=
    Matrix.diagonal fun j ↦ C (e.symm j)
  have hdet : g.det = ∏ i, C i := by
    rw [Matrix.det_diagonal]
    exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl
  have hg : g.det ≠ 0 := by
    rw [hdet]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ hC i
  have h := ds_relIndex_span_comb (K := K) (v := standardFrame K ι)
    linearIndependent_standardFrame g hg
  have h1 : Submodule.span (𝓞 K) (Set.range (standardFrame K ι)) = stdLattice K ι := by
    rw [range_standardFrame]
  have h2 : Submodule.span (𝓞 K)
      (Set.range fun j ↦ ∑ i, g i j • standardFrame K ι i) =
      (stdLattice K ι).map ((diagLin C).restrictScalars (𝓞 K)) := by
    rw [map_diagLin_stdLattice]
    congr 1
    ext w
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨e.symm j, ?_⟩
      change C (e.symm j) • (Pi.single (e.symm j) 1 : ι → K) =
        ∑ i, g i j • standardFrame K ι i
      rw [Finset.sum_eq_single j
        (fun i _ hij ↦ by rw [show g i j = 0 from Matrix.diagonal_apply_ne _ hij, zero_smul])
        (fun hj ↦ absurd (Finset.mem_univ j) hj),
        show g j j = C (e.symm j) from Matrix.diagonal_apply_eq _ _]
      rfl
    · rintro ⟨i, rfl⟩
      refine ⟨e i, ?_⟩
      change ∑ k, g k (e i) • standardFrame K ι k = C i • (Pi.single i 1 : ι → K)
      rw [Finset.sum_eq_single (e i)
        (fun k _ hk ↦ by rw [show g k (e i) = 0 from Matrix.diagonal_apply_ne _ hk, zero_smul])
        (fun hj ↦ absurd (Finset.mem_univ _) hj),
        show g (e i) (e i) = C (e.symm (e i)) from Matrix.diagonal_apply_eq _ _,
        e.symm_apply_apply]
      change C i • (Pi.single (e.symm (e i)) 1 : ι → K) = _
      rw [e.symm_apply_apply]
  rw [h1, h2] at h
  rw [h, hdet, map_prod]
  exact map_prod Int.natAbsHom _ _

/-- **The index of the image of a lattice under a diagonal map.** -/
theorem relIndex_map_diagonal_mul (C : ι → 𝓞 K) (hC : ∀ i, C i ≠ 0)
    {LA LB : Submodule (𝓞 K) (ι → K)} (hA : stdLattice K ι ≤ LA) (hB : stdLattice K ι ≤ LB)
    (hAB : LA.map ((diagLin C).restrictScalars (𝓞 K)) ≤ LB) :
    (LA.map ((diagLin C).restrictScalars (𝓞 K))).toAddSubgroup.relIndex LB.toAddSubgroup *
        (stdLattice K ι).toAddSubgroup.relIndex LA.toAddSubgroup =
      (stdLattice K ι).toAddSubgroup.relIndex LB.toAddSubgroup *
        ∏ i, (Algebra.norm ℤ (C i)).natAbs := by
  set T := (diagLin C).restrictScalars (𝓞 K) with hT
  have hinj : Function.Injective T.toAddMonoidHom := diagLin_injective C hC
  have hmap (L : Submodule (𝓞 K) (ι → K)) :
      (L.map T).toAddSubgroup = L.toAddSubgroup.map T.toAddMonoidHom := rfl
  have h1 : ((stdLattice K ι).map T).toAddSubgroup.relIndex (LA.map T).toAddSubgroup =
      (stdLattice K ι).toAddSubgroup.relIndex LA.toAddSubgroup := by
    rw [hmap, hmap]
    exact AddSubgroup.relIndex_map_map_of_injective _ _ hinj
  have h2 := AddSubgroup.relIndex_mul_relIndex ((stdLattice K ι).map T).toAddSubgroup
    (LA.map T).toAddSubgroup LB.toAddSubgroup (Submodule.map_mono hA) hAB
  have h3 := AddSubgroup.relIndex_mul_relIndex ((stdLattice K ι).map T).toAddSubgroup
    (stdLattice K ι).toAddSubgroup LB.toAddSubgroup (map_diagLin_stdLattice_le C) hB
  rw [h1] at h2
  rw [relIndex_map_diagonal_stdLattice C hC] at h3
  rw [mul_comm, h2, ← h3, mul_comm]

end New.Arakelov
