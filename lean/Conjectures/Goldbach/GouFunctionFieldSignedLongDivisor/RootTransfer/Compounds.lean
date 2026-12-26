import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GouSafeMathlibImports

/-!
# Compound determinants for coefficient Frobenius

An elementary version of Cauchy–Binet, followed by the mixed-column
representation. The latter is polynomial even at singular specializations.
-/
noncomputable section
open scoped Classical BigOperators
open Matrix Finset Function

namespace RootTransfer

abbrev Pick (I : Type) [Fintype I] (k : ℕ) := {s : Finset I // s.card = k}

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {K : Type} [CommRing K]

def idx (s : Pick I k) : Fin k → I := fun i => (s.val.equivFinOfCardEq s.property |>.symm i).val

omit [DecidableEq I] in
theorem idx_inj (s : Pick I k) : Injective (idx s) :=
  Subtype.val_injective.comp (s.val.equivFinOfCardEq s.property).symm.injective

theorem idx_set (s : Pick I k) : univ.image (idx s) = s.val := by
  ext i
  rw [mem_image]
  constructor
  · rintro ⟨j,_,rfl⟩
    exact ((s.val.equivFinOfCardEq s.property).symm j).property
  · intro hi
    refine ⟨s.val.equivFinOfCardEq s.property ⟨i,hi⟩,mem_univ _,?_⟩
    simp [idx]

private theorem idx_perm (s : Pick I k) (σ : Equiv.Perm (Fin k)) :
    univ.image (idx s ∘ σ) = s.val := by
  rw [← Finset.image_image,show univ.image σ = univ from Finset.image_univ_of_surjective σ.surjective,idx_set]

private theorem perm_injective : Injective
    (fun t : Pick I k × Equiv.Perm (Fin k) => idx t.1 ∘ t.2) := by
  rintro ⟨s,σ⟩ ⟨t,τ⟩ he
  change idx s ∘ σ = idx t ∘ τ at he
  have hst : s = t := Subtype.ext (by rw [← idx_perm s σ,← idx_perm t τ,he])
  subst t
  have hστ : σ = τ := Equiv.ext fun i => idx_inj s (congrFun he i)
  rw [hστ]

private theorem perm_exhaust {f : Fin k → I} (hf : Injective f) :
    ∃ t : Pick I k × Equiv.Perm (Fin k), idx t.1 ∘ t.2 = f := by
  let s : Pick I k := ⟨univ.image f,by rw [card_image_of_injective _ hf]; simp⟩
  have h (i : Fin k) : ∃ j, idx s j = f i := by
    have hm : f i ∈ s.val := mem_image_of_mem f (mem_univ _)
    rw [← idx_set s,mem_image] at hm
    obtain ⟨j,_,hj⟩ := hm
    exact ⟨j,hj⟩
  choose g hg using h
  have hgi : Injective g := fun i j he => hf (by rw [← hg i,← hg j,he])
  exact ⟨⟨s,Equiv.ofBijective g (Finite.injective_iff_bijective.mp hgi)⟩, funext hg⟩

theorem cauchy_binet (A : Matrix (Fin k) I K) (B : Matrix I (Fin k) K) :
    (A * B).det = ∑ s : Pick I k, (A.submatrix id (idx s)).det *
      (B.submatrix (idx s) id).det := by
  let f := fun t : Fin k → I => (A.submatrix id t).det * ∏ i, B (t i) i
  have hdet : (A * B).det = ∑ t : Fin k → I, f t := by
    rw [Matrix.det_apply']
    simp only [Matrix.mul_apply,Fintype.prod_sum,Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    unfold f
    rw [Matrix.det_apply',sum_mul]
    refine sum_congr rfl fun σ _ => ?_
    rw [prod_mul_distrib,← mul_assoc]
    rfl
  rw [hdet, ← Fintype.sum_subset (s := univ.filter Injective) (f := f) (by
    intro t ht
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra hn
    unfold Function.Injective at hn
    push Not at hn
    obtain ⟨i,j,he,hne⟩ := hn
    have hzero : (A.submatrix id t).det = 0 :=
      Matrix.det_zero_of_column_eq hne fun u => by simp [he]
    exact ht (by simp [f,hzero]))]
  symm
  calc
    _ = ∑ s : Pick I k, ∑ σ : Equiv.Perm (Fin k), f (idx s ∘ σ) := by
      refine sum_congr rfl fun s _ => ?_
      rw [Matrix.det_apply' (B.submatrix (idx s) id), Finset.mul_sum]
      refine sum_congr rfl fun σ _ => ?_
      have he : (A.submatrix id (idx s ∘ σ)).det =
          ((Equiv.Perm.sign σ : ℤ) : K) * (A.submatrix id (idx s)).det :=
        Matrix.det_permute' σ (A.submatrix id (idx s))
      unfold f
      rw [he]
      simp only [Matrix.submatrix_apply,id_eq,Function.comp_apply]
      ring
    _ = _ := by
      rw [← Fintype.sum_prod_type']
      refine sum_bij (fun t _ => idx t.1 ∘ t.2) ?_ ?_ ?_ (fun _ _ => rfl)
      · exact fun t _ => mem_filter.mpr ⟨mem_univ _, (idx_inj t.1).comp t.2.injective⟩
      · exact fun _ _ _ _ h => perm_injective h
      · intro t ht
        obtain ⟨v,hv⟩ := perm_exhaust (mem_filter.mp ht).2
        exact ⟨v,mem_univ _,hv⟩

def compound (k : ℕ) (M : Matrix I I K) : Matrix (Pick I k) (Pick I k) K :=
  Matrix.of fun s t => (M.submatrix (idx s) (idx t)).det

theorem compound_mul (k : ℕ) (M N : Matrix I I K) :
    compound k (M * N) = compound k M * compound k N := by
  ext s t
  rw [Matrix.mul_apply]
  exact cauchy_binet (M.submatrix (idx s) id) (N.submatrix id (idx t))

def pickCol (s t : Pick I k) (j : I) : I :=
  if h : j ∈ s.val then idx t (s.val.equivFinOfCardEq s.property ⟨j,h⟩) else j

theorem pickCol_idx (s t : Pick I k) (i : Fin k) : pickCol s t (idx s i) = idx t i := by
  have h : idx s i ∈ s.val := ((s.val.equivFinOfCardEq s.property).symm i).property
  rw [pickCol,dite_eq_left h]
  change idx t ((s.val.equivFinOfCardEq s.property) ((s.val.equivFinOfCardEq s.property).symm i)) = _
  rw [Equiv.apply_symm_apply]

theorem pickCol_self (s : Pick I k) (j : I) : pickCol s s j = j := by
  by_cases h : j ∈ s.val
  · rw [pickCol,dite_eq_left h]
    simp [idx]
  · rw [pickCol,dite_eq_right h]

def swapColumns (U D : Matrix I I K) (s t : Pick I k) : Matrix I I K :=
  Matrix.of fun i j => if j ∈ s.val then D i (pickCol s t j) else U i j

def mixed (k : ℕ) (U D : Matrix I I K) : Matrix (Pick I k) (Pick I k) K :=
  Matrix.of fun s t => (swapColumns U D s t).det

theorem swap_left (A U D : Matrix I I K) (s t : Pick I k) :
    swapColumns (A * U) (A * D) s t = A * swapColumns U D s t := by
  ext i j
  by_cases h : j ∈ s.val <;> simp [swapColumns,Matrix.mul_apply,h]

theorem mixed_left (k : ℕ) (A U D : Matrix I I K) :
    mixed k (A * U) (A * D) = A.det • mixed k U D := by
  ext i j
  simp [mixed,swap_left,Matrix.det_mul]

theorem mixed_one (k : ℕ) (M : Matrix I I K) : mixed k 1 M = compound k M := by
  ext s t
  let B := (M.submatrix id (pickCol s t))ᵀ
  have he : (swapColumns (1 : Matrix I I K) M s t)ᵀ =
      Matrix.of (s.val.piecewise B.row (Matrix.row 1)) := by
    ext i j
    by_cases hi : i ∈ s.val <;> simp [swapColumns,B,Finset.piecewise,hi,Matrix.one_apply,eq_comm]
  change (swapColumns 1 M s t).det = (M.submatrix (idx s) (idx t)).det
  rw [← Matrix.det_transpose,he,det_piecewise_one_eq_submatrix_det,
    ← Matrix.det_submatrix_equiv_self (s.val.equivFinOfCardEq s.property).symm,
    ← Matrix.det_transpose (M.submatrix (idx s) (idx t))]
  congr 1
  ext i j
  change M (idx s j) (pickCol s t (idx s i)) = M (idx s j) (idx t i)
  rw [pickCol_idx]

theorem mixed_mul (k : ℕ) (U M : Matrix I I K) :
    mixed k U (U * M) = U.det • compound k M := by
  simpa only [mul_one,mixed_one] using mixed_left k U 1 M

theorem det_sub_mixed (U D : Matrix I I K) :
    (U - D).det = ∑ k ∈ range (Fintype.card I + 1), (-1:K)^k * (mixed k U D).trace := by
  let C (s : Finset I) := Matrix.of (s.piecewise Dᵀ.row Uᵀ.row)
  have hsum : (U-D).det = ∑ s : Finset I, (-1:K)^s.card * (C s).det := by
    rw [← Matrix.det_transpose,Matrix.transpose_sub,sub_eq_neg_add]
    let A := (Matrix.detRowAlternating : (I → K) [⋀^I]→ₗ[K] K)
    change A ((fun i => (-Dᵀ) i) + (fun i => Uᵀ i)) = _
    rw [A.map_add_univ]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h : s.piecewise (fun i => (-Dᵀ) i) (fun i => Uᵀ i) =
        fun i => (if i ∈ s then (-1:K) else 1) • (C s).row i := by
      funext i j
      by_cases hi : i ∈ s <;> simp [C,Finset.piecewise,hi]
    rw [h,A.map_smul_univ]
    simp only [Finset.prod_ite_mem,Finset.univ_inter,Finset.prod_const,smul_eq_mul]
    rfl
  rw [hsum, ← Finset.sum_fiberwise_of_maps_to (g := fun s : Finset I => s.card)
    (t := range (Fintype.card I + 1)) (fun s _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_univ s)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_subtype _ (fun s => show s ∈ univ.filter (fun s : Finset I => s.card = k) ↔
    s.card = k by simp), Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have he : C s.val = (swapColumns U D s s)ᵀ := by
    ext i j
    by_cases hi : i ∈ s.val <;> simp [C,swapColumns,pickCol_self,Finset.piecewise,hi]
  rw [s.property,he,Matrix.det_transpose]
  rfl

theorem mixed_factor {U D : Matrix I I K} (hu : IsUnit U.det) (k : ℕ) :
    mixed k U D = U.det • compound k (U⁻¹ * D) := by
  have h := mixed_mul k U (U⁻¹ * D)
  rwa [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, one_mul] at h

/-- Composition in opposite orders on pullbacks and on mixed columns. -/
theorem mixed_comp {U D V E W : Matrix I I K} (hu : IsUnit U.det)
    (hv : IsUnit V.det) (he : U * E = W * U) (k : ℕ) :
    mixed k V E * mixed k U D = mixed k (U * V) (W * D) := by
  have huw : E * U⁻¹ = U⁻¹ * W := by
    calc
      _ = U⁻¹ * (U * E) * U⁻¹ := by
        rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,one_mul]
      _ = _ := by rw [he,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hu,mul_one]
  have hh : IsUnit (U*V).det := by rw [Matrix.det_mul]; exact hu.mul hv
  rw [mixed_factor hv, mixed_factor hu, mixed_factor hh, Matrix.det_mul,
      Matrix.mul_inv_rev, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_comm (Matrix.det V), ← compound_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc E, huw, Matrix.mul_assoc]

end RootTransfer
