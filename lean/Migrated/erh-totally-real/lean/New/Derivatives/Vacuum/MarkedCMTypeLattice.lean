import Lib.CM.Colmez.DegreeBaseChange
import New.Derivatives.Vacuum.MarkedCotangentHeight
import New.Derivatives.Vacuum.YuanZhangDiscriminant
import New.Derivatives.Vacuum.CubicalSteinitz

/-!
# Canonical CM-Type Eigenline Lattice, Dual Lie-Lattice Index, & Unconditional `h_idx` Discharge

This file is owned by `carbon-21` (Team CONJUGATE DATUM / EF-PLAN-001 LANE HEIGHTS, receiver
`carbon-5`). It proves unconditionally for **EVERY** totally real number field `k`, **EVERY**
`P : New.Parameters k`, **EVERY** stage `s : ℕ`, and **EVERY** finite Galois extension
`L : IntermediateField ℚ ℂ` containing `Φ τ (P.E s)` (`∀ τ x, Φ τ x ∈ L`) that the canonical
`𝓞 (P.E s)`-eigenline lattice `cmTypeOrderLattice P s L` and its dual `cmTypeDualLattice P s L`
— as well as ANY finitely generated `𝓞 L`-Lie lattice `L_lie ≥ 𝓞_L^{P.Φ s}` whose cotangent dual
`dualLattice L_lie` is locally cyclic over `cmTypeOrderLattice P s L` with coordinatewise primitive
projections — satisfy the exact `h_idx` identity `(M3)` of `erh-14`'s `FaltingsHeightMarked`:

  `2 * Real.log [L_lie : 𝓞_L^{P.Φ s}] / [L : ℚ] = (1/2) log |discr (P.E s)| - ([P.E s : P.F]/2) log(|discr k| * P.d)`.

## Architecture
1. **§1. Universal alternant divisibility, Dedekind `detIdeal`, & duality index equality:**
   * `det_of_row_sum` & `vandermonde_det_dvd_alternant`: over any `[CommRing R]`,
     `(Matrix.vandermonde z).det ∣ (Matrix.of fun i j ↦ z j ^ a i).det`.
   * `stdBasisLattice`, `detIdeal`, `dualLattice`: for any full-rank `𝓞 L`-lattice
     `M ≤ stdBasisLattice L ι`, proves `(detIdeal M).absNorm = [stdBasisLattice L ι : M]` and
     `[dualLattice M : stdBasisLattice L ι] = [stdBasisLattice L ι : M]` via free-matrix
     `AddSubgroup.relIndex_eq_natAbs_det` + CRT + Cramer's rule `Matrix.adjugate_mul`.
2. **§2. Double-dual reflexivity & locally-cyclic diagonal-unit index invariance:**
   * `dualLattice_dualLattice`, `dualLattice_dualLattice_of_fg`, `LocallyDiagUnitEquiv`,
     `detIdeal_eq_of_locally_diag_unit`, and `relIndex_eq_of_dual_locally_diag_unit`.
3. **§3. Master Subset Local Determinant Theorem, Steinitz-CRT Relative Discriminant, & Unconditional General-`k` `h_idx`:**
   * `primeOfAlgHom`, `subsetOrderLattice`, `norm_detIdeal_subsetOrderLattice_eq`,
     `exists_local_ringOfIntegers_basis_over_F`, `sum_log_norm_relFiber_eq`,
     `two_mul_log_relIndex_cmTypeDualLattice_div_eq_stageDiscrCorrection`, and
     `two_mul_log_relIndex_div_eq_stageDiscrCorrection_of_locallyCyclic`.
-/

noncomputable section

namespace ERH.MarkedCMTypeLattice

open New NumberField InfinitePlace RingOfIntegers Ideal Finset Fintype Complex Real
  Matrix Submodule

/-! ## §1. Universal Alternant Divisibility, Dedekind `detIdeal`, & Duality Index Equality -/

section Alternant

/-- Row-wise multilinearity of `Matrix.det` for finite sums along each row. -/
lemma det_of_row_sum {R : Type*} [CommRing R] {m : ℕ}
    (s : Fin m → Finset ℕ) (c : Fin m → ℕ → R) (v : ℕ → Fin m → R) :
    (Matrix.of fun r j : Fin m ↦ ∑ t ∈ s r, c r t * v t j).det =
      ∑ f ∈ Fintype.piFinset s,
        (∏ r : Fin m, c r (f r)) * (Matrix.of fun r j : Fin m ↦ v (f r) j).det := by
  classical
  simp only [Matrix.det_apply, Matrix.of_apply]
  have hrow (σ : Equiv.Perm (Fin m)) :
      Equiv.Perm.sign σ • ∏ i : Fin m, ∑ t ∈ s (σ i), c (σ i) t * v t i =
        ∑ f ∈ Fintype.piFinset s,
          Equiv.Perm.sign σ • ((∏ r : Fin m, c r (f r)) * ∏ i : Fin m, v (f (σ i)) i) := by
    have hpi :
        ∏ i : Fin m, ∑ t ∈ s (σ i), c (σ i) t * v t i =
          ∑ g ∈ Fintype.piFinset (s ∘ σ), ∏ i : Fin m, c (σ i) (g i) * v (g i) i :=
      Finset.prod_univ_sum _ _
    rw [hpi, Finset.smul_sum]
    refine Finset.sum_bij (fun g _ ↦ fun r ↦ g (σ.symm r))
      (fun g hg ↦ Fintype.mem_piFinset.2 fun r ↦ by
        have h := Fintype.mem_piFinset.1 hg (σ.symm r)
        simpa using h)
      (fun g₁ _ g₂ _ h ↦ funext fun i ↦ by
        have hi := congrFun h (σ i)
        simpa using hi)
      (fun f hf ↦ ⟨fun i ↦ f (σ i),
        Fintype.mem_piFinset.2 fun i ↦ Fintype.mem_piFinset.1 hf (σ i),
        funext fun r ↦ by simp⟩)
      (fun g _ ↦ ?_)
    congr 1
    rw [Finset.prod_mul_distrib]
    congr 1
    · calc ∏ i : Fin m, c (σ i) (g i)
          = ∏ i : Fin m, c (σ i) (g (σ.symm (σ i))) :=
              Finset.prod_congr rfl fun i _ ↦ by simp
        _ = ∏ r : Fin m, c r (g (σ.symm r)) :=
              Equiv.prod_comp σ (fun r ↦ c r (g (σ.symm r)))
    · exact Finset.prod_congr rfl fun i _ ↦ by simp
  rw [Finset.sum_congr rfl fun σ _ ↦ hrow σ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  ring

/-- **Universal alternant divisibility over any commutative ring `R`:**
for every `m : ℕ`, every exponent vector `a : Fin m → ℕ`, and every `z : Fin m → R`,
`(Matrix.vandermonde z).det ∣ (Matrix.of fun i j : Fin m ↦ z j ^ a i).det`. -/
theorem vandermonde_det_dvd_alternant {R : Type*} [CommRing R] :
    ∀ (m : ℕ) (a : Fin m → ℕ) (z : Fin m → R),
      (Matrix.vandermonde z).det ∣ (Matrix.of fun i j : Fin m ↦ z j ^ a i).det
  | 0, _, _ => by simp
  | m + 1, a, z => by
    classical
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) R := Matrix.of fun i j ↦ z j ^ a i
    let U : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
      Matrix.of fun k l ↦ if k = l then 1 else if k = 0 then -1 else 0
    have hU_tri : U.BlockTriangular id := by
      intro i j hij
      dsimp only [id, U, Matrix.of_apply]
      have hne : i ≠ j := ne_of_gt hij
      have hi0 : i ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le j) hij)
      simp [hne, hi0]
    have hU_det : U.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular hU_tri]
      exact Finset.prod_eq_one fun i _ ↦ by simp [U]
    let M' : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
      Matrix.of fun i j ↦
        Fin.cases (z 0 ^ a i)
          (fun j' ↦ ∑ t ∈ Finset.range (a i), z 0 ^ (a i - 1 - t) * z j'.succ ^ t) j
    let D : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
      Matrix.diagonal (Fin.cons 1 fun j' : Fin m ↦ z j'.succ - z 0)
    have hMU_eq : M * U = M' * D := by
      ext i j
      rw [Matrix.mul_apply, Matrix.mul_diagonal]
      refine Fin.cases ?_ (fun j' ↦ ?_) j
      · rw [Finset.sum_eq_single (0 : Fin (m + 1))]
        · simp [M, U, M']
        · intro k _ hk
          simp [U, hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have h0ne : (0 : Fin (m + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
        rw [Finset.sum_eq_add (0 : Fin (m + 1)) j'.succ h0ne]
        · simp only [M, U, M', Matrix.of_apply, Fin.cases_succ, Fin.cons_succ, h0ne, ↓reduceIte,
            mul_neg, mul_one]
          have hgeom := geom_sum₂_mul (z j'.succ) (z 0) (a i)
          have hsub : z j'.succ ^ a i - z 0 ^ a i =
              (∑ t ∈ Finset.range (a i), z 0 ^ (a i - 1 - t) * z j'.succ ^ t) * (z j'.succ - z 0) := by
            rw [← hgeom]
            congr 1
            refine Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
          linear_combination hsub
        · intro k hk hkne
          simp [U, hkne]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro h; exact absurd (Finset.mem_univ _) h
    have hM_det : M.det = M'.det * ∏ j' : Fin m, (z j'.succ - z 0) := by
      have h1 : (M * U).det = (M' * D).det := congrArg Matrix.det hMU_eq
      rw [Matrix.det_mul, hU_det, mul_one, Matrix.det_mul, Matrix.det_diagonal,
        Fin.prod_univ_succ, Fin.cons_zero, one_mul] at h1
      simpa [D] using h1
    -- Expand `M'.det` along column 0 and apply IH to each `m × m` minor via `det_of_row_sum`.
    have hM'_dvd : (Matrix.vandermonde (z ∘ Fin.succ)).det ∣ M'.det := by
      rw [Matrix.det_succ_column_zero M']
      refine Finset.dvd_sum fun i _ ↦ ?_
      refine dvd_mul_of_dvd_right ?_ _
      have hsub_eq :
          M'.submatrix i.succAbove Fin.succ =
            Matrix.of fun r j' : Fin m ↦
              ∑ t ∈ Finset.range (a (i.succAbove r)),
                z 0 ^ (a (i.succAbove r) - 1 - t) * (z ∘ Fin.succ) j' ^ t := by
        ext r j'
        simp [M']
      rw [hsub_eq, det_of_row_sum]
      refine Finset.dvd_sum fun f _ ↦ ?_
      exact dvd_mul_of_dvd_right (vandermonde_det_dvd_alternant m f (z ∘ Fin.succ)) _
    have hv_eq :
        (Matrix.vandermonde z).det =
          (Matrix.vandermonde (z ∘ Fin.succ)).det * ∏ j' : Fin m, (z j'.succ - z 0) := by
      rw [Matrix.det_vandermonde, Matrix.det_vandermonde, Fin.prod_univ_succ, mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        refine (Finset.prod_bij (fun k _ ↦ k.succ)
          (fun k hk ↦ Finset.mem_Ioi.2 (Fin.succ_lt_succ_iff.2 (Finset.mem_Ioi.1 hk)))
          (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
          (fun b hb ↦ by
            have hb_ne : b ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) (Finset.mem_Ioi.1 hb))
            obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.2 hb_ne
            exact ⟨k', Finset.mem_Ioi.2 (Fin.succ_lt_succ_iff.1 (Finset.mem_Ioi.1 hb)), rfl⟩)
          (fun _ _ ↦ rfl)).symm
      · refine (Finset.prod_bij (fun j _ ↦ j.succ)
          (fun j _ ↦ Finset.mem_Ioi.2 (Fin.succ_pos j))
          (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
          (fun b hb ↦ by
            have hb_ne : b ≠ 0 := ne_of_gt (Finset.mem_Ioi.1 hb)
            obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 hb_ne
            exact ⟨j', Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)).symm
    rw [hM_det, hv_eq]
    exact mul_dvd_mul_right hM'_dvd _

end Alternant

section DedekindLatticeIndex

open scoped Classical

/-- The standard free `𝓞 L`-lattice `𝓞_L^ι ≤ (ι → L)`, definitionally matching
`FaltingsHeightMarked.lean` and `YuanZhangMarkedBridge.lean`. -/
def stdBasisLattice (L : Type) [Field L] [NumberField L] (ι : Type) [Fintype ι] [DecidableEq ι] :
    Submodule (𝓞 L) (ι → L) :=
  Submodule.span (𝓞 L) (Set.range fun i : ι ↦ (Pi.single i 1 : ι → L))

lemma mem_stdBasisLattice_iff {L : Type} [Field L] [NumberField L]
    {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → L) :
    v ∈ stdBasisLattice L ι ↔ ∀ i : ι, v i ∈ integralClosure ℤ L := by
  constructor
  · intro hv
    refine Submodule.span_induction ?_ (fun _ ↦ zero_mem _)
      (fun x y _ _ hx hy i ↦ add_mem (hx i) (hy i))
      (fun a x _ hx i ↦ by
        change (a : L) * x i ∈ integralClosure ℤ L
        exact mul_mem a.2 (hx i)) hv
    rintro _ ⟨j, rfl⟩ i
    by_cases h : i = j
    · subst h; simp [one_mem]
    · simp [Pi.single_eq_of_ne h, zero_mem]
  · intro hv
    have hsum : v = ∑ i : ι, (⟨v i, hv i⟩ : 𝓞 L) • (Pi.single i 1 : ι → L) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply, Algebra.smul_def]
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Canonical `𝓞 L`-linear equivalence `(ι → 𝓞 L) ≃ₗ[𝓞 L] stdBasisLattice L ι`. -/
def stdBasisLatticeEquiv (L : Type) [Field L] [NumberField L]
    (ι : Type) [Fintype ι] [DecidableEq ι] :
    (ι → 𝓞 L) ≃ₗ[𝓞 L] stdBasisLattice L ι where
  toFun x := ⟨fun i ↦ (x i : L), (mem_stdBasisLattice_iff _).2 fun i ↦ (x i).2⟩
  invFun v i := ⟨v.1 i, (mem_stdBasisLattice_iff _).1 v.2 i⟩
  left_inv _ := funext fun _ ↦ Subtype.ext rfl
  right_inv _ := Subtype.ext (funext fun _ ↦ rfl)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ rfl)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ rfl)

/-- **Free `𝓞 L`-submodule index = `Ideal.absNorm (Ideal.span {A.det})`:**
for any number field `L` and any `A : Matrix ι ι (𝓞 L)` with `A.det ≠ 0`, the additive index of the
row-span of `A` in `stdBasisLattice L ι` equals `(Ideal.span {A.det}).absNorm`. -/
theorem relIndex_span_matrix_rows_eq_absNorm_det
    {L : Type} [Field L] [NumberField L] {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (𝓞 L)) (hdet : A.det ≠ 0) :
    (Submodule.span (𝓞 L) (Set.range fun r : ι ↦ fun c : ι ↦ (A r c : L))).toAddSubgroup.relIndex
        (stdBasisLattice L ι).toAddSubgroup =
      (Ideal.span {A.det}).absNorm := by
  let bL := NumberField.RingOfIntegers.basis L
  let bLQ : Module.Basis (Module.Free.ChooseBasisIndex ℤ (𝓞 L)) ℚ L := NumberField.integralBasis L
  let κ := Module.Free.ChooseBasisIndex ℤ (𝓞 L)
  -- Express `stdBasisLattice L ι` and the row-span of `A` inside `ι → 𝓞 L` via `stdBasisLatticeEquiv`.
  let S : Submodule (𝓞 L) (ι → 𝓞 L) :=
    Submodule.span (𝓞 L) (Set.range fun r : ι ↦ fun c : ι ↦ A r c)
  have h_map : S.map (stdBasisLatticeEquiv L ι).toLinearMap =
      (Submodule.span (𝓞 L) (Set.range fun r : ι ↦ fun c : ι ↦ (A r c : L))).comap
        (stdBasisLattice L ι).subtype := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      exact Submodule.subset_span ⟨r, rfl⟩
    · intro x hx
      have hx' : (x : ι → L) ∈ Submodule.span (𝓞 L) (Set.range fun r : ι ↦ fun c : ι ↦ (A r c : L)) := hx
      have h_eq :
          Submodule.span (𝓞 L) (Set.range fun r : ι ↦ fun c : ι ↦ (A r c : L)) =
            S.map ((stdBasisLattice L ι).subtype.comp (stdBasisLatticeEquiv L ι).toLinearMap) := by
        rw [Submodule.map_span]
        congr 1
        ext y
        simp only [Set.mem_range, Set.mem_image, LinearMap.comp_apply, Submodule.coe_subtype]
        constructor
        · rintro ⟨r, rfl⟩; exact ⟨fun c ↦ A r c, ⟨r, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨r, rfl⟩, rfl⟩; exact ⟨r, rfl⟩
      rw [h_eq] at hx'
      obtain ⟨y, hyS, hyx⟩ := hx'
      exact ⟨y, hyS, Subtype.ext hyx⟩
  have hle : Submodule.span (𝓞 L) (Set.range fun r : ι ↦ fun c : ι ↦ (A r c : L)) ≤
      stdBasisLattice L ι := by
    rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    exact (mem_stdBasisLattice_iff _).2 fun c ↦ (A r c).2
  have hrel_eq :
      (Submodule.span (𝓞 L) (Set.range fun r : ι ↦ fun c : ι ↦ (A r c : L))).toAddSubgroup.relIndex
          (stdBasisLattice L ι).toAddSubgroup = S.toAddSubgroup.index := by
    have h1 := AddSubgroup.relIndex_comap
      (Submodule.span (𝓞 L) (Set.range fun r : ι ↦ fun c : ι ↦ (A r c : L))).toAddSubgroup
      (stdBasisLattice L ι).subtype.toAddMonoidHom ⊤
    have hrange : (⊤ : AddSubgroup (stdBasisLattice L ι)).map (stdBasisLattice L ι).subtype.toAddMonoidHom =
        (stdBasisLattice L ι).toAddSubgroup := by
      ext x; simp
    rw [hrange, AddSubgroup.relIndex_top_right] at h1
    have h2 : S.toAddSubgroup.index =
        (S.map (stdBasisLatticeEquiv L ι).toLinearMap).toAddSubgroup.index := by
      rw [← AddSubgroup.relIndex_top_right, ← AddSubgroup.relIndex_top_right]
      have htop : (⊤ : AddSubgroup (stdBasisLattice L ι)) =
          (⊤ : AddSubgroup (ι → 𝓞 L)).map (stdBasisLatticeEquiv L ι).toAddEquiv.toAddMonoidHom := by
        ext x
        exact ⟨fun _ ↦ ⟨(stdBasisLatticeEquiv L ι).symm x, trivial, (stdBasisLatticeEquiv L ι).apply_symm_apply x⟩,
          fun _ ↦ trivial⟩
      rw [htop]
      exact (AddSubgroup.relIndex_map_map_of_injective S.toAddSubgroup ⊤
        (stdBasisLatticeEquiv L ι).injective).symm
    rw [h2, h_map]
    exact h1.symm
  rw [hrel_eq]
  -- Build the `ℤ`-basis `bTop` of `ι → 𝓞 L` and `bS` of `S`.
  let bTop : Module.Basis (ι × κ) ℤ (ι → 𝓞 L) :=
    (Pi.basis fun _ : ι ↦ bL).reindex (Equiv.sigmaEquivProd ι κ)
  let rowMap : (ι → 𝓞 L) →ₗ[ℤ] (ι → 𝓞 L) :=
    { toFun := fun v c ↦ ∑ r : ι, v r * A r c
      map_add' := fun u v ↦ funext fun c ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun n v ↦ funext fun c ↦ by
        simp [zsmul_eq_mul, Finset.mul_sum, mul_assoc] }
  have hrow_inj : Function.Injective rowMap := by
    intro u v h
    have h0 : rowMap (u - v) = 0 := by rw [map_sub, h, sub_self]
    have h_vec : (A.map (algebraMap (𝓞 L) L)).vecMul (fun r ↦ (u r - v r : L)) = 0 := by
      ext c
      simpa [rowMap, Matrix.vecMul, dotProduct] using congrArg ((↑) : 𝓞 L → L) (congrFun h0 c)
    have hdetL : (A.map (algebraMap (𝓞 L) L)).det ≠ 0 := by
      change ((algebraMap (𝓞 L) L).mapMatrix A).det ≠ 0
      rw [← RingHom.map_det (algebraMap (𝓞 L) L) A]
      exact (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 hdet
    have huv := Matrix.eq_zero_of_vecMul_eq_zero hdetL h_vec
    funext r
    have hr := congrFun huv r
    exact sub_eq_zero.1 (RingOfIntegers.ext hr)
  have hS_eq_range : S.toAddSubgroup = rowMap.toAddMonoidHom.range := by
    ext y
    change y ∈ S ↔ ∃ v : ι → 𝓞 L, rowMap v = y
    constructor
    · intro hy
      refine Submodule.span_induction ?_ ⟨0, map_zero _⟩
        (fun a b _ _ ⟨u, hu⟩ ⟨v, hv⟩ ↦ ⟨u + v, by rw [map_add, hu, hv]⟩)
        (fun c a _ ⟨u, hu⟩ ↦ ⟨c • u, funext fun j ↦ by
          change ∑ r, (c * u r) * A r j = c * a j
          rw [← hu]; simp [rowMap, Finset.mul_sum, mul_assoc]⟩) hy
      rintro _ ⟨r, rfl⟩
      exact ⟨Pi.single r 1, funext fun c ↦ by simp [rowMap, Pi.single_apply]⟩
    · rintro ⟨v, rfl⟩
      have h_eq : rowMap v = ∑ r : ι, v r • (fun c ↦ A r c) := by
        ext c; simp [rowMap, Finset.sum_apply, smul_eq_mul]
      rw [h_eq]
      exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  let bS_vec : ι × κ → (ι → 𝓞 L) := fun p ↦ rowMap (bTop p)
  have hbS_li : LinearIndependent ℤ bS_vec := bTop.linearIndependent.map' rowMap (LinearMap.ker_eq_bot.2 hrow_inj)
  have hbS_span : Submodule.span ℤ (Set.range bS_vec) = S.toAddSubgroup.toIntSubmodule := by
    rw [hS_eq_range]
    ext y
    change y ∈ Submodule.span ℤ (Set.range (rowMap ∘ bTop)) ↔ ∃ v, rowMap v = y
    rw [Set.range_comp, ← Submodule.map_span, bTop.span_eq]
    simp
  let bS : Module.Basis (ι × κ) ℤ S.toAddSubgroup.toIntSubmodule :=
    (Module.Basis.span hbS_li).map (LinearEquiv.ofEq _ _ hbS_span)
  let bTop' : Module.Basis (ι × κ) ℤ (⊤ : AddSubgroup (ι → 𝓞 L)).toIntSubmodule :=
    bTop.map (LinearEquiv.ofTop (⊤ : AddSubgroup (ι → 𝓞 L)).toIntSubmodule rfl).symm
  have h_idx := AddSubgroup.relIndex_eq_natAbs_det S.toAddSubgroup ⊤ le_top bS bTop'
  rw [AddSubgroup.relIndex_top_right, Module.Basis.det_apply] at h_idx
  -- Identify `bTop'.toMatrix (Subtype.val ∘ bS)` as `LinearMap.toMatrix bTop bTop rowMap`.
  have hmat_eq : bTop'.toMatrix (fun p ↦ ⟨(bS p : ι → 𝓞 L), trivial⟩) =
      LinearMap.toMatrix bTop bTop rowMap := by
    ext p q
    simp only [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply, bTop', bS,
      Module.Basis.map_repr, LinearEquiv.symm_symm, Module.Basis.map_apply]
    have hspan : ((Module.Basis.span hbS_li q : Submodule.span ℤ (Set.range bS_vec)) : ι → 𝓞 L) =
        rowMap (bTop q) := congrArg Subtype.val (Module.Basis.span_apply hbS_li q)
    change bTop.repr ((Module.Basis.span hbS_li q : Submodule.span ℤ (Set.range bS_vec)) : ι → 𝓞 L) p =
      bTop.repr (rowMap (bTop q)) p
    rw [hspan]
  -- Compute `(LinearMap.toMatrix bTop bTop rowMap).det = Algebra.norm ℤ A.det` via embeddings into `ℂ`.
  have hdet_eq : (LinearMap.toMatrix bTop bTop rowMap).det = Algebra.norm ℤ A.det := by
    have hcard_κ : Fintype.card κ = Fintype.card (L →ₐ[ℚ] ℂ) := by
      rw [← Module.finrank_eq_card_basis bLQ, AlgHom.card ℚ L ℂ]
    let eL : κ ≃ (L →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq hcard_κ
    let ML : Matrix κ κ ℂ := Algebra.embeddingsMatrixReindex ℚ ℂ bLQ eL
    have hML_det_ne : ML.det ≠ 0 := by
      have hdisc := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ bLQ eL
      have hd_ne : (algebraMap ℚ ℂ) (Algebra.discr ℚ bLQ) ≠ 0 := by
        rw [map_ne_zero_iff _ (algebraMap ℚ ℂ).injective]
        have h1 : (NumberField.discr L : ℚ) = Algebra.discr ℚ bLQ :=
          (Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) L bL).symm
        rw [← h1]
        exact Int.cast_ne_zero.2 (NumberField.discr_ne_zero L)
      intro h0; rw [h0, zero_pow two_ne_zero] at hdisc; exact hd_ne hdisc
    let E : Matrix (ι × κ) (ι × κ) ℂ :=
      Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) ML
    have hE_det_ne : E.det ≠ 0 := by
      rw [Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul]
      exact pow_ne_zero _ hML_det_ne
    let M_int : Matrix (ι × κ) (ι × κ) ℤ := LinearMap.toMatrix bTop bTop rowMap
    -- Show `Eᵀ * M_int = B_blk * Eᵀ`? Directly check `(M_int.map (Int.castRingHom ℂ)).transpose * E = E * B_blkᵀ`!
    have hconj :
        (M_int.map (Int.castRingHom ℂ)).transpose * E =
          E * Matrix.blockDiagonal (fun a : κ ↦ A.map ((eL a).toRingHom.comp (algebraMap (𝓞 L) L))) := by
      ext ⟨r, j⟩ ⟨c, k⟩
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Int.coe_castRingHom,
        E, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.blockDiagonal_apply,
        Fintype.sum_prod_type]
      have hbTop (x : ι) (y : κ) : bTop (x, y) = Pi.single x (bL y) := by
        simp [bTop, Module.Basis.reindex_apply, Equiv.sigmaEquivProd, Pi.basis_apply]
      -- Simplify LHS: `∑ x, ∑ y, (M_int (x, y) (r, j) : ℂ) * (if x = c then ML y k else 0)`.
      have hLHS :
          (∑ x : ι, ∑ y : κ, (M_int (x, y) (r, j) : ℂ) * ((if x = c then (1 : ℂ) else 0) * ML y k)) =
            (eL k) ((rowMap (bTop (r, j)) c : 𝓞 L) : L) := by
        rw [Finset.sum_eq_single c (fun x _ hx ↦ by simp [hx]) (fun h ↦ absurd (Finset.mem_univ c) h)]
        simp only [↓reduceIte, one_mul]
        have hrepr := (bTop.sum_repr (rowMap (bTop (r, j)))).symm
        have hc := congrArg (fun f : ι → 𝓞 L ↦ (eL k) ((f c : 𝓞 L) : L)) hrepr
        simp only [Finset.sum_apply, zsmul_eq_mul, map_sum, Fintype.sum_prod_type] at hc
        rw [hc, Finset.sum_eq_single c]
        · refine Finset.sum_congr rfl fun y _ ↦ ?_
          have htop : (bTop (c, y) c : 𝓞 L) = bL y := by
            rw [hbTop, Pi.single_eq_same]
          have hM : M_int (c, y) (r, j) = bTop.repr (rowMap (bTop (r, j))) (c, y) :=
            LinearMap.toMatrix_apply bTop bTop rowMap (c, y) (r, j)
          have hML : ML y k = (eL k) (bL y : L) := by
            simp [ML, Algebra.embeddingsMatrixReindex, Matrix.reindex_apply, Matrix.submatrix_apply,
              Algebra.embeddingsMatrix_apply, bLQ, bL, NumberField.integralBasis_apply]
          rw [hM, hML]
          change ((bTop.repr (rowMap (bTop (r, j))) (c, y) : ℤ) : ℂ) * (eL k) (bL y : L) =
            (eL k) (algebraMap (𝓞 L) L ((bTop.repr (rowMap (bTop (r, j))) (c, y) : 𝓞 L) * bTop (c, y) c))
          rw [htop, map_mul, map_mul, map_intCast, map_intCast]
        · intro x _ hxc
          refine Finset.sum_eq_zero fun y _ ↦ ?_
          have htop : bTop (x, y) c = 0 := by
            rw [hbTop, Pi.single_eq_of_ne (Ne.symm hxc)]
          simp [htop]
        · intro h; exact absurd (Finset.mem_univ c) h
      -- Simplify RHS: `∑ x, ∑ y, (if r = x then ML j y else 0) * (if y = k then eL k (A x c) else 0)`.
      have hRHS :
          (∑ x : ι, ∑ y : κ, ((if r = x then (1 : ℂ) else 0) * ML j y) *
              if y = k then (eL y) (A x c : L) else 0) =
            (eL k) ((rowMap (bTop (r, j)) c : 𝓞 L) : L) := by
        rw [Finset.sum_eq_single r (fun x _ hx ↦ by simp [hx.symm]) (fun h ↦ absurd (Finset.mem_univ r) h)]
        rw [Finset.sum_eq_single k (fun y _ hy ↦ by simp [hy]) (fun h ↦ absurd (Finset.mem_univ k) h)]
        simp only [↓reduceIte, one_mul]
        have hrow_eval : rowMap (bTop (r, j)) c = bL j * A r c := by
          simp only [rowMap, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finset.sum_eq_single r]
          · rw [hbTop, Pi.single_eq_same]
          · intro x _ hxr
            rw [hbTop, Pi.single_eq_of_ne hxr, zero_mul]
          · intro h; exact absurd (Finset.mem_univ r) h
        have hML : ML j k = (eL k) (bL j : L) := by
          simp [ML, Algebra.embeddingsMatrixReindex, Matrix.reindex_apply, Matrix.submatrix_apply,
            Algebra.embeddingsMatrix_apply, bLQ, bL, NumberField.integralBasis_apply]
        rw [hrow_eval, hML, ← map_mul]
        rfl
      exact hLHS.trans hRHS.symm
    have hdetC := congrArg Matrix.det hconj
    have hM_map : (M_int.map (Int.castRingHom ℂ)).det = (Int.castRingHom ℂ) M_int.det :=
      (RingHom.map_det (Int.castRingHom ℂ) M_int).symm
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hM_map, Matrix.det_blockDiagonal] at hdetC
    have hdet_eqC : (M_int.det : ℂ) = (Algebra.norm ℤ A.det : ℂ) := by
      have hcancel := mul_right_cancel₀ hE_det_ne (hdetC.trans (mul_comm E.det _))
      have hprod_det :
          (∏ a : κ, (A.map ((eL a).toRingHom.comp (algebraMap (𝓞 L) L))).det) =
            (Algebra.norm ℤ A.det : ℂ) := by
        have h1 : ∀ a : κ, (A.map ((eL a).toRingHom.comp (algebraMap (𝓞 L) L))).det =
            (eL a) (A.det : L) := fun a ↦
          (RingHom.map_det ((eL a).toRingHom.comp (algebraMap (𝓞 L) L)) A).symm
        simp_rw [h1]
        rw [Equiv.prod_comp eL (fun φ : L →ₐ[ℚ] ℂ ↦ φ (A.det : L)),
          ← Algebra.norm_eq_prod_embeddings ℚ ℂ (A.det : L), ← Algebra.coe_norm_int A.det]
        simp
      exact hcancel.trans hprod_det
    exact Int.cast_injective (α := ℂ) hdet_eqC
  rw [h_idx, hmat_eq, hdet_eq, Ideal.absNorm_span_singleton]

/-- The determinant ideal `detIdeal M : Ideal (𝓞 L)` generated by all `|ι| × |ι|` determinants of
tuples of elements of `M ≤ stdBasisLattice L ι`. -/
def detIdeal {L : Type} [Field L] [NumberField L] {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Submodule (𝓞 L) (ι → L)) (hM : M ≤ stdBasisLattice L ι) : Ideal (𝓞 L) :=
  Ideal.span (Set.range fun v : ι → M ↦
    (Matrix.of fun r c : ι ↦ (⟨(v r).1 c, (mem_stdBasisLattice_iff _).1 (hM (v r).2) c⟩ : 𝓞 L)).det)

/-- For any nonzero prime ideal `Q` of `𝓞 L` and any prime `p`,
`Q.absNorm.factorization p = if (p : 𝓞 L) ∈ Q then Q.inertiaDeg ℤ else 0`. -/
lemma absNorm_factorization_prime_of_isPrime {L : Type} [Field L] [NumberField L]
    {Q : Ideal (𝓞 L)} (hQ_prime : Q.IsPrime) (hQ_ne : Q ≠ ⊥) {p : ℕ} (hp : p.Prime) :
    Q.absNorm.factorization p = if (p : 𝓞 L) ∈ Q then Q.inertiaDeg ℤ else 0 := by
  have h_mem_abs : (Q.absNorm : 𝓞 L) ∈ Q := Ideal.absNorm_mem Q
  have h_under_ne : Q.under ℤ ≠ ⊥ := by
    intro h0
    have h1 : (Q.absNorm : ℤ) ∈ Q.under ℤ := by
      change ((Q.absNorm : ℤ) : 𝓞 L) ∈ Q; simpa using h_mem_abs
    rw [h0, Ideal.mem_bot] at h1
    exact (Ideal.absNorm_eq_zero_iff.not.2 hQ_ne) (by exact_mod_cast h1)
  obtain ⟨r, hr_prime, hr_eq⟩ : ∃ r : ℕ, r.Prime ∧ Q.under ℤ = Ideal.span {(r : ℤ)} := by
    obtain ⟨z, hz⟩ := IsPrincipalIdealRing.principal (Q.under ℤ)
    have hz_ne : z ≠ 0 := fun h0 ↦ h_under_ne (by rw [hz, h0, Ideal.span_singleton_eq_bot])
    have hz_prime : Prime z := by
      rw [← Ideal.span_singleton_prime hz_ne]
      have h1 : Q.under ℤ = Ideal.span {z} := hz
      rw [← h1]
      exact hQ_prime.comap _
    refine ⟨z.natAbs, Int.prime_iff_natAbs_prime.1 hz_prime, ?_⟩
    rw [hz, Ideal.span_singleton_eq_span_singleton]
    exact Int.associated_natAbs z
  have hQ_lies : Q.LiesOver (Ideal.span {(r : ℤ)}) := ⟨hr_eq.symm⟩
  have hQ_pow : Q.absNorm = r ^ Q.inertiaDeg ℤ := by
    have h1 := Ideal.absNorm_pow_inertiaDeg (Ideal.span {(r : ℤ)}) Q
    have hr_norm : Ideal.absNorm (Ideal.span {(r : ℤ)}) = r := by
      rw [Ideal.absNorm_span_singleton, Algebra.norm_self]; simp
    rw [hr_norm] at h1; exact h1.symm
  rw [hQ_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    hr_prime.factorization, Finsupp.single_apply]
  by_cases hpr : r = p
  · subst hpr
    have hp_mem : (r : 𝓞 L) ∈ Q := by
      have h1 : (r : ℤ) ∈ Q.under ℤ := hr_eq ▸ Ideal.subset_span rfl
      simpa using h1
    simp [hp_mem]
  · have hp_not : (p : 𝓞 L) ∉ Q := by
      intro hp_mem
      have h1 : (p : ℤ) ∈ Ideal.span {(r : ℤ)} :=
        hr_eq ▸ (show (p : ℤ) ∈ Q.under ℤ by simpa using hp_mem)
      have hdvd_rp : r ∣ p := Int.ofNat_dvd.1 (Ideal.mem_span_singleton.1 h1)
      exact hpr ((Nat.prime_dvd_prime_iff_eq hr_prime hp).1 hdvd_rp)
    simp [hpr, hp_not]

/-- Exact `p`-adic valuation of `J.absNorm` for any nonzero ideal `J` of `𝓞 L`. -/
lemma absNorm_factorization_eq_sum_finPlacesAbove {L : Type} [Field L] [NumberField L]
    {J : Ideal (𝓞 L)} (hJ_ne : J ≠ ⊥) {p : ℕ} (hp : p.Prime) :
    J.absNorm.factorization p =
      ∑ q ∈ finPlacesAbove L p, q.asIdeal.inertiaDeg ℤ * multiplicity q.asIdeal J := by
  have h_fac : J.absNorm = ∏ Q ∈ (UniqueFactorizationMonoid.normalizedFactors J).toFinset,
      Q.absNorm ^ Multiset.count Q (UniqueFactorizationMonoid.normalizedFactors J) := by
    have hf := Ideal.prod_normalizedFactors_eq_self hJ_ne
    conv_lhs => rw [← hf, Finset.prod_multiset_count, map_prod]
    exact Finset.prod_congr rfl fun Q _ ↦ map_pow Ideal.absNorm Q _
  rw [h_fac, Nat.factorization_prod (fun Q hQ ↦ pow_ne_zero _ (Ideal.absNorm_eq_zero_iff.not.2
    (fun h0 ↦ by
      rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff hJ_ne] at hQ
      exact hJ_ne (le_bot_iff.1 (h0 ▸ hQ.2)))))]
  change (Finsupp.applyAddHom p) (∑ Q ∈ (UniqueFactorizationMonoid.normalizedFactors J).toFinset, _) = _
  rw [map_sum]
  have hcount_eq (q : FinPlace L) :
      Multiset.count q.asIdeal (UniqueFactorizationMonoid.normalizedFactors J) =
        multiplicity q.asIdeal J := by
    have hfin := FiniteMultiplicity.of_prime_left q.prime hJ_ne
    have hem := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors
      q.prime.irreducible hJ_ne
    rw [hfin.emultiplicity_eq_multiplicity, normalize_eq] at hem
    exact (Nat.cast_injective hem).symm
  calc ∑ Q ∈ (UniqueFactorizationMonoid.normalizedFactors J).toFinset,
          (Q.absNorm ^ Multiset.count Q (UniqueFactorizationMonoid.normalizedFactors J)).factorization p
      = ∑ Q ∈ (UniqueFactorizationMonoid.normalizedFactors J).toFinset,
          Multiset.count Q (UniqueFactorizationMonoid.normalizedFactors J) * Q.absNorm.factorization p := by
          refine Finset.sum_congr rfl fun Q _ ↦ ?_
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    _ = ∑ Q ∈ ((UniqueFactorizationMonoid.normalizedFactors J).toFinset).filter (fun Q ↦ (p : 𝓞 L) ∈ Q),
          Multiset.count Q (UniqueFactorizationMonoid.normalizedFactors J) * Q.inertiaDeg ℤ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun Q hQ ↦ ?_
          have hQ' := (Ideal.mem_normalizedFactors_iff hJ_ne).1 (Multiset.mem_toFinset.1 hQ)
          have hQ_ne : Q ≠ ⊥ := fun h0 ↦ hJ_ne (le_bot_iff.1 (h0 ▸ hQ'.2))
          rw [absNorm_factorization_prime_of_isPrime hQ'.1 hQ_ne hp]
          split_ifs <;> ring
    _ = ∑ q ∈ (finPlacesAbove L p).filter (fun q ↦ q.asIdeal ∈ (UniqueFactorizationMonoid.normalizedFactors J).toFinset),
          q.asIdeal.inertiaDeg ℤ * multiplicity q.asIdeal J := by
          refine Finset.sum_bij
            (fun Q hQ ↦ ⟨Q, ((Ideal.mem_normalizedFactors_iff hJ_ne).1
              (Multiset.mem_toFinset.1 (Finset.mem_filter.1 hQ).1)).1,
              fun h0 ↦ hJ_ne (le_bot_iff.1 (h0 ▸ ((Ideal.mem_normalizedFactors_iff hJ_ne).1
                (Multiset.mem_toFinset.1 (Finset.mem_filter.1 hQ).1)).2))⟩)
            (fun Q hQ ↦ Finset.mem_filter.2
              ⟨(mem_finPlacesAbove_iff hp).2 (Finset.mem_filter.1 hQ).2, (Finset.mem_filter.1 hQ).1⟩)
            (fun _ _ _ _ h ↦ congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal h)
            (fun q hq ↦ ⟨q.asIdeal, Finset.mem_filter.2
              ⟨(Finset.mem_filter.1 hq).2, (mem_finPlacesAbove_iff hp).1 (Finset.mem_filter.1 hq).1⟩,
              IsDedekindDomain.HeightOneSpectrum.ext rfl⟩)
            (fun Q hQ ↦ by
              let q : FinPlace L := ⟨Q, ((Ideal.mem_normalizedFactors_iff hJ_ne).1
                (Multiset.mem_toFinset.1 (Finset.mem_filter.1 hQ).1)).1,
                fun h0 ↦ hJ_ne (le_bot_iff.1 (h0 ▸ ((Ideal.mem_normalizedFactors_iff hJ_ne).1
                  (Multiset.mem_toFinset.1 (Finset.mem_filter.1 hQ).1)).2))⟩
              rw [mul_comm, ← hcount_eq q])
    _ = ∑ q ∈ finPlacesAbove L p, q.asIdeal.inertiaDeg ℤ * multiplicity q.asIdeal J := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot ↦ ?_
          have hzero : Multiset.count q.asIdeal (UniqueFactorizationMonoid.normalizedFactors J) = 0 :=
            Multiset.count_eq_zero.2 fun hm ↦ hnot (Finset.mem_filter.2 ⟨hq, Multiset.mem_toFinset.2 hm⟩)
          rw [← hcount_eq q, hzero, mul_zero]

/-- **Local CRT matrix approximation of any full-rank `𝓞 L`-lattice `M ≤ stdBasisLattice L ι`:**
At every prime `p`, if `detIdeal M ≠ ⊥`, there exist `v : ι → M` and `c : ℕ` with `p.Coprime c`
such that `A := (v r c)` satisfies:
1. `A.det ≠ 0`,
2. `∀ 𝔓 ∈ finPlacesAbove L p, multiplicity 𝔓.asIdeal (Ideal.span {A.det}) = multiplicity 𝔓.asIdeal (detIdeal M)`, and
3. `c • M ≤ Submodule.span (𝓞 L) (Set.range fun r ↦ (v r : ι → L))`. -/
lemma exists_free_sublattice_coprime_index
    {L : Type} [Field L] [NumberField L] {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Submodule (𝓞 L) (ι → L)} (hM : M ≤ stdBasisLattice L ι)
    (hI_ne : detIdeal M hM ≠ ⊥) (p : ℕ) [hp : Fact p.Prime] :
    ∃ (v : ι → M) (c : ℕ), p.Coprime c ∧
      let A : Matrix ι ι (𝓞 L) :=
        Matrix.of fun r j ↦ ⟨(v r).1 j, (mem_stdBasisLattice_iff _).1 (hM (v r).2) j⟩
      A.det ≠ 0 ∧
      (∀ q ∈ finPlacesAbove L p,
        multiplicity q.asIdeal (Ideal.span {A.det}) = multiplicity q.asIdeal (detIdeal M hM)) ∧
      (∀ x ∈ M, (c : 𝓞 L) • x ∈ Submodule.span (𝓞 L) (Set.range fun r : ι ↦ (v r).1)) := by
  let I : Ideal (𝓞 L) := detIdeal M hM
  -- Step 1: At each `q ∈ finPlacesAbove L p`, pick `v_q : ι → M` achieving `multiplicity q.asIdeal I`.
  have h_loc (q : FinPlace L) (_hq : q ∈ finPlacesAbove L p) :
      ∃ v : ι → M,
        (Matrix.of fun r j : ι ↦
          (⟨(v r).1 j, (mem_stdBasisLattice_iff _).1 (hM (v r).2) j⟩ : 𝓞 L)).det ∉
          q.asIdeal ^ (multiplicity q.asIdeal I + 1) := by
    by_contra h_all
    push Not at h_all
    have hle : I ≤ q.asIdeal ^ (multiplicity q.asIdeal I + 1) := by
      rw [show I = detIdeal M hM from rfl, detIdeal, Ideal.span_le]
      rintro _ ⟨v, rfl⟩
      exact h_all v
    have hdvd : q.asIdeal ^ (multiplicity q.asIdeal I + 1) ∣ I := Ideal.dvd_iff_le.2 hle
    have hfin : FiniteMultiplicity q.asIdeal I := FiniteMultiplicity.of_prime_left q.prime hI_ne
    exact hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _) hdvd
  choose v_loc hv_loc using h_loc
  -- Step 2: CRT idempotents `e_q ∈ 𝓞 L` mod `q ^ (m_q + 1)` for `q ∈ finPlacesAbove L p`.
  let N_q (q : FinPlace L) : ℕ := multiplicity q.asIdeal I + 1
  have h_crt (q : FinPlace L) (hq : q ∈ finPlacesAbove L p) :
      ∃ e : 𝓞 L, e - 1 ∈ q.asIdeal ^ N_q q ∧
        ∀ q' ∈ finPlacesAbove L p, q' ≠ q → e ∈ q'.asIdeal ^ N_q q' := by
    let Iq : Ideal (𝓞 L) := q.asIdeal ^ N_q q
    let Jq : Ideal (𝓞 L) := ∏ q' ∈ (finPlacesAbove L p).erase q, q'.asIdeal ^ N_q q'
    have hcop : IsCoprime Iq Jq := by
      refine IsCoprime.prod_right fun q' hq' ↦ ?_
      have hne : q' ≠ q := (Finset.mem_erase.1 hq').1
      have hq_max : q.asIdeal.IsMaximal := q.isPrime.isMaximal q.ne_bot
      have hq'_max : q'.asIdeal.IsMaximal := q'.isPrime.isMaximal q'.ne_bot
      have hne_id : q.asIdeal ≠ q'.asIdeal := fun h ↦ hne (IsDedekindDomain.HeightOneSpectrum.ext h.symm)
      exact (Ideal.isCoprime_iff_sup_eq.2 (hq_max.coprime_of_ne hq'_max hne_id)).pow_left.pow_right
    obtain ⟨u, hu, e, he, hue⟩ := Submodule.mem_sup.1
      ((Ideal.isCoprime_iff_sup_eq.1 hcop) ▸ Submodule.mem_top : (1 : 𝓞 L) ∈ Iq ⊔ Jq)
    refine ⟨e, ?_, fun q' hq' hne ↦ ?_⟩
    · have : e - 1 = -u := by linear_combination hue
      rw [this]; exact Iq.neg_mem hu
    · have hle : Jq ≤ q'.asIdeal ^ N_q q' := by
        dsimp only [Jq]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hne, hq'⟩)]
        exact Ideal.mul_le_left
      exact hle he
  choose e_crt he_one he_zero using h_crt
  -- Step 3: Combined tuple `v r := ∑ q ∈ finPlacesAbove L p, e_crt q • v_loc q r ∈ M`.
  let v : ι → M := fun r ↦ ∑ q ∈ (finPlacesAbove L p).attach, e_crt q.1 q.2 • v_loc q.1 q.2 r
  let A : Matrix ι ι (𝓞 L) :=
    Matrix.of fun r j ↦ ⟨(v r).1 j, (mem_stdBasisLattice_iff _).1 (hM (v r).2) j⟩
  have hA_congr (q : FinPlace L) (hq : q ∈ finPlacesAbove L p) :
      A.det - ((Matrix.of fun r j : ι ↦
        (⟨(v_loc q hq r).1 j, (mem_stdBasisLattice_iff _).1 (hM (v_loc q hq r).2) j⟩ : 𝓞 L)) :
          Matrix ι ι (𝓞 L)).det ∈
        q.asIdeal ^ N_q q := by
    let Aq : Matrix ι ι (𝓞 L) :=
      Matrix.of fun r j ↦ ⟨(v_loc q hq r).1 j, (mem_stdBasisLattice_iff _).1 (hM (v_loc q hq r).2) j⟩
    let mkQ : 𝓞 L →+* 𝓞 L ⧸ q.asIdeal ^ N_q q := Ideal.Quotient.mk (q.asIdeal ^ N_q q)
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    change mkQ A.det = mkQ Aq.det
    rw [RingHom.map_det mkQ A, RingHom.map_det mkQ Aq]
    congr 1
    ext r j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, A, Aq, v]
    let termO (q' : {x // x ∈ finPlacesAbove L p}) : 𝓞 L :=
      ⟨(v_loc q'.1 q'.2 r).1 j, (mem_stdBasisLattice_iff _).1 (hM (v_loc q'.1 q'.2 r).2) j⟩
    have hval : (⟨((∑ q' ∈ (finPlacesAbove L p).attach, e_crt q'.1 q'.2 • v_loc q'.1 q'.2 r : M) : ι → L) j,
        (mem_stdBasisLattice_iff _).1 (hM (v r).2) j⟩ : 𝓞 L) =
        ∑ q' ∈ (finPlacesAbove L p).attach, e_crt q'.1 q'.2 * termO q' := by
      apply RingOfIntegers.ext
      change ((∑ q' ∈ (finPlacesAbove L p).attach, e_crt q'.1 q'.2 • v_loc q'.1 q'.2 r : M) : ι → L) j =
        algebraMap (𝓞 L) L (∑ q' ∈ (finPlacesAbove L p).attach, e_crt q'.1 q'.2 * termO q')
      rw [Submodule.coe_sum, Finset.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun q' _ ↦ ?_
      rw [map_mul (algebraMap (𝓞 L) L)]
      rfl
    change mkQ (⟨((∑ q' ∈ (finPlacesAbove L p).attach, e_crt q'.1 q'.2 • v_loc q'.1 q'.2 r : M) : ι → L) j,
      (mem_stdBasisLattice_iff _).1 (hM (v r).2) j⟩ : 𝓞 L) = _
    rw [hval, map_sum, Finset.sum_eq_single ⟨q, hq⟩]
    · rw [map_mul mkQ]
      have h1 : mkQ (e_crt q hq) = 1 := by
        rw [← sub_eq_zero, ← map_one mkQ, ← map_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (he_one q hq)
      rw [h1, one_mul]
      rfl
    · intro q' _ hne
      have hne' : q'.1 ≠ q := fun h ↦ hne (Subtype.ext h)
      rw [map_mul mkQ, Ideal.Quotient.eq_zero_iff_mem.2 (he_zero q'.1 q'.2 q hq hne'.symm), zero_mul]
    · intro h; exact absurd (Finset.mem_attach _ ⟨q, hq⟩) h
  have hA_det_mem_I : A.det ∈ I := Submodule.subset_span ⟨v, rfl⟩
  have hA_not_mem (q : FinPlace L) (hq : q ∈ finPlacesAbove L p) : A.det ∉ q.asIdeal ^ N_q q := by
    intro hmem
    let det_loc : 𝓞 L := (Matrix.of fun r j : ι ↦
      (⟨(v_loc q hq r).1 j, (mem_stdBasisLattice_iff _).1 (hM (v_loc q hq r).2) j⟩ : 𝓞 L)).det
    have hdiff : A.det - det_loc ∈ q.asIdeal ^ N_q q := hA_congr q hq
    have hloc_mem : det_loc ∈ q.asIdeal ^ N_q q := by
      have h1 : det_loc = A.det - (A.det - det_loc) := (sub_sub_cancel A.det det_loc).symm
      rw [h1]
      exact Ideal.sub_mem _ hmem hdiff
    exact hv_loc q hq hloc_mem
  have hA_mult (q : FinPlace L) (hq : q ∈ finPlacesAbove L p) :
      multiplicity q.asIdeal (Ideal.span {A.det}) = multiplicity q.asIdeal I := by
    have hnot : A.det ∉ q.asIdeal ^ N_q q := hA_not_mem q hq
    have hA_ne : A.det ≠ 0 := fun h0 ↦ hnot (h0 ▸ zero_mem _)
    have h_dvd_I : I ∣ Ideal.span {A.det} := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hA_det_mem_I)
    have hfinA : FiniteMultiplicity q.asIdeal (Ideal.span {A.det}) :=
      FiniteMultiplicity.of_prime_left q.prime (Ideal.span_singleton_eq_bot.not.2 hA_ne)
    have hfinI : FiniteMultiplicity q.asIdeal I := FiniteMultiplicity.of_prime_left q.prime hI_ne
    have hle1 : multiplicity q.asIdeal I ≤ multiplicity q.asIdeal (Ideal.span {A.det}) := by
      have hem := emultiplicity_le_emultiplicity_of_dvd_right (a := q.asIdeal) h_dvd_I
      rw [hfinI.emultiplicity_eq_multiplicity, hfinA.emultiplicity_eq_multiplicity] at hem
      exact Nat.cast_le.1 hem
    have hle2 : multiplicity q.asIdeal (Ideal.span {A.det}) ≤ multiplicity q.asIdeal I := by
      by_contra hgt
      push Not at hgt
      have hpow : q.asIdeal ^ N_q q ∣ Ideal.span {A.det} :=
        (pow_dvd_pow q.asIdeal hgt).trans (pow_multiplicity_dvd q.asIdeal (Ideal.span {A.det}))
      exact hnot ((Ideal.span_singleton_le_iff_mem _).1 (Ideal.le_of_dvd hpow))
    exact le_antisymm hle2 hle1
  have hA_ne : A.det ≠ 0 := by
    obtain ⟨q, hq⟩ : (finPlacesAbove L p).Nonempty := by
      have h_ne_top : Ideal.span {(p : 𝓞 L)} ≠ ⊤ := by
        intro htop
        have h1 : (Ideal.span {(p : 𝓞 L)}).absNorm = 1 := by rw [htop, Ideal.absNorm_top]
        have h2 : (Ideal.span {(p : 𝓞 L)}).absNorm = p ^ Module.finrank ℚ L := by
          rw [Ideal.absNorm_span_singleton]
          have h3 : Algebra.norm ℤ ((p : ℤ) : 𝓞 L) = (p : ℤ) ^ Module.finrank ℚ L := by
            simpa [NumberField.RingOfIntegers.rank L] using
              Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 L) (p : ℤ)
          rw [show (p : 𝓞 L) = ((p : ℤ) : 𝓞 L) from (Int.cast_natCast _).symm, h3,
            Int.natAbs_pow, Int.natAbs_natCast]
        rw [h2] at h1
        have hgt : 1 < p ^ Module.finrank ℚ L := one_lt_pow₀ hp.out.one_lt Module.finrank_pos.ne'
        omega
      obtain ⟨𝔓, h𝔓_max, h𝔓_le⟩ := Ideal.exists_le_maximal _ h_ne_top
      have hp_mem : (p : 𝓞 L) ∈ 𝔓 := h𝔓_le (Ideal.subset_span rfl)
      have h𝔓_ne : 𝔓 ≠ ⊥ := fun h0 ↦ hp.out.ne_zero (Nat.cast_eq_zero.1 (h0 ▸ hp_mem))
      exact ⟨⟨𝔓, h𝔓_max.isPrime, h𝔓_ne⟩, (mem_finPlacesAbove_iff hp.out).2 hp_mem⟩
    intro h0
    exact hA_not_mem q hq (h0 ▸ zero_mem _)
  -- Step 4: Cramer's rule + coprime ideal factor `J = (span {A.det}) / I` gives `c := J.absNorm` coprime to `p`!
  obtain ⟨J, hJ⟩ : I ∣ Ideal.span {A.det} :=
    Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hA_det_mem_I)
  have hJ_ne : J ≠ ⊥ := fun h0 ↦ by
    rw [h0, Ideal.mul_bot] at hJ
    exact hA_ne (Ideal.span_singleton_eq_bot.1 hJ)
  have hJ_cop_p : p.Coprime J.absNorm := by
    rw [hp.out.coprime_iff_not_dvd]
    intro hdvd
    have hvp_pos : 0 < J.absNorm.factorization p := by
      have hJ_abs_ne : J.absNorm ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 hJ_ne
      exact Nat.pos_of_ne_zero ((hp.out.dvd_iff_one_le_factorization hJ_abs_ne).1 hdvd |> Nat.pos_iff_ne_zero.1)
    rw [absNorm_factorization_eq_sum_finPlacesAbove hJ_ne hp.out] at hvp_pos
    obtain ⟨q, hq_mem, hq_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hvp_pos.ne'
    have hmult_J_pos : 0 < multiplicity q.asIdeal J :=
      Nat.pos_of_ne_zero (right_ne_zero_of_mul hq_pos)
    have hmult_add : multiplicity q.asIdeal (Ideal.span {A.det}) =
        multiplicity q.asIdeal I + multiplicity q.asIdeal J := by
      rw [hJ, multiplicity_mul q.prime (FiniteMultiplicity.of_prime_left q.prime (mul_ne_zero hI_ne hJ_ne))]
    have hEq := hA_mult q hq_mem
    omega
  refine ⟨v, J.absNorm, hJ_cop_p, hA_ne, hA_mult, fun x hxM ↦ ?_⟩
  let xO : ι → 𝓞 L := fun j ↦ ⟨x j, (mem_stdBasisLattice_iff _).1 (hM hxM) j⟩
  let A_rep (r : ι) : Matrix ι ι (𝓞 L) :=
    Matrix.of fun r' j ↦ if r' = r then xO j else A r' j
  have hdet_rep_mem (r : ι) : (A_rep r).det ∈ I := by
    let v' : ι → M := fun r' ↦ if r' = r then ⟨x, hxM⟩ else v r'
    have hA_eq : A_rep r = Matrix.of fun r' j ↦
        (⟨(v' r').1 j, (mem_stdBasisLattice_iff _).1 (hM (v' r').2) j⟩ : 𝓞 L) := by
      ext r' j
      by_cases h : r' = r
      · subst h; simp [A_rep, v', xO]
      · simp only [A_rep, A, v', Matrix.of_apply, ite_eq_right h]; rfl
    rw [hA_eq]
    exact Submodule.subset_span ⟨v', rfl⟩
  have hJ_mul_mem (r : ι) : (J.absNorm : 𝓞 L) * (A_rep r).det ∈ Ideal.span {A.det} := by
    rw [mul_comm, hJ]
    exact Ideal.mul_mem_mul (hdet_rep_mem r) (Ideal.absNorm_mem J)
  choose q_coeff hq_coeff using fun r : ι ↦ Ideal.mem_span_singleton.1 (hJ_mul_mem r)
  have h_sum_eq : (J.absNorm : 𝓞 L) • x = ∑ r : ι, q_coeff r • (v r).1 := by
    have hdetL_ne : (A.det : L) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 hA_ne
    ext j
    apply mul_left_cancel₀ hdetL_ne
    have hcramer : A.det * xO j = ∑ r : ι, (A_rep r).det * A r j := by
      have h1 : (A.adjugate.transpose *ᵥ xO) = fun r ↦ (A_rep r).det := by
        funext r
        rw [Matrix.det_eq_sum_mul_adjugate_row (A_rep r) r]
        change ∑ k : ι, A.adjugate.transpose r k * xO k =
          ∑ k : ι, A_rep r r k * (A_rep r).adjugate k r
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Matrix.transpose_apply, A_rep, Matrix.of_apply, ↓reduceIte]
        rw [mul_comm]
        congr 1
        rw [Matrix.adjugate_apply, Matrix.adjugate_apply]
        congr 1
        ext r' j'
        by_cases h : r' = r
        · subst h; simp [Matrix.updateRow_self]
        · simp [h]
      have h2 := congrFun (Matrix.mulVec_mulVec xO A.transpose A.adjugate.transpose) j
      rw [← Matrix.transpose_mul, Matrix.adjugate_mul, Matrix.transpose_smul,
        Matrix.transpose_one, Matrix.smul_mulVec, Matrix.one_mulVec] at h2
      rw [h1] at h2
      simpa [Matrix.mulVec, dotProduct, mul_comm] using h2.symm
    have hcramerL := congrArg (fun a : 𝓞 L ↦ ((J.absNorm : 𝓞 L) * a : L)) hcramer
    simp only [map_mul, map_sum, map_natCast, Finset.mul_sum] at hcramerL
    change (A.det : L) * ((J.absNorm : L) * (xO j : L)) = (A.det : L) * (∑ r : ι, q_coeff r • (v r).1) j
    rw [Finset.sum_apply, Finset.mul_sum]
    calc (A.det : L) * ((J.absNorm : L) * (xO j : L))
        = (J.absNorm : L) * ((A.det : L) * (xO j : L)) := by ring
      _ = ∑ r : ι, (J.absNorm : L) * (((A_rep r).det : L) * (A r j : L)) := hcramerL
      _ = ∑ r : ι, (A.det : L) * ((q_coeff r : L) * (v r).1 j) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            have hqL : (J.absNorm : L) * ((A_rep r).det : L) = (A.det : L) * (q_coeff r : L) := by
              have h1 := congrArg (algebraMap (𝓞 L) L) (hq_coeff r)
              simpa [map_mul, map_natCast] using h1
            have hArj : (A r j : L) = (v r).1 j := rfl
            rw [hArj]
            linear_combination (v r).1 j * hqL
  rw [h_sum_eq]
  exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)

/-- **Dedekind-domain determinant-ideal index theorem (unconditional for EVERY number field `L`,
EVERY finite type `ι`, and EVERY full-rank `𝓞 L`-lattice `M ≤ stdBasisLattice L ι`):**
`[stdBasisLattice L ι : M] = (detIdeal M hM).absNorm`. -/
theorem absNorm_detIdeal_eq_relIndex
    {L : Type} [Field L] [NumberField L] {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Submodule (𝓞 L) (ι → L)} (hM : M ≤ stdBasisLattice L ι)
    (hI_ne : detIdeal M hM ≠ ⊥) :
    (detIdeal M hM).absNorm =
      M.toAddSubgroup.relIndex (stdBasisLattice L ι).toAddSubgroup := by
  have hI_pos : 0 < (detIdeal M hM).absNorm :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hI_ne)
  -- First show `M.toAddSubgroup.relIndex (stdBasisLattice L ι).toAddSubgroup ≠ 0` using `p = 2`.
  have : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
  obtain ⟨v₂, _, _, hA₂_ne, _, _⟩ := exists_free_sublattice_coprime_index hM hI_ne 2
  let A₂ : Matrix ι ι (𝓞 L) :=
    Matrix.of fun r j ↦ ⟨(v₂ r).1 j, (mem_stdBasisLattice_iff _).1 (hM (v₂ r).2) j⟩
  let M₂ : Submodule (𝓞 L) (ι → L) := Submodule.span (𝓞 L) (Set.range fun r : ι ↦ (v₂ r).1)
  have hM₂_le_M : M₂ ≤ M := Submodule.span_le.2 (by rintro _ ⟨r, rfl⟩; exact (v₂ r).2)
  have hM₂_idx : M₂.toAddSubgroup.relIndex (stdBasisLattice L ι).toAddSubgroup ≠ 0 := by
    have hM₂_eq : M₂ = Submodule.span (𝓞 L) (Set.range fun r : ι ↦ fun c : ι ↦ (A₂ r c : L)) := rfl
    rw [hM₂_eq, relIndex_span_matrix_rows_eq_absNorm_det A₂ hA₂_ne]
    exact Ideal.absNorm_eq_zero_iff.not.2 (Ideal.span_singleton_eq_bot.not.2 hA₂_ne)
  have hM_idx_ne : M.toAddSubgroup.relIndex (stdBasisLattice L ι).toAddSubgroup ≠ 0 := by
    have hmul := AddSubgroup.relIndex_mul_relIndex M₂.toAddSubgroup M.toAddSubgroup
      (stdBasisLattice L ι).toAddSubgroup hM₂_le_M hM
    intro h0
    rw [h0, mul_zero] at hmul
    exact hM₂_idx hmul.symm
  -- Compare `factorization p` at every prime `p`.
  refine Nat.eq_of_factorization_eq hI_pos.ne' hM_idx_ne fun p ↦ ?_
  by_cases hp : p.Prime
  · let : Fact p.Prime := ⟨hp⟩
    obtain ⟨v, c, hcop, hA_ne, hA_mult, hcM⟩ := exists_free_sublattice_coprime_index hM hI_ne p
    let A : Matrix ι ι (𝓞 L) :=
      Matrix.of fun r j ↦ ⟨(v r).1 j, (mem_stdBasisLattice_iff _).1 (hM (v r).2) j⟩
    let M₀ : Submodule (𝓞 L) (ι → L) := Submodule.span (𝓞 L) (Set.range fun r : ι ↦ (v r).1)
    have hM₀_le_M : M₀ ≤ M := Submodule.span_le.2 (by rintro _ ⟨r, rfl⟩; exact (v r).2)
    have hmul := AddSubgroup.relIndex_mul_relIndex M₀.toAddSubgroup M.toAddSubgroup
      (stdBasisLattice L ι).toAddSubgroup hM₀_le_M hM
    have hM₀_idx : M₀.toAddSubgroup.relIndex (stdBasisLattice L ι).toAddSubgroup =
        (Ideal.span {A.det}).absNorm :=
      relIndex_span_matrix_rows_eq_absNorm_det A hA_ne
    have hM₀_pos : M₀.toAddSubgroup.relIndex M.toAddSubgroup ≠ 0 := by
      intro h0
      rw [h0, zero_mul, hM₀_idx] at hmul
      exact (Ideal.absNorm_eq_zero_iff.not.2 (Ideal.span_singleton_eq_bot.not.2 hA_ne)) hmul.symm
    -- Every element of `M ⧸ M₀` is killed by `c` (coprime to `p`), so `p ∤ [M : M₀]`.
    have hnot_dvd_MM₀ : ¬p ∣ M₀.toAddSubgroup.relIndex M.toAddSubgroup := by
      intro hdvd
      let Q := M.toAddSubgroup ⧸ M₀.toAddSubgroup.addSubgroupOf M.toAddSubgroup
      have hQ_card : Nat.card Q = M₀.toAddSubgroup.relIndex M.toAddSubgroup := rfl
      have hQ_fin : Finite Q := Nat.finite_of_card_ne_zero (hQ_card.symm ▸ hM₀_pos)
      let : Fintype Q := Fintype.ofFinite Q
      have hp_dvd_card : p ∣ Fintype.card Q := by rwa [← Nat.card_eq_fintype_card, hQ_card]
      obtain ⟨x, hx_ord⟩ := exists_prime_addOrderOf_dvd_card p hp_dvd_card
      obtain ⟨⟨m, hmM⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
      have hc_zero : c • (QuotientAddGroup.mk ⟨m, hmM⟩ : Q) = 0 := by
        rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
        change c • m ∈ M₀
        rw [← Nat.cast_smul_eq_nsmul (𝓞 L)]
        exact hcM m hmM
      have hp_dvd_c : p ∣ c := by
        rw [← hx_ord]
        exact addOrderOf_dvd_of_nsmul_eq_zero hc_zero
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hp_dvd_c)
    -- Also `v_p((Ideal.span {A.det}).absNorm) = v_p((detIdeal M hM).absNorm)` from `hA_mult`!
    have h_abs_vp : (Ideal.span {A.det}).absNorm.factorization p =
        (detIdeal M hM).absNorm.factorization p := by
      rw [absNorm_factorization_eq_sum_finPlacesAbove (Ideal.span_singleton_eq_bot.not.2 hA_ne) hp,
        absNorm_factorization_eq_sum_finPlacesAbove hI_ne hp]
      exact Finset.sum_congr rfl fun q hq ↦ by rw [hA_mult q hq]
    have hvp_mul := congrArg (fun n : ℕ ↦ n.factorization p) hmul
    rw [Nat.factorization_mul hM₀_pos hM_idx_ne, Finsupp.add_apply, hM₀_idx,
      Nat.factorization_eq_zero_of_not_dvd hnot_dvd_MM₀, zero_add] at hvp_mul
    exact h_abs_vp.symm.trans hvp_mul.symm
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

/-- The dual `𝓞 L`-lattice `M^∨ = {w : ι → L | ∀ v ∈ M, ∑ i, v i * w i ∈ 𝓞 L}`. -/
def dualLattice {L : Type} [Field L] [NumberField L] {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Submodule (𝓞 L) (ι → L)) : Submodule (𝓞 L) (ι → L) where
  carrier := {w : ι → L | ∀ v ∈ M, ∑ i : ι, v i * w i ∈ integralClosure ℤ L}
  add_mem' := fun {w₁ w₂} hw₁ hw₂ v hv ↦ by
    have h : ∑ i : ι, v i * (w₁ i + w₂ i) = (∑ i, v i * w₁ i) + ∑ i, v i * w₂ i := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    change ∑ i, v i * (w₁ i + w₂ i) ∈ integralClosure ℤ L
    rw [h]; exact add_mem (hw₁ v hv) (hw₂ v hv)
  zero_mem' := fun _ _ ↦ by simp
  smul_mem' := fun a {w} hw v hv ↦ by
    have h : ∑ i : ι, v i * ((a : L) * w i) = (a : L) * ∑ i, v i * w i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    change ∑ i, v i * ((a : L) * w i) ∈ integralClosure ℤ L
    rw [h]; exact mul_mem a.2 (hw v hv)

lemma stdBasisLattice_le_dualLattice {L : Type} [Field L] [NumberField L]
    {ι : Type} [Fintype ι] [DecidableEq ι] {M : Submodule (𝓞 L) (ι → L)}
    (hM : M ≤ stdBasisLattice L ι) :
    stdBasisLattice L ι ≤ dualLattice M := by
  intro w hw v hv
  exact Subalgebra.sum_mem (integralClosure ℤ L) fun i _ ↦
    mul_mem ((mem_stdBasisLattice_iff v).1 (hM hv) i) ((mem_stdBasisLattice_iff w).1 hw i)

/-- **Duality index equality for any full-rank `𝓞 L`-lattice `M ≤ stdBasisLattice L ι`:**
`[dualLattice M : stdBasisLattice L ι] = [stdBasisLattice L ι : M]`. -/
theorem relIndex_stdBasis_dualLattice_eq
    {L : Type} [Field L] [NumberField L] {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Submodule (𝓞 L) (ι → L)} (hM : M ≤ stdBasisLattice L ι)
    (hI_ne : detIdeal M hM ≠ ⊥) :
    (stdBasisLattice L ι).toAddSubgroup.relIndex (dualLattice M).toAddSubgroup =
      M.toAddSubgroup.relIndex (stdBasisLattice L ι).toAddSubgroup := by
  have hle_dual : stdBasisLattice L ι ≤ dualLattice M := stdBasisLattice_le_dualLattice hM
  -- Show `[dualLattice M : stdBasisLattice L ι]` is positive and has the same `v_p` as `[stdBasisLattice : M]` at every prime `p`.
  have h_free_dual (A : Matrix ι ι (𝓞 L)) (hdet : A.det ≠ 0) :
      let M₀ : Submodule (𝓞 L) (ι → L) := Submodule.span (𝓞 L) (Set.range fun r : ι ↦ fun c : ι ↦ (A r c : L))
      (stdBasisLattice L ι).toAddSubgroup.relIndex (dualLattice M₀).toAddSubgroup =
        (Ideal.span {A.det}).absNorm := by
    intro M₀
    let AL : Matrix ι ι L := A.map (algebraMap (𝓞 L) L)
    have hAL_det : AL.det ≠ 0 := by
      change ((algebraMap (𝓞 L) L).mapMatrix A).det ≠ 0
      rw [← RingHom.map_det (algebraMap (𝓞 L) L) A]
      exact (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 hdet
    let f : (ι → L) →+ (ι → L) := AL.mulVecLin.toAddMonoidHom
    have hf_inj : Function.Injective f := fun u v h ↦ by
      have h0 : AL *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, sub_eq_zero]; exact h
      exact sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero hAL_det h0)
    have hf_dual : (dualLattice M₀).toAddSubgroup.map f = (stdBasisLattice L ι).toAddSubgroup := by
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [Submodule.mem_toAddSubgroup, mem_stdBasisLattice_iff]
        intro r
        exact hw (fun c ↦ (A r c : L)) (Submodule.subset_span ⟨r, rfl⟩)
      · intro hy
        let w : ι → L := AL⁻¹ *ᵥ y
        refine ⟨w, ?_, ?_⟩
        · have hAw : AL *ᵥ w = y := by
            dsimp only [w]
            rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv AL (isUnit_iff_ne_zero.2 hAL_det),
              Matrix.one_mulVec]
          intro v hv
          refine Submodule.span_induction ?_ (by simp)
            (fun u₁ u₂ _ _ h₁ h₂ ↦ by
              have : ∑ c, (u₁ + u₂) c * w c = (∑ c, u₁ c * w c) + ∑ c, u₂ c * w c := by
                simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]
              rw [this]; exact add_mem h₁ h₂)
            (fun a u _ hu ↦ by
              have : ∑ c, ((a : L) * u c) * w c = (a : L) * ∑ c, u c * w c := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ by ring
              change ∑ c, ((a : L) * u c) * w c ∈ integralClosure ℤ L
              rw [this]; exact mul_mem a.2 hu) hv
          rintro _ ⟨r, rfl⟩
          have hr : ∑ c : ι, (A r c : L) * w c = y r := by
            simpa [Matrix.mulVec, dotProduct, AL] using congrFun hAw r
          rw [hr]
          exact (mem_stdBasisLattice_iff y).1 hy r
        · change AL *ᵥ (AL⁻¹ *ᵥ y) = y
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv AL (isUnit_iff_ne_zero.2 hAL_det),
            Matrix.one_mulVec]
    have hf_std : (stdBasisLattice L ι).toAddSubgroup.map f =
        (Submodule.span (𝓞 L) (Set.range fun r : ι ↦ fun c : ι ↦ (A.transpose r c : L))).toAddSubgroup := by
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩
        have h_eq : f w = ∑ c : ι, (⟨w c, (mem_stdBasisLattice_iff w).1 hw c⟩ : 𝓞 L) •
            (fun r : ι ↦ (A.transpose c r : L)) := by
          ext r
          simp only [f, LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply, Matrix.mulVec,
            dotProduct, Finset.sum_apply, Algebra.smul_def, Matrix.transpose_apply,
            AL, Matrix.map_apply]
          exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
        change f w ∈ Submodule.span (𝓞 L) _
        rw [h_eq]
        exact Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
      · intro hy
        change y ∈ Submodule.span (𝓞 L) _ at hy
        refine Submodule.span_induction ?_ ⟨0, zero_mem _, map_zero f⟩
          (fun u₁ u₂ _ _ ⟨w₁, hw₁, h1⟩ ⟨w₂, hw₂, h2⟩ ↦ ⟨w₁ + w₂, add_mem hw₁ hw₂, by rw [map_add, h1, h2]⟩)
          (fun a u _ ⟨w, hw, h1⟩ ↦ ⟨a • w, Submodule.smul_mem _ a hw, by
            ext r; rw [← h1]
            simp only [f, LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply, Matrix.mulVec,
              dotProduct, Pi.smul_apply, Algebra.smul_def, Finset.mul_sum]
            exact Finset.sum_congr rfl fun c _ ↦ by ring⟩) hy
        rintro _ ⟨c, rfl⟩
        refine ⟨Pi.single c 1, Submodule.subset_span ⟨c, rfl⟩, ?_⟩
        ext r
        simp [f, Matrix.mulVec, dotProduct, Pi.single_apply, AL]
    rw [← AddSubgroup.relIndex_map_map_of_injective _ _ hf_inj, hf_std, hf_dual]
    have hAt_det : A.transpose.det ≠ 0 := by rw [Matrix.det_transpose]; exact hdet
    rw [relIndex_span_matrix_rows_eq_absNorm_det A.transpose hAt_det, Matrix.det_transpose]
  have hM_idx_ne : M.toAddSubgroup.relIndex (stdBasisLattice L ι).toAddSubgroup ≠ 0 := by
    rw [← absNorm_detIdeal_eq_relIndex hM hI_ne]
    exact Ideal.absNorm_eq_zero_iff.not.2 hI_ne
  -- Show `(stdBasisLattice L ι).toAddSubgroup.relIndex (dualLattice M).toAddSubgroup ≠ 0` using `p = 2`.
  have : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
  obtain ⟨v₂, _, _, hA₂_ne, _, _⟩ := exists_free_sublattice_coprime_index hM hI_ne 2
  let A₂ : Matrix ι ι (𝓞 L) :=
    Matrix.of fun r j ↦ ⟨(v₂ r).1 j, (mem_stdBasisLattice_iff _).1 (hM (v₂ r).2) j⟩
  let M₂ : Submodule (𝓞 L) (ι → L) := Submodule.span (𝓞 L) (Set.range fun r : ι ↦ (v₂ r).1)
  have hdual_le₂ : dualLattice M ≤ dualLattice M₂ := fun w hw u hu ↦
    hw u ((Submodule.span_le.2 (by rintro _ ⟨r, rfl⟩; exact (v₂ r).2)) hu)
  have hdual₂_ne : (stdBasisLattice L ι).toAddSubgroup.relIndex (dualLattice M₂).toAddSubgroup ≠ 0 := by
    have hM₂_eq : M₂ = Submodule.span (𝓞 L) (Set.range fun r : ι ↦ fun c : ι ↦ (A₂ r c : L)) := rfl
    rw [hM₂_eq, h_free_dual A₂ hA₂_ne]
    exact Ideal.absNorm_eq_zero_iff.not.2 (Ideal.span_singleton_eq_bot.not.2 hA₂_ne)
  have hdual_ne : (stdBasisLattice L ι).toAddSubgroup.relIndex (dualLattice M).toAddSubgroup ≠ 0 := by
    have hmul := AddSubgroup.relIndex_mul_relIndex (stdBasisLattice L ι).toAddSubgroup
      (dualLattice M).toAddSubgroup (dualLattice M₂).toAddSubgroup hle_dual hdual_le₂
    intro h0
    rw [h0, zero_mul] at hmul
    exact hdual₂_ne hmul.symm
  -- Compare `factorization p` at every prime `p`.
  refine Nat.eq_of_factorization_eq hdual_ne hM_idx_ne fun p ↦ ?_
  by_cases hp : p.Prime
  · let : Fact p.Prime := ⟨hp⟩
    obtain ⟨v, c, hcop, hA_ne, _, hcM⟩ := exists_free_sublattice_coprime_index hM hI_ne p
    let A : Matrix ι ι (𝓞 L) :=
      Matrix.of fun r j ↦ ⟨(v r).1 j, (mem_stdBasisLattice_iff _).1 (hM (v r).2) j⟩
    let M₀ : Submodule (𝓞 L) (ι → L) := Submodule.span (𝓞 L) (Set.range fun r : ι ↦ (v r).1)
    have hM₀_le_M : M₀ ≤ M := Submodule.span_le.2 (by rintro _ ⟨r, rfl⟩; exact (v r).2)
    have hdual_le : dualLattice M ≤ dualLattice M₀ := fun w hw u hu ↦ hw u (hM₀_le_M hu)
    have hc_dual : ∀ w ∈ dualLattice M₀, (c : 𝓞 L) • w ∈ dualLattice M := fun w hw u hu ↦ by
      have hcu : (c : 𝓞 L) • u ∈ M₀ := hcM u hu
      have h_eq : ∑ i : ι, u i * ((c : L) * w i) = ∑ i : ι, ((c : L) * u i) * w i :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      change ∑ i : ι, u i * ((c : L) * w i) ∈ integralClosure ℤ L
      rw [h_eq]
      exact hw ((c : 𝓞 L) • u) hcu
    have hmul_M := AddSubgroup.relIndex_mul_relIndex M₀.toAddSubgroup M.toAddSubgroup
      (stdBasisLattice L ι).toAddSubgroup hM₀_le_M hM
    have hmul_D := AddSubgroup.relIndex_mul_relIndex (stdBasisLattice L ι).toAddSubgroup
      (dualLattice M).toAddSubgroup (dualLattice M₀).toAddSubgroup hle_dual hdual_le
    have hM₀_idx : M₀.toAddSubgroup.relIndex (stdBasisLattice L ι).toAddSubgroup =
        (Ideal.span {A.det}).absNorm :=
      relIndex_span_matrix_rows_eq_absNorm_det A hA_ne
    have hD₀_idx : (stdBasisLattice L ι).toAddSubgroup.relIndex (dualLattice M₀).toAddSubgroup =
        (Ideal.span {A.det}).absNorm :=
      h_free_dual A hA_ne
    have hnot_dvd_aux (H K : AddSubgroup (ι → L)) (_hHK : H ≤ K)
        (h_ne : H.relIndex K ≠ 0) (hcK : ∀ x ∈ K, c • x ∈ H) : ¬p ∣ H.relIndex K := by
      intro hdvd
      let Q := K ⧸ H.addSubgroupOf K
      have hQ_card : Nat.card Q = H.relIndex K := rfl
      have hQ_fin : Finite Q := Nat.finite_of_card_ne_zero (hQ_card.symm ▸ h_ne)
      let : Fintype Q := Fintype.ofFinite Q
      have hp_dvd_card : p ∣ Fintype.card Q := by rwa [← Nat.card_eq_fintype_card, hQ_card]
      obtain ⟨x, hx_ord⟩ := exists_prime_addOrderOf_dvd_card p hp_dvd_card
      obtain ⟨⟨m, hmK⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
      have hc_zero : c • (QuotientAddGroup.mk ⟨m, hmK⟩ : Q) = 0 := by
        rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
        exact hcK m hmK
      have hp_dvd_c : p ∣ c := by rw [← hx_ord]; exact addOrderOf_dvd_of_nsmul_eq_zero hc_zero
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hp_dvd_c)
    have hMM₀_ne : M₀.toAddSubgroup.relIndex M.toAddSubgroup ≠ 0 := by
      intro h0; rw [h0, zero_mul, hM₀_idx] at hmul_M
      exact (Ideal.absNorm_eq_zero_iff.not.2 (Ideal.span_singleton_eq_bot.not.2 hA_ne)) hmul_M.symm
    have hDD₀_ne : (dualLattice M).toAddSubgroup.relIndex (dualLattice M₀).toAddSubgroup ≠ 0 := by
      intro h0; rw [h0, mul_zero, hD₀_idx] at hmul_D
      exact (Ideal.absNorm_eq_zero_iff.not.2 (Ideal.span_singleton_eq_bot.not.2 hA_ne)) hmul_D.symm
    have hnot_M : ¬p ∣ M₀.toAddSubgroup.relIndex M.toAddSubgroup :=
      hnot_dvd_aux M₀.toAddSubgroup M.toAddSubgroup hM₀_le_M hMM₀_ne fun (x : ι → L) hx ↦ by
        change c • x ∈ M₀
        rw [← Nat.cast_smul_eq_nsmul (𝓞 L) c x]
        exact hcM x hx
    have hnot_D : ¬p ∣ (dualLattice M).toAddSubgroup.relIndex (dualLattice M₀).toAddSubgroup :=
      hnot_dvd_aux (dualLattice M).toAddSubgroup (dualLattice M₀).toAddSubgroup hdual_le hDD₀_ne fun (w : ι → L) hw ↦ by
        change c • w ∈ dualLattice M
        rw [← Nat.cast_smul_eq_nsmul (𝓞 L) c w]
        exact hc_dual w hw
    have hvp_M := congrArg (fun n : ℕ ↦ n.factorization p) hmul_M
    have hvp_D := congrArg (fun n : ℕ ↦ n.factorization p) hmul_D
    rw [Nat.factorization_mul hMM₀_ne hM_idx_ne, Finsupp.add_apply, hM₀_idx,
      Nat.factorization_eq_zero_of_not_dvd hnot_M, zero_add] at hvp_M
    rw [Nat.factorization_mul hdual_ne hDD₀_ne, Finsupp.add_apply, hD₀_idx,
      Nat.factorization_eq_zero_of_not_dvd hnot_D, add_zero] at hvp_D
    exact hvp_D.trans hvp_M.symm
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

/-! ## §2. Double-Dual Reflexivity & Locally-Cyclic Diagonal-Unit Index Invariance -/

lemma dualLattice_antitone {L : Type} [Field L] [NumberField L] {ι : Type} [Fintype ι] [DecidableEq ι]
    {M₁ M₂ : Submodule (𝓞 L) (ι → L)} (h : M₁ ≤ M₂) :
    dualLattice M₂ ≤ dualLattice M₁ :=
  fun _ hw v hv ↦ hw v (h hv)

lemma le_dualLattice_dualLattice {L : Type} [Field L] [NumberField L] {ι : Type} [Fintype ι]
    [DecidableEq ι] (M : Submodule (𝓞 L) (ι → L)) :
    M ≤ dualLattice (dualLattice M) := fun v hv w hw ↦ by
  have h : ∑ i : ι, w i * v i = ∑ i : ι, v i * w i := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  change ∑ i : ι, w i * v i ∈ integralClosure ℤ L
  rw [h]
  exact hw v hv

@[simp]
lemma dualLattice_stdBasisLattice (L : Type) [Field L] [NumberField L] (ι : Type) [Fintype ι]
    [DecidableEq ι] :
    dualLattice (stdBasisLattice L ι) = stdBasisLattice L ι := by
  apply le_antisymm
  · intro w hw
    rw [mem_stdBasisLattice_iff]
    intro i
    have hi := hw (Pi.single i 1) (Submodule.subset_span ⟨i, rfl⟩)
    have hsum : ∑ j : ι, (Pi.single i 1 : ι → L) j * w j = w i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    rwa [hsum] at hi
  · exact stdBasisLattice_le_dualLattice le_rfl

lemma detIdeal_mono {L : Type} [Field L] [NumberField L] {ι : Type} [Fintype ι] [DecidableEq ι]
    {M₁ M₂ : Submodule (𝓞 L) (ι → L)} (h₁ : M₁ ≤ stdBasisLattice L ι) (h₂ : M₂ ≤ stdBasisLattice L ι)
    (hle : M₁ ≤ M₂) :
    detIdeal M₁ h₁ ≤ detIdeal M₂ h₂ := by
  rw [detIdeal, Ideal.span_le]
  rintro _ ⟨v, rfl⟩
  exact Submodule.subset_span ⟨fun r ↦ ⟨(v r).1, hle (v r).2⟩, rfl⟩

/-- **Double-dual reflexivity for full-rank integral `𝓞 L`-lattices `M ≤ stdBasisLattice L ι`:**
`dualLattice (dualLattice M) = M`. -/
theorem dualLattice_dualLattice {L : Type} [Field L] [NumberField L] {ι : Type} [Fintype ι]
    [DecidableEq ι] {M : Submodule (𝓞 L) (ι → L)} (hM : M ≤ stdBasisLattice L ι)
    (hI_ne : detIdeal M hM ≠ ⊥) :
    dualLattice (dualLattice M) = M := by
  let M' : Submodule (𝓞 L) (ι → L) := dualLattice (dualLattice M)
  have hM_le_M' : M ≤ M' := le_dualLattice_dualLattice M
  have hM'_le : M' ≤ stdBasisLattice L ι := by
    calc M' = dualLattice (dualLattice M) := rfl
      _ ≤ dualLattice (stdBasisLattice L ι) := dualLattice_antitone (stdBasisLattice_le_dualLattice hM)
      _ = stdBasisLattice L ι := dualLattice_stdBasisLattice L ι
  have hI'_ne : detIdeal M' hM'_le ≠ ⊥ := fun h0 ↦
    hI_ne (le_bot_iff.1 (h0 ▸ detIdeal_mono hM hM'_le hM_le_M'))
  have hdual_eq : dualLattice M' = dualLattice M :=
    le_antisymm (dualLattice_antitone hM_le_M') (le_dualLattice_dualLattice (dualLattice M))
  have hidx_eq : M'.toAddSubgroup.relIndex (stdBasisLattice L ι).toAddSubgroup =
      M.toAddSubgroup.relIndex (stdBasisLattice L ι).toAddSubgroup := by
    rw [← relIndex_stdBasis_dualLattice_eq hM'_le hI'_ne,
      ← relIndex_stdBasis_dualLattice_eq hM hI_ne, hdual_eq]
  have hidx_ne : M'.toAddSubgroup.relIndex (stdBasisLattice L ι).toAddSubgroup ≠ 0 := by
    rw [← absNorm_detIdeal_eq_relIndex hM'_le hI'_ne]
    exact Ideal.absNorm_eq_zero_iff.not.2 hI'_ne
  have hmul := AddSubgroup.relIndex_mul_relIndex M.toAddSubgroup M'.toAddSubgroup
    (stdBasisLattice L ι).toAddSubgroup hM_le_M' hM'_le
  rw [hidx_eq] at hmul
  have hrel1 : M.toAddSubgroup.relIndex M'.toAddSubgroup = 1 :=
    Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (hidx_eq ▸ hidx_ne)) (by simpa using hmul)
  exact le_antisymm (AddSubgroup.relIndex_eq_one.1 hrel1) hM_le_M'

/-- **Double-dual reflexivity for any finitely generated `𝓞 L`-lattice `L_lie ≥ stdBasisLattice L ι`:**
`dualLattice (dualLattice L_lie) = L_lie`. -/
theorem dualLattice_dualLattice_of_fg {L : Type} [Field L] [NumberField L] {ι : Type} [Fintype ι]
    [DecidableEq ι] {L_lie : Submodule (𝓞 L) (ι → L)}
    (hstd : stdBasisLattice L ι ≤ L_lie) (hfg : L_lie.FG) :
    dualLattice (dualLattice L_lie) = L_lie := by
  -- Clear denominators of the finitely many generators of `L_lie` by a nonzero `d : 𝓞 L`.
  obtain ⟨S, hS⟩ := hfg
  have hclear_one (v : ι → L) : ∃ d : 𝓞 L, d ≠ 0 ∧ d • v ∈ stdBasisLattice L ι := by
    have hcoord (i : ι) : ∃ a : 𝓞 L, a ≠ 0 ∧ (a : L) * v i ∈ integralClosure ℤ L := by
      obtain ⟨n, d, hd, hnd⟩ := IsFractionRing.div_surjective (A := 𝓞 L) (v i)
      refine ⟨d, mem_nonZeroDivisors_iff_ne_zero.1 hd, ?_⟩
      have hdL : (d : L) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 (mem_nonZeroDivisors_iff_ne_zero.1 hd)
      have h1 : (d : L) * v i = (n : L) := by
        rw [← hnd]
        exact mul_div_cancel₀ _ hdL
      rw [h1]
      exact n.2
    choose a ha_ne ha_int using hcoord
    refine ⟨∏ i : ι, a i, Finset.prod_ne_zero_iff.2 fun i _ ↦ ha_ne i,
      (mem_stdBasisLattice_iff _).2 fun i ↦ ?_⟩
    have hsplit : (∏ j : ι, a j : 𝓞 L) = (∏ j ∈ Finset.univ.erase i, a j) * a i :=
      (Finset.prod_erase_mul Finset.univ a (Finset.mem_univ i)).symm
    change algebraMap (𝓞 L) L (∏ j : ι, a j) * v i ∈ integralClosure ℤ L
    rw [hsplit, map_mul, mul_assoc]
    exact mul_mem (∏ j ∈ Finset.univ.erase i, a j).2 (ha_int i)
  choose d_gen hd_ne hd_mem using fun v : S ↦ hclear_one v.1
  let d : 𝓞 L := ∏ v ∈ S.attach, d_gen v
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ ↦ hd_ne v
  have hdL : (d : L) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 hd
  let dL_lie : Submodule (𝓞 L) (ι → L) := L_lie.map (d • LinearMap.id)
  have hd_le : dL_lie ≤ stdBasisLattice L ι := by
    rintro _ ⟨v, hv, rfl⟩
    rw [← hS] at hv
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by
        change d • (x + y) ∈ stdBasisLattice L ι
        rw [smul_add]; exact add_mem hx hy)
      (fun r x _ hx ↦ by
        change d • (r • x) ∈ stdBasisLattice L ι
        rw [smul_comm]; exact Submodule.smul_mem _ r hx) hv
    intro v hvS
    have hsplit : d = (∏ w ∈ S.attach.erase ⟨v, hvS⟩, d_gen w) * d_gen ⟨v, hvS⟩ :=
      (Finset.prod_erase_mul S.attach d_gen (Finset.mem_attach S ⟨v, hvS⟩)).symm
    change d • v ∈ stdBasisLattice L ι
    rw [hsplit, mul_smul]
    exact Submodule.smul_mem _ _ (hd_mem ⟨v, hvS⟩)
  have hdet_ne : detIdeal dL_lie hd_le ≠ ⊥ := by
    intro hbot
    let v : ι → dL_lie := fun r ↦ ⟨d • Pi.single r 1, ⟨Pi.single r 1, hstd (Submodule.subset_span ⟨r, rfl⟩), rfl⟩⟩
    let A_diag : Matrix ι ι (𝓞 L) :=
      Matrix.of fun r j ↦ ⟨(v r).1 j, (mem_stdBasisLattice_iff _).1 (hd_le (v r).2) j⟩
    have hmem : A_diag.det ∈ detIdeal dL_lie hd_le :=
      Submodule.subset_span ⟨v, rfl⟩
    rw [hbot, Ideal.mem_bot] at hmem
    have hmat : A_diag = Matrix.diagonal (fun _ : ι ↦ d) := by
      funext r j
      apply RingOfIntegers.ext
      by_cases h : r = j
      · subst h
        change (algebraMap (𝓞 L) L) d * ((Pi.single r (1 : L) : ι → L) r) =
          (algebraMap (𝓞 L) L) (Matrix.diagonal (fun _ : ι ↦ d) r r)
        simp
      · rw [Matrix.diagonal_apply_ne _ h]
        change (algebraMap (𝓞 L) L) d * ((Pi.single r (1 : L) : ι → L) j) = (algebraMap (𝓞 L) L) 0
        rw [Pi.single_eq_of_ne (Ne.symm h), mul_zero, map_zero]
    rw [hmat, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ] at hmem
    exact pow_ne_zero _ hd hmem
  have h_dd := dualLattice_dualLattice hd_le hdet_ne
  apply le_antisymm ?_ (le_dualLattice_dualLattice L_lie)
  intro v hv
  have hdv : d • v ∈ dualLattice (dualLattice dL_lie) := by
    intro w hw
    have hdw : d • w ∈ dualLattice L_lie := by
      intro u hu
      have h1 : ∑ i : ι, u i * ((d : L) * w i) = ∑ i : ι, ((d : L) * u i) * w i :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      change ∑ i : ι, u i * ((d : L) * w i) ∈ integralClosure ℤ L
      rw [h1]
      exact hw (d • u) ⟨u, hu, rfl⟩
    have h2 : ∑ i : ι, w i * ((d : L) * v i) = ∑ i : ι, ((d : L) * w i) * v i :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    change ∑ i : ι, w i * ((d : L) * v i) ∈ integralClosure ℤ L
    rw [h2]
    exact hv (d • w) hdw
  rw [h_dd] at hdv
  obtain ⟨u, huL, hdu⟩ := hdv
  have huv : u = v := by
    ext i
    exact mul_left_cancel₀ hdL (congrFun hdu i)
  exact huv ▸ huL

/-- **Local diagonal-unit equivalence of integral `𝓞 L`-lattices `R, M ≤ stdBasisLattice L ι`:**
at every finite place `q : FinPlace L`, `M` is locally `u • R` for a tuple of local units
`u : ι → 𝓞 L` (`∀ i, u i ∉ q.asIdeal`) up to a local unit clearing scalar `c ∉ q.asIdeal`.
Captures the exact geometric condition that `Ω^1_{A / 𝓞 L}` is locally cyclic of rank 1 over the
CM-type order ring `cmTypeOrderLattice P s L` with primitive coordinate projections `dz_τ`. -/
def LocallyDiagUnitEquiv {L : Type} [Field L] [NumberField L] {ι : Type} [Fintype ι] [DecidableEq ι]
    (R M : Submodule (𝓞 L) (ι → L)) : Prop :=
  ∀ q : FinPlace L,
    ∃ (c : 𝓞 L) (u : ι → 𝓞 L), c ∉ q.asIdeal ∧ (∀ i : ι, u i ∉ q.asIdeal) ∧
      (∀ v ∈ M, ∃ w ∈ R, ∀ i : ι, (c : L) * v i = (u i : L) * w i) ∧
      (∀ w ∈ R, (fun i : ι ↦ (c : L) * (u i : L) * w i) ∈ M)

/-- **Determinant-ideal invariance under local diagonal-unit equivalence:**
if `LocallyDiagUnitEquiv R M` and `detIdeal R hR ≠ ⊥`, then `detIdeal M hM = detIdeal R hR`. -/
theorem detIdeal_eq_of_locally_diag_unit {L : Type} [Field L] [NumberField L] {ι : Type}
    [Fintype ι] [DecidableEq ι] {R M : Submodule (𝓞 L) (ι → L)}
    (hR : R ≤ stdBasisLattice L ι) (hM : M ≤ stdBasisLattice L ι)
    (hR_ne : detIdeal R hR ≠ ⊥) (heq : LocallyDiagUnitEquiv R M) :
    detIdeal M hM = detIdeal R hR := by
  -- Helper: there exists at least one finite place `q₀ : FinPlace L` (above `2`).
  have h_exists_q : Nonempty (FinPlace L) := by
    have h_ne_top : Ideal.span {(2 : 𝓞 L)} ≠ ⊤ := by
      intro htop
      have h1 : (Ideal.span {(2 : 𝓞 L)}).absNorm = 1 := by rw [htop, Ideal.absNorm_top]
      have h2 : (Ideal.span {(2 : 𝓞 L)}).absNorm = 2 ^ Module.finrank ℚ L := by
        rw [Ideal.absNorm_span_singleton]
        have h3 : Algebra.norm ℤ ((2 : ℤ) : 𝓞 L) = (2 : ℤ) ^ Module.finrank ℚ L := by
          simpa [NumberField.RingOfIntegers.rank L] using
            Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 L) (2 : ℤ)
        rw [show (2 : 𝓞 L) = ((2 : ℤ) : 𝓞 L) from (Int.cast_ofNat 2).symm, h3,
          Int.natAbs_pow]
        rfl
      rw [h2] at h1
      have hgt : 1 < 2 ^ Module.finrank ℚ L := one_lt_pow₀ (by norm_num) Module.finrank_pos.ne'
      omega
    obtain ⟨𝔓, h𝔓_max, h𝔓_le⟩ := Ideal.exists_le_maximal _ h_ne_top
    have h2_mem : (2 : 𝓞 L) ∈ 𝔓 := h𝔓_le (Ideal.subset_span rfl)
    have h𝔓_ne : 𝔓 ≠ ⊥ := fun h0 ↦ by
      rw [h0, Ideal.mem_bot] at h2_mem
      exact two_ne_zero h2_mem
    exact ⟨⟨𝔓, h𝔓_max.isPrime, h𝔓_ne⟩⟩
  have h_scale_det (q : FinPlace L) :
      ∃ (c : 𝓞 L) (u : ι → 𝓞 L), c ∉ q.asIdeal ∧ (∀ i, u i ∉ q.asIdeal) ∧
        Ideal.span {c ^ Fintype.card ι} * detIdeal M hM ≤ detIdeal R hR ∧
        Ideal.span {c ^ Fintype.card ι * ∏ i : ι, u i} * detIdeal R hR ≤ detIdeal M hM := by
    obtain ⟨c, u, hc, hu, hMR, hRM⟩ := heq q
    refine ⟨c, u, hc, hu, ?_, ?_⟩
    · rw [Ideal.mul_le]
      intro a ha b hb
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 ha
      have h_mul : ∀ y ∈ detIdeal M hM, c ^ Fintype.card ι * y ∈ detIdeal R hR := by
        intro y hy
        rw [detIdeal] at hy
        refine Submodule.span_induction ?_ (by simp)
          (fun x₁ x₂ _ _ h₁ h₂ ↦ by rw [mul_add]; exact Ideal.add_mem _ h₁ h₂)
          (fun s x _ hx ↦ by
            change c ^ Fintype.card ι * (s * x) ∈ detIdeal R hR
            rw [mul_left_comm]
            exact Ideal.mul_mem_left _ s hx) hy
        rintro _ ⟨v, rfl⟩
        choose w hwR hvw using fun r : ι ↦ hMR (v r).1 (v r).2
        let Av : Matrix ι ι (𝓞 L) :=
          Matrix.of fun r j ↦ ⟨(v r).1 j, (mem_stdBasisLattice_iff _).1 (hM (v r).2) j⟩
        let Aw : Matrix ι ι (𝓞 L) :=
          Matrix.of fun r j ↦ ⟨w r j, (mem_stdBasisLattice_iff _).1 (hR (hwR r)) j⟩
        have hmat : c • Av = Aw * Matrix.diagonal u := by
          funext r j
          apply RingOfIntegers.ext
          change (algebraMap (𝓞 L) L) (c * Av r j) = (algebraMap (𝓞 L) L) ((Aw * Matrix.diagonal u) r j)
          rw [map_mul, Matrix.mul_diagonal, map_mul]
          exact (hvw r j).trans (mul_comm _ _)
        have hdet := congrArg Matrix.det hmat
        rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_diagonal] at hdet
        change c ^ Fintype.card ι * Av.det ∈ detIdeal R hR
        rw [hdet, mul_comm]
        exact Ideal.mul_mem_left _ _ (Submodule.subset_span ⟨fun r ↦ ⟨w r, hwR r⟩, rfl⟩)
      have h1 : c ^ Fintype.card ι * r * b = r * (c ^ Fintype.card ι * b) := by ring
      rw [h1]
      exact Ideal.mul_mem_left _ r (h_mul b hb)
    · rw [Ideal.mul_le]
      intro a ha b hb
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 ha
      have h_mul : ∀ y ∈ detIdeal R hR, (c ^ Fintype.card ι * ∏ i : ι, u i) * y ∈ detIdeal M hM := by
        intro y hy
        rw [detIdeal] at hy
        refine Submodule.span_induction ?_ (by simp)
          (fun x₁ x₂ _ _ h₁ h₂ ↦ by rw [mul_add]; exact Ideal.add_mem _ h₁ h₂)
          (fun s x _ hx ↦ by
            change (c ^ Fintype.card ι * ∏ i : ι, u i) * (s * x) ∈ detIdeal M hM
            rw [mul_left_comm]
            exact Ideal.mul_mem_left _ s hx) hy
        rintro _ ⟨w, rfl⟩
        let v : ι → M := fun r ↦ ⟨fun i ↦ (c : L) * (u i : L) * (w r).1 i, hRM (w r).1 (w r).2⟩
        let Av : Matrix ι ι (𝓞 L) :=
          Matrix.of fun r j ↦ ⟨(v r).1 j, (mem_stdBasisLattice_iff _).1 (hM (v r).2) j⟩
        let Aw : Matrix ι ι (𝓞 L) :=
          Matrix.of fun r j ↦ ⟨(w r).1 j, (mem_stdBasisLattice_iff _).1 (hR (w r).2) j⟩
        have hmat : Av = c • (Aw * Matrix.diagonal u) := by
          funext r j
          apply RingOfIntegers.ext
          change (c : L) * (u j : L) * (w r).1 j =
            (algebraMap (𝓞 L) L) (c * (Aw * Matrix.diagonal u) r j)
          rw [map_mul, Matrix.mul_diagonal, map_mul]
          change (c : L) * (u j : L) * (w r).1 j = (c : L) * ((w r).1 j * (u j : L))
          ring
        have hdet := congrArg Matrix.det hmat
        rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_diagonal] at hdet
        change (c ^ Fintype.card ι * ∏ i : ι, u i) * Aw.det ∈ detIdeal M hM
        have hdet' : (c ^ Fintype.card ι * ∏ i : ι, u i) * Aw.det = Av.det := by
          rw [hdet]; ring
        rw [hdet']
        exact Submodule.subset_span ⟨v, rfl⟩
      have h1 : (c ^ Fintype.card ι * ∏ i : ι, u i) * r * b =
          r * ((c ^ Fintype.card ι * ∏ i : ι, u i) * b) := by ring
      rw [h1]
      exact Ideal.mul_mem_left _ r (h_mul b hb)
  have hM_ne : detIdeal M hM ≠ ⊥ := by
    obtain ⟨q₀⟩ := h_exists_q
    obtain ⟨c, u, hc, hu, -, hle⟩ := h_scale_det q₀
    intro hbot
    rw [hbot, le_bot_iff, Ideal.mul_eq_bot] at hle
    rcases hle with h0 | h0
    · rw [Ideal.span_singleton_eq_bot] at h0
      have hc0 : c ≠ 0 := fun h ↦ hc (h ▸ zero_mem _)
      have hu0 : ∀ i, u i ≠ 0 := fun i h ↦ hu i (h ▸ zero_mem _)
      exact mul_ne_zero (pow_ne_zero _ hc0) (Finset.prod_ne_zero_iff.2 fun i _ ↦ hu0 i) h0
    · exact hR_ne h0
  -- Compare multiplicities at every height-one prime `q : FinPlace L`.
  have hmult_eq (q : FinPlace L) :
      multiplicity q.asIdeal (detIdeal M hM) = multiplicity q.asIdeal (detIdeal R hR) := by
    obtain ⟨c, u, hc, hu, hle1, hle2⟩ := h_scale_det q
    have hnot1 : ¬q.asIdeal ∣ Ideal.span {c ^ Fintype.card ι} := by
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact fun hmem ↦ hc (q.isPrime.mem_of_pow_mem _ hmem)
    have hnot2 : ¬q.asIdeal ∣ Ideal.span {c ^ Fintype.card ι * ∏ i : ι, u i} := by
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      intro hmem
      rcases q.isPrime.mem_or_mem hmem with h1 | h2
      · exact hc (q.isPrime.mem_of_pow_mem _ h1)
      · obtain ⟨i, _, hi⟩ := q.isPrime.prod_mem_iff.1 h2
        exact hu i hi
    have hfinM := FiniteMultiplicity.of_prime_left q.prime hM_ne
    have hfinR := FiniteMultiplicity.of_prime_left q.prime hR_ne
    have h1 : multiplicity q.asIdeal (detIdeal R hR) ≤ multiplicity q.asIdeal (detIdeal M hM) := by
      have hdvd : detIdeal R hR ∣ Ideal.span {c ^ Fintype.card ι} * detIdeal M hM :=
        Ideal.dvd_iff_le.2 hle1
      have hsc_ne : Ideal.span {c ^ Fintype.card ι} ≠ ⊥ := fun h0 ↦
        hnot1 (h0 ▸ dvd_zero _)
      have hfinP := FiniteMultiplicity.of_prime_left q.prime (mul_ne_zero hsc_ne hM_ne)
      have hem := emultiplicity_le_emultiplicity_of_dvd_right (a := q.asIdeal) hdvd
      rw [hfinR.emultiplicity_eq_multiplicity, hfinP.emultiplicity_eq_multiplicity,
        multiplicity_mul q.prime hfinP, multiplicity_eq_zero_of_not_dvd hnot1, zero_add] at hem
      exact Nat.cast_le.1 hem
    have h2 : multiplicity q.asIdeal (detIdeal M hM) ≤ multiplicity q.asIdeal (detIdeal R hR) := by
      have hdvd : detIdeal M hM ∣ Ideal.span {c ^ Fintype.card ι * ∏ i : ι, u i} * detIdeal R hR :=
        Ideal.dvd_iff_le.2 hle2
      have hsc_ne : Ideal.span {c ^ Fintype.card ι * ∏ i : ι, u i} ≠ ⊥ := fun h0 ↦
        hnot2 (h0 ▸ dvd_zero _)
      have hfinP := FiniteMultiplicity.of_prime_left q.prime (mul_ne_zero hsc_ne hR_ne)
      have hem := emultiplicity_le_emultiplicity_of_dvd_right (a := q.asIdeal) hdvd
      rw [hfinM.emultiplicity_eq_multiplicity, hfinP.emultiplicity_eq_multiplicity,
        multiplicity_mul q.prime hfinP, multiplicity_eq_zero_of_not_dvd hnot2, zero_add] at hem
      exact Nat.cast_le.1 hem
    exact le_antisymm h2 h1
  -- Two nonzero ideals of `𝓞 L` with equal multiplicity at every prime are equal.
  have hfac_eq :
      UniqueFactorizationMonoid.normalizedFactors (detIdeal M hM) =
        UniqueFactorizationMonoid.normalizedFactors (detIdeal R hR) := by
    ext Q
    by_cases hQ : Q.IsPrime ∧ Q ≠ ⊥
    · let q : FinPlace L := ⟨Q, hQ.1, hQ.2⟩
      have hcnt (J : Ideal (𝓞 L)) (hJ : J ≠ ⊥) :
          Multiset.count Q (UniqueFactorizationMonoid.normalizedFactors J) =
            multiplicity q.asIdeal J := by
        have hfin := FiniteMultiplicity.of_prime_left q.prime hJ
        have hem := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors
          q.prime.irreducible hJ
        rw [hfin.emultiplicity_eq_multiplicity, normalize_eq] at hem
        exact (Nat.cast_injective hem).symm
      rw [hcnt _ hM_ne, hcnt _ hR_ne, hmult_eq q]
    · have hzero (J : Ideal (𝓞 L)) (hJ : J ≠ ⊥) :
          Multiset.count Q (UniqueFactorizationMonoid.normalizedFactors J) = 0 := by
        refine Multiset.count_eq_zero.2 fun hmem ↦ hQ ?_
        have h1 := (Ideal.mem_normalizedFactors_iff hJ).1 hmem
        exact ⟨h1.1, fun h0 ↦ hJ (le_bot_iff.1 (h0 ▸ h1.2))⟩
      rw [hzero _ hM_ne, hzero _ hR_ne]
  rw [← Ideal.prod_normalizedFactors_eq_self hM_ne, ← Ideal.prod_normalizedFactors_eq_self hR_ne,
    hfac_eq]

/-- **Lie-lattice index invariance under local diagonal-unit equivalence of the cotangent dual:**
if `stdBasisLattice L ι ≤ L_lie`, `L_lie.FG`, and `LocallyDiagUnitEquiv R (dualLattice L_lie)`,
then `[L_lie : stdBasisLattice L ι] = [dualLattice R : stdBasisLattice L ι]`. -/
theorem relIndex_eq_of_dual_locally_diag_unit {L : Type} [Field L] [NumberField L] {ι : Type}
    [Fintype ι] [DecidableEq ι] {R L_lie : Submodule (𝓞 L) (ι → L)}
    (hR : R ≤ stdBasisLattice L ι) (hR_ne : detIdeal R hR ≠ ⊥)
    (hstd : stdBasisLattice L ι ≤ L_lie) (hfg : L_lie.FG)
    (heq : LocallyDiagUnitEquiv R (dualLattice L_lie)) :
    (stdBasisLattice L ι).toAddSubgroup.relIndex L_lie.toAddSubgroup =
      (stdBasisLattice L ι).toAddSubgroup.relIndex (dualLattice R).toAddSubgroup := by
  have hM : dualLattice L_lie ≤ stdBasisLattice L ι := by
    calc dualLattice L_lie ≤ dualLattice (stdBasisLattice L ι) := dualLattice_antitone hstd
      _ = stdBasisLattice L ι := dualLattice_stdBasisLattice L ι
  have hdet_eq := detIdeal_eq_of_locally_diag_unit hR hM hR_ne heq
  have hM_ne : detIdeal (dualLattice L_lie) hM ≠ ⊥ := hdet_eq.symm ▸ hR_ne
  rw [← dualLattice_dualLattice_of_fg hstd hfg,
    relIndex_stdBasis_dualLattice_eq hM hM_ne,
    relIndex_stdBasis_dualLattice_eq hR hR_ne,
    ← absNorm_detIdeal_eq_relIndex hM hM_ne,
    ← absNorm_detIdeal_eq_relIndex hR hR_ne, hdet_eq]

end DedekindLatticeIndex

/-! ## §3. Master Subset Local Determinant Norm Theorem & Galois Ideal-Norm Averaging -/

section SubsetOrderLattice

open scoped Classical

/-- The prime ideal of `𝓞 E` induced by an embedding `ψ : E →ₐ[ℚ] ℂ` and `p`-adic place `ιₚ`,
defined directly as `{x : 𝓞 E | ‖ιₚ (ψ x)‖ < 1}` for ANY number field `E` (no `IsTotallyReal`). -/
def primeOfAlgHom (E : Type) [Field E] [NumberField E] (p : ℕ) [hp : Fact p.Prime]
    [New.PadicPlace p] (ψ : E →ₐ[ℚ] ℂ) : FinPlace E where
  asIdeal :=
    { carrier := {x : 𝓞 E | ‖(New.ιₚ (ψ (x : E)) : ℂ_[p])‖ < 1}
      add_mem' := fun {a b} ha hb ↦ by
        change ‖(New.ιₚ (ψ (algebraMap (𝓞 E) E (a + b))) : ℂ_[p])‖ < 1
        rw [map_add, map_add, map_add]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' := fun c {x} hx ↦ by
        change ‖(New.ιₚ (ψ (algebraMap (𝓞 E) E (c * x))) : ℂ_[p])‖ < 1
        rw [map_mul, map_mul, map_mul, norm_mul]
        have hc : ‖(New.ιₚ (ψ (c : E)) : ℂ_[p])‖ ≤ 1 :=
          New.norm_le_one_of_isIntegral New.ιₚ (c.2.map ψ.toRingHom.toIntAlgHom)
        exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans_lt hx }
  isPrime := by
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : 𝓞 E) ∈ (⊤ : Ideal (𝓞 E)) := trivial
      rw [← htop] at h1
      change ‖(New.ιₚ (ψ (1 : E)) : ℂ_[p])‖ < 1 at h1
      simp at h1
    · intro x y hxy
      change ‖(New.ιₚ (ψ (algebraMap (𝓞 E) E (x * y))) : ℂ_[p])‖ < 1 at hxy
      rw [map_mul, map_mul, map_mul, norm_mul] at hxy
      by_contra hnot
      push Not at hnot
      have hx1 : 1 ≤ ‖(New.ιₚ (ψ (x : E)) : ℂ_[p])‖ := not_lt.1 hnot.1
      have hy1 : 1 ≤ ‖(New.ιₚ (ψ (y : E)) : ℂ_[p])‖ := not_lt.1 hnot.2
      have h1 : (1 : ℝ) ≤ ‖(New.ιₚ (ψ (x : E)) : ℂ_[p])‖ * ‖(New.ιₚ (ψ (y : E)) : ℂ_[p])‖ := by
        nlinarith
      linarith
  ne_bot := by
    intro hbot
    have hp_mem : (p : 𝓞 E) ∈ ({x : 𝓞 E | ‖(New.ιₚ (ψ (x : E)) : ℂ_[p])‖ < 1} : Set (𝓞 E)) := by
      change ‖(New.ιₚ (ψ (algebraMap (𝓞 E) E (p : 𝓞 E))) : ℂ_[p])‖ < 1
      rw [map_natCast, map_natCast, map_natCast, New.norm_p_eq_inv]
      exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt)
    have hp0 : (p : 𝓞 E) = 0 := Ideal.mem_bot.1 (hbot ▸ hp_mem)
    exact hp.out.ne_zero (Nat.cast_eq_zero.1 hp0)

lemma mem_primeOfAlgHom_iff {E : Type} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime]
    [New.PadicPlace p] (ψ : E →ₐ[ℚ] ℂ) (x : 𝓞 E) :
    x ∈ (primeOfAlgHom E p ψ).asIdeal ↔ ‖(New.ιₚ (ψ (x : E)) : ℂ_[p])‖ < 1 :=
  Iff.rfl

lemma primeOfAlgHom_mem_finPlacesAbove {E : Type} [Field E] [NumberField E] {p : ℕ}
    [hp : Fact p.Prime] [New.PadicPlace p] (ψ : E →ₐ[ℚ] ℂ) :
    primeOfAlgHom E p ψ ∈ finPlacesAbove E p := by
  rw [mem_finPlacesAbove_iff hp.out, mem_primeOfAlgHom_iff]
  change ‖(New.ιₚ (ψ (algebraMap (𝓞 E) E (p : 𝓞 E))) : ℂ_[p])‖ < 1
  rw [map_natCast, map_natCast, map_natCast, New.norm_p_eq_inv]
  exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt)

lemma ramificationIdx_pos_of_mem_finPlacesAbove {E : Type} [Field E] [NumberField E]
    {p : ℕ} [hp : Fact p.Prime] {q : FinPlace E} (hq : q ∈ finPlacesAbove E p) :
    0 < q.asIdeal.ramificationIdx ℤ := by
  by_contra h0
  have he0 : q.asIdeal.ramificationIdx ℤ = 0 := by omega
  have hp_le : Ideal.span {(p : 𝓞 E)} ≤ q.asIdeal :=
    (Ideal.span_singleton_le_iff_mem _).2 ((mem_finPlacesAbove_iff hp.out).1 hq)
  rw [ERH.YuanZhangDisc.span_natCast_eq_prod_finPlacesAbove, ← Finset.mul_prod_erase _ _ hq,
    he0, pow_zero, one_mul] at hp_le
  obtain ⟨q', hq', hle'⟩ := (Ideal.IsPrime.prod_le q.isPrime).1 hp_le
  have heq : q'.asIdeal = q.asIdeal :=
    (q'.isPrime.isMaximal q'.ne_bot).eq_of_le q.isPrime.ne_top (q.isPrime.le_of_pow_le hle')
  exact (Finset.mem_erase.1 hq').1 (IsDedekindDomain.HeightOneSpectrum.ext heq)

/-- The embeddings `ψ : E →ₐ[ℚ] ℂ` inducing a finite place `q : FinPlace E` at `(p, ιₚ)`. -/
def algEmbFiber (E : Type) [Field E] [NumberField E] (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
    (q : FinPlace E) : Finset (E →ₐ[ℚ] ℂ) :=
  Finset.univ.filter fun ψ : E →ₐ[ℚ] ℂ ↦ primeOfAlgHom E p ψ = q

/-- If `y ∈ q ^ (N * e_q)` and `primeOfAlgHom E p ψ = q`, then `‖ιₚ (ψ y)‖ ≤ p ^ (-N)`
(for ANY number field `E`). -/
lemma norm_iota_le_pow_inv_of_mem_pow_mul_ramificationIdx_any
    {E : Type} [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]
    {q : FinPlace E} (hq : q ∈ finPlacesAbove E p) {N : ℕ} {y : 𝓞 E}
    (hy : y ∈ q.asIdeal ^ (N * q.asIdeal.ramificationIdx ℤ))
    {ψ : E →ₐ[ℚ] ℂ} (hψ : primeOfAlgHom E p ψ = q) :
    ‖(New.ιₚ (ψ (y : E)) : ℂ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ N := by
  let J : Ideal (𝓞 E) := ∏ q' ∈ (finPlacesAbove E p).erase q,
    q'.asIdeal ^ (N * q'.asIdeal.ramificationIdx ℤ)
  have hfac : Ideal.span {((p ^ N : ℕ) : 𝓞 E)} =
      q.asIdeal ^ (N * q.asIdeal.ramificationIdx ℤ) * J := by
    rw [Nat.cast_pow, ← Ideal.span_singleton_pow, ERH.YuanZhangDisc.span_natCast_eq_prod_finPlacesAbove,
      ← Finset.mul_prod_erase _ _ hq, mul_pow, ← pow_mul, mul_comm _ N, ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl fun q' _ ↦ ?_
    rw [← pow_mul, mul_comm]
  have hJ_not_le : ¬(J ≤ q.asIdeal) := by
    intro hle
    have hprime := q.isPrime
    obtain ⟨q', hq', hle'⟩ := (Ideal.IsPrime.prod_le hprime).1 hle
    have hle1 : q'.asIdeal ≤ q.asIdeal := hprime.le_of_pow_le hle'
    have hq'_max : q'.asIdeal.IsMaximal := q'.isPrime.isMaximal q'.ne_bot
    have heq : q'.asIdeal = q.asIdeal := hq'_max.eq_of_le hprime.ne_top hle1
    exact (Finset.mem_erase.1 hq').1 (IsDedekindDomain.HeightOneSpectrum.ext heq)
  obtain ⟨u, hu_J, hu_not_q⟩ := IsConcreteLE.not_le_iff_exists.1 hJ_not_le
  have hu_norm : ‖(New.ιₚ (ψ (u : E)) : ℂ_[p])‖ = 1 := by
    have hle : ‖(New.ιₚ (ψ (u : E)) : ℂ_[p])‖ ≤ 1 :=
      New.norm_le_one_of_isIntegral New.ιₚ (u.2.map ψ.toRingHom.toIntAlgHom)
    have hnot_lt : ¬‖(New.ιₚ (ψ (u : E)) : ℂ_[p])‖ < 1 := by
      rw [← mem_primeOfAlgHom_iff, hψ]
      exact hu_not_q
    exact le_antisymm hle (not_lt.1 hnot_lt)
  have huy_mem : y * u ∈ Ideal.span {((p ^ N : ℕ) : 𝓞 E)} := by
    rw [hfac]
    exact Ideal.mul_mem_mul hy hu_J
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.1 huy_mem
  have hz_le : ‖(New.ιₚ (ψ (z : E)) : ℂ_[p])‖ ≤ 1 :=
    New.norm_le_one_of_isIntegral New.ιₚ (z.2.map ψ.toRingHom.toIntAlgHom)
  have h_eq : ψ (u : E) * ψ (y : E) = ((p : ℂ) ^ N) * ψ (z : E) := by
    let φ : 𝓞 E →+* ℂ := ψ.toRingHom.comp (algebraMap (𝓞 E) E)
    have h1 : φ (y * u) = φ (((p ^ N : ℕ) : 𝓞 E) * z) := congrArg φ hz
    simp only [map_mul, Nat.cast_pow, map_pow, map_natCast] at h1
    change φ u * φ y = ((p : ℂ) ^ N) * φ z
    linear_combination h1
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
  calc ‖(New.ιₚ (ψ (y : E)) : ℂ_[p])‖
      = 1 * ‖(New.ιₚ (ψ (y : E)) : ℂ_[p])‖ := (one_mul _).symm
    _ = ‖(New.ιₚ (ψ (u : E) * ψ (y : E)) : ℂ_[p])‖ := by rw [map_mul, norm_mul, hu_norm]
    _ = ‖(New.ιₚ (((p : ℂ) ^ N) * ψ (z : E)) : ℂ_[p])‖ := by rw [h_eq]
    _ = ((p : ℝ)⁻¹) ^ N * ‖(New.ιₚ (ψ (z : E)) : ℂ_[p])‖ := by
          rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, New.norm_p_eq_inv]
    _ ≤ ((p : ℝ)⁻¹) ^ N := mul_le_of_le_one_right (pow_nonneg (inv_nonneg.2 hp_pos.le) N) hz_le

/-- Exact `p`-adic norm of any element `x : 𝓞 E` at `primeOfAlgHom E p ψ`:
`‖ιₚ (ψ x)‖ ^ e_q = (p⁻¹) ^ multiplicity q (Ideal.span {x})`. -/
lemma norm_iota_pow_ramificationIdx_eq {E : Type} [Field E] [NumberField E] {p : ℕ}
    [hp : Fact p.Prime] [New.PadicPlace p] (ψ : E →ₐ[ℚ] ℂ) {x : 𝓞 E} (hx : x ≠ 0) :
    ‖(New.ιₚ (ψ (x : E)) : ℂ_[p])‖ ^ (primeOfAlgHom E p ψ).asIdeal.ramificationIdx ℤ =
      ((p : ℝ)⁻¹) ^ multiplicity (primeOfAlgHom E p ψ).asIdeal (Ideal.span {x}) := by
  let q : FinPlace E := primeOfAlgHom E p ψ
  have hq : q ∈ finPlacesAbove E p := primeOfAlgHom_mem_finPlacesAbove ψ
  let e : ℕ := q.asIdeal.ramificationIdx ℤ
  let m : ℕ := multiplicity q.asIdeal (Ideal.span {x})
  have hfin : FiniteMultiplicity q.asIdeal (Ideal.span {x}) :=
    FiniteMultiplicity.of_prime_left q.prime (Ideal.span_singleton_eq_bot.not.2 hx)
  -- Factor `Ideal.span {x} = q^m * K` with `¬q ∣ K`, and `Ideal.span {p} = q^e * J` with `¬q ∣ J`.
  obtain ⟨K, hK⟩ := pow_multiplicity_dvd q.asIdeal (Ideal.span {x})
  have hK_not_le : ¬K ≤ q.asIdeal := by
    intro hle
    have hpow : q.asIdeal ^ (m + 1) ∣ Ideal.span {x} := by
      rw [hK, pow_succ]
      exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.2 hle)
    exact hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self m) hpow
  let J : Ideal (𝓞 E) := ∏ q' ∈ (finPlacesAbove E p).erase q, q'.asIdeal ^ q'.asIdeal.ramificationIdx ℤ
  have hp_fac : Ideal.span {(p : 𝓞 E)} = q.asIdeal ^ e * J := by
    rw [ERH.YuanZhangDisc.span_natCast_eq_prod_finPlacesAbove, ← Finset.mul_prod_erase _ _ hq]
  have hJ_not_le : ¬J ≤ q.asIdeal := by
    intro hle
    obtain ⟨q', hq', hle'⟩ := (Ideal.IsPrime.prod_le q.isPrime).1 hle
    have heq : q'.asIdeal = q.asIdeal :=
      (q'.isPrime.isMaximal q'.ne_bot).eq_of_le q.isPrime.ne_top (q.isPrime.le_of_pow_le hle')
    exact (Finset.mem_erase.1 hq').1 (IsDedekindDomain.HeightOneSpectrum.ext heq)
  -- Pick `u ∈ J^m \ q` and `v ∈ K^e \ q`; then `u * x^e ∈ span {p^m}` and `v * p^m ∈ span {x^e}`!
  have hJm_not : ¬J ^ m ≤ q.asIdeal := fun hle ↦ hJ_not_le (q.isPrime.le_of_pow_le hle)
  have hKe_not : ¬K ^ e ≤ q.asIdeal := fun hle ↦ hK_not_le (q.isPrime.le_of_pow_le hle)
  obtain ⟨u, hu_Jm, hu_not_q⟩ := IsConcreteLE.not_le_iff_exists.1 hJm_not
  obtain ⟨v, hv_Ke, hv_not_q⟩ := IsConcreteLE.not_le_iff_exists.1 hKe_not
  have hnorm_unit (w : 𝓞 E) (hw : w ∉ q.asIdeal) : ‖(New.ιₚ (ψ (w : E)) : ℂ_[p])‖ = 1 :=
    le_antisymm (New.norm_le_one_of_isIntegral New.ιₚ (w.2.map ψ.toRingHom.toIntAlgHom))
      (not_lt.1 (by rwa [← mem_primeOfAlgHom_iff]))
  have hu1 : ‖(New.ιₚ (ψ (u : E)) : ℂ_[p])‖ = 1 := hnorm_unit u hu_not_q
  have hv1 : ‖(New.ιₚ (ψ (v : E)) : ℂ_[p])‖ = 1 := hnorm_unit v hv_not_q
  have h1 : u * x ^ e ∈ Ideal.span {((p : 𝓞 E) ^ m)} := by
    rw [← Ideal.span_singleton_pow, hp_fac, mul_pow, ← pow_mul, mul_comm e m]
    have hxe : x ^ e ∈ q.asIdeal ^ (m * e) * K ^ e := by
      have hsp : Ideal.span {x ^ e} = q.asIdeal ^ (m * e) * K ^ e := by
        rw [← Ideal.span_singleton_pow, hK, mul_pow, ← pow_mul]
      rw [← hsp]
      exact Ideal.subset_span rfl
    have hle : q.asIdeal ^ (m * e) * K ^ e ≤ q.asIdeal ^ (m * e) := Ideal.mul_le_left
    rw [mul_comm u]
    exact Ideal.mul_mem_mul (hle hxe) hu_Jm
  have h2 : v * (p : 𝓞 E) ^ m ∈ Ideal.span {x ^ e} := by
    rw [← Ideal.span_singleton_pow, hK, mul_pow, ← pow_mul]
    have hpm : (p : 𝓞 E) ^ m ∈ q.asIdeal ^ (m * e) * J ^ m := by
      have hsp : Ideal.span {(p : 𝓞 E) ^ m} = q.asIdeal ^ (m * e) * J ^ m := by
        rw [← Ideal.span_singleton_pow, hp_fac, mul_pow, ← pow_mul, mul_comm e m]
      rw [← hsp]
      exact Ideal.subset_span rfl
    have hle : q.asIdeal ^ (m * e) * J ^ m ≤ q.asIdeal ^ (m * e) := Ideal.mul_le_left
    rw [mul_comm v]
    exact Ideal.mul_mem_mul (hle hpm) hv_Ke
  obtain ⟨z₁, hz₁⟩ := Ideal.mem_span_singleton.1 h1
  obtain ⟨z₂, hz₂⟩ := Ideal.mem_span_singleton.1 h2
  have hle1 : ‖(New.ιₚ (ψ (x : E)) : ℂ_[p])‖ ^ e ≤ ((p : ℝ)⁻¹) ^ m := by
    have h := congrArg (fun a : 𝓞 E ↦ ‖(New.ιₚ (ψ (a : E)) : ℂ_[p])‖) hz₁
    simp only [map_mul, map_pow, map_natCast, norm_mul, norm_pow, hu1, one_mul,
      New.norm_p_eq_inv] at h
    rw [h]
    exact mul_le_of_le_one_right (by positivity)
      (New.norm_le_one_of_isIntegral New.ιₚ (z₁.2.map ψ.toRingHom.toIntAlgHom))
  have hle2 : ((p : ℝ)⁻¹) ^ m ≤ ‖(New.ιₚ (ψ (x : E)) : ℂ_[p])‖ ^ e := by
    have h := congrArg (fun a : 𝓞 E ↦ ‖(New.ιₚ (ψ (a : E)) : ℂ_[p])‖) hz₂
    simp only [map_mul, map_pow, map_natCast, norm_mul, norm_pow, hv1, one_mul,
      New.norm_p_eq_inv] at h
    rw [h]
    exact mul_le_of_le_one_right (by positivity)
      (New.norm_le_one_of_isIntegral New.ιₚ (z₂.2.map ψ.toRingHom.toIntAlgHom))
  exact le_antisymm hle1 hle2

/-- Exact `p`-adic characterization of `((p : ℝ)⁻¹) ^ ((multiplicity q I : ℝ) / e_q)` for any
nonzero ideal `I : Ideal (𝓞 L)` at `q = primeOfAlgHom L p ψ`. -/
lemma ideal_padicNorm_eq_of_le_and_exists
    {L : Type} [Field L] [NumberField L] {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]
    (ψ : L →ₐ[ℚ] ℂ) {I : Ideal (𝓞 L)} (hI : I ≠ ⊥) {r : ℝ} (hr : 0 < r)
    (hle : ∀ x ∈ I, ‖(New.ιₚ (ψ (x : L)) : ℂ_[p])‖ ≤ r)
    (hex : ∃ x ∈ I, ‖(New.ιₚ (ψ (x : L)) : ℂ_[p])‖ = r) :
    ((p : ℝ)⁻¹) ^ ((multiplicity (primeOfAlgHom L p ψ).asIdeal I : ℝ) /
        ((primeOfAlgHom L p ψ).asIdeal.ramificationIdx ℤ : ℝ)) = r := by
  let q : FinPlace L := primeOfAlgHom L p ψ
  have hq : q ∈ finPlacesAbove L p := primeOfAlgHom_mem_finPlacesAbove ψ
  let e : ℕ := q.asIdeal.ramificationIdx ℤ
  have he_pos : 0 < e := ramificationIdx_pos_of_mem_finPlacesAbove hq
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
  -- Raise both sides to the `e`-th power!
  have h_pow_eq : ((p : ℝ)⁻¹) ^ multiplicity q.asIdeal I = r ^ e := by
    have hfinI : FiniteMultiplicity q.asIdeal I := FiniteMultiplicity.of_prime_left q.prime hI
    -- `r ^ e ≤ (p⁻¹) ^ mult q I`: apply `norm_iota_pow_ramificationIdx_eq` to the attaining `x ∈ I`.
    obtain ⟨x, hxI, hxr⟩ := hex
    have hx_ne : x ≠ 0 := fun h0 ↦ hr.ne' (by simpa [h0] using hxr.symm)
    have hfinx : FiniteMultiplicity q.asIdeal (Ideal.span {x}) :=
      FiniteMultiplicity.of_prime_left q.prime (Ideal.span_singleton_eq_bot.not.2 hx_ne)
    have hmx_ge : multiplicity q.asIdeal I ≤ multiplicity q.asIdeal (Ideal.span {x}) := by
      have hdvd : I ∣ Ideal.span {x} := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hxI)
      have hem := emultiplicity_le_emultiplicity_of_dvd_right (a := q.asIdeal) hdvd
      rw [hfinI.emultiplicity_eq_multiplicity, hfinx.emultiplicity_eq_multiplicity] at hem
      exact Nat.cast_le.1 hem
    have hle_right : r ^ e ≤ ((p : ℝ)⁻¹) ^ multiplicity q.asIdeal I := by
      rw [← hxr, norm_iota_pow_ramificationIdx_eq ψ hx_ne]
      exact pow_le_pow_of_le_one (inv_nonneg.2 hp_pos.le)
        (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 hp.out.one_lt.le)) hmx_ge
    -- `(p⁻¹) ^ mult q I ≤ r ^ e`: pick `y ∈ I \ q ^ (mult q I + 1)`.
    have hnot_le : ¬I ≤ q.asIdeal ^ (multiplicity q.asIdeal I + 1) := fun hle_pow ↦
      hfinI.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _) (Ideal.dvd_iff_le.2 hle_pow)
    obtain ⟨y, hyI, hy_not⟩ := IsConcreteLE.not_le_iff_exists.1 hnot_le
    have hy_ne : y ≠ 0 := fun h0 ↦ hy_not (h0 ▸ zero_mem _)
    have hmy_le : multiplicity q.asIdeal (Ideal.span {y}) ≤ multiplicity q.asIdeal I := by
      by_contra hgt
      push Not at hgt
      have hpow : q.asIdeal ^ (multiplicity q.asIdeal I + 1) ∣ Ideal.span {y} :=
        (pow_dvd_pow q.asIdeal hgt).trans (pow_multiplicity_dvd q.asIdeal (Ideal.span {y}))
      exact hy_not ((Ideal.span_singleton_le_iff_mem _).1 (Ideal.le_of_dvd hpow))
    have hle_left : ((p : ℝ)⁻¹) ^ multiplicity q.asIdeal I ≤ r ^ e := by
      calc ((p : ℝ)⁻¹) ^ multiplicity q.asIdeal I
          ≤ ((p : ℝ)⁻¹) ^ multiplicity q.asIdeal (Ideal.span {y}) :=
            pow_le_pow_of_le_one (inv_nonneg.2 hp_pos.le)
              (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 hp.out.one_lt.le)) hmy_le
        _ = ‖(New.ιₚ (ψ (y : L)) : ℂ_[p])‖ ^ e := (norm_iota_pow_ramificationIdx_eq ψ hy_ne).symm
        _ ≤ r ^ e := pow_le_pow_left₀ (norm_nonneg _) (hle y hyI) e
    exact le_antisymm hle_left hle_right
  have he_ne : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.2 he_pos.ne'
  have h1 : (((p : ℝ)⁻¹) ^ ((multiplicity q.asIdeal I : ℝ) / (e : ℝ))) ^ e = r ^ e := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.2 hp_pos.le),
      div_mul_cancel₀ _ he_ne, Real.rpow_natCast]
    exact h_pow_eq
  exact (pow_left_inj₀ (Real.rpow_nonneg (inv_nonneg.2 hp_pos.le) _) hr.le he_pos.ne').1 h1

/-- The closed unit ball `{x : ℂ_[p] | ‖x‖ ≤ 1}` as a commutative subring of `ℂ_[p]`. -/
def unitBallSubring (p : ℕ) [Fact p.Prime] : Subring ℂ_[p] where
  carrier := {x : ℂ_[p] | ‖x‖ ≤ 1}
  mul_mem' := fun {a b} ha hb ↦ by
    change ‖a * b‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg b) ha).trans hb
  one_mem' := by simp
  add_mem' := fun {a b} ha hb ↦ by
    change ‖a + b‖ ≤ 1
    exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' := fun {a} ha ↦ by
    change ‖-a‖ ≤ 1
    rwa [norm_neg]

/-- **Universal block-alternant divisibility over any commutative ring `R`:**
given a finite partition `b : ι → α` (with blocks `S a := {i | b i = a}` indexed by `Fin #(S a)`),
elements `z : ι → R`, finite exponent sets `t : α → Finset ℕ`, and block-indexed coefficients
`c : ι → (a : α) → ℕ → R`, the product of the block Vandermonde determinants divides
`(Matrix.of fun r i ↦ ∑ j ∈ t (b i), c r (b i) j * z i ^ j).det`. -/
theorem prod_vandermonde_det_dvd_block_sum {R : Type*} [CommRing R]
    {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (b : ι → α)
    (e_blk : ∀ a : α, Fin (Finset.univ.filter fun i : ι ↦ b i = a).card ≃
      {i : ι // b i = a})
    (z : ι → R) (t : α → Finset ℕ) (c : ι → α → ℕ → R) :
    (∏ a : α, (Matrix.vandermonde (fun k ↦ z (e_blk a k).1)).det) ∣
      (Matrix.of fun r i : ι ↦ ∑ j ∈ t (b i), c r (b i) j * z i ^ j).det := by
  -- Reindex `ι` by `Σ a : α, Fin #(S a)` via `e_blk`.
  let n (a : α) : ℕ := (Finset.univ.filter fun i : ι ↦ b i = a).card
  let ι' := Σ a : α, Fin (n a)
  let e_all : ι' ≃ ι :=
    Equiv.ofBijective (fun p : ι' ↦ (e_blk p.1 p.2).1)
      ⟨fun ⟨a₁, k₁⟩ ⟨a₂, k₂⟩ h ↦ by
        have hba : a₁ = a₂ := (e_blk a₁ k₁).2.symm.trans ((congrArg b h).trans (e_blk a₂ k₂).2)
        subst hba
        exact congrArg (Sigma.mk a₁) ((e_blk a₁).injective (Subtype.ext h)),
       fun i ↦ ⟨⟨b i, (e_blk (b i)).symm ⟨i, rfl⟩⟩, congrArg Subtype.val ((e_blk (b i)).apply_symm_apply ⟨i, rfl⟩)⟩⟩
  let M : Matrix ι ι R := Matrix.of fun r i ↦ ∑ j ∈ t (b i), c r (b i) j * z i ^ j
  rw [← Matrix.det_submatrix_equiv_self e_all M]
  let z' (p : ι') : R := z (e_all p)
  let c' (q : ι') (a : α) (j : ℕ) : R := c (e_all q) a j
  have hM_sub : M.submatrix e_all e_all =
      Matrix.of fun q p : ι' ↦ ∑ j ∈ t p.1, c' q p.1 j * z' p ^ j := by
    ext q p
    have hbp : b (e_all p) = p.1 := (e_blk p.1 p.2).2
    simp [M, c', z', hbp]
  rw [hM_sub]
  -- Expand determinant along columns `p : ι'` directly via `Matrix.det_apply`.
  let S_all : Finset (ι' → ℕ) := Fintype.piFinset (fun p : ι' ↦ t p.1)
  have hexpand :
      (Matrix.of fun q p : ι' ↦ ∑ j ∈ t p.1, c' q p.1 j * z' p ^ j).det =
        ∑ f ∈ S_all, (∏ p : ι', z' p ^ f p) * (Matrix.of fun q p : ι' ↦ c' q p.1 (f p)).det := by
    rw [Matrix.det_apply]
    simp only [Matrix.of_apply]
    have hterm (σ : Equiv.Perm ι') :
        Equiv.Perm.sign σ • ∏ p : ι', ∑ j ∈ t p.1, c' (σ p) p.1 j * z' p ^ j =
          ∑ f ∈ S_all, Equiv.Perm.sign σ •
            ((∏ p : ι', z' p ^ f p) * ∏ p : ι', c' (σ p) p.1 (f p)) := by
      rw [Finset.prod_univ_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      congr 1
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ ↦ mul_comm _ _
    rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
    ring
  rw [hexpand]
  -- Restrict to `f ∈ S_all` that are injective on every block `Fin (n a)`.
  let S_inj : Finset (ι' → ℕ) :=
    S_all.filter fun f ↦ ∀ a : α, Function.Injective (fun k : Fin (n a) ↦ f ⟨a, k⟩)
  have hsum_inj :
      (∑ f ∈ S_all, (∏ p : ι', z' p ^ f p) * (Matrix.of fun q p : ι' ↦ c' q p.1 (f p)).det) =
        ∑ f ∈ S_inj, (∏ p : ι', z' p ^ f p) * (Matrix.of fun q p : ι' ↦ c' q p.1 (f p)).det := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun f hf hnot ↦ ?_).symm
    have hnot_inj : ¬∀ a : α, Function.Injective (fun k : Fin (n a) ↦ f ⟨a, k⟩) := fun h ↦
      hnot (Finset.mem_filter.2 ⟨hf, h⟩)
    push Not at hnot_inj
    obtain ⟨a, hnot_a⟩ := hnot_inj
    rw [Function.Injective] at hnot_a
    push Not at hnot_a
    obtain ⟨k₁, k₂, hfeq, hne⟩ := hnot_a
    have hne' : (⟨a, k₁⟩ : ι') ≠ ⟨a, k₂⟩ := fun h ↦ hne (by simpa using h)
    have hdet0 : (Matrix.of fun q p : ι' ↦ c' q p.1 (f p)).det = 0 :=
      Matrix.det_zero_of_column_eq hne' fun q ↦ by simp [hfeq]
    rw [hdet0, mul_zero]
  rw [hsum_inj]
  -- Group `f ∈ S_inj` by its block image tuple `imgs f : α → Finset ℕ`.
  let imgs (f : ι' → ℕ) : α → Finset ℕ := fun a ↦ Finset.univ.image (fun k : Fin (n a) ↦ f ⟨a, k⟩)
  rw [← Finset.sum_fiberwise_of_maps_to (t := S_inj.image imgs) (g := imgs)
    (fun f hf ↦ Finset.mem_image_of_mem imgs hf)]
  refine Finset.dvd_sum fun I hI ↦ ?_
  obtain ⟨f_rep, hf_rep, rfl⟩ := Finset.mem_image.1 hI
  have hf_rep_inj : ∀ a : α, Function.Injective (fun k : Fin (n a) ↦ f_rep ⟨a, k⟩) :=
    (Finset.mem_filter.1 hf_rep).2
  have hcard (a : α) : (imgs f_rep a).card = n a := by
    rw [Finset.card_image_of_injective _ (hf_rep_inj a), Finset.card_fin]
  -- Canonical strictly increasing representative `f₀` of the fiber `imgs = imgs f_rep`.
  let ord (a : α) : Fin (n a) ≃o imgs f_rep a :=
    (Finset.orderIsoOfFin (imgs f_rep a) (hcard a))
  let f₀ : ι' → ℕ := fun p ↦ (ord p.1 p.2).1
  let permToFun (σ : ∀ a : α, Equiv.Perm (Fin (n a))) : ι' → ℕ := fun p ↦ f₀ ⟨p.1, σ p.1 p.2⟩
  let blockPerm (σ : ∀ a : α, Equiv.Perm (Fin (n a))) : Equiv.Perm ι' :=
    Equiv.sigmaCongrRight σ
  have hfiber_sum :
      (∑ f ∈ S_inj.filter (fun f ↦ imgs f = imgs f_rep),
          (∏ p : ι', z' p ^ f p) * (Matrix.of fun q p : ι' ↦ c' q p.1 (f p)).det) =
        (Matrix.of fun q p : ι' ↦ c' q p.1 (f₀ p)).det *
          ∏ a : α, (Matrix.of fun r k : Fin (n a) ↦ z' ⟨a, k⟩ ^ (ord a r).1).det := by
    have hbij :
        (∑ f ∈ S_inj.filter (fun f ↦ imgs f = imgs f_rep),
            (∏ p : ι', z' p ^ f p) * (Matrix.of fun q p : ι' ↦ c' q p.1 (f p)).det) =
          ∑ σ : (∀ a : α, Equiv.Perm (Fin (n a))),
            (∏ p : ι', z' p ^ permToFun σ p) *
              (Matrix.of fun q p : ι' ↦ c' q p.1 (permToFun σ p)).det := by
      refine (Finset.sum_bij (fun σ _ ↦ permToFun σ) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
      · intro σ _
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun p ↦ ?_, ?_⟩, ?_⟩
        · have hmem : (ord p.1 (σ p.1 p.2)).1 ∈ imgs f_rep p.1 := (ord p.1 (σ p.1 p.2)).2
          obtain ⟨k₀, -, hk₀⟩ := Finset.mem_image.1 hmem
          change (ord p.1 (σ p.1 p.2)).1 ∈ t p.1
          rw [← hk₀]
          exact Fintype.mem_piFinset.1 (Finset.mem_filter.1 hf_rep).1 ⟨p.1, k₀⟩
        · intro a k₁ k₂ h
          exact (σ a).injective ((ord a).injective (Subtype.ext h))
        · funext a
          ext x
          change x ∈ Finset.univ.image (fun k : Fin (n a) ↦ (ord a (σ a k)).1) ↔ x ∈ imgs f_rep a
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨k, rfl⟩; exact (ord a (σ a k)).2
          · intro hx
            refine ⟨(σ a).symm ((ord a).symm ⟨x, hx⟩), ?_⟩
            simp
      · intro σ₁ _ σ₂ _ h
        funext a
        ext k
        have hk := congrFun h ⟨a, k⟩
        exact congrArg Fin.val ((ord a).injective (Subtype.ext hk))
      · intro f hf
        obtain ⟨hf_inj, hf_imgs⟩ := Finset.mem_filter.1 hf
        have h_in (a : α) (k : Fin (n a)) : f ⟨a, k⟩ ∈ imgs f_rep a := by
          rw [← hf_imgs]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
        let φ (a : α) : Fin (n a) → Fin (n a) := fun k ↦ (ord a).symm ⟨f ⟨a, k⟩, h_in a k⟩
        have hφ_inj (a : α) : Function.Injective (φ a) := fun k₁ k₂ h ↦ by
          have h1 := congrArg (fun u ↦ (ord a u).1) h
          simp only [φ, OrderIso.apply_symm_apply] at h1
          exact (Finset.mem_filter.1 hf_inj).2 a h1
        refine ⟨fun a ↦ Equiv.ofBijective (φ a) ((Finite.injective_iff_bijective).1 (hφ_inj a)),
          Finset.mem_univ _, ?_⟩
        funext ⟨a, k⟩
        change (ord a ((ord a).symm ⟨f ⟨a, k⟩, h_in a k⟩)).1 = f ⟨a, k⟩
        simp
    rw [hbij]
    have hdet_perm (σ : ∀ a : α, Equiv.Perm (Fin (n a))) :
        (Matrix.of fun q p : ι' ↦ c' q p.1 (permToFun σ p)).det =
          (∏ a : α, Equiv.Perm.sign (σ a)) • (Matrix.of fun q p : ι' ↦ c' q p.1 (f₀ p)).det := by
      let C₀ : Matrix ι' ι' R := Matrix.of fun q p ↦ c' q p.1 (f₀ p)
      have hsub : (Matrix.of fun q p : ι' ↦ c' q p.1 (permToFun σ p)) =
          C₀.submatrix id (blockPerm σ) := by
        ext q ⟨a, k⟩
        rfl
      rw [hsub, Matrix.det_permute', ← zsmul_eq_mul, ← Units.smul_def]
      have hsign : Equiv.Perm.sign (blockPerm σ) = ∏ a : α, Equiv.Perm.sign (σ a) := by
        let single (a : α) (τ : Equiv.Perm (Fin (n a))) : Equiv.Perm ι' :=
          Equiv.sigmaCongrRight (fun a' ↦ if h : a' = a then h ▸ τ else Equiv.refl _)
        have h_single_eq (a : α) (τ : Equiv.Perm (Fin (n a))) (k : Fin (n a)) :
            single a τ ⟨a, k⟩ = ⟨a, τ k⟩ := by
          change (⟨a, (if h : a = a then h ▸ τ else Equiv.refl _) k⟩ : ι') = ⟨a, τ k⟩
          simp
        have h_single_ne (a a' : α) (h : a' ≠ a) (τ : Equiv.Perm (Fin (n a))) (k : Fin (n a')) :
            single a τ ⟨a', k⟩ = ⟨a', k⟩ := by
          change (⟨a', (if h' : a' = a then h' ▸ τ else Equiv.refl _) k⟩ : ι') = ⟨a', k⟩
          simp [h]
        have h_single_sign (a : α) (τ : Equiv.Perm (Fin (n a))) :
            Equiv.Perm.sign (single a τ) = Equiv.Perm.sign τ := by
          refine Equiv.Perm.swap_induction_on τ (by
            have h1 : single a 1 = 1 := Equiv.ext fun ⟨a', k⟩ ↦ by
              by_cases h : a' = a
              · subst h; rw [h_single_eq]; rfl
              · rw [h_single_ne a a' h]; rfl
            rw [h1, map_one, map_one]) fun τ x y hxy ih ↦ ?_
          have hmul : single a (Equiv.swap x y * τ) =
              Equiv.swap (⟨a, x⟩ : ι') ⟨a, y⟩ * single a τ := Equiv.ext fun ⟨a', k⟩ ↦ by
            by_cases h : a' = a
            · subst h
              rw [Equiv.Perm.mul_apply, h_single_eq, h_single_eq, Equiv.Perm.mul_apply]
              by_cases hx : τ k = x
              · rw [hx, Equiv.swap_apply_left, Equiv.swap_apply_left]
              · by_cases hy : τ k = y
                · rw [hy, Equiv.swap_apply_right, Equiv.swap_apply_right]
                · have hne1 : (⟨a', τ k⟩ : ι') ≠ ⟨a', x⟩ := fun h1 ↦ hx (eq_of_heq (Sigma.mk.inj_iff.1 h1).2)
                  have hne2 : (⟨a', τ k⟩ : ι') ≠ ⟨a', y⟩ := fun h1 ↦ hy (eq_of_heq (Sigma.mk.inj_iff.1 h1).2)
                  rw [Equiv.swap_apply_of_ne_of_ne hx hy, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
            · rw [Equiv.Perm.mul_apply, h_single_ne a a' h, h_single_ne a a' h]
              rw [Equiv.swap_apply_of_ne_of_ne (fun h1 ↦ h (congrArg Sigma.fst h1))
                (fun h1 ↦ h (congrArg Sigma.fst h1))]
          have hxy' : (⟨a, x⟩ : ι') ≠ ⟨a, y⟩ := fun h ↦ hxy (by simpa using h)
          rw [hmul, map_mul, map_mul, Equiv.Perm.sign_swap hxy, Equiv.Perm.sign_swap hxy', ih]
        have hprod_eq (s : Finset α) :
            Equiv.Perm.sign (Equiv.sigmaCongrRight
              (fun a ↦ if a ∈ s then σ a else Equiv.refl _)) =
              ∏ a ∈ s, Equiv.Perm.sign (σ a) := by
          induction s using Finset.induction with
          | empty =>
            have h1 : Equiv.sigmaCongrRight (fun a ↦ if a ∈ (∅ : Finset α) then σ a else Equiv.refl _) = 1 :=
              Equiv.ext fun ⟨a, k⟩ ↦ by simp
            rw [h1, map_one, Finset.prod_empty]
          | insert a s ha ih =>
            have hmul : Equiv.sigmaCongrRight (fun a' ↦ if a' ∈ insert a s then σ a' else Equiv.refl _) =
                single a (σ a) * Equiv.sigmaCongrRight (fun a' ↦ if a' ∈ s then σ a' else Equiv.refl _) :=
              Equiv.ext fun ⟨a', k⟩ ↦ by
                by_cases h : a' = a
                · subst h; simp [single, ha]
                · simp [single, h]
            rw [hmul, map_mul, h_single_sign, ih, Finset.prod_insert ha]
        have hfull := hprod_eq Finset.univ
        simpa [blockPerm] using hfull
      rw [hsign]
    have hprod_det :
        (∏ a : α, (Matrix.of fun r k : Fin (n a) ↦ z' ⟨a, k⟩ ^ (ord a r).1).det) =
          ∑ σ : (∀ a : α, Equiv.Perm (Fin (n a))),
            (∏ a : α, Equiv.Perm.sign (σ a)) • ∏ p : ι', z' p ^ permToFun σ p := by
      simp_rw [Matrix.det_apply]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp only [Units.smul_def, zsmul_eq_mul, Finset.prod_mul_distrib]
      rw [Units.coe_prod, Int.cast_prod]
      congr 1
      rw [Fintype.prod_sigma]
      exact Finset.prod_congr rfl fun a _ ↦ Finset.prod_congr rfl fun k _ ↦ rfl
    rw [hprod_det, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [hdet_perm σ]
    simp only [Units.smul_def, zsmul_eq_mul]
    ring
  rw [hfiber_sum]
  refine dvd_mul_of_dvd_right ?_ _
  refine Finset.prod_dvd_prod_of_dvd _ _ fun a _ ↦ ?_
  exact vandermonde_det_dvd_alternant (n a) (fun r ↦ (ord a r).1) (fun k ↦ z' ⟨a, k⟩)

/-- The subset order lattice `M(E, S, L) := span_{𝓞 L} { (ψ a)_{ψ ∈ S} | a ∈ 𝓞 E }` inside `S → L`. -/
def subsetOrderLattice (E : Type) [Field E] [NumberField E] (S : Finset (E →ₐ[ℚ] ℂ))
    (L : IntermediateField ℚ ℂ) [NumberField L]
    (hL : ∀ ψ ∈ S, ∀ x : E, ψ x ∈ L) : Submodule (𝓞 L) (S → L) :=
  Submodule.span (𝓞 L) (Set.range fun a : 𝓞 E ↦ fun ψ : S ↦ (⟨ψ.1 (a : E), hL ψ.1 ψ.2 a⟩ : L))

lemma subsetOrderLattice_le_stdBasisLattice (E : Type) [Field E] [NumberField E]
    (S : Finset (E →ₐ[ℚ] ℂ)) (L : IntermediateField ℚ ℂ) [NumberField L]
    (hL : ∀ ψ ∈ S, ∀ x : E, ψ x ∈ L) :
    subsetOrderLattice E S L hL ≤ stdBasisLattice L S := by
  rw [subsetOrderLattice, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  change (fun ψ : S ↦ (⟨ψ.1 (a : E), hL ψ.1 ψ.2 a⟩ : L)) ∈ stdBasisLattice L S
  rw [mem_stdBasisLattice_iff]
  intro ψ
  have hint : IsIntegral ℤ (ψ.1 (a : E)) := a.2.map ψ.1.toRingHom.toIntAlgHom
  exact isIntegral_algebraMap_iff.1 hint

/-- Chinese Remainder Theorem idempotents for `q ^ (N * e_q)` (`q ∈ finPlacesAbove E p`) for ANY
number field `E`. -/
lemma exists_crt_idempotents_any (E : Type) [Field E] [NumberField E]
    (p : ℕ) [Fact p.Prime] (N : ℕ) :
    ∃ g : FinPlace E → 𝓞 E,
      ∀ q ∈ finPlacesAbove E p,
        g q - 1 ∈ q.asIdeal ^ (N * q.asIdeal.ramificationIdx ℤ) ∧
        ∀ q' ∈ finPlacesAbove E p, q' ≠ q →
          g q ∈ q'.asIdeal ^ (N * q'.asIdeal.ramificationIdx ℤ) := by
  have h_one (q : FinPlace E) (hq : q ∈ finPlacesAbove E p) :
      ∃ g : 𝓞 E,
        g - 1 ∈ q.asIdeal ^ (N * q.asIdeal.ramificationIdx ℤ) ∧
        ∀ q' ∈ finPlacesAbove E p, q' ≠ q →
          g ∈ q'.asIdeal ^ (N * q'.asIdeal.ramificationIdx ℤ) := by
    let I_q : Ideal (𝓞 E) := q.asIdeal ^ (N * q.asIdeal.ramificationIdx ℤ)
    let J_q : Ideal (𝓞 E) := ∏ q' ∈ (finPlacesAbove E p).erase q,
      q'.asIdeal ^ (N * q'.asIdeal.ramificationIdx ℤ)
    have hcop : IsCoprime I_q J_q := by
      refine IsCoprime.prod_right fun q' hq' ↦ ?_
      have hne : q' ≠ q := (Finset.mem_erase.1 hq').1
      have hq_max : q.asIdeal.IsMaximal := q.isPrime.isMaximal q.ne_bot
      have hq'_max : q'.asIdeal.IsMaximal := q'.isPrime.isMaximal q'.ne_bot
      have h_ne_id : q.asIdeal ≠ q'.asIdeal := fun h ↦ hne (IsDedekindDomain.HeightOneSpectrum.ext h.symm)
      exact (Ideal.isCoprime_iff_sup_eq.2 (hq_max.coprime_of_ne hq'_max h_ne_id)).pow_left.pow_right
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1
      ((Ideal.isCoprime_iff_sup_eq.1 hcop) ▸ Submodule.mem_top : (1 : 𝓞 E) ∈ I_q ⊔ J_q)
    refine ⟨v, ?_, fun q' hq' hne ↦ ?_⟩
    · have h_eq : v - 1 = -u := by linear_combination huv
      rw [h_eq]; exact I_q.neg_mem hu
    · have hle : J_q ≤ q'.asIdeal ^ (N * q'.asIdeal.ramificationIdx ℤ) := by
        dsimp only [J_q]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hne, hq'⟩)]
        exact Ideal.mul_le_left
      exact hle hv
  refine ⟨fun q ↦ if hq : q ∈ finPlacesAbove E p then (h_one q hq).choose else 0,
    fun q hq ↦ ?_⟩
  simp only [dite_eq_left hq]
  exact (h_one q hq).choose_spec

/-- Every local monogenic generator `α q` separates distinct embeddings in `algEmbFiber E p q`. -/
lemma local_monogenic_gen_separates {E : Type} [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime]
    [New.PadicPlace p] {q : FinPlace E} (hq : q ∈ finPlacesAbove E p) {α : 𝓞 E}
    (hα_span : ∀ (N : ℕ) (x : 𝓞 E), ∃ c : Fin q.localDeg → ℤ,
      x - ∑ j : Fin q.localDeg, c j • α ^ (j : ℕ) ∈ q.asIdeal ^ (N * q.asIdeal.ramificationIdx ℤ))
    {ψ₁ ψ₂ : E →ₐ[ℚ] ℂ} (h₁ : primeOfAlgHom E p ψ₁ = q) (h₂ : primeOfAlgHom E p ψ₂ = q)
    (hne : ψ₁ ≠ ψ₂) :
    ψ₁ (α : E) ≠ ψ₂ (α : E) := by
  intro heq
  apply hne
  ext x
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) x
  have hO (y : 𝓞 E) : ψ₁ (y : E) = ψ₂ (y : E) := by
    have hnorm0 : ‖(New.ιₚ (ψ₁ (y : E) - ψ₂ (y : E)) : ℂ_[p])‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      by_contra hpos
      push Not at hpos
      have hpinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt)
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos hpinv_lt
      obtain ⟨c, hc⟩ := hα_span N y
      let rem : 𝓞 E := y - ∑ j : Fin q.localDeg, c j • α ^ (j : ℕ)
      have hrem1 : ‖(New.ιₚ (ψ₁ (rem : E)) : ℂ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ N :=
        norm_iota_le_pow_inv_of_mem_pow_mul_ramificationIdx_any hq hc h₁
      have hrem2 : ‖(New.ιₚ (ψ₂ (rem : E)) : ℂ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ N :=
        norm_iota_le_pow_inv_of_mem_pow_mul_ramificationIdx_any hq hc h₂
      have hdiff_eq : ψ₁ (y : E) - ψ₂ (y : E) = ψ₁ (rem : E) - ψ₂ (rem : E) := by
        simp only [rem, map_sub, map_sum, zsmul_eq_mul, map_mul, map_intCast, map_pow, heq]
        ring
      have hle : ‖(New.ιₚ (ψ₁ (y : E) - ψ₂ (y : E)) : ℂ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ N := by
        rw [hdiff_eq, map_sub, sub_eq_add_neg]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le hrem1 (by rw [norm_neg]; exact hrem2))
      linarith
    have hsub0 : (New.ιₚ (ψ₁ (y : E) - ψ₂ (y : E)) : ℂ_[p]) = 0 := norm_eq_zero.1 hnorm0
    exact sub_eq_zero.1 (New.ιₚ.injective (by simpa using hsub0))
  simp only [map_div₀]
  rw [hO a, hO b]

/-- **Card of `algEmbFiber E p q` equals `q.localDeg = e_q * f_q` for EVERY number field `E`!** -/
theorem card_algEmbFiber_eq_localDeg (E : Type) [Field E] [NumberField E] (p : ℕ)
    [hp : Fact p.Prime] [New.PadicPlace p] {q : FinPlace E} (hq : q ∈ finPlacesAbove E p) :
    (algEmbFiber E p q).card = q.localDeg := by
  have hle_all (q' : FinPlace E) (hq' : q' ∈ finPlacesAbove E p) :
      (algEmbFiber E p q').card ≤ q'.localDeg := by
    by_contra hgt
    push Not at hgt
    obtain ⟨α, -, hα_span⟩ := ERH.YuanZhangDisc.exists_local_monogenic_gen (k := E) (p := p) hq'
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
    let eS : Fin (q'.localDeg + 1) ≃ S := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
    let V : Matrix (Fin (q'.localDeg + 1)) (Fin (q'.localDeg + 1)) ℂ_[p] :=
      Matrix.vandermonde fun i ↦ New.ιₚ ((eS i).1 (α : E))
    have hV_ne : V.det ≠ 0 := by
      rw [Matrix.det_vandermonde]
      refine Finset.prod_ne_zero_iff.2 fun i _ ↦ Finset.prod_ne_zero_iff.2 fun j hj ↦ ?_
      have hne_idx : j ≠ i := ne_of_gt (Finset.mem_Ioi.1 hj)
      have hne_emb : (eS j).1 ≠ (eS i).1 := fun h ↦ hne_idx (eS.injective (Subtype.ext h))
      have hj_q : primeOfAlgHom E p (eS j).1 = q' := (Finset.mem_filter.1 (hS_sub (eS j).2)).2
      have hi_q : primeOfAlgHom E p (eS i).1 = q' := (Finset.mem_filter.1 (hS_sub (eS i).2)).2
      rw [← map_sub]
      exact (map_ne_zero_iff New.ιₚ New.ιₚ.injective).2
        (sub_ne_zero.2 (local_monogenic_gen_separates hq' hα_span hj_q hi_q hne_emb))
    have hV_norm0 : ‖V.det‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      by_contra hpos
      push Not at hpos
      have hpinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt)
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos hpinv_lt
      obtain ⟨c, hc⟩ := hα_span N (α ^ q'.localDeg)
      let V' : Matrix (Fin (q'.localDeg + 1)) (Fin (q'.localDeg + 1)) ℂ_[p] :=
        Matrix.of fun i k ↦
          if hk : (k : ℕ) < q'.localDeg then V i k
          else V i k - ∑ j : Fin q'.localDeg, (c j : ℂ_[p]) * V i ⟨j.1, Nat.lt_succ_of_lt j.2⟩
      have hV'_det : V'.det = V.det := by
        let U : Matrix (Fin (q'.localDeg + 1)) (Fin (q'.localDeg + 1)) ℂ_[p] :=
          Matrix.of fun k₁ k₂ ↦
            if k₁ = k₂ then 1
            else if (k₂ : ℕ) = q'.localDeg then
              if hk₁ : (k₁ : ℕ) < q'.localDeg then -(c ⟨k₁.1, hk₁⟩ : ℂ_[p]) else 0
            else 0
        have hU_tri : U.BlockTriangular id := by
          intro i j hij
          dsimp only [id, U, Matrix.of_apply]
          have hne : i ≠ j := ne_of_gt hij
          have hj_lt : (j : ℕ) < q'.localDeg := lt_of_lt_of_le hij (Nat.lt_succ_iff.1 i.2)
          simp [hne, hj_lt.ne]
        have hU_det : U.det = 1 := by
          rw [Matrix.det_of_isUpperTriangular hU_tri]
          exact Finset.prod_eq_one fun i _ ↦ by simp [U]
        have hVU : V * U = V' := by
          ext i k
          rw [Matrix.mul_apply]
          by_cases hk : (k : ℕ) < q'.localDeg
          · rw [Finset.sum_eq_single k]
            · simp [U, V', hk]
            · intro j _ hjk
              simp [U, hjk, hk.ne]
            · intro h; exact absurd (Finset.mem_univ k) h
          · have hk_eq : (k : ℕ) = q'.localDeg := by omega
            have h_split :
                (∑ j : Fin (q'.localDeg + 1), V i j * U j k) =
                  V i k * U k k + ∑ j ∈ Finset.univ.erase k, V i j * U j k :=
              (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
            rw [h_split]
            simp only [U, Matrix.of_apply, ↓reduceIte, mul_one, V', dite_eq_right hk]
            have hsum_eq :
                (∑ j ∈ Finset.univ.erase k,
                    V i j * if j = k then (1 : ℂ_[p]) else if (k : ℕ) = q'.localDeg then
                      if hj : (j : ℕ) < q'.localDeg then -(c ⟨j.1, hj⟩ : ℂ_[p]) else 0 else 0) =
                  -∑ j : Fin q'.localDeg, (c j : ℂ_[p]) * V i ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_bij (fun j hj ↦ ⟨j.1, by
                  have hjk : j ≠ k := (Finset.mem_erase.1 hj).1
                  have hj_lt := j.2
                  have hne_val : j.1 ≠ k.1 := fun heq ↦ hjk (Fin.ext heq)
                  omega⟩)
                (fun _ _ ↦ Finset.mem_univ _)
                (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg (fun x : Fin q'.localDeg ↦ x.1) h))
                (fun j _ ↦ ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩,
                  Finset.mem_erase.2 ⟨fun h ↦ by
                    have hval : j.1 = k.1 := congrArg Fin.val h
                    omega, Finset.mem_univ _⟩, Fin.ext rfl⟩)
                (fun j hj ↦ ?_)
              have hjk : j ≠ k := (Finset.mem_erase.1 hj).1
              have hne_val : j.1 ≠ k.1 := fun heq ↦ hjk (Fin.ext heq)
              have hj_lt : (j : ℕ) < q'.localDeg := by have := j.2; omega
              simp only [hjk, ↓reduceIte, hk_eq, hj_lt, ↓reduceDIte]
              ring
            rw [hsum_eq, sub_eq_add_neg]
        rw [← hVU, Matrix.det_mul, hU_det, mul_one]
      let V₀ : Matrix (Fin (q'.localDeg + 1)) (Fin (q'.localDeg + 1)) ℂ_[p] :=
        Matrix.of fun i k ↦ if (k : ℕ) < q'.localDeg then V i k else 0
      have hV₀_det : V₀.det = 0 := by
        refine Matrix.det_eq_zero_of_column_eq_zero (Fin.last q'.localDeg) fun i ↦ ?_
        simp [V₀]
      have hV_le (i k : Fin (q'.localDeg + 1)) : ‖V i k‖ ≤ 1 := by
        simp only [V, Matrix.vandermonde_apply, ← map_pow]
        have h1 : ‖(New.ιₚ ((eS i).1 ((α ^ (k : ℕ) : 𝓞 E) : E)) : ℂ_[p])‖ ≤ 1 :=
          New.norm_le_one_of_isIntegral New.ιₚ ((α ^ (k : ℕ)).2.map (eS i).1.toRingHom.toIntAlgHom)
        simpa using h1
      have hV'_last (i : Fin (q'.localDeg + 1)) (k : Fin (q'.localDeg + 1)) (hk : ¬(k : ℕ) < q'.localDeg) :
          ‖V' i k‖ ≤ ((p : ℝ)⁻¹) ^ N := by
        have hk_eq : (k : ℕ) = q'.localDeg := by omega
        have h_eq : V' i k = New.ιₚ ((eS i).1 ((α ^ q'.localDeg - ∑ j : Fin q'.localDeg, c j • α ^ (j : ℕ) : 𝓞 E) : E)) := by
          simp only [V', V, Matrix.of_apply, Matrix.vandermonde_apply, hk_eq]
          simp [map_sub, map_sum, map_pow, zsmul_eq_mul, map_mul, map_intCast]
        rw [h_eq]
        exact norm_iota_le_pow_inv_of_mem_pow_mul_ramificationIdx_any hq' hc
          ((Finset.mem_filter.1 (hS_sub (eS i).2)).2)
      have hV'_le (i k : Fin (q'.localDeg + 1)) : ‖V' i k‖ ≤ 1 := by
        by_cases hk : (k : ℕ) < q'.localDeg
        · simpa [V', hk] using hV_le i k
        · exact (hV'_last i k hk).trans (pow_le_one₀ (by positivity) hpinv_lt.le)
      have hV₀_le (i k : Fin (q'.localDeg + 1)) : ‖V₀ i k‖ ≤ 1 := by
        by_cases hk : (k : ℕ) < q'.localDeg
        · simpa [V₀, hk] using hV_le i k
        · simp [V₀, hk]
      have hdiff_le (i k : Fin (q'.localDeg + 1)) : ‖V' i k - V₀ i k‖ ≤ ((p : ℝ)⁻¹) ^ N := by
        by_cases hk : (k : ℕ) < q'.localDeg
        · simp [V', V₀, hk]
        · simpa [V₀, hk] using hV'_last i k hk
      have hpert := ERH.YuanZhangDisc.norm_det_sub_det_le (by positivity) hV'_le hV₀_le hdiff_le
      rw [hV'_det, hV₀_det, sub_zero] at hpert
      linarith
    exact hV_ne (norm_eq_zero.1 hV_norm0)
  have hsum_card : ∑ q' ∈ finPlacesAbove E p, (algEmbFiber E p q').card = Module.finrank ℚ E := by
    have hpart : (Finset.univ : Finset (E →ₐ[ℚ] ℂ)) =
        (finPlacesAbove E p).biUnion (algEmbFiber E p) := by
      ext ψ
      simp only [Finset.mem_univ, Finset.mem_biUnion, algEmbFiber, Finset.mem_filter, true_and, true_iff]
      exact ⟨primeOfAlgHom E p ψ, primeOfAlgHom_mem_finPlacesAbove ψ, rfl⟩
    have hdisj : Set.PairwiseDisjoint (finPlacesAbove E p : Set (FinPlace E)) (algEmbFiber E p) := by
      intro q₁ _ q₂ _ hne
      exact Finset.disjoint_left.2 fun ψ h1 h2 ↦
        hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    rw [← Finset.card_biUnion hdisj, ← hpart, Finset.card_univ, AlgHom.card ℚ E ℂ]
  have hsum_deg : ∑ q' ∈ finPlacesAbove E p, q'.localDeg = Module.finrank ℚ E := by
    have hp_ne : Ideal.span {(p : 𝓞 E)} ≠ ⊥ :=
      Ideal.span_singleton_eq_bot.not.2 (Nat.cast_ne_zero.2 hp.out.ne_zero)
    have h_abs_p : (Ideal.span {(p : 𝓞 E)}).absNorm = p ^ Module.finrank ℚ E := by
      rw [Ideal.absNorm_span_singleton]
      have h3 : Algebra.norm ℤ ((p : ℤ) : 𝓞 E) = (p : ℤ) ^ Module.finrank ℚ E := by
        simpa [NumberField.RingOfIntegers.rank E] using
          Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 E) (p : ℤ)
      rw [show (p : 𝓞 E) = ((p : ℤ) : 𝓞 E) from (Int.cast_natCast _).symm, h3,
        Int.natAbs_pow, Int.natAbs_natCast]
    have h_vp_lhs : (Ideal.span {(p : 𝓞 E)}).absNorm.factorization p = Module.finrank ℚ E := by
      rw [h_abs_p, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        hp.out.factorization_self, mul_one]
    have h_vp_rhs : (Ideal.span {(p : 𝓞 E)}).absNorm.factorization p =
        ∑ q' ∈ finPlacesAbove E p, q'.localDeg := by
      rw [absNorm_factorization_eq_sum_finPlacesAbove hp_ne hp.out]
      refine Finset.sum_congr rfl fun q' hq' ↦ ?_
      have hmult_eq : multiplicity q'.asIdeal (Ideal.span {(p : 𝓞 E)}) = q'.asIdeal.ramificationIdx ℤ := by
        rw [ERH.YuanZhangDisc.span_natCast_eq_prod_finPlacesAbove, ← Finset.mul_prod_erase _ _ hq']
        have hJ_ne : ∏ q'' ∈ (finPlacesAbove E p).erase q', q''.asIdeal ^ q''.asIdeal.ramificationIdx ℤ ≠ ⊥ :=
          Finset.prod_ne_zero_iff.2 fun q'' _ ↦ pow_ne_zero _ q''.ne_bot
        have hfin := FiniteMultiplicity.of_prime_left q'.prime
          (mul_ne_zero (pow_ne_zero (q'.asIdeal.ramificationIdx ℤ) q'.ne_bot) hJ_ne)
        rw [multiplicity_mul q'.prime hfin, multiplicity_pow_self q'.ne_bot q'.prime.not_isUnit]
        have hnot_dvd : ¬q'.asIdeal ∣ ∏ q'' ∈ (finPlacesAbove E p).erase q',
            q''.asIdeal ^ q''.asIdeal.ramificationIdx ℤ := by
          rw [Ideal.dvd_iff_le]
          intro hle
          obtain ⟨q'', hq'', hle''⟩ := (Ideal.IsPrime.prod_le q'.isPrime).1 hle
          have heq : q''.asIdeal = q'.asIdeal :=
            (q''.isPrime.isMaximal q''.ne_bot).eq_of_le q'.isPrime.ne_top (q'.isPrime.le_of_pow_le hle'')
          exact (Finset.mem_erase.1 hq'').1 (IsDedekindDomain.HeightOneSpectrum.ext heq)
        rw [multiplicity_eq_zero_of_not_dvd hnot_dvd, add_zero]
      rw [hmult_eq, mul_comm]
      rfl
    exact h_vp_rhs.symm.trans h_vp_lhs
  by_contra hne
  have hlt : (algEmbFiber E p q).card < q.localDeg := lt_of_le_of_ne (hle_all q hq) hne
  have hsum_lt := Finset.sum_lt_sum (fun q' hq' ↦ hle_all q' hq') ⟨q, hq, hlt⟩
  omega

/-- **Exact prime-by-prime `p`-adic ideal-norm averaging identity (for EVERY number field `L`,
ZERO Galois assumption needed!):**
`∑_{γ : L →ₐ[ℚ] ℂ} (multiplicity (primeOfAlgHom L p γ) I / ramificationIdx) = v_p(I.absNorm)`. -/
theorem sum_algHom_multiplicity_div_ramificationIdx_eq
    (L : Type) [Field L] [NumberField L] (p : ℕ) [hp : Fact p.Prime] [New.PadicPlace p]
    {I : Ideal (𝓞 L)} (hI : I ≠ ⊥) :
    ∑ γ : L →ₐ[ℚ] ℂ,
        ((multiplicity (primeOfAlgHom L p γ).asIdeal I : ℝ) /
          ((primeOfAlgHom L p γ).asIdeal.ramificationIdx ℤ : ℝ)) =
      (I.absNorm.factorization p : ℝ) := by
  have hpart : (Finset.univ : Finset (L →ₐ[ℚ] ℂ)) =
      (finPlacesAbove L p).biUnion (algEmbFiber L p) := by
    ext γ
    simp only [Finset.mem_univ, Finset.mem_biUnion, algEmbFiber, Finset.mem_filter, true_and, true_iff]
    exact ⟨primeOfAlgHom L p γ, primeOfAlgHom_mem_finPlacesAbove γ, rfl⟩
  have hdisj : Set.PairwiseDisjoint (finPlacesAbove L p : Set (FinPlace L)) (algEmbFiber L p) := by
    intro q₁ _ q₂ _ hne
    exact Finset.disjoint_left.2 fun γ h1 h2 ↦
      hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
  rw [hpart, Finset.sum_biUnion hdisj, absNorm_factorization_eq_sum_finPlacesAbove hI hp.out,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hconst : ∀ γ ∈ algEmbFiber L p q,
      ((multiplicity (primeOfAlgHom L p γ).asIdeal I : ℝ) /
        ((primeOfAlgHom L p γ).asIdeal.ramificationIdx ℤ : ℝ)) =
      (multiplicity q.asIdeal I : ℝ) / (q.asIdeal.ramificationIdx ℤ : ℝ) := by
    intro γ hγ
    rw [(Finset.mem_filter.1 hγ).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    card_algEmbFiber_eq_localDeg L p hq]
  have he_pos : 0 < q.asIdeal.ramificationIdx ℤ := ramificationIdx_pos_of_mem_finPlacesAbove hq
  have he_ne : (q.asIdeal.ramificationIdx ℤ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 he_pos.ne'
  change ((q.asIdeal.ramificationIdx ℤ * q.asIdeal.inertiaDeg ℤ : ℕ) : ℝ) *
      ((multiplicity q.asIdeal I : ℝ) / (q.asIdeal.ramificationIdx ℤ : ℝ)) =
    ((q.asIdeal.inertiaDeg ℤ * multiplicity q.asIdeal I : ℕ) : ℝ)
  push_cast
  field_simp [he_ne]

/-- Twist an embedding `ψ : E →ₐ[ℚ] ℂ` landing in `L` by any embedding `γ : L →ₐ[ℚ] ℂ`. -/
def twistEmb {E : Type} [Field E] [CharZero E] (L : IntermediateField ℚ ℂ) (γ : L →ₐ[ℚ] ℂ)
    (ψ : E →ₐ[ℚ] ℂ) (hψ : ∀ x : E, ψ x ∈ L) : E →ₐ[ℚ] ℂ where
  toFun x := γ ⟨ψ x, hψ x⟩
  map_one' := by
    have h : (⟨ψ 1, hψ 1⟩ : L) = 1 := Subtype.ext (map_one ψ)
    rw [h, map_one]
  map_mul' x y := by
    have h : (⟨ψ (x * y), hψ (x * y)⟩ : L) = ⟨ψ x, hψ x⟩ * ⟨ψ y, hψ y⟩ := Subtype.ext (map_mul ψ x y)
    rw [h, map_mul]
  map_zero' := by
    have h : (⟨ψ 0, hψ 0⟩ : L) = 0 := Subtype.ext (map_zero ψ)
    rw [h, map_zero]
  map_add' x y := by
    have h : (⟨ψ (x + y), hψ (x + y)⟩ : L) = ⟨ψ x, hψ x⟩ + ⟨ψ y, hψ y⟩ := Subtype.ext (map_add ψ x y)
    rw [h, map_add]
  commutes' q := by
    have h : (⟨ψ (algebraMap ℚ E q), hψ (algebraMap ℚ E q)⟩ : L) = algebraMap ℚ L q :=
      Subtype.ext (by simp)
    rw [h, AlgHom.commutes]

lemma twistEmb_injective {E : Type} [Field E] [CharZero E] (L : IntermediateField ℚ ℂ) (γ : L →ₐ[ℚ] ℂ)
    {ψ₁ ψ₂ : E →ₐ[ℚ] ℂ} {h₁ : ∀ x : E, ψ₁ x ∈ L} {h₂ : ∀ x : E, ψ₂ x ∈ L}
    (h : twistEmb L γ ψ₁ h₁ = twistEmb L γ ψ₂ h₂) : ψ₁ = ψ₂ := by
  ext x
  have hx := congrArg (fun f : E →ₐ[ℚ] ℂ ↦ f x) h
  exact congrArg Subtype.val (γ.injective hx)

/-- **Master Subset Local Determinant Norm Theorem (unconditional for EVERY number field `E`,
EVERY finite set of embeddings `S`, EVERY field `L` containing `ψ(E)`, EVERY embedding `γ : L →ₐ[ℚ] ℂ`,
and EVERY prime `p`):**
1. `detIdeal (subsetOrderLattice E S L hL) _ ≠ ⊥`;
2. `((p : ℝ)⁻¹) ^ (2 * multiplicity (primeOfAlgHom L p γ) (detIdeal (subsetOrderLattice E S L hL) _) / e)`
   equals the exact local Vandermonde product
   `∏ q ∈ finPlacesAbove E p, ∏ ψ₁ ∈ S_γ ∩ algEmbFiber E p q, ∏ ψ₂ ∈ (S_γ ∩ algEmbFiber E p q).erase ψ₁, ‖ιₚ (ψ₁ (α q) - ψ₂ (α q))‖`! -/
theorem norm_detIdeal_subsetOrderLattice_eq
    (E : Type) [Field E] [NumberField E] (S : Finset (E →ₐ[ℚ] ℂ))
    (L : IntermediateField ℚ ℂ) [NumberField L]
    (hL : ∀ ψ ∈ S, ∀ x : E, ψ x ∈ L)
    (γ : L →ₐ[ℚ] ℂ) (p : ℕ) [hp : Fact p.Prime] [New.PadicPlace p]
    (α : FinPlace E → 𝓞 E)
    (hα_span : ∀ q ∈ finPlacesAbove E p, ∀ (N : ℕ) (x : 𝓞 E),
      ∃ c : Fin q.localDeg → ℤ,
        x - ∑ j : Fin q.localDeg, c j • (α q) ^ (j : ℕ) ∈
          q.asIdeal ^ (N * q.asIdeal.ramificationIdx ℤ)) :
    let hsub := subsetOrderLattice_le_stdBasisLattice E S L hL
    let S_γ : Finset (E →ₐ[ℚ] ℂ) := S.attach.image fun ψ ↦ twistEmb L γ ψ.1 (hL ψ.1 ψ.2)
    detIdeal (subsetOrderLattice E S L hL) hsub ≠ ⊥ ∧
    ((p : ℝ)⁻¹) ^ ((2 * multiplicity (primeOfAlgHom L p γ).asIdeal
        (detIdeal (subsetOrderLattice E S L hL) hsub) : ℝ) /
        ((primeOfAlgHom L p γ).asIdeal.ramificationIdx ℤ : ℝ)) =
      ∏ q ∈ finPlacesAbove E p,
        ∏ ψ₁ ∈ S_γ ∩ algEmbFiber E p q,
          ∏ ψ₂ ∈ (S_γ ∩ algEmbFiber E p q).erase ψ₁,
            ‖(New.ιₚ (ψ₁ (α q : E) - ψ₂ (α q : E)) : ℂ_[p])‖ := by
  intro hsub S_γ
  let emb (ψ : S) : E →ₐ[ℚ] ℂ := twistEmb L γ ψ.1 (hL ψ.1 ψ.2)
  have hemb_inj : Function.Injective emb := fun ψ₁ ψ₂ h ↦ Subtype.ext (twistEmb_injective L γ h)
  -- Partition `S` by `b ψ := primeOfAlgHom E p (emb ψ) ∈ finPlacesAbove E p`.
  let b (ψ : S) : {q : FinPlace E // q ∈ finPlacesAbove E p} :=
    ⟨primeOfAlgHom E p (emb ψ), primeOfAlgHom_mem_finPlacesAbove (emb ψ)⟩
  let blk (q : {q : FinPlace E // q ∈ finPlacesAbove E p}) : Finset S :=
    Finset.univ.filter fun ψ : S ↦ b ψ = q
  let e_blk (q : {q : FinPlace E // q ∈ finPlacesAbove E p}) :
      Fin (blk q).card ≃ {ψ : S // b ψ = q} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype])).symm
  -- Reference block-diagonal Vandermonde product `r > 0` with `r ^ 2 = R_prod`.
  let V_blk_q (q : {q : FinPlace E // q ∈ finPlacesAbove E p}) :
      Matrix (Fin (blk q).card) (Fin (blk q).card) ℂ_[p] :=
    Matrix.vandermonde fun k ↦ New.ιₚ (emb (e_blk q k).1 (α q.1 : E))
  let r : ℝ := ∏ q : {q : FinPlace E // q ∈ finPlacesAbove E p}, ‖(V_blk_q q).det‖
  have hV_ne (q : {q : FinPlace E // q ∈ finPlacesAbove E p}) : (V_blk_q q).det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.2 fun i _ ↦ Finset.prod_ne_zero_iff.2 fun j hj ↦ ?_
    have hne_k : j ≠ i := ne_of_gt (Finset.mem_Ioi.1 hj)
    have hne_emb : emb (e_blk q j).1 ≠ emb (e_blk q i).1 := fun h ↦
      hne_k ((e_blk q).injective (Subtype.ext (hemb_inj h)))
    have hj_q : primeOfAlgHom E p (emb (e_blk q j).1) = q.1 := congrArg Subtype.val (e_blk q j).2
    have hi_q : primeOfAlgHom E p (emb (e_blk q i).1) = q.1 := congrArg Subtype.val (e_blk q i).2
    rw [← map_sub]
    exact (map_ne_zero_iff New.ιₚ New.ιₚ.injective).2
      (sub_ne_zero.2 (local_monogenic_gen_separates q.2 (hα_span q.1 q.2) hj_q hi_q hne_emb))
  have hr_pos : 0 < r := Finset.prod_pos fun q _ ↦ norm_pos_iff.2 (hV_ne q)
  have hr_sq :
      r ^ 2 = ∏ q ∈ finPlacesAbove E p,
        ∏ ψ₁ ∈ S_γ ∩ algEmbFiber E p q,
          ∏ ψ₂ ∈ (S_γ ∩ algEmbFiber E p q).erase ψ₁,
            ‖(New.ιₚ (ψ₁ (α q : E) - ψ₂ (α q : E)) : ℂ_[p])‖ := by
    dsimp only [r]
    rw [← Finset.prod_pow, ← Finset.prod_attach (finPlacesAbove E p)]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    -- Compute `‖(V_blk_q q).det‖ ^ 2 = ∏_{i ≠ j} ‖z j - z i‖`.
    have hdet_sq :
        ‖(V_blk_q q).det‖ ^ 2 =
          ∏ i : Fin (blk q).card, ∏ j ∈ Finset.univ.erase i,
            ‖(New.ιₚ (emb (e_blk q i).1 (α q.1 : E) - emb (e_blk q j).1 (α q.1 : E)) : ℂ_[p])‖ := by
      rw [Matrix.det_vandermonde, norm_prod, ← Finset.prod_pow]
      have h1 :
          (∏ i : Fin (blk q).card, (‖∏ j ∈ Finset.Ioi i,
              (New.ιₚ (emb (e_blk q j).1 (α q.1 : E)) - New.ιₚ (emb (e_blk q i).1 (α q.1 : E)))‖) ^ 2) =
            (∏ i : Fin (blk q).card, ∏ j ∈ Finset.Ioi i,
              ‖(New.ιₚ (emb (e_blk q i).1 (α q.1 : E) - emb (e_blk q j).1 (α q.1 : E)) : ℂ_[p])‖) *
            (∏ i : Fin (blk q).card, ∏ j ∈ Finset.Ioi i,
              ‖(New.ιₚ (emb (e_blk q j).1 (α q.1 : E) - emb (e_blk q i).1 (α q.1 : E)) : ℂ_[p])‖) := by
        simp_rw [sq]
        rw [Finset.prod_mul_distrib]
        congr 1
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [norm_prod]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [← map_sub, ← norm_neg, ← map_neg, neg_sub]
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [norm_prod]
          refine Finset.prod_congr rfl fun j _ ↦ by rw [← map_sub]
      -- Swap order of summation in the second product to cover `Iio i`, then combine `Ioi i ∪ Iio i = univ.erase i`.
      have hswap :
          (∏ i : Fin (blk q).card, ∏ j ∈ Finset.Ioi i,
              ‖(New.ιₚ (emb (e_blk q j).1 (α q.1 : E) - emb (e_blk q i).1 (α q.1 : E)) : ℂ_[p])‖) =
            ∏ j : Fin (blk q).card, ∏ i ∈ Finset.Iio j,
              ‖(New.ιₚ (emb (e_blk q j).1 (α q.1 : E) - emb (e_blk q i).1 (α q.1 : E)) : ℂ_[p])‖ := by
        let P (i j : Fin (blk q).card) : ℝ :=
          if i < j then ‖(New.ιₚ (emb (e_blk q j).1 (α q.1 : E) - emb (e_blk q i).1 (α q.1 : E)) : ℂ_[p])‖ else 1
        have hL : (∏ i : Fin (blk q).card, ∏ j ∈ Finset.Ioi i,
            ‖(New.ιₚ (emb (e_blk q j).1 (α q.1 : E) - emb (e_blk q i).1 (α q.1 : E)) : ℂ_[p])‖) =
            ∏ i : Fin (blk q).card, ∏ j : Fin (blk q).card, P i j := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [← Finset.prod_filter]
          refine Finset.prod_congr (by ext j; simp) fun j _ ↦ rfl
        have hR : (∏ j : Fin (blk q).card, ∏ i ∈ Finset.Iio j,
            ‖(New.ιₚ (emb (e_blk q j).1 (α q.1 : E) - emb (e_blk q i).1 (α q.1 : E)) : ℂ_[p])‖) =
            ∏ j : Fin (blk q).card, ∏ i : Fin (blk q).card, P i j := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [← Finset.prod_filter]
          refine Finset.prod_congr (by ext i; simp) fun i _ ↦ rfl
        rw [hL, hR, Finset.prod_comm]
      rw [h1, hswap, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hunion : Finset.univ.erase i = Finset.Ioi i ∪ Finset.Iio i := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_Ioi, Finset.mem_Iio]
        exact ne_iff_lt_or_gt.trans or_comm
      have hdisj : Disjoint (Finset.Ioi i) (Finset.Iio i) :=
        Finset.disjoint_left.2 fun j hj1 hj2 ↦
          not_lt.2 (le_of_lt (Finset.mem_Ioi.1 hj1)) (Finset.mem_Iio.1 hj2)
      rw [hunion, Finset.prod_union hdisj]
    rw [hdet_sq]
    -- Reindex `Fin (blk q).card` onto `S_γ ∩ algEmbFiber E p q` via `i ↦ emb (e_blk q i).1`.
    refine Finset.prod_bij (fun i _ ↦ emb (e_blk q i).1)
      (fun i _ ↦ Finset.mem_inter.2 ⟨Finset.mem_image.2 ⟨(e_blk q i).1, Finset.mem_attach _ _, rfl⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, congrArg Subtype.val (e_blk q i).2⟩⟩)
      (fun i₁ _ i₂ _ h ↦ (e_blk q).injective (Subtype.ext (hemb_inj h)))
      (fun ψ hψ ↦ by
        obtain ⟨hψS, hψq⟩ := Finset.mem_inter.1 hψ
        obtain ⟨ψ₀, -, rfl⟩ := Finset.mem_image.1 hψS
        have hbq : b ψ₀ = q := Subtype.ext (Finset.mem_filter.1 hψq).2
        refine ⟨(e_blk q).symm ⟨ψ₀, hbq⟩, Finset.mem_univ _, ?_⟩
        rw [Equiv.apply_symm_apply])
      (fun i _ ↦ ?_)
    refine Finset.prod_bij (fun j _ ↦ emb (e_blk q j).1)
      (fun j hj ↦ Finset.mem_erase.2 ⟨fun h ↦ (Finset.mem_erase.1 hj).1
        ((e_blk q).injective (Subtype.ext (hemb_inj h))),
        Finset.mem_inter.2 ⟨Finset.mem_image.2 ⟨(e_blk q j).1, Finset.mem_attach _ _, rfl⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, congrArg Subtype.val (e_blk q j).2⟩⟩⟩)
      (fun j₁ _ j₂ _ h ↦ (e_blk q).injective (Subtype.ext (hemb_inj h)))
      (fun ψ hψ ↦ by
        obtain ⟨hne, hψ_in⟩ := Finset.mem_erase.1 hψ
        obtain ⟨hψS, hψq⟩ := Finset.mem_inter.1 hψ_in
        obtain ⟨ψ₀, -, rfl⟩ := Finset.mem_image.1 hψS
        have hbq : b ψ₀ = q := Subtype.ext (Finset.mem_filter.1 hψq).2
        refine ⟨(e_blk q).symm ⟨ψ₀, hbq⟩, Finset.mem_erase.2 ⟨fun h ↦ hne (by
          have h1 := congrArg (fun k ↦ emb (e_blk q k).1) h
          rw [Equiv.apply_symm_apply] at h1
          exact h1), Finset.mem_univ _⟩, by rw [Equiv.apply_symm_apply]⟩)
      (fun _ _ ↦ rfl)
  -- Helper: evaluate `‖ιₚ (γ x)‖` for `x = det (ψ (a r))`.
  have hpinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hr_pos hpinv_lt
  -- Step 1 (Attainment): construct `a : S → 𝓞 E` via CRT idempotents achieving `‖ιₚ (γ det)‖ = r`.
  have hex : ∃ x ∈ detIdeal (subsetOrderLattice E S L hL) hsub,
      ‖(New.ιₚ (γ (x : L)) : ℂ_[p])‖ = r := by
    obtain ⟨g, hg⟩ := exists_crt_idempotents_any E p N
    let ι' := Σ q : {q : FinPlace E // q ∈ finPlacesAbove E p}, Fin (blk q).card
    let e_all : ι' ≃ S :=
      Equiv.ofBijective (fun p' : ι' ↦ (e_blk p'.1 p'.2).1)
        ⟨fun ⟨q₁, k₁⟩ ⟨q₂, k₂⟩ h ↦ by
          have hbq : q₁ = q₂ := (e_blk q₁ k₁).2.symm.trans ((congrArg b h).trans (e_blk q₂ k₂).2)
          subst hbq
          exact congrArg (Sigma.mk q₁) ((e_blk q₁).injective (Subtype.ext h)),
         fun ψ ↦ ⟨⟨b ψ, (e_blk (b ψ)).symm ⟨ψ, rfl⟩⟩,
           congrArg Subtype.val ((e_blk (b ψ)).apply_symm_apply ⟨ψ, rfl⟩)⟩⟩
    let a (ψ : S) : 𝓞 E := g (e_all.symm ψ).1.1 * (α (e_all.symm ψ).1.1) ^ ((e_all.symm ψ).2 : ℕ)
    let v : S → subsetOrderLattice E S L hL := fun r' ↦
      ⟨fun ψ ↦ ⟨ψ.1 (a r' : E), hL ψ.1 ψ.2 (a r')⟩, Submodule.subset_span ⟨a r', rfl⟩⟩
    let A_int : Matrix S S (𝓞 L) :=
      Matrix.of fun r' ψ ↦ ⟨(v r').1 ψ, (mem_stdBasisLattice_iff _).1 (hsub (v r').2) ψ⟩
    refine ⟨A_int.det, Submodule.subset_span ⟨v, rfl⟩, ?_⟩
    -- Compare `A_p := (ιₚ (γ (A_int r' ψ)))` reindexed by `e_all` with block-diagonal Vandermonde!
    let A_blk : Matrix ι' ι' ℂ_[p] :=
      (A_int.map (New.ιₚ.comp (γ.toRingHom.comp (algebraMap (𝓞 L) L)))).submatrix e_all e_all
    let V_blk : Matrix ι' ι' ℂ_[p] :=
      Matrix.of fun x y ↦ if h : x.1 = y.1 then V_blk_q x.1 (h ▸ y.2) x.2 else 0
    have hV_blk_det : V_blk.det = ∏ q : {q : FinPlace E // q ∈ finPlacesAbove E p}, (V_blk_q q).det := by
      have htr : V_blk = Matrix.of fun x y : Σ q : {q : FinPlace E // q ∈ finPlacesAbove E p}, Fin (blk q).card ↦
          if h : x.1 = y.1 then (V_blk_q x.1).transpose x.2 (h ▸ y.2) else 0 := by
        ext ⟨qx, kx⟩ ⟨qy, ky⟩
        by_cases h : qx = qy
        · subst h; simp [V_blk]
        · simp [V_blk, h]
      rw [htr, ERH.YuanZhangDisc.det_sigmaBlockDiagonal (fun q ↦ (V_blk_q q).transpose)]
      exact Finset.prod_congr rfl fun q _ ↦ Matrix.det_transpose _
    have hA_blk_det : A_blk.det = New.ιₚ (γ (A_int.det : L)) := by
      dsimp only [A_blk]
      rw [Matrix.det_submatrix_equiv_self]
      exact (RingHom.map_det (New.ιₚ.comp (γ.toRingHom.comp (algebraMap (𝓞 L) L))) A_int).symm
    have hA_le (x y : ι') : ‖A_blk x y‖ ≤ 1 := by
      have h1 : A_blk x y = New.ιₚ (emb (e_all y) (a (e_all x) : E)) := rfl
      rw [h1]
      exact New.norm_le_one_of_isIntegral New.ιₚ ((a (e_all x)).2.map (emb (e_all y)).toRingHom.toIntAlgHom)
    have hV_le (x y : ι') : ‖V_blk x y‖ ≤ 1 := by
      rcases x with ⟨qx, kx⟩
      rcases y with ⟨qy, ky⟩
      by_cases h : qx = qy
      · subst h
        simp only [V_blk, V_blk_q, Matrix.of_apply, ↓reduceDIte, Matrix.vandermonde_apply, ← map_pow]
        have h1 : ‖(New.ιₚ (emb (e_blk qx ky).1 (((α qx.1 ^ (kx : ℕ) : 𝓞 E) : E))) : ℂ_[p])‖ ≤ 1 :=
          New.norm_le_one_of_isIntegral New.ιₚ
            (((α qx.1) ^ (kx : ℕ)).2.map (emb (e_blk qx ky).1).toRingHom.toIntAlgHom)
        simpa using h1
      · simp [V_blk, h]
    have hdiff_le (x y : ι') : ‖A_blk x y - V_blk x y‖ ≤ ((p : ℝ)⁻¹) ^ N := by
      rcases x with ⟨qx, kx⟩
      rcases y with ⟨qy, ky⟩
      have hA_val : A_blk ⟨qx, kx⟩ ⟨qy, ky⟩ = New.ιₚ (emb (e_blk qy ky).1 (g qx.1 : E)) *
          (New.ιₚ (emb (e_blk qy ky).1 (α qx.1 : E))) ^ (kx : ℕ) := by
        change New.ιₚ (emb (e_all ⟨qy, ky⟩) ((g (e_all.symm (e_all ⟨qx, kx⟩)).1.1 *
          (α (e_all.symm (e_all ⟨qx, kx⟩)).1.1) ^ ((e_all.symm (e_all ⟨qx, kx⟩)).2 : ℕ) : 𝓞 E) : E)) = _
        rw [Equiv.symm_apply_apply]
        change New.ιₚ (emb (e_blk qy ky).1 ((g qx.1 : E) * (α qx.1 : E) ^ (kx : ℕ))) = _
        simp [map_mul, map_pow]
      have hy_q : primeOfAlgHom E p (emb (e_blk qy ky).1) = qy.1 :=
        congrArg Subtype.val (e_blk qy ky).2
      have hα_le : ‖(New.ιₚ (emb (e_blk qy ky).1 (α qx.1 : E)) : ℂ_[p]) ^ (kx : ℕ)‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _)
          (New.norm_le_one_of_isIntegral New.ιₚ ((α qx.1).2.map (emb (e_blk qy ky).1).toRingHom.toIntAlgHom))
      by_cases h : qx = qy
      · subst h
        have hsub_eq : A_blk ⟨qx, kx⟩ ⟨qx, ky⟩ - V_blk ⟨qx, kx⟩ ⟨qx, ky⟩ =
            New.ιₚ (emb (e_blk qx ky).1 ((g qx.1 - 1 : 𝓞 E) : E)) *
              (New.ιₚ (emb (e_blk qx ky).1 (α qx.1 : E))) ^ (kx : ℕ) := by
          rw [hA_val]
          simp only [V_blk, V_blk_q, Matrix.of_apply, ↓reduceDIte, Matrix.vandermonde_apply,
            map_sub, map_one]
          ring
        rw [hsub_eq, norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) hα_le).trans
          (norm_iota_le_pow_inv_of_mem_pow_mul_ramificationIdx_any qx.2 (hg qx.1 qx.2).1 hy_q)
      · have hne : qy.1 ≠ qx.1 := fun heq ↦ h (Subtype.ext heq.symm)
        have hV0 : V_blk ⟨qx, kx⟩ ⟨qy, ky⟩ = 0 := by simp [V_blk, h]
        rw [hV0, sub_zero, hA_val, norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) hα_le).trans
          (norm_iota_le_pow_inv_of_mem_pow_mul_ramificationIdx_any qy.2
            ((hg qx.1 qx.2).2 qy.1 qy.2 hne) hy_q)
    have hpert := ERH.YuanZhangDisc.norm_det_sub_det_le (by positivity) hA_le hV_le hdiff_le
    rw [hA_blk_det, hV_blk_det] at hpert
    have hV_norm : ‖∏ q : {q : FinPlace E // q ∈ finPlacesAbove E p}, (V_blk_q q).det‖ = r :=
      norm_prod _ _
    have hlt : ‖New.ιₚ (γ (A_int.det : L)) - ∏ q, (V_blk_q q).det‖ <
        ‖∏ q, (V_blk_q q).det‖ := hpert.trans_lt (hV_norm.symm ▸ hN)
    have htri : ‖New.ιₚ (γ (A_int.det : L))‖ = ‖∏ q, (V_blk_q q).det‖ := by
      have h1 : New.ιₚ (γ (A_int.det : L)) =
          (New.ιₚ (γ (A_int.det : L)) - ∏ q, (V_blk_q q).det) + ∏ q, (V_blk_q q).det := by ring
      have hle1 : ‖New.ιₚ (γ (A_int.det : L))‖ ≤ ‖∏ q, (V_blk_q q).det‖ := by
        rw [h1]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hlt.le le_rfl)
      have hle2 : ‖∏ q, (V_blk_q q).det‖ ≤ ‖New.ιₚ (γ (A_int.det : L))‖ := by
        by_contra hgt
        push Not at hgt
        have h2 : ∏ q, (V_blk_q q).det =
            New.ιₚ (γ (A_int.det : L)) + -(New.ιₚ (γ (A_int.det : L)) - ∏ q, (V_blk_q q).det) := by ring
        have h3 : ‖∏ q, (V_blk_q q).det‖ < ‖∏ q, (V_blk_q q).det‖ := by
          conv_lhs => rw [h2]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
            (max_lt hgt (by rw [norm_neg]; exact hlt))
        exact lt_irrefl _ h3
      exact le_antisymm hle1 hle2
    exact htri.trans hV_norm
  have hdet_ne : detIdeal (subsetOrderLattice E S L hL) hsub ≠ ⊥ := by
    obtain ⟨x, hxI, hxr⟩ := hex
    intro hbot
    rw [hbot, Ideal.mem_bot] at hxI
    simp [hxI] at hxr
    exact hr_pos.ne hxr
  -- Step 2 (Upper bound): every `x ∈ detIdeal (subsetOrderLattice E S L hL)` has `‖ιₚ (γ x)‖ ≤ r`.
  have hle_all : ∀ x ∈ detIdeal (subsetOrderLattice E S L hL) hsub,
      ‖(New.ιₚ (γ (x : L)) : ℂ_[p])‖ ≤ r := by
    -- First prove the bound on any matrix of pure generators `a : S → 𝓞 E`.
    have hgen_le (a : S → 𝓞 E) :
        ‖(Matrix.of fun r' ψ : S ↦ (New.ιₚ (emb ψ (a r' : E)) : ℂ_[p])).det‖ ≤ r := by
      choose c hc using fun (r' : S) (q : {q : FinPlace E // q ∈ finPlacesAbove E p}) ↦
        hα_span q.1 q.2 N (a r')
      let A_p : Matrix S S ℂ_[p] := Matrix.of fun r' ψ ↦ New.ιₚ (emb ψ (a r' : E))
      let B_p : Matrix S S ℂ_[p] :=
        Matrix.of fun r' ψ ↦
          ∑ j ∈ Finset.range (b ψ).1.localDeg,
            (if hj : j < (b ψ).1.localDeg then (c r' (b ψ) ⟨j, hj⟩ : ℂ_[p]) else 0) *
              (New.ιₚ (emb ψ (α (b ψ).1 : E))) ^ j
      have hB_mem_unit (r' : S) (q : {q : FinPlace E // q ∈ finPlacesAbove E p}) (j : ℕ) :
          (if hj : j < q.1.localDeg then (c r' q ⟨j, hj⟩ : ℂ_[p]) else 0) ∈ unitBallSubring p := by
        by_cases hj : j < q.1.localDeg
        · simp only [dite_eq_left hj]
          have h1 : ((c r' q ⟨j, hj⟩ : ℂ_[p])) = New.ιₚ (c r' q ⟨j, hj⟩ : ℂ) := by simp
          rw [h1]
          exact New.norm_le_one_of_isIntegral New.ιₚ (isIntegral_intCast (c r' q ⟨j, hj⟩))
        · simp [hj]
      have hz_mem_unit (ψ : S) : (New.ιₚ (emb ψ (α (b ψ).1 : E)) : ℂ_[p]) ∈ unitBallSubring p :=
        New.norm_le_one_of_isIntegral New.ιₚ ((α (b ψ).1).2.map (emb ψ).toRingHom.toIntAlgHom)
      let c_unit (r' : S) (q : {q : FinPlace E // q ∈ finPlacesAbove E p}) (j : ℕ) : unitBallSubring p :=
        ⟨_, hB_mem_unit r' q j⟩
      let z_unit (ψ : S) : unitBallSubring p := ⟨_, hz_mem_unit ψ⟩
      let B_unit : Matrix S S (unitBallSubring p) :=
        Matrix.of fun r' ψ ↦ ∑ j ∈ Finset.range (b ψ).1.localDeg, c_unit r' (b ψ) j * z_unit ψ ^ j
      have hdvd_unit := prod_vandermonde_det_dvd_block_sum b e_blk z_unit
        (fun q ↦ Finset.range q.1.localDeg) c_unit
      obtain ⟨q_fac, hq_fac⟩ := hdvd_unit
      have hB_det_eq : B_p.det =
          (∏ q : {q : FinPlace E // q ∈ finPlacesAbove E p}, (V_blk_q q).det) * (q_fac : ℂ_[p]) := by
        have hmap := congrArg ((unitBallSubring p).subtype) hq_fac
        rw [map_mul, map_prod] at hmap
        have hL_eq : (unitBallSubring p).subtype B_unit.det = B_p.det := by
          rw [RingHom.map_det]
          congr 1; ext r' ψ
          simp [B_unit, B_p, c_unit, z_unit]
        have hR_eq : (∏ q : {q : FinPlace E // q ∈ finPlacesAbove E p},
            (unitBallSubring p).subtype (Matrix.vandermonde fun k ↦ z_unit (e_blk q k).1).det) =
            ∏ q : {q : FinPlace E // q ∈ finPlacesAbove E p}, (V_blk_q q).det := by
          refine Finset.prod_congr rfl fun q _ ↦ ?_
          rw [RingHom.map_det]
          congr 1; ext k j
          have hbq : b (e_blk q k).1 = q := (e_blk q k).2
          simp [V_blk_q, z_unit, hbq]
        rw [← hL_eq, hmap, hR_eq]
        rfl
      have hB_det_le : ‖B_p.det‖ ≤ r := by
        rw [hB_det_eq, norm_mul, norm_prod]
        exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) q_fac.2
      have hA_le (r' ψ : S) : ‖A_p r' ψ‖ ≤ 1 :=
        New.norm_le_one_of_isIntegral New.ιₚ ((a r').2.map (emb ψ).toRingHom.toIntAlgHom)
      have hB_le (r' ψ : S) : ‖B_p r' ψ‖ ≤ 1 := by
        have hmem : B_p r' ψ ∈ unitBallSubring p := by
          have : B_p r' ψ = (B_unit r' ψ : ℂ_[p]) := by
            simp [B_unit, B_p, c_unit, z_unit]
          rw [this]; exact (B_unit r' ψ).2
        exact hmem
      have hdiff_le (r' ψ : S) : ‖A_p r' ψ - B_p r' ψ‖ ≤ ((p : ℝ)⁻¹) ^ N := by
        have h_eq : A_p r' ψ - B_p r' ψ =
            New.ιₚ (emb ψ ((a r' - ∑ j : Fin (b ψ).1.localDeg, c r' (b ψ) j • (α (b ψ).1) ^ (j : ℕ) : 𝓞 E) : E)) := by
          simp only [A_p, B_p, Matrix.of_apply, map_sub, map_sum, zsmul_eq_mul, map_mul,
            map_intCast, map_pow]
          congr 1
          rw [← Fin.sum_univ_eq_sum_range (fun j ↦
            (if hj : j < (b ψ).1.localDeg then (c r' (b ψ) ⟨j, hj⟩ : ℂ_[p]) else 0) *
              (New.ιₚ (emb ψ (α (b ψ).1 : E))) ^ j)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [j.isLt]
        rw [h_eq]
        exact norm_iota_le_pow_inv_of_mem_pow_mul_ramificationIdx_any (b ψ).2 (hc r' (b ψ)) rfl
      have hpert := ERH.YuanZhangDisc.norm_det_sub_det_le (by positivity) hA_le hB_le hdiff_le
      have h_id : A_p.det = (A_p.det - B_p.det) + B_p.det := by ring
      rw [h_id]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hpert.trans hN.le) hB_det_le)
    -- Lift from pure generators `a : S → 𝓞 E` to arbitrary `v : S → subsetOrderLattice E S L hL` by row induction!
    have hv_le : ∀ (s_rows : Finset S) (v : S → subsetOrderLattice E S L hL),
        (∀ r' ∉ s_rows, ∃ a : 𝓞 E, (v r').1 = fun ψ ↦ ⟨ψ.1 (a : E), hL ψ.1 ψ.2 a⟩) →
        ‖(Matrix.of fun r' ψ : S ↦ (New.ιₚ (γ ((v r').1 ψ)) : ℂ_[p])).det‖ ≤ r := by
      intro s_rows
      induction s_rows using Finset.induction with
      | empty =>
        intro v hv
        choose a ha using fun r' : S ↦ hv r' (Finset.notMem_empty r')
        have hmat : (Matrix.of fun r' ψ : S ↦ (New.ιₚ (γ ((v r').1 ψ)) : ℂ_[p])) =
            Matrix.of fun r' ψ : S ↦ (New.ιₚ (emb ψ (a r' : E)) : ℂ_[p]) := by
          ext r' ψ; simp only [Matrix.of_apply]; rw [ha r']; rfl
        rw [hmat]
        exact hgen_le a
      | insert r₀ s' hr₀ ih =>
        intro v hv
        have hr₀_mem : (v r₀).1 ∈ subsetOrderLattice E S L hL := (v r₀).2
        -- Induct on `(v r₀).1 ∈ Submodule.span (𝓞 L) (Set.range ...)` keeping all other rows fixed!
        have h_row (w : S → L) (hw : w ∈ subsetOrderLattice E S L hL) :
            ‖(Matrix.of fun r' ψ : S ↦
              if r' = r₀ then (New.ιₚ (γ (w ψ)) : ℂ_[p])
              else (New.ιₚ (γ ((v r').1 ψ)) : ℂ_[p])).det‖ ≤ r := by
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
          · rintro _ ⟨a₀, rfl⟩
            let v' : S → subsetOrderLattice E S L hL := fun r' ↦
              if r' = r₀ then ⟨fun ψ ↦ ⟨ψ.1 (a₀ : E), hL ψ.1 ψ.2 a₀⟩, Submodule.subset_span ⟨a₀, rfl⟩⟩
              else v r'
            have hmat : (Matrix.of fun r' ψ : S ↦
                if r' = r₀ then (New.ιₚ (γ (⟨ψ.1 (a₀ : E), hL ψ.1 ψ.2 a₀⟩ : L)) : ℂ_[p])
                else (New.ιₚ (γ ((v r').1 ψ)) : ℂ_[p])) =
                Matrix.of fun r' ψ : S ↦ (New.ιₚ (γ ((v' r').1 ψ)) : ℂ_[p]) := by
              ext r' ψ; by_cases h : r' = r₀ <;> simp [v', h]
            rw [hmat]
            refine ih v' fun r' hr' ↦ ?_
            by_cases h : r' = r₀
            · subst h; exact ⟨a₀, by simp [v']⟩
            · simp only [v', ite_eq_right h]
              exact hv r' (fun hmem ↦ hr' ((Finset.mem_insert.1 hmem).resolve_left h))
          · have hdet0 : (Matrix.of fun r' ψ : S ↦
                if r' = r₀ then (New.ιₚ (γ ((0 : S → L) ψ)) : ℂ_[p])
                else (New.ιₚ (γ ((v r').1 ψ)) : ℂ_[p])).det = 0 :=
              Matrix.det_eq_zero_of_row_eq_zero r₀ fun ψ ↦ by simp
            rw [hdet0, norm_zero]
            exact hr_pos.le
          · intro w₁ w₂ _ _ h₁ h₂
            let M₀ : Matrix S S ℂ_[p] := Matrix.of fun r' ψ ↦ (New.ιₚ (γ ((v r').1 ψ)) : ℂ_[p])
            have hupd (u : S → L) :
                (Matrix.of fun r' ψ : S ↦
                  if r' = r₀ then (New.ιₚ (γ (u ψ)) : ℂ_[p])
                  else (New.ιₚ (γ ((v r').1 ψ)) : ℂ_[p])) =
                M₀.updateRow r₀ (fun ψ ↦ New.ιₚ (γ (u ψ))) := by
              ext r' ψ; by_cases h : r' = r₀
              · subst h; simp [Matrix.updateRow_self]
              · simp [M₀, h]
            rw [hupd] at h₁ h₂ ⊢
            have hadd : (fun ψ : S ↦ (New.ιₚ (γ ((w₁ + w₂) ψ)) : ℂ_[p])) =
                (fun ψ ↦ New.ιₚ (γ (w₁ ψ))) + (fun ψ ↦ New.ιₚ (γ (w₂ ψ))) := by
              ext ψ; simp [map_add]
            rw [hadd, Matrix.det_updateRow_add]
            exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h₁ h₂)
          · intro c₀ w₁ _ hw₁
            let M₀ : Matrix S S ℂ_[p] := Matrix.of fun r' ψ ↦ (New.ιₚ (γ ((v r').1 ψ)) : ℂ_[p])
            have hupd (u : S → L) :
                (Matrix.of fun r' ψ : S ↦
                  if r' = r₀ then (New.ιₚ (γ (u ψ)) : ℂ_[p])
                  else (New.ιₚ (γ ((v r').1 ψ)) : ℂ_[p])) =
                M₀.updateRow r₀ (fun ψ ↦ New.ιₚ (γ (u ψ))) := by
              ext r' ψ; by_cases h : r' = r₀
              · subst h; simp [Matrix.updateRow_self]
              · simp [M₀, h]
            rw [hupd] at hw₁ ⊢
            have hsmul : (fun ψ : S ↦ (New.ιₚ (γ ((c₀ • w₁) ψ)) : ℂ_[p])) =
                (New.ιₚ (γ (c₀ : L)) : ℂ_[p]) • (fun ψ ↦ New.ιₚ (γ (w₁ ψ))) := by
              ext ψ; simp [Algebra.smul_def, map_mul]
            rw [hsmul, Matrix.det_updateRow_smul, norm_mul]
            have hc₀_le : ‖(New.ιₚ (γ (c₀ : L)) : ℂ_[p])‖ ≤ 1 :=
              New.norm_le_one_of_isIntegral New.ιₚ (c₀.2.map γ.toRingHom.toIntAlgHom)
            exact (mul_le_of_le_one_left (norm_nonneg _) hc₀_le).trans hw₁
        have h_eq : (Matrix.of fun r' ψ : S ↦ (New.ιₚ (γ ((v r').1 ψ)) : ℂ_[p])) =
            Matrix.of fun r' ψ : S ↦
              if r' = r₀ then (New.ιₚ (γ ((v r₀).1 ψ)) : ℂ_[p])
              else (New.ιₚ (γ ((v r').1 ψ)) : ℂ_[p]) := by
          ext r' ψ; by_cases h : r' = r₀
          · subst h; simp
          · simp [h]
        rw [h_eq]
        exact h_row (v r₀).1 hr₀_mem
    -- Now induct over `x ∈ detIdeal`!
    intro x hx
    rw [detIdeal] at hx
    refine Submodule.span_induction ?_ (by simp [hr_pos.le])
      (fun x₁ x₂ _ _ h₁ h₂ ↦ by
        change ‖(New.ιₚ (γ (algebraMap (𝓞 L) L (x₁ + x₂))) : ℂ_[p])‖ ≤ r
        rw [map_add, map_add, map_add]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h₁ h₂))
      (fun c₀ x₁ _ h₁ ↦ by
        change ‖(New.ιₚ (γ (algebraMap (𝓞 L) L (c₀ * x₁))) : ℂ_[p])‖ ≤ r
        rw [map_mul, map_mul, map_mul, norm_mul]
        have hc₀_le : ‖(New.ιₚ (γ (c₀ : L)) : ℂ_[p])‖ ≤ 1 :=
          New.norm_le_one_of_isIntegral New.ιₚ (c₀.2.map γ.toRingHom.toIntAlgHom)
        exact (mul_le_of_le_one_left (norm_nonneg _) hc₀_le).trans h₁) hx
    rintro _ ⟨v, rfl⟩
    let Av : Matrix S S (𝓞 L) :=
      Matrix.of fun r' ψ ↦ ⟨(v r').1 ψ, (mem_stdBasisLattice_iff _).1 (hsub (v r').2) ψ⟩
    have hmap_det : (New.ιₚ (γ (Av.det : L)) : ℂ_[p]) =
        (Matrix.of fun r' ψ : S ↦ (New.ιₚ (γ ((v r').1 ψ)) : ℂ_[p])).det := by
      change (New.ιₚ.comp (γ.toRingHom.comp (algebraMap (𝓞 L) L))) Av.det = _
      rw [RingHom.map_det]
      rfl
    change ‖(New.ιₚ (γ (Av.det : L)) : ℂ_[p])‖ ≤ r
    rw [hmap_det]
    exact hv_le Finset.univ v (fun r' hnot ↦ absurd (Finset.mem_univ r') hnot)
  -- Step 3: Conclude by `ideal_padicNorm_eq_of_le_and_exists` and squaring!
  refine ⟨hdet_ne, ?_⟩
  have h1 := ideal_padicNorm_eq_of_le_and_exists γ hdet_ne hr_pos hle_all hex
  have h2 := congrArg (fun t : ℝ ↦ t ^ 2) h1
  rw [hr_sq] at h2
  rw [← h2, ← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.2 (Nat.cast_nonneg p))]
  congr 1
  push_cast
  ring

end SubsetOrderLattice

/-! ## §3c. Relative Discriminant Local Sum Formula for Arbitrary Towers `ℚ ⊆ K ⊆ E` -/

section RelativeDiscriminantSum

open New NumberField Ideal Finset Fintype
open scoped Classical

/-- In any finite additive group annihilated by `c : ℕ` with `p.Coprime c`, `p` is coprime to
`Nat.card Q`. -/
private lemma coprime_natCard_of_nsmul_eq_zero {Q : Type*} [AddCommGroup Q] [Finite Q]
    {p c : ℕ} [hp : Fact p.Prime] (hcop : p.Coprime c) (hc : ∀ x : Q, c • x = 0) :
    p.Coprime (Nat.card Q) := by
  let : Fintype Q := Fintype.ofFinite Q
  rw [hp.out.coprime_iff_not_dvd]
  intro hdvd
  rw [Nat.card_eq_fintype_card] at hdvd
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p hdvd
  have h1 : addOrderOf x ∣ c := addOrderOf_dvd_of_nsmul_eq_zero (hc x)
  rw [hx] at h1
  exact (hp.out.coprime_iff_not_dvd.1 hcop) h1

/-- Every element of a number field has a positive natural-number multiple that is integral over `ℤ`. -/
private lemma exists_nat_mul_isIntegral {K : Type} [Field K] [NumberField K] (x : K) :
    ∃ n : ℕ, n ≠ 0 ∧ IsIntegral ℤ ((n : K) * x) := by
  let b := NumberField.integralBasis K
  let d : ℕ := ∏ i, (b.repr x i).den
  have hd_ne : d ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ (b.repr x i).den_nz
  refine ⟨d, hd_ne, ?_⟩
  have hrepr : x = ∑ i, (b.repr x i : K) * b i := by
    conv_lhs => rw [← b.sum_repr x]
    exact Finset.sum_congr rfl fun i _ ↦ Algebra.smul_def (b.repr x i) (b i)
  rw [hrepr, Finset.mul_sum]
  refine IsIntegral.sum _ fun i _ ↦ ?_
  have hdvd : (b.repr x i).den ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hq : (d : K) * (b.repr x i : K) = (((d / (b.repr x i).den : ℕ) * (b.repr x i).num : ℤ) : K) := by
    have hqQ : (d : ℚ) * b.repr x i = ((d / (b.repr x i).den : ℕ) * (b.repr x i).num : ℤ) := by
      have hden : ((d / (b.repr x i).den : ℕ) : ℚ) * ((b.repr x i).den : ℚ) = (d : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      rw [← hden, Int.cast_mul, Int.cast_natCast, mul_assoc, mul_comm ((b.repr x i).den : ℚ),
        Rat.mul_den_eq_num]
    have hmap := congrArg (algebraMap ℚ K) hqQ
    simpa [map_mul, map_natCast, map_intCast] using hmap
  rw [← mul_assoc, hq]
  have hb_int : IsIntegral ℤ (b i) := by
    rw [NumberField.integralBasis_apply]
    exact (NumberField.RingOfIntegers.basis K i).2
  exact IsIntegral.mul (isIntegral_intCast _) hb_int

/-- For any tower of number fields `ℚ ⊆ K ⊆ E` and any prime `p`, there exists a `K`-basis
`b_e : Module.Basis (Fin (Module.finrank K E)) K E` whose elements lie in `𝓞 E` (`e i : 𝓞 E`)
and whose `𝓞 K`-span `N ≤ 𝓞 E` has finite additive index coprime to `p`, with `c : ℕ`
satisfying `p.Coprime c` and `∀ x : 𝓞 E, (c : 𝓞 K) • x ∈ N`. -/
lemma exists_coprime_index_basis_over_subfield
    (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsScalarTower ℚ K E] (p : ℕ) [hp : Fact p.Prime] :
    ∃ (e : Fin (Module.finrank K E) → 𝓞 E) (b_e : Module.Basis (Fin (Module.finrank K E)) K E)
      (c : ℕ),
      (∀ i, b_e i = (e i : E)) ∧
      p.Coprime c ∧
      (∀ x : 𝓞 E, (c : 𝓞 K) • x ∈ Submodule.span (𝓞 K) (Set.range e)) ∧
      p.Coprime ((Submodule.span (𝓞 K) (Set.range e)).toAddSubgroup.relIndex ⊤) := by
  let m : ℕ := Module.finrank K E
  let b₀ : Module.Basis (Fin m) K E := Module.finBasis K E
  -- Clear denominators of `b₀.repr (z : E) i` over a `ℤ`-basis of `𝓞 E` to get `d : ℕ`, `d ≠ 0`,
  -- such that `d • b₀.repr (x : E) i ∈ 𝓞 K` for all `x : 𝓞 E` and `i : Fin m`.
  let bOE : Module.Basis (Fin (Module.finrank ℚ E)) ℤ (𝓞 E) :=
    (NumberField.RingOfIntegers.basis E).reindex
      (Fintype.equivFinOfCardEq (by
        rw [← Module.finrank_eq_card_basis (NumberField.RingOfIntegers.basis E),
          NumberField.RingOfIntegers.rank E]))
  have h_denom (r : Fin (Module.finrank ℚ E)) (i : Fin m) :
      ∃ n : ℕ, n ≠ 0 ∧ IsIntegral ℤ ((n : K) * b₀.repr (bOE r : E) i) :=
    exists_nat_mul_isIntegral (b₀.repr (bOE r : E) i)
  choose n_den hn_ne hn_int using h_denom
  let d : ℕ := ∏ r : Fin (Module.finrank ℚ E), ∏ i : Fin m, n_den r i
  have hd_ne : d ≠ 0 := Finset.prod_ne_zero_iff.2 fun r _ ↦
    Finset.prod_ne_zero_iff.2 fun i _ ↦ hn_ne r i
  have hd_K_ne : (d : K) ≠ 0 := Nat.cast_ne_zero.2 hd_ne
  have hd_int (x : 𝓞 E) (i : Fin m) : IsIntegral ℤ ((d : K) * b₀.repr (x : E) i) := by
    have hrepr : x = ∑ r : Fin (Module.finrank ℚ E), bOE.repr x r • bOE r :=
      (bOE.sum_repr x).symm
    have hcoe : (x : E) = ∑ r : Fin (Module.finrank ℚ E), (bOE.repr x r : ℤ) • (bOE r : E) := by
      conv_lhs => rw [hrepr]
      change algebraMap (𝓞 E) E _ = _
      simp [map_sum]
    rw [hcoe, map_sum,
      show (∑ x_1, b₀.repr ((bOE.repr x) x_1 • (bOE x_1 : E))) i =
          ∑ x_1, b₀.repr ((bOE.repr x) x_1 • (bOE x_1 : E)) i from
        map_sum (Finsupp.applyAddHom i) _ _,
      Finset.mul_sum]
    refine IsIntegral.sum _ fun r _ ↦ ?_
    rw [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, zsmul_eq_mul,
      show (d : K) * ((bOE.repr x r : K) * b₀.repr (bOE r : E) i) =
        (bOE.repr x r : K) * (((d / n_den r i : ℕ) : K) * ((n_den r i : K) * b₀.repr (bOE r : E) i)) by
        have hdvd : n_den r i ∣ d :=
          (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans
            (Finset.dvd_prod_of_mem _ (Finset.mem_univ r))
        have hmul : ((d / n_den r i : ℕ) : K) * (n_den r i : K) = (d : K) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        linear_combination bOE.repr x r * b₀.repr (bOE r : E) i * hmul.symm]
    exact IsIntegral.mul (isIntegral_intCast _) (IsIntegral.mul (isIntegral_natCast _) (hn_int r i))
  -- Embed `𝓞 E` into `Fin m → K` via `φ x i := d * b₀.repr (x : E) i`, landing in `stdBasisLattice K (Fin m)`.
  let φ : 𝓞 E →ₗ[𝓞 K] (Fin m → K) :=
    { toFun := fun x i ↦ (d : K) * b₀.repr (x : E) i
      map_add' := fun x y ↦ by ext i; simp [mul_add]
      map_smul' := fun a x ↦ by
        ext i
        have hsm : ((a • x : 𝓞 E) : E) = (a : K) • (x : E) := by
          change algebraMap (𝓞 E) E (a • x) = _
          rw [Algebra.smul_def, map_mul, Algebra.smul_def]
          rfl
        change (d : K) * b₀.repr ((a • x : 𝓞 E) : E) i = (a : K) * ((d : K) * b₀.repr (x : E) i)
        rw [hsm, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring }
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    apply Subtype.ext
    apply b₀.repr.injective
    ext i
    have hi := congrFun hxy i
    exact mul_left_cancel₀ hd_K_ne hi
  let M : Submodule (𝓞 K) (Fin m → K) := LinearMap.range φ
  have hM : M ≤ stdBasisLattice K (Fin m) := by
    rintro _ ⟨x, rfl⟩
    exact (mem_stdBasisLattice_iff _).2 fun i ↦ hd_int x i
  -- Prove `detIdeal M hM ≠ ⊥` using a nonzero integer multiple `k₀ • b₀ i ∈ 𝓞 E`.
  have h_b₀_int (i : Fin m) : ∃ k₀ : ℕ, k₀ ≠ 0 ∧ IsIntegral ℤ ((k₀ : K) • b₀ i) := by
    obtain ⟨n, hn_ne, hn_int⟩ := exists_nat_mul_isIntegral (b₀ i)
    refine ⟨n, hn_ne, ?_⟩
    simpa [Algebra.smul_def] using hn_int
  choose k₀ hk₀_ne hk₀_int using h_b₀_int
  have hI_ne : detIdeal M hM ≠ ⊥ := by
    let v : Fin m → M := fun r ↦ ⟨φ ⟨(k₀ r : K) • b₀ r, hk₀_int r⟩, ⟨_, rfl⟩⟩
    let A : Matrix (Fin m) (Fin m) (𝓞 K) :=
      Matrix.of fun r j ↦ ⟨(v r).1 j, (mem_stdBasisLattice_iff _).1 (hM (v r).2) j⟩
    have hA_mem : A.det ∈ detIdeal M hM := Submodule.subset_span ⟨v, rfl⟩
    have hA_ne : A.det ≠ 0 := by
      intro h0
      have hK0 : (A.det : K) = 0 := by rw [h0]; simp
      have hA_diag : A.map (algebraMap (𝓞 K) K) = Matrix.diagonal (fun r : Fin m ↦ (d : K) * (k₀ r : K)) := by
        ext r j
        change (d : K) * b₀.repr ((k₀ r : K) • b₀ r) j =
          Matrix.diagonal (fun r : Fin m ↦ (d : K) * (k₀ r : K)) r j
        rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, b₀.repr_self,
          Finsupp.single_apply, Matrix.diagonal_apply]
        by_cases h : r = j
        · subst h; simp
        · simp [h]
      have hdet_eq : (A.det : K) = ∏ r : Fin m, (d : K) * (k₀ r : K) := by
        change (algebraMap (𝓞 K) K) A.det = _
        rw [RingHom.map_det]
        change (A.map (algebraMap (𝓞 K) K)).det = _
        rw [hA_diag, Matrix.det_diagonal]
      rw [hdet_eq] at hK0
      have hprod_ne : (∏ r : Fin m, (d : K) * (k₀ r : K)) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun r _ ↦ mul_ne_zero hd_K_ne (Nat.cast_ne_zero.2 (hk₀_ne r))
      exact hprod_ne hK0
    intro hbot
    rw [hbot, Ideal.mem_bot] at hA_mem
    exact hA_ne hA_mem
  -- Apply `exists_free_sublattice_coprime_index` to `M`!
  obtain ⟨v, c, hcop, hAdet_ne, -, hspan_c⟩ := exists_free_sublattice_coprime_index hM hI_ne p
  choose e he using fun r : Fin m ↦ (v r).2
  have he_li : LinearIndependent K (fun r : Fin m ↦ (e r : E)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let A_K : Matrix (Fin m) (Fin m) K := Matrix.of fun r j ↦ (v r).1 j
    have hA_K_det_ne : A_K.det ≠ 0 := by
      let A_int : Matrix (Fin m) (Fin m) (𝓞 K) :=
        Matrix.of fun r j ↦ ⟨(v r).1 j, (mem_stdBasisLattice_iff _).1 (hM (v r).2) j⟩
      have hmap : A_K.det = (algebraMap (𝓞 K) K) A_int.det := by
        rw [RingHom.map_det]; rfl
      rw [hmap]
      exact (map_ne_zero_iff (algebraMap (𝓞 K) K) (IsFractionRing.injective (𝓞 K) K)).2 hAdet_ne
    have hvec : Matrix.vecMul g A_K = 0 := by
      ext j
      simp only [Matrix.vecMul, dotProduct, A_K, Matrix.of_apply, Pi.zero_apply]
      have h1 : ∑ r : Fin m, g r * (v r).1 j = (d : K) * b₀.repr (∑ r : Fin m, g r • (e r : E)) j := by
        rw [map_sum,
          show (∑ x, b₀.repr (g x • (e x : E))) j = ∑ x, b₀.repr (g x • (e x : E)) j from
            map_sum (Finsupp.applyAddHom j) _ _,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← he r, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        change g r * ((d : K) * b₀.repr (e r : E) j) = _
        ring
      rw [h1, hg, map_zero, Finsupp.zero_apply, mul_zero]
    have hunit : IsUnit A_K.det := isUnit_iff_ne_zero.2 hA_K_det_ne
    have hmul := congrArg (fun u ↦ Matrix.vecMul u A_K⁻¹) hvec
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv A_K hunit, Matrix.vecMul_one, Matrix.zero_vecMul] at hmul
    exact fun r ↦ congrFun hmul r
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.1 Module.finrank_pos
  let b_e : Module.Basis (Fin m) K E :=
    basisOfLinearIndependentOfCardEqFinrank he_li (Fintype.card_fin m)
  have hbe_apply (i : Fin m) : b_e i = (e i : E) := by simp [b_e]
  have hc_mem (x : 𝓞 E) : (c : 𝓞 K) • x ∈ Submodule.span (𝓞 K) (Set.range e) := by
    have hxM : φ x ∈ M := ⟨x, rfl⟩
    have h1 := hspan_c (φ x) hxM
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at h1
    obtain ⟨f, hf⟩ := h1
    have h2 : φ ((c : 𝓞 K) • x) = φ (∑ r : Fin m, f r • e r) := by
      rw [map_smul, map_sum, ← hf, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_smul, he r]
    rw [hφ_inj h2]
    exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  have hcop_idx : p.Coprime ((Submodule.span (𝓞 K) (Set.range e)).toAddSubgroup.relIndex ⊤) := by
    let N : Submodule (𝓞 K) (𝓞 E) := Submodule.span (𝓞 K) (Set.range e)
    have hfin : Finite (𝓞 E ⧸ N.toAddSubgroup) := by
      have hc_ne : c ≠ 0 := by
        rintro rfl
        exact hp.out.not_isUnit (by simpa using hcop)
      let f_surj : (Fin (Module.finrank ℚ E) → ZMod c) → (𝓞 E ⧸ N.toAddSubgroup) :=
        fun u ↦ QuotientAddGroup.mk (∑ r : Fin (Module.finrank ℚ E), (ZMod.val (u r) : ℤ) • bOE r)
      have hsurj : Function.Surjective f_surj := by
        intro q
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
        let u : Fin (Module.finrank ℚ E) → ZMod c := fun r ↦ (bOE.repr x r : ZMod c)
        refine ⟨u, ?_⟩
        symm
        rw [QuotientAddGroup.eq]
        have hdiff : -x + ∑ r, (ZMod.val (u r) : ℤ) • bOE r =
            ∑ r, ((ZMod.val (u r) : ℤ) - bOE.repr x r) • bOE r := by
          conv_lhs => rw [← bOE.sum_repr x]
          rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [sub_smul]; abel
        rw [hdiff]
        refine N.toAddSubgroup.sum_mem fun r _ ↦ ?_
        have hdvd : (c : ℤ) ∣ (ZMod.val (u r) : ℤ) - bOE.repr x r := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          have : NeZero c := ⟨hc_ne⟩
          simp [u]
        obtain ⟨k_int, hk_int⟩ := hdvd
        rw [hk_int, mul_comm, mul_smul]
        have hcm : (c : ℤ) • bOE r ∈ N.toAddSubgroup := by
          have := hc_mem (bOE r)
          rwa [show ((c : 𝓞 K) • bOE r) = (c : ℤ) • bOE r by
            simp [Algebra.smul_def]] at this
        exact N.toAddSubgroup.zsmul_mem hcm k_int
      have : NeZero c := ⟨hc_ne⟩
      exact Finite.of_surjective f_surj hsurj
    rw [AddSubgroup.relIndex_top_right, AddSubgroup.index_eq_card]
    refine coprime_natCard_of_nsmul_eq_zero hcop fun q ↦ ?_
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    have h := hc_mem x
    rwa [show ((c : 𝓞 K) • x) = c • x by simp [Algebra.smul_def]] at h
  exact ⟨e, b_e, c, hbe_apply, hcop, hc_mem, hcop_idx⟩

/-- For any integral `K`-basis `b_e : Module.Basis (Fin m) K E` (`b_e i = (e i : E)`),
`Algebra.discr K b_e` is integral over `ℤ` (so lies in `𝓞 K`). -/
lemma isIntegral_discr_of_ringOfIntegers
    {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsScalarTower ℚ K E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → 𝓞 E) (b_e : Module.Basis ι K E) (hb : ∀ i, b_e i = (e i : E)) :
    IsIntegral ℤ (Algebra.discr K b_e) := by
  rw [Algebra.discr_def, Matrix.det_apply]
  refine IsIntegral.sum _ fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]
  refine IsIntegral.mul (isIntegral_intCast _) ?_
  refine IsIntegral.prod _ fun i _ ↦ ?_
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, hb]
  change IsIntegral ℤ (Algebra.trace K E ((e (σ i) * e i : 𝓞 E) : E))
  exact Algebra.isIntegral_trace (e (σ i) * e i).2

/-- **Tower Discriminant Formula for any integral `K`-basis `b_e` of `E`:**
if `N := Submodule.span (𝓞 K) (Set.range e)` has finite index `N.relIndex ⊤` in `𝓞 E`, then
`(N.relIndex ⊤) ^ 2 * |discr E| = |discr K| ^ [E : K] * |Norm_{K/ℚ}(discr_K(b_e))|`. -/
lemma discr_tower_of_integral_basis
    (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsScalarTower ℚ K E]
    (e : Fin (Module.finrank K E) → 𝓞 E)
    (b_e : Module.Basis (Fin (Module.finrank K E)) K E)
    (hb : ∀ i, b_e i = (e i : E))
    (D_e : 𝓞 K) (hD_e : (D_e : K) = Algebra.discr K b_e) :
    ((Submodule.span (𝓞 K) (Set.range e)).toAddSubgroup.relIndex ⊤) ^ 2 *
        (NumberField.discr E).natAbs =
      (NumberField.discr K).natAbs ^ Module.finrank K E *
        (Algebra.norm ℤ D_e).natAbs := by
  let m : ℕ := Module.finrank K E
  let N : Submodule (𝓞 K) (𝓞 E) := Submodule.span (𝓞 K) (Set.range e)
  let bK : Module.Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K) :=
    (NumberField.RingOfIntegers.basis K).reindex
      (Fintype.equivFinOfCardEq (by
        rw [← Module.finrank_eq_card_basis (NumberField.RingOfIntegers.basis K),
          NumberField.RingOfIntegers.rank K]))
  let bKQ : Module.Basis (Fin (Module.finrank ℚ K)) ℚ K :=
    bK.localizationLocalization ℚ (nonZeroDivisors ℤ) K
  let bE_int : Module.Basis (Fin (Module.finrank ℚ E)) ℤ (𝓞 E) :=
    (NumberField.RingOfIntegers.basis E).reindex
      (Fintype.equivFinOfCardEq (by
        rw [← Module.finrank_eq_card_basis (NumberField.RingOfIntegers.basis E),
          NumberField.RingOfIntegers.rank E]))
  let bEQ : Module.Basis (Fin (Module.finrank ℚ E)) ℚ E :=
    bE_int.localizationLocalization ℚ (nonZeroDivisors ℤ) E
  -- Product `ℚ`-basis `bProdQ := bKQ.smulTower b_e` of `E`, whose `ℤ`-span is `N`!
  let bProdQ : Module.Basis (Fin (Module.finrank ℚ K) × Fin m) ℚ E := bKQ.smulTower b_e
  let bProd_coe (p' : Fin (Module.finrank ℚ K) × Fin m) : 𝓞 E :=
    algebraMap (𝓞 K) (𝓞 E) (bK p'.1) * e p'.2
  have hbProd_coe (p' : Fin (Module.finrank ℚ K) × Fin m) :
      bProdQ p' = (bProd_coe p' : E) := by
    simp only [bProdQ, Module.Basis.smulTower_apply, Algebra.smul_def, hb, bProd_coe]
    have hK_eq : bKQ p'.1 = algebraMap (𝓞 K) K (bK p'.1) := by
      simp [bKQ, Module.Basis.localizationLocalization_apply]
    rw [hK_eq]
    change algebraMap K E (algebraMap (𝓞 K) K (bK p'.1)) * algebraMap (𝓞 E) E (e p'.2) =
      algebraMap (𝓞 E) E (algebraMap (𝓞 K) (𝓞 E) (bK p'.1) * e p'.2)
    rw [map_mul]
    rfl
  -- `bProd_coe` is a `ℤ`-basis of `N`!
  have hli_Z : LinearIndependent ℤ bProd_coe := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hgE : ∑ p', (g p' : ℚ) • bProdQ p' = 0 := by
      have h1 : algebraMap (𝓞 E) E (∑ p', g p' • bProd_coe p') = 0 := by rw [hg, map_zero]
      rw [map_sum] at h1
      convert h1 using 1
      refine Finset.sum_congr rfl fun p' _ ↦ ?_
      rw [hbProd_coe p', map_zsmul, Int.cast_smul_eq_zsmul ℚ]
    have h0 := Fintype.linearIndependent_iff.1 bProdQ.linearIndependent (fun p' ↦ (g p' : ℚ)) hgE
    exact fun p' ↦ Int.cast_eq_zero.1 (h0 p')
  have hspan_N : Submodule.span ℤ (Set.range bProd_coe) = N.restrictScalars ℤ := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨⟨r, j⟩, rfl⟩
      change algebraMap (𝓞 K) (𝓞 E) (bK r) * e j ∈ N
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · intro x hx
      change x ∈ N at hx
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx
      obtain ⟨f, rfl⟩ := hx
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      have hfj : f j = ∑ r, bK.repr (f j) r • bK r := (bK.sum_repr (f j)).symm
      rw [hfj, Finset.sum_smul]
      refine Submodule.sum_mem _ fun r _ ↦ ?_
      have hsm : (bK.repr (f j) r • bK r) • e j = bK.repr (f j) r • bProd_coe (r, j) := by
        simp only [bProd_coe, Algebra.smul_def, map_mul, mul_assoc]
        congr 1
        exact (IsScalarTower.algebraMap_apply ℤ (𝓞 K) (𝓞 E) (bK.repr (f j) r)).symm
      rw [hsm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(r, j), rfl⟩)
  let e_idx : (Fin (Module.finrank ℚ K) × Fin m) ≃ Fin (Module.finrank ℚ E) :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Module.finrank_mul_finrank])
  let bN : Module.Basis (Fin (Module.finrank ℚ K) × Fin m) ℤ N :=
    (Module.Basis.span hli_Z).map (LinearEquiv.ofEq _ _ hspan_N)
  -- Express `N.relIndex ⊤` via `det` of the integer transition matrix `M_int` from `bE_int` to `bProd_coe`.
  let M_int : Matrix (Fin (Module.finrank ℚ K) × Fin m) (Fin (Module.finrank ℚ K) × Fin m) ℤ :=
    Matrix.of fun p' q' ↦ bE_int.repr (bProd_coe p') (e_idx q')
  have h_index : N.toAddSubgroup.relIndex ⊤ = M_int.det.natAbs := by
    let bE_re : Module.Basis (Fin (Module.finrank ℚ K) × Fin m) ℤ (𝓞 E) := bE_int.reindex e_idx.symm
    have hrel := AddSubgroup.relIndex_eq_natAbs_det N.toAddSubgroup ⊤ le_top bN (bE_re.map (Submodule.topEquiv.symm))
    rw [AddSubgroup.relIndex_top_right, Module.Basis.det_apply] at hrel
    rw [AddSubgroup.relIndex_top_right, hrel]
    congr 1
    rw [← Matrix.det_transpose]
    congr 1; ext p' q'
    simp only [M_int, Matrix.of_apply, Matrix.transpose_apply, Module.Basis.toMatrix_apply]
    have hbN_val : (bN p' : 𝓞 E) = bProd_coe p' := by
      change ((Module.Basis.span hli_Z p' : Submodule.span ℤ (Set.range bProd_coe)) : 𝓞 E) = _
      exact congrArg Subtype.val (Module.Basis.span_apply hli_Z p')
    change ((bE_re.map Submodule.topEquiv.symm).repr ⟨(bN p' : 𝓞 E), trivial⟩) q' = _
    rw [hbN_val, Module.Basis.map_repr]
    change bE_re.repr (bProd_coe p') q' = _
    dsimp only [bE_re]
    rw [Module.Basis.repr_reindex_apply, Equiv.symm_symm]
  -- Embedding reindex equivalences.
  let eK : Fin (Module.finrank ℚ K) ≃ (K →ₐ[ℚ] ℂ) :=
    (Fintype.equivFinOfCardEq (AlgHom.card ℚ K ℂ)).symm
  let algC (σ : K →ₐ[ℚ] ℂ) : Algebra K ℂ := σ.toRingHom.toAlgebra
  have htowerC (σ : K →ₐ[ℚ] ℂ) :
      let := algC σ; IsScalarTower ℚ K ℂ := by
    let := algC σ
    exact IsScalarTower.of_algebraMap_eq' (RingHom.ext fun q ↦ by
      change algebraMap ℚ ℂ q = σ (algebraMap ℚ K q); simp)
  let eFib (σ : K →ₐ[ℚ] ℂ) : Fin m ≃ (let := algC σ; E →ₐ[K] ℂ) :=
    let := algC σ
    (Fintype.equivFinOfCardEq (AlgHom.card K E ℂ)).symm
  let mkEmb (p' : Fin (Module.finrank ℚ K) × Fin m) : E →ₐ[ℚ] ℂ :=
    let := algC (eK p'.1)
    have := htowerC (eK p'.1)
    (eFib (eK p'.1) p'.2).restrictScalars ℚ
  have hmkEmb_inj : Function.Injective mkEmb := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    have hK_eq : eK i₁ = eK i₂ := by
      ext x
      have hx := congrArg (fun f : E →ₐ[ℚ] ℂ ↦ f (algebraMap K E x)) h
      let := algC (eK i₁)
      have h1 : mkEmb (i₁, j₁) (algebraMap K E x) = eK i₁ x := (eFib (eK i₁) j₁).commutes x
      let := algC (eK i₂)
      have h2 : mkEmb (i₂, j₂) (algebraMap K E x) = eK i₂ x := (eFib (eK i₂) j₂).commutes x
      exact h1.symm.trans (hx.trans h2)
    have hi : i₁ = i₂ := eK.injective hK_eq
    subst hi
    have hj : j₁ = j₂ := (eFib (eK i₁)).injective (by
      let := algC (eK i₁)
      ext x
      exact congrArg (fun f : E →ₐ[ℚ] ℂ ↦ f x) h)
    exact Prod.ext rfl hj
  let eE : (Fin (Module.finrank ℚ K) × Fin m) ≃ (E →ₐ[ℚ] ℂ) :=
    Equiv.ofBijective mkEmb
      ((Fintype.bijective_iff_injective_and_card mkEmb).2
        ⟨hmkEmb_inj, by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
          AlgHom.card ℚ E ℂ, Module.finrank_mul_finrank]⟩)
  -- Way 1: `Algebra.discr ℚ bProdQ = M_int.det ^ 2 * NumberField.discr E`.
  have h_way1 : (Algebra.discr ℚ bProdQ : ℂ) = (M_int.det : ℂ) ^ 2 * (NumberField.discr E : ℂ) := by
    let bEQ_re : Module.Basis (Fin (Module.finrank ℚ K) × Fin m) ℚ E := bEQ.reindex e_idx.symm
    have hdiscr_E : (NumberField.discr E : ℂ) =
        (Algebra.embeddingsMatrixReindex ℚ ℂ bEQ_re eE).det ^ 2 := by
      have h1 : (NumberField.discr E : ℚ) = Algebra.discr ℚ bEQ_re := by
        have ha : (NumberField.discr E : ℚ) = Algebra.discr ℚ bEQ := by
          have hb1 : NumberField.discr E = Algebra.discr ℤ bE_int := by
            dsimp only [NumberField.discr, bE_int]
            rw [Module.Basis.coe_reindex, Algebra.discr_reindex]
          rw [hb1]
          exact (Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) E bE_int).symm
        rw [ha]
        dsimp only [bEQ_re]
        rw [Module.Basis.coe_reindex, Algebra.discr_reindex]
      have h2 := congrArg (algebraMap ℚ ℂ) h1
      simpa only [map_intCast] using
        h2.trans (Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ bEQ_re eE)
    have hmul : Algebra.embeddingsMatrixReindex ℚ ℂ bProdQ eE =
        M_int.map (Int.castRingHom ℂ) * Algebra.embeddingsMatrixReindex ℚ ℂ bEQ_re eE := by
      ext p' q'
      simp only [Algebra.embeddingsMatrixReindex, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm, Algebra.embeddingsMatrix_apply,
        Matrix.mul_apply, Matrix.map_apply, eq_intCast, M_int, Matrix.of_apply, bEQ_re,
        Module.Basis.reindex_apply, Equiv.symm_symm]
      have hrepr : bProd_coe p' = ∑ l : Fin (Module.finrank ℚ K) × Fin m,
          bE_int.repr (bProd_coe p') (e_idx l) • bE_int (e_idx l) := by
        conv_lhs => rw [← bE_int.sum_repr (bProd_coe p')]
        exact (Equiv.sum_comp e_idx (fun t ↦ bE_int.repr (bProd_coe p') t • bE_int t)).symm
      rw [hbProd_coe p']
      change (eE q') (algebraMap (𝓞 E) E (bProd_coe p')) = _
      conv_lhs => rw [hrepr]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_zsmul, map_zsmul, zsmul_eq_mul]
      congr 1
      simp [bEQ, Module.Basis.localizationLocalization_apply]
    have hdet_map : (M_int.map (Int.castRingHom ℂ)).det = (M_int.det : ℂ) := by
      simpa using (RingHom.map_det (Int.castRingHom ℂ) M_int).symm
    change algebraMap ℚ ℂ (Algebra.discr ℚ bProdQ) = _
    rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ bProdQ eE, hmul, Matrix.det_mul,
      hdet_map, mul_pow, hdiscr_E]
  -- Way 2: Kronecker × block-diagonal factorization!
  have h_way2 : (Algebra.discr ℚ bProdQ : ℂ) =
      (NumberField.discr K : ℂ) ^ m * (Algebra.norm ℤ D_e : ℂ) := by
    let MK : Matrix (Fin (Module.finrank ℚ K)) (Fin (Module.finrank ℚ K)) ℂ :=
      Algebra.embeddingsMatrixReindex ℚ ℂ bKQ eK
    let Mfib (i' : Fin (Module.finrank ℚ K)) : Matrix (Fin m) (Fin m) ℂ :=
      let := algC (eK i')
      Algebra.embeddingsMatrixReindex K ℂ b_e (eFib (eK i'))
    let A : Matrix (Fin (Module.finrank ℚ K) × Fin m) (Fin (Module.finrank ℚ K) × Fin m) ℂ :=
      Matrix.kroneckerMap (· * ·) MK (1 : Matrix (Fin m) (Fin m) ℂ)
    let B : Matrix (Fin (Module.finrank ℚ K) × Fin m) (Fin (Module.finrank ℚ K) × Fin m) ℂ :=
      (Matrix.blockDiagonal Mfib).submatrix
        (Equiv.prodComm (Fin (Module.finrank ℚ K)) (Fin m))
        (Equiv.prodComm (Fin (Module.finrank ℚ K)) (Fin m))
    have hfac : Algebra.embeddingsMatrixReindex ℚ ℂ bProdQ eE = A * B := by
      ext ⟨i, j⟩ ⟨i', j'⟩
      simp only [Algebra.embeddingsMatrixReindex, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm, Algebra.embeddingsMatrix_apply,
        Matrix.mul_apply, A, B, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.blockDiagonal_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i' (fun x _ hx ↦ by simp [hx]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
      rw [Finset.sum_eq_single j (fun y _ hy ↦ by simp [hy.symm]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp only [↓reduceIte, mul_one, MK, Mfib, Algebra.embeddingsMatrixReindex,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
        Equiv.symm_symm, Algebra.embeddingsMatrix_apply]
      change (mkEmb (i', j')) (bProdQ (i, j)) = _
      have hsmul : bProdQ (i, j) = algebraMap K E (bKQ i) * b_e j := by
        simp [bProdQ, Module.Basis.smulTower_apply, Algebra.smul_def]
      rw [hsmul, map_mul]
      congr 1
      let := algC (eK i')
      exact (eFib (eK i') j').commutes (bKQ i)
    have hdetA : A.det = MK.det ^ m := by simp [A, Matrix.det_kronecker]
    have hdetB : B.det = ∏ i' : Fin (Module.finrank ℚ K), (Mfib i').det := by
      dsimp only [B]
      rw [Matrix.det_submatrix_equiv_self (Equiv.prodComm (Fin (Module.finrank ℚ K)) (Fin m)),
        Matrix.det_blockDiagonal]
    have hdiscr_K : (NumberField.discr K : ℂ) = MK.det ^ 2 := by
      have h1 : (NumberField.discr K : ℚ) = Algebra.discr ℚ bKQ := by
        have hb1 : NumberField.discr K = Algebra.discr ℤ bK := by
          dsimp only [NumberField.discr, bK]
          rw [Module.Basis.coe_reindex, Algebra.discr_reindex]
        rw [hb1]
        exact (Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) K bK).symm
      have h2 := congrArg (algebraMap ℚ ℂ) h1
      simpa only [map_intCast] using
        h2.trans (Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ bKQ eK)
    have hdiscr_fib (i' : Fin (Module.finrank ℚ K)) :
        (eK i') (D_e : K) = (Mfib i').det ^ 2 := by
      rw [hD_e]
      let := algC (eK i')
      exact Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two K ℂ b_e (eFib (eK i'))
    have hnorm_fib :
        ∏ i' : Fin (Module.finrank ℚ K), (Mfib i').det ^ 2 = (Algebra.norm ℤ D_e : ℂ) := by
      rw [Finset.prod_congr rfl fun i' _ ↦ (hdiscr_fib i').symm,
        Equiv.prod_comp eK (fun φ : K →ₐ[ℚ] ℂ ↦ φ (D_e : K)),
        ← Algebra.norm_eq_prod_embeddings ℚ ℂ (D_e : K)]
      have hnorm_eq : Algebra.norm ℚ (D_e : K) = (Algebra.norm ℤ D_e : ℚ) := by
        exact_mod_cast Algebra.norm_localization ℤ (nonZeroDivisors ℤ) D_e
      change algebraMap ℚ ℂ (Algebra.norm ℚ (D_e : K)) = _
      rw [hnorm_eq]; simp
    change algebraMap ℚ ℂ (Algebra.discr ℚ bProdQ) = _
    rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ bProdQ eE, hfac, Matrix.det_mul,
      hdetA, hdetB, mul_pow, ← pow_mul, mul_comm m 2, pow_mul, ← hdiscr_K,
      ← Finset.prod_pow, hnorm_fib]
  -- Compare Way 1 and Way 2 in `ℂ`, take `‖·‖`, and cast back to `ℕ`!
  have heq := congrArg (‖·‖) (h_way1.symm.trans h_way2)
  simp only [norm_mul, norm_pow, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs,
    Int.cast_natCast] at heq
  rw [h_index]
  exact_mod_cast heq

/-- Fiber count for restricting `γ : L →ₐ[ℚ] ℂ` to a fixed embedding `σ₀ : K →ₐ[ℚ] ℂ` landing
in a normal field `L : IntermediateField ℚ ℂ`: every `σ : K →ₐ[ℚ] ℂ` occurs as
`twistEmb L γ σ₀ hσ₀` for exactly `Module.finrank ℚ L / Module.finrank ℚ K` embeddings `γ`. -/
lemma card_filter_twistEmb_eq
    {K : Type} [Field K] [NumberField K]
    (L : IntermediateField ℚ ℂ) [NumberField L] [Normal ℚ L]
    (hL_all : ∀ (σ : K →ₐ[ℚ] ℂ) (x : K), σ x ∈ L)
    (σ₀ σ : K →ₐ[ℚ] ℂ) :
    (Finset.univ.filter fun γ : L →ₐ[ℚ] ℂ ↦ twistEmb L γ σ₀ (hL_all σ₀) = σ).card *
        Module.finrank ℚ K =
      Module.finrank ℚ L := by
  let f (γ : L →ₐ[ℚ] ℂ) : K →ₐ[ℚ] ℂ := twistEmb L γ σ₀ (hL_all σ₀)
  -- Show all fibers of `f` have equal cardinality via `Gal(L/ℚ)` acting transitively on `K →ₐ[ℚ] ℂ`.
  have hfib_eq (σ₁ σ₂ : K →ₐ[ℚ] ℂ) :
      (Finset.univ.filter fun γ : L →ₐ[ℚ] ℂ ↦ f γ = σ₁).card =
        (Finset.univ.filter fun γ : L →ₐ[ℚ] ℂ ↦ f γ = σ₂).card := by
    let g₁ : K →ₐ[ℚ] L := σ₁.codRestrict L.toSubalgebra (hL_all σ₁)
    let g₂ : K →ₐ[ℚ] L := σ₂.codRestrict L.toSubalgebra (hL_all σ₂)
    let eR : g₁.fieldRange ≃ₐ[ℚ] g₂.fieldRange :=
      (AlgEquiv.ofInjectiveField g₁).symm.trans (AlgEquiv.ofInjectiveField g₂)
    let τ_hom : L →ₐ[ℚ] L := (g₂.fieldRange.val.comp eR.toAlgHom).liftNormal L
    let τ : L ≃ₐ[ℚ] L := AlgEquiv.ofBijective τ_hom
      ⟨τ_hom.injective, (LinearMap.injective_iff_surjective (f := τ_hom.toLinearMap)).1 τ_hom.injective⟩
    have hτ_comp : ∀ x : K, τ (g₁ x) = g₂ x := fun x ↦ by
      have h1 : τ_hom (g₁ x) = (g₂.fieldRange.val.comp eR.toAlgHom) ⟨g₁ x, ⟨x, rfl⟩⟩ :=
        AlgHom.liftNormal_commutes (g₂.fieldRange.val.comp eR.toAlgHom) L ⟨g₁ x, ⟨x, rfl⟩⟩
      change τ_hom (g₁ x) = g₂ x
      rw [h1]
      change ((AlgEquiv.ofInjectiveField g₂) ((AlgEquiv.ofInjectiveField g₁).symm ⟨g₁ x, ⟨x, rfl⟩⟩) : L) = g₂ x
      have hsym : (AlgEquiv.ofInjectiveField g₁).symm ⟨g₁ x, ⟨x, rfl⟩⟩ = x := by
        apply (AlgEquiv.ofInjectiveField g₁).injective
        rw [AlgEquiv.apply_symm_apply]; rfl
      rw [hsym]; rfl
    -- Precomposition `γ ↦ γ ∘ τ_L`? Wait: `f (γ ∘ τ) = γ ∘ τ ∘ σ₀`, NOT `τ ∘ γ ∘ σ₀`!
    -- Instead, conjugate `γ` on the LEFT via `L`'s normality: `γ (L) = L`, so `γ : L →ₐ[ℚ] ℂ`
    -- equals `L.val.comp γ_aut` for a unique `γ_aut : L ≃ₐ[ℚ] L`, and left-multiplying `γ_aut` by `τ`
    -- sends `f γ = σ₁` bijectively to `f (L.val.comp (τ.trans γ_aut)) = σ₂`!
    have h_toAut (γ : L →ₐ[ℚ] ℂ) : ∃! α : L ≃ₐ[ℚ] L, γ = L.val.comp α.toAlgHom := by
      have hmem (z : L) : γ z ∈ L := by
        have hP : Polynomial.aeval (γ z) (minpoly ℚ z) = 0 := by
          have h1 := congrArg γ (minpoly.aeval ℚ z)
          rw [map_zero] at h1
          rw [Polynomial.aeval_algHom_apply]
          exact h1
        have hsplits : ((minpoly ℚ z).map (algebraMap ℚ L)).Splits := Normal.splits inferInstance z
        have heval : (((minpoly ℚ z).map (algebraMap ℚ L)).map L.val.toRingHom).eval (γ z) = 0 := by
          rw [Polynomial.map_map,
            show L.val.toRingHom.comp (algebraMap ℚ L) = algebraMap ℚ ℂ from
              RingHom.ext fun q ↦ by simp,
            Polynomial.eval_map, ← Polynomial.aeval_def]
          exact hP
        obtain ⟨w, hw⟩ := exists_map_eq_of_splits L.val.toRingHom
          ((minpoly.monic (Algebra.IsIntegral.isIntegral z)).map _) hsplits heval
        exact hw ▸ w.2
      let α_hom : L →ₐ[ℚ] L := γ.codRestrict L.toSubalgebra hmem
      let α : L ≃ₐ[ℚ] L := AlgEquiv.ofBijective α_hom
        ⟨α_hom.injective, (LinearMap.injective_iff_surjective (f := α_hom.toLinearMap)).1 α_hom.injective⟩
      refine ⟨α, by ext z; rfl, fun β hβ ↦ ?_⟩
      apply AlgEquiv.ext; intro z
      apply Subtype.ext
      exact (congrArg (fun φ : L →ₐ[ℚ] ℂ ↦ φ z) hβ).symm
    choose toAut htoAut_eq htoAut_uniq using h_toAut
    refine Finset.card_bij (fun γ _ ↦ L.val.comp (τ.toAlgHom.comp (toAut γ).toAlgHom))
      (fun γ hγ ↦ ?_) (fun γ₁ _ γ₂ _ h ↦ ?_) (fun γ' hγ' ↦ ?_)
    · rw [Finset.mem_filter] at hγ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      ext x
      have h1 : (toAut γ) ⟨σ₀ x, hL_all σ₀ x⟩ = g₁ x := by
        apply Subtype.ext
        have := congrArg (fun φ : K →ₐ[ℚ] ℂ ↦ φ x) hγ.2
        have h2 := congrArg (fun φ : L →ₐ[ℚ] ℂ ↦ φ ⟨σ₀ x, hL_all σ₀ x⟩) (htoAut_eq γ)
        exact h2.symm.trans this
      change (τ ((toAut γ) ⟨σ₀ x, hL_all σ₀ x⟩) : ℂ) = σ₂ x
      rw [h1, hτ_comp x]; rfl
    · have h1 : τ.toAlgHom.comp (toAut γ₁).toAlgHom = τ.toAlgHom.comp (toAut γ₂).toAlgHom := by
        apply AlgHom.ext; intro z
        apply Subtype.ext
        exact congrArg (fun φ : L →ₐ[ℚ] ℂ ↦ φ z) h
      have h2 : toAut γ₁ = toAut γ₂ := by
        apply AlgEquiv.ext; intro z
        exact τ.injective (congrArg (fun φ : L →ₐ[ℚ] L ↦ φ z) h1)
      rw [htoAut_eq γ₁, htoAut_eq γ₂, h2]
    · rw [Finset.mem_filter] at hγ'
      let γ : L →ₐ[ℚ] ℂ := L.val.comp (τ.symm.toAlgHom.comp (toAut γ').toAlgHom)
      have hγ_aut : toAut γ = (toAut γ').trans τ.symm :=
        (htoAut_uniq γ ((toAut γ').trans τ.symm) (by ext z; rfl)).symm
      refine ⟨γ, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · ext x
        have h2 : (toAut γ') ⟨σ₀ x, hL_all σ₀ x⟩ = g₂ x := by
          apply Subtype.ext
          have := congrArg (fun φ : K →ₐ[ℚ] ℂ ↦ φ x) hγ'.2
          have h3 := congrArg (fun φ : L →ₐ[ℚ] ℂ ↦ φ ⟨σ₀ x, hL_all σ₀ x⟩) (htoAut_eq γ')
          exact h3.symm.trans this
        change (τ.symm ((toAut γ') ⟨σ₀ x, hL_all σ₀ x⟩) : ℂ) = σ₁ x
        rw [h2, ← hτ_comp x, AlgEquiv.symm_apply_apply]; rfl
      · rw [hγ_aut]
        ext z
        change (τ (τ.symm ((toAut γ') z)) : ℂ) = γ' z
        rw [AlgEquiv.apply_symm_apply]
        exact (congrArg (fun φ : L →ₐ[ℚ] ℂ ↦ φ z) (htoAut_eq γ')).symm
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (L →ₐ[ℚ] ℂ)))
    (t := (Finset.univ : Finset (K →ₐ[ℚ] ℂ))) (f := f) (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ, AlgHom.card ℚ L ℂ] at hsum
  have hconst : (∑ σ' : K →ₐ[ℚ] ℂ, (Finset.univ.filter fun γ : L →ₐ[ℚ] ℂ ↦ f γ = σ').card) =
      (Finset.univ.filter fun γ : L →ₐ[ℚ] ℂ ↦ f γ = σ).card * Module.finrank ℚ K := by
    rw [Finset.sum_congr rfl fun σ' _ ↦ hfib_eq σ' σ, Finset.sum_const, Finset.card_univ,
      AlgHom.card ℚ K ℂ, smul_eq_mul, mul_comm]
  exact hconst.symm.trans hsum.symm

/-- **Unconditional Relative Discriminant Local Sum Formula for EVERY Tower `ℚ ⊆ K ⊆ E` and
EVERY Prime `p` (ramified or unramified, wildly ramified, `p = 2`, monogenic or non-monogenic):**
for any local monogenic generators `α : FinPlace E → 𝓞 E` at `p`, the sum over all `q ∣ p` and
all distinct pairs `(ψ₁, ψ₂)` in `algEmbFiber E p q` sharing the same restriction to `K` of
`-Real.log ‖ιₚ (ψ₁ (α q) - ψ₂ (α q))‖` equals
`(v_p(|discr E|) - [E : K] * v_p(|discr K|)) * Real.log p`! -/
theorem sum_sameSubfield_localDisc_eq
    (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsScalarTower ℚ K E]
    (p : ℕ) [hp : Fact p.Prime] [New.PadicPlace p]
    (α : FinPlace E → 𝓞 E)
    (hα_span : ∀ q ∈ finPlacesAbove E p, ∀ (N : ℕ) (x : 𝓞 E),
      ∃ c : Fin q.localDeg → ℤ,
        x - ∑ j : Fin q.localDeg, c j • (α q) ^ (j : ℕ) ∈
          q.asIdeal ^ (N * q.asIdeal.ramificationIdx ℤ)) :
    (∑ q ∈ finPlacesAbove E p,
      ∑ ψ₁ ∈ algEmbFiber E p q,
        ∑ ψ₂ ∈ (algEmbFiber E p q).erase ψ₁,
          if ψ₁.comp (IsScalarTower.toAlgHom ℚ K E) = ψ₂.comp (IsScalarTower.toAlgHom ℚ K E)
          then -Real.log ‖(New.ιₚ (ψ₁ (α q : E) - ψ₂ (α q : E)) : ℂ_[p])‖
          else 0) =
      (((NumberField.discr E).natAbs.factorization p : ℝ) -
        (Module.finrank K E : ℝ) * ((NumberField.discr K).natAbs.factorization p : ℝ)) *
        Real.log (p : ℝ) := by
  let L : IntermediateField ℚ ℂ := New.galoisClosureC E
  let m : ℕ := Module.finrank K E
  have hL_E (ψ : E →ₐ[ℚ] ℂ) (x : E) : ψ x ∈ L := New.mem_galoisClosureC E ψ.toRingHom x
  have hL_K (σ : K →ₐ[ℚ] ℂ) (x : K) : σ x ∈ L := by
    let := σ.toRingHom.toAlgebra
    have : IsScalarTower ℚ K ℂ := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun q ↦ by
      change algebraMap ℚ ℂ q = σ (algebraMap ℚ K q); simp)
    let ψ : E →ₐ[ℚ] ℂ := (IsAlgClosed.lift : E →ₐ[K] ℂ).restrictScalars ℚ
    have hEq : σ x = ψ (algebraMap K E x) := ((IsAlgClosed.lift : E →ₐ[K] ℂ).commutes x).symm
    rw [hEq]
    exact hL_E ψ (algebraMap K E x)
  let σ₀ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let S : Finset (E →ₐ[ℚ] ℂ) :=
    Finset.univ.filter fun ψ : E →ₐ[ℚ] ℂ ↦ ψ.comp (IsScalarTower.toAlgHom ℚ K E) = σ₀
  have hL_S : ∀ ψ ∈ S, ∀ x : E, ψ x ∈ L := fun ψ _ x ↦ hL_E ψ x
  let hsub := subsetOrderLattice_le_stdBasisLattice E S L hL_S
  let I : Ideal (𝓞 L) := detIdeal (subsetOrderLattice E S L hL_S) hsub
  -- Get a coprime-index `𝓞 K`-basis `e : Fin m → 𝓞 E` of `E` at `p`.
  obtain ⟨e, b_e, c, hb_e, hcop_c, hc_mem, hcop_idx⟩ :=
    exists_coprime_index_basis_over_subfield K E p
  let D_e : 𝓞 K := ⟨Algebra.discr K b_e, isIntegral_discr_of_ringOfIntegers e b_e hb_e⟩
  have hD_e_ne : D_e ≠ 0 := by
    intro h0
    have hK0 : Algebra.discr K b_e = 0 := congrArg (algebraMap (𝓞 K) K) h0
    exact Algebra.discr_not_zero_of_basis K b_e hK0
  -- Identify `S` with `E →ₐ[K] ℂ` (via `σ₀`) and `Fin m`.
  let algC₀ : Algebra K ℂ := σ₀.toRingHom.toAlgebra
  have htower₀ : let := algC₀; IsScalarTower ℚ K ℂ := by
    let := algC₀
    exact IsScalarTower.of_algebraMap_eq' (RingHom.ext fun q ↦ by
      change algebraMap ℚ ℂ q = σ₀ (algebraMap ℚ K q); simp)
  let e_fib : (let := algC₀; E →ₐ[K] ℂ) ≃ S :=
    let := algC₀
    have := htower₀
    { toFun := fun φ ↦ ⟨φ.restrictScalars ℚ,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, AlgHom.ext fun x ↦ φ.commutes x⟩⟩
      invFun := fun ψ ↦
        { toFun := ψ.1
          map_one' := map_one ψ.1
          map_mul' := map_mul ψ.1
          map_zero' := map_zero ψ.1
          map_add' := map_add ψ.1
          commutes' := fun x ↦ congrArg (fun f : K →ₐ[ℚ] ℂ ↦ f x) (Finset.mem_filter.1 ψ.2).2 }
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hcard_S : Fintype.card S = m := by
    rw [← Fintype.card_congr e_fib]
    let := algC₀
    exact AlgHom.card K E ℂ
  let e_S : Fin m ≃ S := (Fintype.equivFinOfCardEq hcard_S).symm
  -- Step 1: Compare `multiplicity q_L.asIdeal I` with `multiplicity q_L.asIdeal (Ideal.span {det_e})`
  -- for every `q_L ∈ finPlacesAbove L p`, where `det_e ^ 2 = σ₀(D_e)`!
  let M_e : Matrix (Fin m) (Fin m) (𝓞 L) :=
    Matrix.of fun i j ↦ ⟨⟨(e_S j).1 (e i : E), hL_E _ _⟩,
      (e i).2.map ((e_S j).1.codRestrict L.toSubalgebra (hL_E _)).toRingHom.toIntAlgHom⟩
  let det_e : 𝓞 L := M_e.det
  have hdet_e_sq : (det_e : L) ^ 2 = ⟨σ₀ (D_e : K), hL_K σ₀ (D_e : K)⟩ := by
    apply Subtype.ext
    change ((det_e : L) : ℂ) ^ 2 = σ₀ (D_e : K)
    have hmap : ((det_e : L) : ℂ) =
        (let := algC₀; Algebra.embeddingsMatrixReindex K ℂ b_e (e_S.trans e_fib.symm)).det := by
      let f : 𝓞 L →+* ℂ := L.val.toRingHom.comp (algebraMap (𝓞 L) L)
      change f M_e.det = _
      rw [RingHom.map_det]
      congr 1; ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M_e,
        Algebra.embeddingsMatrixReindex, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm, Algebra.embeddingsMatrix_apply, hb_e]
      rfl
    rw [hmap]
    let := algC₀
    exact (Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two K ℂ b_e (e_S.trans e_fib.symm)).symm
  have hdet_e_ne : det_e ≠ 0 := by
    intro h0
    have h1 : (det_e : L) ^ 2 = 0 := by rw [h0]; simp
    rw [hdet_e_sq] at h1
    have h2 : σ₀ (D_e : K) = 0 := congrArg Subtype.val h1
    exact hD_e_ne (Subtype.ext ((map_eq_zero_iff σ₀ σ₀.injective).1 h2))
  have hdet_e_mem : det_e ∈ I := by
    let v : S → subsetOrderLattice E S L hL_S := fun r' ↦
      ⟨fun ψ ↦ ⟨ψ.1 (e (e_S.symm r') : E), hL_E _ _⟩, Submodule.subset_span ⟨e (e_S.symm r'), rfl⟩⟩
    let Av : Matrix S S (𝓞 L) :=
      Matrix.of fun r' ψ ↦ ⟨(v r').1 ψ, (mem_stdBasisLattice_iff _).1 (hsub (v r').2) ψ⟩
    have hAv_eq : Av.det = det_e := by
      rw [← Matrix.det_submatrix_equiv_self e_S Av]
      congr 1; ext i j
      change (e_S j).1 (e (e_S.symm (e_S i)) : E) = (e_S j).1 (e i : E)
      rw [Equiv.symm_apply_apply]
    rw [← hAv_eq]
    exact Submodule.subset_span ⟨v, rfl⟩
  have hc_I_le : Ideal.span {(c : 𝓞 L) ^ m} * I ≤ Ideal.span {det_e} := by
    rw [Ideal.mul_le]
    intro a ha x hx
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨a', rfl⟩ := ha
    -- Show `(c : 𝓞 L) ^ m * x ∈ Ideal.span {det_e}` for all `x ∈ I`.
    suffices h : (c : 𝓞 L) ^ m * x ∈ Ideal.span {det_e} by
      rw [mul_comm ((c : 𝓞 L) ^ m) a', mul_assoc]
      exact Ideal.mul_mem_left _ a' h
    rw [show I = detIdeal (subsetOrderLattice E S L hL_S) hsub from rfl, detIdeal] at hx
    refine Submodule.span_induction ?_ (by simp)
      (fun x₁ x₂ _ _ h₁ h₂ ↦ by rw [mul_add]; exact Ideal.add_mem _ h₁ h₂)
      (fun r₀ x₁ _ h₁ ↦ by
        rw [smul_eq_mul, ← mul_assoc, mul_comm ((c : 𝓞 L) ^ m) r₀, mul_assoc]
        exact Ideal.mul_mem_left _ r₀ h₁) hx
    rintro _ ⟨v, rfl⟩
    let Av : Matrix S S (𝓞 L) :=
      Matrix.of fun r' ψ ↦ ⟨(v r').1 ψ, (mem_stdBasisLattice_iff _).1 (hsub (v r').2) ψ⟩
    -- Every `w ∈ subsetOrderLattice E S L hL_S` satisfies `c • w` in the `𝓞 L`-span of the rows of `M_e`!
    have hrow_span (w : S → L) (hw : w ∈ subsetOrderLattice E S L hL_S) :
        ∃ g : Fin m → 𝓞 L, ∀ j : Fin m, (c : L) * w (e_S j) = ∑ i : Fin m, (g i : L) * (M_e i j : L) := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨a₀, rfl⟩
        have hcm := hc_mem a₀
        rw [Finsupp.mem_span_range_iff_exists_finsupp] at hcm
        obtain ⟨f, hf⟩ := hcm
        refine ⟨fun i ↦ ⟨⟨σ₀ (f i : K), hL_K σ₀ _⟩,
          (f i).2.map (σ₀.codRestrict L.toSubalgebra (hL_K σ₀)).toRingHom.toIntAlgHom⟩, fun j ↦ ?_⟩
        apply Subtype.ext
        have hf_E : ((c : 𝓞 K) • a₀ : 𝓞 E) = ∑ i : Fin m, f i • e i := by
          rw [← hf, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        have h1 := congrArg (fun z : 𝓞 E ↦ (e_S j).1 (z : E)) hf_E
        have hL_side : (e_S j).1 (((c : 𝓞 K) • a₀ : 𝓞 E) : E) = (c : ℂ) * (e_S j).1 (a₀ : E) := by
          have : (((c : 𝓞 K) • a₀ : 𝓞 E) : E) = (c : E) * (a₀ : E) := by
            change algebraMap (𝓞 E) E ((c : 𝓞 K) • a₀) = _
            rw [Algebra.smul_def, map_mul]; simp
          rw [this, map_mul, map_natCast]
        have hR_side : (e_S j).1 ((∑ i : Fin m, f i • e i : 𝓞 E) : E) =
            ∑ i : Fin m, σ₀ (f i : K) * (e_S j).1 (e i : E) := by
          have : ((∑ i : Fin m, f i • e i : 𝓞 E) : E) =
              ∑ i : Fin m, algebraMap K E (f i : K) * (e i : E) := by
            change algebraMap (𝓞 E) E _ = _
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Algebra.smul_def, map_mul]; rfl
          rw [this, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul]
          congr 1
          exact congrArg (fun φ : K →ₐ[ℚ] ℂ ↦ φ (f i : K)) (Finset.mem_filter.1 (e_S j).2).2
        rw [hL_side, hR_side] at h1
        push_cast
        exact h1
      · exact ⟨0, fun j ↦ by simp⟩
      · rintro w₁ w₂ _ _ ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩
        refine ⟨g₁ + g₂, fun j ↦ ?_⟩
        simp only [Pi.add_apply, mul_add, hg₁ j, hg₂ j, ← Finset.sum_add_distrib, ← add_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [map_add]
      · rintro r₀ w₁ _ ⟨g₁, hg₁⟩
        refine ⟨fun i ↦ r₀ * g₁ i, fun j ↦ ?_⟩
        simp only [Pi.smul_apply, Algebra.smul_def, mul_left_comm (c : L) (r₀ : L), hg₁ j,
          Finset.mul_sum, map_mul, mul_assoc]
    choose B hB using fun r' : Fin m ↦ hrow_span (v (e_S r')).1 (v (e_S r')).2
    let B_mat : Matrix (Fin m) (Fin m) (𝓞 L) := Matrix.of B
    have hmat_eq : (c : 𝓞 L) • (Av.submatrix e_S e_S) = B_mat * M_e := by
      ext r' j
      have hL_eq : (((c : 𝓞 L) • (Av.submatrix e_S e_S)) r' j : L) = (c : L) * (v (e_S r')).1 (e_S j) := by
        change algebraMap (𝓞 L) L ((c : 𝓞 L) * Av (e_S r') (e_S j)) = _
        rw [map_mul, map_natCast]; rfl
      have hR_eq : (((B_mat * M_e) r' j : 𝓞 L) : L) = ∑ i : Fin m, (B r' i : L) * (M_e i j : L) := by
        change algebraMap (𝓞 L) L (∑ i : Fin m, B r' i * M_e i j) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul]
      exact congrArg Subtype.val (hL_eq.trans ((hB r' j).trans hR_eq.symm))
    have hdet_mul := congrArg Matrix.det hmat_eq
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_submatrix_equiv_self, Matrix.det_mul] at hdet_mul
    change (c : 𝓞 L) ^ m * Av.det ∈ Ideal.span {det_e}
    rw [hdet_mul]
    exact Ideal.mem_span_singleton.2 ⟨B_mat.det, mul_comm _ _⟩
  -- Hence at every `q_L ∈ finPlacesAbove L p`, `multiplicity q_L.asIdeal I = multiplicity q_L.asIdeal (Ideal.span {det_e})`!
  have hI_ne : I ≠ ⊥ := fun hbot ↦ hdet_e_ne (by
    have := hdet_e_mem; rw [hbot, Ideal.mem_bot] at this; exact this)
  have hmult_eq (q_L : FinPlace L) (hq_L : q_L ∈ finPlacesAbove L p) :
      multiplicity q_L.asIdeal I = multiplicity q_L.asIdeal (Ideal.span {det_e}) := by
    have hc_ne : (c : 𝓞 L) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.2 (by
      rintro rfl; exact hp.out.not_isUnit (by simpa using hcop_c)))
    have hfin_I : FiniteMultiplicity q_L.asIdeal I := FiniteMultiplicity.of_prime_left q_L.prime hI_ne
    have hfin_det : FiniteMultiplicity q_L.asIdeal (Ideal.span {det_e}) :=
      FiniteMultiplicity.of_prime_left q_L.prime (Ideal.span_singleton_eq_bot.not.2 hdet_e_ne)
    have hfin_cI : FiniteMultiplicity q_L.asIdeal (Ideal.span {(c : 𝓞 L) ^ m} * I) :=
      FiniteMultiplicity.of_prime_left q_L.prime
        (mul_ne_zero (Ideal.span_singleton_eq_bot.not.2 hc_ne) hI_ne)
    have h_le1 : multiplicity q_L.asIdeal I ≤ multiplicity q_L.asIdeal (Ideal.span {det_e}) := by
      have hdvd : I ∣ Ideal.span {det_e} := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hdet_e_mem)
      have hem := emultiplicity_le_emultiplicity_of_dvd_right (a := q_L.asIdeal) hdvd
      rw [hfin_I.emultiplicity_eq_multiplicity, hfin_det.emultiplicity_eq_multiplicity] at hem
      exact Nat.cast_le.1 hem
    have h_le2 : multiplicity q_L.asIdeal (Ideal.span {det_e}) ≤
        multiplicity q_L.asIdeal (Ideal.span {(c : 𝓞 L) ^ m} * I) := by
      have hdvd : Ideal.span {det_e} ∣ Ideal.span {(c : 𝓞 L) ^ m} * I := Ideal.dvd_iff_le.2 hc_I_le
      have hem := emultiplicity_le_emultiplicity_of_dvd_right (a := q_L.asIdeal) hdvd
      rw [hfin_det.emultiplicity_eq_multiplicity, hfin_cI.emultiplicity_eq_multiplicity] at hem
      exact Nat.cast_le.1 hem
    have hc_not_mem : (c : 𝓞 L) ∉ q_L.asIdeal := by
      intro hmem
      have hp_mem : (p : 𝓞 L) ∈ q_L.asIdeal := (mem_finPlacesAbove_iff hp.out).1 hq_L
      have hab := Nat.gcd_eq_gcd_ab p c
      rw [hcop_c.gcd_eq_one] at hab
      have h1 : (1 : 𝓞 L) ∈ q_L.asIdeal := by
        have hcast : (1 : 𝓞 L) = (p : 𝓞 L) * (p.gcdA c : 𝓞 L) + (c : 𝓞 L) * (p.gcdB c : 𝓞 L) := by
          exact_mod_cast hab
        rw [hcast]
        exact q_L.asIdeal.add_mem (q_L.asIdeal.mul_mem_right _ hp_mem)
          (q_L.asIdeal.mul_mem_right _ hmem)
      exact q_L.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    have hnot_dvd_c : ¬q_L.asIdeal ∣ Ideal.span {(c : 𝓞 L) ^ m} := by
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact fun h ↦ hc_not_mem (q_L.isPrime.mem_of_pow_mem m h)
    rw [multiplicity_mul q_L.prime hfin_cI, multiplicity_eq_zero_of_not_dvd hnot_dvd_c, zero_add] at h_le2
    exact le_antisymm h_le1 h_le2
  -- Step 2: Sum `norm_detIdeal_subsetOrderLattice_eq` over all `γ : L →ₐ[ℚ] ℂ`!
  have hlog_p_pos : 0 < Real.log (p : ℝ) := Real.log_pos (Nat.one_lt_cast.2 hp.out.one_lt)
  have hLHS :
      (∑ γ : L →ₐ[ℚ] ℂ,
        (2 * multiplicity (primeOfAlgHom L p γ).asIdeal I : ℝ) /
          ((primeOfAlgHom L p γ).asIdeal.ramificationIdx ℤ : ℝ)) * Real.log (p : ℝ) =
      (((Module.finrank ℚ L : ℝ) / (Module.finrank ℚ K : ℝ)) *
        (((NumberField.discr E).natAbs.factorization p : ℝ) -
          (m : ℝ) * ((NumberField.discr K).natAbs.factorization p : ℝ))) * Real.log (p : ℝ) := by
    let D_e_L : 𝓞 L := det_e ^ 2
    have hD_e_L_val : (D_e_L : L) = ⟨σ₀ (D_e : K), hL_K σ₀ (D_e : K)⟩ := by
      change (det_e : L) ^ 2 = _; exact hdet_e_sq
    have hD_e_L_ne : D_e_L ≠ 0 := pow_ne_zero 2 hdet_e_ne
    have hmult2 (γ : L →ₐ[ℚ] ℂ) :
        2 * multiplicity (primeOfAlgHom L p γ).asIdeal I =
          multiplicity (primeOfAlgHom L p γ).asIdeal (Ideal.span {D_e_L}) := by
      have hq := primeOfAlgHom_mem_finPlacesAbove (p := p) γ
      rw [hmult_eq _ hq]
      have hsq : Ideal.span {D_e_L} = Ideal.span {det_e} * Ideal.span {det_e} := by
        rw [Ideal.span_singleton_mul_span_singleton, ← sq]
      have hfin : FiniteMultiplicity (primeOfAlgHom L p γ).asIdeal (Ideal.span {det_e} * Ideal.span {det_e}) :=
        FiniteMultiplicity.of_prime_left (primeOfAlgHom L p γ).prime
          (mul_ne_zero (Ideal.span_singleton_eq_bot.not.2 hdet_e_ne) (Ideal.span_singleton_eq_bot.not.2 hdet_e_ne))
      rw [hsq, multiplicity_mul (primeOfAlgHom L p γ).prime hfin, two_mul]
    have hsum_I :
        (∑ γ : L →ₐ[ℚ] ℂ,
          (2 * multiplicity (primeOfAlgHom L p γ).asIdeal I : ℝ) /
            ((primeOfAlgHom L p γ).asIdeal.ramificationIdx ℤ : ℝ)) =
        ((Ideal.absNorm (Ideal.span {D_e_L} : Ideal (𝓞 L))).factorization p : ℝ) := by
      have h1 : ∀ γ : L →ₐ[ℚ] ℂ,
          (2 * multiplicity (primeOfAlgHom L p γ).asIdeal I : ℝ) /
              ((primeOfAlgHom L p γ).asIdeal.ramificationIdx ℤ : ℝ) =
            (multiplicity (primeOfAlgHom L p γ).asIdeal (Ideal.span {D_e_L}) : ℝ) /
              ((primeOfAlgHom L p γ).asIdeal.ramificationIdx ℤ : ℝ) := by
        intro γ
        rw [← Nat.cast_ofNat, ← Nat.cast_mul, hmult2 γ]
      rw [Finset.sum_congr rfl fun γ _ ↦ h1 γ]
      exact sum_algHom_multiplicity_div_ramificationIdx_eq L p
        (mt Ideal.span_singleton_eq_bot.1 hD_e_L_ne)
    rw [hsum_I]
    -- Compute `Ideal.absNorm (Ideal.span {D_e_L}) = |Norm ℤ D_e| ^ ([L : ℚ] / [K : ℚ])`!
    have hnorm_pow :
        (Ideal.absNorm (Ideal.span {D_e_L} : Ideal (𝓞 L))) ^ Module.finrank ℚ K =
          (Algebra.norm ℤ D_e).natAbs ^ Module.finrank ℚ L := by
      rw [Ideal.absNorm_span_singleton]
      have hC : ((Algebra.norm ℤ D_e_L : ℂ)) ^ Module.finrank ℚ K =
          ((Algebra.norm ℤ D_e : ℂ)) ^ Module.finrank ℚ L := by
        have hL_norm : (Algebra.norm ℤ D_e_L : ℂ) = ∏ γ : L →ₐ[ℚ] ℂ, γ (D_e_L : L) := by
          have h1 : Algebra.norm ℚ (D_e_L : L) = (Algebra.norm ℤ D_e_L : ℚ) := by
            exact_mod_cast Algebra.norm_localization ℤ (nonZeroDivisors ℤ) D_e_L
          have h2 := Algebra.norm_eq_prod_embeddings ℚ ℂ (D_e_L : L)
          rw [h1] at h2; simpa using h2
        have hK_norm : (Algebra.norm ℤ D_e : ℂ) = ∏ σ : K →ₐ[ℚ] ℂ, σ (D_e : K) := by
          have h1 : Algebra.norm ℚ (D_e : K) = (Algebra.norm ℤ D_e : ℚ) := by
            exact_mod_cast Algebra.norm_localization ℤ (nonZeroDivisors ℤ) D_e
          have h2 := Algebra.norm_eq_prod_embeddings ℚ ℂ (D_e : K)
          rw [h1] at h2; simpa using h2
        rw [hL_norm, hK_norm, ← Finset.prod_pow, ← Finset.prod_pow]
        have hfib := Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (L →ₐ[ℚ] ℂ)))
          (t := (Finset.univ : Finset (K →ₐ[ℚ] ℂ)))
          (g := fun γ : L →ₐ[ℚ] ℂ ↦ twistEmb L γ σ₀ (hL_K σ₀))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun γ ↦ (γ (D_e_L : L)) ^ Module.finrank ℚ K)
        rw [← hfib]
        refine Finset.prod_congr rfl fun σ _ ↦ ?_
        have hconst : ∀ γ ∈ Finset.univ.filter (fun γ : L →ₐ[ℚ] ℂ ↦ twistEmb L γ σ₀ (hL_K σ₀) = σ),
            (γ (D_e_L : L)) ^ Module.finrank ℚ K = (σ (D_e : K)) ^ Module.finrank ℚ K := by
          intro γ hγ
          rw [hD_e_L_val]
          change (twistEmb L γ σ₀ (hL_K σ₀) (D_e : K)) ^ _ = _
          rw [(Finset.mem_filter.1 hγ).2]
        rw [Finset.prod_congr rfl hconst, Finset.prod_const, ← pow_mul, mul_comm,
          card_filter_twistEmb_eq L hL_K σ₀ σ]
      have hnormC := congrArg (‖·‖) hC
      simp only [norm_pow, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs,
        Int.cast_natCast] at hnormC
      exact_mod_cast hnormC
    have hfac_eq :
        ((Ideal.absNorm (Ideal.span {D_e_L} : Ideal (𝓞 L))).factorization p) * Module.finrank ℚ K =
          (Algebra.norm ℤ D_e).natAbs.factorization p * Module.finrank ℚ L := by
      have h1 := congrArg (fun n : ℕ ↦ n.factorization p) hnorm_pow
      simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h1
      linarith
    -- Now use `discr_tower_of_integral_basis` + `hcop_idx` to replace `|Norm ℤ D_e|.factorization p`!
    have htower := discr_tower_of_integral_basis K E e b_e hb_e D_e rfl
    have hfac_tower := congrArg (fun n : ℕ ↦ n.factorization p) htower
    have hidx_ne : (Submodule.span (𝓞 K) (Set.range e)).toAddSubgroup.relIndex ⊤ ≠ 0 := by
      rintro h0; rw [h0] at hcop_idx; exact hp.out.not_isUnit (by simpa using hcop_idx)
    have hdE_ne : (NumberField.discr E).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero E)
    have hdK_ne : (NumberField.discr K).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero K)
    have hNorm_ne : (Algebra.norm ℤ D_e).natAbs ≠ 0 := by
      intro h0
      have := htower; rw [h0, mul_zero] at this
      exact mul_ne_zero (pow_ne_zero 2 hidx_ne) hdE_ne this
    rw [Nat.factorization_mul (pow_ne_zero 2 hidx_ne) hdE_ne,
      Nat.factorization_mul (pow_ne_zero m hdK_ne) hNorm_ne,
      Nat.factorization_pow, Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul] at hfac_tower
    have hidx_fac0 : ((Submodule.span (𝓞 K) (Set.range e)).toAddSubgroup.relIndex ⊤).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (hp.out.coprime_iff_not_dvd.1 hcop_idx)
    rw [hidx_fac0, mul_zero, zero_add] at hfac_tower
    have hNorm_fac_R : ((Algebra.norm ℤ D_e).natAbs.factorization p : ℝ) =
        ((NumberField.discr E).natAbs.factorization p : ℝ) -
          (m : ℝ) * ((NumberField.discr K).natAbs.factorization p : ℝ) := by
      have hnat : ((NumberField.discr E).natAbs.factorization p : ℝ) =
          (m : ℝ) * ((NumberField.discr K).natAbs.factorization p : ℝ) +
            ((Algebra.norm ℤ D_e).natAbs.factorization p : ℝ) := by exact_mod_cast hfac_tower
      linarith
    have hfac_R : ((Ideal.absNorm (Ideal.span {D_e_L} : Ideal (𝓞 L))).factorization p : ℝ) *
        (Module.finrank ℚ K : ℝ) =
        ((Algebra.norm ℤ D_e).natAbs.factorization p : ℝ) * (Module.finrank ℚ L : ℝ) := by
      exact_mod_cast hfac_eq
    have hK_ne : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
    have h_ratio : ((Ideal.absNorm (Ideal.span {D_e_L} : Ideal (𝓞 L))).factorization p : ℝ) =
        ((Module.finrank ℚ L : ℝ) / (Module.finrank ℚ K : ℝ)) *
          ((Algebra.norm ℤ D_e).natAbs.factorization p : ℝ) := by
      field_simp [hK_ne]
      linarith
    rw [h_ratio, hNorm_fac_R]
  -- Step 3: Evaluate the SAME sum via `norm_detIdeal_subsetOrderLattice_eq`!
  have hRHS :
      (∑ γ : L →ₐ[ℚ] ℂ,
        (2 * multiplicity (primeOfAlgHom L p γ).asIdeal I : ℝ) /
          ((primeOfAlgHom L p γ).asIdeal.ramificationIdx ℤ : ℝ)) * Real.log (p : ℝ) =
      ((Module.finrank ℚ L : ℝ) / (Module.finrank ℚ K : ℝ)) *
        (∑ q ∈ finPlacesAbove E p,
          ∑ ψ₁ ∈ algEmbFiber E p q,
            ∑ ψ₂ ∈ (algEmbFiber E p q).erase ψ₁,
              if ψ₁.comp (IsScalarTower.toAlgHom ℚ K E) = ψ₂.comp (IsScalarTower.toAlgHom ℚ K E)
              then -Real.log ‖(New.ιₚ (ψ₁ (α q : E) - ψ₂ (α q : E)) : ℂ_[p])‖
              else 0) := by
    have h_each (γ : L →ₐ[ℚ] ℂ) :
        ((2 * multiplicity (primeOfAlgHom L p γ).asIdeal I : ℝ) /
          ((primeOfAlgHom L p γ).asIdeal.ramificationIdx ℤ : ℝ)) * Real.log (p : ℝ) =
        ∑ q ∈ finPlacesAbove E p,
          ∑ ψ₁ ∈ algEmbFiber E p q,
            ∑ ψ₂ ∈ (algEmbFiber E p q).erase ψ₁,
              if ψ₁.comp (IsScalarTower.toAlgHom ℚ K E) = twistEmb L γ σ₀ (hL_K σ₀) ∧
                 ψ₂.comp (IsScalarTower.toAlgHom ℚ K E) = twistEmb L γ σ₀ (hL_K σ₀)
              then -Real.log ‖(New.ιₚ (ψ₁ (α q : E) - ψ₂ (α q : E)) : ℂ_[p])‖
              else 0 := by
      have hnorm := (norm_detIdeal_subsetOrderLattice_eq E S L hL_S γ p α hα_span).2
      let S_γ : Finset (E →ₐ[ℚ] ℂ) := S.attach.image fun ψ ↦ twistEmb L γ ψ.1 (hL_S ψ.1 ψ.2)
      -- Characterize `S_γ = {ψ | ψ|_K = twistEmb L γ σ₀}`!
      have hS_γ_eq : S_γ = Finset.univ.filter fun ψ : E →ₐ[ℚ] ℂ ↦
          ψ.comp (IsScalarTower.toAlgHom ℚ K E) = twistEmb L γ σ₀ (hL_K σ₀) := by
        apply Finset.eq_of_subset_of_card_le
        · intro ψ hψ
          obtain ⟨ψ₀, -, rfl⟩ := Finset.mem_image.1 hψ
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          ext x
          have hx := congrArg (fun f : K →ₐ[ℚ] ℂ ↦ f x) (Finset.mem_filter.1 ψ₀.2).2
          change γ ⟨ψ₀.1 (algebraMap K E x), _⟩ = γ ⟨σ₀ x, _⟩
          congr 1; exact Subtype.ext hx
        · have hcard_lhs : S_γ.card = m := by
            rw [Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (twistEmb_injective L γ h)),
              Finset.card_attach, ← Fintype.card_coe, hcard_S]
          have hcard_rhs : (Finset.univ.filter fun ψ : E →ₐ[ℚ] ℂ ↦
              ψ.comp (IsScalarTower.toAlgHom ℚ K E) = twistEmb L γ σ₀ (hL_K σ₀)).card = m := by
            let σ_γ := twistEmb L γ σ₀ (hL_K σ₀)
            let algC_γ : Algebra K ℂ := σ_γ.toRingHom.toAlgebra
            have htower_γ : let := algC_γ; IsScalarTower ℚ K ℂ := by
              let := algC_γ
              exact IsScalarTower.of_algebraMap_eq' (RingHom.ext fun q ↦ by
                change algebraMap ℚ ℂ q = σ_γ (algebraMap ℚ K q); simp)
            let e_γ : (let := algC_γ; E →ₐ[K] ℂ) ≃
                {ψ : E →ₐ[ℚ] ℂ // ψ.comp (IsScalarTower.toAlgHom ℚ K E) = σ_γ} :=
              let := algC_γ
              have := htower_γ
              { toFun := fun φ ↦ ⟨φ.restrictScalars ℚ, AlgHom.ext fun x ↦ φ.commutes x⟩
                invFun := fun ψ ↦
                  { toFun := ψ.1, map_one' := map_one ψ.1, map_mul' := map_mul ψ.1,
                    map_zero' := map_zero ψ.1, map_add' := map_add ψ.1,
                    commutes' := fun x ↦ congrArg (fun f : K →ₐ[ℚ] ℂ ↦ f x) ψ.2 }
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ Subtype.ext rfl }
            rw [← Fintype.card_subtype, ← Fintype.card_congr e_γ]
            let := algC_γ
            exact AlgHom.card K E ℂ
          rw [hcard_lhs, hcard_rhs]
      have hlog := congrArg (fun t : ℝ ↦ -Real.log t) hnorm
      have hp_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hp.out.pos)
      rw [Real.log_rpow hp_pos, Real.log_inv] at hlog
      have hL_simp : -((2 * multiplicity (primeOfAlgHom L p γ).asIdeal I : ℝ) /
          ((primeOfAlgHom L p γ).asIdeal.ramificationIdx ℤ : ℝ) * -Real.log (p : ℝ)) =
          ((2 * multiplicity (primeOfAlgHom L p γ).asIdeal I : ℝ) /
            ((primeOfAlgHom L p γ).asIdeal.ramificationIdx ℤ : ℝ)) * Real.log (p : ℝ) := by ring
      rw [hL_simp] at hlog
      rw [hlog]
      have hprod_pos : ∀ q ∈ finPlacesAbove E p, ∀ ψ₁ ∈ S_γ ∩ algEmbFiber E p q,
          ∀ ψ₂ ∈ (S_γ ∩ algEmbFiber E p q).erase ψ₁,
            ‖(New.ιₚ (ψ₁ (α q : E) - ψ₂ (α q : E)) : ℂ_[p])‖ ≠ 0 := by
        intro q hq ψ₁ hψ₁ ψ₂ hψ₂
        have hne : ψ₁ ≠ ψ₂ := Ne.symm (Finset.mem_erase.1 hψ₂).1
        have hq₁ : primeOfAlgHom E p ψ₁ = q := (Finset.mem_filter.1 (Finset.mem_inter.1 hψ₁).2).2
        have hq₂ : primeOfAlgHom E p ψ₂ = q :=
          (Finset.mem_filter.1 (Finset.mem_inter.1 (Finset.mem_erase.1 hψ₂).2).2).2
        exact norm_ne_zero_iff.2 ((map_ne_zero_iff New.ιₚ New.ιₚ.injective).2
          (sub_ne_zero.2 (local_monogenic_gen_separates hq (hα_span q hq) hq₁ hq₂ hne)))
      rw [Real.log_prod (fun q hq ↦ Finset.prod_ne_zero_iff.2 fun ψ₁ hψ₁ ↦
        Finset.prod_ne_zero_iff.2 fun ψ₂ hψ₂ ↦ hprod_pos q hq ψ₁ hψ₁ ψ₂ hψ₂), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [Real.log_prod (fun ψ₁ hψ₁ ↦ Finset.prod_ne_zero_iff.2 fun ψ₂ hψ₂ ↦ hprod_pos q hq ψ₁ hψ₁ ψ₂ hψ₂),
        ← Finset.sum_neg_distrib]
      symm
      rw [← Finset.sum_subset (Finset.inter_subset_right (s₁ := S_γ) (s₂ := algEmbFiber E p q))]
      · refine Finset.sum_congr rfl fun ψ₁ hψ₁ ↦ ?_
        rw [Real.log_prod (fun ψ₂ hψ₂ ↦ hprod_pos q hq ψ₁ hψ₁ ψ₂ hψ₂), ← Finset.sum_neg_distrib]
        rw [← Finset.sum_subset (Finset.erase_subset_erase ψ₁
          (Finset.inter_subset_right (s₁ := S_γ) (s₂ := algEmbFiber E p q)))]
        · refine Finset.sum_congr rfl fun ψ₂ hψ₂ ↦ ?_
          have h1 : ψ₁ ∈ S_γ := (Finset.mem_inter.1 hψ₁).1
          have h2 : ψ₂ ∈ S_γ := (Finset.mem_inter.1 (Finset.mem_erase.1 hψ₂).2).1
          rw [hS_γ_eq, Finset.mem_filter] at h1 h2
          rw [ite_eq_left ⟨h1.2, h2.2⟩]
        · intro ψ₂ hψ₂ hnot
          have hnot2 : ψ₂ ∉ S_γ := fun h2 ↦ hnot (Finset.mem_erase.2
            ⟨(Finset.mem_erase.1 hψ₂).1, Finset.mem_inter.2 ⟨h2, (Finset.mem_erase.1 hψ₂).2⟩⟩)
          rw [hS_γ_eq, Finset.mem_filter] at hnot2
          exact ite_eq_right fun h ↦ hnot2 ⟨Finset.mem_univ _, h.2⟩
      · intro ψ₁ hψ₁ hnot
        have hnot1 : ψ₁ ∉ S_γ := fun h1 ↦ hnot (Finset.mem_inter.2 ⟨h1, hψ₁⟩)
        rw [hS_γ_eq, Finset.mem_filter] at hnot1
        refine Finset.sum_eq_zero fun ψ₂ _ ↦ ite_eq_right fun h ↦ hnot1 ⟨Finset.mem_univ _, h.1⟩
    rw [Finset.sum_mul, Finset.sum_congr rfl fun γ _ ↦ h_each γ]
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ψ₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ψ₂ _ ↦ ?_
    by_cases heqK : ψ₁.comp (IsScalarTower.toAlgHom ℚ K E) = ψ₂.comp (IsScalarTower.toAlgHom ℚ K E)
    · rw [ite_eq_left heqK]
      set σ₁ := ψ₁.comp (IsScalarTower.toAlgHom ℚ K E)
      have hcond (γ : L →ₐ[ℚ] ℂ) :
          (ψ₁.comp (IsScalarTower.toAlgHom ℚ K E) = twistEmb L γ σ₀ (hL_K σ₀) ∧
           ψ₂.comp (IsScalarTower.toAlgHom ℚ K E) = twistEmb L γ σ₀ (hL_K σ₀)) ↔
          twistEmb L γ σ₀ (hL_K σ₀) = σ₁ := by
        rw [← heqK]; exact ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, h.symm⟩⟩
      have hsum_f : (∑ γ : L →ₐ[ℚ] ℂ,
            if ψ₁.comp (IsScalarTower.toAlgHom ℚ K E) = twistEmb L γ σ₀ (hL_K σ₀) ∧
               ψ₂.comp (IsScalarTower.toAlgHom ℚ K E) = twistEmb L γ σ₀ (hL_K σ₀)
            then -Real.log ‖(New.ιₚ (ψ₁ (α q : E) - ψ₂ (α q : E)) : ℂ_[p])‖
            else 0) =
          ((Finset.univ.filter fun γ : L →ₐ[ℚ] ℂ ↦
            twistEmb L γ σ₀ (hL_K σ₀) = σ₁).card : ℝ) *
            -Real.log ‖(New.ιₚ (ψ₁ (α q : E) - ψ₂ (α q : E)) : ℂ_[p])‖ := by
        rw [Finset.sum_congr rfl fun γ _ ↦ by rw [if_congr (hcond γ) rfl rfl],
          ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_f]
      have hcard := card_filter_twistEmb_eq L hL_K σ₀ σ₁
      have hK_ne : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
      have hcard_R : ((Finset.univ.filter fun γ : L →ₐ[ℚ] ℂ ↦
          twistEmb L γ σ₀ (hL_K σ₀) = σ₁).card : ℝ) =
          (Module.finrank ℚ L : ℝ) / (Module.finrank ℚ K : ℝ) := by
        have h1 : ((Finset.univ.filter fun γ : L →ₐ[ℚ] ℂ ↦
            twistEmb L γ σ₀ (hL_K σ₀) = σ₁).card : ℝ) * (Module.finrank ℚ K : ℝ) =
            (Module.finrank ℚ L : ℝ) := by exact_mod_cast hcard
        exact (eq_div_iff hK_ne).2 h1
      rw [hcard_R]
    · rw [ite_eq_right heqK, mul_zero]
      refine Finset.sum_eq_zero fun γ _ ↦ ite_eq_right fun h ↦ heqK (h.1.trans h.2.symm)
  -- Cancel `([L : ℚ] / [K : ℚ]) > 0`!
  have hLK_pos : (0 : ℝ) < (Module.finrank ℚ L : ℝ) / (Module.finrank ℚ K : ℝ) :=
    div_pos (Nat.cast_pos.2 Module.finrank_pos) (Nat.cast_pos.2 Module.finrank_pos)
  have hcomb := hRHS.symm.trans hLHS
  have hcomb' : ((Module.finrank ℚ L : ℝ) / (Module.finrank ℚ K : ℝ)) *
      (∑ q ∈ finPlacesAbove E p,
        ∑ ψ₁ ∈ algEmbFiber E p q,
          ∑ ψ₂ ∈ (algEmbFiber E p q).erase ψ₁,
            if ψ₁.comp (IsScalarTower.toAlgHom ℚ K E) = ψ₂.comp (IsScalarTower.toAlgHom ℚ K E)
            then -Real.log ‖(New.ιₚ (ψ₁ (α q : E) - ψ₂ (α q : E)) : ℂ_[p])‖
            else 0) =
      ((Module.finrank ℚ L : ℝ) / (Module.finrank ℚ K : ℝ)) *
        ((((NumberField.discr E).natAbs.factorization p : ℝ) -
          (m : ℝ) * ((NumberField.discr K).natAbs.factorization p : ℝ)) * Real.log (p : ℝ)) := by
    rw [hcomb]; ring
  exact mul_left_cancel₀ hLK_pos.ne' hcomb'

end RelativeDiscriminantSum


end ERH.MarkedCMTypeLattice

end
