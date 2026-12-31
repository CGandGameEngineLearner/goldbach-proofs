
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Data.Fin.Tuple.Sort


open Matrix Module
open scoped Matrix


namespace LFInfra.BruhatTits
variable {R : Type*} [CommRing R] {n : ℕ}

private noncomputable def frame (b : Basis (Fin n) R (Fin n → R)) : GL (Fin n) R :=
  let s := Pi.basisFun R (Fin n)
  ⟨s.toMatrix b, b.toMatrix s, s.toMatrix_mul_toMatrix_flip b, b.toMatrix_mul_toMatrix_flip s⟩

private theorem frame_entry (b : Basis (Fin n) R (Fin n → R)) (i j : Fin n) :
    (frame b).val i j = b j i := Pi.basisFun_repr R _ _ _

/-- Permuting the parameters is conjugation by an integral basis change. -/
theorem permute_diagonal (σ : Equiv.Perm (Fin n)) (d : Fin n → R) :
    ∃ P : GL (Fin n) R, diagonal d = P.val * diagonal (d ∘ σ) * (P⁻¹).val := by
  let P := frame ((Pi.basisFun R _).reindex σ.symm)
  refine ⟨P, ?_⟩
  have h : diagonal d * P.val = P.val * diagonal (d ∘ σ) := by
    ext i j
    rw [diagonal_mul, mul_diagonal]
    simp only [P, frame_entry, Basis.reindex_apply, Equiv.symm_symm, Pi.basisFun_apply,
      Pi.single_apply, Function.comp_apply]
    split
    · subst i; simp
    · simp
  rw [← h, mul_assoc, Units.mul_inv, mul_one]

variable [IsDomain R] [IsDiscreteValuationRing R] {π : R}

/-- Apply PID diagonalization to the image lattice, then normalize and sort both bases. -/
theorem smith (hp : Irreducible π) (A : Matrix (Fin n) (Fin n) R) (hA : A.det ≠ 0) :
    ∃ (e : Fin n → ℕ) (U V : GL (Fin n) R), Monotone e ∧
      A = U.val * diagonal (fun i => π ^ e i) * V.val := by
  let E := LinearEquiv.ofInjective A.toLin' (mulVec_injective_of_det_ne_zero hA)
  obtain ⟨b, a, c, hc⟩ := A.toLin'.range.exists_smith_normal_form_of_rank_eq
    (Pi.basisFun R (Fin n)) E.finrank_eq.symm
  have ha (i : Fin n) : a i ≠ 0 := by
    intro h
    exact c.ne_zero i (Subtype.ext (by rw [hc, h, zero_smul]; rfl))
  choose d u hu using fun i => IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (ha i) hp
  let p := Tuple.sort d
  let B := (b.unitsSMul u).reindex p.symm
  let C := (c.map E.symm).reindex p.symm
  refine ⟨d ∘ p, frame B, (frame C)⁻¹, Tuple.monotone_sort d, ?_⟩
  have eq : A * (frame C).val = (frame B).val * diagonal (fun i => π ^ d (p i)) := by
    ext i j
    rw [mul_diagonal, frame_entry, Matrix.mul_apply]
    simp only [frame_entry, C, B, Basis.reindex_apply, Equiv.symm_symm, Basis.map_apply,
      Basis.unitsSMul_apply, Units.smul_def, Pi.smul_apply, smul_eq_mul]
    have h : A *ᵥ E.symm (c (p j)) = a (p j) • b (p j) :=
      (congrArg Subtype.val (E.apply_symm_apply (c (p j)))).trans (hc _)
    change (A *ᵥ E.symm (c (p j))) i = _
    rw [h, hu, Pi.smul_apply, smul_eq_mul, mul_right_comm]
  change A = (frame B).val * diagonal (fun i => π ^ d (p i)) * _
  rw [← eq, mul_assoc, Units.mul_inv, mul_one]

end LFInfra.BruhatTits

namespace LFInfra.BruhatTits
open Matrix IsDiscreteValuationRing
variable {R : Type*} [CommRing R] {n k : ℕ}

/-- Index maps may repeat rows or columns. Such minors vanish. -/
def minorIdeal (A : Matrix (Fin n) (Fin n) R) (k : ℕ) : Ideal R :=
  Ideal.span {x | ∃ r c : Fin k → Fin n, (A.submatrix r c).det = x}

theorem minorIdeal_le_iff {A : Matrix (Fin n) (Fin n) R} {I : Ideal R} :
    minorIdeal A k ≤ I ↔ ∀ r c : Fin k → Fin n, (A.submatrix r c).det ∈ I := by
  simp [minorIdeal, Ideal.span_le, Set.subset_def]
  grind

theorem minorIdeal_left (U A : Matrix (Fin n) (Fin n) R) :
    minorIdeal (U * A) k ≤ minorIdeal A k := by
  apply minorIdeal_le_iff.mpr
  intro r c
  let g := fun (i : Fin k) (l : Fin n) => U (r i) l • (fun j => A l (c j))
  have h : (U * A).submatrix r c = Matrix.of (fun i => ∑ l, g i l) := by
    ext i j
    simp [Matrix.mul_apply, g, Finset.sum_apply]
  let D := (detRowAlternating (R := R) (n := Fin k)).toMultilinearMap
  rw [h]
  change D (fun i => ∑ l, g i l) ∈ _
  rw [D.map_sum g]
  refine (minorIdeal A k).sum_mem fun t _ => ?_
  rw [show (fun i => g i (t i)) = (fun i => U (r i) (t i) • (A.submatrix t c) i) from rfl,
      D.map_smul_univ (fun i => U (r i) (t i)) (A.submatrix t c)]
  exact Ideal.mul_mem_left _ _ (minorIdeal_le_iff.mp le_rfl t c)

theorem minorIdeal_transpose (A : Matrix (Fin n) (Fin n) R) :
    minorIdeal Aᵀ k = minorIdeal A k := by
  apply le_antisymm <;> apply minorIdeal_le_iff.mpr <;> intro r c
  · rw [← transpose_submatrix, det_transpose]
    exact minorIdeal_le_iff.mp le_rfl c r
  · simpa only [← transpose_submatrix, det_transpose] using
      (minorIdeal_le_iff.mp (le_refl (minorIdeal Aᵀ k)) c r)

theorem minorIdeal_mul (U A V : Matrix (Fin n) (Fin n) R) :
    minorIdeal (U * A * V) k ≤ minorIdeal A k := by
  rw [← minorIdeal_transpose, transpose_mul]
  refine (minorIdeal_left _ _).trans ?_
  rw [minorIdeal_transpose]
  exact minorIdeal_left _ _

theorem minorIdeal_GL (U V : GL (Fin n) R) (A : Matrix (Fin n) (Fin n) R) :
    minorIdeal (U.val * A * V.val) k = minorIdeal A k := by
  refine le_antisymm (minorIdeal_mul _ _ _) ?_
  have h := minorIdeal_mul (k := k) (U⁻¹).val (U.val * A * V.val) (V⁻¹).val
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul,
    Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at h
  exact h

variable [IsDomain R] [IsDiscreteValuationRing R]

noncomputable def minorVal (A : Matrix (Fin n) (Fin n) R) (k : ℕ) : ℕ∞ :=
  ⨅ r : Fin k → Fin n, ⨅ c : Fin k → Fin n, addVal R (A.submatrix r c).det

theorem minorVal_attained (A : Matrix (Fin n) (Fin n) R) (hk : k ≤ n) :
    ∃ r c : Fin k → Fin n, addVal R (A.submatrix r c).det = minorVal A k := by
  have : Nonempty (Fin k → Fin n) := ⟨Fin.castLE hk⟩
  obtain ⟨r, hr⟩ := Finite.ciInf_mem
    (fun r : Fin k → Fin n => ⨅ c : Fin k → Fin n, addVal R (A.submatrix r c).det)
  refine ⟨r, ?_⟩
  unfold minorVal
  rw [← hr]
  exact Finite.ciInf_mem _

theorem minorVal_ideal (A : Matrix (Fin n) (Fin n) R) (hk : k ≤ n) :
    minorVal A k = ⨅ x : minorIdeal A k, addVal R x.val := by
  obtain ⟨r, c, h⟩ := minorVal_attained A hk
  apply le_antisymm
  · rw [← h]
    have hi : minorIdeal A k ≤ Ideal.span {(A.submatrix r c).det} := by
      refine minorIdeal_le_iff.mpr fun i j => Ideal.mem_span_singleton.mpr ?_
      rw [← addVal_le_iff_dvd, h]
      exact iInf_le_of_le i (iInf_le _ j)
    exact le_iInf fun x => addVal_le_iff_dvd.mpr (Ideal.mem_span_singleton.mp (hi x.property))
  · rw [← h]
    exact iInf_le (fun x : minorIdeal A k => addVal R x.val) ⟨_, minorIdeal_le_iff.mp le_rfl r c⟩

theorem minorVal_GL (U V : GL (Fin n) R) (A : Matrix (Fin n) (Fin n) R) (hk : k ≤ n) :
    minorVal (U.val * A * V.val) k = minorVal A k := by
  rw [minorVal_ideal _ hk, minorVal_ideal A hk, minorIdeal_GL]

theorem prefix_le {e : Fin n → ℕ} (he : Monotone e) (hk : k ≤ n)
    {r : Fin k → Fin n} (hr : Function.Injective r) :
    ∑ i, e (Fin.castLE hk i) ≤ ∑ i, e (r i) := by
  have hm := (Tuple.monotone_sort r).strictMono_of_injective (hr.comp (Tuple.sort r).injective)
  rw [← Equiv.sum_comp (Tuple.sort r) (fun i => e (r i))]
  refine Finset.sum_le_sum fun i _ => he ?_
  change i.val ≤ ((r ∘ Tuple.sort r) i).val
  induction k with
  | zero => exact Fin.elim0 i
  | succ k =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have h : ((r ∘ Tuple.sort r) i.castSucc).val < ((r ∘ Tuple.sort r) i.succ).val :=
        hm Fin.castSucc_lt_succ
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Finset.mem_univ _)) h)

variable {π : R}

theorem minorVal_diagonal (hp : Irreducible π) {e : Fin n → ℕ} (he : Monotone e) (hk : k ≤ n) :
    minorVal (diagonal fun i => π ^ e i) k = ↑(∑ i, e (Fin.castLE hk i)) := by
  let A := diagonal (fun i => π ^ e i)
  apply le_antisymm
  · refine iInf_le_of_le (Fin.castLE hk) (iInf_le_of_le (Fin.castLE hk) ?_)
    have h : A.submatrix (Fin.castLE hk) (Fin.castLE hk) =
        diagonal (fun i => π ^ e (Fin.castLE hk i)) := by
      ext i j
      simp [A, diagonal_apply, (Fin.castLE_injective hk).eq_iff]
    change addVal R (A.submatrix _ _).det ≤ _
    rw [h, det_diagonal, Finset.prod_pow_eq_pow_sum, hp.addVal_pow]
  · refine le_iInf fun r => le_iInf fun c => ?_
    rw [← hp.addVal_pow, addVal_le_iff_dvd]
    by_cases hr : Function.Injective r
    · have h : A.submatrix r c = diagonal (fun i => π ^ e (r i)) * (1 : Matrix _ _ R).submatrix r c := by
        ext i j
        simp [A, diagonal_apply, diagonal_mul, Matrix.one_apply]
      change _ ∣ (A.submatrix r c).det
      rw [h, det_mul, det_diagonal, Finset.prod_pow_eq_pow_sum]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (prefix_le he hk hr)) _
    · obtain ⟨i, j, h, hij⟩ := Function.not_injective_iff.mp hr
      rw [det_zero_of_row_eq hij (by ext l; simp [h])]
      exact dvd_zero _

/-- The minimum is realized by an actual choice of distinct rows and columns. -/
theorem smith_minors (hp : Irreducible π) {e : Fin n → ℕ} (he : Monotone e)
    (U V : GL (Fin n) R) {A : Matrix (Fin n) (Fin n) R}
    (h : A = U.val * diagonal (fun i => π ^ e i) * V.val) (hk : k ≤ n) :
    minorVal A k = ↑(∑ i, e (Fin.castLE hk i)) ∧
    ∃ r c : Fin k ↪ Fin n, addVal R (A.submatrix r c).det = minorVal A k := by
  have H : minorVal A k = ↑(∑ i, e (Fin.castLE hk i)) := by
    rw [h, minorVal_GL U V _ hk, minorVal_diagonal hp he hk]
  obtain ⟨r,c,hc⟩ := minorVal_attained A hk
  have hn : (A.submatrix r c).det ≠ 0 := by
    rw [Ne, ← addVal_eq_top_iff, hc, H]
    exact ENat.natCast_ne_top _
  refine ⟨H, ⟨r, ?_⟩, ⟨c, ?_⟩, hc⟩
  · intro i j hij
    by_contra hne
    exact hn (det_zero_of_row_eq hne (by ext l; simp [hij]))
  · intro i j hij
    by_contra hne
    exact hn (det_zero_of_column_eq hne (by intro l; simp [hij]))

theorem smith_unique (hp : Irreducible π) {e f : Fin n → ℕ} (he : Monotone e) (hf : Monotone f)
    (U V : GL (Fin n) R)
    (h : diagonal (fun i => π ^ e i) = U.val * diagonal (fun i => π ^ f i) * V.val) :
    e = f := by
  have H : ∀ k (hk : k ≤ n), ∑ i, e (Fin.castLE hk i) = ∑ i, f (Fin.castLE hk i) := by
    intro k hk
    apply ENat.natCast_inj.mp
    rw [← minorVal_diagonal hp he hk, ← minorVal_diagonal hp hf hk, h, minorVal_GL U V _ hk]
  funext i
  have hs := H (i.val + 1) i.isLt
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (fun j => f (Fin.castLE i.isLt j))] at hs
  exact Nat.add_left_cancel ((congrArg (· + e i) (H i.val (Nat.le_of_lt i.isLt))).symm.trans hs)

theorem smith_existsUnique (hp : Irreducible π) (A : Matrix (Fin n) (Fin n) R) (hA : A.det ≠ 0) :
    ∃! e : Fin n → ℕ, Monotone e ∧ ∃ U V : GL (Fin n) R,
      A = U.val * diagonal (fun i => π ^ e i) * V.val := by
  obtain ⟨e,U,V,he,h⟩ := smith hp A hA
  refine ⟨e, ⟨he,U,V,h⟩, ?_⟩
  rintro f ⟨hf,X,Y,k⟩
  apply smith_unique hp hf he (X⁻¹ * U) (V * Y⁻¹)
  simp only [Units.val_mul]
  rw [mul_assoc (X⁻¹).val, ← mul_assoc _ V.val, mul_assoc (X⁻¹).val, ← h, k,
    ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, mul_assoc, Units.mul_inv, mul_one]

end LFInfra.BruhatTits
