import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Basic.Complex.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Fintype.Order
import Mathlib.Order.Int.LeastGreatest
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/- Inlined from Chihaya Anon, Goldbach Langlands IwahoriHeckeCasselmanShalika. -/

section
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
end

section
open Matrix
open scoped Matrix nonZeroDivisors

namespace LFInfra.BruhatTits

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {π : R} {n : ℕ}

variable {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]

/-- Membership in the double coset with the indicated integer parameters. -/
def Cartan (π : R) (g : GL (Fin n) F) (w : Fin n → ℤ) : Prop :=
  ∃ U V : GL (Fin n) R, g.val = (RingHom.mapMatrix (algebraMap R F)) U.val *
    diagonal (fun i => (algebraMap R F) π ^ w i) * (RingHom.mapMatrix (algebraMap R F)) V.val

private theorem clearPower (hp : Irreducible π) (g : GL (Fin n) F) :
    ∃ (m : ℕ) (A : Matrix (Fin n) (Fin n) R), A.det ≠ 0 ∧
      (RingHom.mapMatrix (algebraMap R F)) A = (algebraMap R F) π ^ m • g.val := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite R⁰
    (fun p : Fin n × Fin n => g.val p.1 p.2)
  obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (nonZeroDivisors.ne_zero b.prop) hp
  choose a ha using hb
  let A := Matrix.of fun i j => (↑(u⁻¹) : R) * a (i,j)
  have H : (RingHom.mapMatrix (algebraMap R F)) A = (algebraMap R F) π ^ m • g.val := by
    ext i j
    change (algebraMap R F) ((↑(u⁻¹) : R) * a (i,j)) = (algebraMap R F) π ^ m * g.val i j
    have h : (algebraMap R F) (a (i,j)) = (b : R) • g.val i j := ha _
    rw [map_mul, h, Algebra.smul_def, hu, ← mul_assoc, ← map_mul, ← mul_assoc,
      Units.inv_mul, one_mul, map_pow]
  refine ⟨m, A, ?_, H⟩
  intro h
  have hn : (algebraMap R F) π ≠ 0 := mt IsFractionRing.to_map_eq_zero_iff.mp hp.ne_zero
  apply mul_ne_zero (pow_ne_zero (Fintype.card (Fin n)) (pow_ne_zero m hn)) g.det_ne_zero
  rw [← det_smul, ← H, ← RingHom.map_det, h, map_zero]

omit [IsDomain R] [IsDiscreteValuationRing R] in
private theorem cartan_shift (hp : Irreducible π) (g : GL (Fin n) F)
    (w : Fin n → ℤ) (m : ℕ) (e : Fin n → ℕ) (he : ∀ i, (e i : ℤ) = m + w i.rev) :
    Cartan π g w ↔ ∃ U V : GL (Fin n) R, (algebraMap R F) π ^ m • g.val =
      (RingHom.mapMatrix (algebraMap R F)) (U.val * diagonal (fun i => π ^ e i) * V.val) := by
  have hn : (algebraMap R F) π ≠ 0 := mt IsFractionRing.to_map_eq_zero_iff.mp hp.ne_zero
  obtain ⟨P, hP⟩ := permute_diagonal Fin.revPerm (fun i => π ^ e i.rev)
  simp only [Function.comp_def, Fin.revPerm_apply, Fin.rev_rev] at hP
  have hd : (algebraMap R F) π ^ m • diagonal (fun i => (algebraMap R F) π ^ w i) =
      (RingHom.mapMatrix (algebraMap R F)) (P.val * diagonal (fun i => π ^ e i) * (P⁻¹).val) := by
    rw [← hP]
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.smul_apply, smul_eq_mul, diagonal_apply_eq, RingHom.mapMatrix_apply,
        Matrix.map_apply, map_pow]
      rw [← zpow_natCast, ← zpow_natCast, he, Fin.rev_rev, zpow_add₀ hn]
    · simp [hij]
  have aux (U V : GL (Fin n) R) :
      (algebraMap R F) π ^ m • ((RingHom.mapMatrix (algebraMap R F)) U.val * diagonal (fun i => (algebraMap R F) π ^ w i) * (RingHom.mapMatrix (algebraMap R F)) V.val) =
      (RingHom.mapMatrix (algebraMap R F)) ((U * P).val * diagonal (fun i => π ^ e i) * (P⁻¹ * V).val) := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, hd]
    simp only [map_mul, Units.val_mul, mul_assoc]
  constructor
  · rintro ⟨U, V, h⟩
    exact ⟨U * P, P⁻¹ * V, h ▸ aux U V⟩
  · rintro ⟨U,V,h⟩
    refine ⟨U * P⁻¹, P * V, ?_⟩
    have H := aux (U * P⁻¹) (P * V)
    rw [inv_mul_cancel_left, inv_mul_cancel_right] at H
    ext i j
    exact mul_left_cancel₀ (pow_ne_zero m hn) (congrArg (fun M => M i j) (h.trans H.symm))

theorem cartan_exists (hp : Irreducible π) (g : GL (Fin n) F) :
    ∃ w : Fin n → ℤ, Antitone w ∧ Cartan π g w := by
  obtain ⟨m,A,hA,ha⟩ := clearPower hp g
  obtain ⟨e,U,V,he,h⟩ := smith hp A hA
  let w := fun i : Fin n => (e i.rev : ℤ) - m
  refine ⟨w, fun i j hij => by have := he (Fin.rev_anti hij); unfold w; omega, ?_⟩
  apply (cartan_shift hp g w m e (by intro i; simp [w])).mpr
  exact ⟨U,V,ha.symm.trans (congrArg (RingHom.mapMatrix (algebraMap R F)) h)⟩

theorem cartan_unique (hp : Irreducible π) {g : GL (Fin n) F} {w v : Fin n → ℤ}
    (hw : Antitone w) (hv : Antitone v) (h : Cartan π g w) (k : Cartan π g v) : w = v := by
  obtain ⟨b,hb⟩ := (Set.finite_range (fun i => max (-w i) (-v i))).bddAbove
  let m := b.toNat
  let e := fun i : Fin n => ((m : ℤ) + w i.rev).toNat
  let f := fun i : Fin n => ((m : ℤ) + v i.rev).toNat
  have bounds (i : Fin n) : max (-w i) (-v i) ≤ (m : ℤ) :=
    (hb (Set.mem_range_self i)).trans (Int.self_le_toNat _)
  have he (i) : (e i : ℤ) = m + w i.rev := Int.toNat_of_nonneg (by have := bounds i.rev; omega)
  have hf (i) : (f i : ℤ) = m + v i.rev := Int.toNat_of_nonneg (by have := bounds i.rev; omega)
  obtain ⟨U,V,hU⟩ := (cartan_shift hp g w m e he).mp h
  obtain ⟨X,Y,hX⟩ := (cartan_shift hp g v m f hf).mp k
  have H := Matrix.map_injective (IsFractionRing.injective R F) (hU.symm.trans hX)
  have eq : e = f := by
    apply smith_unique hp (e := e) (f := f)
      (fun _ _ hij => Int.toNat_le_toNat (add_le_add_right (hw (Fin.rev_anti hij)) _))
      (fun _ _ hij => Int.toNat_le_toNat (add_le_add_right (hv (Fin.rev_anti hij)) _))
      (U⁻¹ * X) (Y * V⁻¹)
    simp only [Units.val_mul]
    rw [mul_assoc (U⁻¹).val, ← mul_assoc _ Y.val, mul_assoc (U⁻¹).val, ← H,
      ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, mul_assoc, Units.mul_inv, mul_one]
  funext i
  have hi := he i.rev
  rw [eq, hf, Fin.rev_rev] at hi
  exact (add_left_cancel hi).symm

theorem cartan (hp : Irreducible π) (g : GL (Fin n) F) :
    ∃! w : Fin n → ℤ, Antitone w ∧ Cartan π g w := by
  obtain ⟨w,hw,h⟩ := cartan_exists hp g
  exact ⟨w, ⟨hw,h⟩, fun _ hv => cartan_unique hp hv.1 hw hv.2 h⟩

/-- The integral subgroup, embedded by the structural inclusion. -/
def integralGroup (R F : Type*) [CommRing R] [Field F] [Algebra R F] (n : ℕ) :
    Subgroup (GL (Fin n) F) := (GeneralLinearGroup.map (algebraMap R F)).range

noncomputable def representative (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]
    (hp : Irreducible π) (w : Fin n → ℤ) : GL (Fin n) F :=
  GeneralLinearGroup.mk'' (diagonal fun i => algebraMap R F π ^ w i) (by
    rw [det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      zpow_ne_zero _ (mt IsFractionRing.to_map_eq_zero_iff.mp hp.ne_zero))

abbrev Dominant (n : ℕ) := {w : Fin n → ℤ // Antitone w}

noncomputable def cartanCell (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]
    (hp : Irreducible π) (w : Dominant n) : Set (GL (Fin n) F) :=
  DoubleCoset.doubleCoset (representative F hp w.val) (integralGroup R F n) (integralGroup R F n)

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem mem_cell (hp : Irreducible π) (g : GL (Fin n) F) (w : Dominant n) :
    g ∈ cartanCell F hp w ↔ Cartan π g w.val := by
  rw [cartanCell, DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,rfl⟩
    exact ⟨u,v,rfl⟩
  · rintro ⟨u,v,h⟩
    exact ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,Units.ext h⟩

theorem cartan_decomposition (hp : Irreducible π) :
    (⋃ w : Dominant n, cartanCell F hp w) = Set.univ ∧
    (Set.univ : Set (Dominant n)).PairwiseDisjoint (cartanCell F hp) := by
  constructor
  · apply Set.iUnion_eq_univ_iff.mpr
    intro g
    obtain ⟨w,hw,h⟩ := cartan_exists hp g
    exact ⟨⟨w,hw⟩,(mem_cell hp _ _).mpr h⟩
  · apply Set.pairwiseDisjoint_iff.mpr
    rintro w _ v _ ⟨g,hw,hv⟩
    exact Subtype.ext (cartan_unique hp w.property v.property
      ((mem_cell hp g w).mp hw) ((mem_cell hp g v).mp hv))

end LFInfra.BruhatTits
end

section
/-!
# Whittaker support on the diagonal torus

Use the actual integral subgroup and upper unipotent matrices over a
field. Only the first negative layer of the conductor is required for
vanishing.
-/

noncomputable section
open Finset
open Matrix hiding zpow_neg zpow_neg_one

namespace LanglandsAutomorphic.GodementJacquetCS.Whittaker

variable {F : Type*} [Field F] {n : ℕ}

abbrev GroupOf (n : ℕ) (F : Type*) [Field F] := GeneralLinearGroup (Fin n) F

/-- Integral entries. -/
def integral (O : Subring F) (g : GroupOf n F) : Prop :=
  ∀ i j, g.val i j ∈ O

theorem integral_mul {O : Subring F} {g h : GroupOf n F}
    (hg : integral O g) (hh : integral O h) : integral O (g * h) :=
  fun i j => O.sum_mem (t := univ) fun k _ => O.mul_mem (hg i k) (hh k j)

/-- Both the matrix and its inverse have integral entries. -/
def compact (O : Subring F) (n : ℕ) : Subgroup (GroupOf n F) where
  carrier := {g | integral O g ∧ integral O g⁻¹}
  mul_mem' := by
    intro g h hg hh
    refine ⟨integral_mul hg.1 hh.1, ?_⟩
    rw [DivisionMonoid.mul_inv_rev]
    exact integral_mul hh.2 hg.2
  one_mem' := by
    have h : integral O (1 : GroupOf n F) := by
      intro i j
      change (1 : Matrix (Fin n) (Fin n) F) i j ∈ O
      rw [Matrix.one_apply]
      split <;> simp
    exact ⟨h, by rwa [inv_one]⟩
  inv_mem' := by
    intro g hg
    exact ⟨hg.2, by rw [inv_inv]; exact hg.1⟩

/-- The upper unipotent subgroup, by its entry conditions. -/
def unipotent (u : GroupOf n F) : Prop :=
  (∀ i, u.val i i = 1) ∧ ∀ i j, j < i → u.val i j = 0

/-- Sum along the first superdiagonal, valid even at rank one. -/
def simpleSum (u : GroupOf n F) : F :=
  ∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then u.val i j else 0

/-- Equivariance on the group. No eigenrelation is needed for support. -/
structure Spherical (O : Subring F) (ψ : F → ℂ) (W : GroupOf n F → ℂ) : Prop where
  right : ∀ g k, k ∈ compact O n → W (g * k) = W g
  left : ∀ u g, unipotent u → W (u * g) = ψ (simpleSum u) * W g

/-- Uniformizer powers place the full lattice of integral coweights inside the torus. -/
def torus {π : F} (hπ : π ≠ 0) (μ : Fin n → ℤ) : GroupOf n F where
  val := diagonal fun i => π ^ μ i
  inv := diagonal fun i => (π ^ μ i)⁻¹
  val_inv := by
    rw [diagonal_mul_diagonal]
    simp [mul_inv_cancel₀ (zpow_ne_zero _ hπ)]
  inv_val := by
    rw [diagonal_mul_diagonal]
    simp [inv_mul_cancel₀ (zpow_ne_zero _ hπ)]

theorem torus_zero {π : F} (hπ : π ≠ 0) :
    torus hπ (0 : Fin n → ℤ) = 1 := by
  apply Units.ext
  change (diagonal fun i : Fin n => π ^ (0 : Fin n → ℤ) i) = 1
  simp

theorem torus_add {π : F} (hπ : π ≠ 0) (μ ν : Fin n → ℤ) :
    torus hπ μ * torus hπ ν = torus hπ (μ + ν) := by
  apply Units.ext
  change diagonal _ * diagonal _ = diagonal _
  simp [diagonal_mul_diagonal, zpow_add₀ hπ]

/-- Elementary unipotent element of the matrix group. -/
def root {i j : Fin n} (hne : i ≠ j) (x : F) : GroupOf n F where
  val := transvection i j x
  inv := transvection i j (-x)
  val_inv := by rw [transvection_mul_transvection_same i j hne]; simp
  inv_val := by rw [transvection_mul_transvection_same i j hne]; simp

theorem root_mem {O : Subring F} {i j : Fin n} (hne : i ≠ j)
    {x : F} (hx : x ∈ O) : root hne x ∈ compact O n := by
  have aux (y : F) (hy : y ∈ O) (a b : Fin n) : transvection i j y a b ∈ O := by
    rw [transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    apply O.add_mem
    · split <;> simp
    · split <;> simp [hy]
  exact ⟨aux x hx, aux (-x) (O.neg_mem hx)⟩

theorem root_upper {i j : Fin n} (hij : i < j) (x : F) : unipotent (root hij.ne x) := by
  constructor
  · intro a
    change transvection i j x a a = _
    have h : ¬(i = a ∧ j = a) := by omega
    simp [transvection, h]
  · intro a b hba
    change transvection i j x a b = _
    have h : ¬(i = a ∧ j = b) := by omega
    simp [transvection, h, hba.ne']

theorem root_simple {i j : Fin n} (hij : i < j) (h : i.val + 1 = j.val) (x : F) :
    simpleSum (root hij.ne x) = x := by
  unfold simpleSum
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · rw [sum_eq_single_of_mem j (mem_univ j)]
    · change (if _ then transvection i j x i j else 0) = x
      simp [h, transvection, hij.ne]
    · intro b _ hb
      change (if _ then transvection i j x i b else 0) = 0
      split
      · have h' : i ≠ b := by omega
        simp [transvection, h', hb.symm]
      · rfl
  · intro a _ ha
    apply sum_eq_zero
    intro b _
    change (if _ then transvection i j x a b else 0) = 0
    split
    · have h' : a ≠ b := by omega
      simp [transvection, h', ha.symm]
    · rfl

/-- Move a simple root subgroup through a torus element. -/
theorem root_torus {π : F} (hπ : π ≠ 0) (μ : Fin n → ℤ) {i j : Fin n}
    (hne : i ≠ j) (x : F) :
    root hne x * torus hπ μ =
      torus hπ μ * root hne (x * π ^ (μ j - μ i)) := by
  apply Units.ext
  change transvection i j x * diagonal _ = diagonal _ * transvection i j _
  rw [transvection, transvection, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
  congr 1
  ext a b
  rw [mul_diagonal, diagonal_mul, Matrix.single_apply, Matrix.single_apply]
  split
  · next h =>
      obtain ⟨rfl, rfl⟩ := h
      rw [mul_left_comm (π ^ μ i) x, ← zpow_add₀ hπ, add_sub_cancel]
  · rw [mul_zero, zero_mul]

theorem zpow_mem {π : F} {O : Subring F} (hO : π ∈ O) {k : ℤ} (hk : 0 ≤ k) :
    π ^ k ∈ O := by
  rw [← Int.toNat_of_nonneg hk, zpow_natCast]
  exact O.pow_mem hO _

/-- An increasing adjacent pair makes a nontrivial root translate
invisible on the right. -/
theorem vanish_ascent {π : F} {O : Subring F} {ψ : F → ℂ}
    (hπ : π ≠ 0) (hO : π ∈ O) (detect : ∃ b ∈ O, ψ (b * π⁻¹) ≠ 1)
    {W : GroupOf n F → ℂ} (hW : Spherical O ψ W)
    {μ : Fin n → ℤ} {i j : Fin n} (hadj : i.val + 1 = j.val) (hbad : μ i < μ j) :
    W (torus hπ μ) = 0 := by
  obtain ⟨b, hb, hψ⟩ := detect
  have hij : i < j := by omega
  have hx : b * π⁻¹ * π ^ (μ j - μ i) ∈ O := by
    rw [mul_assoc, ← zpow_neg_one, ← zpow_add₀ hπ]
    exact O.mul_mem hb (zpow_mem hO (by omega))
  apply eq_zero_of_mul_eq_self_left hψ
  rw [← root_simple hij hadj (b * π⁻¹), ← hW.left _ _ (root_upper hij _),
    root_torus, hW.right _ _ (root_mem _ hx)]

/-- Spherical Whittaker support over the whole integral coweight lattice. -/
theorem support {π : F} {O : Subring F} {ψ : F → ℂ}
    (hπ : π ≠ 0) (hO : π ∈ O) (detect : ∃ b ∈ O, ψ (b * π⁻¹) ≠ 1)
    {W : GroupOf n F → ℂ} (hW : Spherical O ψ W)
    (μ : Fin n → ℤ) (hbad : ¬Antitone μ) : W (torus hπ μ) = 0 := by
  cases n with
  | zero => exact (hbad fun i => Fin.elim0 i).elim
  | succ n =>
    rw [Fin.antitone_iff_succ_le] at hbad
    obtain ⟨i, hi⟩ := not_forall.mp hbad
    exact vanish_ascent hπ hO detect hW (i := i.castSucc) (j := i.succ) rfl (lt_of_not_ge hi)

theorem support_two {π : F} {O : Subring F} {ψ : F → ℂ}
    (hπ : π ≠ 0) (hO : π ∈ O) (detect : ∃ b ∈ O, ψ (b * π⁻¹) ≠ 1)
    {W : GroupOf 2 F → ℂ} (hW : Spherical O ψ W) :
    W (torus hπ ![(0 : ℤ), 1]) = 0 :=
  vanish_ascent hπ hO detect hW (i := 0) (j := 1) rfl (by decide)

end LanglandsAutomorphic.GodementJacquetCS.Whittaker
end
end

section
/-!
# Weyl alternants and the exterior-power Pieri rule

We keep powers as a separate family `x j k`. This makes the same determinant
calculation work for negative coweights in a ring of formal power series,
where the parameters are units but the ambient ring is not a field.
-/

noncomputable section

open Finset
namespace LanglandsAutomorphic.GodementJacquetCS.CS

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Character of the exterior power of the standard representation. -/
def e (z : Fin n → R) (r : ℕ) : R :=
  ∑ S ∈ (univ : Finset (Fin n)).powersetCard r, ∏ j ∈ S, z j

theorem e_top (z : Fin n → R) : e z n = ∏ j, z j := by
  have hp : (univ : Finset (Fin n)).powersetCard n = {univ} := by
    simpa using powersetCard_self (univ : Finset (Fin n))
  simp [e, hp]

/-- The staircase is `(n-1, n-2, ..., 0)`. -/
def weylMatrix (x : Fin n → ℤ → R) (μ : Fin n → ℤ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => x j (μ i + i.rev.val)

/-- Alternant, including the sign of the decreasing staircase. -/
def alternant (x : Fin n → ℤ → R) (μ : Fin n → ℤ) : R :=
  (weylMatrix x μ).det

theorem alternant_zero_ne [IsDomain R] {z : Fin n → R} {x : Fin n → ℤ → R}
    (hpow : ∀ j (k : ℕ), x j k = z j ^ k) (hinj : Function.Injective z) :
    alternant x 0 ≠ 0 := by
  have hm : weylMatrix x 0 = (Matrix.vandermonde z).transpose.submatrix Fin.revPerm id := by
    ext i j
    simp only [weylMatrix, Matrix.of_apply, Pi.zero_apply, zero_add, hpow,
      Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.vandermonde_apply, Fin.revPerm_apply, id_eq]
  rw [alternant, hm, Matrix.det_permute, Matrix.det_transpose]
  exact mul_ne_zero ((Equiv.Perm.sign Fin.revPerm).isUnit.map (Int.castRingHom R)).ne_zero
    (Matrix.det_vandermonde_ne_zero_iff.mpr hinj)

/-- Vanishing on a wall is what deletes the invalid classical Pieri terms.
It is applied only one minuscule step from a dominant coweight. -/
theorem alternant_wall (x : Fin n → ℤ → R) {μ : Fin n → ℤ} (hμ : Antitone μ)
    (S : Finset (Fin n)) (hS : ¬Antitone (fun i => μ i + if i ∈ S then 1 else 0)) :
    alternant x (fun i => μ i + if i ∈ S then 1 else 0) = 0 := by
  cases n with
  | zero => exact (hS fun i => Fin.elim0 i).elim
  | succ n =>
    rw [Fin.antitone_iff_succ_le] at hS
    push Not at hS
    obtain ⟨i, hi⟩ := hS
    have hle := hμ (Fin.castSucc_le_succ i)
    apply Matrix.det_zero_of_row_eq (@Fin.castSucc_lt_succ _ i).ne
    funext j
    simp only [weylMatrix, Matrix.of_apply, Fin.val_rev]
    congr 1
    split_ifs at * <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega

theorem subset_rename (σ : Equiv.Perm (Fin n)) (r : ℕ) (f : Finset (Fin n) → R) :
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard r, f S) =
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard r, f (S.map σ.toEmbedding) := by
  have h := powersetCard_map σ.toEmbedding r univ
  rw [map_univ_equiv] at h
  conv_lhs => rw [h, sum_map]
  rfl

/-- For a fixed permutation in the Leibniz expansion, shifting rows
indexed by σ(S) multiplies the term by the product indexed by S. -/
theorem weyl_product {z : Fin n → R} {x : Fin n → ℤ → R}
    (hx : ∀ j k, x j (k + 1) = x j k * z j) (μ : Fin n → ℤ)
    (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    (∏ j, weylMatrix x (fun i => μ i + if i ∈ S.map σ.toEmbedding then 1 else 0) (σ j) j) =
      (∏ j, weylMatrix x μ (σ j) j) * ∏ j ∈ S, z j := by
  have h : (∏ j ∈ S, z j) = ∏ j : Fin n, if j ∈ S then z j else 1 := by
    rw [prod_ite_mem, univ_inter]
  rw [h, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  simp only [weylMatrix, Matrix.of_apply, mem_map_equiv, Equiv.symm_apply_apply]
  split_ifs
  · rw [add_right_comm, hx]
  · simp

theorem alternant_pieri {z : Fin n → R} {x : Fin n → ℤ → R}
    (hx : ∀ j k, x j (k + 1) = x j k * z j) (μ : Fin n → ℤ) (r : ℕ) :
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard r,
      alternant x (fun i => μ i + if i ∈ S then 1 else 0)) = e z r * alternant x μ := by
  simp only [alternant, Matrix.det_apply']
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [subset_rename σ, e, sum_mul]
  refine sum_congr rfl fun S _ => ?_
  rw [weyl_product hx]
  ac_rfl

end LanglandsAutomorphic.GodementJacquetCS.CS
end
end

section
/-!
# Triangularity of the minuscule recursions

For a nonnegative dominant weight remove a column of height equal to the
number of its positive entries. Among all ways of adding this column
back, placing the boxes in the first rows has strictly largest height.
This gives an induction that is independent of the eigenvalues. Negative
weights are reached by descending along the central cocharacter.
-/

open Finset

namespace LanglandsAutomorphic.GodementJacquetCS.CS

variable {n : ℕ}

/-- Height of nonnegative partitions for column induction. -/
def columnHeight (μ : Fin n → ℤ) : ℕ :=
  ∑ i, (n - i.val) * (μ i).toNat

theorem columnHeight_add {μ : Fin n → ℤ} (hμ : ∀ i, 0 ≤ μ i) (S : Finset (Fin n)) :
    columnHeight (fun i => μ i + if i ∈ S then 1 else 0) =
      columnHeight μ + ∑ i ∈ S, (n - i.val) := by
  have h (i : Fin n) :
      (n - i.val) * (μ i + if i ∈ S then 1 else 0).toNat =
        (n - i.val) * (μ i).toNat + if i ∈ S then n - i.val else 0 := by
    by_cases hi : i ∈ S
    · simp [hi, Int.toNat_add (hμ i) (show (0 : ℤ) ≤ 1 by decide), Nat.mul_add]
    · simp [hi]
  simp_rw [columnHeight, h, sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter]

/-- Strict maximality of a prefx among subsets of its size. -/
theorem column_lt_prefix {S T : Finset (Fin n)}
    (initial : ∀ i j, i ≤ j → j ∈ S → i ∈ S)
    (hs : S.Nonempty) (hsize : T.card = S.card) (hne : T ≠ S) :
    (∑ i ∈ T, (n - i.val)) < ∑ i ∈ S, (n - i.val) := by
  let a := S.max' hs
  have ha : a ∈ S := max'_mem S hs
  have ht : (T \ S).Nonempty :=
    sdiff_nonempty.mpr fun h => hne (eq_of_subset_of_card_le h hsize.ge)
  have hdiff : (∑ i ∈ T \ S, (n - i.val)) < ∑ i ∈ S \ T, (n - i.val) := by
    calc
      _ < ∑ _i ∈ T \ S, (n - a.val) := by
        apply sum_lt_sum_of_nonempty ht
        intro i hi
        have hia : ¬ i ≤ a := fun h => (mem_sdiff.mp hi).2 (initial i a h ha)
        omega
      _ = ∑ _i ∈ S \ T, (n - a.val) := by rw [sum_const, sum_const, card_sdiff_comm hsize]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        have hia : i ≤ a := le_max' S i (mem_sdiff.mp hi).1
        omega
  have h₁ : T \ (S ∩ T) = T \ S := by ext; simp
  have h₂ : S \ (S ∩ T) = S \ T := by ext; simp
  rw [← sum_sdiff (inter_subset_right (s₁ := S) (s₂ := T)),
      ← sum_sdiff (inter_subset_left (s₁ := S) (s₂ := T)), h₁, h₂]
  exact Nat.add_lt_add_right hdiff _

/-- Removing the leftmost column has strictly smaller height, as does
putting it back in any positions except the first rows. -/
theorem column_induction (P : (Fin n → ℤ) → Prop) (zero : P 0)
    (vanish : ∀ μ, ¬Antitone μ → P μ)
    (step : ∀ μ, Antitone μ → P μ → ∀ S : Finset (Fin n), S.Nonempty →
      (∀ T : Finset (Fin n), T.card = S.card → T ≠ S →
        P (fun i => μ i + if i ∈ T then 1 else 0)) →
      P (fun i => μ i + if i ∈ S then 1 else 0))
    (μ : Fin n → ℤ) (hn : ∀ i, 0 ≤ μ i) : P μ := by
  generalize hd : columnHeight μ = d
  induction d using Nat.strong_induction_on generalizing μ with
  | ind d ih =>
    by_cases hz : μ = 0
    · exact hz.symm ▸ zero
    by_cases hm : Antitone μ
    · let S := univ.filter (fun i => 0 < μ i)
      have mem (i : Fin n) : i ∈ S ↔ 0 < μ i := by simp [S]
      have hs : S.Nonempty := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
        exact ⟨i, (mem i).mpr (lt_of_le_of_ne (hn i) (Ne.symm hi))⟩
      have hp : ∀ i j, i ≤ j → j ∈ S → i ∈ S := fun i j hij hj =>
        (mem i).mpr (lt_of_lt_of_le ((mem j).mp hj) (hm hij))
      let ν : Fin n → ℤ := fun i => max (μ i - 1) 0
      have hv : Antitone ν := fun _ _ hij => max_le_max (sub_le_sub_right (hm hij) _) le_rfl
      have hvn : ∀ i, 0 ≤ ν i := fun _ => le_max_right _ _
      have e : (fun i => ν i + if i ∈ S then 1 else 0) = μ := by
        funext i
        have := hn i
        simp only [ν, mem]
        split <;> omega
      have ed := columnHeight_add hvn S
      rw [e, hd] at ed
      have hvlt : columnHeight ν < d := by
        have hpos : 0 < ∑ i ∈ S, (n - i.val) := sum_pos (fun i _ => by omega) hs
        omega
      rw [← e]
      refine step ν hv (ih _ hvlt ν hvn rfl) S hs ?_
      intro T ht hne
      have hlt : columnHeight (fun i => ν i + if i ∈ T then 1 else 0) < d := by
        rw [columnHeight_add hvn, ed]
        exact Nat.add_lt_add_left (column_lt_prefix hp hs ht hne) _
      exact ih _ hlt _ (fun i => add_nonneg (hvn i) (by split <;> decide)) rfl
    · exact vanish μ hm

/-- Induction on all integral weights, with one extra central step. -/
theorem coweight_induction (P : (Fin n → ℤ) → Prop) (zero : P 0)
    (vanish : ∀ μ, ¬Antitone μ → P μ)
    (next : ∀ μ, Antitone μ → P (fun i => μ i + 1) → P μ)
    (step : ∀ μ, Antitone μ → P μ → ∀ S : Finset (Fin n), S.Nonempty →
      (∀ T : Finset (Fin n), T.card = S.card → T ≠ S →
        P (fun i => μ i + if i ∈ T then 1 else 0)) →
      P (fun i => μ i + if i ∈ S then 1 else 0)) : ∀ μ, P μ := by
  have aux (d : ℕ) (μ : Fin n → ℤ) (hd : ∀ i, -(d : ℤ) ≤ μ i) : P μ := by
    induction d generalizing μ with
    | zero => exact column_induction P zero vanish step μ (by simpa using hd)
    | succ d ih =>
      by_cases hm : Antitone μ
      · apply next μ hm
        exact ih _ fun i => by have := hd i; omega
      · exact vanish μ hm
  intro μ
  refine aux (∑ i, (-μ i).toNat) μ ?_
  intro i
  have hh := single_le_sum (f := fun j => (-μ j).toNat) (fun _ _ => Nat.zero_le _) (mem_univ i)
  omega

/-- The determinant cocharacter shifts every row and has just one term. -/
theorem shift {f : (Fin n → ℤ) → ℂ} {e : ℕ → ℂ}
    (rf : ∀ μ, Antitone μ → ∀ r, 1 ≤ r → r ≤ n →
      (∑ S ∈ (univ : Finset (Fin n)).powersetCard r,
        f (fun i => μ i + if i ∈ S then 1 else 0)) = e r * f μ)
    (hn : n ≠ 0) {μ : Fin n → ℤ} (hm : Antitone μ) :
    f (fun i => μ i + 1) = e n * f μ := by
  have eq : (univ : Finset (Fin n)).powersetCard n = {univ} := by
    simpa using powersetCard_self (univ : Finset (Fin n))
  simpa [eq] using rf μ hm n (Nat.pos_of_ne_zero hn) le_rfl

/-- Uniqueness on the entire coweight lattice. Only the top eigenvalue
must be a unit. The prescribed value at the identity is allowed to vanish. -/
theorem unique (hn : n ≠ 0) {e : ℕ → ℂ} (he : e n ≠ 0)
    {f g : (Fin n → ℤ) → ℂ}
    (hf : ∀ μ, ¬Antitone μ → f μ = 0)
    (hg : ∀ μ, ¬Antitone μ → g μ = 0)
    (rf : ∀ μ, Antitone μ → ∀ r, 1 ≤ r → r ≤ n →
      (∑ S ∈ (univ : Finset (Fin n)).powersetCard r,
        f (fun i => μ i + if i ∈ S then 1 else 0)) = e r * f μ)
    (rg : ∀ μ, Antitone μ → ∀ r, 1 ≤ r → r ≤ n →
      (∑ S ∈ (univ : Finset (Fin n)).powersetCard r,
        g (fun i => μ i + if i ∈ S then 1 else 0)) = e r * g μ)
    (h : f 0 = g 0) : f = g := by
  apply funext
  refine coweight_induction (fun μ => f μ = g μ) h ?_ ?_ ?_
  · exact fun μ hm => (hf μ hm).trans (hg μ hm).symm
  · intro μ hm ih
    exact mul_left_cancel₀ he ((shift rf hn hm).symm.trans (ih.trans (shift rg hn hm)))
  intro μ hm ih S hs other
  let U := (univ : Finset (Fin n)).powersetCard S.card
  let F (T : Finset (Fin n)) := fun i => μ i + if i ∈ T then 1 else 0
  have hmem : S ∈ U := mem_powersetCard.mpr ⟨subset_univ S, rfl⟩
  have hpos : 1 ≤ S.card := card_pos.mpr hs
  have hle : S.card ≤ n := by simpa using card_le_univ S
  have hsum : (∑ T ∈ U, f (F T)) = ∑ T ∈ U, g (F T) := by
    exact (rf μ hm S.card hpos hle).trans
      ((congrArg (e S.card * ·) ih).trans (rg μ hm S.card hpos hle).symm)
  have herase : (∑ T ∈ U.erase S, f (F T)) = ∑ T ∈ U.erase S, g (F T) := by
    apply sum_congr rfl
    intro T ht
    obtain ⟨hne, h₁⟩ := mem_erase.mp ht
    exact other T (mem_powersetCard.mp h₁).2 hne
  rw [← sum_erase_add U (fun T => f (F T)) hmem,
      ← sum_erase_add U (fun T => g (F T)) hmem, herase] at hsum
  exact add_left_cancel hsum

end LanglandsAutomorphic.GodementJacquetCS.CS
end

section
/-!
# Modulus and minuscule spherical operators

Throughout, Q is a chosen square root of the residue cardinality q.
-/

noncomputable section
open Finset
namespace LanglandsAutomorphic.GodementJacquetCS.CS

variable {n : ℕ}

/-- Number of free residue-field entries above the pivot columns. -/
def free (S : Finset (Fin n)) : ℕ :=
  ∑ i ∈ S, ((univ.filter fun j => i < j ∧ j ∉ S).card)

/-- Radial part of a minuscule Hecke operator on the dominant chamber. -/
def hecke (Q : ℂ) (r : ℕ) (W : (Fin n → ℤ) → ℂ) (μ : Fin n → ℤ) : ℂ :=
  ∑ S ∈ (univ : Finset (Fin n)).powersetCard r,
    (Q ^ 2) ^ free S * W (fun i => μ i + if i ∈ S then 1 else 0)

/-- Integer exponent of Q in the square root of the Borel modulus. -/
def weight (μ : Fin n → ℤ) : ℤ :=
  ∑ i, ∑ j, if i < j then μ j - μ i else 0

def halfModulus (Q : ℂ) (μ : Fin n → ℤ) : ℂ := Q ^ weight μ

theorem weight_add (μ ν : Fin n → ℤ) :
    weight (fun i => μ i + ν i) = weight μ + weight ν := by
  unfold weight
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split <;> ring

/-- Ordered pair crossing from S to its complement. -/
def cross (S : Finset (Fin n)) (i j : Fin n) : ℤ :=
  if i ∈ S ∧ j ∉ S then 1 else 0

theorem cross_sum (S : Finset (Fin n)) :
    (∑ i, ∑ j, cross S i j) = ↑(S.card * (n - S.card)) := by
  have h (i : Fin n) : (∑ j, cross S i j) =
      if i ∈ S then ((n - S.card : ℕ) : ℤ) else 0 := by
    by_cases hi : i ∈ S
    · simp only [cross, hi, true_and, sum_boole, ite_true]
      have hs : univ.filter (fun j => j ∉ S) = univ \ S := by ext; simp
      rw [hs, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    · simp [cross, hi]
  simp_rw [h]
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, Nat.cast_mul]

theorem free_sum (S : Finset (Fin n)) :
    (free S : ℤ) = ∑ i, ∑ j, if i < j then cross S i j else 0 := by
  have h (i : Fin n) : (∑ j, if i < j then cross S i j else 0) =
      if i ∈ S then (((univ.filter fun j => i < j ∧ j ∉ S).card) : ℤ) else 0 := by
    by_cases hi : i ∈ S
    · simp only [cross, hi, true_and, ite_true, ← sum_boole]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : i < j <;> simp [hj]
    · simp [cross, hi]
  simp_rw [h]
  rw [sum_ite_mem, univ_inter, free, Nat.cast_sum]

theorem cross_split (S : Finset (Fin n)) :
    (∑ i, ∑ j, if i < j then cross S i j + cross S j i else 0) =
      ↑(S.card * (n - S.card)) := by
  have hf (i j : Fin n) :
      (if i < j then cross S i j + cross S j i else 0) =
      (if i < j then cross S i j else 0) + (if i < j then cross S j i else 0) := by
    split <;> simp
  simp_rw [hf, sum_add_distrib]
  rw [sum_comm (f := fun i j => if i < j then cross S j i else 0),
    ← sum_add_distrib, ← cross_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, not_lt_of_ge h.le]
  · subst j; simp [cross]
  · simp [h, not_lt_of_ge h.le]

/-- Twice the number of free entries cancels the varying part of the
Borel modulus, leaving the constant r(n-r) of the Satake normalization. -/
theorem free_weight (S : Finset (Fin n)) :
    (↑(2 * free S) : ℤ) + weight (fun i => if i ∈ S then 1 else 0) =
      ↑(S.card * (n - S.card)) := by
  rw [Nat.cast_mul, free_sum, ← cross_split, weight, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> by_cases h : i < j <;>
    simp [h, hi, hj, cross]

theorem halfModulus_zero (Q : ℂ) : halfModulus Q (0 : Fin n → ℤ) = 1 := by
  simp [halfModulus, weight]

theorem halfModulus_ne {Q : ℂ} (hQ : Q ≠ 0) (μ : Fin n → ℤ) :
    halfModulus Q μ ≠ 0 := zpow_ne_zero _ hQ

theorem halfModulus_shift {Q : ℂ} (hQ : Q ≠ 0) (μ : Fin n → ℤ) (S : Finset (Fin n)) :
    (Q ^ 2) ^ free S * halfModulus Q (fun i => μ i + if i ∈ S then 1 else 0) =
      Q ^ (S.card * (n - S.card)) * halfModulus Q μ := by
  rw [halfModulus, halfModulus, weight_add μ (fun i => if i ∈ S then 1 else 0),
    ← pow_mul, ← zpow_natCast, ← zpow_natCast Q (S.card * (n - S.card)),
    ← zpow_add₀ hQ, ← zpow_add₀ hQ, add_comm (weight μ), ← add_assoc, free_weight]

/-- Twist an unweighted Pieri solution by the square root of the modulus. -/
def twist (Q : ℂ) (f : (Fin n → ℤ) → ℂ) (μ : Fin n → ℤ) : ℂ := halfModulus Q μ * f μ

theorem hecke_twist {Q : ℂ} (hQ : Q ≠ 0) (μ : Fin n → ℤ) (r : ℕ)
    (f : (Fin n → ℤ) → ℂ) :
    hecke Q r (twist Q f) μ = Q ^ (r * (n-r)) * halfModulus Q μ *
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard r, f (fun i => μ i + if i ∈ S then 1 else 0) := by
  rw [hecke, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [twist, ← mul_assoc, halfModulus_shift hQ, (mem_powersetCard.mp hS).2]

theorem eigen_iff {Q : ℂ} (hQ : Q ≠ 0) (μ : Fin n → ℤ) (r : ℕ)
    (f : (Fin n → ℤ) → ℂ) (a : ℂ) :
    hecke Q r (twist Q f) μ = Q ^ (r * (n-r)) * a * twist Q f μ ↔
      (∑ S ∈ (univ : Finset (Fin n)).powersetCard r,
        f (fun i => μ i + if i ∈ S then 1 else 0)) = a * f μ := by
  rw [hecke_twist hQ, twist, mul_mul_mul_comm (Q ^ _) a, mul_right_inj']
  exact mul_ne_zero (pow_ne_zero _ hQ) (halfModulus_ne hQ μ)

end LanglandsAutomorphic.GodementJacquetCS.CS
end
end

section
/-!
# Evaluation on minuscule cells

A residue entry can be chosen freely in row i, column j exactly when
i < j, i belongs to S and j does not. This makes the off-diagonal block
square-zero. Conjugating through a dominant diagonal preserves integrality,
so all character phases are one.
-/

noncomputable section
open Finset
open Matrix hiding zpow_neg zpow_neg_one

namespace LanglandsAutomorphic.GodementJacquetCS.Whittaker

variable {F : Type*} [Field F] {n q : ℕ} {O : Subring F} {π : F}

abbrev Mat (n : ℕ) (F : Type*) := Matrix (Fin n) (Fin n) F

/-- The set of positions for the free residue entries. -/
def slots (S : Finset (Fin n)) : Finset (Σ _ : Fin n, Fin n) :=
  S.sigma fun i => univ.filter fun j => i < j ∧ j ∉ S

theorem slot_iff {S : Finset (Fin n)} {i j : Fin n} :
    (⟨i,j⟩ : Σ _ : Fin n, Fin n) ∈ slots S ↔ i ∈ S ∧ i < j ∧ j ∉ S := by
  simp [slots]

theorem card_slots (S : Finset (Fin n)) : (slots S).card = CS.free S :=
  card_sigma _ _

def sparse (S : Finset (Fin n)) (A : Mat n F) : Prop :=
  ∀ i j, A i j ≠ 0 → i ∈ S ∧ i < j ∧ j ∉ S

theorem sparse_mul {A B : Mat n F} {S : Finset (Fin n)}
    (ha : sparse S A) (hb : sparse S B) : A * B = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply sum_eq_zero
  intro k _
  by_cases h : A i k = 0
  · rw [h, zero_mul]
  have h' : B k j = 0 := by
    by_contra h'
    exact (ha _ _ h).2.2 (hb _ _ h').1
  rw [h', mul_zero]

def shear {S : Finset (Fin n)} {A : Mat n F} (h : sparse S A) : GroupOf n F where
  val := 1 + A
  inv := 1 - A
  val_inv := by rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, sparse_mul h h]; simp
  inv_val := by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, sparse_mul h h]; simp

theorem shear_upper {S : Finset (Fin n)} {A : Mat n F} (h : sparse S A) :
    unipotent (shear h) := by
  constructor
  · intro i
    have hi : A i i = 0 := by
      by_contra hi
      exact lt_irrefl _ (h i i hi).2.1
    change (1 + A) i i = _
    simp [hi]
  · intro i j hij
    have hi : A i j = 0 := by
      by_contra hi
      exact hij.asymm (h i j hi).2.1
    change (1 + A) i j = _
    simp [hi, hij.ne']

theorem shear_mem {S : Finset (Fin n)} {A : Mat n F} (h : sparse S A)
    (hint : ∀ i j, A i j ∈ O) : shear h ∈ compact O n := by
  have ho (i j : Fin n) : (1 : Mat n F) i j ∈ O := by rw [Matrix.one_apply]; split <;> simp
  exact ⟨fun i j => O.add_mem (ho i j) (hint i j), fun i j => O.sub_mem (ho i j) (hint i j)⟩

/-- Conjugate block, including negative weights. -/
def twist (π : F) (μ : Fin n → ℤ) (A : Mat n F) : Mat n F :=
  Matrix.of fun i j => π ^ (μ i - μ j) * A i j

theorem twist_sparse (π : F) (μ : Fin n → ℤ) {A : Mat n F} {S : Finset (Fin n)}
    (h : sparse S A) : sparse S (twist π μ A) := by
  intro i j hij
  exact h i j fun he => hij (by simp [twist, he])

theorem torus_shear (hπ : π ≠ 0) (μ : Fin n → ℤ) {A : Mat n F} {S : Finset (Fin n)}
    (h : sparse S A) :
    torus hπ μ * shear h = shear (twist_sparse π μ h) * torus hπ μ := by
  apply Units.ext
  change diagonal _ * (1 + A) = (1 + twist π μ A) * diagonal _
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul]
  congr 1
  ext i j
  rw [diagonal_mul, mul_diagonal, twist, Matrix.of_apply, mul_right_comm,
    ← zpow_add₀ hπ, sub_add_cancel]

theorem twist_integral (hO : π ∈ O) {μ : Fin n → ℤ} (hm : Antitone μ)
    {A : Mat n F} {S : Finset (Fin n)} (h : sparse S A) (hint : ∀ i j, A i j ∈ O) :
    ∀ i j, twist π μ A i j ∈ O := by
  intro i j
  by_cases he : A i j = 0
  · simp [twist, he]
  exact O.mul_mem (zpow_mem hO (sub_nonneg.mpr (hm (h i j he).2.1.le))) (hint i j)

theorem simple_integral {u : GroupOf n F} (hu : u ∈ compact O n) : simpleSum u ∈ O := by
  apply O.sum_mem
  intro i _
  apply O.sum_mem
  intro j _
  split
  · exact hu.1 i j
  · exact O.zero_mem

/-- A matrix of residue representatives on a single cell. -/
def block (lift : Fin q → F) (S : Finset (Fin n)) (v : ↥(slots S) → Fin q) : Mat n F :=
  Matrix.of fun i j =>
    if h : (⟨i,j⟩ : Σ _ : Fin n, Fin n) ∈ slots S then lift (v ⟨_,h⟩) else 0

theorem block_sparse (lift : Fin q → F) (S : Finset (Fin n)) (v : ↥(slots S) → Fin q) :
    sparse S (block lift S v) := by
  intro i j hij
  by_contra h
  exact hij (by simp [block, slot_iff, h])

theorem block_integral {lift : Fin q → F} (hl : ∀ a, lift a ∈ O)
    (S : Finset (Fin n)) (v : ↥(slots S) → Fin q) : ∀ i j, block lift S v i j ∈ O := by
  intro i j
  rw [block, Matrix.of_apply]
  split
  · apply hl
  · exact O.zero_mem

def column (S : Finset (Fin n)) : Fin n → ℤ := fun i => if i ∈ S then 1 else 0

def rep (hπ : π ≠ 0) (lift : Fin q → F) (S : Finset (Fin n)) (v : ↥(slots S) → Fin q) :
    GroupOf n F :=
  shear (block_sparse lift S v) * torus hπ (column S)

theorem on_rep {ψ : F → ℂ} {W : GroupOf n F → ℂ}
    (hπ : π ≠ 0) (hO : π ∈ O) (triv : ∀ x ∈ O, ψ x = 1)
    (hW : Spherical O ψ W) {μ : Fin n → ℤ} (hm : Antitone μ)
    {lift : Fin q → F} (hl : ∀ a, lift a ∈ O)
    (S : Finset (Fin n)) (v : ↥(slots S) → Fin q) :
    W (torus hπ μ * rep hπ lift S v) = W (torus hπ (μ + column S)) := by
  have h := block_sparse lift S v
  have hu := shear_mem (twist_sparse π μ h) (twist_integral hO hm h (block_integral hl S v))
  rw [rep, ← mul_assoc, torus_shear, mul_assoc, torus_add, hW.left _ _ (shear_upper _),
    triv _ (simple_integral hu), one_mul]

/-- Group convolution written in echelon representatives. -/
def convolution (hπ : π ≠ 0) (lift : Fin q → F) (r : ℕ)
    (W : GroupOf n F → ℂ) (g : GroupOf n F) : ℂ :=
  ∑ S ∈ (univ : Finset (Fin n)).powersetCard r, ∑ v : ↥(slots S) → Fin q,
    W (g * rep hπ lift S v)

/-- Every multiplicity in the radial formula is obtained by counting
the entries of an actual matrix. -/
theorem radial {ψ : F → ℂ} {W : GroupOf n F → ℂ}
    (hπ : π ≠ 0) (hO : π ∈ O) (triv : ∀ x ∈ O, ψ x = 1)
    (hW : Spherical O ψ W) {μ : Fin n → ℤ} (hm : Antitone μ)
    {lift : Fin q → F} (hl : ∀ a, lift a ∈ O)
    {Q : ℂ} (hQ : Q ^ 2 = q) (r : ℕ) :
    convolution hπ lift r W (torus hπ μ) = CS.hecke Q r (fun ν => W (torus hπ ν)) μ := by
  unfold convolution CS.hecke
  refine sum_congr rfl fun S _ => ?_
  simp_rw [on_rep hπ hO triv hW hm hl]
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    card_slots, nsmul_eq_mul, Nat.cast_pow, hQ]
  rfl

end LanglandsAutomorphic.GodementJacquetCS.Whittaker
end
end

section
/-!
# Integral lattices between π Oⁿ and Oⁿ

Membership is tested by applying the inverse matrix. Pivots are detected
by the last nonzero coordinate of a vector, using only ring operations
and a system of representatives modulo π.
-/

noncomputable section
open Finset
open Matrix hiding zpow_neg zpow_neg_one

namespace LanglandsAutomorphic.GodementJacquetCS.Whittaker

variable {F : Type*} [Field F] {n q : ℕ} {O : Subring F} {π : F}

/-- Local ring data for reduction modulo the maximal ideal. -/
structure Residues (O : Subring F) (π : F) (lift : Fin q → F) : Prop where
  uniformizer : π ∈ O
  nonunit : π⁻¹ ∉ O
  unit : ∀ x ∈ O, π⁻¹ * x ∉ O → x⁻¹ ∈ O
  integral : ∀ a, lift a ∈ O
  exists_rep : ∀ x ∈ O, ∃ a, π⁻¹ * (x - lift a) ∈ O
  unique : ∀ a b, π⁻¹ * (lift a - lift b) ∈ O → a = b

/-- Membership in g Oⁿ. -/
def lattice (O : Subring F) (g : GroupOf n F) (x : Fin n → F) : Prop :=
  ∀ i, (g.inv *ᵥ x) i ∈ O

theorem lattice_mul (g : GroupOf n F) (x : Fin n → F) :
    lattice O g (g.val *ᵥ x) ↔ ∀ i, x i ∈ O := by
  simp [lattice, mulVec_mulVec]

theorem lattice_sub {g : GroupOf n F} {x y : Fin n → F}
    (hx : lattice O g x) (hy : lattice O g y) : lattice O g (x - y) := by
  intro i
  rw [mulVec_sub, Pi.sub_apply]
  exact O.sub_mem (hx i) (hy i)

theorem lattice_smul {g : GroupOf n F} {x : Fin n → F}
    {a : F} (ha : a ∈ O) (hx : lattice O g x) : lattice O g (a • x) := by
  intro i
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
  exact O.mul_mem ha (hx i)

theorem lattice_column (g : GroupOf n F) (i : Fin n) :
    lattice O g (g.val.col i) := by
  rw [← mulVec_single_one, lattice_mul]
  intro k
  rw [Pi.single_apply]
  split <;> simp

theorem lattice_integral {g : GroupOf n F} (hg : integral O g)
    {x : Fin n → F} (hx : lattice O g x) : ∀ i, x i ∈ O := by
  intro i
  have h : (g.val *ᵥ g.inv *ᵥ x) i ∈ O :=
    O.sum_mem (t := univ) fun j _ => O.mul_mem (hg i j) (hx j)
  rwa [mulVec_mulVec, Units.val_inv, one_mulVec] at h

theorem lattice_inclusion {g h : GroupOf n F} :
    integral O (h⁻¹ * g) ↔ ∀ i, lattice O h (g.val.col i) :=
  ⟨fun x i j => x j i, fun x i j => x j i⟩

/-- The two containments characterizing minuscule lattice modifications. -/
structure Between (O : Subring F) (π : F) (g : GroupOf n F) : Prop where
  inside : integral O g
  contains : ∀ i j, π * g.inv i j ∈ O

theorem Between.lower {g : GroupOf n F} (hg : Between O π g)
    (hπ : π ≠ 0) {x : Fin n → F} (hx : ∀ i, π⁻¹ * x i ∈ O) :
    lattice O g x := by
  intro i
  change ∑ j, g.inv i j * x j ∈ O
  apply O.sum_mem
  intro j _
  have h := O.mul_mem (hg.contains i j) (hx j)
  rwa [mul_mul_mul_comm, mul_inv_cancel₀ hπ, one_mul] at h

theorem Between.change {g k : GroupOf n F} (hg : Between O π g)
    (hk : k ∈ compact O n) : Between O π (k * g) := by
  refine ⟨integral_mul hk.1 hg.inside, ?_⟩
  intro i j
  change π * (g.inv * k.inv) i j ∈ O
  rw [Matrix.mul_apply, Finset.mul_sum]
  apply O.sum_mem
  intro a _
  rw [← mul_assoc]
  exact O.mul_mem (hg.contains i a) (hk.2 a j)

theorem Between.basis {g k : GroupOf n F} (hg : Between O π g)
    (hk : k ∈ compact O n) : Between O π (g * k) := by
  refine ⟨integral_mul hg.inside hk.1, ?_⟩
  intro i j
  change π * (k.inv * g.inv) i j ∈ O
  rw [Matrix.mul_apply, Finset.mul_sum]
  apply O.sum_mem
  intro a _
  rw [mul_left_comm]
  exact O.mul_mem (hk.2 i a) (hg.contains a j)

theorem between_diag (hπ : π ≠ 0) (hO : π ∈ O) (S : Finset (Fin n)) :
    Between O π (torus hπ (column S)) := by
  constructor
  · intro i j
    change diagonal _ i j ∈ O
    rw [diagonal_apply]
    split
    · by_cases h : i ∈ S <;>
      simp [column, h, hO]
    · simp
  · intro i j
    change π * diagonal _ i j ∈ O
    rw [diagonal_apply]
    split
    · by_cases h : i ∈ S <;>
      simp [column, h, hO, mul_inv_cancel₀ hπ]
    · simp

/-- A pivot is the bottommost unit of a column with zero entries below. -/
def pivot (O : Subring F) (g : GroupOf n F) (j : Fin n) : Prop :=
  ∃ x, lattice O g x ∧ x j = 1 ∧ ∀ i, j < i → x i = 0

open Classical in
def omitted (O : Subring F) (g : GroupOf n F) : Finset (Fin n) :=
  univ.filter fun j => ¬pivot O g j

theorem omitted_iff {g : GroupOf n F} {i : Fin n} :
    i ∈ omitted O g ↔ ¬pivot O g i := by simp [omitted]

variable {g : GroupOf n F} {lift : Fin q → F}

/-- At a pivot we can eliminate the leading coordinate. At a nonpivot
we can reduce it to the chosen residue digit. -/
theorem reduce_one (hπ : π ≠ 0) (R : Residues O π lift) (hg : Between O π g)
    {x : Fin n → F} (hx : lattice O g x) (i : Fin n) :
    ∃ y, lattice O g y ∧ (∀ k, i < k → y k = x k) ∧
      (i ∈ omitted O g → ∃ a, y i = lift a) ∧ (i ∉ omitted O g → y i = 0) := by
  have hxi := lattice_integral hg.inside hx i
  by_cases hi : pivot O g i
  · have hp : i ∉ omitted O g := fun h => omitted_iff.mp h hi
    obtain ⟨z, hz, he, hl⟩ := hi
    refine ⟨x - x i • z, lattice_sub hx (lattice_smul hxi hz), ?_, fun h => (hp h).elim, ?_⟩
    · intro k hk
      simp [hl k hk]
    · simp [he]
  · obtain ⟨a, ha⟩ := R.exists_rep _ hxi
    have hz : lattice O g (Pi.single i (x i - lift a)) := by
      apply hg.lower hπ
      intro j
      by_cases h : j = i <;> simp [h, ha]
    refine ⟨x - Pi.single i (x i - lift a), lattice_sub hx hz, ?_, ?_, ?_⟩
    · intro k hk
      simp [hk.ne']
    · exact fun _ => ⟨a, by simp⟩
    · exact fun h => (h (omitted_iff.mpr hi)).elim

/-- Clean a pivot column from the bottom up. -/
theorem clean (hπ : π ≠ 0) (R : Residues O π lift) (hg : Between O π g)
    (j : Fin n) (hj : j ∉ omitted O g) :
    ∃ x, lattice O g x ∧ x j = 1 ∧ (∀ i, j < i → x i = 0) ∧
      ∀ i, i < j → (i ∈ omitted O g → ∃ a, x i = lift a) ∧ (i ∉ omitted O g → x i = 0) := by
  have aux (d : ℕ) (hd : d ≤ j.val) :
      ∃ x, lattice O g x ∧ x j = 1 ∧ (∀ i, j < i → x i = 0) ∧
        ∀ i : Fin n, d ≤ i.val → i < j →
        (i ∈ omitted O g → ∃ a, x i = lift a) ∧ (i ∉ omitted O g → x i = 0) := by
    induction hd using Nat.decreasingInduction with
    | self =>
      have hf : pivot O g j := not_not.mp (fun h => hj (omitted_iff.mpr h))
      obtain ⟨x, hx, he, hz⟩ := hf
      exact ⟨x, hx, he, hz, fun i hi hi' => by omega⟩
    | of_succ d hd ih =>
      obtain ⟨x, hx, he, hz, hc⟩ := ih
      let k : Fin n := ⟨d, by omega⟩
      obtain ⟨y, hy, hxy, h₁, h₂⟩ := reduce_one hπ R hg hx k
      have hkj : k < j := by exact hd
      refine ⟨y, hy, (hxy j hkj).trans he, fun i hi => (hxy i (hkj.trans hi)).trans (hz i hi), ?_⟩
      intro i hi hi'
      by_cases hik : i = k
      · subst i
        exact ⟨h₁, h₂⟩
      have hki : k < i := by have : k.val = d := rfl; omega
      rw [hxy i hki]
      exact hc i hki hi'
  obtain ⟨x, hx, he, hz, hc⟩ := aux 0 (Nat.zero_le _)
  exact ⟨x, hx, he, hz, fun i => hc i (Nat.zero_le _)⟩

/-- Left multiplication by an invertible matrix changes coordinates. -/
theorem change_coordinates (k g : GroupOf n F) (x : Fin n → F) :
    lattice O (k⁻¹ * g) x ↔ lattice O g (k.val *ᵥ x) := by
  change (∀ i, ((g.inv * k.val) *ᵥ x) i ∈ O) ↔ _
  simp only [lattice, mulVec_mulVec]

/-- A simultaneous system of normalized pivot columns. -/
theorem clean_shear (hπ : π ≠ 0) (R : Residues O π lift) (hg : Between O π g) :
    ∃ v : ↥(slots (omitted O g)) → Fin q,
      ∀ j ∉ omitted O g, lattice O g ((1 + block lift (omitted O g) v).col j) := by
  let S := omitted O g
  choose x hx he hz hc using fun j (hj : j ∉ S) => clean hπ R hg j hj
  have h (s : ↥(slots S)) :
      ∃ a, x s.val.snd (slot_iff.mp s.property).2.2 s.val.fst = lift a :=
    (hc s.val.snd (slot_iff.mp s.property).2.2 s.val.fst
      (slot_iff.mp s.property).2.1).1 (slot_iff.mp s.property).1
  choose v hv using h
  refine ⟨v, ?_⟩
  intro j hj
  have eq : (1 + block lift S v).col j = x j hj := by
    funext i
    rw [Matrix.col_apply, Matrix.add_apply, Matrix.one_apply, block, Matrix.of_apply]
    split
    · next hij =>
      subst i
      rw [dite_eq_right (fun h => (lt_irrefl j) (slot_iff.mp h).2.1), he, add_zero]
    · next hij =>
      rw [zero_add]
      split
      · next hs => exact (hv ⟨_, hs⟩).symm
      · next hs =>
        rcases lt_or_gt_of_ne hij with hlt|hgt
        · exact ((hc j hj i hlt).2 fun hi => hs (slot_iff.mpr ⟨hi, hlt, hj⟩)).symm
        · exact (hz j hj i hgt).symm
  rw [eq]
  exact hx j hj

theorem upper_fix {u : GroupOf n F} (hu : unipotent u) {j : Fin n}
    {x : Fin n → F} (hx : ∀ i, j < i → x i = 0)
    (i : Fin n) (hi : j ≤ i) : (u.val *ᵥ x) i = x i := by
  change (∑ k, u.val i k * x k) = _
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · rw [hu.1, one_mul]
  intro k _ hki
  rcases hki.lt_or_gt with h|h
  · rw [hu.2 i k h, zero_mul]
  · rw [hx k (lt_of_le_of_lt hi h), mul_zero]

theorem pivot_move {u : GroupOf n F} (hu : unipotent u) {j : Fin n}
    (hj : pivot O (u⁻¹ * g) j) : pivot O g j := by
  obtain ⟨x, hx, he, hz⟩ := hj
  exact ⟨u.val *ᵥ x, (change_coordinates u g x).mp hx,
    (upper_fix hu hz j le_rfl).trans he, fun i hi => (upper_fix hu hz i hi.le).trans (hz i hi)⟩

/-- If every named pivot is already a standard basis vector, no vector
can have a unit in the remaining coordinates. -/
theorem residual (hπ : π ≠ 0) (R : Residues O π lift) (hg : Between O π g)
    {S : Finset (Fin n)} (hs : ∀ j ∈ S, ¬pivot O g j)
    (hb : ∀ j ∉ S, lattice O g (Pi.single j 1))
    {x : Fin n → F} (hx : lattice O g x) (i : Fin n) (hi : i ∈ S) :
    π⁻¹ * x i ∈ O := by
  classical
  by_contra hbad
  let T := univ.filter fun j => j ∈ S ∧ π⁻¹ * x j ∉ O
  have ht : T.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, hi, hbad⟩⟩
  let j := T.max' ht
  have hjn : j ∈ S ∧ π⁻¹ * x j ∉ O := (mem_filter.mp (max'_mem T ht)).2
  obtain ⟨hj, hn⟩ := hjn
  let y (k : Fin n) := if j < k then x k else 0
  have hy : lattice O g y := by
    have eq : y = ∑ k, Pi.single k (y k) := by
      funext a
      rw [Finset.sum_apply, sum_eq_single_of_mem a (mem_univ a)]
      · simp
      intro b _ hba
      simp [hba.symm]
    rw [eq]
    have hsingle (k : Fin n) : lattice O g (Pi.single k (y k)) := by
      by_cases hk : k ∈ S
      · apply hg.lower hπ
        intro a
        by_cases ha : a = k
        · subst a
          rw [Pi.single_eq_same]
          unfold y
          split
          · next h =>
            by_contra hn'
            have ht' : k ∈ T := mem_filter.mpr ⟨mem_univ _, hk, hn'⟩
            exact h.not_ge (le_max' T k ht')
          · simp
        · simp [ha]
      · have hyk : y k ∈ O := by
          unfold y
          split
          · exact lattice_integral hg.inside hx k
          · exact O.zero_mem
        have heq : Pi.single k (y k) = y k • Pi.single k (1 : F) := by
          funext a
          by_cases ha : a = k <;> simp [ha]
        rw [heq]
        exact lattice_smul hyk (hb k hk)
    intro a
    rw [mulVec_sum, Finset.sum_apply]
    exact O.sum_mem fun k _ => hsingle k a
  have hne : x j ≠ 0 := fun h => hn (by simp [h])
  apply hs j hj
  refine ⟨(x j)⁻¹ • (x - y), lattice_smul (R.unit _ (lattice_integral hg.inside hx j) hn)
    (lattice_sub hx hy), ?_, ?_⟩
  · simp [y, inv_mul_cancel₀ hne]
  · intro a ha
    simp [y, ha]

/-- Once reduced, a lattice with these pivots is the diagonal lattice. -/
theorem diagonal_basis (hπ : π ≠ 0) (R : Residues O π lift) (hg : Between O π g)
    {S : Finset (Fin n)} (hs : ∀ j ∈ S, ¬pivot O g j)
    (hb : ∀ j ∉ S, lattice O g (Pi.single j 1)) :
    (torus hπ (column S))⁻¹ * g ∈ compact O n := by
  constructor
  · rw [lattice_inclusion]
    intro j i
    change (diagonal _ *ᵥ g.val.col j) i ∈ O
    rw [mulVec_diagonal]
    by_cases hi : i ∈ S
    · simpa [column, hi] using residual hπ R hg hs hb (lattice_column g j) i hi
    · simpa [column, hi] using hg.inside i j
  · rw [DivisionMonoid.mul_inv_rev, inv_inv, lattice_inclusion]
    intro j
    rw [← mulVec_single_one]
    change lattice O g (diagonal _ *ᵥ Pi.single j 1)
    rw [diagonal_mulVec_single, mul_one]
    by_cases hj : j ∈ S
    · apply hg.lower hπ
      intro i
      by_cases h : i = j <;> simp [h, column, hj, inv_mul_cancel₀ hπ]
    · simpa [column, hj] using hb j hj

/-- Existence of a unique-shape echelon form modulo right K. -/
theorem exists_rep (hπ : π ≠ 0) (R : Residues O π lift) (hg : Between O π g) :
    ∃ v : ↥(slots (omitted O g)) → Fin q,
      (rep hπ lift (omitted O g) v)⁻¹ * g ∈ compact O n := by
  obtain ⟨v, hv⟩ := clean_shear hπ R hg
  let k := shear (block_sparse lift (omitted O g) v)
  have hk : k ∈ compact O n := shear_mem _ (block_integral R.integral _ _)
  refine ⟨v, ?_⟩
  rw [rep, DivisionMonoid.mul_inv_rev, mul_assoc]
  refine diagonal_basis hπ R (hg.change ((compact O n).inv_mem hk)) ?_ ?_
  · intro j hj hp
    exact omitted_iff.mp hj (pivot_move (shear_upper _) hp)
  · intro j hj
    rw [change_coordinates, mulVec_single_one]
    exact hv j hj

end LanglandsAutomorphic.GodementJacquetCS.Whittaker
end
end

section
/-!
# The minuscule double coset

Prove injectivity of the echelon representatives, read off the number
of omitted pivots from the determinant and conjugate between two choices
of the diagonal by an integral permutation matrix.
-/

noncomputable section
open Finset
open Matrix hiding zpow_neg zpow_neg_one

namespace LanglandsAutomorphic.GodementJacquetCS.Whittaker

variable {F : Type*} [Field F] {n q : ℕ} {O : Subring F} {π : F}

variable {lift : Fin q → F} {S T : Finset (Fin n)}

/-- Entries of a change of echelon basis. -/
theorem ratio_entry (hπ : π ≠ 0) (v : ↥(slots S) → Fin q) (w : ↥(slots T) → Fin q)
    (i j : Fin n) :
    ((rep hπ lift S v)⁻¹ * rep hπ lift T w).val i j =
    (π ^ column S i)⁻¹ * (((1 - block lift S v) * (1 + block lift T w)) i j * π ^ column T j) := by
  change ((diagonal (fun a => (π ^ column S a)⁻¹) * (1 - block lift S v)) * ((1 + block lift T w) * diagonal (fun a => π ^ column T a))) i j = _
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (1 - block lift S v), diagonal_mul, mul_diagonal]

theorem sparse_diag {A B : Mat n F} (ha : sparse S A) (hb : sparse T B) (i : Fin n) :
    ((1 - A) * (1 + B)) i i = 1 := by
  have h₁ : A i i = 0 := by by_contra h; exact lt_irrefl _ (ha i i h).2.1
  have h₂ : B i i = 0 := by by_contra h; exact lt_irrefl _ (hb i i h).2.1
  rw [Matrix.mul_apply, sum_eq_single_of_mem i (mem_univ i)]
  · simp [h₁, h₂]
  intro j _ hji
  rcases lt_or_gt_of_ne hji with h|h
  · have he : A i j = 0 := by by_contra h'; exact h.asymm (ha i j h').2.1
    simp [he, hji.symm]
  · have he : B j i = 0 := by by_contra h'; exact h.asymm (hb j i h').2.1
    simp [he, hji]

theorem ratio_subset (hπ : π ≠ 0) (R : Residues O π lift)
    {v : ↥(slots S) → Fin q} {w : ↥(slots T) → Fin q}
    (h : integral O ((rep hπ lift S v)⁻¹ * rep hπ lift T w)) : S ⊆ T := by
  intro i hi
  by_contra ht
  have he := h i i
  rw [ratio_entry, sparse_diag (block_sparse _ _ _) (block_sparse _ _ _)] at he
  exact R.nonunit (by simpa [column, hi, ht] using he)

theorem ratio_digits (hπ : π ≠ 0) (R : Residues O π lift)
    {v w : ↥(slots S) → Fin q}
    (h : integral O ((rep hπ lift S v)⁻¹ * rep hπ lift S w)) : w = v := by
  funext s
  obtain ⟨⟨i,j⟩, hs⟩ := s
  obtain ⟨hi, hij, hj⟩ := slot_iff.mp hs
  have he := h i j
  rw [ratio_entry, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
      sparse_mul (block_sparse _ _ _) (block_sparse _ _ _), add_zero] at he
  apply R.unique
  simpa [column, hi, hj, hij.ne, block, hs] using he

/-- Distinct choices give distinct right cosets. -/
theorem rep_injective (hπ : π ≠ 0) (R : Residues O π lift)
    {v : ↥(slots S) → Fin q} {w : ↥(slots T) → Fin q}
    (h : (rep hπ lift S v)⁻¹ * rep hπ lift T w ∈ compact O n) :
    (⟨S,v⟩ : Σ U : Finset (Fin n), ↥(slots U) → Fin q) = ⟨T,w⟩ := by
  have he : S = T := by
    apply Subset.antisymm (ratio_subset hπ R h.1)
    apply ratio_subset hπ R (v := w) (w := v)
    have hi := (compact O n).inv_mem h
    rw [DivisionMonoid.mul_inv_rev, inv_inv] at hi
    exact hi.1
  subst T
  rw [ratio_digits hπ R h.1]

theorem det_integral {g : GroupOf n F} (h : integral O g) : g.val.det ∈ O := by
  rw [det_apply']
  apply O.sum_mem
  intro σ _
  apply O.mul_mem
  · simp
  exact O.prod_mem fun i _ => h _ _

theorem det_column (hπ : π ≠ 0) (S : Finset (Fin n)) :
    (torus hπ (column S)).val.det = π ^ S.card := by
  change (diagonal _).det = _
  rw [Matrix.det_diagonal]
  simp only [column, apply_ite (fun k : ℤ => π ^ k), zpow_zero, zpow_one]
  rw [prod_ite_mem, univ_inter, prod_const]

theorem det_column_inv (hπ : π ≠ 0) (S : Finset (Fin n)) :
    ((torus hπ (column S))⁻¹).val.det = (π ^ S.card)⁻¹ := by
  change (diagonal _).det = _
  rw [Matrix.det_diagonal, prod_inv_distrib]
  exact congrArg Inv.inv (by simpa only [torus, det_diagonal] using det_column hπ S)

theorem ratio_le (hπ : π ≠ 0) (R : Residues O π lift) {k : GroupOf n F}
    (hk : k ∈ compact O n)
    (h : (torus hπ (column S))⁻¹ * k * torus hπ (column T) ∈ compact O n) :
    S.card ≤ T.card := by
  have a := O.mul_mem (det_integral h.1) (det_integral hk.2)
  rw [Units.val_mul, det_mul, Units.val_mul, det_mul, det_column, det_column_inv,
    mul_right_comm _ (π ^ T.card), mul_assoc _ k.val.det, ← det_mul, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, det_one, mul_one] at a
  by_contra hbad
  have hs : S.card = T.card + (S.card - T.card - 1) + 1 := by omega
  let d := S.card - T.card - 1
  have he : S.card = T.card + d + 1 := hs
  have hb := O.mul_mem a (O.pow_mem R.uniformizer d)
  rw [mul_assoc, ← pow_add, he, pow_succ, DivisionMonoid.mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hπ), mul_one] at hb
  exact R.nonunit hb

theorem ratio_card (hπ : π ≠ 0) (R : Residues O π lift) {k : GroupOf n F}
    (hk : k ∈ compact O n)
    (h : (torus hπ (column S))⁻¹ * k * torus hπ (column T) ∈ compact O n) :
    S.card = T.card := by
  apply le_antisymm (ratio_le hπ R hk h)
  apply ratio_le hπ R ((compact O n).inv_mem hk)
  have hi := (compact O n).inv_mem h
  rw [DivisionMonoid.mul_inv_rev, DivisionMonoid.mul_inv_rev, inv_inv, ← mul_assoc] at hi
  exact hi

theorem perm_exists (h : S.card = T.card) : ∃ σ : Equiv.Perm (Fin n),
    ∀ i, i ∈ S ↔ σ i ∈ T := by
  have he : Fintype.card {i // i ∈ S} = Fintype.card {i // i ∈ T} := by
    simpa only [Fintype.card_coe] using h
  let a := Fintype.equivOfCardEq he
  let b : {i // i ∉ S} ≃ {i // i ∉ T} := Fintype.equivOfCardEq
    (by rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, he])
  let σ := (Equiv.sumCompl (· ∈ S)).symm.trans
    ((Equiv.sumCongr a b).trans (Equiv.sumCompl (· ∈ T)))
  refine ⟨σ, ?_⟩
  intro i
  by_cases hi : i ∈ S
  · have heq : σ i = (a ⟨i,hi⟩).val := by simp [σ, Equiv.sumCompl, hi]
    rw [heq]
    exact iff_of_true hi (a ⟨i,hi⟩).property
  · have heq : σ i = (b ⟨i,hi⟩).val := by simp [σ, Equiv.sumCompl, hi]
    rw [heq]
    exact iff_of_false hi (b ⟨i,hi⟩).property

def perm (F : Type*) [Field F] (σ : Equiv.Perm (Fin n)) : GroupOf n F where
  val := σ.permMatrix F
  inv := σ⁻¹.permMatrix F
  val_inv := by rw [← permMatrix_mul, inv_mul_cancel, permMatrix_one]
  inv_val := by rw [← permMatrix_mul, mul_inv_cancel, permMatrix_one]

theorem perm_apply (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    σ.permMatrix F i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix]

theorem perm_mem (σ : Equiv.Perm (Fin n)) : perm F σ ∈ compact O n := by
  have aux (τ : Equiv.Perm (Fin n)) (i j : Fin n) : τ.permMatrix F i j ∈ O := by
    rw [perm_apply]
    split <;> simp
  exact ⟨aux σ, aux σ⁻¹⟩

theorem perm_conj (hπ : π ≠ 0) {σ : Equiv.Perm (Fin n)}
    (hs : ∀ i, i ∈ S ↔ σ i ∈ T) :
    torus hπ (column S) = perm F σ * torus hπ (column T) * (perm F σ)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  apply Units.ext
  change diagonal _ * σ.permMatrix F = σ.permMatrix F * diagonal _
  ext i j
  rw [diagonal_mul, mul_diagonal, perm_apply]
  split
  · next h => subst j; simp [column, hs]
  · simp

/-- The actual double coset of a fixed diagonal element. -/
def doubleCoset (O : Subring F) (t : GroupOf n F) : Set (GroupOf n F) :=
  {g | ∃ a ∈ compact O n, ∃ b ∈ compact O n, g = a * t * b}

theorem rep_mem (hπ : π ≠ 0) (R : Residues O π lift) (h : S.card = T.card)
    (v : ↥(slots S) → Fin q) :
    rep hπ lift S v ∈ doubleCoset O (torus hπ (column T)) := by
  obtain ⟨σ, hσ⟩ := perm_exists h
  have hk := shear_mem (block_sparse lift S v) (block_integral R.integral S v)
  refine ⟨_, (compact O n).mul_mem hk (perm_mem σ), _, (compact O n).inv_mem (perm_mem σ), ?_⟩
  rw [rep, perm_conj hπ hσ, mul_assoc, mul_assoc, mul_assoc]

/-- Exhaustion of the double coset by the echelon representatives. -/
theorem rep_cover (hπ : π ≠ 0) (R : Residues O π lift)
    {g : GroupOf n F} (hg : g ∈ doubleCoset O (torus hπ (column T))) :
    ∃ S : Finset (Fin n), S.card = T.card ∧ ∃ v : ↥(slots S) → Fin q,
      (rep hπ lift S v)⁻¹ * g ∈ compact O n := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hg
  have h := ((between_diag hπ R.uniformizer T).change ha).basis hb
  obtain ⟨v, hv⟩ := exists_rep hπ R h
  refine ⟨_, ?_, v, hv⟩
  have hk := shear_mem (block_sparse lift _ v) (block_integral R.integral _ v)
  apply ratio_card hπ R ((compact O n).mul_mem ((compact O n).inv_mem hk) ha)
  have hc := (compact O n).mul_mem hv ((compact O n).inv_mem hb)
  rw [mul_assoc, mul_inv_cancel_right, rep, DivisionMonoid.mul_inv_rev] at hc
  simpa only [mul_assoc] using hc

/-- Exactly one indexed representative per right coset. -/
theorem rep_unique (hπ : π ≠ 0) (R : Residues O π lift)
    {g : GroupOf n F} (hg : g ∈ doubleCoset O (torus hπ (column T))) :
    ∃! p : Σ S : Finset (Fin n), ↥(slots S) → Fin q, p.1.card = T.card ∧
      (rep hπ lift p.1 p.2)⁻¹ * g ∈ compact O n := by
  obtain ⟨S, hS, v, hv⟩ := rep_cover hπ R hg
  refine ⟨⟨S, v⟩, ⟨hS, hv⟩, ?_⟩
  rintro ⟨U, w⟩ ⟨_, hw⟩
  apply rep_injective hπ R
  have h := (compact O n).mul_mem hw ((compact O n).inv_mem hv)
  simpa only [DivisionMonoid.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using h

/-- First r entries equal one, giving the standard minuscule coweight. -/
def front (n r : ℕ) : Finset (Fin n) := univ.filter fun i => i.val < r

theorem card_front {r : ℕ} (hr : r ≤ n) : (front n r).card = r := by
  rcases hr.eq_or_lt with h|h
  · subst r
    simp [front]
  · have he : front n r = Iio (⟨r,h⟩ : Fin n) := by
      ext i
      simp [front, Fin.lt_def]
    rw [he, Fin.card_Iio]

end LanglandsAutomorphic.GodementJacquetCS.Whittaker
end
end

section
/-!
# Convolution on actual GLₙ(F) / GLₙ(O) cosets

The operator below uses the quotient itself, with no distinguished
system of representatives. Its support is finite by the echelon
bijection. For right invariant functions it agrees with summation over
the matrices parametrized by residue digits.
-/

noncomputable section
open Finset
open Matrix hiding zpow_neg zpow_neg_one

namespace LanglandsAutomorphic.GodementJacquetCS.Whittaker

variable {F : Type*} [Field F] {n q : ℕ} {O : Subring F} {π : F}

variable {lift : Fin q → F} {r : ℕ}

abbrev Indices (n q r : ℕ) :=
  Σ S : ↥((univ : Finset (Fin n)).powersetCard r), ↥(slots S.val) → Fin q

abbrev Fiber (O : Subring F) (t : GroupOf n F) :=
  {a : GroupOf n F ⧸ compact O n // ∃ g ∈ doubleCoset O t, QuotientGroup.mk g = a}

def toFiber (hπ : π ≠ 0) (R : Residues O π lift) (hr : r ≤ n)
    (p : Indices n q r) : Fiber O (torus hπ (column (front n r))) :=
  ⟨QuotientGroup.mk (rep hπ lift p.1.val p.2), _, rep_mem hπ R
    ((mem_powersetCard.mp p.1.property).2.trans (card_front hr).symm) _, rfl⟩

theorem toFiber_bijective (hπ : π ≠ 0) (R : Residues O π lift) (hr : r ≤ n) :
    Function.Bijective (toFiber hπ R hr) := by
  constructor
  · rintro ⟨⟨S,hs⟩,v⟩ ⟨⟨T,ht⟩,w⟩ he
    have h : (QuotientGroup.mk (rep hπ lift S v) : GroupOf n F ⧸ compact O n) =
        QuotientGroup.mk (rep hπ lift T w) := congrArg Subtype.val he
    have heq := rep_injective hπ R (QuotientGroup.eq.mp h)
    cases heq
    rfl
  · rintro ⟨a, g, hg, rfl⟩
    obtain ⟨S, hs, v, hv⟩ := rep_cover hπ R hg
    have hm : S ∈ (univ : Finset (Fin n)).powersetCard r :=
      mem_powersetCard.mpr ⟨subset_univ _, hs.trans (card_front hr)⟩
    refine ⟨⟨⟨S, hm⟩, v⟩, Subtype.ext ?_⟩
    exact QuotientGroup.eq.mpr hv

/-- Counting measure on right cosets corresponds to vol(K)=1. -/
def operator (O : Subring F) (t : GroupOf n F)
    (W : GroupOf n F → ℂ) (g : GroupOf n F) : ℂ :=
  ∑ᶠ x : Fiber O t, W (g * x.val.out)

theorem operator_eq (hπ : π ≠ 0) (R : Residues O π lift) (hr : r ≤ n)
    {ψ : F → ℂ} {W : GroupOf n F → ℂ} (hW : Spherical O ψ W) (g : GroupOf n F) :
    operator O (torus hπ (column (front n r))) W g = convolution hπ lift r W g := by
  let E := Equiv.ofBijective _ (toFiber_bijective hπ R hr)
  let inst := Fintype.ofEquiv _ E
  rw [operator, finsum_eq_sum_of_fintype]
  trans ∑ p : Indices n q r, W (g * rep hπ lift p.1.val p.2)
  · symm
    apply Fintype.sum_equiv E
    intro p
    let k := (rep hπ lift p.1.val p.2)⁻¹ * (E p).val.out
    have hk : k ∈ compact O n := QuotientGroup.eq.mp (QuotientGroup.out_eq' (E p).val).symm
    have h := hW.right (g * rep hπ lift p.1.val p.2) k hk
    simpa only [k, mul_assoc, mul_inv_cancel_left] using h.symm
  · rw [Fintype.sum_sigma, convolution]
    exact sum_coe_sort _ (fun S => ∑ v : ↥(slots S) → Fin q, W (g * rep hπ lift S v))

/-- Radial part of the genuine spherical Hecke action. -/
theorem radial_operator (hπ : π ≠ 0) (R : Residues O π lift) (hr : r ≤ n)
    {ψ : F → ℂ} (triv : ∀ x ∈ O, ψ x = 1) {W : GroupOf n F → ℂ} (hW : Spherical O ψ W)
    {Q : ℂ} (hQ : Q ^ 2 = q) {μ : Fin n → ℤ} (hm : Antitone μ) :
    operator O (torus hπ (column (front n r))) W (torus hπ μ) =
    CS.hecke Q r (fun ν => W (torus hπ ν)) μ := by
  rw [operator_eq hπ R hr hW, radial hπ R.uniformizer triv hW hm R.integral hQ]

end LanglandsAutomorphic.GodementJacquetCS.Whittaker
end
end

section
/-!
# Stability of the spherical Whittaker space under Hecke convolution

Left K translates permute the finite quotient of a double coset by K.
The change of representative on the right disappears by K-invariance.
-/

noncomputable section
open Finset
open Matrix hiding zpow_neg zpow_neg_one

namespace LanglandsAutomorphic.GodementJacquetCS.Whittaker

variable {F : Type*} [Field F] {n q : ℕ} {O : Subring F} {π : F}

variable {ψ : F → ℂ} {W : GroupOf n F → ℂ}

theorem scalar_spherical (hW : Spherical O ψ W) (c : ℂ) :
    Spherical O ψ (fun g => c * W g) := by
  constructor
  · intro g k hk
    rw [hW.right _ _ hk]
  · intro u g hu
    rw [hW.left _ _ hu, mul_left_comm]

def permuteFiber {k : GroupOf n F} (hk : k ∈ compact O n) (t : GroupOf n F)
    (x : Fiber O t) : Fiber O t :=
  ⟨k • x.val, by
    obtain ⟨g, ⟨a,ha,b,hb,he⟩, h⟩ := x.property
    refine ⟨k * g, ⟨k * a, (compact O n).mul_mem hk ha, b, hb, ?_⟩, ?_⟩
    · rw [he, mul_assoc, mul_assoc, mul_assoc]
    · rw [← h]
      rfl⟩

theorem coset_value (hW : Spherical O ψ W) (g : GroupOf n F)
    {a b : GroupOf n F} (he : (QuotientGroup.mk a : GroupOf n F ⧸ compact O n) =
      QuotientGroup.mk b) : W (g * a) = W (g * b) := by
  have h := hW.right (g * a) _ (QuotientGroup.eq.mp he)
  simpa only [mul_assoc, mul_inv_cancel_left] using h.symm

theorem operator_spherical (hW : Spherical O ψ W) {t : GroupOf n F}
    (hf : Fintype (Fiber O t)) : Spherical O ψ (operator O t W) := by
  constructor
  · intro g k hk
    rw [operator, operator, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    have hi : Function.Injective (permuteFiber hk t) := by
      intro a b he
      exact Subtype.ext (MulAction.injective k (congrArg Subtype.val he))
    apply Fintype.sum_bijective _ (Finite.injective_iff_bijective.mp hi)
    intro x
    rw [mul_assoc]
    apply coset_value hW
    rw [QuotientGroup.out_eq']
    change k • (QuotientGroup.mk x.val.out : GroupOf n F ⧸ compact O n) = k • x.val
    rw [QuotientGroup.out_eq']
  · intro u g hu
    rw [operator, operator, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
    apply sum_congr rfl
    intro x _
    rw [mul_assoc, hW.left _ _ hu]

end LanglandsAutomorphic.GodementJacquetCS.Whittaker
end
end

section
/-!
# Iwasawa decomposition by lattice elimination

The scalar assumption expresses discreteness of the valuation. In the
intersection of a lattice with a coordinate flag, choose an element
of least valuation on the last coordinate. These elements form a basis
over the ring of integers by descending column elimination.
-/

noncomputable section
open Finset
open Matrix hiding zpow_neg zpow_neg_one

namespace LanglandsAutomorphic.GodementJacquetCS.Whittaker

variable {F : Type*} [Field F] {n q : ℕ} {O : Subring F} {π : F}

/-- Every nonzero scalar is a unit times a uniformizer power. -/
def discrete (O : Subring F) (π : F) : Prop :=
  ∀ x : F, x ≠ 0 → ∃ (k : ℤ) (a : F), x = a * π ^ k ∧ a ∈ O ∧ a⁻¹ ∈ O

theorem clear_denominators {ι : Type*} [Finite ι] (hπ : π ≠ 0) (hO : π ∈ O)
    (hd : discrete O π) (f : ι → F) : ∃ d : ℤ, ∀ i, π ^ d * f i ∈ O := by
  have aux (i : ι) : ∃ k : ℤ, π ^ k * f i ∈ O := by
    by_cases hi : f i = 0
    · exact ⟨0, by simp [hi]⟩
    obtain ⟨k,a,he,ha,_⟩ := hd _ hi
    exact ⟨-k, by rw [he, mul_left_comm, ← zpow_add₀ hπ, neg_add_cancel, zpow_zero, mul_one]; exact ha⟩
  choose k hk using aux
  obtain ⟨d, hd⟩ := Finite.bddAbove_range k
  refine ⟨d, fun i => ?_⟩
  have he := O.mul_mem (zpow_mem hO (sub_nonneg.mpr (hd (Set.mem_range_self i)))) (hk i)
  rwa [← mul_assoc, ← zpow_add₀ hπ, sub_add_cancel] at he

theorem nonnegative_power (hπ : π ≠ 0) (hO : π ∈ O) (hn : π⁻¹ ∉ O)
    {k : ℤ} (h : π ^ k ∈ O) : 0 ≤ k := by
  by_contra hneg
  have hc := O.mul_mem (zpow_mem hO (show 0 ≤ -1 - k by omega)) h
  rw [← zpow_add₀ hπ, sub_add_cancel, zpow_neg_one] at hc
  exact hn hc

def flag (O : Subring F) (g : GroupOf n F) (j : Fin n) (x : Fin n → F) : Prop :=
  lattice O g x ∧ ∀ i, j < i → x i = 0

theorem least_column (hπ : π ≠ 0) (hO : π ∈ O) (hn : π⁻¹ ∉ O)
    (hd : discrete O π) (g : GroupOf n F) (j : Fin n) :
    ∃ (m : ℤ) (x : Fin n → F), flag O g j x ∧ x j = π ^ m ∧
      ∀ y, flag O g j y → (π ^ m)⁻¹ * y j ∈ O := by
  let P (k : ℤ) := ∃ x, flag O g j x ∧ x j = π ^ k
  have hne : ∃ k, P k := by
    obtain ⟨d, h⟩ := clear_denominators hπ hO hd (fun i => g.inv i j)
    refine ⟨d, Pi.single j (π ^ d), ⟨?_, ?_⟩, by simp⟩
    · intro i
      change (∑ k, g.inv i k * (Pi.single j (π ^ d) : Fin n → F) k) ∈ O
      rw [sum_eq_single_of_mem j (mem_univ j)]
      · rw [Pi.single_eq_same, mul_comm]
        exact h i
      · intro k _ hk
        simp [hk]
    · intro i hi
      simp [hi.ne']
  have hb : ∃ b, ∀ k, P k → b ≤ k := by
    obtain ⟨d,h⟩ := clear_denominators hπ hO hd (fun i => g.val j i)
    refine ⟨-d, ?_⟩
    rintro k ⟨x, hx, he⟩
    have H : π ^ d * (g.val *ᵥ g.inv *ᵥ x) j ∈ O := by
      change π ^ d * (∑ i, g.val j i * (g.inv *ᵥ x) i) ∈ O
      rw [Finset.mul_sum]
      exact O.sum_mem fun i _ => by rw [← mul_assoc]; exact O.mul_mem (h i) (hx.1 i)
    rw [mulVec_mulVec, Units.val_inv, one_mulVec, he, ← zpow_add₀ hπ] at H
    have := nonnegative_power hπ hO hn H
    omega
  obtain ⟨m, ⟨x,hx,he⟩, hm⟩ := Int.exists_least_of_bdd hb hne
  refine ⟨m,x,hx,he,?_⟩
  intro y hy
  by_cases hz : y j = 0
  · simp [hz]
  obtain ⟨k,a,ha,hi,hu⟩ := hd _ hz
  have hane : a ≠ 0 := by intro h; exact hz (by simp [ha, h])
  have hmk : m ≤ k := by
    refine hm k ⟨a⁻¹ • y, ⟨lattice_smul hu hy.1, ?_⟩, ?_⟩
    · intro i hij
      simp [hy.2 i hij]
    · simp [ha, inv_mul_cancel_left₀ hane]
  rw [ha, mul_left_comm, ← zpow_neg, ← zpow_add₀ hπ]
  exact O.mul_mem hi (zpow_mem hO (by omega))

/-- A triangular collection of minimal columns spans integrally. -/
theorem span_columns (hπ : π ≠ 0) (g : GroupOf n F)
    (m : Fin n → ℤ) (A : Mat n F)
    (hA : ∀ j, flag O g j (A.col j)) (he : ∀ j, A j j = π ^ m j)
    (hmin : ∀ j y, flag O g j y → (π ^ m j)⁻¹ * y j ∈ O)
    (y : Fin n → F) (hy : lattice O g y) :
    ∃ x : Fin n → F, (∀ i, x i ∈ O) ∧ A *ᵥ x = y := by
  have aux (d : ℕ) (hd : d ≤ n) (v : Fin n → F) (hv : lattice O g v)
      (hvan : ∀ i : Fin n, d ≤ i.val → v i = 0) :
      ∃ x : Fin n → F, (∀ i, x i ∈ O) ∧ A *ᵥ x = v := by
    induction d generalizing v with
    | zero =>
      refine ⟨0, by simp, ?_⟩
      rw [mulVec_zero]
      exact funext fun i => (hvan i (Nat.zero_le _)).symm
    | succ d ih =>
      let j : Fin n := ⟨d, hd⟩
      let a := (π ^ m j)⁻¹ * v j
      have ha : a ∈ O := hmin j v ⟨hv, fun i hi => hvan i hi⟩
      have hz : ∀ i : Fin n, d ≤ i.val → (v - a • A.col j) i = 0 := by
        intro i hi
        rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, col_apply]
        by_cases h : i = j
        · subst i
          rw [he, show a = (π ^ m j)⁻¹ * v j from rfl, mul_right_comm, inv_mul_cancel₀ (zpow_ne_zero _ hπ),
            one_mul, sub_self]
        · have hij : j < i := by have : j.val = d := rfl; omega
          rw [hvan i hij, show A i j = 0 from (hA j).2 i hij, mul_zero, sub_self]
      obtain ⟨x,hx,heq⟩ := ih (by omega) (v - a • A.col j)
        (lattice_sub hv (lattice_smul ha (hA j).1)) hz
      refine ⟨x + a • Pi.single j 1, ?_, ?_⟩
      · intro i
        apply O.add_mem (hx i)
        by_cases h : i = j <;> simp [h, ha]
      · rw [mulVec_add, mulVec_smul, mulVec_single_one, heq, sub_add_cancel]
  exact aux n le_rfl y hy fun i hi => by omega

/-- Iwasawa decomposition in all ranks. -/
theorem iwasawa (hπ : π ≠ 0) (hO : π ∈ O) (hn : π⁻¹ ∉ O)
    (hd : discrete O π) (g : GroupOf n F) :
    ∃ u : GroupOf n F, unipotent u ∧ ∃ m : Fin n → ℤ, ∃ k ∈ compact O n,
      g = u * torus hπ m * k := by
  choose m x hx he hmin using least_column hπ hO hn hd g
  let A : Mat n F := Matrix.of fun i j => x j i
  have hspan := span_columns hπ g m A hx he hmin
  choose b hb hAb using fun j => hspan (g.val.col j) (lattice_column g j)
  let B : Mat n F := Matrix.of fun i j => b j i
  have hAB : A * B = g.val := Matrix.ext fun i j => congrFun (hAb j) i
  have hinv : (g.inv * A) * B = 1 := by
    rw [Matrix.mul_assoc, hAB, Units.inv_val]
  let k : GroupOf n F := ⟨B, g.inv * A, mul_eq_one_comm.mp hinv, hinv⟩
  have hk : k ∈ compact O n := ⟨fun i j => hb j i, fun i j => (hx j).1 i⟩
  have hgk : (g * k⁻¹).val = A := by
    change g.val * (g.inv * A) = A
    rw [← Matrix.mul_assoc, Units.val_inv, Matrix.one_mul]
  let u := g * k⁻¹ * (torus hπ m)⁻¹
  refine ⟨u, ?_, m, k, hk, ?_⟩
  · have huv (i j : Fin n) : u.val i j = A i j * (π ^ m j)⁻¹ := by
      change ((g * k⁻¹).val * diagonal (fun a => (π ^ m a)⁻¹)) i j = _
      rw [hgk, mul_diagonal]
    constructor
    · intro i
      rw [huv, show A i i = π ^ m i from he i, mul_inv_cancel₀ (zpow_ne_zero _ hπ)]
    · intro i j h
      rw [huv, show A i j = 0 from (hx j).2 i h, zero_mul]
  · simp [u]

end LanglandsAutomorphic.GodementJacquetCS.Whittaker
end
end

section
/-!
# From the dominant chamber to the whole group

Diagonal entries of a triangular integral change of basis determine
the coweight. For a dominant coweight the ambiguity in the unipotent
factor has integral superdiagonal. Thus the character-weighted value
is independent of every choice in Iwasawa decomposition.
-/

noncomputable section
open Finset
open Matrix hiding zpow_neg zpow_neg_one

namespace LanglandsAutomorphic.GodementJacquetCS.Whittaker

variable {F : Type*} [Field F] {n q : ℕ} {O : Subring F} {π : F}

variable {u v : GroupOf n F}

theorem upper_product (hu : unipotent u) (hv : unipotent v)
    (i j : Fin n) (h : j ≤ i) :
    (u * v).val i j = v.val i j := by
  rw [Units.val_mul, Matrix.mul_apply, sum_eq_single_of_mem i (mem_univ i)]
  · rw [hu.1, one_mul]
  intro k _ hki
  rcases hki.lt_or_gt with h'|h'
  · rw [hu.2 _ _ h', zero_mul]
  · rw [hv.2 _ _ (lt_of_le_of_lt h h'), mul_zero]

theorem upper_mul (hu : unipotent u) (hv : unipotent v) : unipotent (u * v) :=
  ⟨fun i => (upper_product hu hv i i le_rfl).trans (hv.1 i),
   fun i j h => (upper_product hu hv i j h.le).trans (hv.2 _ _ h)⟩

theorem upper_one : unipotent (1 : GroupOf n F) := by
  constructor
  · intro i
    simp
  · intro i j hij
    simp [hij.ne']

theorem upper_inv (hu : unipotent u) : unipotent u⁻¹ := by
  have aux (d : ℕ) (hd : d ≤ n) : ∀ i j : Fin n, d ≤ i.val → j ≤ i →
      u.inv i j = (1 : Mat n F) i j := by
    induction hd using Nat.decreasingInduction with
    | self => intro i j hi _; omega
    | of_succ d hd ih =>
      intro i j hi hj
      conv_rhs => rw [← Units.val_inv u, Matrix.mul_apply]
      rw [sum_eq_single_of_mem i (mem_univ i)]
      · rw [hu.1, one_mul]
      intro k _ hki
      rcases hki.lt_or_gt with h|h
      · rw [hu.2 _ _ h, zero_mul]
      · rw [ih k j (by omega) (by omega), Matrix.one_apply, ite_eq_right (by omega), mul_zero]
  constructor
  · intro i
    exact (aux 0 (Nat.zero_le _) i i (Nat.zero_le _) le_rfl).trans (Matrix.one_apply_eq _)
  · intro i j h
    exact (aux 0 (Nat.zero_le _) i j (Nat.zero_le _) h.le).trans (Matrix.one_apply_ne h.ne')

theorem upper_simple (hu : unipotent u) (hv : unipotent v)
    (i j : Fin n) (h : i.val + 1 = j.val) :
    (u * v).val i j = u.val i j + v.val i j := by
  rw [Units.val_mul, Matrix.mul_apply, ← sum_erase_add _ _ (mem_univ i)]
  have hji : j ≠ i := by omega
  rw [sum_eq_single_of_mem j (mem_erase.mpr ⟨hji, mem_univ _⟩), hu.1, hv.1, one_mul, mul_one]
  intro k hk hkj
  have hki := (mem_erase.mp hk).1
  rcases hki.lt_or_gt with h'|h'
  · rw [hu.2 _ _ h', zero_mul]
  · rw [hv.2 k j (by omega), mul_zero]

theorem simple_mul (hu : unipotent u) (hv : unipotent v) :
    simpleSum (u * v) = simpleSum u + simpleSum v := by
  unfold simpleSum
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  split
  · next h => exact upper_simple hu hv i j h
  · exact (zero_add _).symm

/-- A diagonal compression is integral only in the indicated direction. -/
theorem weight_le (hπ : π ≠ 0) (hO : π ∈ O) (hn : π⁻¹ ∉ O)
    (hu : unipotent u) (hv : unipotent v)
    {μ ν : Fin n → ℤ} (h : (u * torus hπ μ)⁻¹ * (v * torus hπ ν) ∈ compact O n) :
    ∀ i, μ i ≤ ν i := by
  intro i
  rw [DivisionMonoid.mul_inv_rev, mul_assoc, ← mul_assoc u⁻¹] at h
  have hi := h.1 i i
  change (diagonal (fun a => (π ^ μ a)⁻¹) *
    ((u⁻¹ * v).val * diagonal (fun a => π ^ ν a))) i i ∈ O at hi
  rw [diagonal_mul, mul_diagonal, (upper_mul (upper_inv hu) hv).1, one_mul, ← zpow_neg,
    ← zpow_add₀ hπ] at hi
  have := nonnegative_power hπ hO hn hi
  omega

/-- Integral ambiguity in the simple-root coordinates in the
dominant chamber. -/
theorem phase_integral (hπ : π ≠ 0) (hO : π ∈ O) {μ : Fin n → ℤ}
    (hm : Antitone μ) (h : (u * torus hπ μ)⁻¹ * (v * torus hπ μ) ∈ compact O n) :
    simpleSum (u⁻¹ * v) ∈ O := by
  rw [DivisionMonoid.mul_inv_rev, mul_assoc, ← mul_assoc u⁻¹] at h
  apply O.sum_mem
  intro i _
  apply O.sum_mem
  intro j _
  split
  · next hadj =>
    have hi := h.1 i j
    change (diagonal (fun a => (π ^ μ a)⁻¹) *
      ((u⁻¹ * v).val * diagonal (fun a => π ^ μ a))) i j ∈ O at hi
    rw [diagonal_mul, mul_diagonal, mul_left_comm, ← zpow_neg, ← zpow_add₀ hπ] at hi
    have e := O.mul_mem hi (zpow_mem hO (sub_nonneg.mpr (hm (show i ≤ j by omega))))
    rwa [mul_assoc, ← zpow_add₀ hπ, show -μ i + μ j + (μ i - μ j) = 0 by omega,
      zpow_zero, mul_one] at e
  · exact O.zero_mem

variable {ψ : F → ℂ} {W : GroupOf n F → ℂ}

theorem consistency (hπ : π ≠ 0) (hO : π ∈ O) (hn : π⁻¹ ∉ O)
    (add : ∀ a b, ψ (a+b) = ψ a * ψ b) (triv : ∀ x ∈ O, ψ x = 1)
    {f : (Fin n → ℤ) → ℂ} (off : ∀ μ, ¬Antitone μ → f μ = 0)
    (hu : unipotent u) (hv : unipotent v) {μ ν : Fin n → ℤ} {k l : GroupOf n F}
    (hk : k ∈ compact O n) (hl : l ∈ compact O n)
    (he : u * torus hπ μ * k = v * torus hπ ν * l) :
    ψ (simpleSum u) * f μ = ψ (simpleSum v) * f ν := by
  have h : (u * torus hπ μ)⁻¹ * (v * torus hπ ν) ∈ compact O n := by
    rw [← (mul_inv_eq_iff_eq_mul.mpr he), ← mul_assoc, inv_mul_cancel_left]
    exact (compact O n).mul_mem hk ((compact O n).inv_mem hl)
  have h' := (compact O n).inv_mem h
  rw [DivisionMonoid.mul_inv_rev, inv_inv] at h'
  have hmn : μ = ν := funext fun i =>
    le_antisymm (weight_le hπ hO hn hu hv h i) (weight_le hπ hO hn hv hu h' i)
  subst ν
  by_cases hm : Antitone μ
  · have eq : simpleSum v = simpleSum u + simpleSum (u⁻¹ * v) := by
      rw [← simple_mul hu (upper_mul (upper_inv hu) hv), mul_inv_cancel_left]
    rw [eq, add, triv _ (phase_integral hπ hO hm h), mul_one]
  · rw [off μ hm, mul_zero, mul_zero]

/-- Every function supported on dominant coweights has an equivariant
extension to the group. -/
theorem extend (hπ : π ≠ 0) (hO : π ∈ O) (hn : π⁻¹ ∉ O) (hd : discrete O π)
    (add : ∀ a b, ψ (a+b) = ψ a * ψ b) (triv : ∀ x ∈ O, ψ x = 1)
    {f : (Fin n → ℤ) → ℂ} (off : ∀ μ, ¬Antitone μ → f μ = 0) :
    ∃ W : GroupOf n F → ℂ, Spherical O ψ W ∧ ∀ μ, W (torus hπ μ) = f μ := by
  choose u hu m k hk he using iwasawa (n := n) hπ hO hn hd
  let W (g : GroupOf n F) := ψ (simpleSum (u g)) * f (m g)
  have spec (v : GroupOf n F) (hv : unipotent v) (μ : Fin n → ℤ) (l : GroupOf n F)
      (hl : l ∈ compact O n) :
      W (v * torus hπ μ * l) = ψ (simpleSum v) * f μ :=
    consistency hπ hO hn add triv off (hu (v * torus hπ μ * l)) hv (hk (v * torus hπ μ * l)) hl
      (he (v * torus hπ μ * l)).symm
  refine ⟨W, ⟨?_, ?_⟩, ?_⟩
  · intro g l hl
    rw [he g, mul_assoc (u g * torus hπ (m g)), spec _ (hu g) _ _ ((compact O n).mul_mem (hk g) hl),
      spec _ (hu g) _ _ (hk g)]
  · intro v g hv
    rw [he g, ← mul_assoc, ← mul_assoc, spec _ (upper_mul hv (hu g)) _ _ (hk g),
      spec _ (hu g) _ _ (hk g), simple_mul hv (hu g), add, mul_assoc]
  · intro μ
    have h := spec 1 upper_one μ 1 (compact O n).one_mem
    have hs : simpleSum (1 : GroupOf n F) ∈ O := simple_integral (compact O n).one_mem
    simpa only [one_mul, mul_one, triv _ hs] using h

/-- Restriction to the diagonal is injective on spherical Whittaker
functions, without requiring eigenrelations. -/
theorem ext_torus (hπ : π ≠ 0) (hO : π ∈ O) (hn : π⁻¹ ∉ O) (hd : discrete O π)
    {V : GroupOf n F → ℂ} (hW : Spherical O ψ W) (hV : Spherical O ψ V)
    (h : ∀ μ, W (torus hπ μ) = V (torus hπ μ)) : W = V := by
  funext g
  obtain ⟨a, ha, m, k, hk, rfl⟩ := iwasawa hπ hO hn hd g
  rw [hW.right _ _ hk, hV.right _ _ hk, hW.left _ _ ha, hV.left _ _ ha, h]

end LanglandsAutomorphic.GodementJacquetCS.Whittaker
end
end

section
/-!
# Integral division of Weyl alternants

The induction proving uniqueness doubles as a proof of divisibility. The
central recurrence goes backwards because all Satake parameters are units.
No inversion of a difference of two parameters occurs here.
-/

noncomputable section
open Finset
namespace LanglandsAutomorphic.GodementJacquetCS.CS

variable {n : ℕ} {R : Type*} [CommRing R]

open scoped Classical in
/-- Restriction to the closed dominant chamber with extension by zero. -/
def chamber (x : Fin n → ℤ → R) (μ : Fin n → ℤ) : R :=
  if Antitone μ then alternant x μ else 0

theorem chamber_on (x : Fin n → ℤ → R) {μ : Fin n → ℤ} (hμ : Antitone μ) :
    chamber x μ = alternant x μ := by simp [chamber, hμ]

theorem chamber_off (x : Fin n → ℤ → R) {μ : Fin n → ℤ} (hμ : ¬Antitone μ) :
    chamber x μ = 0 := by simp [chamber, hμ]

theorem chamber_pieri {z : Fin n → R} {x : Fin n → ℤ → R}
    (hx : ∀ j k, x j (k + 1) = x j k * z j) (μ : Fin n → ℤ) (hμ : Antitone μ) (r : ℕ) :
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard r,
      chamber x (fun i => μ i + if i ∈ S then 1 else 0)) = e z r * chamber x μ := by
  rw [chamber_on _ hμ, ← alternant_pieri hx]
  refine sum_congr rfl fun S _ => ?_
  by_cases h : Antitone (fun i => μ i + if i ∈ S then 1 else 0)
  · exact chamber_on _ h
  · rw [chamber_off x h, alternant_wall x hμ S h]

theorem chamber_dvd {z : Fin n → R} {x : Fin n → ℤ → R}
    (hx : ∀ j k, x j (k + 1) = x j k * z j) (htop : IsUnit (e z n)) :
    ∀ μ, chamber x 0 ∣ chamber x μ := by
  refine coweight_induction (fun μ => chamber x 0 ∣ chamber x μ) (dvd_refl _) ?_ ?_ ?_
  · intro μ h
    rw [chamber_off x h]
    exact dvd_zero _
  · intro μ hμ h
    have hp : (univ : Finset (Fin n)).powersetCard n = {univ} := by
      simpa using powersetCard_self (univ : Finset (Fin n))
    rw [← htop.dvd_mul_left, ← chamber_pieri hx μ hμ, hp]
    simpa using h
  · intro μ hμ ih S _ hs
    have hS : S ∈ (univ : Finset (Fin n)).powersetCard S.card :=
      mem_powersetCard.mpr ⟨subset_univ _, rfl⟩
    have hsum := chamber_pieri hx μ hμ S.card
    rw [← add_sum_erase _ _ hS] at hsum
    have ht := dvd_mul_of_dvd_right ih (e z S.card)
    rw [← hsum] at ht
    exact (dvd_add_left (dvd_sum (fun T hT =>
      hs T (mem_powersetCard.mp (mem_erase.mp hT).2).2 (mem_erase.mp hT).1))).mp ht

open scoped Classical in
/-- Quotient in the ring itself. Its well-definedness on the entire
dominant chamber follows from `chamber_dvd`. -/
def divided (x : Fin n → ℤ → R) (μ : Fin n → ℤ) : R :=
  if h : chamber x 0 ∣ chamber x μ then h.choose else 0

theorem divided_spec {z : Fin n → R} {x : Fin n → ℤ → R}
    (hx : ∀ j k, x j (k + 1) = x j k * z j) (htop : IsUnit (e z n)) (μ : Fin n → ℤ) :
    chamber x 0 * divided x μ = chamber x μ := by
  have h := chamber_dvd hx htop μ
  rw [divided, dite_eq_left h]
  exact h.choose_spec.symm

variable [IsDomain R]

theorem divided_pieri {z : Fin n → R} {x : Fin n → ℤ → R}
    (hx : ∀ j k, x j (k + 1) = x j k * z j) (htop : IsUnit (e z n))
    (hne : chamber x 0 ≠ 0) (μ : Fin n → ℤ) (hμ : Antitone μ) (r : ℕ) :
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard r,
      divided x (fun i => μ i + if i ∈ S then 1 else 0)) = e z r * divided x μ := by
  apply mul_left_cancel₀ hne
  rw [mul_sum, mul_left_comm (chamber x 0), divided_spec hx htop]
  simp_rw [divided_spec hx htop]
  exact chamber_pieri hx μ hμ r

end LanglandsAutomorphic.GodementJacquetCS.CS
end
end

section
/-!
# Confluent specialization of the Schur character

Separate the columns of the Weyl matrix by deforming the parameters to
zⱼ + jX. The deformed denominator is a nonzero power series, so we can
cancel it without dividing by its possibly vanishing constant coefficient.
Specialization of the integral quotient also covers repeated parameters.
-/

noncomputable section
open Finset PowerSeries
namespace LanglandsAutomorphic.GodementJacquetCS.CS

variable {n : ℕ} {z : Fin n → ℂ}

/-- The auxiliary variable separates all the Satake parameters. -/
def deform (z : Fin n → ℂ) (j : Fin n) : PowerSeries ℂ :=
  C (z j) + C (j.val : ℂ) * X

theorem deform_injective (z : Fin n → ℂ) : Function.Injective (deform z) := by
  intro i j h
  have hx := congrArg (coeff 1) h
  simpa [deform, coeff_C, Fin.ext_iff] using hx

theorem deform_spec (z : Fin n → ℂ) (j : Fin n) :
    constantCoeff (deform z j) = z j := by simp [deform]

theorem e_spec (z : Fin n → ℂ) (r : ℕ) :
    constantCoeff (e (deform z) r) = e z r := by
  simp [e, map_sum, map_prod, deform_spec]

theorem e_ne (hz : ∀ i, z i ≠ 0) : e z n ≠ 0 := by
  rw [e_top]
  exact prod_ne_zero_iff.mpr fun i _ => hz i

theorem deform_unit (hz : ∀ i, z i ≠ 0) (j : Fin n) : IsUnit (deform z j) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, deform_spec, isUnit_iff_ne_zero]
  exact hz j

theorem deform_top (hz : ∀ i, z i ≠ 0) : IsUnit (e (deform z) n) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, e_spec, isUnit_iff_ne_zero]
  exact e_ne hz

open scoped Classical in
/-- Integer powers of the deformed Satake units. -/
def deformPow (z : Fin n → ℂ) (j : Fin n) (k : ℤ) : PowerSeries ℂ :=
  if h : IsUnit (deform z j) then ↑(h.unit ^ k) else 0

theorem deformPow_nat (hz : ∀ i, z i ≠ 0) (j : Fin n) (k : ℕ) :
    deformPow z j k = deform z j ^ k := by
  rw [deformPow, dite_eq_left (deform_unit hz j), zpow_natCast, Units.val_pow_eq_pow_val,
    IsUnit.unit_spec]

theorem deformPow_step (hz : ∀ i, z i ≠ 0) (j : Fin n) (k : ℤ) :
    deformPow z j (k + 1) = deformPow z j k * deform z j := by
  simp only [deformPow, dite_eq_left (deform_unit hz j), zpow_add, zpow_one,
    Units.val_mul, IsUnit.unit_spec]

theorem deformPow_spec (hz : ∀ i, z i ≠ 0) (j : Fin n) (k : ℤ) :
    constantCoeff (deformPow z j k) = z j ^ k := by
  rw [deformPow, dite_eq_left (deform_unit hz j)]
  let F := (constantCoeff (R := ℂ)).toMonoidHom.comp (Units.coeHom _)
  change F ((deform_unit hz j).unit ^ k) = _
  rw [map_zpow]
  change constantCoeff (↑(deform_unit hz j).unit : PowerSeries ℂ) ^ k = _
  rw [IsUnit.unit_spec, deform_spec]

theorem chamber_ne (hz : ∀ i, z i ≠ 0) : chamber (deformPow z) 0 ≠ 0 := by
  rw [chamber_on _ (show Antitone (0 : Fin n → ℤ) from antitone_const)]
  exact alternant_zero_ne (deformPow_nat hz) (deform_injective z)

/-- Schur character on dominant integral coweights, extended by zero.
The division happens *before* taking the constant term. -/
def χ (z : Fin n → ℂ) (μ : Fin n → ℤ) : ℂ :=
  constantCoeff (divided (deformPow z) μ)

theorem χ_zero (hz : ∀ i, z i ≠ 0) : χ z 0 = 1 := by
  have h : divided (deformPow z) 0 = 1 := by
    apply mul_left_cancel₀ (chamber_ne hz)
    rw [divided_spec (deformPow_step hz) (deform_top hz), mul_one]
  rw [χ, h, map_one]

theorem χ_off (hz : ∀ i, z i ≠ 0) (μ : Fin n → ℤ) (hμ : ¬Antitone μ) :
    χ z μ = 0 := by
  have h : divided (deformPow z) μ = 0 := by
    apply mul_left_cancel₀ (chamber_ne hz)
    rw [divided_spec (deformPow_step hz) (deform_top hz), chamber_off _ hμ, mul_zero]
  rw [χ, h, map_zero]

/-- Exterior-power Pieri rule on the full Satake torus. -/
theorem pieri (hz : ∀ i, z i ≠ 0) (μ : Fin n → ℤ) (hμ : Antitone μ) (r : ℕ) :
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard r,
      χ z (fun i => μ i + if i ∈ S then 1 else 0)) = e z r * χ z μ := by
  have h := congrArg constantCoeff
    (divided_pieri (deformPow_step hz) (deform_top hz) (chamber_ne hz) μ hμ r)
  simpa only [χ, map_sum, map_mul, e_spec] using h

/-- Classical Weyl numerator with possibly negative exponents. -/
def weyl (z : Fin n → ℂ) (μ : Fin n → ℤ) : ℂ :=
  (Matrix.of fun i j => z j ^ (μ i + (i.rev.val : ℤ))).det

theorem weyl_spec (hz : ∀ i, z i ≠ 0) (μ : Fin n → ℤ) :
    constantCoeff (alternant (deformPow z) μ) = weyl z μ := by
  rw [alternant, RingHom.map_det, weyl]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply, weylMatrix, deformPow_spec hz]

theorem weyl_ne (hinj : Function.Injective z) : weyl z 0 ≠ 0 :=
  alternant_zero_ne (x := fun j k => z j ^ k) (fun j k => zpow_natCast (z j) k) hinj

theorem weyl_mul_χ (hz : ∀ i, z i ≠ 0) {μ : Fin n → ℤ} (hμ : Antitone μ) :
    weyl z 0 * χ z μ = weyl z μ := by
  have h := divided_spec (deformPow_step hz) (deform_top hz) μ
  rw [chamber_on _ hμ, chamber_on _ (show Antitone (0 : Fin n → ℤ) from antitone_const)] at h
  simpa only [χ, map_mul, weyl_spec hz] using congrArg constantCoeff h

/-- Ordinary quotient form of the Weyl character formula at regular parameters. -/
theorem weyl_formula (hz : ∀ i, z i ≠ 0) (hinj : Function.Injective z)
    {μ : Fin n → ℤ} (hμ : Antitone μ) : χ z μ = weyl z μ / weyl z 0 := by
  rw [eq_div_iff (weyl_ne hinj), mul_comm, weyl_mul_χ hz hμ]

end LanglandsAutomorphic.GodementJacquetCS.CS
end
end

section
/-!
# The Casselman–Shalika formula on the torus

The Hecke recursions are evaluated at dominant coweights. The value at
the identity fixes the normalization, including when the product of root
factors vanishes. We never divide by that product.
-/

noncomputable section
open Finset
namespace LanglandsAutomorphic.GodementJacquetCS.CS

variable {n : ℕ} {Q : ℂ} {z : Fin n → ℂ}

/-- Product over positive roots in the Jacquet normalization. -/
def gk (q : ℂ) (z : Fin n → ℂ) : ℂ :=
  ∏ i, ∏ j, if i < j then 1 - q⁻¹ * z i * (z j)⁻¹ else 1

/-- Casselman–Shalika candidate on all integral coweights. -/
def cs (Q : ℂ) (z : Fin n → ℂ) : (Fin n → ℤ) → ℂ :=
  twist Q (fun μ => gk (Q ^ 2) z * χ z μ)

theorem cs_value (Q : ℂ) (z : Fin n → ℂ) (μ : Fin n → ℤ) :
    cs Q z μ = halfModulus Q μ * gk (Q ^ 2) z * χ z μ :=
  (mul_assoc _ _ _).symm

theorem cs_weyl (Q : ℂ) (hz : ∀ i, z i ≠ 0) (hinj : Function.Injective z)
    {μ : Fin n → ℤ} (hμ : Antitone μ) :
    cs Q z μ = halfModulus Q μ * gk (Q ^ 2) z * (weyl z μ / weyl z 0) := by
  rw [cs_value, weyl_formula hz hinj hμ]

theorem cs_zero (Q : ℂ) (hz : ∀ i, z i ≠ 0) :
    cs Q z 0 = gk (Q ^ 2) z := by
  rw [cs_value, χ_zero hz, halfModulus_zero, one_mul, mul_one]

theorem cs_off (Q : ℂ) (hz : ∀ i, z i ≠ 0) (μ : Fin n → ℤ) (hμ : ¬Antitone μ) :
    cs Q z μ = 0 := by rw [cs_value, χ_off hz μ hμ, mul_zero]

/-- All minuscule Hecke equations, with the q^(r(n-r)/2) normalization. -/
theorem cs_eigen (hQ : Q ≠ 0) (hz : ∀ i, z i ≠ 0)
    (μ : Fin n → ℤ) (hμ : Antitone μ) (r : ℕ) :
    hecke Q r (cs Q z) μ = Q ^ (r * (n-r)) * e z r * cs Q z μ := by
  rw [cs, eigen_iff hQ, ← mul_sum, pieri hz μ hμ]
  exact mul_left_comm _ _ _

/-- Undo the modular twist. This step only divides by powers of Q. -/
def untwist (Q : ℂ) (W : (Fin n → ℤ) → ℂ) (μ : Fin n → ℤ) : ℂ :=
  W μ / halfModulus Q μ

theorem twist_untwist (hQ : Q ≠ 0) (W : (Fin n → ℤ) → ℂ) :
    twist Q (untwist Q W) = W := by
  funext μ
  exact mul_div_cancel₀ (W μ) (halfModulus_ne hQ μ)

/-- A spherical eigenfunction is determined by its seed. This version
also applies to Whittaker functionals in other normalizations. -/
theorem hecke_formula (hn : n ≠ 0) (hQ : Q ≠ 0) (hz : ∀ i, z i ≠ 0)
    {W : (Fin n → ℤ) → ℂ} (hW : ∀ μ, ¬Antitone μ → W μ = 0)
    (hr : ∀ μ, Antitone μ → ∀ r, 1 ≤ r → r ≤ n →
      hecke Q r W μ = Q ^ (r * (n-r)) * e z r * W μ) :
    W = twist Q (fun μ => W 0 * χ z μ) := by
  have hu : untwist Q W = fun μ => W 0 * χ z μ := by
    refine unique hn (e_ne hz) ?_ ?_ ?_ ?_ ?_
    · intro μ hμ
      rw [untwist, hW μ hμ, zero_div]
    · intro μ hμ
      rw [χ_off hz μ hμ, mul_zero]
    · intro μ hμ r hr1 hrn
      rw [← eigen_iff hQ, twist_untwist hQ]
      exact hr μ hμ r hr1 hrn
    · intro μ hμ r _ _
      rw [← mul_sum, pieri hz μ hμ]
      exact mul_left_comm _ _ _
    · rw [untwist, halfModulus_zero, χ_zero hz, div_one, mul_one]
  rw [← hu, twist_untwist hQ]

theorem cs_unique (hn : n ≠ 0) (hQ : Q ≠ 0) (hz : ∀ i, z i ≠ 0)
    {W : (Fin n → ℤ) → ℂ} (hW : ∀ μ, ¬Antitone μ → W μ = 0)
    (hr : ∀ μ, Antitone μ → ∀ r, 1 ≤ r → r ≤ n →
      hecke Q r W μ = Q ^ (r * (n-r)) * e z r * W μ)
    (h0 : W 0 = gk (Q^2) z) : W = cs Q z := by
  exact (hecke_formula hn hQ hz hW hr).trans (by rw [h0]; rfl)

end LanglandsAutomorphic.GodementJacquetCS.CS
end
end

section
/-!
# Explicit values for GL₂ and GL₃

The checks multiply through by the **deformed** denominator. They remain
valid on the diagonals where the ordinary determinant formula reads 0/0.
-/

noncomputable section
open Finset PowerSeries
namespace LanglandsAutomorphic.GodementJacquetCS.CS

theorem χ_of_identity {n : ℕ} {z : Fin n → ℂ} (hz : ∀ i, z i ≠ 0)
    {μ : Fin n → ℤ} (hμ : Antitone μ) (f : PowerSeries ℂ)
    (h : alternant (deformPow z) 0 * f = alternant (deformPow z) μ) :
    χ z μ = constantCoeff f := by
  apply congrArg constantCoeff
  apply mul_left_cancel₀ (chamber_ne hz)
  rw [divided_spec (deformPow_step hz) (deform_top hz), chamber_on _ hμ,
    chamber_on _ (show Antitone (0 : Fin n → ℤ) from antitone_const)]
  exact h.symm

section RankTwo

variable {z : Fin 2 → ℂ}

theorem χ_two (hz : ∀ i, z i ≠ 0) (k : ℕ) :
    χ z ![(k : ℤ), 0] = ∑ p ∈ antidiagonal k, z 0 ^ p.1 * z 1 ^ p.2 := by
  have hm : Antitone (![(k : ℤ), 0] : Fin 2 → ℤ) := by
    simp [Fin.antitone_iff_succ_le, Fin.forall_fin_succ]
  let f := ∑ p ∈ antidiagonal k, deform z 0 ^ p.1 * deform z 1 ^ p.2
  have hf : constantCoeff f = ∑ p ∈ antidiagonal k, z 0 ^ p.1 * z 1 ^ p.2 := by
    simp only [f, map_sum, map_mul, map_pow, deform_spec]
  rw [← hf]
  apply χ_of_identity hz hm f
  have hp (i : Fin 2) : deformPow z i 0 = 1 := by simpa using deformPow_nat hz i 0
  have hq (i : Fin 2) : deformPow z i 1 = deform z i := by simpa using deformPow_nat hz i 1
  have hk (i : Fin 2) : deformPow z i ((k : ℤ) + 1) = deform z i ^ (k + 1) := by
    simpa using deformPow_nat hz i (k + 1)
  simp [alternant, Matrix.det_fin_two, weylMatrix, hp, hq, hk]
  rw [mul_comm]
  simpa only [f, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.add_sub_cancel]
    using geom_sum₂_mul (deform z 0) (deform z 1) (k+1)

theorem gk_two (q : ℂ) (z : Fin 2 → ℂ) :
    gk q z = 1 - q⁻¹ * z 0 * (z 1)⁻¹ := by
  simp +decide [gk, Fin.prod_univ_two]

theorem cs_two (Q : ℂ) (hz : ∀ i, z i ≠ 0) (k : ℕ) :
    cs Q z ![(k : ℤ), 0] = Q ^ (-(k : ℤ)) * (1 - (Q^2)⁻¹ * z 0 * (z 1)⁻¹) *
      ∑ p ∈ antidiagonal k, z 0 ^ p.1 * z 1 ^ p.2 := by
  rw [cs_value, χ_two hz, gk_two]
  simp +decide [halfModulus, weight, Fin.sum_univ_two]

theorem cs_two_off (Q : ℂ) (hz : ∀ i, z i ≠ 0) :
    cs Q z ![0,1] = 0 := cs_off Q hz _ (by decide)

end RankTwo

section RankThree

variable {z : Fin 3 → ℂ}

/-- Direct expansion of the three by three alternant for a two-row shape. -/
theorem alternant_three (hz : ∀ i, z i ≠ 0) (a b : ℕ) :
    alternant (deformPow z) ![(a : ℤ), (b : ℤ), 0] =
      deform z 0 ^ (a+2) * deform z 1 ^ (b+1) - deform z 0 ^ (a+2) * deform z 2 ^ (b+1)
      - deform z 1 ^ (a+2) * deform z 0 ^ (b+1) + deform z 1 ^ (a+2) * deform z 2 ^ (b+1)
      + deform z 2 ^ (a+2) * deform z 0 ^ (b+1) - deform z 2 ^ (a+2) * deform z 1 ^ (b+1) := by
  have hp (i : Fin 3) : deformPow z i 0 = 1 := by simpa using deformPow_nat hz i 0
  have ha (i : Fin 3) : deformPow z i ((a : ℤ) + 2) = deform z i ^ (a + 2) := by
    simpa using deformPow_nat hz i (a + 2)
  have hb (i : Fin 3) : deformPow z i ((b : ℤ) + 1) = deform z i ^ (b + 1) := by
    simpa using deformPow_nat hz i (b + 1)
  simp [alternant, Matrix.det_fin_three, weylMatrix, hp, ha, hb]

theorem χ_100 (hz : ∀ i, z i ≠ 0) : χ z ![1,0,0] = z 0 + z 1 + z 2 := by
  have h := χ_of_identity hz (μ := ![1,0,0]) (by decide)
    (deform z 0 + deform z 1 + deform z 2)
  have e0 := alternant_three hz 0 0
  have e1 := alternant_three hz 1 0
  simp only [Nat.cast_zero, Nat.cast_one] at e0 e1
  rw [show (0 : Fin 3 → ℤ) = ![0,0,0] by decide, e0, e1] at h
  simpa only [map_add, deform_spec] using h (by ring)

theorem χ_110 (hz : ∀ i, z i ≠ 0) :
    χ z ![1,1,0] = z 0 * z 1 + z 0 * z 2 + z 1 * z 2 := by
  have h := χ_of_identity hz (μ := ![1,1,0]) (by decide)
    (deform z 0 * deform z 1 + deform z 0 * deform z 2 + deform z 1 * deform z 2)
  have e0 := alternant_three hz 0 0
  have e1 := alternant_three hz 1 1
  simp only [Nat.cast_zero, Nat.cast_one] at e0 e1
  rw [show (0 : Fin 3 → ℤ) = ![0,0,0] by decide, e0, e1] at h
  simpa only [map_add, map_mul, deform_spec] using h (by ring)

theorem χ_210 (hz : ∀ i, z i ≠ 0) :
    χ z ![2,1,0] = (z 0 + z 1) * (z 0 + z 2) * (z 1 + z 2) := by
  have h := χ_of_identity hz (μ := ![2,1,0]) (by decide)
    ((deform z 0 + deform z 1) * (deform z 0 + deform z 2) * (deform z 1 + deform z 2))
  have e0 := alternant_three hz 0 0
  have e1 := alternant_three hz 2 1
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at e0 e1
  rw [show (0 : Fin 3 → ℤ) = ![0,0,0] by decide, e0, e1] at h
  simpa only [map_add, map_mul, deform_spec] using h (by ring)

theorem gk_three (q : ℂ) (z : Fin 3 → ℂ) :
    gk q z = (1 - q⁻¹ * z 0 * (z 1)⁻¹) * (1 - q⁻¹ * z 0 * (z 2)⁻¹) *
      (1 - q⁻¹ * z 1 * (z 2)⁻¹) := by
  simp +decide [gk, Fin.prod_univ_three]

theorem cs_100 (Q : ℂ) (hz : ∀ i, z i ≠ 0) :
    cs Q z ![1,0,0] = Q ^ (-2 : ℤ) * gk (Q^2) z * (z 0 + z 1 + z 2) := by
  rw [cs_value, χ_100 hz, halfModulus, show weight (![1,0,0] : Fin 3 → ℤ) = -2 by decide]

theorem cs_110 (Q : ℂ) (hz : ∀ i, z i ≠ 0) :
    cs Q z ![1,1,0] = Q ^ (-2 : ℤ) * gk (Q^2) z *
      (z 0 * z 1 + z 0 * z 2 + z 1 * z 2) := by
  rw [cs_value, χ_110 hz, halfModulus, show weight (![1,1,0] : Fin 3 → ℤ) = -2 by decide]

theorem cs_210 (Q : ℂ) (hz : ∀ i, z i ≠ 0) :
    cs Q z ![2,1,0] = Q ^ (-4 : ℤ) * gk (Q^2) z *
      ((z 0 + z 1) * (z 0 + z 2) * (z 1 + z 2)) := by
  rw [cs_value, χ_210 hz, halfModulus, show weight (![2,1,0] : Fin 3 → ℤ) = -4 by decide]

end RankThree

end LanglandsAutomorphic.GodementJacquetCS.CS
end
end

section
/-!
# Boundary cases of Casselman–Shalika

The Jacquet normalization can vanish. In contrast, the solution with unit
seed exists everywhere on the Satake torus, including repeated parameters.
This distinction is needed when identifying the scalar in uniqueness.
-/

noncomputable section
open Finset
namespace LanglandsAutomorphic.GodementJacquetCS.CS

variable {n : ℕ} {Q : ℂ} {z : Fin n → ℂ}

theorem unit_seed (Q : ℂ) (hz : ∀ i, z i ≠ 0) : twist Q (χ z) 0 = 1 := by
  rw [twist, halfModulus_zero, χ_zero hz, mul_one]

theorem unit_eigen (hQ : Q ≠ 0) (hz : ∀ i, z i ≠ 0)
    (μ : Fin n → ℤ) (hμ : Antitone μ) (r : ℕ) :
    hecke Q r (twist Q (χ z)) μ = Q ^ (r * (n-r)) * e z r * twist Q (χ z) μ :=
  (eigen_iff hQ μ r _ _).mpr (pieri hz μ hμ r)

theorem cs_seed (Q : ℂ) (z : Fin n → ℂ) (μ : Fin n → ℤ) :
    cs Q z μ = gk (Q^2) z * twist Q (χ z) μ := by
  rw [cs, twist, twist, mul_left_comm]

theorem gk_vanish {q : ℂ} (hq : q ≠ 0) (hz : ∀ i, z i ≠ 0)
    {i j : Fin n} (hij : i < j) (h : z i = q * z j) : gk q z = 0 := by
  apply prod_eq_zero (mem_univ i)
  apply prod_eq_zero (mem_univ j)
  rw [ite_eq_left hij, h,
    inv_mul_cancel_left₀ hq, mul_inv_cancel₀ (hz j), sub_self]

/-- The normalized Jacquet solution itself can be identically zero. -/
theorem cs_vanish (hQ : Q ≠ 0) (hz : ∀ i, z i ≠ 0)
    {i j : Fin n} (hij : i < j) (h : z i = Q^2 * z j) : cs Q z = 0 := by
  funext μ
  rw [cs_seed, gk_vanish (pow_ne_zero 2 hQ) hz hij h, zero_mul, Pi.zero_apply]

/-- Check a repeated root directly: the ordinary denominator vanishes,
while the specialized character on the kth symmetric power is k+1. -/
theorem repeated_two (k : ℕ) :
    weyl (fun _ : Fin 2 => (1 : ℂ)) 0 = 0 ∧
    χ (fun _ : Fin 2 => (1 : ℂ)) ![(k : ℤ), 0] = (k + 1 : ℂ) := by
  constructor
  · simp [weyl, Matrix.det_fin_two]
  · rw [χ_two (z := fun _ => 1) (fun _ => one_ne_zero)]
    simp

end LanglandsAutomorphic.GodementJacquetCS.CS
end
end

section
/-!
# Casselman–Shalika from the GLₙ spherical Hecke equations

No assumptions on the ratios of Satake parameters are needed. In
particular, the formula with the prescribed Jacquet seed also covers
the locus where that seed vanishes.
-/

noncomputable section
open Finset
open Matrix hiding zpow_neg zpow_neg_one

namespace LanglandsAutomorphic.GodementJacquetCS.Whittaker

variable {F : Type*} [Field F] {n q : ℕ} {O : Subring F} {π : F}

variable {lift : Fin q → F} {Q : ℂ} {z : Fin n → ℂ}
  {ψ : F → ℂ} {W : GroupOf n F → ℂ}

def Eigen (O : Subring F) (hπ : π ≠ 0) (Q : ℂ) (z : Fin n → ℂ)
    (W : GroupOf n F → ℂ) : Prop :=
  ∀ r, 1 ≤ r → r ≤ n → ∀ g, operator O (torus hπ (column (front n r))) W g =
    Q ^ (r * (n-r)) * CS.e z r * W g

/-- Actual double-coset equations imply the formula on all diagonal
uniformizer powers, including negative and non-dominant weights. -/
theorem formula (hn : n ≠ 0) (hπ : π ≠ 0) (R : Residues O π lift)
    (triv : ∀ x ∈ O, ψ x = 1) (detect : ∃ b ∈ O, ψ (b * π⁻¹) ≠ 1)
    (hQ : Q ^ 2 = q) (hQ' : Q ≠ 0) (hz : ∀ i, z i ≠ 0)
    (hW : Spherical O ψ W) (he : Eigen O hπ Q z W) (μ : Fin n → ℤ) :
    W (torus hπ μ) = CS.halfModulus Q μ * W 1 * CS.χ z μ := by
  have H := CS.hecke_formula hn hQ' hz (W := fun ν => W (torus hπ ν))
    (support hπ R.uniformizer detect hW)
    (fun ν hν r hr hr' => (radial_operator hπ R hr' triv hW hQ hν).symm.trans
      (he r hr hr' (torus hπ ν)))
  simpa only [CS.twist, torus_zero, mul_assoc] using congrFun H μ

/-- The Gindikin–Karpelevich normalization, with no division by the seed. -/
theorem casselman_shalika (hn : n ≠ 0) (hπ : π ≠ 0) (R : Residues O π lift)
    (triv : ∀ x ∈ O, ψ x = 1) (detect : ∃ b ∈ O, ψ (b * π⁻¹) ≠ 1)
    (hQ : Q ^ 2 = q) (hQ' : Q ≠ 0) (hz : ∀ i, z i ≠ 0)
    (hW : Spherical O ψ W) (he : Eigen O hπ Q z W) (h0 : W 1 = CS.gk (Q ^ 2) z)
    (μ : Fin n → ℤ) : W (torus hπ μ) = CS.cs Q z μ := by
  rw [formula hn hπ R triv detect hQ hQ' hz hW he, h0, CS.cs_value]

/-- Conversely the radial equations give genuine eigenrelations at every
group element. Support is applied a second time, now to the convolution. -/
theorem eigen_of_radial (hπ : π ≠ 0) (R : Residues O π lift) (hd : discrete O π)
    (triv : ∀ x ∈ O, ψ x = 1) (detect : ∃ b ∈ O, ψ (b * π⁻¹) ≠ 1)
    (hQ : Q ^ 2 = q) (hW : Spherical O ψ W)
    (hr : ∀ μ, Antitone μ → ∀ r, 1 ≤ r → r ≤ n →
      CS.hecke Q r (fun ν => W (torus hπ ν)) μ =
        Q ^ (r * (n-r)) * CS.e z r * W (torus hπ μ)) :
    Eigen O hπ Q z W := by
  intro r hr₁ hr₂
  let t := torus hπ (column (front n r))
  let c := Q ^ (r * (n-r)) * CS.e z r
  have hf : Fintype (Fiber O t) := Fintype.ofEquiv _
    (Equiv.ofBijective _ (toFiber_bijective hπ R hr₂))
  have hT := operator_spherical hW hf
  have H : operator O t W = fun g => c * W g := by
    apply ext_torus hπ R.uniformizer R.nonunit hd hT (scalar_spherical hW c)
    intro μ
    by_cases hm : Antitone μ
    · exact (radial_operator hπ R hr₂ triv hW hQ hm).trans (hr μ hm r hr₁ hr₂)
    · exact (support hπ R.uniformizer detect hT μ hm).trans
        (support hπ R.uniformizer detect (scalar_spherical hW c) μ hm).symm
  exact congrFun H

theorem unique (hn : n ≠ 0) (hπ : π ≠ 0) (R : Residues O π lift) (hd : discrete O π)
    (triv : ∀ x ∈ O, ψ x = 1) (detect : ∃ b ∈ O, ψ (b * π⁻¹) ≠ 1)
    (hQ : Q ^ 2 = q) (hQ' : Q ≠ 0) (hz : ∀ i, z i ≠ 0)
    {V : GroupOf n F → ℂ} (hW : Spherical O ψ W) (hV : Spherical O ψ V)
    (he : Eigen O hπ Q z W) (he' : Eigen O hπ Q z V) (h0 : W 1 = V 1) : W = V := by
  apply ext_torus hπ R.uniformizer R.nonunit hd hW hV
  intro μ
  rw [formula hn hπ R triv detect hQ hQ' hz hW he,
    formula hn hπ R triv detect hQ hQ' hz hV he', h0]

/-- Every seed gives exactly one group eigenfunction. -/
theorem exists_unique (hn : n ≠ 0) (hπ : π ≠ 0) (R : Residues O π lift) (hd : discrete O π)
    (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (triv : ∀ x ∈ O, ψ x = 1) (detect : ∃ b ∈ O, ψ (b * π⁻¹) ≠ 1)
    (hQ : Q ^ 2 = q) (hQ' : Q ≠ 0) (hz : ∀ i, z i ≠ 0) (c : ℂ) :
    ∃! W : GroupOf n F → ℂ, Spherical O ψ W ∧ Eigen O hπ Q z W ∧ W 1 = c := by
  have hoff : ∀ μ, ¬Antitone μ → CS.twist Q (CS.χ z) μ = 0 := by
    intro μ hm
    rw [CS.twist, CS.χ_off hz μ hm, mul_zero]
  obtain ⟨V, hv, hv'⟩ := extend hπ R.uniformizer R.nonunit hd add triv hoff
  have he : Eigen O hπ Q z (fun g => c * V g) := by
    apply eigen_of_radial hπ R hd triv detect hQ (scalar_spherical hv c)
    intro μ hm r _ _
    simp_rw [hv', CS.hecke]
    have H := CS.unit_eigen hQ' hz μ hm r
    unfold CS.hecke at H
    rw [mul_left_comm _ c, ← H, Finset.mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have h0 : c * V 1 = c := by
    rw [← torus_zero (n := n) hπ, hv', CS.unit_seed Q hz, mul_one]
  refine ⟨_, ⟨scalar_spherical hv c, he, h0⟩, ?_⟩
  rintro W ⟨hW,he',hw⟩
  exact unique hn hπ R hd triv detect hQ hQ' hz hW (scalar_spherical hv c) he' he (hw.trans h0.symm)

/-- The normalized eigenfunction exists and is unique on GLₙ itself.
On every Iwasawa decomposition its value is the product of the generic
character, the half modulus, the root product and the Schur character. -/
theorem casselman_shalika_full (hn : n ≠ 0) (hπ : π ≠ 0)
    (R : Residues O π lift) (hd : discrete O π)
    (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (triv : ∀ x ∈ O, ψ x = 1) (detect : ∃ b ∈ O, ψ (b * π⁻¹) ≠ 1)
    (hQ : Q ^ 2 = q) (hQ' : Q ≠ 0) (hz : ∀ i, z i ≠ 0) :
    ∃! W : GroupOf n F → ℂ, Spherical O ψ W ∧ Eigen O hπ Q z W ∧
      W 1 = CS.gk q z ∧ ∀ u, unipotent u → ∀ (μ : Fin n → ℤ) k, k ∈ compact O n →
        W (u * torus hπ μ * k) =
          ψ (simpleSum u) * (CS.halfModulus Q μ * CS.gk q z * CS.χ z μ) := by
  obtain ⟨V, ⟨hV, he, h0⟩, uniq⟩ := exists_unique hn hπ R hd add triv detect hQ hQ' hz (CS.gk q z)
  refine ⟨V, ⟨hV, he, h0, ?_⟩, ?_⟩
  · intro u hu μ k hk
    rw [hV.right _ _ hk, hV.left _ _ hu, formula hn hπ R triv detect hQ hQ' hz hV he, h0]
  · rintro W ⟨hw, hw', hw₀, _⟩
    exact uniq W ⟨hw, hw', hw₀⟩

/-- A zero normalization forces the entire eigenfunction to vanish,
even though the unit-seed eigenfunction still exists. -/
theorem zero_seed (hn : n ≠ 0) (hπ : π ≠ 0) (R : Residues O π lift) (hd : discrete O π)
    (triv : ∀ x ∈ O, ψ x = 1) (detect : ∃ b ∈ O, ψ (b * π⁻¹) ≠ 1)
    (hQ : Q ^ 2 = q) (hQ' : Q ≠ 0) (hz : ∀ i, z i ≠ 0)
    (hW : Spherical O ψ W) (he : Eigen O hπ Q z W) (h0 : W 1 = 0) : W = 0 := by
  funext g
  obtain ⟨u,hu,m,k,hk,rfl⟩ := iwasawa hπ R.uniformizer R.nonunit hd g
  rw [hW.right _ _ hk, hW.left _ _ hu, formula hn hπ R triv detect hQ hQ' hz hW he,
    h0, mul_zero, zero_mul, mul_zero, Pi.zero_apply]

end LanglandsAutomorphic.GodementJacquetCS.Whittaker
end
end
