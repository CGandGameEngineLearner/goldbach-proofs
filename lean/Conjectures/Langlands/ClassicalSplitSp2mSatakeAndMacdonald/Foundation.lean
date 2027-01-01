import Mathlib

/- Adapted from Conjectures.Langlands.GlnSatakeMacdonaldCasselmanShalika at 2837b08a75.
   Only the GL uniqueness, unitriangular, and finite sum tools are used here. -/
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

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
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
set_option maxHeartbeats 2400000 in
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

set_option maxHeartbeats 2400000 in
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

end LFInfra.BruhatTits
end

namespace SpLocal
open Finset
abbrev Mat (n : ℕ) (F : Type) := Matrix (Fin n) (Fin n) F
abbrev GroupOf (n : ℕ) (F : Type) [Field F] := Matrix.GeneralLinearGroup (Fin n) F
variable {F : Type} [Field F] {n : ℕ} {u v : GroupOf n F}
def unipotent (u : GroupOf n F) : Prop :=
  (∀ i, u.val i i = 1) ∧ ∀ i j, j < i → u.val i j = 0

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

set_option maxHeartbeats 2400000 in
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


end SpLocal
/- Inlined finite coset summation lemmas from the verified module Conjectures.LanglandsBridges.BridgeV1SatakeConvolutionGenerators. -/

namespace SatakeGen
noncomputable section
open scoped Classical
variable {M : Type} [Group M] {D : Subgroup M}
variable {E : Type} [AddCommGroup E] [Module ℂ E]

def q (D : Subgroup M) (x : M) : M ⧸ D := x

theorem qr (a : M ⧸ D) : q D (Quotient.out a) = a := Quotient.out_eq a

theorem shift {x y : M} (h : q D x = q D y) : ∃ k ∈ D, y = x*k :=
  ⟨_, QuotientGroup.eq.mp h, (mul_inv_cancel_left x y).symm⟩

theorem qm (x : M) {k : M} (hk : k ∈ D) : q D (x*k) = q D x := by
  symm
  apply QuotientGroup.eq.mpr
  simpa using hk

def bi (D : Subgroup M) (f : M → ℂ) :=
  (∀ x, ∀ k ∈ D, f (k*x) = f x ∧ f (x*k) = f x) ∧
  (Function.support (fun a : M ⧸ D => f (Quotient.out a))).Finite

theorem same {f : M → ℂ} (hf : bi D f) {x y : M} (h : q D x = q D y) : f x = f y := by
  obtain ⟨k,hk,rfl⟩ := shift h
  exact (hf.1 x k hk).2.symm

def supp (D : Subgroup M) (f : M → ℂ) (hf : bi D f) := hf.2.toFinset

theorem mem {f : M → ℂ} (hf : bi D f) (x : M) : q D x ∈ supp D f hf ↔ f x ≠ 0 := by
  simp only [supp, Set.Finite.mem_toFinset, Function.mem_support, same hf (qr (q D x))]

def total (D : Subgroup M) (f : M → ℂ) (W : M → E) :=
  ∑ᶠ a : M ⧸ D, f (Quotient.out a) • W (Quotient.out a)

theorem restrictSum {I : Type} (A : Finset I) (p : I → M) (hi : Set.InjOn (fun i => q D (p i)) ↑A)
    {f : M → ℂ} (hf : bi D f) (hc : ∀ x, f x ≠ 0 → ∃ i ∈ A, q D (p i) = q D x)
    (W : M → E) (hw : ∀ x y, q D x = q D y → W x = W y) :
    total D f W = ∑ i ∈ A, f (p i) • W (p i) := by
  unfold total
  rw [finsum_eq_sum_of_support_subset _ (s := A.image (fun i => q D (p i))) (by
    intro a ha
    obtain ⟨i,hi',he⟩ := hc (Quotient.out a) (by
      intro h; exact ha (by simp [h]))
    exact Finset.mem_image.mpr ⟨i,hi',he.trans (qr a)⟩), Finset.sum_image hi]
  exact Finset.sum_congr rfl fun i _ => by rw [same hf (qr (q D (p i))), hw _ _ (qr (q D (p i)))]

theorem basic {f : M → ℂ} (hf : bi D f) (W : M → E) :
    total D f W = ∑ a ∈ supp D f hf, f (Quotient.out a) • W (Quotient.out a) := by
  apply finsum_eq_sum_of_support_subset
  intro a ha
  change a ∈ supp D f hf
  simp only [supp, Set.Finite.mem_toFinset, Function.mem_support]
  intro h
  exact ha (by change f (Quotient.out a) = 0 at h; simp [h])

theorem translate {f : M → ℂ} (hf : bi D f) {k : M} (hk : k ∈ D)
    (W : M → E) (hw : ∀ x y, q D x = q D y → W x = W y) :
    total D f (fun y => W (k*y)) = total D f W := by
  rw [basic hf, restrictSum (supp D f hf) (fun a => k * Quotient.out a) (D := D) (by
    intro i _ j _ h
    change k • q D (Quotient.out i) = k • q D (Quotient.out j) at h
    rw [qr,qr] at h
    simpa using congrArg (fun a : M ⧸ D => k⁻¹ • a) h) hf (by
      intro x hx
      refine ⟨_,(mem hf (k⁻¹*x)).mpr (by rw [(hf.1 _ _ (D.inv_mem hk)).1]; exact hx),?_⟩
      change k • q D (Quotient.out (q D (k⁻¹*x))) = q D x
      rw [qr]; change q D (k*(k⁻¹*x)) = _; rw [mul_inv_cancel_left]) W hw]
  exact Finset.sum_congr rfl fun i _ => by rw [(hf.1 _ k hk).1]

def cv (D : Subgroup M) (f g : M → ℂ) (x : M) :=
  ∑ᶠ a : M ⧸ D, f (Quotient.out a) * g ((Quotient.out a)⁻¹*x)

theorem cvsum {f : M → ℂ} (hf : bi D f) (g : M → ℂ) (x : M) :
    cv D f g x = ∑ a ∈ supp D f hf, f (Quotient.out a) * g ((Quotient.out a)⁻¹*x) :=
  basic hf (fun y => g (y⁻¹*x))

set_option maxHeartbeats 2400000 in
theorem cvbi {f g : M → ℂ} (hf : bi D f) (hg : bi D g) : bi D (cv D f g) := by
  constructor
  · intro x k hk
    constructor
    · have h := translate hf hk (fun y => g (y⁻¹*(k*x))) (by
        intro y z e
        obtain ⟨j,hj,rfl⟩ := shift e
        rw [mul_inv_rev, mul_assoc, (hg.1 _ _ (D.inv_mem hj)).1])
      simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] at h
      exact h.symm
    · unfold cv
      apply congrArg finsum
      funext a
      rw [← mul_assoc, (hg.1 _ k hk).2]
  · refine ((supp D f hf).finite_toSet.biUnion (fun a _ =>
      ((supp D g hg).finite_toSet.image (fun c => (Quotient.out a : M) • c)))).subset ?_
    intro c hc
    change cv D f g (Quotient.out c) ≠ 0 at hc
    rw [cvsum hf] at hc
    obtain ⟨a,ha,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    refine Set.mem_iUnion₂.mpr ⟨a,ha,_,(mem hg _).mpr (right_ne_zero_of_mul hn),?_⟩
    change q D (Quotient.out a * ((Quotient.out a)⁻¹ * Quotient.out c)) = c
    rw [mul_inv_cancel_left, qr]

set_option maxHeartbeats 2400000 in
theorem cvtotal {f g : M → ℂ} (hf : bi D f) (hg : bi D g)
    (W : M → E) (hw : ∀ x y, q D x = q D y → W x = W y) :
    total D (cv D f g) W = ∑ a ∈ supp D f hf, f (Quotient.out a) •
      total D g (fun y => W (Quotient.out a * y)) := by
  let C := supp D (cv D f g) (cvbi hf hg)
  let A := C ∪ (supp D f hf).biUnion (fun a => (supp D g hg).image (fun c => (Quotient.out a : M) • c))
  have hi : Set.InjOn (fun a : M ⧸ D => q D (Quotient.out a)) ↑A := by
    intro a _ c _ h; simpa only [qr] using h
  rw [restrictSum A Quotient.out hi (cvbi hf hg) (by
    intro x hx; exact ⟨_,Finset.mem_union_left _ ((mem (cvbi hf hg) x).mpr hx),qr _⟩) W hw]
  simp only [cvsum hf, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  let t : M := Quotient.out a
  have eq (c : M ⧸ D) : q D (t⁻¹ * Quotient.out c) = t⁻¹ • c := by
    change t⁻¹ • q D (Quotient.out c) = _
    rw [qr]
  have inj : Set.InjOn (fun c : M ⧸ D => q D (t⁻¹ * Quotient.out c)) ↑A := by
    intro i _ j _ h
    simp only [eq] at h
    simpa using congrArg (fun a : M ⧸ D => t • a) h
  have cov (x : M) (hx : g x ≠ 0) : ∃ i ∈ A, q D (t⁻¹ * Quotient.out i) = q D x := by
    refine ⟨t • q D x, Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨a,ha,Finset.mem_image.mpr ⟨_,(mem hg x).mpr hx,rfl⟩⟩), ?_⟩
    rw [eq, inv_smul_smul]
  rw [restrictSum A (fun c => t⁻¹ * Quotient.out c) inj hg cov (fun y => W (t*y)) (by
    intro x y h; exact hw _ _ (congrArg (fun c : M ⧸ D => t • c) h)), Finset.smul_sum]
  simp only [t, mul_inv_cancel_left]


end
end SatakeGen



noncomputable section
namespace SpLocal
open HahnSeries
open scoped Classical

variable {k : Type} [Field k] {n : ℕ}
abbrev O (k : Type) [Field k] := LaurentSeries.powerSeries_as_subring k
abbrev inc (k : Type) [Field k] := ofPowerSeries ℤ k
abbrev t (k : Type) [Field k] (d : ℤ) : LaurentSeries k := single d 1

lemma tm (d e : ℤ) : t k d * t k e = t k (d+e) := by
  rw [t,t,single_mul_single,mul_one]

set_option maxHeartbeats 2400000 in
lemma tmem {d : ℤ} : t k d ∈ O k ↔ 0 ≤ d := by
  have hx : inc k PowerSeries.X = t k 1 := PowerSeries.coe_X
  have pos (n : ℕ) : t k n ∈ O k := by
    refine ⟨PowerSeries.X ^ n,trivial,?_⟩
    change inc k (PowerSeries.X ^ n) = _
    rw [map_pow,hx]
    exact (RatFunc.single_one_eq_pow n).symm
  constructor
  · intro h
    by_contra! hn
    have hc := (O k).mul_mem (pos (-1-d).toNat) h
    rw [tm, Int.toNat_of_nonneg (by omega : 0 ≤ -1-d), sub_add_cancel] at hc
    obtain ⟨p,_,hp⟩ := hc
    have he : inc k (PowerSeries.X * p) = inc k 1 := by
      rw [map_mul,hx,show inc k p = t k (-1) from hp,tm,map_one]
      rfl
    have h1 := congrArg (PowerSeries.constantCoeff (R := k)) (ofPowerSeries_injective he)
    simp at h1
  · intro h
    simpa only [Int.toNat_of_nonneg h] using pos d.toNat

set_option maxHeartbeats 2400000 in
lemma reduce {x y : LaurentSeries k} (hx : x ∈ O k) (hy : y ∈ O k)
    {b : ℕ} (h : ∀ i : Fin b, x.coeff i.val = y.coeff i.val)
    {d : ℤ} (hd : 0 ≤ d + b) : t k d * (x - y) ∈ O k := by
  obtain ⟨p,_,rfl⟩ := hx
  obtain ⟨q,_,rfl⟩ := hy
  have div : PowerSeries.X ^ b ∣ p - q := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro i hi
    rw [map_sub,sub_eq_zero, ← ofPowerSeries_apply_coeff (Γ := ℤ),
      ← ofPowerSeries_apply_coeff (Γ := ℤ)]
    exact h ⟨i,hi⟩
  obtain ⟨w,hw⟩ := div
  change t k d * (inc k p - inc k q) ∈ _
  rw [← map_sub, hw, map_mul, map_pow, show inc k PowerSeries.X = t k 1 from PowerSeries.coe_X,
    show (t k 1)^b = t k b from (RatFunc.single_one_eq_pow b).symm, ← mul_assoc, tm]
  exact (O k).mul_mem (tmem.mpr hd) ⟨w,trivial,rfl⟩

abbrev LGroup (k : Type) [Field k] (n : ℕ) := GroupOf n (LaurentSeries k)
variable {G : Subgroup (LGroup k n)}
abbrev K (G : Subgroup (LGroup k n)) := ((Matrix.GeneralLinearGroup.map (O k).subtype).range).comap G.subtype
abbrev A (x : G) := x.val.val

lemma integral {x : G} (hx : x ∈ K G) (i j : Fin n) : A x i j ∈ O k := by
  obtain ⟨u,hu⟩ := hx
  change Matrix.GeneralLinearGroup.map (O k).subtype u = x.val at hu
  unfold A
  rw [← hu]
  exact (u.val i j).property

lemma integral_iff {x : G} (hx : ∀ i j, A x i j ∈ O k)
    (hy : ∀ i j, A x⁻¹ i j ∈ O k) : x ∈ K G := by
  let u := Matrix.of fun i j => (⟨A x i j, hx i j⟩ : O k)
  let v := Matrix.of fun i j => (⟨A x⁻¹ i j, hy i j⟩ : O k)
  have inj : Function.Injective (RingHom.mapMatrix (O k).subtype (m := Fin n)) := by
    intro a b ha
    exact Matrix.ext fun i j => Subtype.ext (congrArg (fun M => M i j) ha)
  have hu : (O k).subtype.mapMatrix u = x.val.val := rfl
  have hv : (O k).subtype.mapMatrix v = x.val.inv := rfl
  refine ⟨⟨u,v,inj ?_,inj ?_⟩,Units.ext rfl⟩
  · rw [map_mul,hu,hv,Units.val_inv,map_one]
  · rw [map_mul,hu,hv,Units.inv_val,map_one]

lemma prod (x y : G) : A (x*y) = A x * A y := rfl

abbrev tor (k : Type) [Field k] (a : Fin n → ℤ) := Matrix.diagonal fun i => t k (a i)

set_option maxHeartbeats 2400000 in
lemma near {a : Fin n → ℤ} {g : G} (hg : A g = tor k a) (hgi : A g⁻¹ = tor k (-a))
    {b : ℕ} (hb : ∀ i j, 0 ≤ -a i + a j + b)
    {x y : G} (hx : x ∈ K G) (hy : y ∈ K G)
    (h : ∀ i j, ∀ r : Fin b, (A x i j).coeff r.val = (A y i j).coeff r.val)
    (i j : Fin n) : A ((x*g)⁻¹*(y*g)) i j ∈ O k := by
  have he : A ((x*g)⁻¹ * (y*g)) =
      A g⁻¹ * (A x⁻¹ * (A y - A x)) * A g + 1 := by
    rw [mul_sub, mul_sub, sub_mul]
    simp only [← prod, mul_inv_rev, mul_assoc, inv_mul_cancel, one_mul]
    change _ = _ - (1 : Mat n (LaurentSeries k)) + 1
    rw [sub_add_cancel]
  rw [he, Matrix.add_apply]
  refine (O k).add_mem ?_ (integral (K G).one_mem i j)
  rw [hg,hgi,tor,tor,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.mul_apply,
    Finset.mul_sum,Finset.sum_mul]
  refine (O k).sum_mem fun r _ => ?_
  rw [Matrix.sub_apply,Pi.neg_apply]
  have z := reduce (integral hy r j) (integral hx r j) (fun v => (h r j v).symm) (hb i j)
  rw [← tm] at z
  convert (O k).mul_mem (integral ((K G).inv_mem hx) i r) z using 1
  ring

variable [Fintype k]
set_option maxHeartbeats 2400000 in
lemma finite_cell {a : Fin n → ℤ} {g : G} (hg : A g = tor k a) (hgi : A g⁻¹ = tor k (-a)) :
    Set.Finite { x : G ⧸ K G | ∃ u ∈ K G, ∃ v ∈ K G, x = QuotientGroup.mk (u * g * v) } := by
  obtain ⟨s,hs⟩ := (Set.finite_range (fun ij : Fin n × Fin n => a ij.1 - a ij.2)).bddAbove
  let b := s.toNat
  have hb (i j : Fin n) : 0 ≤ -a i + a j + b := by
    have : a i - a j ≤ s := hs (Set.mem_range_self (i,j))
    unfold b; omega
  let R := Fin n → Fin n → Fin b → k
  let code (u : K G) : R := fun i j r => (A u.val i j).coeff r.val
  let q (u : K G) : G ⧸ K G := QuotientGroup.mk (u.val * g)
  have det {x y : K G} (h : code x = code y) : q x = q y := by
    have he (i j : Fin n) (r : Fin b) :
        (A x.val i j).coeff r.val = (A y.val i j).coeff r.val :=
      congrFun (congrFun (congrFun h i) j) r
    apply QuotientGroup.eq.mpr
    refine integral_iff (near hg hgi hb x.property y.property he) ?_
    rw [mul_inv_rev,inv_inv]
    exact near hg hgi hb y.property x.property (fun i j r => (he i j r).symm)
  let rep (c : Set.range code) := Classical.choose c.property
  have rep_ok (c : Set.range code) : code (rep c) = c.val := Classical.choose_spec c.property
  refine (Set.finite_range (fun c : Set.range code => q (rep c))).subset ?_
  rintro _ ⟨u,hu,v,hv,rfl⟩
  let w : K G := ⟨u,hu⟩
  exact ⟨⟨code w,w,rfl⟩,(det (rep_ok ⟨code w,w,rfl⟩)).trans
    (QuotientGroup.eq.mpr (by change (u*g)⁻¹ * (u*g*v) ∈ _; rwa [inv_mul_cancel_left]))⟩

end SpLocal



noncomputable section
namespace SpLocal
open scoped Classical
open HahnSeries

abbrev Wt (m : ℕ) := Fin m → ℤ
variable {k : Type} [Field k] {m : ℕ}

def expand (μ : Wt m) (i : Fin (2*m)) : ℤ :=
  if h : i.val < m then μ ⟨i.val,h⟩ else -(μ ⟨2*m - 1 - i.val,by omega⟩)

def Dom (μ : Wt m) := (∀ i j, i ≤ j → μ j ≤ μ i) ∧ ∀ i, 0 ≤ μ i

set_option maxHeartbeats 2400000 in
lemma expand_antitone {μ : Wt m} (h : Dom μ) : Antitone (expand μ) := by
  intro i j hij
  unfold expand
  split_ifs with hj hi hi
  · exact h.1 _ _ hij
  · omega
  · exact le_trans (neg_nonpos.mpr (h.2 _)) (h.2 _)
  · exact neg_le_neg (h.1 _ _ (by simp only [Fin.le_def]; omega))

lemma expand_inj : Function.Injective (expand (m := m)) := by
  intro μ ν e
  funext i
  simpa [expand,i.isLt] using congrFun e (⟨i.val,by omega⟩ : Fin (2*m))

variable {n : ℕ} {G : Subgroup (LGroup k n)}

set_option maxHeartbeats 2400000 in
lemma in_gl {g x y z : G} {a : Wt n} (ha : A g = tor k a)
    (hx : x ∈ K G) (hy : y ∈ K G) (hz : z = x * g * y) :
    LFInfra.BruhatTits.Cartan (PowerSeries.X : PowerSeries k) z.val a := by
  let e := Matrix.GeneralLinearGroup.mapEquiv (Fin n) (LaurentSeries.powerSeriesEquivSubring k)
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  obtain ⟨u,rfl⟩ := e.surjective u
  obtain ⟨v,rfl⟩ := e.surjective v
  have h1 : A x = (algebraMap (PowerSeries k) (LaurentSeries k)).mapMatrix u.val :=
    congrArg Units.val hu.symm
  have h2 : A y = (algebraMap (PowerSeries k) (LaurentSeries k)).mapMatrix v.val :=
    congrArg Units.val hv.symm
  refine ⟨u,v,?_⟩
  change A z = _
  rw [hz,prod,prod,h1,h2,ha,tor,show algebraMap (PowerSeries k) (LaurentSeries k)
    PowerSeries.X = t k 1 from PowerSeries.coe_X]
  have ht : (fun i => t k (a i)) = (fun i => (t k 1) ^ a i) :=
    funext (fun i => RatFunc.single_zpow (a i))
  rw [ht]

lemma upper_closed {H : Subgroup (LGroup k n)} {x : H}
    (hx : x ∈ Subgroup.closure {x : H | unipotent x.val}) : unipotent x.val := by
  let U : Subgroup H :=
    { carrier := {g : H | unipotent g.val}
      mul_mem' := upper_mul
      one_mem' := upper_one
      inv_mem' := upper_inv }
  have he : Subgroup.closure {x : H | unipotent x.val} = U := Subgroup.closure_eq U
  rw [he] at hx
  exact hx

set_option maxHeartbeats 2400000 in
lemma upper_le {a b : Wt n} {x y u v : G}
    (hx : A x⁻¹ = tor k (-a)) (hy : A y = tor k b)
    (hu : unipotent u.val) (hv : unipotent v.val)
    (h : (QuotientGroup.mk (s := K G) (x*u)) = QuotientGroup.mk (y*v)) :
    a ≤ b := by
  intro i
  have z := integral (QuotientGroup.eq.mp h) i i
  rw [mul_inv_rev, mul_assoc,prod,prod,prod,hx,hy,tor,tor,Matrix.mul_apply,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at z
  · rw [Matrix.diagonal_mul, Matrix.diagonal_mul,
      show A u⁻¹ i i = 1 from (upper_inv hu).1 i,
      show A v i i = 1 from hv.1 i, one_mul, mul_one, tm, tmem, Pi.neg_apply, add_comm, ← sub_eq_add_neg] at z
    exact sub_nonneg.mp z
  · intro j _ hji
    rcases hji.lt_or_gt with hlt|hlt
    · rw [show A u⁻¹ i j = 0 from (upper_inv hu).2 _ _ hlt, zero_mul]
    · rw [Matrix.diagonal_mul,Matrix.diagonal_mul,show A v j i = 0 from hv.2 _ _ hlt,
        mul_zero,mul_zero,mul_zero]

section Split
variable {H : Subgroup (LGroup k (2*m))} {d : Wt m → H}
def radial (d : Wt m → H) (x : H) (μ : Wt m) :=
  Dom μ ∧ ∃ u ∈ K H, ∃ v ∈ K H, x = u * d μ * v

theorem radial_unique (hd : ∀ μ, A (d μ) = tor k (expand μ))
    {x : H} {μ ν : Wt m} (h : radial d x μ) (h' : radial d x ν) : μ = ν := by
  obtain ⟨ha,u,hu,v,hv,hx⟩ := h
  obtain ⟨hb,u',hu',v',hv',hx'⟩ := h'
  exact expand_inj (LFInfra.BruhatTits.cartan_unique PowerSeries.irreducible_X
    (expand_antitone ha) (expand_antitone hb)
    (in_gl (hd μ) hu hv hx) (in_gl (hd ν) hu' hv' hx'))

abbrev N (H : Subgroup (LGroup k (2*m))) := Subgroup.closure {g : H | unipotent g.val}
abbrev NO (H : Subgroup (LGroup k (2*m))) := (K H).comap (N H).subtype
abbrev UQ (H : Subgroup (LGroup k (2*m))) := N H ⧸ NO H
def row (d : Wt m → H) (p : Wt m × UQ H) : H ⧸ K H :=
   QuotientGroup.mk (d p.1 * (Quotient.out p.2).val)

theorem row_inj (hd : ∀ μ, A (d μ) = tor k (expand μ))
    (hi : ∀ μ, A (d μ)⁻¹ = tor k (-(expand μ))) : Function.Injective (row d) := by
  rintro ⟨μ,u⟩ ⟨ν,v⟩ h
  have hu := upper_closed (Quotient.out u).property
  have hv := upper_closed (Quotient.out v).property
  have he := expand_inj (le_antisymm (upper_le (hi μ) (hd ν) hu hv h)
    (upper_le (hi ν) (hd μ) hv hu h.symm))
  subst ν
  have z : (d μ * (Quotient.out u).val)⁻¹ * (d μ * (Quotient.out v).val) ∈ K H :=
    QuotientGroup.eq.mp h
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left] at z
  have e : (QuotientGroup.mk (s := NO H) (Quotient.out u)) =
      QuotientGroup.mk (Quotient.out v) := QuotientGroup.eq.mpr z
  exact congrArg (fun t => (μ,t)) ((Quotient.out_eq u).symm.trans (e.trans (Quotient.out_eq v)))

def Hecke (d : Wt m → H) (f : H → ℂ) :=
  (∀ u ∈ K H, ∀ v ∈ K H, ∀ g, f (u*g*v) = f g) ∧
  ∃ S : Finset (Wt m), ∀ g, f g ≠ 0 → ∃ μ ∈ S, radial d g μ

theorem bi_of_hecke [Fintype k] (hd : ∀ μ, A (d μ) = tor k (expand μ))
    (hi : ∀ μ, A (d μ)⁻¹ = tor k (-(expand μ))) {f : H → ℂ} (hf : Hecke d f) :
    SatakeGen.bi (K H) f := by
  refine ⟨fun x a ha => ⟨?_,?_⟩,?_⟩
  · simpa using hf.1 a ha 1 (K H).one_mem x
  · simpa using hf.1 1 (K H).one_mem a ha x
  · obtain ⟨S,hS⟩ := hf.2
    refine (S.finite_toSet.biUnion fun μ _ => finite_cell (hd μ) (hi μ)).subset ?_
    intro x hx
    obtain ⟨μ,hμ,_,u,hu,v,hv,e⟩ := hS (Quotient.out x) hx
    exact Set.mem_iUnion₂.mpr ⟨μ,hμ,u,hu,v,hv,(Quotient.out_eq x).symm.trans
      (congrArg (fun r : H => (QuotientGroup.mk r : H ⧸ K H)) e)⟩

def coeff (d : Wt m → H) (δ : Wt m → ℂ) (f : H → ℂ) (μ : Wt m) :=
  δ μ * (∑' u : UQ H, f (d μ * (Quotient.out u).val))

theorem finite_pairs (hd : ∀ μ, A (d μ) = tor k (expand μ))
    (hi : ∀ μ, A (d μ)⁻¹ = tor k (-(expand μ))) {f : H → ℂ}
    (hf : SatakeGen.bi (K H) f) :
    Set.Finite {p : Wt m × UQ H | f (d p.1 * (Quotient.out p.2).val) ≠ 0} := by
  refine (hf.2.preimage (row_inj hd hi).injOn).subset ?_
  intro p hp
  change f (Quotient.out (row d p)) ≠ 0
  have he : SatakeGen.q (K H) (Quotient.out (row d p)) = SatakeGen.q (K H) (d p.1 * (Quotient.out p.2).val) := SatakeGen.qr _
  exact fun h => hp ((SatakeGen.same hf he).symm.trans h)

theorem coeff_finite [Fintype k] (hd : ∀ μ, A (d μ) = tor k (expand μ))
    (hi : ∀ μ, A (d μ)⁻¹ = tor k (-(expand μ)))
    (δ : Wt m → ℂ) {f : H → ℂ} (hf : Hecke d f) :
    Set.Finite {μ | coeff d δ f μ ≠ 0} := by
  refine ((finite_pairs hd hi (bi_of_hecke hd hi hf)).image Prod.fst).subset ?_
  intro μ h
  by_contra hn
  have hz (u : UQ H) : f (d μ * (Quotient.out u).val) = 0 := by
    by_contra hne
    exact hn ⟨(μ,u),hne,rfl⟩
  exact h (by simp [coeff,hz])

end Split
end SpLocal

end
end

noncomputable section
namespace SpLocal
open scoped Classical
open SatakeGen
variable {k : Type} [Field k] {m : ℕ}
    {H : Subgroup (LGroup k (2*m))} {d : Wt m → H} {f g : H → ℂ}

def CartanExists (d : Wt m → H) := ∀ x, ∃ μ, radial d x μ

lemma hecke_of_bi (hc : CartanExists d) (hf : bi (K H) f) : Hecke d f := by
  choose c h using hc
  refine ⟨?_, (supp (K H) f hf).image (fun a => c (Quotient.out a)), ?_⟩
  · intro u hu v hv x
    rw [(hf.1 _ v hv).2, (hf.1 _ u hu).1]
  intro x hx
  let a := q (K H) x
  have ha : a ∈ supp (K H) f hf := (SatakeGen.mem hf x).mpr hx
  refine ⟨c (Quotient.out a),Finset.mem_image.mpr ⟨a,ha,rfl⟩,?_⟩
  obtain ⟨hμ,u,hu,v,hv,he⟩ := h (Quotient.out a)
  obtain ⟨w,hw,e⟩ := shift (show q (K H) (Quotient.out a) = q (K H) x from qr a)
  refine ⟨hμ,u,hu,v*w,(K H).mul_mem hv hw,?_⟩
  exact e.trans ((congrArg (· * w) he).trans (mul_assoc _ _ _))

def convolution (D : Subgroup H) (f g : H → ℂ) (x : H) :=
  ∑' a : H ⧸ D, f (Quotient.out a) * g ((Quotient.out a)⁻¹ * x)

lemma conv_eq (hf : bi (K H) f) (g : H → ℂ) :
    convolution (K H) f g = cv (K H) f g := by
  funext x
  apply tsum_eq_finsum
  exact hf.2.subset fun _ h => left_ne_zero_of_mul h

theorem conv_closed [Fintype k] (hd : ∀ μ, A (d μ) = tor k (expand μ))
    (hi : ∀ μ, A (d μ)⁻¹ = tor k (-(expand μ))) (hc : CartanExists d)
    (hf : Hecke d f) (hg : Hecke d g) : Hecke d (convolution (K H) f g) := by
  have h1 := bi_of_hecke hd hi hf
  have h2 := bi_of_hecke hd hi hg
  rw [conv_eq h1]
  exact hecke_of_bi hc (cvbi h1 h2)

def action (D : Subgroup H) (f φ : H → ℂ) (x : H) :=
  ∑' a : H ⧸ D, f (Quotient.out a) * φ (x * Quotient.out a)

def Bifn (D : Subgroup H) (φ : H → ℂ) : Prop :=
  ∀ u ∈ D, ∀ v ∈ D, ∀ x, φ (u*x*v) = φ x

lemma unique_spherical (hc : CartanExists d) {φ ψ : H → ℂ}
    (hφ : Bifn (K H) φ) (hψ : Bifn (K H) ψ)
    {P : ℂ} (hn : P ≠ 0) {M : Wt m → ℂ}
    (eφ : ∀ μ, Dom μ → φ (d μ) * P = M μ)
    (eψ : ∀ μ, Dom μ → ψ (d μ) * P = M μ) :
    φ = ψ := by
  funext x
  obtain ⟨μ,hμ,u,hu,v,hv,hx⟩ := hc x
  rw [hx, hφ _ hu _ hv, hψ _ hu _ hv]
  exact mul_right_cancel₀ hn ((eφ μ hμ).trans (eψ μ hμ).symm)

lemma poincare_ne {W : Type} [Fintype W] [Nonempty W] {q : ℕ} (hq : 0 < q) (len : W → ℕ) :
    ∑ w, ((q : ℂ)⁻¹) ^ len w ≠ 0 := by
  have h : 0 < ∑ w, ((q : ℝ)⁻¹) ^ len w := Finset.sum_pos (by intros; positivity) Finset.univ_nonempty
  have h' := Complex.ofReal_ne_zero.mpr h.ne'
  simpa only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_natCast] using h'

def Ih (d : Wt m → H) := Function.Surjective (row d)

lemma weight_product {μ ν : Wt m} (hd : ∀ μ, A (d μ) = tor k (expand μ)) :
    d μ * d ν = d (μ + ν) := by
  apply Subtype.ext
  apply Units.ext
  change A (d μ * d ν) = A (d (μ + ν))
  rw [prod, hd, hd, hd, tor, tor, tor, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rw [tm]
  unfold expand
  split <;> simp [add_comm]

set_option maxHeartbeats 2400000 in
lemma unip_shift (hd : ∀ μ, A (d μ) = tor k (expand μ))
    (hi : ∀ μ, A (d μ)⁻¹ = tor k (-(expand μ))) (ν : Wt m) (u : N H) :
    (d ν)⁻¹ * u.val * d ν ∈ N H := by
  apply Subgroup.subset_closure
  have hu := upper_closed u.property
  have he (i j) : A ((d ν)⁻¹ * u.val * d ν) i j =
      t k (-expand ν i) * A u.val i j * t k (expand ν j) := by
    rw [prod,prod,hi,hd,tor,tor, Matrix.mul_diagonal,Matrix.diagonal_mul,Pi.neg_apply]
  constructor
  · intro i
    change A ((d ν)⁻¹ * u.val * d ν) i i = 1
    rw [he,show A u.val i i = 1 from hu.1 i,mul_one,tm,neg_add_cancel]
    rfl
  · intro i j h
    change A ((d ν)⁻¹ * u.val * d ν) i j = 0
    rw [he,show A u.val i j = 0 from hu.2 _ _ h,mul_zero,zero_mul]

def wt (ih : Ih d) (x : H) := (Classical.choose (ih (q (K H) x))).1

lemma wt_q (ih : Ih d) {x y : H} (h : q (K H) x = q (K H) y) : wt ih x = wt ih y := by
  exact congrArg (fun a : H ⧸ K H => (Classical.choose (ih a)).1) h

lemma wt_rep (ih : Ih d) (x : H) :
    ∃ u : N H, q (K H) (d (wt ih x) * u.val) = q (K H) x :=
  ⟨Quotient.out (Classical.choose (ih (q (K H) x))).2, Classical.choose_spec (ih (q (K H) x))⟩

lemma wt_exact (hd : ∀ μ, A (d μ) = tor k (expand μ))
    (hi : ∀ μ, A (d μ)⁻¹ = tor k (-(expand μ)))
    (ih : Ih d) (μ : Wt m) (u : N H) : wt ih (d μ * u.val) = μ := by
  obtain ⟨v,h⟩ := wt_rep ih (d μ * u.val)
  have hu := upper_closed u.property
  have hv := upper_closed v.property
  exact expand_inj (le_antisymm (upper_le (hi _) (hd μ) hv hu h)
    (upper_le (hi μ) (hd _) hu hv h.symm))

lemma wt_add (hd : ∀ μ, A (d μ) = tor k (expand μ))
    (hi : ∀ μ, A (d μ)⁻¹ = tor k (-(expand μ)))
    (ih : Ih d) (μ : Wt m) (u : N H) (x : H) :
    wt ih (d μ * u.val * x) = μ + wt ih x := by
  obtain ⟨v,h⟩ := wt_rep ih x
  have he : q (K H) (d μ * u.val * (d (wt ih x) * v.val)) = q (K H) (d μ * u.val * x) :=
    congrArg (fun c : H ⧸ K H => (d μ * u.val) • c) h
  let w : N H := ⟨_,(N H).mul_mem (unip_shift hd hi (wt ih x) u) v.property⟩
  rw [← wt_q ih he]
  have hh : d μ * u.val * (d (wt ih x) * v.val) = d (μ + wt ih x) * w.val := by
    rw [← weight_product hd]
    dsimp [w]
    group
  rw [hh,wt_exact hd hi]

end SpLocal

end

noncomputable section
namespace SpLocal
open scoped Classical
open SatakeGen
variable {k : Type} [Field k] {m : ℕ}
    {H : Subgroup (LGroup k (2*m))} {d : Wt m → H} {f g : H → ℂ}

def mon (z : Fin m → ℂˣ) (μ : Wt m) : ℂ := ∏ i, (z i : ℂ) ^ μ i
def δ (k : Type) [Field k] [Fintype k] (μ : Wt m) : ℂ :=
    (Fintype.card k : ℂ) ^ (-(∑ i : Fin m, ((m - i.val : ℕ) : ℤ) * μ i))
def ev [Fintype k] (d : Wt m → H) (f : H → ℂ) (z : Fin m → ℂˣ) :=
    ∑' μ : Wt m, coeff d (δ k) f μ * mon z μ

lemma δ_add [Fintype k] (μ ν : Wt m) : δ k (μ + ν) = δ k μ * δ k ν := by
  have hn : (Fintype.card k : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := k)).ne'
  simp only [δ,Pi.add_apply,mul_add, Finset.sum_add_distrib, neg_add, zpow_add₀ hn]

lemma mon_add (z : Fin m → ℂˣ) (μ ν : Wt m) : mon z (μ + ν) = mon z μ * mon z ν := by
  simp only [mon,Pi.add_apply,zpow_add₀ (Units.ne_zero _),Finset.prod_mul_distrib]

variable [Fintype k]
def ch (ih : Ih d) (z : Fin m → ℂˣ) (x : H) : ℂ := δ k (wt ih x) * mon z (wt ih x)

set_option maxHeartbeats 2400000 in
/-- Iwasawa decomposition gives the transform by summing over integral cosets. -/
lemma ev_total (hd : ∀ μ, A (d μ) = tor k (expand μ))
    (hi : ∀ μ, A (d μ)⁻¹ = tor k (-(expand μ)))
    (ih : Ih d) (hf : bi (K H) f) (z : Fin m → ℂˣ) :
    ev d f z = total (K H) f (ch ih z) := by
  let p := fun a : Wt m × UQ H => f (d a.1 * (Quotient.out a.2).val) * (δ k a.1 * mon z a.1)
  have hp : Summable p := by
    apply summable_of_hasFiniteSupport
    exact (finite_pairs hd hi hf).subset fun _ h => left_ne_zero_of_mul h
  trans ∑' a, p a
  · rw [hp.tsum_prod]
    apply tsum_congr
    intro μ
    unfold coeff
    rw [← tsum_mul_left,← tsum_mul_right]
    apply tsum_congr
    intro a
    dsimp [p]
    ring
  · have ht : (∑' a : H ⧸ K H, f a.out * ch ih z a.out) = total (K H) f (ch ih z) := by
      apply tsum_eq_finsum
      exact hf.2.subset fun _ h => left_ne_zero_of_mul h
    let e := Equiv.ofBijective (row d) ⟨row_inj hd hi,ih⟩
    rw [← ht,← e.tsum_eq]
    apply tsum_congr
    rintro ⟨μ,u⟩
    have he : q (K H) (Quotient.out (e (μ,u))) = q (K H) (d μ * (Quotient.out u).val) := qr _
    dsimp only [p,ch]
    rw [same hf he,wt_q ih he,wt_exact hd hi]

set_option maxHeartbeats 2400000 in
/-- The group-theoretic step only needs Iwasawa coverage, not the Cartan theorem. -/
theorem ev_conv (hd : ∀ μ, A (d μ) = tor k (expand μ))
    (hi : ∀ μ, A (d μ)⁻¹ = tor k (-(expand μ)))
    (ih : Ih d) (hf : Hecke d f) (hg : Hecke d g) (z : Fin m → ℂˣ) :
    ev d (convolution (K H) f g) z = ev d f z * ev d g z := by
  have bf := bi_of_hecke hd hi hf
  have bg := bi_of_hecke hd hi hg
  have r : ∀ x y, q (K H) x = q (K H) y → ch ih z x = ch ih z y :=
    fun x y h => by simp only [ch,wt_q ih h]
  rw [conv_eq bf,ev_total hd hi ih (cvbi bf bg),ev_total hd hi ih bf,ev_total hd hi ih bg,
    cvtotal bf bg _ r,basic bf, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨u,h⟩ := wt_rep ih a.out
  obtain ⟨l,hl,he⟩ := shift h
  have he' : a.out = d (wt ih a.out) * u.val * l := he
  have ht : total (K H) g (fun y => ch ih z (a.out * y)) =
      ch ih z a.out * total (K H) g (ch ih z) := by
    conv_lhs => arg 3; ext y; rw [he',mul_assoc]
    rw [translate bg hl (fun y => ch ih z (d (wt ih a.out) * u.val * y)) (fun x y hy =>
      r _ _ (congrArg (fun v : H ⧸ K H => (d (wt ih a.out) * u.val) • v) hy))]
    rw [basic bg,basic bg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [ch,wt_add hd hi, δ_add,mon_add,smul_eq_mul]
    ring
  rw [ht,smul_eq_mul,smul_eq_mul,mul_assoc]

end SpLocal

end



noncomputable section
namespace SpLocal
open scoped Classical
open Matrix hiding mul_inv_rev
variable {k : Type} [Field k] {n r : ℕ}

def MinorBound (M : Mat n (LaurentSeries k)) (r : ℕ) (s : ℤ) : Prop :=
  ∀ i j : Fin r → Fin n, t k (-s) * (M.submatrix i j).det ∈ O k

set_option maxHeartbeats 2400000 in
lemma minor_left {M B : Mat n (LaurentSeries k)} {s : ℤ}
    (hb : ∀ i j, B i j ∈ O k) (h : MinorBound M r s) :
    MinorBound (B*M) r s := by
  intro i j
  let f := fun (a : Fin r) (l : Fin n) => B (i a) l • (fun b => M l (j b))
  have e : (B*M).submatrix i j = Matrix.of (fun a => ∑ l, f a l) := by
    ext a b
    simp [Matrix.mul_apply, f, Finset.sum_apply]
  let D := (detRowAlternating (R := LaurentSeries k) (n := Fin r)).toMultilinearMap
  rw [e]
  change t k (-s) * D (fun a => ∑ l, f a l) ∈ _
  rw [D.map_sum f,Finset.mul_sum]
  refine (O k).sum_mem fun w _ => ?_
  rw [show (fun a => f a (w a)) = (fun a => B (i a) (w a) • (M.submatrix w j) a) from rfl,
    D.map_smul_univ (fun a => B (i a) (w a)) (M.submatrix w j), smul_eq_mul, mul_left_comm]
  exact (O k).mul_mem ((O k).prod_mem (fun a _ => hb _ _)) (h w j)

lemma minor_trans {M : Mat n (LaurentSeries k)} {s : ℤ}
    (h : MinorBound M r s) : MinorBound M.transpose r s := by
  intro i j
  rw [← transpose_submatrix,det_transpose]
  exact h j i

lemma minor_mul {M B C : Mat n (LaurentSeries k)} {s : ℤ}
    (hb : ∀ i j, B i j ∈ O k) (hc : ∀ i j, C i j ∈ O k) (h : MinorBound M r s) :
    MinorBound (B*M*C) r s := by
  have h' := minor_left (B := C.transpose) (fun i j => hc j i) (minor_trans (minor_left hb h))
  rw [← transpose_mul] at h'
  simpa using minor_trans h'

lemma tp (a : Wt r) : (∏ i, t k (a i)) = t k (∑ i, a i) := by
  suffices ∀ s : Finset (Fin r), (∏ i ∈ s, t k (a i)) = t k (∑ i ∈ s, a i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.prod_empty];rfl
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,ih,tm]

set_option maxHeartbeats 2400000 in
lemma int_pre {a : Wt n} (ha : Monotone a) (hr : r ≤ n) {u : Fin r → Fin n}
    (hu : Function.Injective u) :
    ∑ i, a (Fin.castLE hr i) ≤ ∑ i, a (u i) := by
  have hm := (Tuple.monotone_sort u).strictMono_of_injective (hu.comp (Tuple.sort u).injective)
  rw [← Equiv.sum_comp (Tuple.sort u) (fun i => a (u i))]
  refine Finset.sum_le_sum fun i _ => ha ?_
  change i.val ≤ ((u ∘ Tuple.sort u) i).val
  induction r with
  | zero => exact Fin.elim0 i
  | succ r =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have h : ((u ∘ Tuple.sort u) i.castSucc).val < ((u ∘ Tuple.sort u) i.succ).val :=
        hm Fin.castSucc_lt_succ
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Finset.mem_univ _)) h)

set_option maxHeartbeats 2400000 in
lemma minor_tor {a : Wt n} (ha : Monotone a) (hr : r ≤ n) :
    MinorBound (tor k a) r (∑ i, a (Fin.castLE hr i)) := by
  intro i j
  by_cases hi : Function.Injective i
  · have e : (tor k a).submatrix i j =
        tor k (a ∘ i) * (1 : Mat n (LaurentSeries k)).submatrix i j := by
      ext b c
      simp [tor,diagonal_apply,diagonal_mul,Matrix.one_apply]
    rw [e,det_mul,tor,det_diagonal,tp,← mul_assoc,tm]
    refine (O k).mul_mem (tmem.mpr ?_) ?_
    · rw [add_comm,← sub_eq_add_neg]
      exact sub_nonneg.mpr (int_pre ha hr hi)
    let U := (1 : Mat n (O k)).submatrix i j
    have hU : (O k).subtype.mapMatrix U = (1 : Mat n (LaurentSeries k)).submatrix i j := by
      apply Matrix.ext
      intro b c
      change (O k).subtype ((1 : Mat n (O k)) (i b) (j c)) = (1 : Mat n (LaurentSeries k)) (i b) (j c)
      by_cases he : i b = j c <;> simp [Matrix.one_apply,he]
    rw [← hU,← RingHom.map_det]
    exact U.det.property
  · obtain ⟨x,y,he,hxy⟩ := Function.not_injective_iff.mp hi
    rw [det_zero_of_row_eq hxy (by ext l; simp [he]),mul_zero]
    exact (O k).zero_mem

variable {m : ℕ} {H : Subgroup (SpLocal.LGroup k (2*m))} {d : Wt m → H}

def pre (μ : Wt m) {r : ℕ} (hr : r ≤ m) := ∑ i, μ (Fin.castLE hr i)

lemma pre_neg (μ : Wt m) (hr : r ≤ m) (hr' : r ≤ 2*m) :
    (∑ i, (-expand μ) (Fin.castLE hr' i)) = -pre μ hr := by
  rw [pre, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h : i.val < m := i.isLt.trans_le hr
  simp [expand, h, Fin.castLE]

set_option maxHeartbeats 2400000 in
lemma dominated (hi : ∀ μ, A (d μ)⁻¹ = tor k (-(expand μ)))
    {μ ν : Wt m} (u : N H) (h : radial d (d μ * u.val) ν) (hr : r ≤ m) :
    pre μ hr ≤ pre ν hr := by
  have hr' : r ≤ 2*m := by omega
  obtain ⟨hν,x,hx,y,hy,he⟩ := h
  have hm : Monotone (-expand ν) := fun _ _ hij => neg_le_neg (expand_antitone hν hij)
  have hmin := minor_tor (k := k) hm hr'
  rw [pre_neg ν hr hr'] at hmin
  have hb : MinorBound (A (d μ * u.val)⁻¹) r (-pre ν hr) := by
    rw [he,mul_inv_rev,mul_inv_rev,← mul_assoc,prod,prod,hi]
    exact minor_mul (integral ((K H).inv_mem hy)) (integral ((K H).inv_mem hx)) hmin
  let b := Fin.castLE hr'
  have z := hb b b
  rw [mul_inv_rev,prod,hi] at z
  have hu := upper_inv (upper_closed u.property)
  have ht : ((A u.val⁻¹ * tor k (-expand μ)).submatrix b b).IsUpperTriangular := by
    intro i j hij
    change (A u.val⁻¹ * tor k (-expand μ)) (b i) (b j) = 0
    rw [tor,Matrix.mul_diagonal,show A u.val⁻¹ (b i) (b j) = 0 from hu.2 _ _ hij, zero_mul]
  have hd (i : Fin r) : ((A u.val⁻¹ * tor k (-expand μ)).submatrix b b) i i =
      t k ((-expand μ) (Fin.castLE hr' i)) := by
    rw [submatrix_apply,tor,Matrix.mul_diagonal,
      show A u.val⁻¹ (b i) (b i) = 1 from hu.1 _, one_mul] <;> rfl
  rw [Matrix.det_of_isUpperTriangular ht,Finset.prod_congr (rfl : (Finset.univ : Finset (Fin r)) = Finset.univ) (fun i _ => hd i)] at z
  have hp := tp (k := k) (fun i : Fin r => (-expand μ) (Fin.castLE hr' i))
  rw [hp,pre_neg μ hr hr',tm,tmem] at z
  omega

end SpLocal
end


noncomputable section
namespace SpLocal
open scoped Classical
open SatakeGen
variable {k : Type} [Field k] {m : ℕ}
    {H : Subgroup (LGroup k (2*m))} {d : Wt m → H} {f g : H → ℂ}

def height (μ : Wt m) := ∑ i : Fin m, pre μ i.isLt

theorem pre_ext {μ ν : Wt m} (h : ∀ r, ∀ hr : r ≤ m, pre μ hr = pre ν hr) : μ = ν := by
  funext i
  have ha := h (i.val + 1) i.isLt
  unfold pre at ha
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (fun j => ν (Fin.castLE i.isLt j))] at ha
  exact add_left_cancel ((congrArg (· + μ i) (h i.val (Nat.le_of_lt i.isLt))).symm.trans ha)

lemma height_eq {μ ν : Wt m} (h : ∀ r, ∀ hr : r ≤ m, pre μ hr ≤ pre ν hr)
    (le : height ν ≤ height μ) : μ = ν := by
  apply pre_ext
  rintro (_|r) hr
  · simp [pre]
  by_contra hn
  have ht : height μ < height ν :=
    Finset.sum_lt_sum (fun i _ => h _ i.isLt)
      ⟨⟨r,hr⟩,Finset.mem_univ _,lt_of_le_of_ne (h _ hr) hn⟩
  exact (not_lt_of_ge le) ht

lemma hecke_sub (hf : Hecke d f) (hg : Hecke d g) : Hecke d (f - g) := by
  obtain ⟨S,hS⟩ := hf.2
  obtain ⟨T,hT⟩ := hg.2
  refine ⟨fun a ha b hb x => by simp only [Pi.sub_apply,hf.1 _ ha _ hb,hg.1 _ ha _ hb],S ∪ T,?_⟩
  intro x hx
  by_cases h : f x = 0
  · obtain ⟨ν,hν,hx'⟩ := hT x (by intro hz; exact hx (by simp [h,hz]))
    exact ⟨ν,Finset.mem_union_right _ hν,hx'⟩
  · obtain ⟨ν,hν,hx'⟩ := hS x h
    exact ⟨ν,Finset.mem_union_left _ hν,hx'⟩

set_option maxHeartbeats 2400000 in
lemma extreme_weight (hd : ∀ μ, A (d μ) = tor k (expand μ)) (hf : Hecke d f) (hne : f ≠ 0) :
    ∃ μ, Dom μ ∧ f (d μ) ≠ 0 ∧ ∀ ν, Dom ν → f (d ν) ≠ 0 → height ν ≤ height μ := by
  obtain ⟨S,hS⟩ := hf.2
  let T := S.filter fun μ => Dom μ ∧ f (d μ) ≠ 0
  have hm (x : H) (hx : f x ≠ 0) : ∃ μ ∈ T, radial d x μ := by
    obtain ⟨μ,hμ,hdom,u,hu,v,hv,he⟩ := hS x hx
    rw [he,hf.1 _ hu _ hv] at hx
    exact ⟨μ,Finset.mem_filter.mpr ⟨hμ,hdom,hx⟩,hdom,u,hu,v,hv,he⟩
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hne
  obtain ⟨μ,hμ,_⟩ := hm x hx
  obtain ⟨μ,hμ,hmax⟩ := Finset.exists_max_image T height ⟨μ,hμ⟩
  obtain ⟨hdom,hfμ⟩ := (Finset.mem_filter.mp hμ).2
  refine ⟨μ,hdom,hfμ,?_⟩
  intro ν hν hfν
  obtain ⟨τ,hτ,hx'⟩ := hm (d ν) hfν
  have he : radial d (d ν) ν := ⟨hν,1,(K H).one_mem,1,(K H).one_mem,by simp⟩
  rw [radial_unique hd he hx']
  exact hmax τ hτ

variable [Fintype k]

lemma finite_row (hd : ∀ μ, A (d μ) = tor k (expand μ))
    (hi : ∀ μ, A (d μ)⁻¹ = tor k (-(expand μ)))
    (hf : Hecke d f) (μ : Wt m) :
    (Function.support (fun u : UQ H => f (d μ * (Quotient.out u).val))).Finite := by
  let w : UQ H → Wt m × UQ H := fun u => (μ,u)
  have hw : Function.Injective w := fun _ _ he => congrArg Prod.snd he
  exact (finite_pairs hd hi (bi_of_hecke hd hi hf)).preimage hw.injOn

set_option maxHeartbeats 2400000 in
lemma coeff_ne (hd : ∀ μ, A (d μ) = tor k (expand μ))
    (hi : ∀ μ, A (d μ)⁻¹ = tor k (-(expand μ)))
    (hf : Hecke d f) (hne : f ≠ 0) :
    ∃ μ, Dom μ ∧ coeff d (δ k) f μ ≠ 0 := by
  obtain ⟨μ,hμ,hfμ,hmax⟩ := extreme_weight hd hf hne
  refine ⟨μ,hμ,mul_ne_zero (zpow_ne_zero _ (by exact_mod_cast (Fintype.card_pos (α := k)).ne')) ?_⟩
  let S := (finite_row hd hi hf μ).toFinset
  have memS (u : UQ H) : u ∈ S ↔ f (d μ * (Quotient.out u).val) ≠ 0 :=
    Set.Finite.mem_toFinset _
  have ne : S.Nonempty := by
    let a := q (NO H) (1 : N H)
    have he : (Quotient.out a).val ∈ K H := by
      have h := QuotientGroup.eq.mp (show q (NO H) 1 = q (NO H) (Quotient.out a) from (qr a).symm)
      rw [inv_one,one_mul] at h
      exact h
    exact ⟨a,(memS a).mpr (by rw [((bi_of_hecke hd hi hf).1 _ _ he).2];exact hfμ)⟩
  have same_val (u : UQ H) (hu : u ∈ S) : f (d μ * (Quotient.out u).val) = f (d μ) := by
    obtain ⟨T,hT⟩ := hf.2
    have hne' := (memS u).mp hu
    obtain ⟨ν,_,hr⟩ := hT _ hne'
    have hdom := hr.1
    have hle := fun (r : ℕ) (l : r ≤ m) => dominated hi (Quotient.out u) hr l
    obtain ⟨_,x,hx,y,hy,e⟩ := hr
    rw [e,hf.1 _ hx _ hy] at hne' ⊢
    exact congrArg (fun b => f (d b)) (height_eq hle (hmax ν hdom hne')).symm
  rw [tsum_eq_sum (s := S) (fun u hu => not_ne_iff.mp (mt (memS u).mpr hu)),
      Finset.sum_congr rfl same_val,Finset.sum_const,nsmul_eq_mul]
  exact mul_ne_zero (by exact_mod_cast (Finset.card_pos.mpr ne).ne') hfμ

theorem coeff_injective (hd : ∀ μ, A (d μ) = tor k (expand μ))
    (hi : ∀ μ, A (d μ)⁻¹ = tor k (-(expand μ)))
    (hf : Hecke d f) (hg : Hecke d g)
    (h : ∀ μ, Dom μ → coeff d (δ k) f μ = coeff d (δ k) g μ) : f = g := by
  by_contra hne
  obtain ⟨μ,hμ,hn⟩ := coeff_ne hd hi (hecke_sub hf hg) (sub_ne_zero.mpr hne)
  apply hn
  simp only [coeff,Pi.sub_apply]
  rw [Summable.tsum_sub (summable_of_hasFiniteSupport (finite_row hd hi hf μ))
    (summable_of_hasFiniteSupport (finite_row hd hi hg μ)), mul_sub]
  exact sub_eq_zero.mpr (h μ hμ)

end SpLocal
end
/- Unconditional consequences for the precise local groups in the task.
   The second theorem explicitly isolates the remaining hypotheses. -/

namespace SpResults

theorem localFacts :
∀ (k : Type) [Field k] [Fintype k] (m : ℕ), 1 ≤ m →
let F := LaurentSeries k
let O : Subring F := LaurentSeries.powerSeries_as_subring k
let J : Matrix (Fin (2 * m)) (Fin (2 * m)) F :=
  Matrix.of fun i j => if i.1 + j.1 + 1 = 2 * m then (if i.1 < m then (1 : F) else -1) else 0
let G : Subgroup (Matrix.GeneralLinearGroup (Fin (2 * m)) F) :=
  Subgroup.closure { g | g.val.transpose * J * g.val = J }
let K : Subgroup G := ((Matrix.GeneralLinearGroup.map O.subtype).range).comap G.subtype
let N : Subgroup G := Subgroup.closure { g : G | (∀ i : Fin (2 * m), g.1.val i i = 1) ∧ (∀ i j : Fin (2 * m), j < i → g.1.val i j = 0) }
let N_O : Subgroup N := K.comap N.subtype
let diagPow : (Fin m → ℤ) → G := fun μ =>
  let expAt : Fin (2 * m) → ℤ := fun i =>
    if h : i.1 < m then μ ⟨i.1, h⟩ else -(μ ⟨2 * m - 1 - i.1, by omega⟩)
  ⟨Units.mk
    (Matrix.diagonal (fun i : Fin (2 * m) => (HahnSeries.single (expAt i) (1 : k) : F)))
    (Matrix.diagonal (fun i : Fin (2 * m) => (HahnSeries.single (-(expAt i)) (1 : k) : F)))
    (by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one
      ext i
      rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]
      rfl)
    (by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one
      ext i
      rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]
      rfl),
   Subgroup.subset_closure (by
     apply Matrix.ext
     intro i j
     change ((Matrix.diagonal (fun r : Fin (2 * m) => (HahnSeries.single (expAt r) (1 : k) : F))).transpose * J *
       Matrix.diagonal (fun r : Fin (2 * m) => (HahnSeries.single (expAt r) (1 : k) : F))) i j = J i j
     rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
     by_cases hij : i.1 + j.1 + 1 = 2 * m
     · have hsum : expAt i + expAt j = 0 := by
         by_cases hi : i.1 < m
         · have hj : ¬ j.1 < m := by omega
           have hidx : (⟨2 * m - 1 - j.1, by omega⟩ : Fin m) = ⟨i.1, hi⟩ := by apply Fin.ext; dsimp only; omega
           simp [expAt, hi, hj, hidx]
         · have hj : j.1 < m := by omega
           have hidx : (⟨2 * m - 1 - i.1, by omega⟩ : Fin m) = ⟨j.1, hj⟩ := by apply Fin.ext; dsimp only; omega
           simp [expAt, hi, hj, hidx]
       have hprod : (HahnSeries.single (expAt i) (1 : k) : F) * (HahnSeries.single (expAt j) (1 : k) : F) = 1 := by
         rw [HahnSeries.single_mul_single, hsum, mul_one]; rfl
       calc
         (HahnSeries.single (expAt i) (1 : k) : F) * J i j * (HahnSeries.single (expAt j) (1 : k) : F)
             = ((HahnSeries.single (expAt i) (1 : k) : F) * (HahnSeries.single (expAt j) (1 : k) : F)) * J i j := by ring
         _ = J i j := by rw [hprod, one_mul]
     · simp [J, hij])⟩
let Dom : (Fin m → ℤ) → Prop := fun μ => (∀ i j : Fin m, i ≤ j → μ j ≤ μ i) ∧ (∀ i : Fin m, 0 ≤ μ i)
let W := (Fin m → Bool) × Equiv.Perm (Fin m)
let wActMu : W → (Fin m → ℤ) → (Fin m → ℤ) := fun w μ i => if w.1 i then -(μ (w.2 i)) else μ (w.2 i)
let wActZ : W → (Fin m → ℂˣ) → (Fin m → ℂˣ) := fun w z i => if w.1 i then (z (w.2 i))⁻¹ else z (w.2 i)
let wLen : W → ℕ := fun w =>
  Finset.card (Finset.filter (fun i : Fin m => w.1 i = true) Finset.univ) +
  Finset.card (Finset.filter (fun p : Fin m × Fin m => p.1 < p.2 ∧ ((w.2 p.1 < w.2 p.2 ∧ w.1 p.1 = true) ∨ (w.2 p.2 < w.2 p.1 ∧ w.1 p.2 = false))) Finset.univ) +
  Finset.card (Finset.filter (fun p : Fin m × Fin m => p.1 < p.2 ∧ ((w.2 p.1 < w.2 p.2 ∧ w.1 p.1 = true) ∨ (w.2 p.2 < w.2 p.1 ∧ w.1 p.2 = true))) Finset.univ)
let deltaHalf : (Fin m → ℤ) → ℂ := fun μ =>
  ((Fintype.card k : ℂ) ^ (-(Finset.sum Finset.univ (fun i : Fin m => ((m - i.1 : ℕ) : ℤ) * μ i))))
let HeckeFn : (G → ℂ) → Prop := fun f =>
  (∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ g : G, f (k₁ * g * k₂) = f g) ∧
  (∃ S : Finset (Fin m → ℤ), ∀ g : G, f g ≠ 0 → ∃ μ ∈ S, Dom μ ∧ ∃ k₁ ∈ K, ∃ k₂ ∈ K, g = k₁ * diagPow μ * k₂)
let conv : (G → ℂ) → (G → ℂ) → (G → ℂ) := fun f₁ f₂ g =>
  ∑' x : G ⧸ K, f₁ (Quotient.out x) * f₂ ((Quotient.out x)⁻¹ * g)
let act : (G → ℂ) → (G → ℂ) → (G → ℂ) := fun f φ g =>
  ∑' x : G ⧸ K, f (Quotient.out x) * φ (g * Quotient.out x)
let satCoeff : (G → ℂ) → (Fin m → ℤ) → ℂ := fun f μ =>
  deltaHalf μ * (∑' u : N ⧸ N_O, f (diagPow μ * (Quotient.out u).1))
let satEval : (G → ℂ) → (Fin m → ℂˣ) → ℂ := fun f z =>
  ∑' μ : Fin m → ℤ, satCoeff f μ * Finset.prod Finset.univ (fun i : Fin m => (z i : ℂ) ^ (μ i))
(∀ g : G, ∀ μ ν : Fin m → ℤ,
   (Dom μ ∧ ∃ a ∈ K, ∃ b ∈ K, g = a * diagPow μ * b) →
   (Dom ν ∧ ∃ a ∈ K, ∃ b ∈ K, g = a * diagPow ν * b) → μ = ν) ∧
(∀ μ : Fin m → ℤ, Set.Finite { x : G ⧸ K | ∃ k₁ ∈ K, ∃ k₂ ∈ K, x = QuotientGroup.mk (k₁ * diagPow μ * k₂) }) ∧
(∀ f : G → ℂ, HeckeFn f → Set.Finite {μ : Fin m → ℤ | satCoeff f μ ≠ 0}) ∧
(Function.Injective (fun p : (Fin m → ℤ) × (N ⧸ N_O) =>
  (QuotientGroup.mk (diagPow p.1 * (Quotient.out p.2).val) : G ⧸ K))) ∧
((Finset.sum Finset.univ (fun w : W => ((Fintype.card k : ℂ)⁻¹) ^ (wLen w))) ≠ 0) := by
  intro k _ _ m _ F O J G K N N_O d Dom W wActMu wActZ wLen deltaHalf HeckeFn conv act satCoeff satEval
  have hd : ∀ μ, SpLocal.A (d μ) = SpLocal.tor k (SpLocal.expand μ) := fun μ => rfl
  have hi : ∀ μ, SpLocal.A (d μ)⁻¹ = SpLocal.tor k (-(SpLocal.expand μ)) := fun μ => rfl
  exact ⟨fun _ _ _ h h' => SpLocal.radial_unique hd h h',
    fun μ => SpLocal.finite_cell (hd μ) (hi μ),
    fun _ hf => SpLocal.coeff_finite hd hi deltaHalf hf, SpLocal.row_inj hd hi,
    SpLocal.poincare_ne (Fintype.card_pos (α := k)) wLen⟩

theorem reduction :
∀ (k : Type) [Field k] [Fintype k] (m : ℕ), 1 ≤ m →
let F := LaurentSeries k
let O : Subring F := LaurentSeries.powerSeries_as_subring k
let J : Matrix (Fin (2 * m)) (Fin (2 * m)) F :=
  Matrix.of fun i j => if i.1 + j.1 + 1 = 2 * m then (if i.1 < m then (1 : F) else -1) else 0
let G : Subgroup (Matrix.GeneralLinearGroup (Fin (2 * m)) F) :=
  Subgroup.closure { g | g.val.transpose * J * g.val = J }
let K : Subgroup G := ((Matrix.GeneralLinearGroup.map O.subtype).range).comap G.subtype
let N : Subgroup G := Subgroup.closure { g : G | (∀ i : Fin (2 * m), g.1.val i i = 1) ∧ (∀ i j : Fin (2 * m), j < i → g.1.val i j = 0) }
let N_O : Subgroup N := K.comap N.subtype
let diagPow : (Fin m → ℤ) → G := fun μ =>
  let expAt : Fin (2 * m) → ℤ := fun i =>
    if h : i.1 < m then μ ⟨i.1, h⟩ else -(μ ⟨2 * m - 1 - i.1, by omega⟩)
  ⟨Units.mk
    (Matrix.diagonal (fun i : Fin (2 * m) => (HahnSeries.single (expAt i) (1 : k) : F)))
    (Matrix.diagonal (fun i : Fin (2 * m) => (HahnSeries.single (-(expAt i)) (1 : k) : F)))
    (by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one
      ext i
      rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]
      rfl)
    (by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one
      ext i
      rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]
      rfl),
   Subgroup.subset_closure (by
     apply Matrix.ext
     intro i j
     change ((Matrix.diagonal (fun r : Fin (2 * m) => (HahnSeries.single (expAt r) (1 : k) : F))).transpose * J *
       Matrix.diagonal (fun r : Fin (2 * m) => (HahnSeries.single (expAt r) (1 : k) : F))) i j = J i j
     rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
     by_cases hij : i.1 + j.1 + 1 = 2 * m
     · have hsum : expAt i + expAt j = 0 := by
         by_cases hi : i.1 < m
         · have hj : ¬ j.1 < m := by omega
           have hidx : (⟨2 * m - 1 - j.1, by omega⟩ : Fin m) = ⟨i.1, hi⟩ := by apply Fin.ext; dsimp only; omega
           simp [expAt, hi, hj, hidx]
         · have hj : j.1 < m := by omega
           have hidx : (⟨2 * m - 1 - i.1, by omega⟩ : Fin m) = ⟨j.1, hj⟩ := by apply Fin.ext; dsimp only; omega
           simp [expAt, hi, hj, hidx]
       have hprod : (HahnSeries.single (expAt i) (1 : k) : F) * (HahnSeries.single (expAt j) (1 : k) : F) = 1 := by
         rw [HahnSeries.single_mul_single, hsum, mul_one]; rfl
       calc
         (HahnSeries.single (expAt i) (1 : k) : F) * J i j * (HahnSeries.single (expAt j) (1 : k) : F)
             = ((HahnSeries.single (expAt i) (1 : k) : F) * (HahnSeries.single (expAt j) (1 : k) : F)) * J i j := by ring
         _ = J i j := by rw [hprod, one_mul]
     · simp [J, hij])⟩
let Dom : (Fin m → ℤ) → Prop := fun μ => (∀ i j : Fin m, i ≤ j → μ j ≤ μ i) ∧ (∀ i : Fin m, 0 ≤ μ i)
let W := (Fin m → Bool) × Equiv.Perm (Fin m)
let wActMu : W → (Fin m → ℤ) → (Fin m → ℤ) := fun w μ i => if w.1 i then -(μ (w.2 i)) else μ (w.2 i)
let wActZ : W → (Fin m → ℂˣ) → (Fin m → ℂˣ) := fun w z i => if w.1 i then (z (w.2 i))⁻¹ else z (w.2 i)
let wLen : W → ℕ := fun w =>
  Finset.card (Finset.filter (fun i : Fin m => w.1 i = true) Finset.univ) +
  Finset.card (Finset.filter (fun p : Fin m × Fin m => p.1 < p.2 ∧ ((w.2 p.1 < w.2 p.2 ∧ w.1 p.1 = true) ∨ (w.2 p.2 < w.2 p.1 ∧ w.1 p.2 = false))) Finset.univ) +
  Finset.card (Finset.filter (fun p : Fin m × Fin m => p.1 < p.2 ∧ ((w.2 p.1 < w.2 p.2 ∧ w.1 p.1 = true) ∨ (w.2 p.2 < w.2 p.1 ∧ w.1 p.2 = true))) Finset.univ)
let deltaHalf : (Fin m → ℤ) → ℂ := fun μ =>
  ((Fintype.card k : ℂ) ^ (-(Finset.sum Finset.univ (fun i : Fin m => ((m - i.1 : ℕ) : ℤ) * μ i))))
let HeckeFn : (G → ℂ) → Prop := fun f =>
  (∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ g : G, f (k₁ * g * k₂) = f g) ∧
  (∃ S : Finset (Fin m → ℤ), ∀ g : G, f g ≠ 0 → ∃ μ ∈ S, Dom μ ∧ ∃ k₁ ∈ K, ∃ k₂ ∈ K, g = k₁ * diagPow μ * k₂)
let conv : (G → ℂ) → (G → ℂ) → (G → ℂ) := fun f₁ f₂ g =>
  ∑' x : G ⧸ K, f₁ (Quotient.out x) * f₂ ((Quotient.out x)⁻¹ * g)
let act : (G → ℂ) → (G → ℂ) → (G → ℂ) := fun f φ g =>
  ∑' x : G ⧸ K, f (Quotient.out x) * φ (g * Quotient.out x)
let satCoeff : (G → ℂ) → (Fin m → ℤ) → ℂ := fun f μ =>
  deltaHalf μ * (∑' u : N ⧸ N_O, f (diagPow μ * (Quotient.out u).1))
let satEval : (G → ℂ) → (Fin m → ℂˣ) → ℂ := fun f z =>
  ∑' μ : Fin m → ℤ, satCoeff f μ * Finset.prod Finset.univ (fun i : Fin m => (z i : ℂ) ^ (μ i))
SpLocal.CartanExists diagPow →
SpLocal.Ih diagPow →
(∀ f : G → ℂ, HeckeFn f → ∀ w : W, ∀ μ : Fin m → ℤ,
  satCoeff f (wActMu w μ) = satCoeff f μ) →
(∀ c : (Fin m → ℤ) → ℂ, Set.Finite { μ : Fin m → ℤ | c μ ≠ 0 } →
  (∀ w : W, ∀ μ : Fin m → ℤ, c (wActMu w μ) = c μ) →
  ∃ f : G → ℂ, HeckeFn f ∧ ∀ μ : Fin m → ℤ, satCoeff f μ = c μ) →
(∀ z : Fin m → ℂˣ,
  (∀ i : Fin m, (z i : ℂ) ≠ 1 ∧ (z i : ℂ) ≠ -1) →
  (∀ i j : Fin m, i ≠ j → (z i : ℂ) ≠ (z j : ℂ) ∧ (z i : ℂ) * (z j : ℂ) ≠ 1) →
  ∃ ω : G → ℂ,
    ω 1 = 1 ∧
    (∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ g : G, ω (k₁ * g * k₂) = ω g) ∧
    (∀ f : G → ℂ, HeckeFn f → ∀ g : G, act f ω g = satEval f z * ω g) ∧
    (∀ μ : Fin m → ℤ, Dom μ →
      ω (diagPow μ) * (Finset.sum Finset.univ (fun w : W => ((Fintype.card k : ℂ)⁻¹) ^ (wLen w))) =
      deltaHalf μ * Finset.sum Finset.univ (fun w : W =>
        let wz := wActZ w z
        (Finset.prod Finset.univ (fun i : Fin m =>
          ((1 - (Fintype.card k : ℂ)⁻¹ * (wz i : ℂ)⁻¹) / (1 - (wz i : ℂ)⁻¹)) *
          Finset.prod (Finset.filter (fun j : Fin m => i < j) Finset.univ) (fun j =>
            ((1 - (Fintype.card k : ℂ)⁻¹ * (wz j : ℂ) * (wz i : ℂ)⁻¹) / (1 - (wz j : ℂ) * (wz i : ℂ)⁻¹)) *
            ((1 - (Fintype.card k : ℂ)⁻¹ * (wz i : ℂ)⁻¹ * (wz j : ℂ)⁻¹) / (1 - (wz i : ℂ)⁻¹ * (wz j : ℂ)⁻¹))))) *
        Finset.prod Finset.univ (fun i : Fin m => (wz i : ℂ) ^ (μ i))))) →
(∀ g : G, ∃! μ : Fin m → ℤ, Dom μ ∧ ∃ k₁ ∈ K, ∃ k₂ ∈ K, g = k₁ * diagPow μ * k₂) ∧
(∀ μ : Fin m → ℤ, Set.Finite { x : G ⧸ K | ∃ k₁ ∈ K, ∃ k₂ ∈ K, x = QuotientGroup.mk (k₁ * diagPow μ * k₂) }) ∧
(∀ f₁ f₂ : G → ℂ, HeckeFn f₁ → HeckeFn f₂ →
  HeckeFn (conv f₁ f₂) ∧
  (∀ z : Fin m → ℂˣ, satEval (conv f₁ f₂) z = satEval f₁ z * satEval f₂ z)) ∧
(∀ f : G → ℂ, HeckeFn f →
  Set.Finite { μ : Fin m → ℤ | satCoeff f μ ≠ 0 } ∧
  (∀ w : W, ∀ μ : Fin m → ℤ, satCoeff f (wActMu w μ) = satCoeff f μ)) ∧
(∀ c : (Fin m → ℤ) → ℂ, Set.Finite { μ : Fin m → ℤ | c μ ≠ 0 } →
  (∀ w : W, ∀ μ : Fin m → ℤ, c (wActMu w μ) = c μ) →
  ∃! f : G → ℂ, HeckeFn f ∧ ∀ μ : Fin m → ℤ, satCoeff f μ = c μ) ∧
(∀ z : Fin m → ℂˣ,
  (∀ i : Fin m, (z i : ℂ) ≠ 1 ∧ (z i : ℂ) ≠ -1) →
  (∀ i j : Fin m, i ≠ j → (z i : ℂ) ≠ (z j : ℂ) ∧ (z i : ℂ) * (z j : ℂ) ≠ 1) →
  ∃! ω : G → ℂ,
    ω 1 = 1 ∧
    (∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ g : G, ω (k₁ * g * k₂) = ω g) ∧
    (∀ f : G → ℂ, HeckeFn f → ∀ g : G, act f ω g = satEval f z * ω g) ∧
    (∀ μ : Fin m → ℤ, Dom μ →
      ω (diagPow μ) * (Finset.sum Finset.univ (fun w : W => ((Fintype.card k : ℂ)⁻¹) ^ (wLen w))) =
      deltaHalf μ * Finset.sum Finset.univ (fun w : W =>
        let wz := wActZ w z
        (Finset.prod Finset.univ (fun i : Fin m =>
          ((1 - (Fintype.card k : ℂ)⁻¹ * (wz i : ℂ)⁻¹) / (1 - (wz i : ℂ)⁻¹)) *
          Finset.prod (Finset.filter (fun j : Fin m => i < j) Finset.univ) (fun j =>
            ((1 - (Fintype.card k : ℂ)⁻¹ * (wz j : ℂ) * (wz i : ℂ)⁻¹) / (1 - (wz j : ℂ) * (wz i : ℂ)⁻¹)) *
            ((1 - (Fintype.card k : ℂ)⁻¹ * (wz i : ℂ)⁻¹ * (wz j : ℂ)⁻¹) / (1 - (wz i : ℂ)⁻¹ * (wz j : ℂ)⁻¹))))) *
        Finset.prod Finset.univ (fun i : Fin m => (wz i : ℂ) ^ (μ i))))) := by
  intro k _ _ m _ F O J G K N N_O d Dom W wActMu wActZ wLen deltaHalf HeckeFn conv act satCoeff satEval
  intro hc ih hw hb hm
  have hd : ∀ μ, SpLocal.A (d μ) = SpLocal.tor k (SpLocal.expand μ) := fun μ => rfl
  have hi : ∀ μ, SpLocal.A (d μ)⁻¹ = SpLocal.tor k (-(SpLocal.expand μ)) := fun μ => rfl
  refine ⟨?_, fun μ => SpLocal.finite_cell (hd μ) (hi μ), ?_, ?_, ?_, ?_⟩
  · intro g
    obtain ⟨μ,hμ⟩ := hc g
    exact ⟨μ,hμ,fun _ h => SpLocal.radial_unique hd h hμ⟩
  · intro f₁ f₂ h₁ h₂
    exact ⟨SpLocal.conv_closed hd hi hc h₁ h₂,SpLocal.ev_conv hd hi ih h₁ h₂⟩
  · intro f hf
    exact ⟨SpLocal.coeff_finite hd hi deltaHalf hf,hw f hf⟩
  · intro c hf hw'
    obtain ⟨f,hf,hc'⟩ := hb c hf hw'
    refine ⟨f,⟨hf,hc'⟩,?_⟩
    rintro g ⟨hg,hg'⟩
    exact SpLocal.coeff_injective hd hi hg hf (fun μ _ => (hg' μ).trans (hc' μ).symm)
  · intro z hz hz'
    obtain ⟨ω,hω⟩ := hm z hz hz'
    refine ⟨ω,hω,?_⟩
    intro ψ hψ
    have hp := SpLocal.poincare_ne (Fintype.card_pos (α := k)) wLen
    funext x
    obtain ⟨μ,hμ,u,hu,v,hv,hx⟩ := hc x
    rw [hx,hψ.2.1 _ hu _ hv,hω.2.1 _ hu _ hv]
    exact mul_right_cancel₀ hp ((hψ.2.2.2 μ hμ).trans (hω.2.2.2 μ hμ).symm)

end SpResults

noncomputable section
namespace SpLocal
open scoped Classical
variable {k : Type} [Field k] {m : ℕ}
    {H : Subgroup (LGroup k (2*m))} {d : Wt m → H} {b : ℤ}

abbrev Box (m : ℕ) (b : ℤ) := {μ : Wt m // Dom μ ∧ ∀ i, μ i ≤ b}

instance finiteBox (m : ℕ) (b : ℤ) : Finite (Box m b) := by
  let F (μ : Box m b) (i : Fin m) : Set.Icc (0 : ℤ) b := ⟨μ.val i,μ.property.1.2 i,μ.property.2 i⟩
  exact Finite.of_injective F (fun μ ν h => Subtype.ext (funext fun i =>
    congrArg Subtype.val (congrFun h i)))

def synth (d : Wt m → H) (f : Box m b → ℂ) (x : H) : ℂ :=
  if h : ∃ μ : Box m b, radial d x μ.val then f h.choose else 0

lemma synth_val (hd : ∀ μ, A (d μ) = tor k (expand μ))
    {μ : Box m b} {x : H} (h : radial d x μ.val) (f : Box m b → ℂ) :
    synth d f x = f μ := by
  have he : ∃ ν : Box m b, radial d x ν.val := ⟨μ,h⟩
  rw [synth,dite_eq_left he]
  exact congrArg f (Subtype.ext (radial_unique hd he.choose_spec h))

lemma synth_radial {x : H} {f : Box m b → ℂ} (h : synth d f x ≠ 0) :
    ∃ μ : Box m b, radial d x μ.val := by
  by_contra hn
  exact h (dite_eq_right hn)

lemma radial_mul {μ : Wt m} {x u v : H} (hu : u ∈ K H) (hv : v ∈ K H)
    (h : radial d x μ) : radial d (u*x*v) μ := by
  obtain ⟨hm,a,ha,c,hc,rfl⟩ := h
  exact ⟨hm, u*a, (K H).mul_mem hu ha, c*v, (K H).mul_mem hc hv, by simp only [mul_assoc]⟩

set_option maxHeartbeats 2400000 in
lemma synth_hecke (hd : ∀ μ, A (d μ) = tor k (expand μ))
    (f : Box m b → ℂ) : Hecke d (synth d f) := by
  letI := Fintype.ofFinite (Box m b)
  refine ⟨?_, Finset.univ.image (fun μ : Box m b => μ.val),?_⟩
  · intro u hu v hv x
    by_cases h : ∃ μ : Box m b, radial d x μ.val
    · obtain ⟨μ,hm⟩ := h
      exact (synth_val hd (μ := μ) (radial_mul hu hv hm) f).trans
        (synth_val hd (μ := μ) hm f).symm
    · have h' : ¬∃ μ : Box m b, radial d (u*x*v) μ.val := by
        rintro ⟨μ,hm⟩
        apply h
        refine ⟨μ,?_⟩
        simpa only [mul_assoc, mul_inv_cancel, mul_one, inv_mul_cancel_left] using
          radial_mul ((K H).inv_mem hu) ((K H).inv_mem hv) hm
      rw [synth,synth,dite_eq_right h',dite_eq_right h]
  · intro x hx
    obtain ⟨μ,hμ⟩ := synth_radial hx
    exact ⟨μ.val,Finset.mem_image.mpr ⟨μ,Finset.mem_univ _,rfl⟩,hμ⟩

variable [Fintype k]
lemma synth_off (hi : ∀ μ, A (d μ)⁻¹ = tor k (-(expand μ)))
    (f : Box m b → ℂ) {μ : Wt m} (hμ : Dom μ) (h : ¬∀ i, μ i ≤ b) :
    coeff d (δ k) (synth d f) μ = 0 := by
  have hz (u : UQ H) : synth d f (d μ * (Quotient.out u).val) = 0 := by
    by_contra he
    obtain ⟨ν,hν⟩ := synth_radial he
    apply h
    intro i
    have hm : 1 ≤ m := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
    have hp := dominated hi (Quotient.out u) hν hm
    have e : μ ⟨0,hm⟩ ≤ ν.val ⟨0,hm⟩ := by
      simp only [pre,Fin.sum_univ_one] at hp
      exact hp
    exact (hμ.1 _ i (Nat.zero_le _)).trans (e.trans (ν.property.2 _))
  simp [coeff,hz]

set_option maxHeartbeats 2400000 in
def boxTransform (hd : ∀ μ, A (d μ) = tor k (expand μ))
    (hi : ∀ μ, A (d μ)⁻¹ = tor k (-(expand μ))) (b : ℤ) :
    (Box m b → ℂ) →ₗ[ℂ] (Box m b → ℂ) where
  toFun f μ := coeff d (δ k) (synth d f) μ.val
  map_add' f g := by
    funext μ
    have ha : synth d (f + g) = synth d f + synth d g := by
      funext x
      simp only [synth, Pi.add_apply]
      split <;> simp
    simp only [ha, coeff, Pi.add_apply]
    rw [Summable.tsum_add (summable_of_hasFiniteSupport (finite_row hd hi (synth_hecke hd f) μ.val))
        (summable_of_hasFiniteSupport (finite_row hd hi (synth_hecke hd g) μ.val)),mul_add]
  map_smul' a f := by
    funext μ
    have ha : synth d (a • f) = a • synth d f := by
      funext x
      simp only [synth, Pi.smul_apply]
      split <;> simp
    simp only [ha, coeff, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [tsum_mul_left,mul_left_comm]

lemma invert_box (hd : ∀ μ, A (d μ) = tor k (expand μ))
    (hi : ∀ μ, A (d μ)⁻¹ = tor k (-(expand μ))) (b : ℤ) :
    Function.Surjective (boxTransform hd hi b) := by
  apply LinearMap.surjective_of_injective
  intro f g e
  have he := coeff_injective hd hi (synth_hecke hd f) (synth_hecke hd g) (by
    intro μ hμ
    by_cases h : ∀ i, μ i ≤ b
    · exact congrFun e ⟨μ,hμ,h⟩
    · rw [synth_off hi f hμ h,synth_off hi g hμ h])
  funext μ
  have hr : radial d (d μ.val) μ.val :=
    ⟨μ.property.1,1,(K H).one_mem,1,(K H).one_mem,by simp⟩
  exact (synth_val hd (μ := μ) hr f).symm.trans
    ((congrFun he _).trans (synth_val hd (μ := μ) hr g))

set_option maxHeartbeats 2400000 in
theorem reconstruct_dominant (hd : ∀ μ, A (d μ) = tor k (expand μ))
    (hi : ∀ μ, A (d μ)⁻¹ = tor k (-(expand μ))) (c : Wt m → ℂ)
    (hc : Set.Finite {μ | c μ ≠ 0}) :
    ∃! f : H → ℂ, Hecke d f ∧ ∀ μ, Dom μ → coeff d (δ k) f μ = c μ := by
  obtain ⟨b,hb⟩ := (hc.biUnion (fun μ _ => Set.finite_range μ)).bddAbove
  obtain ⟨f,hf⟩ := invert_box hd hi b (fun μ => c μ.val)
  have he (μ) (hμ : Dom μ) : coeff d (δ k) (synth d f) μ = c μ := by
    by_cases h : ∀ i, μ i ≤ b
    · exact congrFun hf ⟨μ,hμ,h⟩
    · rw [synth_off hi f hμ h]
      by_contra hn
      exact h (fun i => hb (Set.mem_iUnion₂.mpr ⟨μ, Ne.symm hn,Set.mem_range_self i⟩))
  refine ⟨synth d f, ⟨synth_hecke hd f,he⟩,?_⟩
  rintro g ⟨hg,hg'⟩
  exact coeff_injective hd hi hg (synth_hecke hd f)
    (fun μ hμ => (hg' μ hμ).trans (he μ hμ).symm)

abbrev Weyl (m : ℕ) := (Fin m → Bool) × Equiv.Perm (Fin m)
def signed (w : Weyl m) (μ : Wt m) (i : Fin m) := if w.1 i then -(μ (w.2 i)) else μ (w.2 i)

lemma dom_perm (μ : Wt m) : ∃ w : Weyl m, Dom (signed w μ) := by
  let a := fun i => |μ i|
  let σ := Tuple.sortDesc a
  let w : Weyl m := (fun i => decide (μ (σ i) < 0), σ)
  have e : signed w μ = a ∘ σ := by
    funext i
    by_cases h : μ (σ i) < 0
    · simp [signed,w,a,h,abs_of_neg h]
    · simp [signed,w,a,h,abs_of_nonneg (le_of_not_gt h)]
  exact ⟨w,by rw [e];exact ⟨fun _ _ h => Tuple.antitone_sortDesc a h,fun _ => abs_nonneg _⟩⟩

theorem reconstruct (hd : ∀ μ, A (d μ) = tor k (expand μ))
    (hi : ∀ μ, A (d μ)⁻¹ = tor k (-(expand μ)))
    (hs : ∀ f, Hecke d f → ∀ w : Weyl m, ∀ μ, coeff d (δ k) f (signed w μ) = coeff d (δ k) f μ)
    (c : Wt m → ℂ) (hc : Set.Finite {μ | c μ ≠ 0}) (hw : ∀ w : Weyl m, ∀ μ, c (signed w μ) = c μ) :
    ∃! f : H → ℂ, Hecke d f ∧ ∀ μ, coeff d (δ k) f μ = c μ := by
  obtain ⟨f,⟨hf,he⟩,hu⟩ := reconstruct_dominant hd hi c hc
  refine ⟨f, ⟨hf,?_⟩,fun g hg => hu g ⟨hg.1,fun μ _ => hg.2 μ⟩⟩
  intro μ
  obtain ⟨w,hμ⟩ := dom_perm μ
  exact (hs f hf w μ).symm.trans ((he _ hμ).trans (hw w μ))

end SpLocal

end


noncomputable section
namespace SpLocal
open scoped Classical
open SatakeGen
variable {k : Type} [Field k] {m : ℕ} {H : Subgroup (LGroup k (2*m))}
    {d : Wt m → H}

def cell (D : Subgroup H) (x y : H) := ∃ u ∈ D, ∃ v ∈ D, y = u * x * v
lemma cell_prod {D : Subgroup H} {x y z : H} (h : cell D x y) (h' : cell D y z) :
    cell D x z := by
  obtain ⟨u,hu,v,hv,rfl⟩ := h
  obtain ⟨a,ha,b,hb,rfl⟩ := h'
  exact ⟨a*u,D.mul_mem ha hu,v*b,D.mul_mem hv hb,by simp only [mul_assoc]⟩
lemma cell_rev {D : Subgroup H} {x y : H} (h : cell D x y) : cell D y x := by
  obtain ⟨u,hu,v,hv,rfl⟩ := h
  exact ⟨u⁻¹,D.inv_mem hu,v⁻¹,D.inv_mem hv,by group⟩

def char (D : Subgroup H) (x y : H) : ℂ := if cell D x y then 1 else 0

lemma char_bi (x : H) : Bifn (K H) (char (K H) x) := by
  intro a ha b hb y
  have e : cell (K H) y (a*y*b) := ⟨a,ha,b,hb,rfl⟩
  have eq : cell (K H) x (a*y*b) ↔ cell (K H) x y :=
    ⟨fun h => cell_prod h (cell_rev e), fun h => cell_prod h e⟩
  simp only [char,eq]

lemma char_eq {x y : H} (h : cell (K H) x y) : char (K H) x = char (K H) y := by
  funext z
  have e : cell (K H) x z ↔ cell (K H) y z :=
    ⟨fun hz => cell_prod (cell_rev h) hz,fun hz => cell_prod h hz⟩
  simp only [char,e]

lemma char_hecke (hc : CartanExists d) (x : H) : Hecke d (char (K H) x) := by
  obtain ⟨μ,hμ,hx⟩ := hc x
  refine ⟨char_bi x, {μ},?_⟩
  intro y hy
  have hcell : cell (K H) x y := by
    by_contra hn
    exact hy (ite_eq_right hn)
  exact ⟨μ,Finset.mem_singleton_self _,hμ,cell_prod hx hcell⟩

variable [Fintype k]
def mass (D : Subgroup H) (x : H) := total D (char D x) (fun _ => (1 : ℂ))

lemma char_ne (x : H) : char (K H) x x ≠ 0 := by
  have hx : cell (K H) x x := ⟨1,(K H).one_mem,1,(K H).one_mem,by simp⟩
  rw [char,ite_eq_left hx]
  exact one_ne_zero

lemma total_char {x : H} (hf : bi (K H) (char (K H) x)) (W : H → ℂ)
    (hw : Bifn (K H) W) : total (K H) (char (K H) x) W = mass (K H) x * W x := by
  rw [mass,basic hf,basic hf, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hm := (SatakeGen.mem hf (Quotient.out a)).mp (by rwa [qr])
  have he : cell (K H) x (Quotient.out a) := by
    by_contra hn
    exact hm (ite_eq_right hn)
  obtain ⟨u,hu,v,hv,h⟩ := he
  simp only [h,hw _ hu _ hv,smul_eq_mul,mul_one]

lemma mass_ne {x : H} (hf : bi (K H) (char (K H) x)) : mass (K H) x ≠ 0 := by
  let S := supp (K H) (char (K H) x) hf
  have ne : S.Nonempty := ⟨_, (SatakeGen.mem hf x).mpr (char_ne x)⟩
  have he (a) (ha : a ∈ S) : char (K H) x (Quotient.out a) • (1 : ℂ) = 1 := by
    have hm := (SatakeGen.mem hf (Quotient.out a)).mp (by rwa [qr])
    have hc : cell (K H) x (Quotient.out a) := by
      by_contra hn
      exact hm (ite_eq_right hn)
    rw [char,ite_eq_left hc,one_smul]
  rw [mass,basic hf,Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (Finset.card_pos.mpr ne).ne'

def sph (d : Wt m → H) (z : Fin m → ℂˣ) (x : H) :=
    ev d (char (K H) x) z / mass (K H) x

lemma sph_bi (d : Wt m → H) (z : Fin m → ℂˣ) : Bifn (K H) (sph d z) := by
  intro u hu v hv x
  have he := char_eq (show cell (K H) x (u*x*v) from ⟨u,hu,v,hv,rfl⟩)
  simp only [sph,mass,← he]

lemma act_bi {f φ : H → ℂ} (hf : bi (K H) f) (hφ : Bifn (K H) φ) :
    Bifn (K H) (fun x => total (K H) f (fun y => φ (x*y))) := by
  intro u hu v hv x
  have hr (a b : H) (he : q (K H) a = q (K H) b) : φ (x*a) = φ (x*b) := by
    obtain ⟨w,hw,rfl⟩ := shift he
    simpa only [one_mul,mul_assoc] using (hφ 1 (K H).one_mem w hw (x*a)).symm
  have hl (a : H) : φ (u*a) = φ a := by simpa using hφ u hu 1 (K H).one_mem a
  simpa only [mul_assoc,hl] using translate hf hv (fun y => φ (x*y)) hr

set_option maxHeartbeats 2400000 in
lemma ev_as_integral (hd : ∀ μ, A (d μ) = tor k (expand μ))
    (hi : ∀ μ, A (d μ)⁻¹ = tor k (-(expand μ))) (hc : CartanExists d) (ih : Ih d)
    {f : H → ℂ} (hf : bi (K H) f) (z : Fin m → ℂˣ) :
    ev d f z = total (K H) f (sph d z) := by
  rw [ev_total hd hi ih hf, basic hf, basic hf]
  let S := supp (K H) f hf
  let c := fun a : H ⧸ K H => Quotient.out a
  let p (a : H ⧸ K H) (b : H ⧸ K H) := if cell (K H) (c a) (c b)
    then f (c a) * ch ih z (c b) / mass (K H) (c a) else 0
  have link (a b) (h : cell (K H) (c a) (c b)) : f (c a) = f (c b) := by
    obtain ⟨u,hu,v,hv,e⟩ := h
    rw [e,(hf.1 _ v hv).2,(hf.1 _ u hu).1]
  have eq (a) (ha : a ∈ S) :
      f (c a) • sph d z (c a) = ∑ b ∈ S, p a b := by
    have bh := bi_of_hecke hd hi (char_hecke hc (c a))
    have ha' := (SatakeGen.mem hf (c a)).mp (by unfold c; rwa [qr])
    have he : ev d (char (K H) (c a)) z =
        ∑ b ∈ S, char (K H) (c a) (c b) * ch ih z (c b) := by
      rw [ev_total hd hi ih bh]
      apply finsum_eq_sum_of_support_subset
      intro b hb
      change b ∈ S
      have hz : char (K H) (c a) (c b) ≠ 0 := left_ne_zero_of_mul hb
      have h : cell (K H) (c a) (c b) := by
        by_contra hn
        exact hz (ite_eq_right hn)
      have h' := (SatakeGen.mem hf (c b)).mpr ((link a b h) ▸ ha')
      unfold c at h'
      rwa [qr] at h'
    rw [sph,he, smul_eq_mul,← mul_div_assoc,Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : cell (K H) (c a) (c b)
    · simp only [char,p,ite_eq_left h,one_mul]
    · simp only [char,p,ite_eq_right h,zero_mul,mul_zero,zero_div]
  have eq' (b) (hb : b ∈ S) : f (c b) • ch ih z (c b) = ∑ a ∈ S, p a b := by
    have bh := bi_of_hecke hd hi (char_hecke hc (c b))
    have hb' := (SatakeGen.mem hf (c b)).mp (by unfold c; rwa [qr])
    have he : mass (K H) (c b) = ∑ a ∈ S, char (K H) (c b) (c a) := by
      unfold mass total
      simp only [smul_eq_mul,mul_one]
      apply finsum_eq_sum_of_support_subset
      intro a ha
      change a ∈ S
      have h : cell (K H) (c b) (c a) := by
        by_contra hn
        exact ha (ite_eq_right hn)
      have h' := (SatakeGen.mem hf (c a)).mpr ((link b a h) ▸ hb')
      unfold c at h'
      rwa [qr] at h'
    rw [smul_eq_mul, ← mul_div_cancel_right₀ (f (c b) * ch ih z (c b)) (mass_ne bh)]
    conv_lhs => lhs; rhs; rw [he]
    rw [Finset.mul_sum,Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : cell (K H) (c a) (c b)
    · have h1 : mass (K H) (c a) = mass (K H) (c b) := by rw [mass,mass,char_eq h]
      simp only [p,ite_eq_left h,link _ _ h,h1,char,ite_eq_left (cell_rev h),mul_one]
    · have hn : ¬cell (K H) (c b) (c a) := fun e => h (cell_rev e)
      simp only [p,char,ite_eq_right h,ite_eq_right hn,mul_zero,zero_div]
  exact (Finset.sum_congr rfl eq').trans (Finset.sum_comm.trans (Finset.sum_congr rfl eq).symm)


set_option maxHeartbeats 2400000 in
theorem sph_unit (hd : ∀ μ, A (d μ) = tor k (expand μ))
    (hi : ∀ μ, A (d μ)⁻¹ = tor k (-(expand μ))) (hc : CartanExists d)
    (ih : Ih d) (z : Fin m → ℂˣ) : sph d z 1 = 1 := by
  have bh := bi_of_hecke hd hi (char_hecke hc 1)
  have h1 : d 0 = 1 := by
    have e : d 0 * d 0 = d 0 := by rw [weight_product hd,add_zero]
    exact mul_left_cancel (e.trans (mul_one _).symm)
  have h2 : wt ih 1 = 0 := by
    have h := wt_exact hd hi ih 0 (1 : N H)
    simpa only [h1,Subgroup.coe_one,mul_one] using h
  rw [sph,div_eq_one_iff_eq (mass_ne bh),ev_total hd hi ih bh,mass,basic bh,basic bh]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hm := (SatakeGen.mem bh (Quotient.out a)).mp (by rwa [qr])
  have he : cell (K H) 1 (Quotient.out a) := by
    by_contra hn
    exact hm (ite_eq_right hn)
  obtain ⟨u,hu,v,hv,h⟩ := he
  have hq : q (K H) (Quotient.out a) = q (K H) 1 := by
    symm
    apply QuotientGroup.eq.mpr
    rw [h,inv_one,one_mul,mul_one]
    exact (K H).mul_mem hu hv
  simp [ch,wt_q ih hq,h2,δ,mon]

set_option maxHeartbeats 2400000 in
theorem sph_eigen (hd : ∀ μ, A (d μ) = tor k (expand μ))
    (hi : ∀ μ, A (d μ)⁻¹ = tor k (-(expand μ))) (hc : CartanExists d)
    (ih : Ih d) (z : Fin m → ℂˣ) {f : H → ℂ} (hf : Hecke d f) (x : H) :
    action (K H) f (sph d z) x = ev d f z * sph d z x := by
  have bf := bi_of_hecke hd hi hf
  have bh := bi_of_hecke hd hi (char_hecke hc x)
  have h := ev_conv hd hi ih (char_hecke hc x) hf z
  have right : ∀ x y, q (K H) x = q (K H) y → sph d z x = sph d z y := by
    intro a b e
    obtain ⟨v,hv,rfl⟩ := shift e
    simpa only [one_mul] using (sph_bi d z 1 (K H).one_mem v hv a).symm
  rw [conv_eq bh, ev_as_integral hd hi hc ih (cvbi bh bf),cvtotal bh bf _ right,
      ← basic bh (fun u => total (K H) f (fun v => sph d z (u*v))),
      total_char bh _ (act_bi bf (sph_bi d z)),
      ev_as_integral hd hi hc ih bh,total_char bh _ (sph_bi d z)] at h
  have ht : action (K H) f (sph d z) x = total (K H) f (fun y => sph d z (x*y)) := by
    apply tsum_eq_finsum
    exact bf.2.subset fun _ hh => left_ne_zero_of_mul hh
  rw [ht]
  apply mul_left_cancel₀ (mass_ne bh)
  exact h.trans (by ring)

end SpLocal

end

namespace SpResults
theorem fromGeometry :
∀ (k : Type) [Field k] [Fintype k] (m : ℕ), 1 ≤ m →
let F := LaurentSeries k
let O : Subring F := LaurentSeries.powerSeries_as_subring k
let J : Matrix (Fin (2 * m)) (Fin (2 * m)) F :=
  Matrix.of fun i j => if i.1 + j.1 + 1 = 2 * m then (if i.1 < m then (1 : F) else -1) else 0
let G : Subgroup (Matrix.GeneralLinearGroup (Fin (2 * m)) F) :=
  Subgroup.closure { g | g.val.transpose * J * g.val = J }
let K : Subgroup G := ((Matrix.GeneralLinearGroup.map O.subtype).range).comap G.subtype
let N : Subgroup G := Subgroup.closure { g : G | (∀ i : Fin (2 * m), g.1.val i i = 1) ∧ (∀ i j : Fin (2 * m), j < i → g.1.val i j = 0) }
let N_O : Subgroup N := K.comap N.subtype
let diagPow : (Fin m → ℤ) → G := fun μ =>
  let expAt : Fin (2 * m) → ℤ := fun i =>
    if h : i.1 < m then μ ⟨i.1, h⟩ else -(μ ⟨2 * m - 1 - i.1, by omega⟩)
  ⟨Units.mk
    (Matrix.diagonal (fun i : Fin (2 * m) => (HahnSeries.single (expAt i) (1 : k) : F)))
    (Matrix.diagonal (fun i : Fin (2 * m) => (HahnSeries.single (-(expAt i)) (1 : k) : F)))
    (by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one
      ext i
      rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]
      rfl)
    (by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one
      ext i
      rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]
      rfl),
   Subgroup.subset_closure (by
     apply Matrix.ext
     intro i j
     change ((Matrix.diagonal (fun r : Fin (2 * m) => (HahnSeries.single (expAt r) (1 : k) : F))).transpose * J *
       Matrix.diagonal (fun r : Fin (2 * m) => (HahnSeries.single (expAt r) (1 : k) : F))) i j = J i j
     rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
     by_cases hij : i.1 + j.1 + 1 = 2 * m
     · have hsum : expAt i + expAt j = 0 := by
         by_cases hi : i.1 < m
         · have hj : ¬ j.1 < m := by omega
           have hidx : (⟨2 * m - 1 - j.1, by omega⟩ : Fin m) = ⟨i.1, hi⟩ := by apply Fin.ext; dsimp only; omega
           simp [expAt, hi, hj, hidx]
         · have hj : j.1 < m := by omega
           have hidx : (⟨2 * m - 1 - i.1, by omega⟩ : Fin m) = ⟨j.1, hj⟩ := by apply Fin.ext; dsimp only; omega
           simp [expAt, hi, hj, hidx]
       have hprod : (HahnSeries.single (expAt i) (1 : k) : F) * (HahnSeries.single (expAt j) (1 : k) : F) = 1 := by
         rw [HahnSeries.single_mul_single, hsum, mul_one]; rfl
       calc
         (HahnSeries.single (expAt i) (1 : k) : F) * J i j * (HahnSeries.single (expAt j) (1 : k) : F)
             = ((HahnSeries.single (expAt i) (1 : k) : F) * (HahnSeries.single (expAt j) (1 : k) : F)) * J i j := by ring
         _ = J i j := by rw [hprod, one_mul]
     · simp [J, hij])⟩
let Dom : (Fin m → ℤ) → Prop := fun μ => (∀ i j : Fin m, i ≤ j → μ j ≤ μ i) ∧ (∀ i : Fin m, 0 ≤ μ i)
let W := (Fin m → Bool) × Equiv.Perm (Fin m)
let wActMu : W → (Fin m → ℤ) → (Fin m → ℤ) := fun w μ i => if w.1 i then -(μ (w.2 i)) else μ (w.2 i)
let wActZ : W → (Fin m → ℂˣ) → (Fin m → ℂˣ) := fun w z i => if w.1 i then (z (w.2 i))⁻¹ else z (w.2 i)
let wLen : W → ℕ := fun w =>
  Finset.card (Finset.filter (fun i : Fin m => w.1 i = true) Finset.univ) +
  Finset.card (Finset.filter (fun p : Fin m × Fin m => p.1 < p.2 ∧ ((w.2 p.1 < w.2 p.2 ∧ w.1 p.1 = true) ∨ (w.2 p.2 < w.2 p.1 ∧ w.1 p.2 = false))) Finset.univ) +
  Finset.card (Finset.filter (fun p : Fin m × Fin m => p.1 < p.2 ∧ ((w.2 p.1 < w.2 p.2 ∧ w.1 p.1 = true) ∨ (w.2 p.2 < w.2 p.1 ∧ w.1 p.2 = true))) Finset.univ)
let deltaHalf : (Fin m → ℤ) → ℂ := fun μ =>
  ((Fintype.card k : ℂ) ^ (-(Finset.sum Finset.univ (fun i : Fin m => ((m - i.1 : ℕ) : ℤ) * μ i))))
let HeckeFn : (G → ℂ) → Prop := fun f =>
  (∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ g : G, f (k₁ * g * k₂) = f g) ∧
  (∃ S : Finset (Fin m → ℤ), ∀ g : G, f g ≠ 0 → ∃ μ ∈ S, Dom μ ∧ ∃ k₁ ∈ K, ∃ k₂ ∈ K, g = k₁ * diagPow μ * k₂)
let conv : (G → ℂ) → (G → ℂ) → (G → ℂ) := fun f₁ f₂ g =>
  ∑' x : G ⧸ K, f₁ (Quotient.out x) * f₂ ((Quotient.out x)⁻¹ * g)
let act : (G → ℂ) → (G → ℂ) → (G → ℂ) := fun f φ g =>
  ∑' x : G ⧸ K, f (Quotient.out x) * φ (g * Quotient.out x)
let satCoeff : (G → ℂ) → (Fin m → ℤ) → ℂ := fun f μ =>
  deltaHalf μ * (∑' u : N ⧸ N_O, f (diagPow μ * (Quotient.out u).1))
let satEval : (G → ℂ) → (Fin m → ℂˣ) → ℂ := fun f z =>
  ∑' μ : Fin m → ℤ, satCoeff f μ * Finset.prod Finset.univ (fun i : Fin m => (z i : ℂ) ^ (μ i))
SpLocal.CartanExists diagPow →
SpLocal.Ih diagPow →
(∀ f : G → ℂ, HeckeFn f → ∀ w : W, ∀ μ : Fin m → ℤ,
  satCoeff f (wActMu w μ) = satCoeff f μ) →
(∀ z : Fin m → ℂˣ,
  (∀ i : Fin m, (z i : ℂ) ≠ 1 ∧ (z i : ℂ) ≠ -1) →
  (∀ i j : Fin m, i ≠ j → (z i : ℂ) ≠ (z j : ℂ) ∧ (z i : ℂ) * (z j : ℂ) ≠ 1) →
    (∀ μ : Fin m → ℤ, Dom μ →
      SpLocal.sph diagPow z (diagPow μ) * (Finset.sum Finset.univ (fun w : W => ((Fintype.card k : ℂ)⁻¹) ^ (wLen w))) =
      deltaHalf μ * Finset.sum Finset.univ (fun w : W =>
        let wz := wActZ w z
        (Finset.prod Finset.univ (fun i : Fin m =>
          ((1 - (Fintype.card k : ℂ)⁻¹ * (wz i : ℂ)⁻¹) / (1 - (wz i : ℂ)⁻¹)) *
          Finset.prod (Finset.filter (fun j : Fin m => i < j) Finset.univ) (fun j =>
            ((1 - (Fintype.card k : ℂ)⁻¹ * (wz j : ℂ) * (wz i : ℂ)⁻¹) / (1 - (wz j : ℂ) * (wz i : ℂ)⁻¹)) *
            ((1 - (Fintype.card k : ℂ)⁻¹ * (wz i : ℂ)⁻¹ * (wz j : ℂ)⁻¹) / (1 - (wz i : ℂ)⁻¹ * (wz j : ℂ)⁻¹))))) *
        Finset.prod Finset.univ (fun i : Fin m => (wz i : ℂ) ^ (μ i))))) →
(∀ g : G, ∃! μ : Fin m → ℤ, Dom μ ∧ ∃ k₁ ∈ K, ∃ k₂ ∈ K, g = k₁ * diagPow μ * k₂) ∧
(∀ μ : Fin m → ℤ, Set.Finite { x : G ⧸ K | ∃ k₁ ∈ K, ∃ k₂ ∈ K, x = QuotientGroup.mk (k₁ * diagPow μ * k₂) }) ∧
(∀ f₁ f₂ : G → ℂ, HeckeFn f₁ → HeckeFn f₂ →
  HeckeFn (conv f₁ f₂) ∧
  (∀ z : Fin m → ℂˣ, satEval (conv f₁ f₂) z = satEval f₁ z * satEval f₂ z)) ∧
(∀ f : G → ℂ, HeckeFn f →
  Set.Finite { μ : Fin m → ℤ | satCoeff f μ ≠ 0 } ∧
  (∀ w : W, ∀ μ : Fin m → ℤ, satCoeff f (wActMu w μ) = satCoeff f μ)) ∧
(∀ c : (Fin m → ℤ) → ℂ, Set.Finite { μ : Fin m → ℤ | c μ ≠ 0 } →
  (∀ w : W, ∀ μ : Fin m → ℤ, c (wActMu w μ) = c μ) →
  ∃! f : G → ℂ, HeckeFn f ∧ ∀ μ : Fin m → ℤ, satCoeff f μ = c μ) ∧
(∀ z : Fin m → ℂˣ,
  (∀ i : Fin m, (z i : ℂ) ≠ 1 ∧ (z i : ℂ) ≠ -1) →
  (∀ i j : Fin m, i ≠ j → (z i : ℂ) ≠ (z j : ℂ) ∧ (z i : ℂ) * (z j : ℂ) ≠ 1) →
  ∃! ω : G → ℂ,
    ω 1 = 1 ∧
    (∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ g : G, ω (k₁ * g * k₂) = ω g) ∧
    (∀ f : G → ℂ, HeckeFn f → ∀ g : G, act f ω g = satEval f z * ω g) ∧
    (∀ μ : Fin m → ℤ, Dom μ →
      ω (diagPow μ) * (Finset.sum Finset.univ (fun w : W => ((Fintype.card k : ℂ)⁻¹) ^ (wLen w))) =
      deltaHalf μ * Finset.sum Finset.univ (fun w : W =>
        let wz := wActZ w z
        (Finset.prod Finset.univ (fun i : Fin m =>
          ((1 - (Fintype.card k : ℂ)⁻¹ * (wz i : ℂ)⁻¹) / (1 - (wz i : ℂ)⁻¹)) *
          Finset.prod (Finset.filter (fun j : Fin m => i < j) Finset.univ) (fun j =>
            ((1 - (Fintype.card k : ℂ)⁻¹ * (wz j : ℂ) * (wz i : ℂ)⁻¹) / (1 - (wz j : ℂ) * (wz i : ℂ)⁻¹)) *
            ((1 - (Fintype.card k : ℂ)⁻¹ * (wz i : ℂ)⁻¹ * (wz j : ℂ)⁻¹) / (1 - (wz i : ℂ)⁻¹ * (wz j : ℂ)⁻¹))))) *
        Finset.prod Finset.univ (fun i : Fin m => (wz i : ℂ) ^ (μ i))))) := by
  intro k _ _ m _ F O J G K N N_O d Dom W wActMu wActZ wLen deltaHalf HeckeFn conv act satCoeff satEval
  intro hc ih hw hm
  have hd : ∀ μ, SpLocal.A (d μ) = SpLocal.tor k (SpLocal.expand μ) := fun μ => rfl
  have hi : ∀ μ, SpLocal.A (d μ)⁻¹ = SpLocal.tor k (-(SpLocal.expand μ)) := fun μ => rfl
  refine ⟨?_, fun μ => SpLocal.finite_cell (hd μ) (hi μ), ?_, ?_, ?_, ?_⟩
  · intro g
    obtain ⟨μ,hμ⟩ := hc g
    exact ⟨μ,hμ,fun _ h => SpLocal.radial_unique hd h hμ⟩
  · intro f₁ f₂ h₁ h₂
    exact ⟨SpLocal.conv_closed hd hi hc h₁ h₂,SpLocal.ev_conv hd hi ih h₁ h₂⟩
  · intro f hf
    exact ⟨SpLocal.coeff_finite hd hi deltaHalf hf,hw f hf⟩
  · exact SpLocal.reconstruct hd hi hw
  · intro z hz hz'
    let ω := SpLocal.sph d z
    have hω : ω 1 = 1 ∧
        (∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ g : G, ω (k₁ * g * k₂) = ω g) ∧
        (∀ f : G → ℂ, HeckeFn f → ∀ g : G, act f ω g = satEval f z * ω g) ∧
        (∀ μ : Fin m → ℤ, Dom μ →
          ω (d μ) * (Finset.sum Finset.univ (fun w : W => ((Fintype.card k : ℂ)⁻¹) ^ (wLen w))) =
          deltaHalf μ * Finset.sum Finset.univ (fun w : W =>
            let wz := wActZ w z
            (Finset.prod Finset.univ (fun i : Fin m =>
              ((1 - (Fintype.card k : ℂ)⁻¹ * (wz i : ℂ)⁻¹) / (1 - (wz i : ℂ)⁻¹)) *
              Finset.prod (Finset.filter (fun j : Fin m => i < j) Finset.univ) (fun j =>
                ((1 - (Fintype.card k : ℂ)⁻¹ * (wz j : ℂ) * (wz i : ℂ)⁻¹) / (1 - (wz j : ℂ) * (wz i : ℂ)⁻¹)) *
                ((1 - (Fintype.card k : ℂ)⁻¹ * (wz i : ℂ)⁻¹ * (wz j : ℂ)⁻¹) / (1 - (wz i : ℂ)⁻¹ * (wz j : ℂ)⁻¹))))) *
            Finset.prod Finset.univ (fun i : Fin m => (wz i : ℂ) ^ (μ i)))) := by
      exact ⟨SpLocal.sph_unit hd hi hc ih z,SpLocal.sph_bi d z,
        fun f hf => SpLocal.sph_eigen hd hi hc ih z hf,hm z hz hz'⟩
    refine ⟨ω,hω,?_⟩
    intro ψ hψ
    have hp := SpLocal.poincare_ne (Fintype.card_pos (α := k)) wLen
    funext x
    obtain ⟨μ,hμ,u,hu,v,hv,hx⟩ := hc x
    rw [hx,hψ.2.1 _ hu _ hv,hω.2.1 _ hu _ hv]
    exact mul_right_cancel₀ hp ((hψ.2.2.2 μ hμ).trans (hω.2.2.2 μ hμ).symm)

end SpResults



noncomputable section
namespace SpLocal
open scoped Classical
open Filter
variable {m : ℕ}

def zact (w : Weyl m) (z : Fin m → ℂˣ) (i : Fin m) :=
  if w.1 i then (z (w.2 i))⁻¹ else z (w.2 i)
def chain (w v : Weyl m) : Weyl m := (fun i => xor (w.1 i) (v.1 (w.2 i)), v.2 * w.2)
lemma chain_apply (w v : Weyl m) (z : Fin m → ℂˣ) :
    zact w (zact v z) = zact (chain w v) z := by
  funext i
  cases h : w.1 i <;> cases h' : v.1 (w.2 i) <;> simp [chain,zact,h,h']
lemma chain_bij (v : Weyl m) : Function.Bijective (fun w => chain w v) := by
  apply Finite.injective_iff_bijective.mp
  rintro ⟨a,p⟩ ⟨b,q⟩ e
  have ee : v.2 * p = v.2 * q := congrArg Prod.snd e
  have ep := mul_left_cancel ee
  subst q
  suffices a = b from by rw [this]
  funext i
  have ef : xor (a i) (v.1 (p i)) = xor (b i) (v.1 (p i)) :=
    congrFun (congrArg Prod.fst e) i
  cases ha : a i <;> cases hb : b i <;> cases hc : v.1 (p i) <;> simp_all

lemma orbit (v : Weyl m) (z : Fin m → ℂˣ) (F : (Fin m → ℂˣ) → ℂ) :
    (∑ w : Weyl m, F (zact w (zact v z))) = ∑ w : Weyl m, F (zact w z) := by
  simp only [chain_apply]
  exact Equiv.sum_comp (Equiv.ofBijective _ (chain_bij v)) (fun w => F (zact w z))

lemma signed_equiv (w : Weyl m) : Function.Bijective (signed w) := by
  constructor
  · intro μ ν e
    funext j
    obtain ⟨i,rfl⟩ := w.2.surjective j
    cases h : w.1 i <;> simpa [signed,h] using congrFun e i
  · intro μ
    refine ⟨fun i => if w.1 (w.2.symm i) then -μ (w.2.symm i) else μ (w.2.symm i), ?_⟩
    funext i
    cases h : w.1 i <;> simp [signed,h]
lemma signed_mon (w : Weyl m) (z : Fin m → ℂˣ) (μ : Wt m) :
    mon (zact w z) (signed w μ) = mon z μ := by
  unfold mon
  rw [← Equiv.prod_comp w.2 (fun i => (z i : ℂ) ^ (μ i))]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  cases h : w.1 i <;> simp [zact,signed,h,zpow_neg,inv_zpow]

def goodZ (z : Fin m → ℂˣ) :=
  (∀ i, (z i : ℂ) ≠ 1 ∧ (z i : ℂ) ≠ -1) ∧
  ∀ i j, i ≠ j → (z i : ℂ) ≠ (z j : ℂ) ∧ (z i : ℂ) * (z j : ℂ) ≠ 1

def param (a : Wt m) : Fin m → ℂˣ := fun i => (Units.mk0 (2 : ℂ) (by norm_num)) ^ (a i)
lemma pval (a : Wt m) (i) : (param a i : ℂ) = (2 : ℂ) ^ a i := by
  simp [param]
lemma inj_two : Function.Injective (fun n : ℤ => (2 : ℂ) ^ n) := by
  intro x y h
  apply (zpow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_zpow,Complex.ofReal_ofNat] using h
set_option maxHeartbeats 2400000 in
lemma good_param {a : Wt m} (ha : ∀ i, a i ≠ 0)
    (hi : ∀ i j, i ≠ j → a i ≠ a j ∧ a i + a j ≠ 0) : goodZ (param a) := by
  have ne (x : ℤ) (hx : x ≠ 0) : (2 : ℂ) ^ x ≠ 1 := by
    intro h
    exact hx (inj_two (h.trans (zpow_zero (2 : ℂ)).symm))
  constructor
  · intro i
    rw [pval]
    refine ⟨ne _ (ha i),?_⟩
    intro he
    apply ne (a i + a i) (by have := ha i;omega)
    rw [zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0),he]
    norm_num
  · intro i j hij
    rw [pval,pval,← zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)]
    exact ⟨fun e => (hi i j hij).1 (inj_two e),ne _ (hi i j hij).2⟩

def ray (a y : Wt m) (n : ℕ) : Wt m := fun i => n * a i + y i

lemma eventual_affine {a : ℤ} (ha : a ≠ 0) (b : ℤ) :
    ∀ᶠ n : ℕ in atTop, (n : ℤ) * a + b ≠ 0 := by
  by_cases h : ∃ n : ℕ, (n : ℤ) * a + b = 0
  · obtain ⟨n,hn⟩ := h
    filter_upwards [eventually_ne_atTop n] with l hl
    intro h'
    exact hl (Int.ofNat_injective (mul_right_cancel₀ ha (add_right_cancel (h'.trans hn.symm))))
  exact Eventually.of_forall (fun n he => h ⟨n,he⟩)

set_option maxHeartbeats 2400000 in
lemma eventual_good (a y : Wt m) (ha : ∀ i, a i ≠ 0)
    (hi : ∀ i j, i ≠ j → a i ≠ a j ∧ a i + a j ≠ 0) :
    ∀ᶠ n in atTop, goodZ (param (ray a y n)) := by
  have single : ∀ᶠ n in atTop, ∀ i, ray a y n i ≠ 0 :=
    eventually_all.mpr fun i => eventual_affine (ha i) (y i)
  have pair : ∀ᶠ n in atTop, ∀ i j, i ≠ j →
      ray a y n i ≠ ray a y n j ∧ ray a y n i + ray a y n j ≠ 0 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : i = j
    · exact Eventually.of_forall fun _ h => False.elim (h e)
    filter_upwards [eventual_affine (sub_ne_zero.mpr (hi i j e).1) (y i - y j),
      eventual_affine (hi i j e).2 (y i + y j)] with n h1 h2
    rw [mul_sub] at h1
    rw [mul_add] at h2
    intro _
    unfold ray
    constructor <;> omega
  filter_upwards [single,pair] with n h1 h2 using good_param h1 h2

def direction (m : ℕ) : Wt m := fun i => (i.val : ℤ) + 1
lemma generic (y : Wt m) :
    ∀ᶠ n in atTop, goodZ (param (ray (direction m) y n)) := by
  apply eventual_good
  · intro i;unfold direction;omega
  · intro i j h;unfold direction;constructor <;> omega

set_option maxHeartbeats 2400000 in
lemma generic_signed (y : Wt m) (w : Weyl m) :
    ∀ᶠ n in atTop, goodZ (zact w (param (ray (direction m) y n))) := by
  have he : ∀ n, zact w (param (ray (direction m) y n)) =
      param (ray (signed w (direction m)) (signed w y) n) := by
    intro n
    funext i
    cases h : w.1 i
    · simp [zact,param,ray,signed,h]
    · have e (l : ℤ) (x y : ℤ) : l * -x + -y = -(l*x+y) := by ring
      simp only [zact,param,ray,signed,h,ite_true,e,zpow_neg]
  simp only [he]
  apply eventual_good
  · intro i;unfold signed direction;split <;> omega
  · intro i j h
    have := w.2.injective.ne h
    unfold signed direction
    split_ifs <;> constructor <;> omega

def dot (y μ : Wt m) : ℤ := ∑ i, y i * μ i
lemma pmon (y μ : Wt m) : mon (param y) μ = (2 : ℂ)^dot y μ := by
  simp only [mon,pval,← zpow_mul,dot]
  suffices ∀ s : Finset (Fin m), (∏ i ∈ s, (2 : ℂ) ^ (y i * μ i)) =
      (2 : ℂ) ^ (∑ i ∈ s, y i * μ i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)]
lemma shift_mon (a y v μ : Wt m) (n : ℕ) :
    mon (param (ray a (y + v) n)) μ =
    mon (param (ray a y n)) μ * (2 : ℂ)^dot v μ := by
  rw [pmon,pmon,← zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)]
  congr 1
  simp only [dot, ← Finset.sum_add_distrib,ray,Pi.add_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

set_option maxHeartbeats 2400000 in
lemma independent (S : Finset (Wt m)) (c : Wt m → ℂ)
    (h : ∀ y, ∀ᶠ n in atTop, (∑ μ ∈ S, c μ * mon (param (ray (direction m) y n)) μ) = 0) :
    ∀ μ ∈ S, c μ = 0 := by
  induction S using Finset.induction_on generalizing c with
  | empty => simp
  | @insert a S ha ih =>
    have zeroes : ∀ μ ∈ S, c μ = 0 := by
      intro μ hμ
      have hm : μ ≠ a := by rintro rfl; exact ha hμ
      obtain ⟨i,hne⟩ := Function.ne_iff.mp hm
      let v : Wt m := Pi.single i 1
      have dv (u : Wt m) : dot v u = u i := by
        simp [dot,v,Pi.single_apply,ite_mul]
      let d := fun u => c u * ((2 : ℂ)^dot v u - (2 : ℂ)^dot v a)
      have hz : ∀ y, ∀ᶠ n in atTop, (∑ u ∈ S, d u * mon (param (ray (direction m) y n)) u) = 0 := by
        intro y
        filter_upwards [h (y+v), h y] with n h1 h2
        let g := fun u => mon (param (ray (direction m) y n)) u
        have iden : (∑ u ∈ insert a S, d u * g u) =
            (∑ u ∈ insert a S, c u * mon (param (ray (direction m) (y+v) n)) u) -
              (∑ u ∈ insert a S, c u * g u) * (2 : ℂ)^dot v a := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          unfold d g
          rw [shift_mon]
          ring
        have da : d a = 0 := by simp [d]
        have hg : (∑ u ∈ insert a S, c u * g u) = 0 := h2
        rw [h1,hg,zero_mul,sub_zero,Finset.sum_insert ha,da,zero_mul,zero_add] at iden
        exact iden
      exact (mul_eq_zero.mp (ih d hz μ hμ)).resolve_right (sub_ne_zero.mpr
        (inj_two.ne (by rw [dv,dv]; exact hne)))
    intro μ hμ
    rcases Finset.mem_insert.mp hμ with rfl|hu
    · obtain ⟨n,hn⟩ := (h 0).exists
      rw [Finset.sum_insert ha, Finset.sum_eq_zero (fun u hu => by rw [zeroes u hu,zero_mul]),add_zero,pmon] at hn
      exact (mul_eq_zero.mp hn).resolve_right (zpow_ne_zero _ (by norm_num))
    exact zeroes μ hu


variable {k : Type} [Field k] [Fintype k] {H : Subgroup (LGroup k (2*m))}
    {d : Wt m → H}

set_option maxHeartbeats 2400000 in
theorem weyl_of_sph (hd : ∀ μ, A (d μ) = tor k (expand μ))
    (hi : ∀ μ, A (d μ)⁻¹ = tor k (-(expand μ)))
    (hc : CartanExists d) (ih : Ih d)
    (hs : ∀ z, goodZ z → ∀ w, goodZ (zact w z) → sph d (zact w z) = sph d z)
    (f : H → ℂ) (hf : Hecke d f) (w : Weyl m) (μ : Wt m) :
    coeff d (δ k) f (signed w μ) = coeff d (δ k) f μ := by
  let c := coeff d (δ k) f
  have fc : Set.Finite (Function.support c) := coeff_finite hd hi (δ k) hf
  let S := fc.toFinset ∪ (fc.preimage (signed_equiv w).injective.injOn).toFinset
  have left (u) (hu : u ∉ S) : c u = 0 := by
    by_contra h
    exact hu (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr h))
  have right (u) (hu : u ∉ S) : c (signed w u) = 0 := by
    by_contra h
    exact hu (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr h))
  by_cases hm : μ ∈ S
  · apply sub_eq_zero.mp
    refine independent S (fun u => c (signed w u) - c u) ?_ μ hm
    intro y
    filter_upwards [generic y,generic_signed y w] with n hn hn'
    let z := param (ray (direction m) y n)
    have bf := bi_of_hecke hd hi hf
    have he : ev d f (zact w z) = ev d f z := by
      rw [ev_as_integral hd hi hc ih bf,ev_as_integral hd hi hc ih bf,hs z hn w hn']
    unfold ev at he
    let e := Equiv.ofBijective _ (signed_equiv w)
    rw [← e.tsum_eq] at he
    change (∑' u, c (signed w u) * mon (zact w z) (signed w u)) = ∑' u, c u * mon z u at he
    simp only [signed_mon] at he
    rw [tsum_eq_sum (s := S) (fun u hu => mul_eq_zero_of_left (right u hu) _),
        tsum_eq_sum (s := S) (fun u hu => mul_eq_zero_of_left (left u hu) _)] at he
    simp only [sub_mul,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr he
  exact (right μ hm).trans (left μ hm).symm

theorem orbit_sph (hc : CartanExists d) {P : ℂ} (hp : P ≠ 0)
    (F : Wt m → (Fin m → ℂˣ) → ℂ)
    (hm : ∀ z, goodZ z → ∀ μ, Dom μ →
     sph d z (d μ) * P = δ k μ * ∑ w : Weyl m, F μ (zact w z))
    (z : Fin m → ℂˣ) (hz : goodZ z) (w : Weyl m) (hw : goodZ (zact w z)) :
    sph d (zact w z) = sph d z := by
  funext x
  obtain ⟨μ,hμ,u,hu,v,hv,hx⟩ := hc x
  rw [hx,sph_bi d _ _ hu _ hv,sph_bi d _ _ hu _ hv]
  apply mul_right_cancel₀ hp
  rw [hm _ hw μ hμ,hm _ hz μ hμ,orbit]

end SpLocal
end

namespace SpResults
theorem fromDecompositionsAndFormula :
∀ (k : Type) [Field k] [Fintype k] (m : ℕ), 1 ≤ m →
let F := LaurentSeries k
let O : Subring F := LaurentSeries.powerSeries_as_subring k
let J : Matrix (Fin (2 * m)) (Fin (2 * m)) F :=
  Matrix.of fun i j => if i.1 + j.1 + 1 = 2 * m then (if i.1 < m then (1 : F) else -1) else 0
let G : Subgroup (Matrix.GeneralLinearGroup (Fin (2 * m)) F) :=
  Subgroup.closure { g | g.val.transpose * J * g.val = J }
let K : Subgroup G := ((Matrix.GeneralLinearGroup.map O.subtype).range).comap G.subtype
let N : Subgroup G := Subgroup.closure { g : G | (∀ i : Fin (2 * m), g.1.val i i = 1) ∧ (∀ i j : Fin (2 * m), j < i → g.1.val i j = 0) }
let N_O : Subgroup N := K.comap N.subtype
let diagPow : (Fin m → ℤ) → G := fun μ =>
  let expAt : Fin (2 * m) → ℤ := fun i =>
    if h : i.1 < m then μ ⟨i.1, h⟩ else -(μ ⟨2 * m - 1 - i.1, by omega⟩)
  ⟨Units.mk
    (Matrix.diagonal (fun i : Fin (2 * m) => (HahnSeries.single (expAt i) (1 : k) : F)))
    (Matrix.diagonal (fun i : Fin (2 * m) => (HahnSeries.single (-(expAt i)) (1 : k) : F)))
    (by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one
      ext i
      rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]
      rfl)
    (by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one
      ext i
      rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]
      rfl),
   Subgroup.subset_closure (by
     apply Matrix.ext
     intro i j
     change ((Matrix.diagonal (fun r : Fin (2 * m) => (HahnSeries.single (expAt r) (1 : k) : F))).transpose * J *
       Matrix.diagonal (fun r : Fin (2 * m) => (HahnSeries.single (expAt r) (1 : k) : F))) i j = J i j
     rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
     by_cases hij : i.1 + j.1 + 1 = 2 * m
     · have hsum : expAt i + expAt j = 0 := by
         by_cases hi : i.1 < m
         · have hj : ¬ j.1 < m := by omega
           have hidx : (⟨2 * m - 1 - j.1, by omega⟩ : Fin m) = ⟨i.1, hi⟩ := by apply Fin.ext; dsimp only; omega
           simp [expAt, hi, hj, hidx]
         · have hj : j.1 < m := by omega
           have hidx : (⟨2 * m - 1 - i.1, by omega⟩ : Fin m) = ⟨j.1, hj⟩ := by apply Fin.ext; dsimp only; omega
           simp [expAt, hi, hj, hidx]
       have hprod : (HahnSeries.single (expAt i) (1 : k) : F) * (HahnSeries.single (expAt j) (1 : k) : F) = 1 := by
         rw [HahnSeries.single_mul_single, hsum, mul_one]; rfl
       calc
         (HahnSeries.single (expAt i) (1 : k) : F) * J i j * (HahnSeries.single (expAt j) (1 : k) : F)
             = ((HahnSeries.single (expAt i) (1 : k) : F) * (HahnSeries.single (expAt j) (1 : k) : F)) * J i j := by ring
         _ = J i j := by rw [hprod, one_mul]
     · simp [J, hij])⟩
let Dom : (Fin m → ℤ) → Prop := fun μ => (∀ i j : Fin m, i ≤ j → μ j ≤ μ i) ∧ (∀ i : Fin m, 0 ≤ μ i)
let W := (Fin m → Bool) × Equiv.Perm (Fin m)
let wActMu : W → (Fin m → ℤ) → (Fin m → ℤ) := fun w μ i => if w.1 i then -(μ (w.2 i)) else μ (w.2 i)
let wActZ : W → (Fin m → ℂˣ) → (Fin m → ℂˣ) := fun w z i => if w.1 i then (z (w.2 i))⁻¹ else z (w.2 i)
let wLen : W → ℕ := fun w =>
  Finset.card (Finset.filter (fun i : Fin m => w.1 i = true) Finset.univ) +
  Finset.card (Finset.filter (fun p : Fin m × Fin m => p.1 < p.2 ∧ ((w.2 p.1 < w.2 p.2 ∧ w.1 p.1 = true) ∨ (w.2 p.2 < w.2 p.1 ∧ w.1 p.2 = false))) Finset.univ) +
  Finset.card (Finset.filter (fun p : Fin m × Fin m => p.1 < p.2 ∧ ((w.2 p.1 < w.2 p.2 ∧ w.1 p.1 = true) ∨ (w.2 p.2 < w.2 p.1 ∧ w.1 p.2 = true))) Finset.univ)
let deltaHalf : (Fin m → ℤ) → ℂ := fun μ =>
  ((Fintype.card k : ℂ) ^ (-(Finset.sum Finset.univ (fun i : Fin m => ((m - i.1 : ℕ) : ℤ) * μ i))))
let HeckeFn : (G → ℂ) → Prop := fun f =>
  (∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ g : G, f (k₁ * g * k₂) = f g) ∧
  (∃ S : Finset (Fin m → ℤ), ∀ g : G, f g ≠ 0 → ∃ μ ∈ S, Dom μ ∧ ∃ k₁ ∈ K, ∃ k₂ ∈ K, g = k₁ * diagPow μ * k₂)
let conv : (G → ℂ) → (G → ℂ) → (G → ℂ) := fun f₁ f₂ g =>
  ∑' x : G ⧸ K, f₁ (Quotient.out x) * f₂ ((Quotient.out x)⁻¹ * g)
let act : (G → ℂ) → (G → ℂ) → (G → ℂ) := fun f φ g =>
  ∑' x : G ⧸ K, f (Quotient.out x) * φ (g * Quotient.out x)
let satCoeff : (G → ℂ) → (Fin m → ℤ) → ℂ := fun f μ =>
  deltaHalf μ * (∑' u : N ⧸ N_O, f (diagPow μ * (Quotient.out u).1))
let satEval : (G → ℂ) → (Fin m → ℂˣ) → ℂ := fun f z =>
  ∑' μ : Fin m → ℤ, satCoeff f μ * Finset.prod Finset.univ (fun i : Fin m => (z i : ℂ) ^ (μ i))
SpLocal.CartanExists diagPow →
SpLocal.Ih diagPow →
(∀ z : Fin m → ℂˣ,
  (∀ i : Fin m, (z i : ℂ) ≠ 1 ∧ (z i : ℂ) ≠ -1) →
  (∀ i j : Fin m, i ≠ j → (z i : ℂ) ≠ (z j : ℂ) ∧ (z i : ℂ) * (z j : ℂ) ≠ 1) →
    (∀ μ : Fin m → ℤ, Dom μ →
      SpLocal.sph diagPow z (diagPow μ) * (Finset.sum Finset.univ (fun w : W => ((Fintype.card k : ℂ)⁻¹) ^ (wLen w))) =
      deltaHalf μ * Finset.sum Finset.univ (fun w : W =>
        let wz := wActZ w z
        (Finset.prod Finset.univ (fun i : Fin m =>
          ((1 - (Fintype.card k : ℂ)⁻¹ * (wz i : ℂ)⁻¹) / (1 - (wz i : ℂ)⁻¹)) *
          Finset.prod (Finset.filter (fun j : Fin m => i < j) Finset.univ) (fun j =>
            ((1 - (Fintype.card k : ℂ)⁻¹ * (wz j : ℂ) * (wz i : ℂ)⁻¹) / (1 - (wz j : ℂ) * (wz i : ℂ)⁻¹)) *
            ((1 - (Fintype.card k : ℂ)⁻¹ * (wz i : ℂ)⁻¹ * (wz j : ℂ)⁻¹) / (1 - (wz i : ℂ)⁻¹ * (wz j : ℂ)⁻¹))))) *
        Finset.prod Finset.univ (fun i : Fin m => (wz i : ℂ) ^ (μ i))))) →
(∀ g : G, ∃! μ : Fin m → ℤ, Dom μ ∧ ∃ k₁ ∈ K, ∃ k₂ ∈ K, g = k₁ * diagPow μ * k₂) ∧
(∀ μ : Fin m → ℤ, Set.Finite { x : G ⧸ K | ∃ k₁ ∈ K, ∃ k₂ ∈ K, x = QuotientGroup.mk (k₁ * diagPow μ * k₂) }) ∧
(∀ f₁ f₂ : G → ℂ, HeckeFn f₁ → HeckeFn f₂ →
  HeckeFn (conv f₁ f₂) ∧
  (∀ z : Fin m → ℂˣ, satEval (conv f₁ f₂) z = satEval f₁ z * satEval f₂ z)) ∧
(∀ f : G → ℂ, HeckeFn f →
  Set.Finite { μ : Fin m → ℤ | satCoeff f μ ≠ 0 } ∧
  (∀ w : W, ∀ μ : Fin m → ℤ, satCoeff f (wActMu w μ) = satCoeff f μ)) ∧
(∀ c : (Fin m → ℤ) → ℂ, Set.Finite { μ : Fin m → ℤ | c μ ≠ 0 } →
  (∀ w : W, ∀ μ : Fin m → ℤ, c (wActMu w μ) = c μ) →
  ∃! f : G → ℂ, HeckeFn f ∧ ∀ μ : Fin m → ℤ, satCoeff f μ = c μ) ∧
(∀ z : Fin m → ℂˣ,
  (∀ i : Fin m, (z i : ℂ) ≠ 1 ∧ (z i : ℂ) ≠ -1) →
  (∀ i j : Fin m, i ≠ j → (z i : ℂ) ≠ (z j : ℂ) ∧ (z i : ℂ) * (z j : ℂ) ≠ 1) →
  ∃! ω : G → ℂ,
    ω 1 = 1 ∧
    (∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ g : G, ω (k₁ * g * k₂) = ω g) ∧
    (∀ f : G → ℂ, HeckeFn f → ∀ g : G, act f ω g = satEval f z * ω g) ∧
    (∀ μ : Fin m → ℤ, Dom μ →
      ω (diagPow μ) * (Finset.sum Finset.univ (fun w : W => ((Fintype.card k : ℂ)⁻¹) ^ (wLen w))) =
      deltaHalf μ * Finset.sum Finset.univ (fun w : W =>
        let wz := wActZ w z
        (Finset.prod Finset.univ (fun i : Fin m =>
          ((1 - (Fintype.card k : ℂ)⁻¹ * (wz i : ℂ)⁻¹) / (1 - (wz i : ℂ)⁻¹)) *
          Finset.prod (Finset.filter (fun j : Fin m => i < j) Finset.univ) (fun j =>
            ((1 - (Fintype.card k : ℂ)⁻¹ * (wz j : ℂ) * (wz i : ℂ)⁻¹) / (1 - (wz j : ℂ) * (wz i : ℂ)⁻¹)) *
            ((1 - (Fintype.card k : ℂ)⁻¹ * (wz i : ℂ)⁻¹ * (wz j : ℂ)⁻¹) / (1 - (wz i : ℂ)⁻¹ * (wz j : ℂ)⁻¹))))) *
        Finset.prod Finset.univ (fun i : Fin m => (wz i : ℂ) ^ (μ i))))) := by

  intro k _ _ m hm F O J G K N N_O d Dom W wActMu wActZ wLen deltaHalf HeckeFn conv act satCoeff satEval
  intro hc ih hmac
  have hd : ∀ μ, SpLocal.A (d μ) = SpLocal.tor k (SpLocal.expand μ) := fun μ => rfl
  have hi : ∀ μ, SpLocal.A (d μ)⁻¹ = SpLocal.tor k (-(SpLocal.expand μ)) := fun μ => rfl
  let term := fun (μ : Fin m → ℤ) (wz : Fin m → ℂˣ) =>
        (Finset.prod Finset.univ (fun i : Fin m =>
          ((1 - (Fintype.card k : ℂ)⁻¹ * (wz i : ℂ)⁻¹) / (1 - (wz i : ℂ)⁻¹)) *
          Finset.prod (Finset.filter (fun j : Fin m => i < j) Finset.univ) (fun j =>
            ((1 - (Fintype.card k : ℂ)⁻¹ * (wz j : ℂ) * (wz i : ℂ)⁻¹) / (1 - (wz j : ℂ) * (wz i : ℂ)⁻¹)) *
            ((1 - (Fintype.card k : ℂ)⁻¹ * (wz i : ℂ)⁻¹ * (wz j : ℂ)⁻¹) / (1 - (wz i : ℂ)⁻¹ * (wz j : ℂ)⁻¹))))) *
        Finset.prod Finset.univ (fun i : Fin m => (wz i : ℂ) ^ (μ i))
  have hp := SpLocal.poincare_ne (Fintype.card_pos (α := k)) wLen
  have horb := SpLocal.orbit_sph hc hp term (fun z hz => hmac z hz.1 hz.2)
  exact SpResults.fromGeometry k m hm hc ih (SpLocal.weyl_of_sph hd hi hc ih horb) hmac

end SpResults
