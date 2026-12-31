
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.BruhatTits.Smith
import Mathlib.GroupTheory.DoubleCoset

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
