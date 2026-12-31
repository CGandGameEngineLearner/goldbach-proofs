import Mathlib

open Matrix Polynomial

private theorem minorExists {K I J : Type} [Field K] [Fintype I] [DecidableEq I]
    (A : Matrix J I K) (h : Function.Injective A.mulVec) :
    ∃ e : I → J, (A.submatrix e id).det ≠ 0 := by
  classical
  have hs : Submodule.span K (Set.range A.row) = ⊤ :=
    span_flip_eq_top_iff_linearIndependent.mpr (Matrix.mulVec_injective_iff.mp h)
  obtain ⟨κ, g, _, hg, hli⟩ := exists_linearIndependent' K A.row
  let b := Module.Basis.mk hli (hg.trans hs).ge
  letI := @Fintype.ofFinite κ (Module.Finite.finite_basis b)
  let e : I ≃ κ := Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_pi])
  refine ⟨g ∘ e, ?_⟩
  apply IsUnit.ne_zero
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.linearIndependent_row_iff_isUnit.mp
  exact hli.comp e e.injective

private theorem ordFamily {K T : Type} [Field K] (f : T → Polynomial K)
    (h : ∃ n : ℕ, ∃ t, ¬ X ^ (n+1) ∣ f t) :
    ∃ n : ℕ, (∀ t, X ^ n ∣ f t) ∧ (∃ t, ¬ X ^ (n+1) ∣ f t) := by
  classical
  refine ⟨Nat.find h, ?_, Nat.find_spec h⟩
  intro t
  by_cases e : Nat.find h = 0
  · rw [e, pow_zero]
    exact one_dvd _
  by_contra he
  exact Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega)
    ⟨t, by rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find h)]⟩

private theorem colDet {K I J : Type} [CommRing K] [Fintype I] [DecidableEq I]
    (A : Matrix J I K) (e : I → J) (j : I) (k : J) :
    A.mulVec (fun i => (A.submatrix e id).adjugate i j) k =
      (A.submatrix (Function.update e j k) id).det := by
  have he : A.submatrix (Function.update e j k) id =
      (A.submatrix e id).updateRow j (A k) := by
    ext i r
    by_cases hi : i = j
    · subst i
      simp
    · simp [hi, Matrix.updateRow_ne]
  rw [he, ← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec,
    ← Matrix.adjugate_transpose]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

set_option maxHeartbeats 400000 in
theorem Conjectures.Liuxiv.V1SharpRectangularJet : (∀ (K I J : Type) [Field K] [Fintype I] [DecidableEq I] [Nonempty I]
  (A : Matrix J I (Polynomial K)),
  Function.Injective (A.map (Polynomial.evalRingHom (1 : K))).mulVec →
  let X : Polynomial K := Polynomial.X
  let B := fun e : I → J => A.submatrix e id
  ∃ d c : ℕ, c ≤ d ∧
    (∀ e, X ^ d ∣ (B e).det) ∧ (∃ e, ¬ X ^ (d + 1) ∣ (B e).det) ∧
    (∀ e i j, X ^ c ∣ (B e).adjugate i j) ∧
    (∃ e i j, ¬ X ^ (c + 1) ∣ (B e).adjugate i j) ∧
    (∀ m r : ℕ,
      (∀ u : I → Polynomial K, (∀ j, X ^ m ∣ A.mulVec u j) →
        ∀ i, X ^ (r + 1) ∣ u i) ↔ d - c + r + 1 ≤ m) ∧
    ∃ v : I → Polynomial K, (∃ i, (v i).eval 0 ≠ 0) ∧
      ∀ j, X ^ (d - c) ∣ A.mulVec v j) := by
  classical
  intro K I J _ _ _ _ A h X B
  obtain ⟨e₀, he₀⟩ := minorExists _ h
  have hn : (B e₀).det ≠ 0 := by
    intro h0
    apply he₀
    change ((evalRingHom (1 : K)).mapMatrix (B e₀)).det = 0
    rw [← RingHom.map_det, h0, map_zero]
  have hD : ∃ n : ℕ, ∃ e, ¬ X ^ (n+1) ∣ (B e).det := by
    refine ⟨(B e₀).det.natDegree, e₀, fun hh => ?_⟩
    exact leadingCoeff_ne_zero.mpr hn ((X_pow_dvd_iff.mp hh) _ (Nat.lt_succ_self _))
  obtain ⟨d, hd, e, he⟩ := ordFamily (fun e => (B e).det) hD
  have hC : ∃ t : (I → J) × I × I, ¬ X ^ (d+1) ∣ (B t.1).adjugate t.2.1 t.2.2 := by
    by_contra! H
    apply he
    let j := Classical.arbitrary I
    rw [Matrix.det_eq_sum_mul_adjugate_row _ j]
    exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (H ⟨e,k,j⟩) _
  obtain ⟨c, hca, ⟨f, i, j⟩, hf⟩ := ordFamily
    (fun t : (I → J) × I × I => (B t.1).adjugate t.2.1 t.2.2) ⟨d, hC⟩
  have hc (g : I → J) (s t : I) : X ^ c ∣ (B g).adjugate s t := hca ⟨g,s,t⟩
  have hcd : c ≤ d := by
    by_contra! H
    obtain ⟨t, ht⟩ := hC
    exact ht ((pow_dvd_pow _ H).trans (hca t))
  choose v hv using fun s => hc f s j
  have hi : ¬ X ∣ v i := by
    intro H
    apply hf
    change X ^ (c + 1) ∣ (B f).adjugate i j
    rw [hv, pow_succ]
    exact mul_dvd_mul_left _ H
  have hv' (k : J) : X ^ (d-c) ∣ A.mulVec v k := by
    have H := hd (Function.update f j k)
    change X ^ d ∣ (A.submatrix (Function.update f j k) id).det at H
    rw [← colDet] at H
    have hh : (fun s => (A.submatrix f id).adjugate s j) = X ^ c • v := funext hv
    rw [hh, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at H
    apply (mul_dvd_mul_iff_left (pow_ne_zero c (show X ≠ 0 from X_ne_zero))).mp
    rwa [← pow_add, Nat.add_sub_of_le hcd]
  refine ⟨d, c, hcd, hd, ⟨e, he⟩, hc, ⟨f,i,j,hf⟩, ?_, v, ⟨i, ?_⟩, hv'⟩
  · intro m r
    constructor
    · intro H
      by_contra! hh
      have H' := H (X ^ r • v) (fun k => by
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        apply (pow_dvd_pow X (show m ≤ r + (d-c) by omega)).trans
        rw [pow_add]
        exact mul_dvd_mul_left _ (hv' k)) i
      rw [Pi.smul_apply, smul_eq_mul, pow_succ] at H'
      exact hi ((mul_dvd_mul_iff_left (pow_ne_zero r (show X ≠ 0 from X_ne_zero))).mp H')
    · intro hh u hu s
      obtain ⟨w, hw⟩ := hd e
      have hw' : ¬ X ∣ w := by
        intro H
        apply he
        rw [hw, pow_succ]
        exact mul_dvd_mul_left _ H
      have H : X ^ (c + m) ∣ ((B e).adjugate.mulVec ((B e).mulVec u)) s := by
        rw [pow_add]
        exact Finset.dvd_sum fun t _ => mul_dvd_mul (hc e s t) (hu (e t))
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.smul_apply, smul_eq_mul, hw, mul_assoc] at H
      apply (show Prime X from Polynomial.prime_X).pow_dvd_of_dvd_mul_left _ hw'
      apply (mul_dvd_mul_iff_left (pow_ne_zero d (show X ≠ 0 from X_ne_zero))).mp
      rw [← pow_add]
      exact (pow_dvd_pow X (by omega : d + (r+1) ≤ c + m)).trans H
  · exact fun H => hi (X_dvd_iff.mpr ((coeff_zero_eq_eval_zero _).trans H))
