import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.LinesFinal

/-!
Lemma lines24, extended form: the test list is nonempty, and each test is individually
solvable by constant-type forms `π w^d`, `κ w^(d+1)` with `π, κ` divisible by `2^(2k+1)`.
-/

namespace SurfaceCore

open MvPolynomial

namespace LCfg

variable (C : LCfg)

theorem evC_pt (r b π : ℤ) (k : ℕ) :
    eval (![r, b ^ 2, 1] : Fin 3 → ℤ) (MvPolynomial.C π * X 2 ^ k) = π := by
  simp

theorem valC (τ : Test) (π κ : ℤ) (e k : ℕ) :
    τ.val (MvPolynomial.C π * X 2 ^ k) (MvPolynomial.C κ * X 2 ^ (k + 1)) e =
      (if τ.sq then (π : ℚ) ^ 2 else 0) + τ.α * π + τ.β * κ + τ.c0 + τ.c1 * e := by
  simp only [Test.val, Test.pt, evC_pt]

theorem diff_dvd_Dd (a b : ℕ) (ha : a ∈ C.R) (hb : b ∈ C.R) (hab : a ≠ b) :
    (mh a - mh b) ∣ C.Dd := by
  unfold Dd
  have h1 : (if b = a then (1 : ℤ) else mh a - mh b) ∣
      ∏ y ∈ C.R, (if b = y then (1 : ℤ) else mh y - mh b) := Finset.dvd_prod_of_mem _ ha
  have h2 := Finset.dvd_prod_of_mem
    (fun x => ∏ y ∈ C.R, (if x = y then (1 : ℤ) else mh y - mh x)) hb
  rw [if_neg (Ne.symm hab)] at h1
  exact dvd_trans h1 h2

theorem gate_slot (w j : ℕ) (hw : w ∈ C.R) (hj : j ∉ C.R) (f : Quad) (lam : ℚ) (l : ℤ)
    (hlam : lam = (l : ℚ)) (hl : l ∣ C.Dd) (_hl0 : l ≠ 0) (r b : ℤ) (e : ℕ) :
    ∃ π κ : ℤ, (2 : ℤ) ^ (2 * (2 * C.d + 2) + 1) ∣ π ∧
      (2 : ℤ) ^ (2 * (2 * C.d + 2) + 1) ∣ κ ∧
      (mkT r b f (C.Kp w j) lam (C.Kq w j)).val (MvPolynomial.C π * MvPolynomial.X 2 ^ C.d)
        (MvPolynomial.C κ * MvPolynomial.X 2 ^ (C.d + 1)) e = 0 := by
  obtain ⟨K, hK⟩ := hl
  have hwJ : w ∉ C.J := by rw [C.mem_J]; rw [C.mem_R] at hw; omega
  have hKq := C.Kq_ne w j hwJ
  refine ⟨0, C.Lc * K * mh w * mh j * C.ps j * C.ps' w j * f.c, dvd_zero _, ?_, ?_⟩
  · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right
      (Dvd.dvd.mul_right (dvd_mul_right C.Lc K) _) _) _) _) _
  · rw [mkT_val _ _ _ _ _ _ (C.Kp_ne _ _ hj), evC_pt, evC_pt]
    have key : lam * ((C.Lc * K * mh w * mh j * C.ps j * C.ps' w j * f.c : ℤ) : ℚ) =
        f.c * C.Kq w j := by
      unfold Kq Bs; rw [hlam, hK]; push_cast; ring
    rw [← mul_div_assoc, key, mul_div_assoc, div_self hKq]
    simp [Quad.ev]

theorem wire_mem (i : Fin C.n) : i.val ∈ C.R := by
  have := i.isLt; have := C.hn; rw [C.mem_R]; omega

theorem opl_notR (u : Fin C.gs.length) : C.opl u ∉ C.R := by
  rw [C.mem_R]; unfold opl; omega

theorem aux_notR : C.aux ∉ C.R := by
  rw [C.mem_R]; unfold aux; omega

theorem mh_sub_ne {a b : Fin C.n} (h : a ≠ b) : mh a.val - mh b.val ≠ 0 := by
  intro e; exact h (Fin.ext (mh_inj (by linarith)))

theorem gate_solv (u : Fin C.gs.length) (e : ℕ) : ∀ τ ∈ C.gTests u,
    ∃ π κ : ℤ, (2 : ℤ) ^ (2 * (2 * C.d + 2) + 1) ∣ π ∧
      (2 : ℤ) ^ (2 * (2 * C.d + 2) + 1) ∣ κ ∧
      τ.val (MvPolynomial.C π * MvPolynomial.X 2 ^ C.d)
        (MvPolynomial.C κ * MvPolynomial.X 2 ^ (C.d + 1)) e = 0 := by
  have hd := C.hdist _ (List.get_mem C.gs u)
  obtain ⟨d12, d13, d23⟩ := hd
  intro τ hτ
  simp only [gTests, List.mem_cons, List.not_mem_nil, or_false] at hτ
  rcases hτ with rfl | rfl | rfl
  · exact C.gate_slot _ _ (C.wire_mem _) (C.opl_notR u) _ _ (mh (C.gs.get u).i2.val -
      mh (C.gs.get u).i3.val) (by push_cast; ring)
      (C.diff_dvd_Dd _ _ (C.wire_mem _) (C.wire_mem _) (fun e => d23 (Fin.ext e)))
      (C.mh_sub_ne d23) _ _ e
  · exact C.gate_slot _ _ (C.wire_mem _) (C.opl_notR u) _ _ (mh (C.gs.get u).i3.val -
      mh (C.gs.get u).i1.val) (by push_cast; ring)
      (C.diff_dvd_Dd _ _ (C.wire_mem _) (C.wire_mem _) (fun e => d13 (Fin.ext e.symm)))
      (C.mh_sub_ne (Ne.symm d13)) _ _ e
  · exact C.gate_slot _ _ (C.wire_mem _) (C.opl_notR u) _ _ (mh (C.gs.get u).i1.val -
      mh (C.gs.get u).i2.val) (by push_cast; ring)
      (C.diff_dvd_Dd _ _ (C.wire_mem _) (C.wire_mem _) (fun e => d12 (Fin.ext e)))
      (C.mh_sub_ne d12) _ _ e

theorem tests_solv (e : ℕ) : ∀ τ ∈ C.tests,
    ∃ π κ : ℤ, (2 : ℤ) ^ (2 * (2 * C.d + 2) + 1) ∣ π ∧
      (2 : ℤ) ^ (2 * (2 * C.d + 2) + 1) ∣ κ ∧
      τ.val (MvPolynomial.C π * MvPolynomial.X 2 ^ C.d)
        (MvPolynomial.C κ * MvPolynomial.X 2 ^ (C.d + 1)) e = 0 := by
  intro τ hτ
  simp only [tests, List.mem_append, List.mem_singleton] at hτ
  rcases hτ with (((h | h) | h) | h) | rfl
  · simp only [tP, List.mem_map] at h
    obtain ⟨p, -, rfl⟩ := h
    exact ⟨0, 0, dvd_zero _, dvd_zero _, by rw [valC]; simp⟩
  · simp only [tQ0, List.mem_map] at h
    obtain ⟨l, -, rfl⟩ := h
    exact ⟨0, 0, dvd_zero _, dvd_zero _, by rw [valC]; simp⟩
  · simp only [tQ, List.mem_map] at h
    obtain ⟨p, -, rfl⟩ := h
    exact ⟨0, 0, dvd_zero _, dvd_zero _, by rw [valC]; simp⟩
  · simp only [tG, List.mem_flatMap] at h
    obtain ⟨u, -, hu⟩ := h
    exact C.gate_solv u e τ hu
  · refine ⟨C.Bs * C.om C.pin.val * C.pi' C.pin.val C.aux * e, 0, ?_, dvd_zero _, ?_⟩
    · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right
        (dvd_mul_right C.Lc C.Dd) _) _) _
    · have hK := C.Kp_ne C.pin.val C.aux C.aux_notR
      rw [valC]
      simp only [tPin, Bool.false_eq_true, if_false]
      have h1 : (C.Bs : ℚ) ≠ 0 := by exact_mod_cast C.Bs_ne
      have h2 : (C.om C.pin.val : ℚ) ≠ 0 := by exact_mod_cast C.om_ne _
      have h3 : (C.pi' C.pin.val C.aux : ℚ) ≠ 0 := by exact_mod_cast C.pi_ne _ _ C.aux_notR
      unfold Kp
      push_cast
      field_simp
      ring

end LCfg

/-- Lemma lines24, extended: nonempty test list and individually solvable tests. -/
theorem lines_ext (W : ℕ → Prop) (hW : REPred W) : ∃ (d : ℕ) (tests : List Test),
    tests ≠ [] ∧
    (∀ τ ∈ tests, ¬ IsSquare τ.r) ∧
    (∀ (e : ℕ) (p q : P3), p.IsHomogeneous d → q.IsHomogeneous (d + 1) →
      (∀ τ ∈ tests, τ.val p q e = 0) → W e) ∧
    (∀ e : ℕ, W e → ∃ p q : P3, p.IsHomogeneous d ∧ q.IsHomogeneous (d + 1) ∧
      (∀ s, (2 : ℤ) ^ (2 * (2 * d + 2) + 1) ∣ p.coeff s) ∧
      (∀ s, (2 : ℤ) ^ (2 * (2 * d + 2) + 1) ∣ q.coeff s) ∧
      q.coeff (Finsupp.single 0 (d + 1)) = 0 ∧ ∀ τ ∈ tests, τ.val p q e = 0) ∧
    (∀ (e : ℕ), ∀ τ ∈ tests, ∃ π κ : ℤ, (2 : ℤ) ^ (2 * (2 * d + 2) + 1) ∣ π ∧
      (2 : ℤ) ^ (2 * (2 * d + 2) + 1) ∣ κ ∧
      τ.val (MvPolynomial.C π * MvPolynomial.X 2 ^ d) (MvPolynomial.C κ * MvPolynomial.X 2 ^ (d + 1)) e = 0) := by
  obtain ⟨m0, A, hc⟩ := circuit_re W hW
  obtain ⟨s, hs⟩ := exists_chain_len A m0
  obtain ⟨n, gs, pin, hn, hg, hdist, hcomp, hsound⟩ := hc s
  let C : LCfg := ⟨n, gs, pin, A + m0 * s + 1, by omega, by omega, by omega, hdist⟩
  refine ⟨C.d, C.tests, List.ne_nil_of_mem (a := C.tPin) (by simp [LCfg.tests]),
    C.tests_nonsq, ?_, ?_, C.tests_solv⟩
  · intro e p q hp hq hT
    obtain ⟨x, hgx, hpx, hint⟩ := C.dir1 e p q hp hq hT
    set M0 : ℤ := C.Bs * ∏ i ∈ C.R, C.om i
    have hM0 : M0 ≠ 0 := mul_ne_zero C.Bs_ne
      (Finset.prod_ne_zero_iff.mpr (fun i _ => C.om_ne i))
    refine hsound e x M0.natAbs (Int.natAbs_pos.mpr hM0) ?_ (fun w => ?_) hgx hpx
    · have hb := C.bound
      have : 9 * (C.d + 1) ^ 3 < 2 ^ s := by
        have : C.d + 1 = A + m0 * s + 2 := rfl
        rw [this]; exact hs
      exact lt_of_le_of_lt hb (Nat.pow_lt_pow_right (by norm_num) this)
    · obtain ⟨z, hz⟩ := hint w
      have hab : ((M0.natAbs : ℕ) : ℚ) = |(M0 : ℚ)| := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs]; norm_cast; simp
      rcases abs_choice (M0 : ℚ) with h | h
      · exact ⟨z, by rw [hab, h]; exact hz⟩
      · exact ⟨-z, by rw [hab, h]; push_cast; linarith⟩
  · intro e he
    obtain ⟨xZ, hgx, hpx⟩ := hcomp e he
    exact ⟨C.pF xZ, C.qF xZ, C.pF_homog xZ, C.qF_homog xZ, C.pF_dvd xZ, C.qF_dvd xZ,
      C.qF_coeff0 xZ, C.dir2 e xZ hgx hpx⟩

end SurfaceCore
