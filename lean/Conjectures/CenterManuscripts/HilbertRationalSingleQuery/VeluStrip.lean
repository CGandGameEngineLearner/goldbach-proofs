import Conjectures.CenterManuscripts.HilbertRationalSingleQuery.VeluLocal
import Mathlib.RingTheory.Polynomial.UniqueFactorization

open Polynomial Finset

namespace VeluStrip

section MainTheorems

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K]

/-- The cleared discrepancy polynomial `veluDiffPoly` vanishes identically for any `VeluKernel`. -/
theorem veluDiffPoly_eq_zero {A B : K} (G : VeluKernel A B) :
    veluDiffPoly A B G.pos = 0 := by
  have hdvd : veluQ G.pos ^ 6 ∣ veluDiffPoly A B G.pos := by
    rw [veluQ, ← Finset.prod_pow]
    refine Finset.prod_dvd_of_coprime ?_ (fun Q hQ => veluDiffPoly_dvd_at_point G hQ)
    intro Q₁ hQ₁ Q₂ hQ₂ hne
    have hxne : Q₁.1 ≠ Q₂.1 := fun h => hne (G.pos_x_inj Q₁ hQ₁ Q₂ hQ₂ h)
    exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hxne).isUnit).pow
  by_contra hne
  have hle : (veluQ G.pos ^ 6).natDegree ≤ (veluDiffPoly A B G.pos).natDegree :=
    natDegree_le_of_dvd hdvd hne
  rw [natDegree_pow, veluQ_natDegree] at hle
  exact leadingCoeff_ne_zero.mpr hne (veluDiffPoly_coeff_eq_zero_of_ge A B G.pos hle)

/-- General Vélu curve preservation theorem for any finite odd-order subgroup `G`. -/
theorem velu_on_curve {A B x y : K} (G : VeluKernel A B)
    (hxy : shortEq A B x y) (hx : ∀ Q ∈ G.pos, x ≠ Q.1) :
    shortEq (veluA A G.pos) (veluB A B G.pos) (veluX A G.pos x) (veluY A G.pos x y) := by
  have h0 := veluDiffPoly_eval₂ (RingHom.id K) A B G.pos hx
  rw [veluDiffPoly_eq_zero G, eval₂_zero, zero_div] at h0
  simp only [RingHom.id_apply] at h0
  unfold shortEq at hxy ⊢
  rw [veluY, veluX, veluRy, mul_pow, hxy]
  linear_combination -h0

private lemma prime_dvd_finset_prod {R : Type*} [CommSemiring R] {ι : Type*} [DecidableEq ι]
    {p : R} (hp : Prime p) {s : Finset ι} {f : ι → R} (h : p ∣ s.prod f) :
    ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction_on with
  | empty => simp at h; exact False.elim (hp.not_isUnit (isUnit_of_dvd_one h))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · rcases ih h2 with ⟨i, hi, hid⟩; exact ⟨i, Finset.mem_insert_of_mem hi, hid⟩

/-- Non-degeneracy: quotienting a nonsingular curve by an odd-order subgroup preserves `Δ ≠ 0`. -/
theorem velu_disc_ne_zero {A B : K} (G : VeluKernel A B) (hΔ : shortDisc A B ≠ 0) :
    shortDisc (veluA A G.pos) (veluB A B G.pos) ≠ 0 := by
  classical
  intro hΔ'
  set A' := veluA A G.pos; set B' := veluB A B G.pos
  have hdisc' : 4 * A' ^ 3 + 27 * B' ^ 2 = 0 := by
    have : (-16 : K) * (4 * A' ^ 3 + 27 * B' ^ 2) = 0 := hΔ'
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hexr : ∃ r : K, A' = -3 * r ^ 2 ∧ B' = 2 * r ^ 3 := by
    by_cases hA : A' = 0
    · refine ⟨0, by simp [hA], ?_⟩
      have hB2 : B' ^ 2 = 0 :=
        (mul_eq_zero.mp (show (27 : K) * B' ^ 2 = 0 by rw [hA] at hdisc'; linear_combination hdisc')).resolve_left (by norm_num)
      simp [sq_eq_zero_iff.mp hB2]
    · refine ⟨-3 * B' / (2 * A'), ?_, ?_⟩
      · field_simp [hA]; linear_combination hdisc'
      · field_simp [hA]; linear_combination B' * hdisc'
  rcases hexr with ⟨r, hrA, hrB⟩
  set q := veluQ G.pos; set p := veluP A G.pos; set ry := veluRyNum A G.pos
  set f : K[X] := X ^ 3 + C A * X + C B
  set PU : K[X] := p - C r * q ^ 2
  set PV : K[X] := p + C (2 * r) * q ^ 2
  have hfact : f * ry ^ 2 = PU ^ 2 * PV := by
    have hd := veluDiffPoly_eq_zero G
    unfold veluDiffPoly at hd
    rw [show veluA A G.pos = A' from rfl, show veluB A B G.pos = B' from rfl, hrA, hrB] at hd
    simp only [f, ry, PU, PV, p, q, map_mul, map_neg, map_pow, map_ofNat] at hd ⊢
    linear_combination hd
  have hdegPU : PU.natDegree = 2 * G.pos.card + 1 := by
    obtain ⟨hpdeg, hpmonic⟩ := veluP_natDegree_eq A G.pos
    have hlt : (-C r * q ^ 2).degree < p.degree := by
      have hd : (-C r * q ^ 2).natDegree ≤ 2 * G.pos.card :=
        natDegree_mul_le.trans (by
          simp only [natDegree_neg, natDegree_C, natDegree_pow, zero_add]
          rw [show q = veluQ G.pos from rfl, veluQ_natDegree])
      exact (natDegree_le_iff_degree_le.mp hd).trans_lt (by
        rw [degree_eq_natDegree hpmonic.ne_zero, hpdeg]; exact_mod_cast Nat.lt_succ_self _)
    rw [show PU = p + (-C r * q ^ 2) by simp [PU, sub_eq_add_neg],
      natDegree_add_eq_left_of_degree_lt hlt, hpdeg]
  have hPU_ne : PU ≠ 0 := fun h => by simp [h] at hdegPU
  obtain ⟨π, hπirr, hπdvd⟩ := Polynomial.exists_irreducible_of_natDegree_pos (by omega : 0 < PU.natDegree)
  have hπprime : Prime π := hπirr.prime
  have hπdeg : 1 ≤ π.natDegree := by
    by_contra h0; exact hπirr.not_isUnit (isUnit_iff_degree_eq_zero.mpr (by
      rw [degree_eq_natDegree hπprime.ne_zero]; exact_mod_cast (by omega : π.natDegree = 0)))
  have hπ_ndvd_q : ¬ π ∣ q := fun hq => by
    rcases prime_dvd_finset_prod hπprime hq with ⟨Q, hQ, hlin⟩
    have hPQ : PU.eval Q.1 = 0 := by
      have h1 : X - C Q.1 ∣ π := by
        have hdeg1 : (X - C Q.1 : K[X]).natDegree = 1 := natDegree_X_sub_C Q.1
        rcases hlin with ⟨c, hc⟩
        have hc_ne : c ≠ 0 := fun h0 => by
          rw [h0, mul_zero] at hc; exact (monic_X_sub_C Q.1).ne_zero hc
        have hcd : c.natDegree = 0 := by
          have := natDegree_mul hπprime.ne_zero hc_ne
          rw [← hc, hdeg1] at this; omega
        let c0 : K := c.coeff 0
        have hc_eq : c = C c0 := eq_C_of_natDegree_eq_zero hcd
        have hc0 : c0 ≠ 0 := fun h0 => hc_ne (by rw [hc_eq, h0, map_zero])
        exact ⟨C c0⁻¹, by
          rw [hc, hc_eq, mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, mul_one]⟩
      exact dvd_iff_isRoot.mp (h1.trans hπdvd)
    have hq0 : q.eval Q.1 = 0 := by
      rw [show q = veluQ G.pos from rfl, veluQ_erase G.pos hQ]; simp
    have hval : PU.eval Q.1 = veluU Q * ((G.pos.erase Q).prod (fun Q' => Q.1 - Q'.1)) ^ 2 := by
      have hsum_ev : (G.pos.sum (fun Q' =>
            (C (veluV A Q') * (X - C Q'.1) + C (veluU Q')) *
              (G.pos.erase Q').prod (fun Q'' => X - C Q''.1) ^ 2)).eval Q.1 =
          G.pos.sum (fun Q' =>
            ((C (veluV A Q') * (X - C Q'.1) + C (veluU Q')) *
              (G.pos.erase Q').prod (fun Q'' => X - C Q''.1) ^ 2).eval Q.1) :=
        eval₂_finset_sum' (RingHom.id K) Q.1 G.pos _
      have hPU_ev : PU.eval Q.1 = Q.1 * q.eval Q.1 ^ 2 +
          (G.pos.sum (fun Q' =>
            (C (veluV A Q') * (X - C Q'.1) + C (veluU Q')) *
              (G.pos.erase Q').prod (fun Q'' => X - C Q''.1) ^ 2)).eval Q.1 -
          r * q.eval Q.1 ^ 2 := by
        simp only [PU, p, veluP, q, eval_sub, eval_add, eval_mul, eval_X, eval_pow, eval_C]
      rw [hPU_ev, hq0, hsum_ev]
      simp only [zero_pow two_ne_zero, mul_zero, zero_add, sub_zero]
      rw [Finset.sum_eq_single Q]
      · simp [eval_prod]
      · intro Q' hQ' hne
        have h0 : ((G.pos.erase Q').prod (fun Q'' => X - C Q''.1)).eval Q.1 = 0 := by
          rw [eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, hQ⟩) (by simp)
        rw [eval_mul, eval_pow, h0, zero_pow two_ne_zero, mul_zero]
      · intro h; exact False.elim (h hQ)
    rw [hval] at hPQ
    have hu_ne : veluU Q ≠ 0 := by
      rw [veluU_eq_four_sq]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (G.pos_y_ne Q hQ))
    have hpr_ne : (G.pos.erase Q).prod (fun Q' => Q.1 - Q'.1) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun Q' hQ' =>
        sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hQ').1
          (G.pos_x_inj Q' (Finset.mem_of_mem_erase hQ') Q hQ h.symm)
    exact mul_ne_zero hu_ne (pow_ne_zero 2 hpr_ne) hPQ
  let m := Nat.findGreatest (fun n => π ^ n ∣ PU) PU.natDegree
  have hm_dvd : π ^ m ∣ PU := Nat.findGreatest_spec (P := fun n => π ^ n ∣ PU)
    (show 0 ≤ PU.natDegree from Nat.zero_le _) (by simp)
  have hm_pos : 1 ≤ m := Nat.le_findGreatest (by omega) (by simpa using hπdvd)
  have hm_max : ¬ π ^ (m + 1) ∣ PU := fun hd => by
    have hle : m + 1 ≤ PU.natDegree := by
      have := natDegree_le_of_dvd hd hPU_ne; rw [natDegree_pow] at this
      have := Nat.mul_le_mul_left (m + 1) hπdeg; omega
    exact absurd (Nat.le_findGreatest (P := fun n => π ^ n ∣ PU) hle hd) (by omega)
  rcases hm_dvd with ⟨h, hh⟩
  have hπ_ndvd_h : ¬ π ∣ h := fun ⟨k, hk⟩ => hm_max ⟨k, by rw [hh, hk]; ring⟩
  have hderiv : derivative PU * q - 2 * PU * derivative q = ry := by
    have hd := velu_deriv_identity A G.pos
    have : derivative PU * q - 2 * PU * derivative q =
        derivative p * q - 2 * p * derivative q := by
      simp only [PU, derivative_sub, derivative_mul, derivative_C, derivative_pow,
        zero_mul, zero_add]
      simp only [Nat.cast_ofNat, map_ofNat]
      push_cast; ring
    rw [this]; exact hd
  let c : K[X] := C (m : K) * derivative π * h * q + π * (derivative h * q - 2 * h * derivative q)
  have hry_eq : ry = π ^ (m - 1) * c := by
    rw [← hderiv, hh, derivative_mul, derivative_pow,
      show π ^ m = π ^ (m - 1) * π by rw [← pow_succ]; congr 1; omega]
    simp only [c]; ring
  have hπ_ndvd_c : ¬ π ∣ c := fun hc => by
    have h1 : π ∣ C (m : K) * derivative π * h * q := by
      have : C (m : K) * derivative π * h * q =
          c - π * (derivative h * q - 2 * h * derivative q) := by simp [c]
      rw [this]; exact dvd_sub hc (dvd_mul_right _ _)
    have hm_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hndC : ¬ π ∣ C (m : K) := fun hd => by
      have := natDegree_le_of_dvd hd (C_ne_zero.mpr hm_ne); simp at this; omega
    have hndd : ¬ π ∣ derivative π := fun hd => by
      have hdne : derivative π ≠ 0 := fun h0 => by
        have hdeg0 : π.natDegree = 0 := Polynomial.derivative_eq_zero.mp h0
        omega
      have := natDegree_le_of_dvd hd hdne
      have := natDegree_derivative_lt (by omega : π.natDegree ≠ 0); omega
    rcases hπprime.dvd_mul.mp h1 with h12 | hq'
    · rcases hπprime.dvd_mul.mp h12 with h1' | hh'
      · rcases hπprime.dvd_mul.mp h1' with hC | hd'
        · exact hndC hC
        · exact hndd hd'
      · exact hπ_ndvd_h hh'
    · exact hπ_ndvd_q hq'
  have hπ2_f : π ^ 2 ∣ f := by
    have heq : π ^ (2 * m - 2) * (f * c ^ 2) = π ^ (2 * m - 2) * (π ^ 2 * (h ^ 2 * PV)) := by
      have h1 := hfact; rw [hry_eq, hh] at h1
      calc π ^ (2 * m - 2) * (f * c ^ 2)
          = f * (π ^ (m - 1) * c) ^ 2 := by
            rw [mul_pow, ← pow_mul, show (m - 1) * 2 = 2 * m - 2 by omega]; ring
        _ = (π ^ m * h) ^ 2 * PV := h1
        _ = π ^ (2 * m - 2) * (π ^ 2 * (h ^ 2 * PV)) := by
            rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add,
              show m * 2 = 2 * m - 2 + 2 by omega]; ring
    have hcancel := mul_left_cancel₀ (pow_ne_zero (2 * m - 2) hπprime.ne_zero) heq
    exact (IsCoprime.pow (hπprime.coprime_iff_not_dvd.mpr hπ_ndvd_c)).dvd_of_dvd_mul_right
      ⟨h ^ 2 * PV, hcancel⟩
  have hf_deg : f.natDegree = 3 := by
    have hlt : (C A * X + C B : K[X]).degree < (X ^ 3 : K[X]).degree := by
      have hd : (C A * X + C B : K[X]).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (max_le
          (natDegree_mul_le.trans (by simp [natDegree_C])) (by simp [natDegree_C]))
      exact (natDegree_le_iff_degree_le.mp hd).trans_lt (by simp)
    rw [show f = X ^ 3 + (C A * X + C B) by simp [f, add_assoc],
      natDegree_add_eq_left_of_degree_lt hlt]
    simp
  have hf_ne : f ≠ 0 := fun h => by simp [h] at hf_deg
  have hπ1 : π.natDegree = 1 := by
    have := natDegree_le_of_dvd hπ2_f hf_ne; rw [natDegree_pow] at this; omega
  let α : K := -π.coeff 0 / π.coeff 1
  have hα_root : π.eval α = 0 := by
    rw [eq_X_add_C_of_natDegree_le_one hπ1.le]
    have h1 : π.coeff 1 ≠ 0 := by rw [← hπ1]; exact leadingCoeff_ne_zero.mpr hπprime.ne_zero
    simp only [eval_add, eval_mul, eval_C, eval_X, α]; field_simp [h1]; ring
  rcases hπ2_f with ⟨g, hg⟩
  have hfα : f.eval α = 0 := by rw [hg]; simp [hα_root]
  have hdfα : (derivative f).eval α = 0 := by
    rw [hg, derivative_mul, derivative_pow]; simp [hα_root]
  have he1 : α ^ 3 + A * α + B = 0 := by simpa [f] using hfα
  have he2 : 3 * α ^ 2 + A = 0 := by
    simpa [f, derivative_add, derivative_mul, derivative_pow] using hdfα
  have hdisc0 : 4 * A ^ 3 + 27 * B ^ 2 = 0 := by
    have hA_eq : A = -3 * α ^ 2 := by linear_combination he2
    have hB_eq : B = 2 * α ^ 3 := by linear_combination he1 - α * he2
    rw [hA_eq, hB_eq]; ring
  exact hΔ (by simp [shortDisc, hdisc0])

/-- Turnkey odd-order torsion stripping theorem. -/
theorem velu_strip_odd_torsion {A B : K} (hΔ : shortDisc A B ≠ 0)
    (P : (shortCurve A B).toAffine.Point) (p : ℕ) (hp : Odd p) (hpP : p • P = 0) :
    ∃ (G : VeluKernel A B),
      shortDisc (veluA A G.pos) (veluB A B G.pos) ≠ 0 ∧
      (G.pos.image Prod.fst).card ≤ p - 1 ∧
      ∀ x y : K, shortEq A B x y → (∀ Q ∈ G.pos, x ≠ Q.1) →
        shortEq (veluA A G.pos) (veluB A B G.pos) (veluX A G.pos x) (veluY A G.pos x y) := by
  let G := VeluKernel.ofCyclic P p hp hpP
  refine ⟨G, velu_disc_ne_zero G hΔ, ?_, fun _ _ => velu_on_curve G⟩
  have hcard : G.pts.card ≤ p := by
    simpa [G, VeluKernel.ofCyclic, VeluKernel.ofNoTwoTorsion] using
      (Finset.card_image_le (s := Finset.range p) (f := fun k : ℕ => k • P)).trans (by simp)
  exact (velu_kernel_card_le G).trans (by omega)

end MainTheorems

end VeluStrip
