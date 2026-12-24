import Mathlib
import Conjectures.Goldbach.LehmerDobrowolskiMahlerMeasure.DobrowolskiTools
import Conjectures.Goldbach.LehmerDobrowolskiMahlerMeasure.DobrowolskiCapelli
import Conjectures.Goldbach.LehmerDobrowolskiMahlerMeasure.DobrowolskiMain
import Conjectures.CenterManuscripts.UnitReducedCoordinates.MahlerLowerBound
import Conjectures.CenterManuscripts.UnitReducedCoordinates.MahlerCS

namespace UnitReducedCoordinates

open LehmerDobrowolski NumberField

/-! ### Explicit Mahler measure lower bound covering all degrees -/

/-- Exact degree-6 no-real-root bound: `0.031 ≤ log (pmahler P)` via `P(X) = X^3 * R(X + X⁻¹)`
and `|disc(R)| ≥ 1`. -/
lemma log_mahler_deg6_no_real (P : Polynomial ℤ) (hPmon : P.Monic) (hPirr : Irreducible P)
    (hdeg : P.natDegree = 6) (hM : 1 < pmahler P)
    (hnoreal : ∀ z : ℂ, z ∈ (P.map (Int.castRingHom ℂ)).roots → z.im ≠ 0) :
    (0.031 : ℝ) ≤ Real.log (pmahler P) := by
  have hP0 : P.eval 0 ≠ 0 := by
    intro h0
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr h0
    simp only [map_zero, sub_zero] at hq
    rcases hPirr.isUnit_or_isUnit hq with hu | hu
    · exact not_isUnit_X_int hu
    · have hq0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hqne : q ≠ 0 := fun hz => hPirr.ne_zero (by rw [hq, hz, mul_zero])
      have := hdeg
      rw [hq, Polynomial.natDegree_mul Polynomial.X_ne_zero hqne, Polynomial.natDegree_X, hq0] at this
      omega
  by_cases h1 : ∀ k ≤ P.natDegree, P.coeff k = P.coeff (P.natDegree - k)
  · -- Reciprocal degree 6: `P(z) = z^3 * R(z + z⁻¹)` with `R(Y) = Y^3 + a*Y^2 + (b-3)*Y + (c-2*a)`.
    set a : ℤ := P.coeff 1
    set b : ℤ := P.coeff 2
    set c : ℤ := P.coeff 3
    have hc6 : P.coeff 6 = 1 := by have := hPmon.leadingCoeff; rwa [Polynomial.leadingCoeff, hdeg] at this
    have hc0 : P.coeff 0 = 1 := by have := h1 0 (by omega); rw [hdeg, Nat.sub_zero, hc6] at this; exact this
    have hc5 : P.coeff 5 = a := by have := h1 1 (by omega); rw [hdeg] at this; exact this.symm
    have hc4 : P.coeff 4 = b := by have := h1 2 (by omega); rw [hdeg] at this; exact this.symm
    let R : Polynomial ℤ := Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X ^ 2 +
      Polynomial.C (b - 3) * Polynomial.X + Polynomial.C (c - 2 * a)
    have hRmon : R.Monic := by
      have hdeg_lt : (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C (b - 3) * Polynomial.X +
          Polynomial.C (c - 2 * a)).natDegree < 3 := by
        refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ (by rw [Polynomial.natDegree_C]; norm_num))
        refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
        · exact (Polynomial.natDegree_C_mul_X_pow_le a 2).trans_lt (by norm_num)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans_lt (by rw [Polynomial.natDegree_X]; norm_num)
      have hReq : R = Polynomial.X ^ 3 + (Polynomial.C a * Polynomial.X ^ 2 +
          Polynomial.C (b - 3) * Polynomial.X + Polynomial.C (c - 2 * a)) := by dsimp [R]; ring
      rw [hReq]
      refine (Polynomial.monic_X_pow 3).add_of_left ?_
      rw [Polynomial.degree_X_pow]
      exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hdeg_lt)
    have hRdeg : R.natDegree = 3 := by
      have h1 : (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C (b - 3) * Polynomial.X +
          Polynomial.C (c - 2 * a)).natDegree < (Polynomial.X ^ 3 : Polynomial ℤ).natDegree := by
        rw [Polynomial.natDegree_X_pow]
        refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ (by rw [Polynomial.natDegree_C]; norm_num))
        refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
        · exact (Polynomial.natDegree_C_mul_X_pow_le a 2).trans_lt (by norm_num)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans_lt (by rw [Polynomial.natDegree_X]; norm_num)
      have hReq : R = Polynomial.X ^ 3 + (Polynomial.C a * Polynomial.X ^ 2 +
          Polynomial.C (b - 3) * Polynomial.X + Polynomial.C (c - 2 * a)) := by dsimp [R]; ring
      rw [hReq, Polynomial.natDegree_add_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
    have hP_eval : ∀ z : ℂ, z ≠ 0 →
        (P.map (Int.castRingHom ℂ)).eval z =
          z ^ 3 * (R.map (Int.castRingHom ℂ)).eval (z + z⁻¹) := fun z hz0 => by
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, hdeg]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        hc0, hc4, hc5, hc6, Int.coe_castRingHom, R, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      push_cast; field_simp [hz0]; ring
    have hnodupP : (P.map (Int.castRingHom ℂ)).roots.Nodup := monic_irreducible_roots_nodup P hPmon hPirr
    -- Factor `R` into 3 roots `y : Fin 3 → ℂ`
    obtain ⟨y, hy_roots, hy_prod⟩ := monic_exists_root_enum R hRmon
    -- Each `y i` lifts to a root `α i` of `P` with `α i + (α i)⁻¹ = y i` and `‖α i‖ ≥ 1`
    have hlift : ∀ i : Fin 3, ∃ α : ℂ, α ≠ 0 ∧ 1 ≤ ‖α‖ ∧ α ^ 2 - y (Fin.cast hRdeg.symm i) * α + 1 = 0 ∧
        α ∈ (P.map (Int.castRingHom ℂ)).roots ∧ α⁻¹ ∈ (P.map (Int.castRingHom ℂ)).roots := fun i => by
      set yi := y (Fin.cast hRdeg.symm i)
      obtain ⟨α, hα0, hα1, hαq⟩ := exists_quad_root_ge_one yi
      have hαy : α + α⁻¹ = yi := (abs_im_le_of_quad α yi hα0 hαq).1.symm
      have hy0 : (R.map (Int.castRingHom ℂ)).eval yi = 0 := by
        rw [hy_prod, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ (Fin.cast hRdeg.symm i)) (by simp [yi])
      have hα_mem : α ∈ (P.map (Int.castRingHom ℂ)).roots := by
        rw [Polynomial.mem_roots (hPmon.map _).ne_zero, Polynomial.IsRoot.def, hP_eval α hα0, hαy, hy0, mul_zero]
      have hαi_mem : α⁻¹ ∈ (P.map (Int.castRingHom ℂ)).roots := by
        rw [Polynomial.mem_roots (hPmon.map _).ne_zero, Polynomial.IsRoot.def, hP_eval α⁻¹ (inv_ne_zero hα0),
          inv_inv, add_comm, hαy, hy0, mul_zero]
      exact ⟨α, hα0, hα1, hαq, hα_mem, hαi_mem⟩
    choose α hα0 hα1 hαq hα_mem hαi_mem using hlift
    -- The 3 roots of `R` are distinct (else `P` has a repeated root!)
    have hy_inj : Function.Injective y := by
      intro i j hij; by_contra hne
      let i' : Fin 3 := Fin.cast hRdeg i
      let j' : Fin 3 := Fin.cast hRdeg j
      have hi' : Fin.cast hRdeg.symm i' = i := by ext; simp [i']
      have hj' : Fin.cast hRdeg.symm j' = j := by ext; simp [j']
      have hsum_eq : α i' + (α i')⁻¹ = α j' + (α j')⁻¹ := by
        rw [← (abs_im_le_of_quad _ _ (hα0 i') (hαq i')).1, ← (abs_im_le_of_quad _ _ (hα0 j') (hαq j')).1, hi', hj', hij]
      have hroots_eq : α i' = α j' ∨ α i' = (α j')⁻¹ := by
        have hfac : (α i' - α j') * (α i' * α j' - 1) = 0 := by
          field_simp [hα0 i', hα0 j'] at hsum_eq; linear_combination hsum_eq
        rcases mul_eq_zero.mp hfac with h | h
        · exact Or.inl (sub_eq_zero.mp h)
        · exact Or.inr (eq_inv_of_mul_eq_one_left (sub_eq_zero.mp h))
      -- In fact `R` has two identical roots, so `P` is divisible by `(X - α i')^2`!
      have hdiv_R : (Polynomial.X - Polynomial.C (y i)) ^ 2 ∣ R.map (Int.castRingHom ℂ) := by
        rw [hy_prod, sq]
        have hpair := Finset.mul_prod_erase (Finset.univ : Finset (Fin R.natDegree))
          (fun k => Polynomial.X - Polynomial.C (y k)) (Finset.mem_univ i)
        rw [← hpair]
        have hpair2 := Finset.mul_prod_erase ((Finset.univ : Finset (Fin R.natDegree)).erase i)
          (fun k => Polynomial.X - Polynomial.C (y k)) (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩)
        rw [← hpair2, hij]
        exact ⟨∏ x ∈ (Finset.univ.erase i).erase j, (Polynomial.X - Polynomial.C (y x)), by ring⟩
      -- Hence `X - α i'` has multiplicity ≥ 2 in `P`, contradicting `hnodupP`!
      have hne_inv : α i' ≠ (α i')⁻¹ := fun h => by
        have hsq : (α i') ^ 2 = 1 := by rw [sq]; nth_rw 2 [h]; exact mul_inv_cancel₀ (hα0 i')
        have : α i' = 1 ∨ α i' = -1 := sq_eq_one_iff.mp hsq
        have him := hnoreal (α i') (hα_mem i')
        rcases this with h1 | h1 <;> simp [h1] at him
      -- Since `y i = y j` is a double root of `R`, the third root is `y₂`, so `R = (X - y i)^2 * (X - y₂)`
      -- and hence `P = (X - α i')^2 * (X - (α i')⁻¹)^2 * (X^2 - y₂ * X + 1)`!
      have hcard1 : (((Finset.univ : Finset (Fin R.natDegree)).erase i).erase j).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨k3, hk3_eq⟩ := Finset.card_eq_one.mp hcard1
      have hR_fac : R.map (Int.castRingHom ℂ) = (Polynomial.X - Polynomial.C (y i)) ^ 2 * (Polynomial.X - Polynomial.C (y k3)) := by
        rw [hy_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩),
          hk3_eq, Finset.prod_singleton, hij]
        ring
      have hP_poly : P.map (Int.castRingHom ℂ) =
          (Polynomial.X - Polynomial.C (α i')) ^ 2 *
          ((Polynomial.X - Polynomial.C (α i')⁻¹) ^ 2 *
            (Polynomial.X ^ 2 - Polynomial.C (y k3) * Polynomial.X + 1)) := by
        apply Polynomial.funext; intro z
        by_cases hz0 : z = 0
        · subst hz0
          have hL0 : (P.map (Int.castRingHom ℂ)).eval 0 = 1 := by
            rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, hc0]; simp
          rw [hL0]
          simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
            Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, zero_sub, mul_zero, zero_add]
          field_simp [hα0 i']; ring
        · rw [hP_eval z hz0, hR_fac]
          simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
            Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
          rw [← hi', (abs_im_le_of_quad _ _ (hα0 i') (hαq i')).1]
          field_simp [hz0, hα0 i']; ring
      have hdiv2 : (Polynomial.X - Polynomial.C (α i')) ^ 2 ∣ P.map (Int.castRingHom ℂ) := ⟨_, hP_poly⟩
      have hroots_ge2 : 2 ≤ (P.map (Int.castRingHom ℂ)).roots.count (α i') := by
        rw [Polynomial.count_roots]
        exact Polynomial.le_rootMultiplicity_iff (hPmon.map _).ne_zero |>.mpr hdiv2
      have hle1 := Multiset.nodup_iff_count_le_one.mp hnodupP (α i')
      omega
    -- By `discriminant_norm_ge_one`, `∏ i, ∏ j ≠ i, ‖y i - y j‖ ≥ 1`!
    have hdisc_ge1 : (1 : ℝ) ≤ ∏ i : Fin R.natDegree,
        ∏ j ∈ Finset.univ.filter (fun j : Fin R.natDegree => j ≠ i), ‖y i - y j‖ :=
      discriminant_norm_ge_one R hRmon y hy_inj hy_roots hy_prod
    -- Also `R` has a real root (IVT) and two non-real conjugate roots (else `M(P) = 1`)!
    have hR_real : ∀ z : ℝ, (R.map (Int.castRingHom ℝ)).eval z =
        z ^ 3 + (a : ℝ) * z ^ 2 + ((b : ℝ) - 3) * z + ((c : ℝ) - 2 * (a : ℝ)) := fun z => by
      simp [R]
    have hsome_real : ∃ i₀ : Fin 3, (y (Fin.cast hRdeg.symm i₀)).im = 0 := by
      have hcont : Continuous fun z : ℝ => (R.map (Int.castRingHom ℝ)).eval z :=
        Polynomial.continuous _
      set B : ℝ := |((a : ℝ))| + |((b : ℝ) - 3)| + |((c : ℝ) - 2 * (a : ℝ))| + 1
      have hB1 : 1 ≤ B := by
        dsimp [B]; linarith [abs_nonneg (a : ℝ), abs_nonneg ((b : ℝ) - 3), abs_nonneg ((c : ℝ) - 2 * (a : ℝ))]
      have hB_le_sq : B ≤ B ^ 2 := by nlinarith
      have hpos : 0 < (R.map (Int.castRingHom ℝ)).eval B := by
        rw [hR_real]
        have hB2 : 1 ≤ B ^ 2 := by nlinarith
        have h1 : -|(a : ℝ)| * B ^ 2 ≤ (a : ℝ) * B ^ 2 := by nlinarith [neg_abs_le (a : ℝ)]
        have h2 : -|((b : ℝ) - 3)| * B ^ 2 ≤ ((b : ℝ) - 3) * B := by
          have ha : -|((b : ℝ) - 3)| * B ^ 2 ≤ -|((b : ℝ) - 3)| * B := by
            have := mul_le_mul_of_nonneg_left hB_le_sq (abs_nonneg ((b : ℝ) - 3)); linarith
          exact ha.trans (mul_le_mul_of_nonneg_right (neg_abs_le ((b : ℝ) - 3)) (by linarith))
        have h3 : -|((c : ℝ) - 2 * (a : ℝ))| * B ^ 2 ≤ ((c : ℝ) - 2 * (a : ℝ)) := by
          have ha : -|((c : ℝ) - 2 * (a : ℝ))| * B ^ 2 ≤ -|((c : ℝ) - 2 * (a : ℝ))| := by
            have := mul_le_mul_of_nonneg_left hB2 (abs_nonneg ((c : ℝ) - 2 * (a : ℝ))); linarith
          exact ha.trans (neg_abs_le _)
        nlinarith
      have hneg : (R.map (Int.castRingHom ℝ)).eval (-B) < 0 := by
        rw [hR_real]
        have hB2 : 1 ≤ B ^ 2 := by nlinarith
        have h1 : (a : ℝ) * (-B) ^ 2 ≤ |(a : ℝ)| * B ^ 2 := by nlinarith [le_abs_self (a : ℝ)]
        have h2 : ((b : ℝ) - 3) * (-B) ≤ |((b : ℝ) - 3)| * B ^ 2 := by
          have ha : ((b : ℝ) - 3) * (-B) ≤ |((b : ℝ) - 3)| * B := by
            have := mul_le_mul_of_nonneg_right (neg_abs_le ((b : ℝ) - 3)) (by linarith : 0 ≤ B); linarith
          exact ha.trans (mul_le_mul_of_nonneg_left hB_le_sq (abs_nonneg ((b : ℝ) - 3)))
        have h3 : ((c : ℝ) - 2 * (a : ℝ)) ≤ |((c : ℝ) - 2 * (a : ℝ))| * B ^ 2 := by
          calc (c : ℝ) - 2 * (a : ℝ) ≤ |((c : ℝ) - 2 * (a : ℝ))| := le_abs_self _
            _ ≤ |((c : ℝ) - 2 * (a : ℝ))| * B ^ 2 := by
              have := mul_le_mul_of_nonneg_left hB2 (abs_nonneg ((c : ℝ) - 2 * (a : ℝ))); linarith
        nlinarith
      obtain ⟨x₀, _, hx₀⟩ := intermediate_value_Icc (by linarith : -B ≤ B) hcont.continuousOn
        ⟨hneg.le, hpos.le⟩
      have hx₀_C : (x₀ : ℂ) ∈ (R.map (Int.castRingHom ℂ)).roots := by
        rw [Polynomial.mem_roots (hRmon.map _).ne_zero, Polynomial.IsRoot.def]
        have hC : (((R.map (Int.castRingHom ℝ)).eval x₀ : ℝ) : ℂ) = 0 := by exact_mod_cast hx₀
        rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range] at hC ⊢
        simpa [map_sum, map_mul, map_pow, map_intCast] using hC
      rw [hy_roots] at hx₀_C
      rcases Multiset.mem_map.mp hx₀_C with ⟨j, _, hj⟩
      refine ⟨Fin.cast hRdeg j, ?_⟩
      have : y (Fin.cast hRdeg.symm (Fin.cast hRdeg j)) = (x₀ : ℂ) := by simpa using hj
      rw [this, Complex.ofReal_im]
    obtain ⟨i₀, hi₀_real⟩ := hsome_real
    have hsome_nonreal : ∃ i₁ : Fin 3, (y (Fin.cast hRdeg.symm i₁)).im ≠ 0 := by
      by_contra hall; push Not at hall
      have hM1 := mahler_eq_one_of_roots_le_one P hPmon fun z hz => by
        have hz0 : z ≠ 0 := fun h0 => by
          have hev := Polynomial.IsRoot.def.mp ((Polynomial.mem_roots (hPmon.map _).ne_zero).mp hz)
          rw [h0] at hev
          have h00 : (P.coeff 0 : ℂ) = 0 := by simpa [Polynomial.eval_map, Polynomial.eval₂_at_intCast] using hev
          exact hP0 (by rw [← Polynomial.coeff_zero_eq_eval_zero]; exact_mod_cast h00)
        have hev := Polynomial.IsRoot.def.mp ((Polynomial.mem_roots (hPmon.map _).ne_zero).mp hz)
        rw [hP_eval z hz0] at hev
        have hR0 := (mul_eq_zero.mp hev).resolve_left (pow_ne_zero 3 hz0)
        have hmemR : z + z⁻¹ ∈ (R.map (Int.castRingHom ℂ)).roots :=
          (Polynomial.mem_roots (hRmon.map _).ne_zero).mpr hR0
        rw [hy_roots] at hmemR
        rcases Multiset.mem_map.mp hmemR with ⟨j, _, hj⟩
        have him0 : (z + z⁻¹).im = 0 := by
          rw [← hj]; exact hall (Fin.cast hRdeg j)
        -- If `z` is non-real and `z + z⁻¹ ∈ ℝ`, then `‖z‖ = 1`!
        have hz_im : z.im ≠ 0 := hnoreal z hz
        have hinv_im : (z⁻¹).im = -z.im / Complex.normSq z := by
          simp [Complex.inv_im]
        have hsum_im : z.im + (-z.im / Complex.normSq z) = 0 := by
          simpa [Complex.add_im, hinv_im] using him0
        have hnsq_ne : Complex.normSq z ≠ 0 := by
          intro h0; exact hz0 (Complex.normSq_eq_zero.mp h0)
        have hnsq1 : Complex.normSq z = 1 := by
          field_simp [hnsq_ne] at hsum_im
          exact (mul_left_cancel₀ hz_im (by linarith)).symm
        have hnorm1 : ‖z‖ = 1 := by
          have hsq := Complex.normSq_eq_norm_sq z
          nlinarith [norm_nonneg z]
        exact hnorm1.le
      linarith
    obtain ⟨i₁, hi₁_im⟩ := hsome_nonreal
    have hi₁_ne : i₁ ≠ i₀ := fun h => hi₁_im (h ▸ hi₀_real)
    -- The conjugate `starRingEnd ℂ (y i₁)` is the third root `y i₂`!
    set y₁ : ℂ := y (Fin.cast hRdeg.symm i₁)
    set y₀ : ℂ := y (Fin.cast hRdeg.symm i₀)
    have hconj_mem : starRingEnd ℂ y₁ ∈ (R.map (Int.castRingHom ℂ)).roots := by
      rw [Polynomial.mem_roots (hRmon.map _).ne_zero, Polynomial.IsRoot.def]
      have h0 : (R.map (Int.castRingHom ℂ)).eval y₁ = 0 := by
        rw [hy_prod, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ (Fin.cast hRdeg.symm i₁)) (by simp [y₁])
      have hconj := congrArg (starRingEnd ℂ) h0
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range] at hconj ⊢
      simpa [map_sum, map_mul, map_pow, map_intCast] using hconj
    rw [hy_roots] at hconj_mem
    rcases Multiset.mem_map.mp hconj_mem with ⟨j₂, _, hj₂⟩
    set i₂ : Fin 3 := Fin.cast hRdeg j₂
    have hy₂_eq : y (Fin.cast hRdeg.symm i₂) = starRingEnd ℂ y₁ := by simpa [i₂] using hj₂
    have hi₂_ne₁ : i₂ ≠ i₁ := fun h => by
      have : starRingEnd ℂ y₁ = y₁ := by rw [← hy₂_eq, h]
      have := congrArg Complex.im this; simp [y₁] at this; exact hi₁_im (by linarith)
    have hi₂_ne₀ : i₂ ≠ i₀ := fun h => by
      have : starRingEnd ℂ y₁ = y₀ := by rw [← hy₂_eq, h]
      have := congrArg Complex.im this; simp [y₁, hi₀_real] at this; exact hi₁_im (by linarith)
    -- Bound `log (pmahler P) ≥ 0.031` by contradiction!
    by_contra hlt; push Not at hlt
    have hM_lt : pmahler P < 1.0315 := by
      have h1 : Real.log (pmahler P) < Real.log 1.0315 := by
        have h31 : (0.031 : ℝ) ≤ Real.log 1.0315 := by
          rw [Real.le_log_iff_exp_le (by norm_num)]
          have h := Real.exp_bound (x := (0.031 : ℝ)) (n := 3) (by norm_num) (by norm_num)
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.range_zero, Finset.sum_empty] at h
          simp only [Nat.factorial, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, pow_zero, pow_one,
            div_one, zero_add] at h
          rw [abs_le] at h; norm_num at h ⊢; linarith
        linarith
      exact (Real.log_lt_log_iff (mahler_pos P hPmon.ne_zero) (by norm_num)).mp h1
    -- `α i₁` and `starRingEnd ℂ (α i₁)` are distinct roots of `P` with norm `r ≥ 1`, so `r^2 ≤ pmahler P < 1.0315`!
    have hconj_α_ne : starRingEnd ℂ (α i₁) ≠ α i₁ := fun h =>
      hnoreal (α i₁) (hα_mem i₁) (by have := congrArg Complex.im h; simp at this; linarith)
    have hconj_α_mem : starRingEnd ℂ (α i₁) ∈ (P.map (Int.castRingHom ℂ)).roots.erase (α i₁) := by
      rw [Multiset.mem_erase_of_ne hconj_α_ne, Polynomial.mem_roots (hPmon.map _).ne_zero, Polynomial.IsRoot.def]
      have hconj := congrArg (starRingEnd ℂ)
        (Polynomial.IsRoot.def.mp ((Polynomial.mem_roots (hPmon.map _).ne_zero).mp (hα_mem i₁)))
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range] at hconj ⊢
      simpa [map_sum, map_mul, map_pow, map_intCast] using hconj
    have hr_sq_le : ‖α i₁‖ ^ 2 ≤ pmahler P := by
      unfold pmahler LehmerDobrowolski.mahler
      rw [hPmon.leadingCoeff, Int.cast_one, norm_one, one_mul,
        ← Multiset.cons_erase (hα_mem i₁), ← Multiset.cons_erase hconj_α_mem,
        Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons]
      have hrest : 1 ≤ (((((P.map (Int.castRingHom ℂ)).roots.erase (α i₁)).erase (starRingEnd ℂ (α i₁))).map
          (fun z : ℂ => max (1 : ℝ) ‖z‖))).prod := by
        have hgen : ∀ s : Multiset ℝ, (∀ x ∈ s, (1 : ℝ) ≤ x) → 1 ≤ s.prod := fun s h => by
          induction s using Multiset.induction_on with
          | empty => simp
          | cons u s ih => rw [Multiset.prod_cons]; nlinarith [h u (Multiset.mem_cons_self _ _), ih fun x hx => h x (Multiset.mem_cons_of_mem hx)]
        exact hgen _ fun x hx => by rcases Multiset.mem_map.mp hx with ⟨z, _, rfl⟩; exact le_max_left 1 ‖z‖
      rw [max_eq_right (hα1 i₁), Complex.norm_conj, max_eq_right (hα1 i₁), sq]
      nlinarith [hα1 i₁]
    set r : ℝ := ‖α i₁‖
    have hr_lt : r < 1.01563 := by nlinarith [hα1 i₁]
    have hrinv_gt : (1 : ℝ) / 1.01563 < r⁻¹ := by
      have hp : 0 < r := by linarith [hα1 i₁]
      exact (div_lt_iff₀ (by norm_num)).mpr (by
        have h := mul_lt_mul_of_pos_right hr_lt (inv_pos.mpr hp)
        rw [mul_inv_cancel₀ hp.ne'] at h; linarith)
    have him_lt : |y₁.im| < 0.03102 := by
      have hbd : |y₁.im| ≤ |r - r⁻¹| := (abs_im_le_of_quad (α i₁) y₁ (hα0 i₁) (hαq i₁)).2
      have hr1 : 1 ≤ r := hα1 i₁
      have hnn : 0 ≤ r - r⁻¹ := by linarith [inv_le_one_of_one_le₀ hr1]
      rw [abs_of_nonneg hnn] at hbd
      have hnum : (1.01563 : ℝ) - 1 / 1.01563 < 0.03102 := by norm_num
      linarith
    have hnorm_y1 : ‖y₁‖ < 2.00025 := by
      have h1 := norm_add_le (α i₁) (α i₁)⁻¹
      rw [← (abs_im_le_of_quad (α i₁) y₁ (hα0 i₁) (hαq i₁)).1, norm_inv] at h1
      have hp : 0 < r := by linarith [hα1 i₁]
      have hsq : r + r⁻¹ < 2.00025 := by
        have hmul : r * (r + r⁻¹) = r ^ 2 + 1 := by field_simp [hp.ne']
        have hlt2 : r ^ 2 + 1 < 2.00025 * r := by nlinarith [hα1 i₁, hr_lt]
        have : r * (r + r⁻¹) < r * 2.00025 := by linarith
        exact (mul_lt_mul_iff_right₀ hp).mp this
      linarith
    have hnorm_y0 : ‖y₀‖ ≤ 2 := by
      -- Since `y₀ ∈ ℝ` and `α i₀` is non-real, `‖α i₀‖ = 1`, so `‖y₀‖ = ‖α i₀ + (α i₀)⁻¹‖ ≤ 2`!
      have hz_im : (α i₀).im ≠ 0 := hnoreal (α i₀) (hα_mem i₀)
      have hy0_eq := (abs_im_le_of_quad (α i₀) y₀ (hα0 i₀) (hαq i₀)).1
      have him0 : (α i₀ + (α i₀)⁻¹).im = 0 := by rw [← hy0_eq]; exact hi₀_real
      have hnsq_ne : Complex.normSq (α i₀) ≠ 0 := by
        intro h0; exact hα0 i₀ (Complex.normSq_eq_zero.mp h0)
      have hsum_im : (α i₀).im + (-(α i₀).im / Complex.normSq (α i₀)) = 0 := by
        simpa [Complex.add_im, Complex.inv_im] using him0
      have hnsq1 : Complex.normSq (α i₀) = 1 := by
        field_simp [hnsq_ne] at hsum_im
        exact (mul_left_cancel₀ hz_im (by linarith)).symm
      have hn1 : ‖α i₀‖ = 1 := by
        have hsq := Complex.normSq_eq_norm_sq (α i₀)
        nlinarith [norm_nonneg (α i₀)]
      have htr := norm_add_le (α i₀) (α i₀)⁻¹
      rw [← hy0_eq, norm_inv, hn1] at htr; linarith
    have hd12 : ‖y₁ - starRingEnd ℂ y₁‖ < 0.06204 := by
      have : y₁ - starRingEnd ℂ y₁ = Complex.I * (2 * y₁.im : ℝ) := by apply Complex.ext <;> simp <;> ring
      rw [this, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    have hd01 : ‖y₀ - y₁‖ < 4.00025 := (norm_sub_le y₀ y₁).trans_lt (by linarith)
    have hd02 : ‖y₀ - starRingEnd ℂ y₁‖ < 4.00025 :=
      (norm_sub_le y₀ _).trans_lt (by rw [Complex.norm_conj]; linarith)
    -- Compute the product of all 6 differences!
    have hprod_lt : (∏ i : Fin R.natDegree,
        ∏ j ∈ Finset.univ.filter (fun j : Fin R.natDegree => j ≠ i), ‖y i - y j‖) < 1 := by
      let σ : Fin 3 ≃ Fin R.natDegree := finCongr hRdeg.symm
      rw [← Equiv.prod_comp σ]
      have hterm : ∀ a : Fin 3,
          (∏ j ∈ Finset.univ.filter (fun j : Fin R.natDegree => j ≠ σ a), ‖y (σ a) - y j‖) =
          ∏ b ∈ Finset.univ.filter (fun b : Fin 3 => b ≠ a), ‖y (σ a) - y (σ b)‖ := fun a => by
        rw [Finset.prod_filter, ← Equiv.prod_comp σ, Finset.prod_filter]
        refine Finset.prod_congr rfl fun b _ => by simp [σ.injective.eq_iff]
      simp_rw [hterm]
      have huniv3 : (Finset.univ : Finset (Fin 3)) = {i₀, i₁, i₂} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have := x.isLt; have := i₀.isLt; have := i₁.isLt; have := i₂.isLt
        have h01 : i₀.1 ≠ i₁.1 := fun h => hi₁_ne (Fin.ext h.symm)
        have h02 : i₀.1 ≠ i₂.1 := fun h => hi₂_ne₀ (Fin.ext h.symm)
        have h12 : i₁.1 ≠ i₂.1 := fun h => hi₂_ne₁ (Fin.ext h.symm)
        by_contra h; push Not at h
        have h1 : x.1 ≠ i₀.1 := fun e => h.1 (Fin.ext e)
        have h2 : x.1 ≠ i₁.1 := fun e => h.2.1 (Fin.ext e)
        have h3 : x.1 ≠ i₂.1 := fun e => h.2.2 (Fin.ext e)
        omega
      have hf0 : Finset.univ.filter (fun b : Fin 3 => b ≠ i₀) = {i₁, i₂} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx; have : x ∈ ({i₀, i₁, i₂} : Finset (Fin 3)) := huniv3 ▸ Finset.mem_univ x
          simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact this.resolve_left hx
        · rintro (rfl | rfl) <;> [exact hi₁_ne; exact hi₂_ne₀]
      have hf1 : Finset.univ.filter (fun b : Fin 3 => b ≠ i₁) = {i₀, i₂} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx; have : x ∈ ({i₀, i₁, i₂} : Finset (Fin 3)) := huniv3 ▸ Finset.mem_univ x
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl; exact Or.inl rfl; exact absurd rfl hx; exact Or.inr rfl
        · rintro (rfl | rfl) <;> [exact hi₁_ne.symm; exact hi₂_ne₁]
      have hf2 : Finset.univ.filter (fun b : Fin 3 => b ≠ i₂) = {i₀, i₁} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx; have : x ∈ ({i₀, i₁, i₂} : Finset (Fin 3)) := huniv3 ▸ Finset.mem_univ x
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; exact absurd rfl hx
        · rintro (rfl | rfl) <;> [exact hi₂_ne₀.symm; exact hi₂_ne₁.symm]
      have hprod3 : (∏ a : Fin 3, ∏ b ∈ Finset.univ.filter (fun b : Fin 3 => b ≠ a), ‖y (σ a) - y (σ b)‖) =
          (∏ b ∈ ({i₁, i₂} : Finset (Fin 3)), ‖y (σ i₀) - y (σ b)‖) *
          ((∏ b ∈ ({i₀, i₂} : Finset (Fin 3)), ‖y (σ i₁) - y (σ b)‖) *
           (∏ b ∈ ({i₀, i₁} : Finset (Fin 3)), ‖y (σ i₂) - y (σ b)‖)) := by
        rw [show (∏ a : Fin 3, ∏ b ∈ Finset.univ.filter (fun b : Fin 3 => b ≠ a), ‖y (σ a) - y (σ b)‖) =
          ∏ a ∈ ({i₀, i₁, i₂} : Finset (Fin 3)), ∏ b ∈ Finset.univ.filter (fun b : Fin 3 => b ≠ a), ‖y (σ a) - y (σ b)‖ by
            exact Finset.prod_congr huniv3 fun _ _ => rfl]
        rw [Finset.prod_insert (by simp [hi₁_ne.symm, hi₂_ne₀.symm]),
          Finset.prod_insert (by simp [hi₂_ne₁.symm]), Finset.prod_singleton,
          hf0, hf1, hf2]
      rw [hprod3,
        Finset.prod_insert (by simp [hi₂_ne₁.symm]), Finset.prod_singleton,
        Finset.prod_insert (by simp [hi₂_ne₀.symm]), Finset.prod_singleton,
        Finset.prod_insert (by simp [hi₁_ne.symm]), Finset.prod_singleton]
      have hsym : ∀ u v : ℂ, ‖u - v‖ = ‖v - u‖ := norm_sub_rev
      have heq_p : ‖y (σ i₀) - y (σ i₁)‖ * ‖y (σ i₀) - y (σ i₂)‖ *
          (‖y (σ i₁) - y (σ i₀)‖ * ‖y (σ i₁) - y (σ i₂)‖ *
          (‖y (σ i₂) - y (σ i₀)‖ * ‖y (σ i₂) - y (σ i₁)‖)) =
          (‖y₀ - y₁‖ * ‖y₀ - starRingEnd ℂ y₁‖ * ‖y₁ - starRingEnd ℂ y₁‖) ^ 2 := by
        rw [show y (σ i₀) = y₀ from rfl, show y (σ i₁) = y₁ from rfl, show y (σ i₂) = starRingEnd ℂ y₁ from hy₂_eq]
        rw [hsym y₁ y₀, hsym (starRingEnd ℂ y₁) y₀, hsym (starRingEnd ℂ y₁) y₁]; ring
      rw [heq_p]
      have hp1 : ‖y₀ - y₁‖ * ‖y₀ - starRingEnd ℂ y₁‖ < 4.00025 ^ 2 := by
        rw [sq]; nlinarith [norm_nonneg (y₀ - y₁), norm_nonneg (y₀ - starRingEnd ℂ y₁)]
      have hp2 : ‖y₀ - y₁‖ * ‖y₀ - starRingEnd ℂ y₁‖ * ‖y₁ - starRingEnd ℂ y₁‖ < 1 := by
        nlinarith [norm_nonneg (y₁ - starRingEnd ℂ y₁), mul_nonneg (norm_nonneg (y₀ - y₁)) (norm_nonneg (y₀ - starRingEnd ℂ y₁))]
      nlinarith [mul_nonneg (mul_nonneg (norm_nonneg (y₀ - y₁)) (norm_nonneg (y₀ - starRingEnd ℂ y₁))) (norm_nonneg (y₁ - starRingEnd ℂ y₁))]
    linarith
  · have h2 := not_antirecip_of_irred P hPirr (by omega)
    linarith [log_mahler_ge_of_nonrecip P hPmon.ne_zero hP0 h1 h2]

end UnitReducedCoordinates
