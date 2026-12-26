import Mathlib

theorem Conjectures.Goldbach.RoughS0CharQuadrupleFourthMomentAndV4Core : (by
  classical
  exact
    (∀ (q : ℕ) [NeZero q] (c : DirichletCharacter ℂ q → ℂ),
      let A : (ZMod q)ˣ → ℂ := fun x => ∑ χ : DirichletCharacter ℂ q, c χ * χ (x : ZMod q)
      let S2 : ℝ := ∑ χ : DirichletCharacter ℂ q, ‖c χ‖ ^ 2
      let S4 : ℝ := ∑ χ : DirichletCharacter ℂ q, ‖c χ‖ ^ 4
      let Diag4 : ℝ := 2 * S2 ^ 2 - S4
      let OffDiag4 : ℂ :=
        ∑ χ1 : DirichletCharacter ℂ q, ∑ χ2 : DirichletCharacter ℂ q,
          ∑ χ3 : DirichletCharacter ℂ q, ∑ χ4 : DirichletCharacter ℂ q,
            if χ1 * χ2 = χ3 * χ4 ∧ χ1 ≠ χ3 ∧ χ1 ≠ χ4 then
              c χ1 * c χ2 * star (c χ3) * star (c χ4)
            else 0
      ((∑ x : (ZMod q)ˣ, ‖A x‖ ^ 4 : ℝ) : ℂ) =
        ((Nat.totient q : ℝ) : ℂ) * ((Diag4 : ℂ) + OffDiag4) ∧
      S2 ^ 2 ≤ Diag4) ∧
    (∀ (X : ℕ) (g : ℕ → ℂ),
      let S : ℝ → ℂ := fun α =>
        ∑ n ∈ Finset.range (X + 1),
          g n * Complex.exp (2 * Real.pi * Complex.I * (n : ℝ) * α)
      let R : ℕ → ℂ := fun m =>
        ∑ a ∈ Finset.range (X + 1),
          if a ≤ m ∧ m - a ≤ X then g a * g (m - a) else 0
      intervalIntegral (fun α => ‖S α‖ ^ 4) (-1 / 2 : ℝ) (1 / 2 : ℝ) MeasureTheory.volume =
        ∑ m ∈ Finset.range (2 * X + 1), ‖R m‖ ^ 2) ∧
    (∀ (E : Finset ℕ) (R M : ℕ → ℂ), E.Nonempty →
      ‖∑ m ∈ E, (R m - M m)‖ ^ 4 ≤
        ((E.card : ℝ) ^ 3) * ∑ m ∈ E, ‖R m - M m‖ ^ 4 ∧
      (∀ m0 ∈ E, R m0 = 0 → ‖M m0‖ ^ 4 ≤ ∑ m ∈ E, ‖R m - M m‖ ^ 4))) := by
  classical
  have hnorm_sq_cast : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    intro z
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm, Complex.star_def]
  have hnorm_four_cast : ∀ z : ℂ, ((‖z‖ ^ 4 : ℝ) : ℂ) = z * z * star z * star z := by
    intro z
    have h : ‖z‖ ^ 4 = (‖z‖ ^ 2) * (‖z‖ ^ 2) := by ring
    rw [h, Complex.ofReal_mul, hnorm_sq_cast z]
    ring
  refine ⟨?_, ?_, ?_⟩
  · -- Part (a)
    intro q _ c A S2 S4 Diag4 OffDiag4
    have hstar_char : ∀ (χ : DirichletCharacter ℂ q) (x : (ZMod q)ˣ),
        star (χ (x : ZMod q)) = χ⁻¹ (x : ZMod q) := by
      intro χ x
      have hpow : (χ (x : ZMod q)) ^ orderOf x = 1 := by
        rw [← map_pow]
        have : (x : ZMod q) ^ orderOf x = 1 := by
          rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
        rw [this, map_one]
      have hnorm : ‖χ (x : ZMod q)‖ = 1 := by
        have hpos : 0 < orderOf x := orderOf_pos x
        have hn : ‖χ (x : ZMod q)‖ ^ orderOf x = 1 := by
          rw [← norm_pow, hpow, norm_one]
        nlinarith [norm_nonneg (χ (x : ZMod q)),
          pow_eq_one_iff_of_nonneg (norm_nonneg (χ (x : ZMod q))) (Nat.ne_of_gt hpos) |>.mp hn]
      have hmul1 : χ (x : ZMod q) * star (χ (x : ZMod q)) = 1 := by
        rw [← hnorm_sq_cast, hnorm]; norm_num
      have hmul2 : χ (x : ZMod q) * χ⁻¹ (x : ZMod q) = 1 := by
        have := MulChar.mul_apply χ χ⁻¹ (x : ZMod q)
        rw [mul_inv_cancel, MulChar.one_apply x.isUnit] at this
        exact this.symm
      have hne : χ (x : ZMod q) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hmul2; exact zero_ne_one hmul2
      exact mul_left_cancel₀ hne (hmul1.trans hmul2.symm)
    have horth : ∀ ψ : DirichletCharacter ℂ q,
        ∑ x : (ZMod q)ˣ, ψ (x : ZMod q) = if ψ = 1 then ((Nat.totient q : ℝ) : ℂ) else 0 := by
      intro ψ
      by_cases h1 : ψ = 1
      · simp only [h1, ↓reduceIte, MulChar.one_apply (Units.isUnit _)]
        simp [ZMod.card_units_eq_totient]
      · simp only [h1, ↓reduceIte]
        have hex : ∃ u : (ZMod q)ˣ, ψ u ≠ 1 := by
          by_contra hall
          push Not at hall
          apply h1
          apply MulChar.ext
          intro a
          rw [hall a, MulChar.one_apply a.isUnit]
        obtain ⟨u, hu⟩ := hex
        have hshift : ψ (u : ZMod q) * ∑ x : (ZMod q)ˣ, ψ (x : ZMod q) =
            ∑ x : (ZMod q)ˣ, ψ (x : ZMod q) := by
          rw [Finset.mul_sum]
          calc ∑ x : (ZMod q)ˣ, ψ (u : ZMod q) * ψ (x : ZMod q)
              = ∑ x : (ZMod q)ˣ, ψ ((u * x : (ZMod q)ˣ) : ZMod q) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Units.val_mul, map_mul]
            _ = ∑ x : (ZMod q)ˣ, ψ (x : ZMod q) :=
                Equiv.sum_comp (Equiv.mulLeft u) (fun x : (ZMod q)ˣ => ψ (x : ZMod q))
        have hmul0 : (ψ (u : ZMod q) - 1) * ∑ x : (ZMod q)ˣ, ψ (x : ZMod q) = 0 := by
          linear_combination hshift
        exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hu)
    have hmain : ((∑ x : (ZMod q)ˣ, ‖A x‖ ^ 4 : ℝ) : ℂ) =
        ((Nat.totient q : ℝ) : ℂ) * ((Diag4 : ℂ) + OffDiag4) := by
      rw [Complex.ofReal_sum]
      have hterm : ∀ x : (ZMod q)ˣ,
          ((‖A x‖ ^ 4 : ℝ) : ℂ) =
            ∑ χ1, ∑ χ2, ∑ χ3, ∑ χ4,
              (c χ1 * c χ2 * star (c χ3) * star (c χ4)) *
                (χ1 * χ2 * χ3⁻¹ * χ4⁻¹) (x : ZMod q) := by
        intro x
        rw [hnorm_four_cast]
        simp only [A, star_sum, star_mul', hstar_char, Finset.sum_mul, Finset.mul_sum]
        have hswap_in : ∀ (f : DirichletCharacter ℂ q → DirichletCharacter ℂ q →
            DirichletCharacter ℂ q → DirichletCharacter ℂ q → ℂ),
            (∑ χ4, ∑ χ3, ∑ χ2, ∑ χ1, f χ4 χ3 χ2 χ1) =
            ∑ χ1, ∑ χ2, ∑ χ3, ∑ χ4, f χ4 χ3 χ2 χ1 := by
          intro f
          rw [Finset.sum_comm]
          trans ∑ χ3, ∑ χ2, ∑ χ4, ∑ χ1, f χ4 χ3 χ2 χ1
          · refine Finset.sum_congr rfl fun χ3 _ => ?_; exact Finset.sum_comm
          rw [Finset.sum_comm]
          trans ∑ χ2, ∑ χ4, ∑ χ3, ∑ χ1, f χ4 χ3 χ2 χ1
          · refine Finset.sum_congr rfl fun χ2 _ => ?_; exact Finset.sum_comm
          trans ∑ χ2, ∑ χ4, ∑ χ1, ∑ χ3, f χ4 χ3 χ2 χ1
          · refine Finset.sum_congr rfl fun χ2 _ => Finset.sum_congr rfl fun χ4 _ => ?_
            exact Finset.sum_comm
          trans ∑ χ2, ∑ χ1, ∑ χ4, ∑ χ3, f χ4 χ3 χ2 χ1
          · refine Finset.sum_congr rfl fun χ2 _ => ?_; exact Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun χ1 _ => Finset.sum_congr rfl fun χ2 _ => ?_
          exact Finset.sum_comm
        rw [hswap_in]
        refine Finset.sum_congr rfl fun χ1 _ =>
          Finset.sum_congr rfl fun χ2 _ =>
            Finset.sum_congr rfl fun χ3 _ =>
              Finset.sum_congr rfl fun χ4 _ => ?_
        simp only [MulChar.mul_apply]
        ring
      simp_rw [hterm]
      have hswap : ∀ f : DirichletCharacter ℂ q → DirichletCharacter ℂ q →
          DirichletCharacter ℂ q → DirichletCharacter ℂ q → (ZMod q)ˣ → ℂ,
          (∑ x : (ZMod q)ˣ, ∑ χ1, ∑ χ2, ∑ χ3, ∑ χ4, f χ1 χ2 χ3 χ4 x) =
          ∑ χ1, ∑ χ2, ∑ χ3, ∑ χ4, ∑ x : (ZMod q)ˣ, f χ1 χ2 χ3 χ4 x := by
        intro f
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun χ1 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun χ2 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun χ3 _ => ?_
        exact Finset.sum_comm
      rw [hswap]
      calc ∑ χ1, ∑ χ2, ∑ χ3, ∑ χ4, ∑ x : (ZMod q)ˣ,
            (c χ1 * c χ2 * star (c χ3) * star (c χ4)) *
              (χ1 * χ2 * χ3⁻¹ * χ4⁻¹) (x : ZMod q)
          = ∑ χ1, ∑ χ2, ∑ χ3, ∑ χ4,
              (c χ1 * c χ2 * star (c χ3) * star (c χ4)) *
                (if χ1 * χ2 * χ3⁻¹ * χ4⁻¹ = 1 then ((Nat.totient q : ℝ) : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun χ1 _ =>
              Finset.sum_congr rfl fun χ2 _ =>
                Finset.sum_congr rfl fun χ3 _ =>
                  Finset.sum_congr rfl fun χ4 _ => ?_
            rw [← Finset.mul_sum, horth]
        _ = ((Nat.totient q : ℝ) : ℂ) *
              ∑ χ1, ∑ χ2, ∑ χ3, ∑ χ4,
                if χ1 * χ2 = χ3 * χ4 then c χ1 * c χ2 * star (c χ3) * star (c χ4) else 0 := by
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun χ1 _ =>
              Finset.sum_congr rfl fun χ2 _ =>
                Finset.sum_congr rfl fun χ3 _ =>
                  Finset.sum_congr rfl fun χ4 _ => ?_
            have hiff : χ1 * χ2 * χ3⁻¹ * χ4⁻¹ = 1 ↔ χ1 * χ2 = χ3 * χ4 := by
              constructor
              · intro h
                have : χ1 * χ2 * (χ4 * χ3)⁻¹ = 1 := by
                  simpa [mul_assoc, mul_inv_rev] using h
                have heq := eq_of_mul_inv_eq_one this
                rw [mul_comm χ4 χ3] at heq; exact heq
              · intro h
                rw [h]
                calc χ3 * χ4 * χ3⁻¹ * χ4⁻¹ = χ3 * χ3⁻¹ * (χ4 * χ4⁻¹) := by
                      simp [mul_assoc]
                  _ = 1 := by simp
            by_cases h : χ1 * χ2 = χ3 * χ4
            · simp [h, mul_comm]
            · simp [h, mt hiff.mp h]
        _ = ((Nat.totient q : ℝ) : ℂ) * ((Diag4 : ℂ) + OffDiag4) := by
            congr 1
            have hsplit : ∀ χ1 χ2 χ3 χ4 : DirichletCharacter ℂ q,
                (if χ1 * χ2 = χ3 * χ4 then c χ1 * c χ2 * star (c χ3) * star (c χ4) else 0) =
                  (if χ1 = χ3 ∧ χ2 = χ4 then c χ1 * c χ2 * star (c χ3) * star (c χ4) else 0) +
                  (if χ1 = χ4 ∧ χ2 = χ3 then c χ1 * c χ2 * star (c χ3) * star (c χ4) else 0) -
                  (if χ1 = χ3 ∧ χ2 = χ4 ∧ χ1 = χ2 then c χ1 * c χ2 * star (c χ3) * star (c χ4) else 0) +
                  (if χ1 * χ2 = χ3 * χ4 ∧ χ1 ≠ χ3 ∧ χ1 ≠ χ4 then
                    c χ1 * c χ2 * star (c χ3) * star (c χ4) else 0) := by
              intro χ1 χ2 χ3 χ4
              by_cases h13 : χ1 = χ3
              · subst h13
                by_cases h24 : χ2 = χ4
                · subst h24
                  by_cases h12 : χ1 = χ2
                  · subst h12; simp
                  · simp [h12, Ne.symm h12]
                · have hne : ¬(χ1 * χ2 = χ1 * χ4) := fun h => h24 (mul_left_cancel h)
                  by_cases h14 : χ1 = χ4
                  · subst h14
                    by_cases h21 : χ2 = χ1
                    · subst h21; exact absurd rfl h24
                    · simp [h24, hne]
                  · simp [h24, hne, h14]
              · by_cases h14 : χ1 = χ4
                · subst h14
                  by_cases h23 : χ2 = χ3
                  · subst h23; simp [h13, mul_comm]
                  · have hne : ¬(χ1 * χ2 = χ3 * χ1) := fun h =>
                      h23 (mul_left_cancel (by rwa [mul_comm χ3 χ1] at h))
                    simp [h13, h23, hne]
                · simp [h13, h14]
            simp_rw [hsplit]
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
            have hS2_1 :
                ∑ χ1, ∑ χ2, ∑ χ3, ∑ χ4,
                  (if χ1 = χ3 ∧ χ2 = χ4 then c χ1 * c χ2 * star (c χ3) * star (c χ4) else 0) =
                  ((S2 ^ 2 : ℝ) : ℂ) := by
              have hinner : ∀ χ1 χ2 : DirichletCharacter ℂ q,
                  ∑ χ3, ∑ χ4,
                    (if χ1 = χ3 ∧ χ2 = χ4 then c χ1 * c χ2 * star (c χ3) * star (c χ4) else 0) =
                    ((‖c χ1‖ ^ 2 : ℝ) : ℂ) * ((‖c χ2‖ ^ 2 : ℝ) : ℂ) := by
                intro χ1 χ2
                simp [ite_and, hnorm_sq_cast]
                ring
              simp_rw [hinner]
              rw [show S2 ^ 2 = S2 * S2 by ring, Complex.ofReal_mul]
              simp only [S2, Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_comm
            have hS2_2 :
                ∑ χ1, ∑ χ2, ∑ χ3, ∑ χ4,
                  (if χ1 = χ4 ∧ χ2 = χ3 then c χ1 * c χ2 * star (c χ3) * star (c χ4) else 0) =
                  ((S2 ^ 2 : ℝ) : ℂ) := by
              have hinner : ∀ χ1 χ2 : DirichletCharacter ℂ q,
                  ∑ χ3, ∑ χ4,
                    (if χ1 = χ4 ∧ χ2 = χ3 then c χ1 * c χ2 * star (c χ3) * star (c χ4) else 0) =
                    ((‖c χ1‖ ^ 2 : ℝ) : ℂ) * ((‖c χ2‖ ^ 2 : ℝ) : ℂ) := by
                intro χ1 χ2
                simp [ite_and, hnorm_sq_cast]
                ring
              simp_rw [hinner]
              rw [show S2 ^ 2 = S2 * S2 by ring, Complex.ofReal_mul]
              simp only [S2, Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_comm
            have hS4_sum :
                ∑ χ1, ∑ χ2, ∑ χ3, ∑ χ4,
                  (if χ1 = χ3 ∧ χ2 = χ4 ∧ χ1 = χ2 then c χ1 * c χ2 * star (c χ3) * star (c χ4) else 0) =
                  ((S4 : ℝ) : ℂ) := by
              have hinner : ∀ χ1 : DirichletCharacter ℂ q,
                  ∑ χ2, ∑ χ3, ∑ χ4,
                    (if χ1 = χ3 ∧ χ2 = χ4 ∧ χ1 = χ2 then c χ1 * c χ2 * star (c χ3) * star (c χ4) else 0) =
                    ((‖c χ1‖ ^ 4 : ℝ) : ℂ) := by
                intro χ1
                simp [ite_and, hnorm_four_cast]
              simp_rw [hinner]
              simp [S4, Complex.ofReal_sum]
            rw [hS2_1, hS2_2, hS4_sum]
            simp only [Diag4, OffDiag4, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
            ring
    have hineq : S2 ^ 2 ≤ Diag4 := by
      have hS4_le : S4 ≤ S2 ^ 2 := by
        have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset (DirichletCharacter ℂ q)))
          (f := fun χ => ‖c χ‖ ^ 2) (fun χ _ => sq_nonneg _)
        simpa [S2, S4, ← pow_mul] using h
      simp only [Diag4]
      linarith
    exact ⟨hmain, hineq⟩
  · -- Part (b)
    intro X g S R
    have hS_sq : ∀ α : ℝ,
        S α ^ 2 = ∑ m ∈ Finset.range (2 * X + 1),
          R m * Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * α) := by
      intro α
      simp only [S, R, sq, Finset.sum_mul, Finset.mul_sum]
      have hmul_exp : ∀ a b : ℕ,
          (g a * Complex.exp (2 * Real.pi * Complex.I * (a : ℝ) * α)) *
            (g b * Complex.exp (2 * Real.pi * Complex.I * (b : ℝ) * α)) =
            (g a * g b) * Complex.exp (2 * Real.pi * Complex.I * ((a + b : ℕ) : ℝ) * α) := by
        intro a b
        calc (g a * Complex.exp (2 * Real.pi * Complex.I * (a : ℝ) * α)) *
              (g b * Complex.exp (2 * Real.pi * Complex.I * (b : ℝ) * α))
            = (g a * g b) *
                (Complex.exp (2 * Real.pi * Complex.I * (a : ℝ) * α) *
                  Complex.exp (2 * Real.pi * Complex.I * (b : ℝ) * α)) := by ring
          _ = (g a * g b) * Complex.exp (2 * Real.pi * Complex.I * ((a + b : ℕ) : ℝ) * α) := by
              rw [← Complex.exp_add]
              congr 2; push_cast; ring
      simp_rw [hmul_exp]
      rw [Finset.sum_comm]
      symm
      simp_rw [ite_mul, zero_mul]
      calc ∑ m ∈ Finset.range (2 * X + 1), ∑ a ∈ Finset.range (X + 1),
            (if a ≤ m ∧ m - a ≤ X then
              (g a * g (m - a)) * Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * α)
            else 0)
          = ∑ a ∈ Finset.range (X + 1), ∑ m ∈ Finset.range (2 * X + 1),
              if a ≤ m ∧ m - a ≤ X then
                (g a * g (m - a)) * Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * α)
              else 0 := Finset.sum_comm
        _ = ∑ a ∈ Finset.range (X + 1), ∑ b ∈ Finset.range (X + 1),
              (g a * g b) * Complex.exp (2 * Real.pi * Complex.I * ((a + b : ℕ) : ℝ) * α) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [Finset.mem_range] at ha
            rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun m _ => m - a) ?_ ?_ ?_ ?_
            · intro m hm
              rw [Finset.mem_filter] at hm
              exact Finset.mem_range.mpr (by omega)
            · intro m1 hm1 m2 hm2 heq
              rw [Finset.mem_filter] at hm1 hm2
              omega
            · intro b hb
              rw [Finset.mem_range] at hb
              refine ⟨a + b, ?_, by omega⟩
              rw [Finset.mem_filter, Finset.mem_range]
              omega
            · intro m hm
              rw [Finset.mem_filter] at hm
              have hma : a + (m - a) = m := by omega
              rw [hma]
    have h_orth : ∀ k : ℤ,
        intervalIntegral (fun α : ℝ => Complex.exp (2 * Real.pi * Complex.I * (k : ℝ) * α))
          (-1 / 2 : ℝ) (1 / 2 : ℝ) MeasureTheory.volume =
          if k = 0 then (1 : ℂ) else 0 := by
      intro k
      by_cases hk : k = 0
      · subst hk; simp; norm_num
      · simp only [hk, ↓reduceIte]
        have hc : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero, hk]
        have h := integral_exp_mul_complex (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) hc
        convert h using 1
        have hnum : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (1 / 2 : ℝ)) -
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (-1 / 2 : ℝ)) = 0 := by
          have heq : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (1 / 2 : ℝ) =
              2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (-1 / 2 : ℝ) +
                (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
          rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I k, mul_one, sub_self]
        rw [hnum, zero_div]
    apply Complex.ofReal_injective
    rw [← intervalIntegral.integral_ofReal]
    have hexpand : ∀ α : ℝ,
        ((‖S α‖ ^ 4 : ℝ) : ℂ) =
          ∑ m1 ∈ Finset.range (2 * X + 1), ∑ m2 ∈ Finset.range (2 * X + 1),
            (R m1 * star (R m2)) *
              Complex.exp (2 * Real.pi * Complex.I * (((m1 : ℤ) - (m2 : ℤ) : ℤ) : ℝ) * α) := by
      intro α
      rw [show ‖S α‖ ^ 4 = ‖S α ^ 2‖ ^ 2 by rw [norm_pow]; ring, hnorm_sq_cast, hS_sq]
      simp only [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m1 _ => Finset.sum_congr rfl fun m2 _ => ?_
      have hstar_exp : star (Complex.exp (2 * Real.pi * Complex.I * (m2 : ℝ) * α)) =
          Complex.exp (-(2 * Real.pi * Complex.I * (m2 : ℝ) * α)) := by
        rw [Complex.star_def, ← Complex.exp_conj]
        congr 1; simp [Complex.conj_I, map_ofNat]
      rw [hstar_exp]
      rw [show R m1 * Complex.exp (2 * Real.pi * Complex.I * (m1 : ℝ) * α) *
          (star (R m2) * Complex.exp (-(2 * Real.pi * Complex.I * (m2 : ℝ) * α))) =
          (R m1 * star (R m2)) *
            (Complex.exp (2 * Real.pi * Complex.I * (m1 : ℝ) * α) *
              Complex.exp (-(2 * Real.pi * Complex.I * (m2 : ℝ) * α))) by ring,
        ← Complex.exp_add]
      congr 2; push_cast; ring
    have hcont_sum : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℂ),
        (∀ i ∈ s, Continuous (f i)) → Continuous (fun α => ∑ i ∈ s, f i α) := by
      intro s f hf
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert b t hb iht =>
        have hcb : Continuous (f b) := hf b (Finset.mem_insert_self b t)
        have hct : Continuous (fun α => ∑ i ∈ t, f i α) :=
          iht (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        have hsum : (fun α => ∑ i ∈ insert b t, f i α) = fun α => f b α + ∑ i ∈ t, f i α := by
          funext α; exact Finset.sum_insert hb
        rw [hsum]; exact hcb.add hct
    have hint_sum : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℂ),
        (∀ i ∈ s, Continuous (f i)) →
        intervalIntegral (fun α => ∑ i ∈ s, f i α) (-1 / 2 : ℝ) (1 / 2 : ℝ) MeasureTheory.volume =
          ∑ i ∈ s, intervalIntegral (f i) (-1 / 2 : ℝ) (1 / 2 : ℝ) MeasureTheory.volume := by
      intro s f hf
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hca : Continuous (f a) := hf a (Finset.mem_insert_self a s)
        have hcs : Continuous (fun α => ∑ i ∈ s, f i α) :=
          hcont_sum s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        simp only [Finset.sum_insert ha]
        rw [intervalIntegral.integral_add (hca.intervalIntegrable _ _) (hcs.intervalIntegrable _ _)]
        rw [ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    simp_rw [hexpand]
    rw [hint_sum _ _ (fun m1 _ => hcont_sum _ _ (fun m2 _ => by fun_prop))]
    have hinner_int : ∀ m1 ∈ Finset.range (2 * X + 1),
        intervalIntegral
          (fun α => ∑ m2 ∈ Finset.range (2 * X + 1),
            (R m1 * star (R m2)) *
              Complex.exp (2 * Real.pi * Complex.I * (((m1 : ℤ) - (m2 : ℤ) : ℤ) : ℝ) * α))
          (-1 / 2 : ℝ) (1 / 2 : ℝ) MeasureTheory.volume =
        ((‖R m1‖ ^ 2 : ℝ) : ℂ) := by
      intro m1 hm1
      rw [hint_sum _ _ (fun m2 _ => by fun_prop)]
      simp_rw [intervalIntegral.integral_const_mul, h_orth]
      simp [sub_eq_zero, hm1, hnorm_sq_cast]
    rw [Finset.sum_congr rfl hinner_int, Complex.ofReal_sum]
  · -- Part (c)
    intro E R M hE
    constructor
    · set f : ℕ → ℝ := fun m => ‖R m - M m‖
      have hcs1 : (∑ m ∈ E, f m) ^ 2 ≤ (E.card : ℝ) * ∑ m ∈ E, f m ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq E (fun _ => (1 : ℝ)) f
        simpa using h
      have hcs2 : (∑ m ∈ E, f m ^ 2) ^ 2 ≤ (E.card : ℝ) * ∑ m ∈ E, f m ^ 4 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq E (fun _ => (1 : ℝ)) (fun m => f m ^ 2)
        simpa [← pow_mul] using h
      have htri : ‖∑ m ∈ E, (R m - M m)‖ ≤ ∑ m ∈ E, f m := norm_sum_le E (fun m => R m - M m)
      have h4tri : ‖∑ m ∈ E, (R m - M m)‖ ^ 4 ≤ (∑ m ∈ E, f m) ^ 4 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 4
      have hsq_sq : (∑ m ∈ E, f m) ^ 4 ≤ ((E.card : ℝ) * ∑ m ∈ E, f m ^ 2) ^ 2 := by
        rw [show (∑ m ∈ E, f m) ^ 4 = ((∑ m ∈ E, f m) ^ 2) ^ 2 by ring]
        exact pow_le_pow_left₀ (sq_nonneg _) hcs1 2
      have hfinal : ((E.card : ℝ) * ∑ m ∈ E, f m ^ 2) ^ 2 ≤
          (E.card : ℝ) ^ 3 * ∑ m ∈ E, f m ^ 4 := by
        have : ((E.card : ℝ) * ∑ m ∈ E, f m ^ 2) ^ 2 =
            (E.card : ℝ) ^ 2 * (∑ m ∈ E, f m ^ 2) ^ 2 := by ring
        rw [this]
        have := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg (E.card : ℝ))
        linarith [show (E.card : ℝ) ^ 2 * ((E.card : ℝ) * ∑ m ∈ E, f m ^ 4) =
          (E.card : ℝ) ^ 3 * ∑ m ∈ E, f m ^ 4 by ring]
      exact h4tri.trans (hsq_sq.trans hfinal)
    · intro m0 hm0 hR0
      have heq : ‖M m0‖ ^ 4 = ‖R m0 - M m0‖ ^ 4 := by
        rw [hR0, zero_sub, norm_neg]
      rw [heq]
      exact Finset.single_le_sum (f := fun m => ‖R m - M m‖ ^ 4) (fun m _ => by positivity) hm0
