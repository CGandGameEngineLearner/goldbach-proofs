import Mathlib

open Finset Filter

private lemma hc598_zpow_tendsto_zero {F : Type*}
    [NontriviallyNormedField F] {π : F} (h0 : 0 < ‖π‖) (h1 : ‖π‖ < 1)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) {e : ℕ → ℤ} {c : ℝ}
    (hc : 0 < c)
    (he : Tendsto (fun k => (e k : ℝ) / (s k : ℝ)) atTop (nhds c)) :
    Tendsto (fun k => π ^ e k) atTop (nhds 0) := by
  have hq0 : (0 : ℝ) ≤ ‖π‖ ^ (c / 2) :=
    Real.rpow_nonneg h0.le _
  have hq1 : ‖π‖ ^ (c / 2) < 1 :=
    Real.rpow_lt_one h0.le h1 (half_pos hc)
  have hlim : Tendsto (fun k => (‖π‖ ^ (c / 2)) ^ s k) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp hs
  refine squeeze_zero_norm' ?_ hlim
  have hev1 : ∀ᶠ k in atTop, c / 2 ≤ (e k : ℝ) / (s k : ℝ) :=
    he.eventually (Ici_mem_nhds (half_lt_self hc))
  have hev2 : ∀ᶠ k in atTop, 1 ≤ s k := hs.eventually_ge_atTop 1
  filter_upwards [hev1, hev2] with k hk1 hk2
  have hsk : (0 : ℝ) < s k := by exact_mod_cast hk2
  have hle : (c / 2) * (s k : ℝ) ≤ e k := by
    have := (le_div_iff₀ hsk).mp hk1
    linarith
  have hnorm : ‖π ^ e k‖ = ‖π‖ ^ (e k : ℝ) := by
    rw [norm_zpow, Real.rpow_intCast]
  rw [hnorm]
  have hstep : ‖π‖ ^ (e k : ℝ) ≤ ‖π‖ ^ ((c / 2) * (s k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge h0 h1.le hle
  refine le_trans hstep (le_of_eq ?_)
  rw [Real.rpow_mul h0.le, Real.rpow_natCast]

private lemma hc598_tendsto_sum {ι F : Type*} [DecidableEq ι]
    [NontriviallyNormedField F] (s : Finset ι) (f : ι → ℕ → F) (g : ι → F)
    (h : ∀ i ∈ s, Tendsto (f i) atTop (nhds (g i))) :
    Tendsto (fun k => ∑ i ∈ s, f i k) atTop (nhds (∑ i ∈ s, g i)) := by
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))


theorem Conjectures.EdgePublic.HcFactorizationLimitCoordinateVanishing : ((∀ (F : Type*) [NontriviallyNormedField F] [IsUltrametricDist F]
    (n : ℕ) (π : F), 0 < ‖π‖ → ‖π‖ < 1 →
    ∀ (A i : (Matrix (Fin n) (Fin n) F)ˣ) (w θ : Fin n → ℤ)
      (left right : ℕ → (Matrix (Fin n) (Fin n) F)ˣ)
      (lam : ℕ → Fin n → ℤ) (s : ℕ → ℕ),
    Filter.Tendsto s Filter.atTop Filter.atTop →
    Filter.Tendsto (fun k => (left k : Matrix (Fin n) (Fin n) F))
      Filter.atTop (nhds (i : Matrix (Fin n) (Fin n) F)) →
    (∀ k, (A : Matrix (Fin n) (Fin n) F) *
        Matrix.diagonal (fun p => (π ^ (-(s k : ℤ))) ^ w p) *
        (↑A⁻¹ : Matrix (Fin n) (Fin n) F) =
      (left k : Matrix (Fin n) (Fin n) F) *
        Matrix.diagonal (fun u => π ^ lam k u) *
        (right k : Matrix (Fin n) (Fin n) F)) →
    (∃ C : ℝ, ∀ k p u,
      ‖((↑A⁻¹ : Matrix (Fin n) (Fin n) F) *
        (↑(right k)⁻¹ : Matrix (Fin n) (Fin n) F)) p u‖ ≤ C) →
    (∀ u, Filter.Tendsto (fun k => (lam k u : ℝ) / (s k : ℝ))
      Filter.atTop (nhds (-(θ u : ℝ)))) →
    ∀ p u, w p < θ u →
      ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) *
        (i : Matrix (Fin n) (Fin n) F)) p u = 0)) := by
  intro F _ _ n π hπ0 hπ1 A i w θ left right lam s hs hleft hfact hbound
    hlam p u hp
  obtain ⟨C, hC⟩ := hbound
  have hπne : π ≠ 0 := by
    intro h
    rw [h] at hπ0
    simp at hπ0
  have hunit : ∀ U : (Matrix (Fin n) (Fin n) F)ˣ,
      (↑U⁻¹ : Matrix (Fin n) (Fin n) F) * (U : Matrix (Fin n) (Fin n) F) = 1 ∧
      (U : Matrix (Fin n) (Fin n) F) * (↑U⁻¹ : Matrix (Fin n) (Fin n) F) = 1 := by
    intro U
    exact ⟨Units.inv_mul U, Units.mul_inv U⟩
  have hentry : ∀ k, ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) *
        (left k : Matrix (Fin n) (Fin n) F)) p u =
      π ^ (-(s k : ℤ) * w p - lam k u) *
        ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) *
          (↑(right k)⁻¹ : Matrix (Fin n) (Fin n) F)) p u := by
    intro k
    set D : Matrix (Fin n) (Fin n) F :=
      Matrix.diagonal (fun u => π ^ lam k u) with hD
    set D' : Matrix (Fin n) (Fin n) F :=
      Matrix.diagonal (fun u => π ^ (-lam k u)) with hD'
    set W : Matrix (Fin n) (Fin n) F :=
      Matrix.diagonal (fun p => (π ^ (-(s k : ℤ))) ^ w p) with hW
    set B : Matrix (Fin n) (Fin n) F :=
      (↑A⁻¹ : Matrix (Fin n) (Fin n) F) *
        (↑(right k)⁻¹ : Matrix (Fin n) (Fin n) F) with hB
    have hDD' : D * D' = 1 := by
      rw [hD, hD', Matrix.diagonal_mul_diagonal]
      have hfun : (fun i => π ^ lam k i * π ^ (-lam k i)) = 1 := by
        funext i
        rw [Pi.one_apply, ← zpow_add₀ hπne]
        simp
      rw [hfun]; simp
    have hD'D : D' * D = 1 := by
      rw [hD, hD', Matrix.diagonal_mul_diagonal]
      have hfun : (fun i => π ^ (-lam k i) * π ^ lam k i) = 1 := by
        funext i
        rw [Pi.one_apply, ← zpow_add₀ hπne]
        simp
      rw [hfun]; simp
    have hmat : (↑A⁻¹ : Matrix (Fin n) (Fin n) F) *
          (left k : Matrix (Fin n) (Fin n) F) = W * B * D' := by
      have hkey : ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) *
            (left k : Matrix (Fin n) (Fin n) F)) * D *
            (right k : Matrix (Fin n) (Fin n) F) =
          (W * B * D') * D * (right k : Matrix (Fin n) (Fin n) F) := by
        have hleft_eq : ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) *
              (left k : Matrix (Fin n) (Fin n) F)) * D *
              (right k : Matrix (Fin n) (Fin n) F) =
            W * (↑A⁻¹ : Matrix (Fin n) (Fin n) F) := by
          calc ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) *
                  (left k : Matrix (Fin n) (Fin n) F)) * D *
                  (right k : Matrix (Fin n) (Fin n) F)
              = (↑A⁻¹ : Matrix (Fin n) (Fin n) F) *
                  (((left k : Matrix (Fin n) (Fin n) F) * D) *
                    (right k : Matrix (Fin n) (Fin n) F)) := by
                simp only [mul_assoc]
            _ = (↑A⁻¹ : Matrix (Fin n) (Fin n) F) *
                  (((A : Matrix (Fin n) (Fin n) F) * W) *
                    (↑A⁻¹ : Matrix (Fin n) (Fin n) F)) := by
                rw [← hfact k]
            _ = W * (↑A⁻¹ : Matrix (Fin n) (Fin n) F) := by
                rw [show (↑A⁻¹ : Matrix (Fin n) (Fin n) F) *
                      (((A : Matrix (Fin n) (Fin n) F) * W) *
                        (↑A⁻¹ : Matrix (Fin n) (Fin n) F)) =
                    ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) *
                      (A : Matrix (Fin n) (Fin n) F)) *
                      (W * (↑A⁻¹ : Matrix (Fin n) (Fin n) F)) from by
                    simp only [mul_assoc],
                  (hunit A).1, Matrix.one_mul]
        have hright_eq : (W * B * D') * D *
              (right k : Matrix (Fin n) (Fin n) F) =
            W * (↑A⁻¹ : Matrix (Fin n) (Fin n) F) := by
          have hBD : B * (right k : Matrix (Fin n) (Fin n) F) =
              (↑A⁻¹ : Matrix (Fin n) (Fin n) F) := by
            rw [hB, mul_assoc, (hunit (right k)).1, Matrix.mul_one]
          calc (W * B * D') * D * (right k : Matrix (Fin n) (Fin n) F)
              = W * (B * (right k : Matrix (Fin n) (Fin n) F)) := by
                calc (W * B * D') * D * (right k : Matrix (Fin n) (Fin n) F)
                    = W * (B * ((D' * D) *
                        (right k : Matrix (Fin n) (Fin n) F))) := by
                      simp only [mul_assoc]
                  _ = W * (B * (right k : Matrix (Fin n) (Fin n) F)) := by
                      rw [hD'D, Matrix.one_mul]
            _ = W * (↑A⁻¹ : Matrix (Fin n) (Fin n) F) := by rw [hBD]
        rw [hleft_eq, hright_eq]
      have hcancel := congrArg
        (fun Z : Matrix (Fin n) (Fin n) F =>
          Z * ((↑(right k)⁻¹ : Matrix (Fin n) (Fin n) F) * D')) hkey
      have hcancel_eq : ∀ X : Matrix (Fin n) (Fin n) F,
          X * D * (right k : Matrix (Fin n) (Fin n) F) *
            ((↑(right k)⁻¹ : Matrix (Fin n) (Fin n) F) * D') = X := by
        intro X
        calc X * D * (right k : Matrix (Fin n) (Fin n) F) *
              ((↑(right k)⁻¹ : Matrix (Fin n) (Fin n) F) * D')
            = (X * D) * (((right k : Matrix (Fin n) (Fin n) F) *
                (↑(right k)⁻¹ : Matrix (Fin n) (Fin n) F)) * D') := by
              simp only [mul_assoc]
          _ = (X * D) * D' := by
              rw [(hunit (right k)).2, Matrix.one_mul]
          _ = X := by
              rw [mul_assoc, hDD', Matrix.mul_one]
      rwa [hcancel_eq, hcancel_eq] at hcancel
    rw [hmat]
    have hdiag : (W * B * D') p u =
        (π ^ (-(s k : ℤ))) ^ w p * B p u * π ^ (-lam k u) := by
      simp [hW, hD', Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [hdiag, hB]
    rw [← zpow_mul π (-(s k : ℤ)) (w p), mul_right_comm,
      ← zpow_add₀ hπne,
      show (-(s k : ℤ) * w p + -lam k u) =
        -(s k : ℤ) * w p - lam k u from by ring]
  have hlim_left : Tendsto
      (fun k => ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) *
        (left k : Matrix (Fin n) (Fin n) F)) p u) atTop
      (nhds (((↑A⁻¹ : Matrix (Fin n) (Fin n) F) *
        (i : Matrix (Fin n) (Fin n) F)) p u)) := by
    have hentry_tendsto : ∀ q u, Tendsto
        (fun k => (left k : Matrix (Fin n) (Fin n) F) q u) atTop
        (nhds ((i : Matrix (Fin n) (Fin n) F) q u)) := fun q u =>
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hleft q) u
    simp only [Matrix.mul_apply]
    exact hc598_tendsto_sum Finset.univ _ _ fun q _ =>
      tendsto_const_nhds.mul (hentry_tendsto q u)
  have hlim_pow : Tendsto
      (fun k => π ^ (-(s k : ℤ) * w p - lam k u)) atTop (nhds 0) := by
    refine hc598_zpow_tendsto_zero hπ0 hπ1 hs
      (c := (θ u : ℝ) - w p) ?_ ?_
    · have : (w p : ℝ) < θ u := by exact_mod_cast hp
      linarith
    · have hlim : Tendsto
          (fun k => (-(w p : ℝ)) - (lam k u : ℝ) / (s k : ℝ)) atTop
          (nhds ((θ u : ℝ) - w p)) := by
        have hconst : Tendsto (fun _ : ℕ => (-(w p : ℝ))) atTop
            (nhds (-(w p : ℝ))) := tendsto_const_nhds
        have h := hconst.sub (hlam u)
        convert h using 2
        ring
      refine hlim.congr' ?_
      filter_upwards [hs.eventually_ge_atTop 1] with k hk
      have hsk : (s k : ℝ) ≠ 0 := by
        have : 0 < s k := hk
        exact_mod_cast ne_of_gt this
      field_simp
      push_cast
      ring
  have hlim_right : Tendsto
      (fun k => π ^ (-(s k : ℤ) * w p - lam k u) *
        ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) *
          (↑(right k)⁻¹ : Matrix (Fin n) (Fin n) F)) p u)
      atTop (nhds 0) := by
    have hbound_all : ∀ k, ‖π ^ (-(s k : ℤ) * w p - lam k u) *
          ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) *
            (↑(right k)⁻¹ : Matrix (Fin n) (Fin n) F)) p u‖ ≤
        ‖π ^ (-(s k : ℤ) * w p - lam k u)‖ * max C 0 := by
      intro k
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (le_trans (hC k p u) (le_max_left C 0)) (norm_nonneg _)
    have hnorm : Tendsto
        (fun k => ‖π ^ (-(s k : ℤ) * w p - lam k u)‖) atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hlim_pow
    have hlim_g : Tendsto
        (fun k => ‖π ^ (-(s k : ℤ) * w p - lam k u)‖ * max C 0)
        atTop (nhds 0) := by
      simpa using hnorm.mul_const (max C 0)
    exact squeeze_zero_norm hbound_all hlim_g
  have hlim_entry : Tendsto
      (fun k => ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) *
        (left k : Matrix (Fin n) (Fin n) F)) p u) atTop (nhds 0) :=
    hlim_right.congr (fun k => (hentry k).symm)
  exact tendsto_nhds_unique hlim_left hlim_entry
