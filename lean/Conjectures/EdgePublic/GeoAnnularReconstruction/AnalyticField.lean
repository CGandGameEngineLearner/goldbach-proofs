import Conjectures.EdgePublic.GeoAnnularReconstruction.KernelDeriv

noncomputable section
open scoped Topology BigOperators
open Filter

namespace GeoAnnular

/-! ### 1. 2D Real Polynomials (`Poly2D m`) and Taylor Polynomial Representation -/

def monoFinset (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter fun p => p.1 + p.2 ≤ m

abbrev Poly2D (m : ℕ) := {p : ℕ × ℕ // p ∈ monoFinset m} → ℂ

def polyEval {m : ℕ} (π : Poly2D m) (z : ℂ) : ℂ :=
  ∑ p : {p : ℕ × ℕ // p ∈ monoFinset m}, π p * (z.re : ℂ) ^ p.val.1 * (z.im : ℂ) ^ p.val.2

def polyNorm {m : ℕ} (π : Poly2D m) : ℝ :=
  ∑ p : {p : ℕ × ℕ // p ∈ monoFinset m}, ‖π p‖

lemma mem_monoFinset_iff {m : ℕ} {p : ℕ × ℕ} :
    p ∈ monoFinset m ↔ p.1 + p.2 ≤ m := by
  simp only [monoFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨⟨by omega, by omega⟩, h⟩

lemma polyEval_zero {m : ℕ} (z : ℂ) : polyEval (0 : Poly2D m) z = 0 := by
  simp [polyEval]

lemma polyEval_add {m : ℕ} (π₁ π₂ : Poly2D m) (z : ℂ) :
    polyEval (π₁ + π₂) z = polyEval π₁ z + polyEval π₂ z := by
  unfold polyEval
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Pi.add_apply]; ring

lemma polyEval_sub {m : ℕ} (π₁ π₂ : Poly2D m) (z : ℂ) :
    polyEval (π₁ - π₂) z = polyEval π₁ z - polyEval π₂ z := by
  unfold polyEval
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Pi.sub_apply]; ring

lemma polyEval_smul {m : ℕ} (c : ℝ) (π : Poly2D m) (z : ℂ) :
    polyEval (c • π) z = c • polyEval π z := by
  unfold polyEval
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Pi.smul_apply, Complex.real_smul]; ring

lemma polyNorm_nonneg {m : ℕ} (π : Poly2D m) : 0 ≤ polyNorm π :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma polyNorm_eq_zero_iff {m : ℕ} (π : Poly2D m) : polyNorm π = 0 ↔ π = 0 := by
  unfold polyNorm
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => norm_nonneg _)]
  constructor
  · intro h; ext p; exact norm_eq_zero.mp (h p (Finset.mem_univ p))
  · intro h p _; rw [h]; simp

lemma polyNorm_smul {m : ℕ} (c : ℝ) (π : Poly2D m) :
    polyNorm (c • π) = |c| * polyNorm π := by
  unfold polyNorm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [Real.norm_eq_abs]

lemma polyNorm_le_coeff {m : ℕ} (π : Poly2D m) (p : {p : ℕ × ℕ // p ∈ monoFinset m}) :
    ‖π p‖ ≤ polyNorm π :=
  Finset.single_le_sum (f := fun q => ‖π q‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ p)

/-- Every `m`-th order real Taylor polynomial of `f : ℂ → ℂ` at `0` is represented by a `Poly2D m`. -/
theorem taylorPoly_is_poly2D (m : ℕ) (f : ℂ → ℂ) :
    ∃ π : Poly2D m, ∀ z : ℂ, taylorPoly m f z = polyEval π z := by
  let termCoeff (k : ℕ) (p : ℕ × ℕ) : ℂ :=
    ∑ σ ∈ Finset.univ.filter (fun σ : Fin k → Bool =>
        ((Finset.univ.filter fun i => σ i = false).card,
         (Finset.univ.filter fun i => σ i = true).card) = p),
      ((k.factorial : ℝ)⁻¹ : ℂ) *
        iteratedFDeriv ℝ k f 0 (fun i => if σ i then Complex.I else (1 : ℂ))
  refine ⟨fun p => ∑ k ∈ Finset.range (m + 1), termCoeff k p.val, fun z => ?_⟩
  have hsingle : ∀ k ∈ Finset.range (m + 1),
      ((k.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ k f 0 (fun _ => z) =
      ∑ p : {p : ℕ × ℕ // p ∈ monoFinset m},
        termCoeff k p.val * (z.re : ℂ) ^ p.val.1 * (z.im : ℂ) ^ p.val.2 := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    let M := iteratedFDeriv ℝ k f 0
    have hdecomp : z = ∑ b : Bool, if b then z.im • Complex.I else z.re • (1 : ℂ) := by
      simp only [Fintype.sum_bool, ite_true]
      apply Complex.ext <;> simp
    have hM_sum : M (fun _ => z) =
        ∑ σ : Fin k → Bool,
          ((z.re : ℂ) ^ (Finset.univ.filter fun i => σ i = false).card *
           (z.im : ℂ) ^ (Finset.univ.filter fun i => σ i = true).card) *
          M (fun i => if σ i then Complex.I else (1 : ℂ)) := by
      have h1 : (fun _ : Fin k => z) = fun _ => ∑ b ∈ (Finset.univ : Finset Bool),
          if b then z.im • Complex.I else z.re • (1 : ℂ) := by
        ext _; exact hdecomp
      rw [h1, M.map_sum_finset]
      have hpi : (Fintype.piFinset fun _ : Fin k => (Finset.univ : Finset Bool)) = Finset.univ := by
        ext σ; simp
      rw [hpi]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hsm : (fun i : Fin k => if σ i then z.im • Complex.I else z.re • (1 : ℂ)) =
          fun i => (if σ i then z.im else z.re) • (if σ i then Complex.I else (1 : ℂ)) := by
        ext i; cases σ i <;> simp
      rw [hsm, M.map_smul_univ]
      have hprod : (∏ i : Fin k, if σ i then z.im else z.re) =
          z.re ^ (Finset.univ.filter fun i => σ i = false).card *
          z.im ^ (Finset.univ.filter fun i => σ i = true).card := by
        have hdisj : Disjoint (Finset.univ.filter fun i : Fin k => σ i = false)
            (Finset.univ.filter fun i : Fin k => σ i = true) := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          have h1 := (Finset.mem_filter.mp hi1).2
          have h2 := (Finset.mem_filter.mp hi2).2
          rw [h1] at h2; exact Bool.false_ne_true h2
        have hunion : (Finset.univ.filter fun i : Fin k => σ i = false) ∪
            (Finset.univ.filter fun i : Fin k => σ i = true) = Finset.univ := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          cases σ i
          · exact Or.inl rfl
          · exact Or.inr rfl
        conv_lhs => rw [← hunion, Finset.prod_union hdisj]
        congr 1
        · have hp1 : (∏ i ∈ Finset.univ.filter fun i : Fin k => σ i = false,
              if σ i then z.im else z.re) =
              ∏ _i ∈ Finset.univ.filter fun i : Fin k => σ i = false, z.re :=
            Finset.prod_congr rfl fun i hi => by
              rw [(Finset.mem_filter.mp hi).2]; rfl
          rw [hp1, Finset.prod_const]
        · have hp2 : (∏ i ∈ Finset.univ.filter fun i : Fin k => σ i = true,
              if σ i then z.im else z.re) =
              ∏ _i ∈ Finset.univ.filter fun i : Fin k => σ i = true, z.im :=
            Finset.prod_congr rfl fun i hi => by
              rw [(Finset.mem_filter.mp hi).2]; rfl
          rw [hp2, Finset.prod_const]
      rw [hprod, Complex.real_smul]
      push_cast; rfl
    change ((k.factorial : ℝ)⁻¹) • M (fun _ => z) = _
    rw [hM_sum, Finset.smul_sum]
    -- Group sum over `σ : Fin k → Bool` by `(count false, count true) ∈ monoFinset m`.
    let key : (Fin k → Bool) → {p : ℕ × ℕ // p ∈ monoFinset m} := fun σ =>
      ⟨((Finset.univ.filter fun i => σ i = false).card,
        (Finset.univ.filter fun i => σ i = true).card), by
        rw [mem_monoFinset_iff]
        have hdisj : Disjoint (Finset.univ.filter fun i : Fin k => σ i = false)
            (Finset.univ.filter fun i : Fin k => σ i = true) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          have e1 := (Finset.mem_filter.mp h1).2
          have e2 := (Finset.mem_filter.mp h2).2
          rw [e1] at e2; exact Bool.false_ne_true e2
        have hunion : (Finset.univ.filter fun i : Fin k => σ i = false) ∪
            (Finset.univ.filter fun i : Fin k => σ i = true) = Finset.univ := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          cases σ i <;> simp
        have hcard := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ, Fintype.card_fin] at hcard
        omega⟩
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin k → Bool)) key]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hfib : (Finset.univ.filter fun σ => key σ = p) =
        Finset.univ.filter (fun σ : Fin k → Bool =>
          ((Finset.univ.filter fun i => σ i = false).card,
           (Finset.univ.filter fun i => σ i = true).card) = p.val) := by
      ext σ; simp [key, Subtype.ext_iff]
    rw [hfib]
    dsimp [termCoeff]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have hpair := (Finset.mem_filter.mp hσ).2
    have h1 : (Finset.univ.filter fun i => σ i = false).card = p.val.1 := congrArg Prod.fst hpair
    have h2 : (Finset.univ.filter fun i => σ i = true).card = p.val.2 := congrArg Prod.snd hpair
    rw [h1, h2]
    push_cast
    dsimp [M]; ring
  unfold taylorPoly polyEval
  rw [Finset.sum_congr rfl hsingle, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]

/-- A homogeneous degree-`d` polynomial in `(z.re, z.im)` that vanishes on the unit circle `‖θ‖ = 1`
has all degree-`d` coefficients equal to zero. -/
lemma poly_homog_eq_zero_of_circle {m d : ℕ} (π : Poly2D m)
    (hvan : ∀ θ : ℂ, ‖θ‖ = 1 →
      ∑ p ∈ (Finset.univ : Finset {p : ℕ × ℕ // p ∈ monoFinset m}).filter (fun p => p.val.1 + p.val.2 = d),
        π p * (θ.re : ℂ) ^ p.val.1 * (θ.im : ℂ) ^ p.val.2 = 0) :
    ∀ p : {p : ℕ × ℕ // p ∈ monoFinset m}, p.val.1 + p.val.2 = d → π p = 0 := by
  -- Define univariate polynomial `P(X) = ∑_{j=0}^d c_j X^j` where `c_j = π(d-j, j)` (if `d ≤ m`).
  by_cases hdm : d ≤ m
  · let coeffJ : ℕ → ℂ := fun j =>
      if hj : j ≤ d then π ⟨(d - j, j), mem_monoFinset_iff.mpr (by omega)⟩ else 0
    let P : Polynomial ℂ := ∑ j ∈ Finset.range (d + 1), Polynomial.C (coeffJ j) * Polynomial.X ^ j
    have hP_eval : ∀ t : ℝ, P.eval (t : ℂ) = 0 := by
      intro t
      let w : ℂ := ⟨1, t⟩
      have hw_pos : 0 < ‖w‖ := by
        have : w ≠ 0 := fun h => by have := congrArg Complex.re h; simp [w] at this
        exact norm_pos_iff.mpr this
      let θ : ℂ := (‖w‖⁻¹ : ℝ) • w
      have hθ_norm : ‖θ‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
      have hθ_re : θ.re = ‖w‖⁻¹ := by simp [θ, w]
      have hθ_im : θ.im = ‖w‖⁻¹ * t := by simp [θ, w]
      have h0 := hvan θ hθ_norm
      have hmul : (‖w‖ : ℂ) ^ d *
          (∑ p ∈ (Finset.univ : Finset {p : ℕ × ℕ // p ∈ monoFinset m}).filter (fun p => p.val.1 + p.val.2 = d),
            π p * (θ.re : ℂ) ^ p.val.1 * (θ.im : ℂ) ^ p.val.2) = 0 := by
        rw [h0, mul_zero]
      rw [Finset.mul_sum] at hmul
      have hterm : ∀ p ∈ (Finset.univ : Finset {p : ℕ × ℕ // p ∈ monoFinset m}).filter (fun p => p.val.1 + p.val.2 = d),
          (‖w‖ : ℂ) ^ d * (π p * (θ.re : ℂ) ^ p.val.1 * (θ.im : ℂ) ^ p.val.2) =
          π p * (t : ℂ) ^ p.val.2 := by
        intro p hp
        have hd_eq : p.val.1 + p.val.2 = d := (Finset.mem_filter.mp hp).2
        rw [hθ_re, hθ_im]
        push_cast
        have hw_ne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
        rw [mul_pow, ← hd_eq, pow_add, inv_pow, inv_pow]
        field_simp [hw_ne]
      rw [Finset.sum_congr rfl hterm] at hmul
      have hbij : (∑ p ∈ (Finset.univ : Finset {p : ℕ × ℕ // p ∈ monoFinset m}).filter (fun p => p.val.1 + p.val.2 = d),
          π p * (t : ℂ) ^ p.val.2) = P.eval (t : ℂ) := by
        have hevP : P.eval (t : ℂ) =
            ∑ j ∈ Finset.range (d + 1), (Polynomial.C (coeffJ j) * Polynomial.X ^ j).eval (t : ℂ) :=
          map_sum (Polynomial.evalRingHom (t : ℂ)) _ _
        rw [hevP]
        refine Finset.sum_bij (fun p _ => p.val.2) ?_ ?_ ?_ ?_
        · intro p hp
          have hd_eq := (Finset.mem_filter.mp hp).2
          exact Finset.mem_range.mpr (by omega)
        · intro p₁ hp₁ p₂ hp₂ hEq
          have hd1 := (Finset.mem_filter.mp hp₁).2
          have hd2 := (Finset.mem_filter.mp hp₂).2
          ext : 1
          exact Prod.ext (by omega) hEq
        · intro j hj
          have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          refine ⟨⟨(d - j, j), mem_monoFinset_iff.mpr (by omega)⟩, ?_, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
        · intro p hp
          have hd_eq := (Finset.mem_filter.mp hp).2
          have hjd : p.val.2 ≤ d := by omega
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
            coeffJ, hjd, dite_true]
          congr 2
          ext : 1
          exact Prod.ext (by dsimp; omega) rfl
      rw [← hbij]
      exact hmul
    have hP_zero : P = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      have hsub : Set.range (Complex.ofReal : ℝ → ℂ) ⊆ {z : ℂ | P.IsRoot z} := by
        rintro z ⟨t, rfl⟩
        exact hP_eval t
      exact (Set.infinite_range_of_injective Complex.ofReal_injective).mono hsub
    intro p hp
    have hjd : p.val.2 ≤ d := by omega
    have hcoeff : P.coeff p.val.2 = coeffJ p.val.2 := by
      have hcfP : P.coeff p.val.2 =
          ∑ j ∈ Finset.range (d + 1), (Polynomial.C (coeffJ j) * Polynomial.X ^ j).coeff p.val.2 :=
        map_sum (Polynomial.lcoeff ℂ p.val.2) _ _
      rw [hcfP]
      rw [Finset.sum_eq_single p.val.2]
      · simp
      · intro j _ hne
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne.symm]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [hP_zero, Polynomial.coeff_zero] at hcoeff
    have hc0 : coeffJ p.val.2 = 0 := hcoeff.symm
    simp only [coeffJ, hjd, dite_true] at hc0
    have hpeq : (⟨(d - p.val.2, p.val.2), mem_monoFinset_iff.mpr (by omega)⟩ :
        {q : ℕ × ℕ // q ∈ monoFinset m}) = p := by
      ext : 1; exact Prod.ext (by dsimp; omega) rfl
    rwa [hpeq] at hc0
  · intro p hp
    have hle : p.val.1 + p.val.2 ≤ m := mem_monoFinset_iff.mp p.property
    omega

/-! ### 2. Connectedness of the Complement of a Finite Set in `ℂ` -/

lemma isPreconnected_compl_finset (S : Finset ℂ) : IsPreconnected ((S : Set ℂ)ᶜ) := by
  intro U V hU hV hsub ⟨z₁, hz₁S, hz₁U⟩ ⟨z₂, hz₂S, hz₂V⟩
  by_cases hne : z₁ = z₂
  · subst hne; exact ⟨z₁, hz₁S, hz₁U, hz₂V⟩
  -- For `t : ℝ`, define midpoint-orthogonal `w t = (z₁ + z₂) / 2 + t • ((z₂ - z₁) * I)`.
  let d : ℂ := z₂ - z₁
  have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  let w : ℝ → ℂ := fun t => (z₁ + z₂) / 2 + (t : ℂ) * (d * Complex.I)
  -- Each `u ∈ S` blocks at most 1 value of `t` on `segment ℝ z₁ (w t)` and at most 1 on `segment ℝ (w t) z₂`.
  have hbad1 : ∀ u ∈ S, ∃ t₀ : ℝ, ∀ t : ℝ, u ∈ segment ℝ z₁ (w t) → t = t₀ := by
    intro u _
    by_cases hex : ∃ t : ℝ, u ∈ segment ℝ z₁ (w t)
    · obtain ⟨t₀, ht₀⟩ := hex
      refine ⟨t₀, fun t ht => ?_⟩
      rcases ht₀ with ⟨a₀, b₀, ha₀, hb₀, hab₀, hEq₀⟩
      rcases ht with ⟨a, b, ha, hb, hab, hEq⟩
      -- Rewrite `u - z₁ = b • (w t - z₁)` and notice `(w t - z₁) / d = 1/2 + t * I`.
      have hdiv : ∀ (τ : ℝ) (a' b' : ℝ), a' + b' = 1 → a' • z₁ + b' • w τ = u →
          (u - z₁) / d = (b' / 2 : ℝ) + ((b' * τ : ℝ) : ℂ) * Complex.I := by
        intro τ a' b' hab' hE
        have hsub' : u - z₁ = (b' : ℂ) * (w τ - z₁) := by
          have : a' • z₁ + b' • w τ - z₁ = b' • (w τ - z₁) := by
            have : a' = 1 - b' := by linarith
            rw [this, sub_smul, one_smul, smul_sub]; ring
          rw [← hE, this, Complex.real_smul]
        have hwz : w τ - z₁ = d * ((1 / 2 : ℂ) + (τ : ℂ) * Complex.I) := by
          dsimp [w, d]; ring
        rw [hsub', hwz]
        field_simp [hd]
        push_cast; ring
      have h1 := hdiv t₀ a₀ b₀ hab₀ hEq₀
      have h2 := hdiv t a b hab hEq
      have hEqC := h1.symm.trans h2
      have hre := congrArg Complex.re hEqC
      have him := congrArg Complex.im hEqC
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, zero_add] at hre him
      have hb_eq : b₀ = b := by linarith
      have hb_ne : b ≠ 0 := by
        intro hb0
        have ha1 : a = 1 := by linarith
        rw [ha1, hb0, one_smul, zero_smul, add_zero] at hEq
        exact hz₁S (hEq ▸ (‹u ∈ S›))
      rw [hb_eq] at him
      exact mul_left_cancel₀ hb_ne him.symm
    · exact ⟨0, fun t ht => absurd ⟨t, ht⟩ hex⟩
  have hbad2 : ∀ u ∈ S, ∃ t₀ : ℝ, ∀ t : ℝ, u ∈ segment ℝ (w t) z₂ → t = t₀ := by
    intro u _
    by_cases hex : ∃ t : ℝ, u ∈ segment ℝ (w t) z₂
    · obtain ⟨t₀, ht₀⟩ := hex
      refine ⟨t₀, fun t ht => ?_⟩
      rcases ht₀ with ⟨a₀, b₀, ha₀, hb₀, hab₀, hEq₀⟩
      rcases ht with ⟨a, b, ha, hb, hab, hEq⟩
      have hdiv : ∀ (τ : ℝ) (a' b' : ℝ), a' + b' = 1 → a' • w τ + b' • z₂ = u →
          (u - z₂) / d = (-(a' / 2) : ℝ) + ((a' * τ : ℝ) : ℂ) * Complex.I := by
        intro τ a' b' hab' hE
        have hsub' : u - z₂ = (a' : ℂ) * (w τ - z₂) := by
          have : a' • w τ + b' • z₂ - z₂ = a' • (w τ - z₂) := by
            have : b' = 1 - a' := by linarith
            rw [this, sub_smul, one_smul, smul_sub]; ring
          rw [← hE, this, Complex.real_smul]
        have hwz : w τ - z₂ = d * (-(1 / 2 : ℂ) + (τ : ℂ) * Complex.I) := by
          dsimp [w, d]; ring
        rw [hsub', hwz]
        field_simp [hd]
        push_cast; ring
      have h1 := hdiv t₀ a₀ b₀ hab₀ hEq₀
      have h2 := hdiv t a b hab hEq
      have hEqC := h1.symm.trans h2
      have hre := congrArg Complex.re hEqC
      have him := congrArg Complex.im hEqC
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, zero_add] at hre him
      have ha_eq : a₀ = a := by linarith
      have ha_ne : a ≠ 0 := by
        intro ha0
        have hb1 : b = 1 := by linarith
        rw [ha0, hb1, zero_smul, one_smul, zero_add] at hEq
        exact hz₂S (hEq ▸ (‹u ∈ S›))
      rw [ha_eq] at him
      exact mul_left_cancel₀ ha_ne him.symm
    · exact ⟨0, fun t ht => absurd ⟨t, ht⟩ hex⟩
  choose f1 hf1 using hbad1
  choose f2 hf2 using hbad2
  let bad : Finset ℝ := S.attach.image (fun u => f1 u.1 u.2) ∪ S.attach.image (fun u => f2 u.1 u.2)
  obtain ⟨t, ht_not⟩ := Infinite.exists_notMem_finset bad
  have hseg1 : segment ℝ z₁ (w t) ⊆ (S : Set ℂ)ᶜ := by
    intro u hu huS
    have ht1 : t = f1 u huS := hf1 u huS t hu
    apply ht_not
    rw [ht1]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨u, huS⟩, Finset.mem_attach _ _, rfl⟩)
  have hseg2 : segment ℝ (w t) z₂ ⊆ (S : Set ℂ)ᶜ := by
    intro u hu huS
    have ht2 : t = f2 u huS := hf2 u huS t hu
    apply ht_not
    rw [ht2]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨u, huS⟩, Finset.mem_attach _ _, rfl⟩)
  have hconn : IsPreconnected (segment ℝ z₁ (w t) ∪ segment ℝ (w t) z₂) :=
    (convex_segment z₁ (w t)).isPreconnected.union'
      ⟨w t, right_mem_segment ℝ z₁ (w t), left_mem_segment ℝ (w t) z₂⟩
      (convex_segment (w t) z₂).isPreconnected
  have hseg_sub : segment ℝ z₁ (w t) ∪ segment ℝ (w t) z₂ ⊆ (S : Set ℂ)ᶜ :=
    Set.union_subset hseg1 hseg2
  obtain ⟨z, hz_seg, hzUV⟩ := hconn U V hU hV (hseg_sub.trans hsub)
    ⟨z₁, Or.inl (left_mem_segment ℝ z₁ (w t)), hz₁U⟩
    ⟨z₂, Or.inr (right_mem_segment ℝ (w t) z₂), hz₂V⟩
  exact ⟨z, hseg_sub hz_seg, hzUV⟩

/-! ### 3. Limit Euclidean Field `euclField` and Real-Analyticity -/

def euclField (s : ℝ) (S : Finset ℂ) (c : ℂ → ℝ) (v : ℂ → ℂ) (z : ℂ) : ℂ :=
  (∑ u ∈ S, (c u : ℂ) * euclGrad s u z) + ∑ u ∈ S, euclDipole s u (v u) z

private lemma analyticAt_rpow_norm_sq {a : ℝ} {z₀ u : ℂ} (hne : z₀ ≠ u) :
    AnalyticAt ℝ (fun z : ℂ => (‖z - u‖ ^ 2) ^ a) z₀ := by
  set d0 := ‖z₀ - u‖ ^ 2
  have hd0 : 0 < d0 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  let q : ℂ → ℝ := fun z =>
    ((z.re - z₀.re) ^ 2 + (z.im - z₀.im) ^ 2 +
      2 * ((z₀.re - u.re) * (z.re - z₀.re) + (z₀.im - u.im) * (z.im - z₀.im))) / d0
  have hq0 : q z₀ = 0 := by simp [q]
  have hq_an : AnalyticAt ℝ q z₀ := by
    have hre : AnalyticAt ℝ (fun z : ℂ => z.re) z₀ := Complex.reCLM.analyticAt z₀
    have him : AnalyticAt ℝ (fun z : ℂ => z.im) z₀ := Complex.imCLM.analyticAt z₀
    have hdr : AnalyticAt ℝ (fun z : ℂ => z.re - z₀.re) z₀ := hre.sub analyticAt_const
    have hdi : AnalyticAt ℝ (fun z : ℂ => z.im - z₀.im) z₀ := him.sub analyticAt_const
    exact (((hdr.pow 2).add (hdi.pow 2)).add
      (analyticAt_const.mul ((analyticAt_const.mul hdr).add (analyticAt_const.mul hdi)))).div
      analyticAt_const hd0.ne'
  have hbase : AnalyticAt ℝ (fun x : ℝ => (1 + x) ^ a) (q z₀) := by
    rw [hq0]; exact (Real.one_add_rpow_hasFPowerSeriesAt_zero (a := a)).analyticAt
  have hcomp : AnalyticAt ℝ (fun z : ℂ => d0 ^ a * (1 + q z) ^ a) z₀ :=
    analyticAt_const.mul (hbase.comp hq_an)
  refine hcomp.congr ?_
  filter_upwards [Filter.Eventually.of_forall fun z : ℂ => trivial] with z _
  have hnorm_eq : ‖z - u‖ ^ 2 = d0 * (1 + q z) := by
    have h1 : ‖z - u‖ ^ 2 = (z.re - u.re) ^ 2 + (z.im - u.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    have h2 : d0 = (z₀.re - u.re) ^ 2 + (z₀.im - u.im) ^ 2 := by
      dsimp [d0]; rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    dsimp [q]
    field_simp [hd0.ne']
    rw [h1, h2]; ring
  rw [hnorm_eq, Real.mul_rpow hd0.le (by
    have hnn : 0 ≤ ‖z - u‖ ^ 2 := sq_nonneg _
    rw [hnorm_eq] at hnn
    exact nonneg_of_mul_nonneg_right hnn hd0)]

lemma euclField_analyticOnNhd (s : ℝ) (S : Finset ℂ) (c : ℂ → ℝ) (v : ℂ → ℂ) :
    AnalyticOnNhd ℝ (euclField s S c v) ((S : Set ℂ)ᶜ) := by
  intro z₀ hz₀
  have hgrad_an : ∀ u ∈ S, AnalyticAt ℝ (fun z => (c u : ℂ) * euclGrad s u z) z₀ := by
    intro u hu
    have hne : z₀ ≠ u := fun h => hz₀ (h ▸ hu)
    have hpw : AnalyticAt ℝ (fun z : ℂ => (‖z - u‖ ^ 2) ^ (-(s + 2) / 2)) z₀ :=
      analyticAt_rpow_norm_sq hne
    have hlin : AnalyticAt ℝ (fun z : ℂ => z - u) z₀ := analyticAt_id.sub analyticAt_const
    have hev : (fun z => (c u : ℂ) * euclGrad s u z) =ᶠ[𝓝 z₀]
        fun z => (c u : ℂ) * ((sCoeff s * (‖z - u‖ ^ 2) ^ (-(s + 2) / 2)) • (z - u)) := by
      filter_upwards [isOpen_ne.mem_nhds hne] with z hz
      rw [euclGrad_eq s hz]
      have hpow : ‖z - u‖ ^ (-s - 2) = (‖z - u‖ ^ 2) ^ (-(s + 2) / 2) := by
        rw [← Real.rpow_natCast ‖z - u‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; ring
      rw [hpow]; simp only [Complex.real_smul]
    have h_an : AnalyticAt ℝ (fun z => (c u : ℂ) * ((sCoeff s * (‖z - u‖ ^ 2) ^ (-(s + 2) / 2)) • (z - u))) z₀ :=
      analyticAt_const.mul ((analyticAt_const.mul hpw).smul hlin)
    exact h_an.congr hev.symm
  have hdip_an : ∀ u ∈ S, AnalyticAt ℝ (euclDipole s u (v u)) z₀ := by
    intro u hu
    have hne : z₀ ≠ u := fun h => hz₀ (h ▸ hu)
    have hpw1 : AnalyticAt ℝ (fun z : ℂ => (‖z - u‖ ^ 2) ^ (-(s + 2) / 2)) z₀ :=
      analyticAt_rpow_norm_sq hne
    have hpw2 : AnalyticAt ℝ (fun z : ℂ => (‖z - u‖ ^ 2) ^ (-(s + 4) / 2)) z₀ :=
      analyticAt_rpow_norm_sq hne
    have hlin : AnalyticAt ℝ (fun z : ℂ => z - u) z₀ := analyticAt_id.sub analyticAt_const
    have hinn : AnalyticAt ℝ (fun z : ℂ => inner ℝ (z - u) (v u)) z₀ := by
      have hre : AnalyticAt ℝ (fun z : ℂ => z.re) z₀ := Complex.reCLM.analyticAt z₀
      have him : AnalyticAt ℝ (fun z : ℂ => z.im) z₀ := Complex.imCLM.analyticAt z₀
      have heq : (fun z : ℂ => inner ℝ (z - u) (v u)) =
          fun z => (z.re - u.re) * (v u).re + (z.im - u.im) * (v u).im := by
        ext z; simp [Complex.inner, mul_comm]; ring
      rw [heq]
      exact ((hre.sub analyticAt_const).mul analyticAt_const).add
        ((him.sub analyticAt_const).mul analyticAt_const)
    have hev : euclDipole s u (v u) =ᶠ[𝓝 z₀]
        fun z => (-sCoeff s) • ((‖z - u‖ ^ 2) ^ (-(s + 2) / 2) • v u -
          ((s + 2) * (‖z - u‖ ^ 2) ^ (-(s + 4) / 2) * inner ℝ (z - u) (v u)) • (z - u)) := by
      filter_upwards [isOpen_ne.mem_nhds hne] with z hz
      rw [euclDipole_eq s hz]
      have h1 : ‖z - u‖ ^ (-s - 2) = (‖z - u‖ ^ 2) ^ (-(s + 2) / 2) := by
        rw [← Real.rpow_natCast ‖z - u‖ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
      have h2 : ‖z - u‖ ^ (-s - 4) = (‖z - u‖ ^ 2) ^ (-(s + 4) / 2) := by
        rw [← Real.rpow_natCast ‖z - u‖ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
      have hi : z.re * (v u).re - u.re * (v u).re + z.im * (v u).im - u.im * (v u).im = inner ℝ (z - u) (v u) := by
        simp [Complex.inner]; ring
      rw [h1, h2, hi]
      simp only [Complex.real_smul]; push_cast; ring
    have h_a1 : AnalyticAt ℝ (fun z : ℂ => (‖z - u‖ ^ 2) ^ (-(s + 2) / 2) • v u) z₀ :=
      hpw1.smul analyticAt_const
    have h_a2 : AnalyticAt ℝ (fun z : ℂ => ((s + 2) * (‖z - u‖ ^ 2) ^ (-(s + 4) / 2) * inner ℝ (z - u) (v u)) • (z - u)) z₀ :=
      ((analyticAt_const.mul hpw2).mul hinn).smul hlin
    have h_c : AnalyticAt ℝ (fun _ : ℂ => (-sCoeff s : ℝ)) z₀ := analyticAt_const
    exact (h_c.smul (h_a1.sub h_a2)).congr hev.symm
  unfold euclField
  exact (Finset.analyticAt_fun_sum S hgrad_an).add (Finset.analyticAt_fun_sum S hdip_an)

/-! ### 4. Scaled Inversion Field `G_ext(p, τ)` and Asymptotic Vanishing -/

def G_ext (s : ℝ) (S : Finset ℂ) (c : ℂ → ℝ) (v : ℂ → ℂ) (p : ℂ) (τ : ℝ) : ℂ :=
  (∑ u ∈ S, (c u : ℂ) * ((sCoeff s * (‖p - τ • u‖ ^ 2) ^ (-(s + 2) / 2)) • (p - τ • u))) +
  ∑ u ∈ S, (-sCoeff s) •
    ((τ * (‖p - τ • u‖ ^ 2) ^ (-(s + 2) / 2)) • v u -
      ((s + 2) * τ * (‖p - τ • u‖ ^ 2) ^ (-(s + 4) / 2) * inner ℝ (p - τ • u) (v u)) • (p - τ • u))

lemma euclField_eq_G_ext {s : ℝ} {S : Finset ℂ} {c : ℂ → ℝ} {v : ℂ → ℂ}
    {z : ℂ} (hz : 0 < ‖z‖) (hnotin : ∀ u ∈ S, z ≠ u) :
    euclField s S c v z = (‖z‖ ^ (-s - 1) : ℝ) • G_ext s S c v ((‖z‖⁻¹ : ℝ) • z) (‖z‖⁻¹) := by
  set r := ‖z‖
  have hr : 0 < r := hz
  set p : ℂ := (r⁻¹ : ℝ) • z
  set τ : ℝ := r⁻¹
  have hpu : ∀ u ∈ S, z - u = r • (p - τ • u) := by
    intro u _
    dsimp [p, τ]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
  have hnorm_pu : ∀ u ∈ S, ‖z - u‖ = r * ‖p - τ • u‖ := by
    intro u hu
    rw [hpu u hu, norm_smul, Real.norm_of_nonneg hr.le]
  have hpu_pos : ∀ u ∈ S, 0 < ‖p - τ • u‖ := by
    intro u hu
    have hpos : 0 < ‖z - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hnotin u hu))
    rw [hnorm_pu u hu] at hpos
    exact pos_of_mul_pos_right hpos hr.le
  unfold euclField G_ext
  rw [smul_add, Finset.smul_sum, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun u hu => ?_
    rw [euclGrad_eq s (hnotin u hu), hnorm_pu u hu, hpu u hu,
      Real.mul_rpow hr.le (norm_nonneg _),
      show ‖p - τ • u‖ ^ (-s - 2) = (‖p - τ • u‖ ^ 2) ^ (-(s + 2) / 2) by
        rw [← Real.rpow_natCast ‖p - τ • u‖ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring]
    have hrpow : r ^ (-s - 2) * r = r ^ (-s - 1) := by
      conv_lhs => rhs; rw [← Real.rpow_one r]
      rw [← Real.rpow_add hr]; congr 1; ring
    simp only [Complex.real_smul]; push_cast
    calc (c u : ℂ) * ((sCoeff s : ℂ) * ((r ^ (-s - 2) : ℝ) * ((‖p - τ • u‖ ^ 2) ^ (-(s + 2) / 2) : ℝ)) *
            ((r : ℂ) * (p - (τ : ℂ) * u)))
        = (r ^ (-s - 2) * r : ℝ) * ((c u : ℂ) * ((sCoeff s : ℂ) * ((‖p - τ • u‖ ^ 2) ^ (-(s + 2) / 2) : ℝ) *
            (p - (τ : ℂ) * u))) := by push_cast; ring
      _ = (r ^ (-s - 1) : ℝ) * ((c u : ℂ) * ((sCoeff s : ℂ) * ((‖p - τ • u‖ ^ 2) ^ (-(s + 2) / 2) : ℝ) *
            (p - (τ : ℂ) * u))) := by rw [hrpow]
  · refine Finset.sum_congr rfl fun u hu => ?_
    rw [euclDipole_eq s (hnotin u hu)]
    have hi : z.re * (v u).re - u.re * (v u).re + z.im * (v u).im - u.im * (v u).im = inner ℝ (z - u) (v u) := by
      simp [Complex.inner]; ring
    rw [hi, hnorm_pu u hu, hpu u hu,
      Real.mul_rpow hr.le (norm_nonneg _), Real.mul_rpow hr.le (norm_nonneg _),
      real_inner_smul_left,
      show ‖p - τ • u‖ ^ (-s - 2) = (‖p - τ • u‖ ^ 2) ^ (-(s + 2) / 2) by
        rw [← Real.rpow_natCast ‖p - τ • u‖ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring,
      show ‖p - τ • u‖ ^ (-s - 4) = (‖p - τ • u‖ ^ 2) ^ (-(s + 4) / 2) by
        rw [← Real.rpow_natCast ‖p - τ • u‖ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring]
    have hr1 : r ^ (-s - 1) * τ = r ^ (-s - 2) := by
      dsimp [τ]; rw [← Real.rpow_neg_one r, ← Real.rpow_add hr]; congr 1; ring
    have hr2 : r ^ (-s - 4) * r * r = r ^ (-s - 1) * τ := by
      rw [hr1]
      have hsq : r * r = r ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      calc r ^ (-s - 4) * r * r = r ^ (-s - 4) * (r * r) := by ring
        _ = r ^ (-s - 4) * r ^ (2 : ℝ) := by rw [hsq]
        _ = r ^ (-s - 2) := by rw [← Real.rpow_add hr]; congr 1; ring
    set A2 : ℝ := (‖p - τ • u‖ ^ 2) ^ (-(s + 2) / 2)
    set A4 : ℝ := (‖p - τ • u‖ ^ 2) ^ (-(s + 4) / 2)
    set I_u : ℝ := inner ℝ (p - τ • u) (v u)
    change -(sCoeff s * (r ^ (-s - 2) * A2)) • v u +
        (sCoeff s * (s + 2) * (r ^ (-s - 4) * A4) * (r * I_u)) • (r • (p - τ • u)) =
      (r ^ (-s - 1) : ℝ) • ((-sCoeff s) • ((τ * A2) • v u - ((s + 2) * τ * A4 * I_u) • (p - τ • u)))
    simp only [Complex.real_smul]; push_cast
    have hc1 : ((r ^ (-s - 1) : ℝ) : ℂ) * (τ : ℂ) = ((r ^ (-s - 2) : ℝ) : ℂ) := by exact_mod_cast hr1
    have hc2 : ((r ^ (-s - 4) : ℝ) : ℂ) * (r : ℂ) * (r : ℂ) = ((r ^ (-s - 1) : ℝ) : ℂ) * (τ : ℂ) := by exact_mod_cast hr2
    linear_combination (sCoeff s : ℂ) * (A2 : ℂ) * v u * hc1 +
      (sCoeff s : ℂ) * ((s : ℂ) + 2) * (A4 : ℂ) * (I_u : ℂ) * (p - (τ : ℂ) * u) * hc2

lemma G_ext_homog {s : ℝ} {S : Finset ℂ} {c : ℂ → ℝ} {v : ℂ → ℂ}
    {p : ℂ} {τ lam : ℝ} (hlam : 0 < lam) :
    G_ext s S c v (lam • p) (lam * τ) = (lam ^ (-s - 1) : ℝ) • G_ext s S c v p τ := by
  have hsub : ∀ u : ℂ, lam • p - (lam * τ) • u = lam • (p - τ • u) := fun u => by
    rw [smul_sub, mul_smul]
  have hnsq : ∀ u : ℂ, ‖lam • p - (lam * τ) • u‖ ^ 2 = lam ^ 2 * ‖p - τ • u‖ ^ 2 := fun u => by
    rw [hsub u, norm_smul, Real.norm_of_nonneg hlam.le, mul_pow]
  have hrpow : ∀ (u : ℂ) (a : ℝ), (‖lam • p - (lam * τ) • u‖ ^ 2) ^ a =
      lam ^ (2 * a) * (‖p - τ • u‖ ^ 2) ^ a := fun u a => by
    rw [hnsq u, Real.mul_rpow (sq_nonneg _) (sq_nonneg _), ← Real.rpow_natCast lam 2,
      ← Real.rpow_mul hlam.le]
    congr 2
  unfold G_ext
  rw [smul_add, Finset.smul_sum, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [hrpow u (-(s + 2) / 2), hsub u]
    have h1 : 2 * (-(s + 2) / 2) = -s - 2 := by ring
    have h2 : lam ^ (-s - 2) * lam = lam ^ (-s - 1) := by
      conv_lhs => rhs; rw [← Real.rpow_one lam]
      rw [← Real.rpow_add hlam]; congr 1; ring
    rw [h1]
    set A2 : ℝ := (‖p - τ • u‖ ^ 2) ^ (-(s + 2) / 2)
    change (c u : ℂ) * ((sCoeff s * (lam ^ (-s - 2) * A2)) • (lam • (p - τ • u))) =
      (lam ^ (-s - 1) : ℝ) • ((c u : ℂ) * ((sCoeff s * A2) • (p - τ • u)))
    simp only [Complex.real_smul]
    push_cast
    rw [← h2]; push_cast; ring
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [hrpow u (-(s + 2) / 2), hrpow u (-(s + 4) / 2), hsub u, real_inner_smul_left]
    have h1 : 2 * (-(s + 2) / 2) = -s - 2 := by ring
    have h2 : 2 * (-(s + 4) / 2) = -s - 4 := by ring
    have h3 : lam * lam ^ (-s - 2) = lam ^ (-s - 1) := by
      conv_lhs => lhs; rw [← Real.rpow_one lam]
      rw [← Real.rpow_add hlam]; congr 1; ring
    have h4 : lam * lam ^ (-s - 4) * lam * lam = lam ^ (-s - 1) := by
      have hlam3 : lam * lam * lam = lam ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      calc lam * lam ^ (-s - 4) * lam * lam = (lam * lam * lam) * lam ^ (-s - 4) := by ring
        _ = lam ^ (3 : ℝ) * lam ^ (-s - 4) := by rw [hlam3]
        _ = lam ^ (-s - 1) := by rw [← Real.rpow_add hlam]; congr 1; ring
    rw [h1, h2]
    set A2 : ℝ := (‖p - τ • u‖ ^ 2) ^ (-(s + 2) / 2)
    set A4 : ℝ := (‖p - τ • u‖ ^ 2) ^ (-(s + 4) / 2)
    set I_u : ℝ := inner ℝ (p - τ • u) (v u)
    change (-sCoeff s) • ((lam * τ * (lam ^ (-s - 2) * A2)) • v u -
        ((s + 2) * (lam * τ) * (lam ^ (-s - 4) * A4) * (lam * I_u)) • (lam • (p - τ • u))) =
      (lam ^ (-s - 1) : ℝ) • ((-sCoeff s) • ((τ * A2) • v u - ((s + 2) * τ * A4 * I_u) • (p - τ • u)))
    simp only [Complex.real_smul]; push_cast
    have hc3 : (lam : ℂ) * ((lam ^ (-s - 2) : ℝ) : ℂ) = ((lam ^ (-s - 1) : ℝ) : ℂ) := by exact_mod_cast h3
    have hc4 : (lam : ℂ) * ((lam ^ (-s - 4) : ℝ) : ℂ) * (lam : ℂ) * (lam : ℂ) = ((lam ^ (-s - 1) : ℝ) : ℂ) := by exact_mod_cast h4
    linear_combination (-sCoeff s : ℂ) * (τ : ℂ) * (A2 : ℂ) * v u * hc3 +
      (sCoeff s : ℂ) * ((s : ℂ) + 2) * (τ : ℂ) * (A4 : ℂ) * (I_u : ℂ) * (p - (τ : ℂ) * u) * hc4

lemma G_ext_contDiffAt {s b : ℝ} (hb : 0 < b) {S : Finset ℂ} (hS : ∀ u ∈ S, ‖u‖ ≤ b)
    (c : ℂ → ℝ) (v : ℂ → ℂ) {q : ℂ × ℝ} (hq1 : 1 / 2 < ‖q.1‖) (hq2 : |q.2| < 1 / (4 * b)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℂ × ℝ => G_ext s S c v x.1 x.2) q := by
  have hdiff_pos : ∀ u ∈ S, 0 < ‖q.1 - q.2 • u‖ ^ 2 := by
    intro u hu
    have hnorm : 1 / 4 < ‖q.1 - q.2 • u‖ := by
      have h1 := norm_sub_norm_le q.1 (q.2 • u)
      have h2 : ‖q.2 • u‖ ≤ 1 / 4 := by
        rw [norm_smul, Real.norm_eq_abs]
        have h3 : |q.2| * b < 1 / 4 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * b)).mp hq2 |> fun h => by linarith
        have h4 : |q.2| * ‖u‖ ≤ |q.2| * b := mul_le_mul_of_nonneg_left (hS u hu) (abs_nonneg _)
        linarith
      linarith
    nlinarith
  have hsub_cd : ∀ u : ℂ, ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℂ × ℝ => x.1 - x.2 • u) q := fun u =>
    contDiffAt_fst.sub (contDiffAt_snd.smul contDiffAt_const)
  have hnsq_cd : ∀ u : ℂ, ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℂ × ℝ => ‖x.1 - x.2 • u‖ ^ 2) q := fun u => by
    have heq : (fun x : ℂ × ℝ => ‖x.1 - x.2 • u‖ ^ 2) =
        fun x => (Complex.reCLM (x.1 - x.2 • u)) ^ 2 + (Complex.imCLM (x.1 - x.2 • u)) ^ 2 := by
      ext x; rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    rw [heq]
    exact ((Complex.reCLM.contDiff.contDiffAt.comp q (hsub_cd u)).pow 2).add
      ((Complex.imCLM.contDiff.contDiffAt.comp q (hsub_cd u)).pow 2)
  have hrpow_cd : ∀ (u : ℂ) (_ : u ∈ S) (a : ℝ),
      ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℂ × ℝ => (‖x.1 - x.2 • u‖ ^ 2) ^ a) q := fun u hu a => by
    have hbase : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => t ^ a) (‖q.1 - q.2 • u‖ ^ 2) :=
      contDiffAt_infty.mpr fun _ => Real.contDiffAt_rpow_const (Or.inl (hdiff_pos u hu).ne')
    exact hbase.comp q (hnsq_cd u)
  have hinn_cd : ∀ u : ℂ, ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℂ × ℝ => inner ℝ (x.1 - x.2 • u) (v u)) q := fun u => by
    have heq : (fun x : ℂ × ℝ => inner ℝ (x.1 - x.2 • u) (v u)) =
        fun x => Complex.reCLM (x.1 - x.2 • u) * (v u).re + Complex.imCLM (x.1 - x.2 • u) * (v u).im := by
      ext x; simp [Complex.inner, mul_comm]; ring
    rw [heq]
    exact ((Complex.reCLM.contDiff.contDiffAt.comp q (hsub_cd u)).mul contDiffAt_const).add
      ((Complex.imCLM.contDiff.contDiffAt.comp q (hsub_cd u)).mul contDiffAt_const)
  unfold G_ext
  refine (ContDiffAt.sum fun u hu => ?_).add (ContDiffAt.sum fun u hu => ?_)
  · have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℂ × ℝ => (sCoeff s * (‖x.1 - x.2 • u‖ ^ 2) ^ (-(s + 2) / 2)) • (x.1 - x.2 • u)) q :=
      ((hrpow_cd u hu (-(s + 2) / 2)).const_smul (sCoeff s)).smul (hsub_cd u)
    exact contDiffAt_const.mul h1
  · have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℂ × ℝ => (x.2 * (‖x.1 - x.2 • u‖ ^ 2) ^ (-(s + 2) / 2)) • v u) q :=
      (contDiffAt_snd.mul (hrpow_cd u hu (-(s + 2) / 2))).smul contDiffAt_const
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℂ × ℝ =>
        ((s + 2) * x.2 * (‖x.1 - x.2 • u‖ ^ 2) ^ (-(s + 4) / 2) * inner ℝ (x.1 - x.2 • u) (v u)) • (x.1 - x.2 • u)) q :=
      ((((contDiffAt_snd.const_smul (s + 2)).mul (hrpow_cd u hu (-(s + 4) / 2))).mul (hinn_cd u)).smul (hsub_cd u))
    exact (h1.sub h2).const_smul (-sCoeff s)

lemma G_ext_analyticAt_zero {s b : ℝ} (_hb : 0 < b) {S : Finset ℂ} (_hS : ∀ u ∈ S, ‖u‖ ≤ b)
    (c : ℂ → ℝ) (v : ℂ → ℂ) {θ : ℂ} (hθ : ‖θ‖ = 1) :
    AnalyticAt ℝ (fun τ : ℝ => G_ext s S c v θ τ) 0 := by
  have hrpow_an : ∀ (u : ℂ) (a : ℝ), AnalyticAt ℝ (fun τ : ℝ => (‖θ - τ • u‖ ^ 2) ^ a) 0 := by
    intro u a
    let q : ℝ → ℝ := fun τ => -2 * (θ.re * u.re + θ.im * u.im) * τ + ‖u‖ ^ 2 * τ ^ 2
    have hq0 : q 0 = 0 := by simp [q]
    have hq_an : AnalyticAt ℝ q 0 :=
      (analyticAt_const.mul analyticAt_id).add (analyticAt_const.mul (analyticAt_id.pow 2))
    have hbase : AnalyticAt ℝ (fun x : ℝ => (1 + x) ^ a) (q 0) := by
      rw [hq0]; exact (Real.one_add_rpow_hasFPowerSeriesAt_zero (a := a)).analyticAt
    refine (hbase.comp hq_an).congr ?_
    filter_upwards [Filter.Eventually.of_forall fun _ : ℝ => trivial] with τ _
    change (1 + q τ) ^ a = (‖θ - τ • u‖ ^ 2) ^ a
    congr 1
    have h1 : ‖θ - (τ : ℂ) * u‖ ^ 2 = (θ.re - τ * u.re) ^ 2 + (θ.im - τ * u.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    have h2 : θ.re ^ 2 + θ.im ^ 2 = 1 := by
      have := congrArg (· ^ 2) hθ
      rw [Complex.sq_norm, Complex.normSq_apply] at this; simpa [sq] using this
    have h3 : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    dsimp [q]; rw [h1, h3]; linarith
  have hsub_an : ∀ u : ℂ, AnalyticAt ℝ (fun τ : ℝ => θ - τ • u) 0 := fun u =>
    analyticAt_const.sub (analyticAt_id.smul analyticAt_const)
  have hinn_an : ∀ u : ℂ, AnalyticAt ℝ (fun τ : ℝ => inner ℝ (θ - τ • u) (v u)) 0 := fun u => by
    have heq : (fun τ : ℝ => inner ℝ (θ - τ • u) (v u)) =
        fun τ => (θ.re - τ * u.re) * (v u).re + (θ.im - τ * u.im) * (v u).im := by
      ext τ; simp [Complex.inner, mul_comm]; ring
    rw [heq]
    exact ((analyticAt_const.sub (analyticAt_id.mul analyticAt_const)).mul analyticAt_const).add
      ((analyticAt_const.sub (analyticAt_id.mul analyticAt_const)).mul analyticAt_const)
  unfold G_ext
  refine (Finset.analyticAt_fun_sum S fun u _ => ?_).add (Finset.analyticAt_fun_sum S fun u _ => ?_)
  · have h1 : AnalyticAt ℝ (fun τ : ℝ => (sCoeff s * (‖θ - τ • u‖ ^ 2) ^ (-(s + 2) / 2)) • (θ - τ • u)) 0 :=
      (analyticAt_const.mul (hrpow_an u (-(s + 2) / 2))).smul (hsub_an u)
    exact analyticAt_const.mul h1
  · have h1 : AnalyticAt ℝ (fun τ : ℝ => (τ * (‖θ - τ • u‖ ^ 2) ^ (-(s + 2) / 2)) • v u) 0 :=
      (analyticAt_id.mul (hrpow_an u (-(s + 2) / 2))).smul analyticAt_const
    have h2 : AnalyticAt ℝ (fun τ : ℝ =>
        ((s + 2) * τ * (‖θ - τ • u‖ ^ 2) ^ (-(s + 4) / 2) * inner ℝ (θ - τ • u) (v u)) • (θ - τ • u)) 0 :=
      ((((analyticAt_const.mul analyticAt_id).mul (hrpow_an u (-(s + 4) / 2))).mul (hinn_an u)).smul (hsub_an u))
    have hc_an : AnalyticAt ℝ (fun _ : ℝ => (-sCoeff s : ℝ)) 0 := analyticAt_const
    exact hc_an.smul (h1.sub h2)

/-- Helper for `euclField_decay_of_vanishing_jets`: uniform Taylor bounds on `G_ext` and its
first derivatives on the compact cylinder `S¹ × [0, 1 / (8 * b)]`. -/
private lemma G_ext_jet_bounds {s b : ℝ} (hb : 0 < b) {S : Finset ℂ}
    (hS : ∀ u ∈ S, ‖u‖ ≤ b) (c : ℂ → ℝ) (v : ℂ → ℂ) (n : ℕ)
    (hjets : ∀ j < n, ∀ θ : ℂ, ‖θ‖ = 1 → iteratedDeriv j (fun τ => G_ext s S c v θ τ) 0 = 0) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ θ : ℂ, ‖θ‖ = 1 → ∀ τ ∈ Set.Icc (0 : ℝ) (1 / (8 * b)),
        let G : ℂ × ℝ → ℂ := fun q => G_ext s S c v q.1 q.2
        ‖G (θ, τ)‖ ≤ M * τ ^ n ∧
        (∀ w : ℂ, ‖fderiv ℝ G (θ, τ) (w, 0)‖ ≤ M * ‖w‖ * τ ^ n) ∧
        ‖fderiv ℝ G (θ, τ) (0, 1)‖ * τ ≤ M * τ ^ n := by
  let G : ℂ × ℝ → ℂ := fun q => G_ext s S c v q.1 q.2
  -- First extend jet vanishing from `‖θ‖ = 1` to the entire open annulus `1/2 < ‖p‖ < 2` by homogeneity!
  have hjets_ann : ∀ j < n, ∀ p : ℂ, 1 / 2 < ‖p‖ →
      iteratedDeriv j (fun τ => G (p, τ)) 0 = 0 := by
    intro j hj p hp
    have hp_pos : 0 < ‖p‖ := by linarith
    set θ : ℂ := (‖p‖⁻¹ : ℝ) • p
    have hθ : ‖θ‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le), inv_mul_cancel₀ hp_pos.ne']
    have hscale : (fun τ : ℝ => G (p, τ)) =
        fun τ => (‖p‖ ^ (-s - 1) : ℝ) • G (θ, ‖p‖⁻¹ * τ) := by
      ext τ
      have h1 := G_ext_homog (s := s) (S := S) (c := c) (v := v) (p := θ) (τ := ‖p‖⁻¹ * τ) hp_pos
      have hp1 : ‖p‖ • θ = p := by
        dsimp [θ]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hp_pos.ne']
      have hτ1 : ‖p‖ * (‖p‖⁻¹ * τ) = τ := by field_simp [hp_pos.ne']
      rw [hp1, hτ1] at h1
      exact h1
    rw [hscale, show (fun τ => (‖p‖ ^ (-s - 1) : ℝ) • G (θ, ‖p‖⁻¹ * τ)) =
        (‖p‖ ^ (-s - 1) : ℝ) • fun τ => G (θ, ‖p‖⁻¹ * τ) from rfl,
      iteratedDeriv_const_smul_field]
    have hcomp : iteratedDeriv j (fun τ : ℝ => G (θ, ‖p‖⁻¹ * τ)) 0 =
        (‖p‖⁻¹) ^ j • iteratedDeriv j (fun τ : ℝ => G (θ, τ)) 0 := by
      rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
      let sc : ℝ →L[ℝ] ℝ := (‖p‖⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℝ
      have hcd_θ : ContDiffAt ℝ (j : ℕ) (fun τ : ℝ => G (θ, τ)) (sc 0) := by
        rw [map_zero]
        have h1 := G_ext_contDiffAt (s := s) hb hS c v (q := (θ, 0)) (by linarith) (by dsimp; rw [abs_zero]; positivity)
        exact (h1.comp 0 (contDiffAt_const.prodMk contDiffAt_id)).of_le (WithTop.coe_le_coe.mpr (le_top : (j : ℕ∞) ≤ ⊤))
      have heq : (fun τ : ℝ => G (θ, ‖p‖⁻¹ * τ)) = (fun τ : ℝ => G (θ, τ)) ∘ sc := by
        ext τ; simp [sc]
      rw [heq, iteratedFDeriv_comp_clm_right_at j sc hcd_θ]
      simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero]
      have harg : (fun _ : Fin j => sc 1) = fun _ => (‖p‖⁻¹ : ℝ) • (1 : ℝ) := by ext _; simp [sc]
      rw [harg, ContinuousMultilinearMap.map_smul_univ]
      simp
    rw [hcomp, hjets j hj θ hθ, smul_zero, smul_zero]
  -- Consequently, `fderiv_p` of `iteratedDeriv j (G (·, τ)) 0` ALSO vanishes on `‖θ‖ = 1`!
  -- Define compact cylinder `K = S¹ × [0, 1 / (8 * b)]`.
  set τ₁ := 1 / (8 * b)
  have hτ₁ : 0 < τ₁ := by positivity
  let K : Set (ℂ × ℝ) := {q | ‖q.1‖ = 1 ∧ q.2 ∈ Set.Icc 0 τ₁}
  have hK_comp : IsCompact K := by
    have hbox : IsCompact (Metric.closedBall (0 : ℂ) 1 ×ˢ Set.Icc (0 : ℝ) τ₁) :=
      (isCompact_closedBall _ _).prod isCompact_Icc
    refine hbox.of_isClosed_subset ?_ ?_
    · exact (isClosed_eq continuous_fst.norm continuous_const).inter
        ((isClosed_le continuous_const continuous_snd).inter (isClosed_le continuous_snd continuous_const))
    · intro q ⟨h1, h2⟩
      exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using h1.le, h2⟩
  have hK_cd : ∀ q ∈ K, ContDiffAt ℝ (⊤ : ℕ∞) G q := fun q ⟨h1, h2⟩ =>
    G_ext_contDiffAt hb hS c v (by linarith) (by
      rw [abs_of_nonneg h2.1]
      exact lt_of_le_of_lt h2.2 (by dsimp [τ₁]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith))
  -- Uniform bounds on `‖iteratedFDeriv ℝ n G q‖`, `‖iteratedFDeriv ℝ (n + 1) G q‖`, `‖iteratedFDeriv ℝ (n + 2) G q‖` on `K`.
  have hex_bd : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ q ∈ K, ‖iteratedFDeriv ℝ k G q‖ ≤ M := by
    intro k
    have hcont : ContinuousOn (fun q => ‖iteratedFDeriv ℝ k G q‖) K := fun q hq =>
      ((hK_cd q hq).continuousAt_iteratedFDeriv (by exact_mod_cast le_top)).norm.continuousWithinAt
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hcont
    exact ⟨max M 0, le_max_right _ _, fun q hq => by
      have h1 := hM q hq; rw [Real.norm_of_nonneg (norm_nonneg _)] at h1; exact h1.trans (le_max_left _ _)⟩
  obtain ⟨M0, hM0_nn, hM0⟩ := hex_bd n
  obtain ⟨M1, hM1_nn, hM1⟩ := hex_bd (n + 1)
  obtain ⟨M2, hM2_nn, hM2⟩ := hex_bd (n + 2)
  -- Helper: `iteratedDeriv k (fun τ => F (p, τ)) τ` equals `iteratedFDeriv ℝ k F (p, τ) (fun _ => (0, 1))`.
  let eT : ℝ →L[ℝ] ℂ × ℝ := (0 : ℝ →L[ℝ] ℂ).prod (ContinuousLinearMap.id ℝ ℝ)
  have heT_norm : ‖eT‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => ?_
    change ‖((0 : ℂ), t)‖ ≤ _
    simp [Prod.norm_def]
  have hiter_tau : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (F : ℂ × ℝ → E) (p : ℂ) (τ : ℝ) (k : ℕ),
      ContDiffAt ℝ ((k : ℕ∞) : WithTop ℕ∞) F (p, τ) →
      iteratedDeriv k (fun t => F (p, t)) τ = iteratedFDeriv ℝ k F (p, τ) (fun _ => (0, 1)) := by
    intro E _ _ F p τ k hF
    rw [iteratedDeriv_eq_iteratedFDeriv]
    let gF : ℂ × ℝ → E := fun x => F ((p, 0) + x)
    have hcomp : (fun t : ℝ => F (p, t)) = gF ∘ eT := by
      ext t; change F (p, t) = F (p + 0, 0 + t); simp
    have hgF_cd : ContDiffAt ℝ (k : ℕ) gF (eT τ) := by
      have hbase : (p, (0 : ℝ)) + eT τ = (p, τ) := by change (p + 0, 0 + τ) = _; simp
      have h1 : ContDiffAt ℝ (k : ℕ) F ((p, (0 : ℝ)) + eT τ) := by
        rw [hbase]; exact hF.of_le (by rfl)
      exact h1.comp (eT τ) (contDiffAt_const.add contDiffAt_id)
    rw [hcomp, iteratedFDeriv_comp_clm_right_at k eT hgF_cd]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    dsimp [gF]
    rw [iteratedFDeriv_comp_add_left]
    have hpt : (p, (0 : ℝ)) + eT τ = (p, τ) := by change (p + 0, 0 + τ) = _; simp
    have he1 : (fun _ : Fin k => eT 1) = fun _ => ((0 : ℂ), (1 : ℝ)) := by
      ext _ <;> simp [eT]
    rw [hpt, he1]
  -- Bound 1: `‖G (θ, τ)‖ ≤ M0 * τ ^ n` on `K`.
  have hG_bd : ∀ θ : ℂ, ‖θ‖ = 1 → ∀ τ ∈ Set.Icc (0 : ℝ) τ₁, ‖G (θ, τ)‖ ≤ M0 * τ ^ n := by
    intro θ hθ τ hτ
    cases n with
    | zero =>
      have h0 := hM0 (θ, τ) ⟨hθ, hτ⟩
      simpa [iteratedFDeriv_zero_apply] using h0
    | succ m =>
      have hcd : ContDiffOn ℝ ((m : ℕ) + 1) (fun t => G (θ, t)) (Set.Icc 0 τ₁) := by
        intro t ht
        have h1 := (hK_cd (θ, t) ⟨hθ, ht⟩).of_le (by exact_mod_cast le_top : ((m : ℕ) + 1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
        have hpath : ContDiffAt ℝ ((m : ℕ) + 1) (fun s : ℝ => (θ, s)) t :=
          contDiffAt_const.prodMk contDiffAt_id
        exact (h1.comp t hpath).contDiffWithinAt
      have hrem := taylor_mean_remainder_bound (f := fun t => G (θ, t)) (a := 0) (b := τ₁) (x := τ) (n := m) (C := M0)
        (by
          have h1 := hcd; simpa using h1)
        hτ
        (fun t ht => by
          have hcd_t : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (fun s => G (θ, s)) t :=
            ((hK_cd (θ, t) ⟨hθ, ht⟩).comp t (contDiffAt_const.prodMk contDiffAt_id)).of_le
              (WithTop.coe_le_coe.mpr (le_top : ((m + 1 : ℕ) : ℕ∞) ≤ ⊤))
          rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hτ₁) hcd_t ht]
          have hit := hiter_tau G θ t (m + 1)
            ((hK_cd (θ, t) ⟨hθ, ht⟩).of_le (WithTop.coe_le_coe.mpr (le_top : ((m + 1 : ℕ) : ℕ∞) ≤ ⊤)))
          rw [hit]
          have hle := (iteratedFDeriv ℝ (m + 1) G (θ, t)).le_opNorm (fun _ => ((0 : ℂ), (1 : ℝ)))
          have hn1 : ‖((0 : ℂ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
          simp only [hn1, Finset.prod_const_one, mul_one] at hle
          exact hle.trans (hM0 (θ, t) ⟨hθ, ht⟩))
      have htay0 : taylorWithinEval (fun t => G (θ, t)) m (Set.Icc 0 τ₁) 0 τ = 0 := by
        rw [taylor_within_apply]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjm : j < m + 1 := Finset.mem_range.mp hj
        have hcd_0 : ContDiffAt ℝ ((j : ℕ) : WithTop ℕ∞) (fun s => G (θ, s)) 0 :=
          ((hK_cd (θ, 0) ⟨hθ, ⟨le_rfl, hτ₁.le⟩⟩).comp 0 (contDiffAt_const.prodMk contDiffAt_id)).of_le
            (WithTop.coe_le_coe.mpr (le_top : (j : ℕ∞) ≤ ⊤))
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hτ₁) hcd_0 ⟨le_rfl, hτ₁.le⟩]
        rw [hjets j hjm θ hθ, smul_zero]
      rw [htay0, sub_zero, sub_zero] at hrem
      have hfact : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
      have hτ_nn : 0 ≤ τ := hτ.1
      exact hrem.trans (div_le_self (by positivity) hfact)
  -- Bound 2: `‖fderiv ℝ G (θ, τ) (w, 0)‖ ≤ M1 * ‖w‖ * τ ^ n` on `K`.
  let inclP : ℂ →L[ℝ] ℂ × ℝ := (ContinuousLinearMap.id ℝ ℂ).prod (0 : ℂ →L[ℝ] ℝ)
  have hinclP_norm : ‖inclP‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
    change ‖(w, (0 : ℝ))‖ ≤ _
    simp [Prod.norm_def]
  let preInclP : ((ℂ × ℝ) →L[ℝ] ℂ) →L[ℝ] (ℂ →L[ℝ] ℂ) :=
    (ContinuousLinearMap.compL ℝ ℂ (ℂ × ℝ) ℂ).flip inclP
  let G_p : ℂ × ℝ → (ℂ →L[ℝ] ℂ) := fun q => (fderiv ℝ G q).comp inclP
  have hGp_cd : ∀ q ∈ K, ContDiffAt ℝ (⊤ : ℕ∞) G_p q := fun q hq =>
    preInclP.contDiff.contDiffAt.comp q ((hK_cd q hq).fderiv_right (m := (⊤ : ℕ∞)) (by simp))
  have hGp_jet : ∀ j < n, ∀ θ : ℂ, ‖θ‖ = 1 → iteratedDeriv j (fun τ => G_p (θ, τ)) 0 = 0 := by
    intro j hj θ hθ
    ext w₀
    have hfd_zero : fderiv ℝ (fun p : ℂ => iteratedDeriv j (fun τ => G (p, τ)) 0) θ = 0 := by
      have hev : (fun p : ℂ => iteratedDeriv j (fun τ => G (p, τ)) 0) =ᶠ[𝓝 θ] fun _ => 0 := by
        filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds (by linarith : (1 / 2 : ℝ) < ‖θ‖))] with p hp
        exact hjets_ann j hj p hp
      rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℂ)
    -- Show `iteratedDeriv j (fun τ => fderiv ℝ G (θ, τ) (w₀, 0)) 0 = fderiv (fun p => iteratedDeriv j (G (p, ·)) 0) θ w₀`.
    have hcomm : ∀ k : ℕ, ∀ p : ℂ, 1 / 2 < ‖p‖ → ∀ τ : ℝ, |τ| < 1 / (4 * b) →
        iteratedDeriv k (fun t => fderiv ℝ G (p, t) (w₀, 0)) τ =
        fderiv ℝ (fun w : ℂ => iteratedDeriv k (fun t => G (w, t)) τ) p w₀ := by
      intro k
      induction k with
      | zero =>
        intro p hp τ hτ
        simp only [iteratedDeriv_zero]
        have hcd := G_ext_contDiffAt (s := s) hb hS c v (q := (p, τ)) hp hτ
        have hpath : HasFDerivAt (fun w : ℂ => (w, τ)) inclP p := by
          have h1 : HasFDerivAt (fun w : ℂ => ((0 : ℂ), τ) + inclP w) ((0 : ℂ →L[ℝ] ℂ × ℝ) + inclP) p :=
            (hasFDerivAt_const ((0 : ℂ), τ) p).add inclP.hasFDerivAt
          rw [zero_add] at h1
          have heq : (fun w : ℂ => ((0 : ℂ), τ) + inclP w) = fun w => (w, τ) := by
            ext w <;> simp [inclP]
          rwa [heq] at h1
        have hcomp := hcd.differentiableAt (by simp) |>.hasFDerivAt.comp p hpath
        have heq_f : (G ∘ fun w : ℂ => (w, τ)) = fun w => G (w, τ) := rfl
        rw [heq_f] at hcomp
        rw [hcomp.fderiv]
        rfl
      | succ k ih =>
        intro p hp τ hτ
        rw [iteratedDeriv_succ]
        have hev_t : (fun t => iteratedDeriv k (fun s => fderiv ℝ G (p, s) (w₀, 0)) t) =ᶠ[𝓝 τ]
            fun t => fderiv ℝ (fun w : ℂ => iteratedDeriv k (fun s => G (w, s)) t) p w₀ := by
          filter_upwards [(continuous_abs.continuousAt.eventually (gt_mem_nhds hτ))] with t ht
          exact ih p hp t ht
        rw [hev_t.deriv_eq]
        let H : ℂ × ℝ → ℂ := fun x => iteratedDeriv k (fun s => G (x.1, s)) x.2
        have hH_eq : ∀ x : ℂ × ℝ, 1 / 2 < ‖x.1‖ → |x.2| < 1 / (4 * b) →
            H x = iteratedFDeriv ℝ k G x (fun _ => (0, 1)) := fun x hx1 hx2 =>
          hiter_tau G x.1 x.2 k
            ((G_ext_contDiffAt hb hS c v hx1 hx2).of_le (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤)))
        have hH_cd : ContDiffAt ℝ (2 : ℕ) H (p, τ) := by
          have hev_H : H =ᶠ[𝓝 (p, τ)] fun x => iteratedFDeriv ℝ k G x (fun _ => (0, 1)) := by
            have h1 : ∀ᶠ x : ℂ × ℝ in 𝓝 (p, τ), 1 / 2 < ‖x.1‖ :=
              (continuous_fst.norm.continuousAt).eventually (lt_mem_nhds hp)
            have h2 : ∀ᶠ x : ℂ × ℝ in 𝓝 (p, τ), |x.2| < 1 / (4 * b) :=
              (continuous_abs.comp continuous_snd).continuousAt.eventually (gt_mem_nhds hτ)
            filter_upwards [h1, h2] with x hx1 hx2
            exact hH_eq x hx1 hx2
          have hcd_it : ContDiffAt ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ k G) (p, τ) :=
            (G_ext_contDiffAt hb hS c v hp hτ).iteratedFDeriv_right (by simp)
          have heval : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => iteratedFDeriv ℝ k G x (fun _ => (0, 1))) (p, τ) :=
            (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℂ × ℝ) ℂ (fun _ => (0, 1))).contDiff.contDiffAt.comp
              (p, τ) hcd_it
          exact (heval.congr_of_eventuallyEq hev_H).of_le (WithTop.coe_le_coe.mpr (le_top : ((2 : ℕ) : ℕ∞) ≤ ⊤))
        have hsym := hH_cd.isSymmSndFDerivAt (by simp)
        have hlhs : deriv (fun t => fderiv ℝ (fun w => H (w, t)) p w₀) τ =
            fderiv ℝ (fderiv ℝ H) (p, τ) (0, 1) (w₀, 0) := by
          have hev1 : (fun t => fderiv ℝ (fun w => H (w, t)) p w₀) =ᶠ[𝓝 τ]
              fun t => fderiv ℝ H (p, t) (w₀, 0) := by
            filter_upwards [(continuous_abs.continuousAt.eventually (gt_mem_nhds hτ))] with t ht
            have hH_t : ContDiffAt ℝ (2 : ℕ) H (p, t) := by
              have hev_Ht : H =ᶠ[𝓝 (p, t)] fun x => iteratedFDeriv ℝ k G x (fun _ => (0, 1)) := by
                have h1 := (continuous_fst.norm.continuousAt (x := (p, t))).eventually (lt_mem_nhds hp)
                have h2 := (continuous_abs.comp continuous_snd).continuousAt (x := (p, t)) |>.eventually (gt_mem_nhds ht)
                filter_upwards [h1, h2] with x hx1 hx2; exact hH_eq x hx1 hx2
              have hcd_it : ContDiffAt ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ k G) (p, t) :=
                (G_ext_contDiffAt hb hS c v (q := (p, t)) hp ht).iteratedFDeriv_right (by simp)
              have heval := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℂ × ℝ) ℂ (fun _ => (0, 1))).contDiff.contDiffAt.comp (p, t) hcd_it
              exact (heval.congr_of_eventuallyEq hev_Ht).of_le (WithTop.coe_le_coe.mpr (le_top : ((2 : ℕ) : ℕ∞) ≤ ⊤))
            have hpath : HasFDerivAt (fun w : ℂ => (w, t)) inclP p := by
              have h1 : HasFDerivAt (fun w : ℂ => ((0 : ℂ), t) + inclP w) ((0 : ℂ →L[ℝ] ℂ × ℝ) + inclP) p :=
                (hasFDerivAt_const ((0 : ℂ), t) p).add inclP.hasFDerivAt
              rw [zero_add] at h1
              have heq : (fun w : ℂ => ((0 : ℂ), t) + inclP w) = fun w => (w, t) := by ext w <;> simp [inclP]
              rwa [heq] at h1
            have hcomp := (hH_t.differentiableAt (by simp)).hasFDerivAt.comp p hpath
            have heq_f : (H ∘ fun w : ℂ => (w, t)) = fun w => H (w, t) := rfl
            rw [heq_f] at hcomp
            rw [hcomp.fderiv]; simp [inclP]
          rw [hev1.deriv_eq]
          have hfd_H : DifferentiableAt ℝ (fderiv ℝ H) (p, τ) :=
            (hH_cd.fderiv_right (m := (1 : ℕ)) (by norm_cast)).differentiableAt (by simp)
          have hpath : HasDerivAt (fun t : ℝ => (p, t)) (0, 1) τ :=
            (hasDerivAt_const τ p).prodMk (hasDerivAt_id τ)
          have h1 := ((ContinuousLinearMap.apply ℝ ℂ ((w₀, (0 : ℝ)) : ℂ × ℝ)).hasFDerivAt.comp (p, τ)
            hfd_H.hasFDerivAt).comp_hasDerivAt τ hpath
          exact h1.deriv
        have hrhs : fderiv ℝ (fun w => iteratedDeriv (k + 1) (fun s => G (w, s)) τ) p w₀ =
            fderiv ℝ (fderiv ℝ H) (p, τ) (w₀, 0) (0, 1) := by
          have hev2 : (fun w => iteratedDeriv (k + 1) (fun s => G (w, s)) τ) =ᶠ[𝓝 p]
              fun w => fderiv ℝ H (w, τ) (0, 1) := by
            filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hp)] with w hw
            rw [iteratedDeriv_succ]
            have hH_w : ContDiffAt ℝ (2 : ℕ) H (w, τ) := by
              have hev_Hw : H =ᶠ[𝓝 (w, τ)] fun x => iteratedFDeriv ℝ k G x (fun _ => (0, 1)) := by
                have h1 := (continuous_fst.norm.continuousAt (x := (w, τ))).eventually (lt_mem_nhds hw)
                have h2 := (continuous_abs.comp continuous_snd).continuousAt (x := (w, τ)) |>.eventually (gt_mem_nhds hτ)
                filter_upwards [h1, h2] with x hx1 hx2; exact hH_eq x hx1 hx2
              have hcd_it : ContDiffAt ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ k G) (w, τ) :=
                (G_ext_contDiffAt hb hS c v (q := (w, τ)) hw hτ).iteratedFDeriv_right (by simp)
              have heval := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℂ × ℝ) ℂ (fun _ => (0, 1))).contDiff.contDiffAt.comp (w, τ) hcd_it
              exact (heval.congr_of_eventuallyEq hev_Hw).of_le (WithTop.coe_le_coe.mpr (le_top : ((2 : ℕ) : ℕ∞) ≤ ⊤))
            have hpath : HasDerivAt (fun t : ℝ => (w, t)) (0, 1) τ :=
              (hasDerivAt_const τ w).prodMk (hasDerivAt_id τ)
            exact ((hH_w.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt τ hpath).deriv
          rw [hev2.fderiv_eq]
          have hfd_H : DifferentiableAt ℝ (fderiv ℝ H) (p, τ) :=
            (hH_cd.fderiv_right (m := (1 : ℕ)) (by norm_cast)).differentiableAt (by simp)
          have hpath : HasFDerivAt (fun w : ℂ => (w, τ)) inclP p := by
            have h1 : HasFDerivAt (fun w : ℂ => ((0 : ℂ), τ) + inclP w) ((0 : ℂ →L[ℝ] ℂ × ℝ) + inclP) p :=
              (hasFDerivAt_const ((0 : ℂ), τ) p).add inclP.hasFDerivAt
            rw [zero_add] at h1
            have heq : (fun w : ℂ => ((0 : ℂ), τ) + inclP w) = fun w => (w, τ) := by ext w <;> simp [inclP]
            rwa [heq] at h1
          have h1 := ((ContinuousLinearMap.apply ℝ ℂ (((0 : ℂ), (1 : ℝ)) : ℂ × ℝ)).hasFDerivAt.comp (p, τ)
            hfd_H.hasFDerivAt).comp p hpath
          have h1' : HasFDerivAt (fun w => fderiv ℝ H (w, τ) (0, 1)) _ p := h1
          rw [h1'.fderiv]
          simp [inclP]
        rw [hlhs, hrhs]
        exact hsym.eq (0, 1) (w₀, 0)
    have hval : (iteratedDeriv j (fun τ => G_p (θ, τ)) 0) w₀ =
        iteratedDeriv j (fun τ => fderiv ℝ G (θ, τ) (w₀, 0)) 0 := by
      have heq : (fun τ => fderiv ℝ G (θ, τ) (w₀, 0)) =
          (ContinuousLinearMap.apply ℝ ℂ w₀) ∘ fun τ => G_p (θ, τ) := by
        ext τ; simp [G_p, inclP]
      rw [heq, iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
      have hcd_Gp : ContDiffAt ℝ (j : ℕ) (fun τ => G_p (θ, τ)) 0 :=
        ((hGp_cd (θ, 0) ⟨hθ, ⟨le_rfl, hτ₁.le⟩⟩).comp 0 (contDiffAt_const.prodMk contDiffAt_id)).of_le
          (WithTop.coe_le_coe.mpr (le_top : (j : ℕ∞) ≤ ⊤))
      have hclm := (ContinuousLinearMap.apply ℝ ℂ w₀).iteratedFDeriv_comp_left hcd_Gp
        (le_refl ((j : ℕ) : WithTop ℕ∞))
      have happ := congrArg (fun M => M (fun _ : Fin j => (1 : ℝ))) hclm
      simpa using happ.symm
    rw [hval, hcomm j θ (by linarith) 0 (by simp; positivity), hfd_zero]
  have hGp_bd : ∀ θ : ℂ, ‖θ‖ = 1 → ∀ τ ∈ Set.Icc (0 : ℝ) τ₁, ‖G_p (θ, τ)‖ ≤ M1 * τ ^ n := by
    intro θ hθ τ hτ
    cases n with
    | zero =>
      have hfd : ‖fderiv ℝ G (θ, τ)‖ ≤ M1 := by
        rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
        exact hM1 (θ, τ) ⟨hθ, hτ⟩
      calc ‖G_p (θ, τ)‖ ≤ ‖fderiv ℝ G (θ, τ)‖ * ‖inclP‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ M1 * 1 := mul_le_mul hfd hinclP_norm (norm_nonneg _) hM1_nn
        _ = M1 * τ ^ 0 := by simp
    | succ m =>
      have hcd : ContDiffOn ℝ ((m : ℕ) + 1) (fun t => G_p (θ, t)) (Set.Icc 0 τ₁) := by
        intro t ht
        exact (((hGp_cd (θ, t) ⟨hθ, ht⟩).comp t (contDiffAt_const.prodMk contDiffAt_id)).of_le
          (WithTop.coe_le_coe.mpr (le_top : (((m : ℕ) + 1 : ℕ) : ℕ∞) ≤ ⊤))).contDiffWithinAt
      have hrem := taylor_mean_remainder_bound (f := fun t => G_p (θ, t)) (a := 0) (b := τ₁) (x := τ) (n := m) (C := M1)
        (by simpa using hcd)
        hτ
        (fun t ht => by
          have hcd_t : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (fun s => G_p (θ, s)) t :=
            ((hGp_cd (θ, t) ⟨hθ, ht⟩).comp t (contDiffAt_const.prodMk contDiffAt_id)).of_le
              (WithTop.coe_le_coe.mpr (le_top : ((m + 1 : ℕ) : ℕ∞) ≤ ⊤))
          rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hτ₁) hcd_t ht]
          have hit := hiter_tau G_p θ t (m + 1)
            ((hGp_cd (θ, t) ⟨hθ, ht⟩).of_le (WithTop.coe_le_coe.mpr (le_top : ((m + 1 : ℕ) : ℕ∞) ≤ ⊤)))
          rw [hit]
          have hGp_it : iteratedFDeriv ℝ (m + 1) G_p (θ, t) =
              preInclP.compContinuousMultilinearMap
                (iteratedFDeriv ℝ (m + 1) (fderiv ℝ G) (θ, t)) :=
            preInclP.iteratedFDeriv_comp_left
              (((hK_cd (θ, t) ⟨hθ, ht⟩).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).of_le
                (WithTop.coe_le_coe.mpr (le_top : ((m + 1 : ℕ) : ℕ∞) ≤ ⊤)))
              (le_refl ((m + 1 : ℕ) : WithTop ℕ∞))
          rw [hGp_it]
          change ‖preInclP ((iteratedFDeriv ℝ (m + 1) (fderiv ℝ G) (θ, t)) (fun _ => (0, 1)))‖ ≤ M1
          have hpre_le : ‖preInclP (iteratedFDeriv ℝ (m + 1) (fderiv ℝ G) (θ, t) (fun _ => (0, 1)))‖ ≤
              ‖iteratedFDeriv ℝ (m + 1) (fderiv ℝ G) (θ, t) (fun _ => (0, 1))‖ := by
            change ‖(_ : (ℂ × ℝ) →L[ℝ] ℂ).comp inclP‖ ≤ _
            exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
              calc _ * ‖inclP‖ ≤ _ * 1 := mul_le_mul_of_nonneg_left hinclP_norm (norm_nonneg _)
                _ = _ := mul_one _)
          refine hpre_le.trans ?_
          have hle := (iteratedFDeriv ℝ (m + 1) (fderiv ℝ G) (θ, t)).le_opNorm (fun _ => ((0 : ℂ), (1 : ℝ)))
          have hn1 : ‖((0 : ℂ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
          simp only [hn1, Finset.prod_const_one, mul_one] at hle
          have heq_n : ‖iteratedFDeriv ℝ (m + 1) (fderiv ℝ G) (θ, t)‖ =
              ‖iteratedFDeriv ℝ (m + 2) G (θ, t)‖ := by
            rw [norm_iteratedFDeriv_fderiv]
          rw [heq_n] at hle
          exact hle.trans (hM1 (θ, t) ⟨hθ, ht⟩))
      have htay0 : taylorWithinEval (fun t => G_p (θ, t)) m (Set.Icc 0 τ₁) 0 τ = 0 := by
        rw [taylor_within_apply]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjm : j < m + 1 := Finset.mem_range.mp hj
        have hcd_0 : ContDiffAt ℝ ((j : ℕ) : WithTop ℕ∞) (fun s => G_p (θ, s)) 0 :=
          ((hGp_cd (θ, 0) ⟨hθ, ⟨le_rfl, hτ₁.le⟩⟩).comp 0 (contDiffAt_const.prodMk contDiffAt_id)).of_le
            (WithTop.coe_le_coe.mpr (le_top : (j : ℕ∞) ≤ ⊤))
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hτ₁) hcd_0 ⟨le_rfl, hτ₁.le⟩]
        rw [hGp_jet j hjm θ hθ, smul_zero]
      rw [htay0, sub_zero, sub_zero] at hrem
      have hfact : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
      have hτ_nn : 0 ≤ τ := hτ.1
      exact hrem.trans (div_le_self (by positivity) hfact)
  -- Bound 3: `‖fderiv ℝ G (θ, τ) (0, 1)‖ * τ ≤ (M0 + M1 + M2) * (1 + τ₁) * τ ^ n` on `K`.
  have hGt_bd : ∀ θ : ℂ, ‖θ‖ = 1 → ∀ τ ∈ Set.Icc (0 : ℝ) τ₁,
      ‖fderiv ℝ G (θ, τ) (0, 1)‖ * τ ≤ (M0 + M1 + M2) * (1 + τ₁) * τ ^ n := by
    intro θ hθ τ hτ
    have hderiv_eq : fderiv ℝ G (θ, τ) (0, 1) = deriv (fun t => G (θ, t)) τ := by
      have hpath : HasDerivAt (fun t : ℝ => (θ, t)) (0, 1) τ := (hasDerivAt_const τ θ).prodMk (hasDerivAt_id τ)
      exact ((hK_cd (θ, τ) ⟨hθ, hτ⟩).differentiableAt (by simp) |>.hasFDerivAt.comp_hasDerivAt τ hpath).deriv.symm
    cases n with
    | zero =>
      have hle : ‖fderiv ℝ G (θ, τ) (0, 1)‖ ≤ M1 := by
        calc ‖fderiv ℝ G (θ, τ) (0, 1)‖
            ≤ ‖fderiv ℝ G (θ, τ)‖ * ‖((0 : ℂ), (1 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖iteratedFDeriv ℝ 1 G (θ, τ)‖ * 1 := by
              rw [norm_iteratedFDeriv_one]; simp [Prod.norm_def]
          _ ≤ M1 := by linarith [hM1 (θ, τ) ⟨hθ, hτ⟩]
      simp only [pow_zero, mul_one]
      have hτ_le : τ ≤ 1 + τ₁ := by linarith [hτ.2]
      calc ‖fderiv ℝ G (θ, τ) (0, 1)‖ * τ
          ≤ M1 * (1 + τ₁) := mul_le_mul hle hτ_le hτ.1 hM1_nn
        _ ≤ (M0 + M1 + M2) * (1 + τ₁) := by
            exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    | succ m =>
      cases m with
      | zero =>
        have hle : ‖fderiv ℝ G (θ, τ) (0, 1)‖ ≤ M0 := by
          calc ‖fderiv ℝ G (θ, τ) (0, 1)‖
              ≤ ‖fderiv ℝ G (θ, τ)‖ * ‖((0 : ℂ), (1 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
            _ = ‖iteratedFDeriv ℝ 1 G (θ, τ)‖ * 1 := by
                rw [norm_iteratedFDeriv_one]; simp [Prod.norm_def]
            _ ≤ M0 := by linarith [hM0 (θ, τ) ⟨hθ, hτ⟩]
        rw [zero_add, pow_one]
        have h1 : M0 ≤ (M0 + M1 + M2) * (1 + τ₁) := by nlinarith
        exact mul_le_mul_of_nonneg_right (hle.trans h1) hτ.1
      | succ k =>
        rw [hderiv_eq]
        have hG_deriv_cd : ∀ t ∈ Set.Icc (0 : ℝ) τ₁, ContDiffAt ℝ (⊤ : ℕ∞) (deriv fun s => G (θ, s)) t := by
          intro t ht
          have heq : (deriv fun s : ℝ => G (θ, s)) =
              (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)) ∘ fderiv ℝ (fun s => G (θ, s)) := by
            ext s
            change deriv (fun r => G (θ, r)) s = fderiv ℝ (fun r => G (θ, r)) s 1
            by_cases hd : DifferentiableAt ℝ (fun r => G (θ, r)) s
            · exact hd.hasFDerivAt.hasDerivAt.deriv
            · rw [deriv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hd]; rfl
          rw [heq]
          exact (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).contDiff.contDiffAt.comp t
            (((hK_cd (θ, t) ⟨hθ, ht⟩).comp t (contDiffAt_const.prodMk contDiffAt_id)).fderiv_right
              (m := (⊤ : ℕ∞)) (by simp))
        have hcd : ContDiffOn ℝ ((k : ℕ) + 1) (deriv fun t => G (θ, t)) (Set.Icc 0 τ₁) := fun t ht =>
          ((hG_deriv_cd t ht).of_le (WithTop.coe_le_coe.mpr (le_top : (((k : ℕ) + 1 : ℕ) : ℕ∞) ≤ ⊤))).contDiffWithinAt
        have hrem := taylor_mean_remainder_bound (f := deriv fun t => G (θ, t)) (a := 0) (b := τ₁) (x := τ) (n := k) (C := M0)
          (by simpa using hcd)
          hτ
          (fun t ht => by
            have hcd_t : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (deriv fun s => G (θ, s)) t :=
              (hG_deriv_cd t ht).of_le (WithTop.coe_le_coe.mpr (le_top : ((k + 1 : ℕ) : ℕ∞) ≤ ⊤))
            rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hτ₁) hcd_t ht]
            rw [← iteratedDeriv_succ']
            have hit := hiter_tau G θ t (k + 1 + 1)
              ((hK_cd (θ, t) ⟨hθ, ht⟩).of_le (WithTop.coe_le_coe.mpr (le_top : ((k + 1 + 1 : ℕ) : ℕ∞) ≤ ⊤)))
            rw [hit]
            have hle := (iteratedFDeriv ℝ (k + 1 + 1) G (θ, t)).le_opNorm (fun _ => ((0 : ℂ), (1 : ℝ)))
            have hn1 : ‖((0 : ℂ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
            simp only [hn1, Finset.prod_const_one, mul_one] at hle
            exact hle.trans (hM0 (θ, t) ⟨hθ, ht⟩))
        have htay0 : taylorWithinEval (deriv fun t => G (θ, t)) k (Set.Icc 0 τ₁) 0 τ = 0 := by
          rw [taylor_within_apply]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hjk : j < k + 1 := Finset.mem_range.mp hj
          have hcd_0 : ContDiffAt ℝ ((j : ℕ) : WithTop ℕ∞) (deriv fun s => G (θ, s)) 0 :=
            (hG_deriv_cd 0 ⟨le_rfl, hτ₁.le⟩).of_le (WithTop.coe_le_coe.mpr (le_top : (j : ℕ∞) ≤ ⊤))
          rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hτ₁) hcd_0 ⟨le_rfl, hτ₁.le⟩]
          rw [← iteratedDeriv_succ', hjets (j + 1) (by omega) θ hθ, smul_zero]
        rw [htay0, sub_zero, sub_zero] at hrem
        have hfact : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
        have hτ_nn : 0 ≤ τ := hτ.1
        have hle := hrem.trans (div_le_self (by positivity) hfact)
        have h1 : M0 ≤ (M0 + M1 + M2) * (1 + τ₁) := by nlinarith
        calc ‖deriv (fun t => G (θ, t)) τ‖ * τ
            ≤ (M0 * τ ^ (k + 1)) * τ := mul_le_mul_of_nonneg_right hle hτ.1
          _ = M0 * τ ^ (k + 2) := by ring
          _ ≤ (M0 + M1 + M2) * (1 + τ₁) * τ ^ (k + 2) :=
              mul_le_mul_of_nonneg_right h1 (pow_nonneg hτ.1 _)
  refine ⟨(M0 + M1 + M2) * (1 + τ₁), by positivity, fun θ hθ τ hτ => ?_⟩
  have h1 : M0 ≤ (M0 + M1 + M2) * (1 + τ₁) := by nlinarith
  have h2 : M1 ≤ (M0 + M1 + M2) * (1 + τ₁) := by nlinarith
  refine ⟨(hG_bd θ hθ τ hτ).trans (mul_le_mul_of_nonneg_right h1 (pow_nonneg hτ.1 _)),
    fun w => ?_, hGt_bd θ hθ τ hτ⟩
  have hw : fderiv ℝ G (θ, τ) (w, 0) = G_p (θ, τ) w := rfl
  rw [hw]
  calc ‖G_p (θ, τ) w‖ ≤ ‖G_p (θ, τ)‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (M1 * τ ^ n) * ‖w‖ := mul_le_mul_of_nonneg_right (hGp_bd θ hθ τ hτ) (norm_nonneg w)
    _ = M1 * ‖w‖ * τ ^ n := by ring
    _ ≤ (M0 + M1 + M2) * (1 + τ₁) * ‖w‖ * τ ^ n := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (norm_nonneg w)) (pow_nonneg hτ.1 _)

/-- Abstract chain/product rule bound for `w ↦ ‖w‖ ^ (-s - 1) • G (‖w‖⁻¹ • w, ‖w‖⁻¹)`
(keeps `G` abstract to avoid unfolding `G_ext`). -/
private lemma norm_fderiv_radial_scale_le (G : ℂ × ℝ → ℂ) {s M : ℝ} (hM_nn : 0 ≤ M)
    (n : ℕ) {z : ℂ} (hz_pos : 0 < ‖z‖)
    (hG_cd : ContDiffAt ℝ (⊤ : ℕ∞) G ((‖z‖⁻¹ : ℝ) • z, ‖z‖⁻¹))
    (hG_bd : ‖G ((‖z‖⁻¹ : ℝ) • z, ‖z‖⁻¹)‖ ≤ M * (‖z‖⁻¹) ^ n)
    (hGp_bd : ∀ w : ℂ, ‖fderiv ℝ G ((‖z‖⁻¹ : ℝ) • z, ‖z‖⁻¹) (w, 0)‖ ≤ M * ‖w‖ * (‖z‖⁻¹) ^ n)
    (hGt_bd : ‖fderiv ℝ G ((‖z‖⁻¹ : ℝ) • z, ‖z‖⁻¹) (0, 1)‖ * ‖z‖⁻¹ ≤ M * (‖z‖⁻¹) ^ n) :
    ‖fderiv ℝ (fun w : ℂ => (‖w‖ ^ (-s - 1) : ℝ) • G ((‖w‖⁻¹ : ℝ) • w, ‖w‖⁻¹)) z‖ ≤
      ((|-s - 1| + 3) * M + 1) * ‖z‖ ^ (-s - 2 - (n : ℝ)) := by
  set r := ‖z‖
  set θ : ℂ := (r⁻¹ : ℝ) • z
  set τ : ℝ := r⁻¹
  have hτ_nn : 0 ≤ τ := inv_nonneg.mpr hz_pos.le
  have hτ_pow2 : r ^ (-s - 2) * τ ^ n = r ^ (-s - 2 - (n : ℝ)) := by
    dsimp [τ]
    rw [inv_pow, ← Real.rpow_natCast r n, ← Real.rpow_neg hz_pos.le, ← Real.rpow_add hz_pos]
    congr 1
  have hnorm_fd : HasFDerivAt (fun w : ℂ => ‖w‖) ((r⁻¹ : ℝ) • innerSL ℝ z) z := by
    have h1 : HasFDerivAt (fun w : ℂ => ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z := by
      have hre := (hasDerivAt_pow 2 z.re).comp_hasFDerivAt z Complex.reCLM.hasFDerivAt
      have him := (hasDerivAt_pow 2 z.im).comp_hasFDerivAt z Complex.imCLM.hasFDerivAt
      have hsum : HasFDerivAt (fun w : ℂ => w.re ^ 2 + w.im ^ 2)
          ((2 * z.re ^ (2 - 1)) • Complex.reCLM + (2 * z.im ^ (2 - 1)) • Complex.imCLM) z :=
        hre.add him
      have hfn : (fun w : ℂ => w.re ^ 2 + w.im ^ 2) = fun w => ‖w‖ ^ 2 := by
        ext w; rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [hfn] at hsum
      convert hsum using 1
      ext u
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
        Complex.reCLM_apply, Complex.imCLM_apply, innerSL_apply_apply, Complex.inner,
        Complex.mul_re, Complex.conj_re, Complex.conj_im, smul_eq_mul]
      ring
    have h2 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (r ^ 2))) (r ^ 2) :=
      Real.hasDerivAt_sqrt (sq_pos_of_pos hz_pos).ne'
    have hcomp := h2.comp_hasFDerivAt z h1
    have heq : (Real.sqrt ∘ fun w : ℂ => ‖w‖ ^ 2) = fun w => ‖w‖ := by
      ext w; simp [Real.sqrt_sq (norm_nonneg w)]
    rw [heq, Real.sqrt_sq hz_pos.le] at hcomp
    convert hcomp using 1
    ext u
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    field_simp [hz_pos.ne']
  have hnr_norm : ‖(r⁻¹ : ℝ) • innerSL ℝ z‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le), innerSL_apply_norm]
    exact (inv_mul_cancel₀ hz_pos.ne').le
  have hrpow_fd : HasFDerivAt (fun w : ℂ => ‖w‖ ^ (-s - 1))
      (((-s - 1) * r ^ (-s - 2)) • ((r⁻¹ : ℝ) • innerSL ℝ z)) z := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ (-s - 1)) ((-s - 1) * r ^ (-s - 1 - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hz_pos.ne')
    have h2 := h1.comp_hasFDerivAt z hnorm_fd
    have hsub : -s - 1 - 1 = -s - 2 := by ring
    rw [hsub] at h2
    exact h2
  have hinv_fd : HasFDerivAt (fun w : ℂ => ‖w‖⁻¹)
      ((-(r ^ 2)⁻¹) • ((r⁻¹ : ℝ) • innerSL ℝ z)) z := by
    have h1 : HasDerivAt (fun t : ℝ => t⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hz_pos.ne'
    exact h1.comp_hasFDerivAt z hnorm_fd
  have hunit_fd : HasFDerivAt (fun w : ℂ => (‖w‖⁻¹ : ℝ) • w)
      ((r⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ +
        ((-(r ^ 2)⁻¹) • ((r⁻¹ : ℝ) • innerSL ℝ z)).smulRight z) z :=
    hinv_fd.smul (hasFDerivAt_id z)
  have hG_fd0 := (hG_cd.differentiableAt (by simp)).hasFDerivAt.comp z (hunit_fd.prodMk hinv_fd)
  have hG_fd : HasFDerivAt (fun w : ℂ => G ((‖w‖⁻¹ : ℝ) • w, ‖w‖⁻¹)) _ z := hG_fd0
  have htot : HasFDerivAt (fun w : ℂ => (‖w‖ ^ (-s - 1) : ℝ) • G ((‖w‖⁻¹ : ℝ) • w, ‖w‖⁻¹)) _ z :=
    hrpow_fd.smul hG_fd
  rw [htot.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply]
  set du_p : ℂ := (r⁻¹ : ℝ) • u + (-(r ^ 2)⁻¹ * ((r⁻¹ : ℝ) • innerSL ℝ z) u) • z
  set du_τ : ℝ := -(r ^ 2)⁻¹ * ((r⁻¹ : ℝ) • innerSL ℝ z) u
  have hsplit_G : fderiv ℝ G (θ, τ) (du_p, du_τ) =
      fderiv ℝ G (θ, τ) (du_p, 0) + du_τ • fderiv ℝ G (θ, τ) (0, 1) := by
    have hpair : (du_p, du_τ) = (du_p, (0 : ℝ)) + du_τ • ((0 : ℂ), (1 : ℝ)) := by
      ext <;> simp
    rw [hpair, map_add, map_smul]
  have h1_bd : |((r⁻¹ : ℝ) • innerSL ℝ z) u| ≤ ‖u‖ := by
    have h := (ContinuousLinearMap.le_opNorm ((r⁻¹ : ℝ) • innerSL ℝ z) u).trans
      (mul_le_mul_of_nonneg_right hnr_norm (norm_nonneg u))
    simpa [Real.norm_eq_abs] using h
  have hdup_bd : ‖du_p‖ ≤ 2 * r⁻¹ * ‖u‖ := by
    calc ‖du_p‖
        ≤ ‖(r⁻¹ : ℝ) • u‖ + ‖(-(r ^ 2)⁻¹ * ((r⁻¹ : ℝ) • innerSL ℝ z) u) • z‖ := norm_add_le _ _
      _ = r⁻¹ * ‖u‖ + (r ^ 2)⁻¹ * |((r⁻¹ : ℝ) • innerSL ℝ z) u| * r := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le),
            Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg r))]
      _ ≤ r⁻¹ * ‖u‖ + (r ^ 2)⁻¹ * ‖u‖ * r := by
          have := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1_bd (inv_nonneg.mpr (sq_nonneg r))) hz_pos.le
          linarith
      _ = 2 * r⁻¹ * ‖u‖ := by field_simp [hz_pos.ne']; ring
  have hdut_bd : |du_τ| ≤ (r ^ 2)⁻¹ * ‖u‖ := by
    dsimp [du_τ]
    rw [abs_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg r))]
    exact mul_le_mul_of_nonneg_left h1_bd (inv_nonneg.mpr (sq_nonneg r))
  have hrr : r ^ (-s - 1) * r⁻¹ = r ^ (-s - 2) := by
    rw [← Real.rpow_neg_one r, ← Real.rpow_add hz_pos]; congr 1; ring
  have htermA : ‖(((-s - 1) * r ^ (-s - 2)) * ((r⁻¹ : ℝ) • innerSL ℝ z) u) • G (θ, τ)‖ ≤
      |-s - 1| * M * r ^ (-s - 2 - (n : ℝ)) * ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hz_pos.le _)]
    have hA1 : |-s - 1| * r ^ (-s - 2) * |((r⁻¹ : ℝ) • innerSL ℝ z) u| ≤
        |-s - 1| * r ^ (-s - 2) * ‖u‖ :=
      mul_le_mul_of_nonneg_left h1_bd (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hz_pos.le _))
    calc |-s - 1| * r ^ (-s - 2) * |((r⁻¹ : ℝ) • innerSL ℝ z) u| * ‖G (θ, τ)‖
        ≤ (|-s - 1| * r ^ (-s - 2) * ‖u‖) * (M * τ ^ n) :=
          mul_le_mul hA1 hG_bd (norm_nonneg _) (by positivity)
      _ = |-s - 1| * M * (r ^ (-s - 2) * τ ^ n) * ‖u‖ := by ring
      _ = |-s - 1| * M * r ^ (-s - 2 - (n : ℝ)) * ‖u‖ := by rw [hτ_pow2]
  have htermB : ‖(r ^ (-s - 1) : ℝ) • fderiv ℝ G (θ, τ) (du_p, 0)‖ ≤
      2 * M * r ^ (-s - 2 - (n : ℝ)) * ‖u‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hz_pos.le _)]
    have hB1 : ‖fderiv ℝ G (θ, τ) (du_p, 0)‖ ≤ M * (2 * r⁻¹ * ‖u‖) * τ ^ n :=
      (hGp_bd du_p).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdup_bd hM_nn) (pow_nonneg hτ_nn _))
    calc r ^ (-s - 1) * ‖fderiv ℝ G (θ, τ) (du_p, 0)‖
        ≤ r ^ (-s - 1) * (M * (2 * r⁻¹ * ‖u‖) * τ ^ n) :=
          mul_le_mul_of_nonneg_left hB1 (Real.rpow_nonneg hz_pos.le _)
      _ = 2 * M * ((r ^ (-s - 1) * r⁻¹) * τ ^ n) * ‖u‖ := by ring
      _ = 2 * M * r ^ (-s - 2 - (n : ℝ)) * ‖u‖ := by rw [hrr, hτ_pow2]
  have htermC : ‖(r ^ (-s - 1) : ℝ) • (du_τ • fderiv ℝ G (θ, τ) (0, 1))‖ ≤
      M * r ^ (-s - 2 - (n : ℝ)) * ‖u‖ := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hz_pos.le _), Real.norm_eq_abs]
    have hr2 : (r ^ 2)⁻¹ = r⁻¹ * τ := by dsimp [τ]; field_simp [hz_pos.ne']
    calc r ^ (-s - 1) * (|du_τ| * ‖fderiv ℝ G (θ, τ) (0, 1)‖)
        ≤ r ^ (-s - 1) * (((r ^ 2)⁻¹ * ‖u‖) * ‖fderiv ℝ G (θ, τ) (0, 1)‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdut_bd (norm_nonneg _))
            (Real.rpow_nonneg hz_pos.le _)
      _ = (r ^ (-s - 1) * r⁻¹) * (‖fderiv ℝ G (θ, τ) (0, 1)‖ * τ) * ‖u‖ := by rw [hr2]; ring
      _ ≤ (r ^ (-s - 1) * r⁻¹) * (M * τ ^ n) * ‖u‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hGt_bd (mul_nonneg (Real.rpow_nonneg hz_pos.le _) (inv_nonneg.mpr hz_pos.le)))
            (norm_nonneg u)
      _ = M * ((r ^ (-s - 1) * r⁻¹) * τ ^ n) * ‖u‖ := by ring
      _ = M * r ^ (-s - 2 - (n : ℝ)) * ‖u‖ := by rw [hrr, hτ_pow2]
  have htri : ‖(r ^ (-s - 1) : ℝ) • fderiv ℝ G (θ, τ) (du_p, du_τ) +
        (((-s - 1) * r ^ (-s - 2)) * ((r⁻¹ : ℝ) • innerSL ℝ z) u) • G (θ, τ)‖ ≤
      ‖(r ^ (-s - 1) : ℝ) • fderiv ℝ G (θ, τ) (du_p, 0)‖ +
      ‖(r ^ (-s - 1) : ℝ) • (du_τ • fderiv ℝ G (θ, τ) (0, 1))‖ +
      ‖(((-s - 1) * r ^ (-s - 2)) * ((r⁻¹ : ℝ) • innerSL ℝ z) u) • G (θ, τ)‖ := by
    rw [hsplit_G, smul_add]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hsum_le : ‖(r ^ (-s - 1) : ℝ) • fderiv ℝ G (θ, τ) (du_p, du_τ) +
        (((-s - 1) * r ^ (-s - 2)) * ((r⁻¹ : ℝ) • innerSL ℝ z) u) • G (θ, τ)‖ ≤
      ((|-s - 1| + 3) * M + 1) * r ^ (-s - 2 - (n : ℝ)) * ‖u‖ := by
    have hrp : 0 ≤ r ^ (-s - 2 - (n : ℝ)) * ‖u‖ := by positivity
    calc _ ≤ 2 * M * r ^ (-s - 2 - (n : ℝ)) * ‖u‖ + M * r ^ (-s - 2 - (n : ℝ)) * ‖u‖ +
              |-s - 1| * M * r ^ (-s - 2 - (n : ℝ)) * ‖u‖ :=
            htri.trans (add_le_add (add_le_add htermB htermC) htermA)
      _ = ((|-s - 1| + 3) * M) * (r ^ (-s - 2 - (n : ℝ)) * ‖u‖) := by ring
      _ ≤ ((|-s - 1| + 3) * M + 1) * (r ^ (-s - 2 - (n : ℝ)) * ‖u‖) :=
            mul_le_mul_of_nonneg_right (by linarith) hrp
      _ = ((|-s - 1| + 3) * M + 1) * r ^ (-s - 2 - (n : ℝ)) * ‖u‖ := by ring
  simpa only [r, θ, τ, du_p, du_τ, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] using hsum_le

/-- Key derivative decay lemma: if `iteratedDeriv j (G_ext θ) 0 = 0` for all `j < n` and all `‖θ‖ = 1`,
then `‖euclField z‖ ≤ C * ‖z‖ ^ (-s - 1 - n)` and `‖fderiv ℝ euclField z‖ ≤ C * ‖z‖ ^ (-s - 2 - n)`
for all `‖z‖ ≥ 8 * b`. -/
lemma euclField_decay_of_vanishing_jets {s b : ℝ} (hb : 0 < b) {S : Finset ℂ}
    (hS : ∀ u ∈ S, ‖u‖ ≤ b) (c : ℂ → ℝ) (v : ℂ → ℂ) (n : ℕ)
    (hjets : ∀ j < n, ∀ θ : ℂ, ‖θ‖ = 1 → iteratedDeriv j (fun τ => G_ext s S c v θ τ) 0 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 8 * b ≤ ‖z‖ →
      ‖euclField s S c v z‖ ≤ C * ‖z‖ ^ (-s - 1 - (n : ℝ)) ∧
      ‖fderiv ℝ (euclField s S c v) z‖ ≤ C * ‖z‖ ^ (-s - 2 - (n : ℝ)) := by
  obtain ⟨M, hM_nn, hM_bd⟩ := G_ext_jet_bounds hb hS c v n hjets
  let G : ℂ × ℝ → ℂ := fun q => G_ext s S c v q.1 q.2
  set C_final := (|-s - 1| + 3) * M + 1
  refine ⟨C_final, by positivity, fun z hz => ?_⟩
  have hz_pos : 0 < ‖z‖ := by linarith
  have hnotin : ∀ u ∈ S, z ≠ u := fun u hu h => by subst h; linarith [hS z hu]
  set r := ‖z‖
  set θ : ℂ := (r⁻¹ : ℝ) • z
  set τ : ℝ := r⁻¹
  have hθ : ‖θ‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le), inv_mul_cancel₀ hz_pos.ne']
  have hτ_mem : τ ∈ Set.Icc (0 : ℝ) (1 / (8 * b)) := by
    refine ⟨inv_nonneg.mpr hz_pos.le, ?_⟩
    dsimp [τ]; rw [one_div]; exact inv_anti₀ (by positivity) hz
  have hτ_pow : r ^ (-s - 1) * τ ^ n = r ^ (-s - 1 - (n : ℝ)) := by
    dsimp [τ]
    rw [inv_pow, ← Real.rpow_natCast r n, ← Real.rpow_neg hz_pos.le, ← Real.rpow_add hz_pos]
    congr 1
  obtain ⟨hG_bd, hGp_bd, hGt_bd⟩ := hM_bd θ hθ τ hτ_mem
  have hM_le_C : M ≤ C_final := by
    dsimp [C_final]; nlinarith [abs_nonneg (-s - 1)]
  constructor
  · rw [euclField_eq_G_ext hz_pos hnotin, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hz_pos.le _)]
    calc r ^ (-s - 1) * ‖G (θ, τ)‖
        ≤ r ^ (-s - 1) * (M * τ ^ n) := mul_le_mul_of_nonneg_left hG_bd (Real.rpow_nonneg hz_pos.le _)
      _ = M * (r ^ (-s - 1) * τ ^ n) := by ring
      _ = M * r ^ (-s - 1 - (n : ℝ)) := by rw [hτ_pow]
      _ ≤ C_final * r ^ (-s - 1 - (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hM_le_C (Real.rpow_nonneg hz_pos.le _)
  · have hev : euclField s S c v =ᶠ[𝓝 z]
        fun w => (‖w‖ ^ (-s - 1) : ℝ) • G ((‖w‖⁻¹ : ℝ) • w, ‖w‖⁻¹) := by
      have hopen : ∀ᶠ w in 𝓝 z, 4 * b < ‖w‖ :=
        continuous_norm.continuousAt.eventually (lt_mem_nhds (by linarith))
      filter_upwards [hopen] with w hw
      exact euclField_eq_G_ext (by linarith) fun u hu h => by subst h; linarith [hS w hu]
    rw [hev.fderiv_eq]
    have hG_cd : ContDiffAt ℝ (⊤ : ℕ∞) G (θ, τ) :=
      G_ext_contDiffAt hb hS c v (by linarith) (by
        rw [abs_of_nonneg hτ_mem.1]
        exact lt_of_le_of_lt hτ_mem.2 (by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith))
    exact norm_fderiv_radial_scale_le G hM_nn n hz_pos hG_cd hG_bd hGp_bd hGt_bd

/-! ### 5. Local Singularity Rigidity at `u ∈ S` -/

lemma coeff_dipole_eq_zero_of_euclField_zero {s : ℝ} (hs : -2 < s) {S : Finset ℂ}
    {c : ℂ → ℝ} {v : ℂ → ℂ} (hzero : ∀ z : ℂ, z ∉ S → euclField s S c v z = 0) :
    ∀ u ∈ S, c u = 0 ∧ v u = 0 := by
  intro u hu
  let R_u : ℂ → ℂ := fun z =>
    (∑ w ∈ S.erase u, (c w : ℂ) * euclGrad s w z) + ∑ w ∈ S.erase u, euclDipole s w (v w) z
  have hsplit : ∀ z : ℂ, euclField s S c v z =
      (c u : ℂ) * euclGrad s u z + euclDipole s u (v u) z + R_u z := by
    intro z; unfold euclField R_u
    rw [← Finset.add_sum_erase _ _ hu, ← Finset.add_sum_erase _ _ hu]; ring
  have hRu_an : AnalyticAt ℝ R_u u :=
    euclField_analyticOnNhd s (S.erase u) c v u (by simp)
  have hRu_cont : ContinuousAt R_u u := hRu_an.continuousAt
  have hRu_diff : DifferentiableAt ℝ R_u u := hRu_an.differentiableAt
  -- Pick `δ > 0` so `ball u δ \ {u} ⊆ Sᶜ`.
  have hopen_S : IsOpen ((S.erase u : Set ℂ)ᶜ) := (S.erase u).finite_toSet.isClosed.isOpen_compl
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen_S u (by simp)
  have hnotin : ∀ z : ℂ, z ≠ u → ‖z - u‖ < δ → z ∉ S := by
    intro z hne hz hzS
    have hmem : z ∈ (S.erase u : Set ℂ)ᶜ := hball (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
    exact hmem (Finset.mem_erase.mpr ⟨hne, hzS⟩)
  -- Step 1: Kill `v u` using the orthogonal direction `w = I * (v u / ‖v u‖)`.
  have hv0 : v u = 0 := by
    by_contra hvn
    have hvn_pos : 0 < ‖v u‖ := norm_pos_iff.mpr hvn
    let w : ℂ := Complex.I * ((‖v u‖⁻¹ : ℝ) • v u)
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_mul, Complex.norm_I, one_mul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn_pos.le),
        inv_mul_cancel₀ hvn_pos.ne']
    have hw_orth : inner ℝ w (v u) = 0 := by
      simp [w, Complex.inner, Complex.real_smul]; ring
    -- Evaluate at `z_r = u + r • w` for `0 < r < δ`: `euclDipole s u (v u) z_r = (-sCoeff s * r^(-s-2)) • v u`.
    have hRu_bd : ∃ B : ℝ, 0 < B ∧ ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ δ ∧ ∀ r : ℝ, 0 < r → r < δ₁ → ‖R_u (u + r • w)‖ ≤ B := by
      obtain ⟨δ', hδ', hcl⟩ := Metric.continuousAt_iff.mp hRu_cont 1 one_pos
      refine ⟨‖R_u u‖ + 1, by positivity, min δ δ', lt_min hδ hδ', min_le_left _ _, fun r hr hrl => ?_⟩
      have hdist : dist (u + r • w) u < δ' := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le, hw_norm, mul_one]
        exact lt_of_lt_of_le hrl (min_le_right _ _)
      have h1 := hcl hdist
      rw [dist_eq_norm] at h1
      have htri := norm_add_le (R_u u) (R_u (u + r • w) - R_u u)
      rw [add_sub_cancel] at htri
      linarith
    obtain ⟨B, hB, δ₁, hδ₁, hδ₁_le, hRu_le⟩ := hRu_bd
    have hbound : ∀ r : ℝ, 0 < r → r < δ₁ →
        |sCoeff s| * ‖v u‖ ≤ (|c u| * |sCoeff s|) * r + B * r ^ (s + 2) := by
      intro r hr hrl
      set zr := u + r • w
      have hzr_ne : zr ≠ u := by
        intro h; have h1 : r • w = 0 := by simpa [zr] using h
        have h2 := congrArg norm h1
        rw [norm_smul, Real.norm_of_nonneg hr.le, hw_norm, mul_one, norm_zero] at h2
        linarith
      have hzr_dist : ‖zr - u‖ < δ := by
        rw [show zr - u = r • w by dsimp [zr]; ring, norm_smul, Real.norm_of_nonneg hr.le, hw_norm, mul_one]
        linarith
      have h0 := hzero zr (hnotin zr hzr_ne hzr_dist)
      rw [hsplit zr] at h0
      have hdip_val : euclDipole s u (v u) zr = ((-sCoeff s) * r ^ (-s - 2)) • v u := by
        rw [euclDipole_eq s hzr_ne]
        have hi : zr.re * (v u).re - u.re * (v u).re + zr.im * (v u).im - u.im * (v u).im = inner ℝ (zr - u) (v u) := by
          simp [Complex.inner]; ring
        have hsub : zr - u = r • w := by dsimp [zr]; ring
        rw [hi, hsub, norm_smul, Real.norm_of_nonneg hr.le, hw_norm, mul_one,
          real_inner_smul_left, hw_orth, mul_zero, mul_zero, zero_smul, add_zero]
        simp only [Complex.real_smul]; push_cast; ring
      have hgrad_val : ‖(c u : ℂ) * euclGrad s u zr‖ = |c u| * |sCoeff s| * r ^ (-s - 1) := by
        rw [euclGrad_eq s hzr_ne]
        have hsub : zr - u = r • w := by dsimp [zr]; ring
        rw [hsub, norm_smul, Real.norm_of_nonneg hr.le, hw_norm, mul_one, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg hr.le _), norm_smul, Real.norm_of_nonneg hr.le, hw_norm, mul_one]
        have hr1 : r ^ (-s - 2) * r = r ^ (-s - 1) := by
          conv_lhs => rhs; rw [← Real.rpow_one r]
          rw [← Real.rpow_add hr]; congr 1; ring
        calc |c u| * (|sCoeff s| * r ^ (-s - 2) * r) = |c u| * |sCoeff s| * (r ^ (-s - 2) * r) := by ring
          _ = |c u| * |sCoeff s| * r ^ (-s - 1) := by rw [hr1]
      have hdip_norm : ‖euclDipole s u (v u) zr‖ = |sCoeff s| * r ^ (-s - 2) * ‖v u‖ := by
        rw [hdip_val, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
          abs_of_nonneg (Real.rpow_nonneg hr.le _)]
      have heq_neg : euclDipole s u (v u) zr = -((c u : ℂ) * euclGrad s u zr + R_u zr) :=
        eq_neg_of_add_eq_zero_left (by linear_combination h0)
      have hle : |sCoeff s| * r ^ (-s - 2) * ‖v u‖ ≤ |c u| * |sCoeff s| * r ^ (-s - 1) + B := by
        rw [← hdip_norm, heq_neg, norm_neg]
        exact (norm_add_le _ _).trans (add_le_add hgrad_val.le (hRu_le r hr hrl))
      have hmul := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hr.le (s + 2))
      have h1 : r ^ (-s - 2) * r ^ (s + 2) = 1 := by
        rw [← Real.rpow_add hr]; norm_num
      have h2 : r ^ (-s - 1) * r ^ (s + 2) = r := by
        rw [← Real.rpow_add hr, show -s - 1 + (s + 2) = 1 by ring, Real.rpow_one]
      calc |sCoeff s| * ‖v u‖ = |sCoeff s| * ‖v u‖ * (r ^ (-s - 2) * r ^ (s + 2)) := by rw [h1, mul_one]
        _ = |sCoeff s| * r ^ (-s - 2) * ‖v u‖ * r ^ (s + 2) := by ring
        _ ≤ (|c u| * |sCoeff s| * r ^ (-s - 1) + B) * r ^ (s + 2) := hmul
        _ = |c u| * |sCoeff s| * (r ^ (-s - 1) * r ^ (s + 2)) + B * r ^ (s + 2) := by ring
        _ = |c u| * |sCoeff s| * r + B * r ^ (s + 2) := by rw [h2]
    -- Let `r → 0⁺` to contradict `0 < |sCoeff s| * ‖v u‖`.
    have hpos_lhs : 0 < |sCoeff s| * ‖v u‖ := mul_pos (abs_pos.mpr (sCoeff_neg s).ne) hvn_pos
    have htend : Tendsto (fun r : ℝ => (|c u| * |sCoeff s|) * r + B * r ^ (s + 2)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ => (|c u| * |sCoeff s|) * r) (𝓝[>] 0) (𝓝 ((|c u| * |sCoeff s|) * 0)) :=
        tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
      rw [mul_zero] at h1
      have h2 : Tendsto (fun r : ℝ => B * r ^ (s + 2)) (𝓝[>] 0) (𝓝 0) := by
        have hpow : Tendsto (fun r : ℝ => r ^ (s + 2)) (𝓝[>] 0) (𝓝 (0 ^ (s + 2))) :=
          (Real.continuousAt_rpow_const 0 (s + 2) (Or.inr (by linarith))).tendsto.mono_left nhdsWithin_le_nhds
        rw [Real.zero_rpow (by linarith)] at hpow
        simpa using tendsto_const_nhds.mul hpow
      simpa using h1.add h2
    have hev_lt : ∀ᶠ r in 𝓝[>] (0 : ℝ), (|c u| * |sCoeff s|) * r + B * r ^ (s + 2) < |sCoeff s| * ‖v u‖ :=
      htend.eventually (gt_mem_nhds hpos_lhs)
    have hev_pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
    have hev_dom : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < δ₁ :=
      hev_pos.and (nhdsWithin_le_nhds (gt_mem_nhds hδ₁))
    obtain ⟨r, ⟨hr1, hr2⟩, hlt⟩ := (hev_dom.and hev_lt).exists
    linarith [hbound r hr1 hr2]
  -- Step 2: Now `v u = 0`, kill `c u` by subtracting `u + r` and `u - r` using Lipschitzness of `R_u`!
  refine ⟨?_, hv0⟩
  by_contra hcn
  have hc_pos : 0 < |c u| * |sCoeff s| := mul_pos (abs_pos.mpr hcn) (abs_pos.mpr (sCoeff_neg s).ne)
  -- `R_u` is locally Lipschitz at `u` since `R_u` is `C^∞` at `u`!
  have hRu_lip : ∃ L δ₁ : ℝ, 0 < L ∧ 0 < δ₁ ∧ δ₁ ≤ δ ∧
      ∀ r : ℝ, 0 < r → r < δ₁ → ‖R_u (u + (r : ℂ)) - R_u (u - (r : ℂ))‖ ≤ 2 * L * r := by
    have hcont_fd : ContinuousAt (fderiv ℝ R_u) u :=
      (hRu_an.contDiffAt (n := (⊤ : ℕ∞))).continuousAt_fderiv (by simp)
    obtain ⟨δ', hδ', hball'⟩ := Metric.continuousAt_iff.mp hcont_fd 1 one_pos
    have hopen_an : ∀ᶠ z in 𝓝 u, DifferentiableAt ℝ R_u z :=
      (hRu_an.eventually_analyticAt).mono fun _ h => h.differentiableAt
    obtain ⟨δ'', hδ'', hdiff_ball⟩ := Metric.eventually_nhds_iff.mp hopen_an
    set δ₁ := min δ (min (δ' / 2) (δ'' / 2))
    refine ⟨‖fderiv ℝ R_u u‖ + 1, δ₁, by positivity, by positivity, min_le_left _ _, fun r hr hrl => ?_⟩
    have hmvt : ‖R_u (u + (r : ℂ)) - R_u (u - (r : ℂ))‖ ≤ (‖fderiv ℝ R_u u‖ + 1) * ‖(u + (r : ℂ)) - (u - (r : ℂ))‖ := by
      refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) ?_ ?_ (convex_closedBall u r)
        (by rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real,
              Real.norm_of_nonneg hr.le])
        (by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
              Real.norm_of_nonneg hr.le])
      · intro w hw
        rw [Metric.mem_closedBall] at hw
        exact hdiff_ball (lt_of_le_of_lt hw (by
          have : δ₁ ≤ δ'' / 2 := (min_le_right _ _).trans (min_le_right _ _)
          linarith))
      · intro w hw
        rw [Metric.mem_closedBall] at hw
        have hlt' : dist w u < δ' := lt_of_le_of_lt hw (by
          have : δ₁ ≤ δ' / 2 := (min_le_right _ _).trans (min_le_left _ _)
          linarith)
        have h1 := hball' hlt'
        rw [dist_eq_norm] at h1
        have htri := norm_add_le (fderiv ℝ R_u u) (fderiv ℝ R_u w - fderiv ℝ R_u u)
        rw [add_sub_cancel] at htri
        linarith
    have hdiff_n : ‖(u + (r : ℂ)) - (u - (r : ℂ))‖ = 2 * r := by
      have : (u + (r : ℂ)) - (u - (r : ℂ)) = ((2 * r : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hdiff_n] at hmvt
    linarith
  obtain ⟨L, δ₁, hL, hδ₁, hδ₁_le, hRu_diff_le⟩ := hRu_lip
  have hbound : ∀ r : ℝ, 0 < r → r < δ₁ → |c u| * |sCoeff s| ≤ L * r ^ (s + 2) := by
    intro r hr hrl
    have hne1 : u + (r : ℂ) ≠ u := fun h => by
      have : (r : ℂ) = 0 := by linear_combination h
      exact hr.ne' (Complex.ofReal_eq_zero.mp this)
    have hne2 : u - (r : ℂ) ≠ u := fun h => by
      have : (r : ℂ) = 0 := by linear_combination -h
      exact hr.ne' (Complex.ofReal_eq_zero.mp this)
    have hd1 : ‖(u + (r : ℂ)) - u‖ < δ := by
      rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr.le]; linarith
    have hd2 : ‖(u - (r : ℂ)) - u‖ < δ := by
      rw [sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.le]; linarith
    have h01 := hzero (u + (r : ℂ)) (hnotin _ hne1 hd1)
    have h02 := hzero (u - (r : ℂ)) (hnotin _ hne2 hd2)
    rw [hsplit (u + (r : ℂ)), hv0, euclDipole_eq s hne1] at h01
    rw [hsplit (u - (r : ℂ)), hv0, euclDipole_eq s hne2] at h02
    simp only [Complex.zero_re, Complex.zero_im, mul_zero, sub_zero, add_zero, smul_zero, zero_smul] at h01 h02
    have hdiff_eq : (c u : ℂ) * (euclGrad s u (u + (r : ℂ)) - euclGrad s u (u - (r : ℂ))) =
        -(R_u (u + (r : ℂ)) - R_u (u - (r : ℂ))) := by linear_combination h01 - h02
    have hg1 : euclGrad s u (u + (r : ℂ)) = ((sCoeff s * r ^ (-s - 1) : ℝ) : ℂ) := by
      rw [euclGrad_eq s hne1, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr.le]
      push_cast
      have hr1 : r ^ (-s - 2) * r = r ^ (-s - 1) := by
        conv_lhs => rhs; rw [← Real.rpow_one r]
        rw [← Real.rpow_add hr]; congr 1; ring
      calc (sCoeff s : ℂ) * ((r ^ (-s - 2) : ℝ) : ℂ) * (r : ℂ)
          = (sCoeff s : ℂ) * (((r ^ (-s - 2) * r : ℝ) : ℂ)) := by push_cast; ring
        _ = (sCoeff s : ℂ) * ((r ^ (-s - 1) : ℝ) : ℂ) := by rw [hr1]
    have hg2 : euclGrad s u (u - (r : ℂ)) = -((sCoeff s * r ^ (-s - 1) : ℝ) : ℂ) := by
      rw [euclGrad_eq s hne2, sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.le]
      push_cast
      have hr1 : r ^ (-s - 2) * r = r ^ (-s - 1) := by
        conv_lhs => rhs; rw [← Real.rpow_one r]
        rw [← Real.rpow_add hr]; congr 1; ring
      calc (sCoeff s : ℂ) * ((r ^ (-s - 2) : ℝ) : ℂ) * -(r : ℂ)
          = -((sCoeff s : ℂ) * (((r ^ (-s - 2) * r : ℝ) : ℂ))) := by push_cast; ring
        _ = -((sCoeff s : ℂ) * ((r ^ (-s - 1) : ℝ) : ℂ)) := by rw [hr1]
    have hlhs_norm : ‖(c u : ℂ) * (euclGrad s u (u + (r : ℂ)) - euclGrad s u (u - (r : ℂ)))‖ =
        2 * |c u| * |sCoeff s| * r ^ (-s - 1) := by
      rw [hg1, hg2]
      have : (c u : ℂ) * (((sCoeff s * r ^ (-s - 1) : ℝ) : ℂ) - -((sCoeff s * r ^ (-s - 1) : ℝ) : ℂ)) =
          ((2 * c u * sCoeff s * r ^ (-s - 1) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_pos two_pos, abs_of_nonneg (Real.rpow_nonneg hr.le _)]
    have hle : 2 * |c u| * |sCoeff s| * r ^ (-s - 1) ≤ 2 * L * r := by
      rw [← hlhs_norm, hdiff_eq, norm_neg]
      exact hRu_diff_le r hr hrl
    have hmul := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hr.le (s + 1))
    have h1 : r ^ (-s - 1) * r ^ (s + 1) = 1 := by rw [← Real.rpow_add hr]; norm_num
    have h2 : r * r ^ (s + 1) = r ^ (s + 2) := by
      conv_lhs => lhs; rw [← Real.rpow_one r]
      rw [← Real.rpow_add hr]; congr 1; ring
    have h3 : 2 * |c u| * |sCoeff s| ≤ 2 * L * r ^ (s + 2) := by
      calc 2 * |c u| * |sCoeff s| = 2 * |c u| * |sCoeff s| * (r ^ (-s - 1) * r ^ (s + 1)) := by rw [h1, mul_one]
        _ = 2 * |c u| * |sCoeff s| * r ^ (-s - 1) * r ^ (s + 1) := by ring
        _ ≤ 2 * L * r * r ^ (s + 1) := hmul
        _ = 2 * L * (r * r ^ (s + 1)) := by ring
        _ = 2 * L * r ^ (s + 2) := by rw [h2]
    linarith
  have htend : Tendsto (fun r : ℝ => L * r ^ (s + 2)) (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto (fun r : ℝ => r ^ (s + 2)) (𝓝[>] 0) (𝓝 (0 ^ (s + 2))) :=
      (Real.continuousAt_rpow_const 0 (s + 2) (Or.inr (by linarith))).tendsto.mono_left nhdsWithin_le_nhds
    rw [Real.zero_rpow (by linarith)] at hpow
    simpa using tendsto_const_nhds.mul hpow
  have hev_pos2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, ⟨hr1, hr2⟩, hlt⟩ :=
    ((hev_pos2.and (nhdsWithin_le_nhds (gt_mem_nhds hδ₁))).and
      (htend.eventually (gt_mem_nhds hc_pos))).exists
  linarith [hbound r hr1 hr2]

end GeoAnnular
end
