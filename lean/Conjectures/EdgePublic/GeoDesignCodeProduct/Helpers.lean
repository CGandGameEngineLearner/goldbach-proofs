import Conjectures.EdgePublic.GeoDesignCodeProduct.Radial

namespace GeoDCP

open MeasureTheory Complex Filter Topology Set
open scoped FourierTransform RealInnerProductSpace ContDiff SchwartzMap

/-! ### Part 4a: Legendre Poisson kernel, guard polynomials, and unified Hankel discretization error -/

lemma leg_poisson_sum {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    {r u : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hu : u ∈ Set.Icc (-1) 1) :
    Summable (fun m : ℕ => |(2 * (m : ℝ) + 1) * r ^ m * P m u|) ∧
    ∑' m : ℕ, (2 * (m : ℝ) + 1) * r ^ m * P m u =
      (1 - r ^ 2) / (1 + r ^ 2 - 2 * r * u) ^ ((3 : ℝ) / 2) := by
  have hs_abs : ∀ R : ℝ, 0 ≤ R → R < 1 →
      Summable (fun m : ℕ => (2 * (m : ℝ) + 1) * R ^ m) := fun R hR0 hR1 => by
    have hgeom : Summable (fun m : ℕ => R ^ m) := summable_geometric_of_lt_one hR0 hR1
    have hmul : Summable (fun m : ℕ => (m : ℝ) * R ^ m) := by
      have hsub := summable_pow_mul_geometric_of_norm_lt_one 1 (r := R) (by rwa [Real.norm_eq_abs, abs_of_nonneg hR0])
      simpa using hsub
    exact (hmul.mul_left 2).add hgeom |>.congr fun m => by ring
  have hsum_abs : Summable (fun m : ℕ => |(2 * (m : ℝ) + 1) * r ^ m * P m u|) := by
    refine (hs_abs r hr0 hr1).of_nonneg_of_le (fun _ => abs_nonneg _) fun m => ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * (m : ℝ) + 1) * r ^ m)]
    exact (mul_le_mul_of_nonneg_left (leg_abs_le_one h0 h1 hrec m hu) (by positivity)).trans_eq (mul_one _)
  refine ⟨hsum_abs, ?_⟩
  let S : ℝ → ℝ := fun x => ∑' m : ℕ, x ^ m * P m u
  let S' : ℝ → ℝ := fun x => ∑' m : ℕ, (m : ℝ) * x ^ (m - 1) * P m u
  have hS_d : ∀ x : ℝ, |x| < 1 → HasDerivAt S (S' x) x := by
    intro x hx
    let R : ℝ := (|x| + 1) / 2
    have hR0 : 0 ≤ R := by dsimp [R]; positivity
    have hR1 : R < 1 := by dsimp [R]; linarith
    have hmem : x ∈ Metric.ball (0 : ℝ) R := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]; dsimp [R]; linarith
    have hu_bd : Summable (fun m : ℕ => (m : ℝ) * R ^ (m - 1)) := by
      have hRpos : 0 < R := by dsimp [R]; positivity
      have hsum1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := R) (by rwa [Real.norm_eq_abs, abs_of_nonneg hR0])
      exact (hsum1.mul_left R⁻¹).of_nonneg_of_le (fun _ => by positivity) fun m => by
        cases m with
        | zero => simp
        | succ k => simp only [Nat.add_sub_cancel, pow_succ]; field_simp; exact le_refl _
    exact hasDerivAt_tsum_of_isPreconnected (α := ℕ)
      (g := fun (m : ℕ) (y : ℝ) => y ^ m * P m u)
      (g' := fun (m : ℕ) (y : ℝ) => (m : ℝ) * y ^ (m - 1) * P m u)
      (u := fun (m : ℕ) => (m : ℝ) * R ^ (m - 1))
      hu_bd Metric.isOpen_ball (convex_ball (0 : ℝ) R).isPreconnected
      (fun m y _ => ((hasDerivAt_pow m y).mul_const (P m u)))
      (fun m y hy => by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m), abs_pow]
        have hp : |y| ^ (m - 1) ≤ R ^ (m - 1) := pow_le_pow_left₀ (abs_nonneg _) hy.le _
        have hpl := leg_abs_le_one h0 h1 hrec m hu
        calc (m : ℝ) * |y| ^ (m - 1) * |P m u|
            ≤ (m : ℝ) * R ^ (m - 1) * 1 := by gcongr
          _ = (m : ℝ) * R ^ (m - 1) := mul_one _)
      hmem
      (by
        refine (summable_geometric_of_lt_one (abs_nonneg x) hx).of_norm_bounded fun m => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact (mul_le_mul_of_nonneg_left (leg_abs_le_one h0 h1 hrec m hu) (by positivity)).trans_eq (mul_one _))
      hmem
  -- Exact ODE from leg_rec: (1 - 2xu + x^2) * S'(x) = (u - x) * S(x) for |x| < 1!
  have hode : ∀ x : ℝ, |x| < 1 → (1 + x ^ 2 - 2 * x * u) * S' x = (u - x) * S x := by
    intro x hx
    have hS0 : Summable (fun m : ℕ => x ^ m * P m u) :=
      (summable_geometric_of_lt_one (abs_nonneg x) hx).of_norm_bounded fun m => by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact (mul_le_mul_of_nonneg_left (leg_abs_le_one h0 h1 hrec m hu) (by positivity)).trans_eq (mul_one _)
    have hS1 : Summable (fun m : ℕ => (m : ℝ) * x ^ (m - 1) * P m u) := by
      have hsum1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := |x|) (by rwa [Real.norm_eq_abs, abs_abs])
      by_cases hx0 : x = 0
      · subst hx0; exact summable_of_ne_finset_zero (s := {1}) fun m hm => by
          simp only [Finset.mem_singleton] at hm
          cases m with
          | zero => simp
          | succ k => have : k ≠ 0 := by omega
                      simp [zero_pow this]
      · have hap : 0 < |x| := abs_pos.2 hx0
        exact (hsum1.mul_left |x|⁻¹).of_norm_bounded fun m => by
          cases m with
          | zero => simp
          | succ k =>
            simp only [Nat.add_sub_cancel, pow_succ, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k + 1)), abs_pow]
            have hple := leg_abs_le_one h0 h1 hrec (k + 1) hu
            have hsimp : |x|⁻¹ * (((k + 1 : ℕ) : ℝ) * (|x| ^ k * |x|)) = ((k + 1 : ℕ) : ℝ) * |x| ^ k := by
              field_simp
            have hrw1 : ((k + 1 : ℕ) : ℝ) ^ 0 = 1 := pow_zero _
            rw [hrw1, one_mul, hsimp]
            exact (mul_le_mul_of_nonneg_left hple (by positivity)).trans_eq (mul_one _)
    have hS1_shift : Summable (fun m : ℕ => ((m : ℝ) + 1) * x ^ m * P (m + 1) u) :=
      (hS1.comp_injective Nat.succ_injective).congr fun m => by
        dsimp only [Function.comp_def]; simp only [Nat.succ_sub_one]; push_cast; ring
    have hS1_shift1 : Summable (fun m : ℕ => ((m : ℝ) + 1) * x ^ (m + 1) * P (m + 1) u) :=
      (hS1_shift.mul_left x).congr fun m => by rw [pow_succ]; ring
    have hS2_shift : Summable (fun m : ℕ => ((m : ℝ) + 2) * x ^ (m + 1) * P (m + 2) u) :=
      (hS1_shift.comp_injective Nat.succ_injective).congr fun m => by
        dsimp only [Function.comp_def]; simp only [Nat.succ_eq_add_one, add_assoc, one_add_one_eq_two, pow_succ]; push_cast; ring
    have hS0_shift : Summable (fun m : ℕ => x ^ (m + 1) * P (m + 1) u) :=
      hS0.comp_injective Nat.succ_injective
    have hS1_mul : Summable (fun m : ℕ => ((m : ℝ) + 1) * x ^ (m + 1) * P m u) := by
      have hsum1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := |x|) (by rwa [Real.norm_eq_abs, abs_abs])
      have hsum2 := summable_geometric_of_lt_one (abs_nonneg x) hx
      exact ((hsum1.add hsum2).mul_left |x|).of_norm_bounded fun m => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) + 1), abs_pow, pow_succ]
        have hple := leg_abs_le_one h0 h1 hrec m hu
        calc ((m : ℝ) + 1) * (|x| ^ m * |x|) * |P m u|
            ≤ ((m : ℝ) + 1) * (|x| ^ m * |x|) * 1 := by gcongr
          _ = |x| * ((m : ℝ) ^ 1 * |x| ^ m + |x| ^ m) := by ring
    have hLHS_eq : S' x - u = ∑' m : ℕ, ((m : ℝ) + 2) * x ^ (m + 1) * P (m + 2) u := by
      have hS'_eq : S' x = u + ∑' m : ℕ, ((m : ℝ) + 2) * x ^ (m + 1) * P (m + 2) u := by
        dsimp [S']
        rw [hS1.tsum_eq_zero_add]
        simp only [Nat.cast_zero, zero_mul, zero_add]
        have hrew1 : (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * x ^ (m + 1 - 1) * P (m + 1) u) =
            ∑' m : ℕ, ((m : ℝ) + 1) * x ^ m * P (m + 1) u :=
          tsum_congr fun m => by simp only [Nat.add_sub_cancel]; push_cast; ring
        rw [hrew1, hS1_shift.tsum_eq_zero_add]
        simp only [Nat.cast_zero, zero_add, pow_zero, one_mul, h1 u]
        congr 1; exact tsum_congr fun m => by push_cast; ring
      linarith
    have hxS' : x * S' x = ∑' m : ℕ, ((m : ℝ) + 1) * x ^ (m + 1) * P (m + 1) u := by
      dsimp [S']; rw [← tsum_mul_left]
      have h0s : Summable (fun m : ℕ => x * ((m : ℝ) * x ^ (m - 1) * P m u)) := hS1.mul_left x
      rw [h0s.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
      exact tsum_congr fun m => by simp only [Nat.add_sub_cancel]; push_cast; ring
    have hS_sub : S x - 1 = ∑' m : ℕ, x ^ (m + 1) * P (m + 1) u := by
      dsimp [S]; rw [hS0.tsum_eq_zero_add]; simp [h0 u]
    have hrS1 : x * (x * S' x + S x) = ∑' m : ℕ, ((m : ℝ) + 1) * x ^ (m + 1) * P m u := by
      have : x * S' x + S x = ∑' m : ℕ, ((m : ℝ) + 1) * x ^ m * P m u := by
        rw [show x * S' x = ∑' m : ℕ, (m : ℝ) * x ^ m * P m u by
          dsimp [S']; rw [← tsum_mul_left]; refine tsum_congr fun m => ?_
          cases m with
          | zero => simp
          | succ k => simp only [Nat.add_sub_cancel, pow_succ]; ring]
        dsimp [S]
        have hxm : Summable (fun m : ℕ => (m : ℝ) * x ^ m * P m u) :=
          (hS1.mul_left x).congr fun m => by
            cases m with
            | zero => simp
            | succ k => simp only [Nat.add_sub_cancel, pow_succ]; ring
        rw [← hxm.tsum_add hS0]
        exact tsum_congr fun m => by ring
      rw [this, ← tsum_mul_left]; exact tsum_congr fun m => by rw [pow_succ]; ring
    have hrec_sum : ∑' m : ℕ, ((m : ℝ) + 2) * x ^ (m + 1) * P (m + 2) u =
        2 * u * (x * S' x) + u * (S x - 1) - x * (x * S' x + S x) := by
      rw [hrS1, hxS', hS_sub, ← tsum_mul_left, ← tsum_mul_left,
        ← (hS1_shift1.mul_left (2 * u)).tsum_add (hS0_shift.mul_left u),
        ← ((hS1_shift1.mul_left (2 * u)).add (hS0_shift.mul_left u)).tsum_sub hS1_mul]
      exact tsum_congr fun m => by
        have hrm := hrec m u
        calc ((m : ℝ) + 2) * x ^ (m + 1) * P (m + 2) u
            = x ^ (m + 1) * (((m : ℝ) + 2) * P (m + 2) u) := by ring
          _ = x ^ (m + 1) * ((2 * (m : ℝ) + 3) * u * P (m + 1) u - ((m : ℝ) + 1) * P m u) := by rw [hrm]
          _ = 2 * u * (((m : ℝ) + 1) * x ^ (m + 1) * P (m + 1) u) + u * (x ^ (m + 1) * P (m + 1) u) -
              ((m : ℝ) + 1) * x ^ (m + 1) * P m u := by ring
    linarith [hLHS_eq, hrec_sum]
  have hQ_pos : ∀ x : ℝ, |x| < 1 → 0 < 1 + x ^ 2 - 2 * x * u := fun x hx => by
    have : 1 + x ^ 2 - 2 * x * u ≥ (1 - |x|) ^ 2 := by
      have : x * u ≤ |x| := (le_abs_self _).trans <| by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (abs_le.2 hu) (abs_nonneg x)).trans_eq (mul_one _)
      nlinarith [sq_abs x]
    nlinarith [abs_lt.1 hx]
  let G : ℝ → ℝ := fun x => S x * Real.sqrt (1 + x ^ 2 - 2 * x * u)
  have hG_d : ∀ x : ℝ, |x| < 1 → HasDerivAt G 0 x := fun x hx => by
    have hqp := hQ_pos x hx
    have hqd : HasDerivAt (fun y => 1 + y ^ 2 - 2 * y * u) (2 * x - 2 * u) x :=
      ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_pow 2 x) |>.sub
        (((hasDerivAt_id x).const_mul 2).mul_const u)).congr_deriv (by ring)
    have hsqd := (Real.hasDerivAt_sqrt hqp.ne').comp x hqd
    refine ((hS_d x hx).mul hsqd).congr_deriv ?_
    have hsq2 : Real.sqrt (1 + x ^ 2 - 2 * x * u) ^ 2 = 1 + x ^ 2 - 2 * x * u := Real.sq_sqrt hqp.le
    have hsp : Real.sqrt (1 + x ^ 2 - 2 * x * u) ≠ 0 := (Real.sqrt_pos.2 hqp).ne'
    have hode_x := hode x hx
    change S' x * Real.sqrt (1 + x ^ 2 - 2 * x * u) +
      S x * (1 / (2 * Real.sqrt (1 + x ^ 2 - 2 * x * u)) * (2 * x - 2 * u)) = 0
    have hsq2' : Real.sqrt (1 + x ^ 2 - x * 2 * u) ^ 2 = 1 + x ^ 2 - x * 2 * u := by
      rw [show x * 2 = 2 * x by ring]; exact hsq2
    field_simp; rw [hsq2']; rw [show x * 2 = 2 * x by ring, div_eq_zero_iff]; left; linarith [hode_x]
  have hG_eq : G r = G 0 := by
    have hmono : MonotoneOn G (Set.Ioo (-1 : ℝ) 1) := monotoneOn_of_deriv_nonneg (convex_Ioo (-1) 1)
      (fun x hx => (hG_d x (abs_lt.2 hx)).differentiableAt.continuousAt.continuousWithinAt)
      (fun x hx => by rw [IsOpen.interior_eq isOpen_Ioo] at hx; exact (hG_d x (abs_lt.2 hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [IsOpen.interior_eq isOpen_Ioo] at hx; rw [(hG_d x (abs_lt.2 hx)).deriv])
    have hanti : AntitoneOn G (Set.Ioo (-1 : ℝ) 1) := antitoneOn_of_deriv_nonpos (convex_Ioo (-1) 1)
      (fun x hx => (hG_d x (abs_lt.2 hx)).differentiableAt.continuousAt.continuousWithinAt)
      (fun x hx => by rw [IsOpen.interior_eq isOpen_Ioo] at hx; exact (hG_d x (abs_lt.2 hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [IsOpen.interior_eq isOpen_Ioo] at hx; rw [(hG_d x (abs_lt.2 hx)).deriv])
    exact le_antisymm (hanti (by norm_num) ⟨by linarith, hr1⟩ hr0) (hmono (by norm_num) ⟨by linarith, hr1⟩ hr0)
  have hG0 : G 0 = 1 := by
    dsimp [G, S]
    have ht : ∑' m : ℕ, (0 : ℝ) ^ m * P m u = 1 := by
      rw [tsum_eq_single 0]
      · simp [h0 u]
      · intro m hm; simp [zero_pow hm]
    rw [ht]; simp
  rw [hG0] at hG_eq
  have hqr := hQ_pos r (by rwa [abs_of_nonneg hr0])
  have hSr : S r = 1 / Real.sqrt (1 + r ^ 2 - 2 * r * u) := by
    dsimp [G] at hG_eq
    have hsp : Real.sqrt (1 + r ^ 2 - 2 * r * u) ≠ 0 := (Real.sqrt_pos.2 hqr).ne'
    exact eq_div_of_mul_eq hsp hG_eq
  have hS'r : S' r = (u - r) * S r / (1 + r ^ 2 - 2 * r * u) :=
    eq_div_of_mul_eq hqr.ne' (by linarith [hode r (by rwa [abs_of_nonneg hr0])])
  have hsum_eq : ∑' m : ℕ, (2 * (m : ℝ) + 1) * r ^ m * P m u = 2 * r * S' r + S r := by
    have hS0 : Summable (fun m : ℕ => r ^ m * P m u) :=
      (summable_geometric_of_lt_one hr0 hr1).of_norm_bounded fun m => by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hr0]
        exact (mul_le_mul_of_nonneg_left (leg_abs_le_one h0 h1 hrec m hu) (by positivity)).trans_eq (mul_one _)
    have hrm : Summable (fun m : ℕ => (m : ℝ) * r ^ m * P m u) :=
      (summable_pow_mul_geometric_of_norm_lt_one 1 (r := r) (by rwa [Real.norm_eq_abs, abs_of_nonneg hr0])).of_norm_bounded
        fun m => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg m), abs_pow, abs_of_nonneg hr0, pow_one]
          exact (mul_le_mul_of_nonneg_left (leg_abs_le_one h0 h1 hrec m hu) (by positivity)).trans_eq (mul_one _)
    have h2r : 2 * r * S' r = ∑' m : ℕ, 2 * (m : ℝ) * r ^ m * P m u := by
      dsimp [S']; rw [← tsum_mul_left]; refine tsum_congr fun m => ?_
      cases m with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel, pow_succ]; ring
    rw [h2r]; dsimp [S]
    rw [← (hrm.mul_left 2 |>.congr fun m => by ring).tsum_add hS0]
    exact tsum_congr fun m => by ring
  rw [hsum_eq, hS'r, hSr]
  have hrpow : (1 + r ^ 2 - 2 * r * u) ^ ((3 : ℝ) / 2) =
      (1 + r ^ 2 - 2 * r * u) * Real.sqrt (1 + r ^ 2 - 2 * r * u) := by
    rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hqr, Real.rpow_one]
  rw [hrpow]
  have hsp : Real.sqrt (1 + r ^ 2 - 2 * r * u) ≠ 0 := (Real.sqrt_pos.2 hqr).ne'
  field_simp; ring

/-- The Poisson difference guard `a_m = (2m+1) (β^m - (1/2) α^m)` with `α = 1 - 1/k'`, `β = 1 - 1/(50 k')`. -/
lemma poisson_guard_bounds {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    {k' : ℕ} (hk' : 10 ≤ k') :
    let α : ℝ := 1 - 1 / (k' : ℝ)
    let β : ℝ := 1 - 1 / (50 * (k' : ℝ))
    let g : ℕ → ℝ := fun m => (2 * (m : ℝ) + 1) * (β ^ m - (1 / 2) * α ^ m)
    Summable (fun m => |g m|) ∧
    (∀ m, 0 ≤ g m) ∧
    g 0 = 1 / 2 ∧
    (∑' m, g m * P m 1) ≤ 5000 * (k' : ℝ) ^ 2 ∧
    (∀ u ∈ Set.Icc (-1 : ℝ) 1, 1 / (k' : ℝ) ^ 2 ≤ 2 - 2 * u →
      (∑' m, g m * P m u) ≤ -(1 / (100 * (k' : ℝ) * (1 - u) * Real.sqrt (1 - u)))) := by
  intro α β g
  have hkpos : (0 : ℝ) < (k' : ℝ) := by positivity
  have h10 : (10 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'
  have hα0 : 0 ≤ α := by dsimp [α]; rw [sub_nonneg, div_le_one hkpos]; linarith
  have hα1 : α < 1 := by dsimp [α]; linarith [show 0 < 1 / (k' : ℝ) by positivity]
  have hβ0 : 0 ≤ β := by dsimp [β]; rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have hβ1 : β < 1 := by dsimp [β]; linarith [show 0 < 1 / (50 * (k' : ℝ)) by positivity]
  have hαβ : α ≤ β := by
    dsimp [α, β]; gcongr; linarith
  have hgnn : ∀ m, 0 ≤ g m := fun m => by
    dsimp [g]
    have hp : α ^ m ≤ β ^ m := pow_le_pow_left₀ hα0 hαβ m
    have hnn : 0 ≤ α ^ m := pow_nonneg hα0 m
    nlinarith
  obtain ⟨hsβ, hPβ⟩ := leg_poisson_sum h0 h1 hrec hβ0 hβ1 (u := 1) (by norm_num)
  obtain ⟨hsα, hPα⟩ := leg_poisson_sum h0 h1 hrec hα0 hα1 (u := 1) (by norm_num)
  have hgs : Summable (fun m => |g m|) := by
    refine ((hsβ.congr fun m => by rw [leg_one h0 h1 hrec, mul_one]) |>.congr fun m =>
      abs_of_nonneg (by positivity)).of_nonneg_of_le (fun _ => abs_nonneg _) fun m => by
      rw [abs_of_nonneg (hgnn m)]; dsimp [g]
      have : 0 ≤ α ^ m := pow_nonneg hα0 m
      nlinarith
  have hF_eq : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∑' m, g m * P m u =
      (1 - β ^ 2) / (1 + β ^ 2 - 2 * β * u) ^ ((3 : ℝ) / 2) -
      (1 / 2) * ((1 - α ^ 2) / (1 + α ^ 2 - 2 * α * u) ^ ((3 : ℝ) / 2)) := fun u hu => by
    obtain ⟨hsβu, hPβu⟩ := leg_poisson_sum h0 h1 hrec hβ0 hβ1 hu
    obtain ⟨hsαu, hPαu⟩ := leg_poisson_sum h0 h1 hrec hα0 hα1 hu
    have hrew : (fun m : ℕ => g m * P m u) = fun m : ℕ =>
        (2 * (m : ℝ) + 1) * β ^ m * P m u - (1 / 2) * ((2 * (m : ℝ) + 1) * α ^ m * P m u) := by
      ext m; dsimp [g]; ring
    rw [hrew, (hsβu.of_abs).tsum_sub ((hsαu.of_abs).mul_left (1 / 2)), tsum_mul_left, hPβu, hPαu]
  refine ⟨hgs, hgnn, by simp [g]; norm_num, ?_, ?_⟩
  · rw [hF_eq 1 (by norm_num)]
    have hsub_nn : 0 ≤ (1 / 2) * ((1 - α ^ 2) / (1 + α ^ 2 - 2 * α * 1) ^ ((3 : ℝ) / 2)) := by
      have h1a : 0 < 1 - α ^ 2 := by nlinarith
      have h2a : 0 < 1 + α ^ 2 - 2 * α * 1 := by nlinarith
      positivity
    have hdenβ : 1 + β ^ 2 - 2 * β * 1 = (1 / (50 * (k' : ℝ))) ^ 2 := by dsimp [β]; ring
    have hrp : ((1 / (50 * (k' : ℝ))) ^ 2) ^ ((3 : ℝ) / 2) = (1 / (50 * (k' : ℝ))) ^ 3 := by
      rw [← Real.rpow_natCast (1 / (50 * (k' : ℝ))) 2, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hdenβ, hrp]
    have hnumβ : 1 - β ^ 2 ≤ 2 * (1 / (50 * (k' : ℝ))) := by dsimp [β]; nlinarith
    have hdiv : (1 - β ^ 2) / (1 / (50 * (k' : ℝ))) ^ 3 ≤ 5000 * (k' : ℝ) ^ 2 := by
      have : 2 * (1 / (50 * (k' : ℝ))) / (1 / (50 * (k' : ℝ))) ^ 3 = 5000 * (k' : ℝ) ^ 2 := by
        field_simp; ring
      exact (div_le_div_of_nonneg_right hnumβ (by positivity)).trans_eq this
    linarith
  · intro u hu hgap
    rw [hF_eq u hu]
    set s : ℝ := 1 - u
    have hs_pos : 0 < s := by dsimp [s]; linarith [hgap, show 0 < 1 / (k' : ℝ) ^ 2 by positivity]
    have hrsq : (1 / (k' : ℝ)) ^ 2 ≤ 2 * s := by dsimp [s]; linarith [show (1 / (k' : ℝ)) ^ 2 = 1 / (k' : ℝ) ^ 2 by ring]
    have hsq_pos : 0 < Real.sqrt s := Real.sqrt_pos.2 hs_pos
    have hsq2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs_pos.le
    have hsr : s ^ ((3 : ℝ) / 2) = s * Real.sqrt s := by
      rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hs_pos, Real.rpow_one]
    -- Upper bound on P_β
    have hβ_lo : (9 / 10 : ℝ) ≤ β := by dsimp [β]; rw [le_sub_iff_add_le]; have : 1 / (50 * (k' : ℝ)) ≤ 1 / 500 := by gcongr; linarith
                                        linarith
    have hα_lo : (9 / 10 : ℝ) ≤ α := by dsimp [α]; rw [le_sub_iff_add_le]; have : 1 / (k' : ℝ) ≤ 1 / 10 := by gcongr
                                        linarith
    have hdenβ_lb : (3 / 2 : ℝ) * s ≤ 1 + β ^ 2 - 2 * β * u := by
      have heq : 1 + β ^ 2 - 2 * β * u = (1 - β) ^ 2 + 2 * β * s := by dsimp [s]; ring
      rw [heq]; nlinarith [sq_nonneg (1 - β)]
    have hnumβ_ub : 1 - β ^ 2 ≤ 2 * (1 / (50 * (k' : ℝ))) := by dsimp [β]; nlinarith
    have hdenβ_p : (1 : ℝ) * (s * Real.sqrt s) ≤ (1 + β ^ 2 - 2 * β * u) ^ ((3 : ℝ) / 2) := by
      rw [← hsr]
      have h1' : s ≤ 1 + β ^ 2 - 2 * β * u := by linarith
      rw [one_mul]; exact Real.rpow_le_rpow hs_pos.le h1' (by norm_num)
    have hdenβ_p2 : ((3 / 2 : ℝ) * s) ^ ((3 : ℝ) / 2) ≤ (1 + β ^ 2 - 2 * β * u) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) hdenβ_lb (by norm_num)
    have h32_lb : (3 / 2 : ℝ) ≤ (3 / 2 : ℝ) ^ ((3 : ℝ) / 2) := by
      have : (3 / 2 : ℝ) ^ (1 : ℝ) ≤ (3 / 2 : ℝ) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      simpa using this
    have hPβ_ub : (1 - β ^ 2) / (1 + β ^ 2 - 2 * β * u) ^ ((3 : ℝ) / 2) ≤
        (4 / 3) * (1 / (50 * (k' : ℝ))) / (s * Real.sqrt s) := by
      have hdlb : (3 / 2 : ℝ) * (s * Real.sqrt s) ≤ (1 + β ^ 2 - 2 * β * u) ^ ((3 : ℝ) / 2) := by
        rw [← hsr]; rw [Real.mul_rpow (by norm_num) hs_pos.le] at hdenβ_p2
        exact (mul_le_mul_of_nonneg_right h32_lb (by positivity)).trans hdenβ_p2
      calc (1 - β ^ 2) / (1 + β ^ 2 - 2 * β * u) ^ ((3 : ℝ) / 2)
          ≤ (2 * (1 / (50 * (k' : ℝ)))) / ((3 / 2 : ℝ) * (s * Real.sqrt s)) := by
            exact div_le_div₀ (by positivity) hnumβ_ub (by positivity) hdlb
        _ = (4 / 3) * (1 / (50 * (k' : ℝ))) / (s * Real.sqrt s) := by ring
    -- Lower bound on (1/2) P_α
    have hdenα_ub : 1 + α ^ 2 - 2 * α * u ≤ 4 * s := by
      have heq : 1 + α ^ 2 - 2 * α * u = (1 - α) ^ 2 + 2 * α * s := by dsimp [s]; ring
      rw [heq]; dsimp [α] at hrsq ⊢; nlinarith
    have hnumα_lb : (19 / 10 : ℝ) * (1 / (k' : ℝ)) ≤ 1 - α ^ 2 := by
      have heq : 1 - α ^ 2 = (1 + α) * (1 / (k' : ℝ)) := by dsimp [α]; ring
      rw [heq]; nlinarith
    have hdenα_p : (1 + α ^ 2 - 2 * α * u) ^ ((3 : ℝ) / 2) ≤ 8 * (s * Real.sqrt s) := by
      have h4r : (4 * s) ^ ((3 : ℝ) / 2) = 8 * (s * Real.sqrt s) := by
        rw [Real.mul_rpow (by norm_num) hs_pos.le, hsr]
        have : (4 : ℝ) ^ ((3 : ℝ) / 2) = 8 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [this]
      rw [← h4r]
      exact Real.rpow_le_rpow (by
        have heq : 1 + α ^ 2 - 2 * α * u = (1 - α) ^ 2 + 2 * α * s := by dsimp [s]; ring
        rw [heq]; positivity) hdenα_ub (by norm_num)
    have hPα_lb : (1 / 2 : ℝ) * ((19 / 10 : ℝ) * (1 / (k' : ℝ)) / (8 * (s * Real.sqrt s))) ≤
        (1 / 2) * ((1 - α ^ 2) / (1 + α ^ 2 - 2 * α * u) ^ ((3 : ℝ) / 2)) := by
      have hα_dpos : 0 < 1 + α ^ 2 - 2 * α * u := by
        have heq : 1 + α ^ 2 - 2 * α * u = (1 - α) ^ 2 + 2 * α * s := by dsimp [s]; ring
        rw [heq]; positivity
      have hα_npos : 0 ≤ 1 - α ^ 2 := by
        have hα0 : 0 ≤ α := sub_nonneg.2 ((div_le_one hkpos).2 (by linarith))
        have hα1 : α ≤ 1 := by dsimp [α]; linarith [show 0 ≤ 1 / (k' : ℝ) by positivity]
        nlinarith only [hα0, hα1]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact div_le_div₀ hα_npos hnumα_lb (Real.rpow_pos_of_pos hα_dpos _) hdenα_p
    have hnum_cmp : (4 / 3 : ℝ) * (1 / (50 * (k' : ℝ))) -
        (1 / 2) * ((19 / 10) * (1 / (k' : ℝ)) / 8) ≤ -(1 / (100 * (k' : ℝ))) := by
      have hk_ne : (k' : ℝ) ≠ 0 := hkpos.ne'
      have hlhs : (4 / 3 : ℝ) * (1 / (50 * (k' : ℝ))) - (1 / 2) * ((19 / 10) * (1 / (k' : ℝ)) / 8) =
          (-221 / 2400 : ℝ) * (1 / (k' : ℝ)) := by field_simp; ring
      have hrhs : -(1 / (100 * (k' : ℝ))) = (-1 / 100 : ℝ) * (1 / (k' : ℝ)) := by ring
      rw [hlhs, hrhs]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have hcomb := sub_le_sub hPβ_ub hPα_lb
    have heq_r : (4 / 3 : ℝ) * (1 / (50 * (k' : ℝ))) / (s * Real.sqrt s) -
        (1 / 2) * ((19 / 10) * (1 / (k' : ℝ)) / (8 * (s * Real.sqrt s))) =
        ((4 / 3 : ℝ) * (1 / (50 * (k' : ℝ))) - (1 / 2) * ((19 / 10) * (1 / (k' : ℝ)) / 8)) / (s * Real.sqrt s) := by ring
    rw [heq_r] at hcomb
    exact hcomb.trans <| (div_le_div_of_nonneg_right hnum_cmp (by positivity)).trans_eq (by field_simp)

/-- Every real polynomial of degree `≤ d` has a unique Legendre expansion of degree `≤ d`. -/
lemma leg_poly_exists {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    (n : ℕ) : ∃ Q : Polynomial ℝ, Q.natDegree = n ∧ 0 < Q.leadingCoeff ∧ ∀ t, Q.eval t = P n t := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => exact ⟨1, Polynomial.natDegree_one, by simp, fun t => by simp [h0 t]⟩
    | 1 => exact ⟨Polynomial.X, Polynomial.natDegree_X, by simp, fun t => by simp [h1 t]⟩
    | m + 2 =>
      obtain ⟨Q1, hd1, hl1, he1⟩ := ih (m + 1) (by omega)
      obtain ⟨Q0, hd0, _, he0⟩ := ih m (by omega)
      let c1 : ℝ := (2 * (m : ℝ) + 3) / ((m : ℝ) + 2)
      let c0 : ℝ := ((m : ℝ) + 1) / ((m : ℝ) + 2)
      let Q : Polynomial ℝ := Polynomial.C c1 * Polynomial.X * Q1 - Polynomial.C c0 * Q0
      have hc1 : 0 < c1 := by dsimp [c1]; positivity
      have hdegA : (Polynomial.C c1 * Polynomial.X * Q1).natDegree = m + 2 := by
        have hlc1 : (Polynomial.C c1 * Polynomial.X).leadingCoeff = c1 := by
          simp [Polynomial.leadingCoeff_mul]
        have hdX : (Polynomial.C c1 * Polynomial.X).natDegree = 1 := by
          rw [Polynomial.natDegree_C_mul hc1.ne', Polynomial.natDegree_X]
        rw [Polynomial.natDegree_mul (by
          intro h; have := congrArg Polynomial.leadingCoeff h; rw [hlc1] at this; exact hc1.ne' this)
          (by intro h; rw [h, Polynomial.leadingCoeff_zero] at hl1; linarith), hdX, hd1]; omega
      have hdegB : (Polynomial.C c0 * Q0).natDegree < m + 2 := by
        have := Polynomial.natDegree_C_mul_le c0 Q0; omega
      have hdeg : Q.natDegree = m + 2 := by
        dsimp [Q]
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega), hdegA]
      have hlc : 0 < Q.leadingCoeff := by
        dsimp [Q]
        have hlt_deg : (Polynomial.C c0 * Q0).degree < (Polynomial.C c1 * Polynomial.X * Q1).degree := by
          have hA_ne : Polynomial.C c1 * Polynomial.X * Q1 ≠ 0 := by
            intro h; rw [h, Polynomial.natDegree_zero] at hdegA; omega
          by_cases hB : Polynomial.C c0 * Q0 = 0
          · rw [hB, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hA_ne]
            exact WithBot.bot_lt_coe _
          · rw [Polynomial.degree_eq_natDegree hB, Polynomial.degree_eq_natDegree hA_ne]
            exact_mod_cast (hdegA ▸ hdegB)
        rw [Polynomial.leadingCoeff_sub_of_degree_lt hlt_deg,
          Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X]
        have := mul_pos hc1 hl1; linarith
      refine ⟨Q, hdeg, hlc, fun t => ?_⟩
      dsimp [Q]; simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, he1, he0]
      have := hrec m t; dsimp [c1, c0]
      have hne : (m : ℝ) + 2 ≠ 0 := by positivity
      field_simp at this ⊢; linarith

lemma leg_expansion_of_poly {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    (d : ℕ) (p : Polynomial ℝ) (hdeg : p.natDegree ≤ d) :
    ∃ c : ℕ → ℝ, (∀ l > d, c l = 0) ∧ (∀ t : ℝ, p.eval t = ∑ l ∈ Finset.range (d + 1), c l * P l t) ∧
      (∀ l : ℕ, c l = ((2 * (l : ℝ) + 1) / 2) * ∫ u in (-1 : ℝ)..1, p.eval u * P l u) := by
  have hex : ∀ k : ℕ, ∀ q : Polynomial ℝ, q.natDegree ≤ k →
      ∃ c : ℕ → ℝ, (∀ l > k, c l = 0) ∧ (∀ t : ℝ, q.eval t = ∑ l ∈ Finset.range (k + 1), c l * P l t) := by
    intro k; induction k with
    | zero =>
      intro q hq
      have heq : ∀ t, q.eval t = q.coeff 0 * P 0 t := fun t => by
        rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hq), Polynomial.eval_C, h0 t, mul_one]; simp
      exact ⟨fun l => if l = 0 then q.coeff 0 else 0, fun l hl => by simp [show l ≠ 0 by omega],
        fun t => by simp [heq t]⟩
    | succ m ih =>
      intro q hq
      obtain ⟨Q, hQd, hQl, hQe⟩ := leg_poly_exists h0 h1 hrec (m + 1)
      let α : ℝ := q.coeff (m + 1) / Q.leadingCoeff
      let r : Polynomial ℝ := q - Polynomial.C α * Q
      have hrdeg : r.natDegree ≤ m := by
        have h1d : r.natDegree ≤ m + 1 :=
          (Polynomial.natDegree_sub_le _ _).trans (max_le hq ((Polynomial.natDegree_C_mul_le α Q).trans hQd.le))
        have hc0 : r.coeff (m + 1) = 0 := by
          change (q - Polynomial.C α * Q).coeff (m + 1) = 0
          rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, ← hQd, Polynomial.coeff_natDegree,
            div_mul_cancel₀ _ hQl.ne', hQd, sub_self]
        by_contra hgt; push Not at hgt
        have heqd : r.natDegree = m + 1 := by omega
        have hne : r ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at heqd; omega
        have := Polynomial.leadingCoeff_ne_zero.2 hne
        rw [Polynomial.leadingCoeff, heqd] at this
        exact this hc0
      obtain ⟨c, hcs, hce⟩ := ih r hrdeg
      refine ⟨fun l => if l = m + 1 then α else c l,
        fun l hl => by simp [show l ≠ m + 1 by omega, hcs l (by omega)], fun t => ?_⟩
      rw [Finset.sum_range_succ]
      simp only [↓reduceIte]
      have hsum_eq : ∑ l ∈ Finset.range (m + 1), (if l = m + 1 then α else c l) * P l t =
          ∑ l ∈ Finset.range (m + 1), c l * P l t :=
        Finset.sum_congr rfl fun l hl => by simp [show l ≠ m + 1 by have := Finset.mem_range.1 hl; omega]
      rw [hsum_eq, ← hce t, ← hQe t]
      dsimp [r]; simp
  obtain ⟨c, hcs, hce⟩ := hex d p hdeg
  refine ⟨c, hcs, hce, fun n => ?_⟩
  have heq_f : ∀ u : ℝ, p.eval u * P n u = ∑ l ∈ Finset.range (d + 1), c l * (P l u * P n u) := fun u => by
    rw [hce u, Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by ring
  have hint_eq : ∫ u in (-1 : ℝ)..1, p.eval u * P n u =
      ∑ l ∈ Finset.range (d + 1), c l * ∫ u in (-1 : ℝ)..1, P l u * P n u := by
    simp_rw [heq_f]
    induction (Finset.range (d + 1)) using Finset.induction with
    | empty => simp
    | insert a t hat ihs =>
      have hadd : (fun u : ℝ => ∑ l ∈ insert a t, c l * (P l u * P n u)) =
          fun u => c a * (P a u * P n u) + ∑ l ∈ t, c l * (P l u * P n u) := by
        ext u; exact Finset.sum_insert hat
      have h1c : Continuous (fun u : ℝ => c a * (P a u * P n u)) := by
        have := leg_cont h0 h1 hrec a; have := leg_cont h0 h1 hrec n; fun_prop
      have h2c : Continuous (fun u : ℝ => ∑ l ∈ t, c l * (P l u * P n u)) := by
        clear hat ihs hadd
        induction t using Finset.induction with
        | empty => simpa using continuous_const
        | insert b u hbu ihu =>
          have hadd' : (fun x : ℝ => ∑ l ∈ insert b u, c l * (P l x * P n x)) =
              fun x => c b * (P b x * P n x) + ∑ l ∈ u, c l * (P l x * P n x) := by
            ext x; exact Finset.sum_insert hbu
          rw [hadd']
          exact (continuous_const.mul ((leg_cont h0 h1 hrec b).mul (leg_cont h0 h1 hrec n))).add ihu
      rw [hadd, intervalIntegral.integral_add (h1c.intervalIntegrable _ _) (h2c.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, Finset.sum_insert hat, ihs]
  rw [hint_eq]
  simp_rw [leg_orthog h0 h1 hrec]
  by_cases hn : n ≤ d
  · rw [Finset.sum_eq_single n]
    · simp only [↓reduceIte]
      have hne : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    · intro l _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · rw [hcs n (by omega), Finset.sum_eq_zero (fun l hl => by simp [show l ≠ n by have := Finset.mem_range.1 hl; omega]), mul_zero]

/-- Elementary square kernel `S_q(u) = (∑_{m=0}^q (2m+1) P_m(u))^2`: gives `D(k) ≥ (⌊k/2⌋+1)^2`
    AND gives the `C → D` positivity guard `Q_short + Q_2`! -/
lemma leg_sq_kernel_props {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    (q : ℕ) :
    ∃ c : ℕ → ℝ, (∀ l > 2 * q, c l = 0) ∧
      (∀ u : ℝ, ∑' l, c l * P l u = (∑ m ∈ Finset.range (q + 1), (2 * (m : ℝ) + 1) * P m u) ^ 2) ∧
      c 0 = ((q : ℝ) + 1) ^ 2 ∧
      (∑' l, c l * P l 1) = ((q : ℝ) + 1) ^ 4 ∧
      Summable (fun l => |c l|) := by
  let sp : Polynomial ℝ := ∑ m ∈ Finset.range (q + 1),
    Polynomial.C (2 * (m : ℝ) + 1) * (leg_poly_exists h0 h1 hrec m).choose
  have hsp_ev : ∀ u, sp.eval u = ∑ m ∈ Finset.range (q + 1), (2 * (m : ℝ) + 1) * P m u := fun u => by
    dsimp [sp]; rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    change Polynomial.eval u (Polynomial.C (2 * (m : ℝ) + 1) * (leg_poly_exists h0 h1 hrec m).choose) = _
    rw [Polynomial.eval_mul, Polynomial.eval_C, (leg_poly_exists h0 h1 hrec m).choose_spec.2.2 u]
  have hsp_deg : sp.natDegree ≤ q := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]; refine ⟨Nat.zero_le _, fun m hm => ?_⟩
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by
      rw [(leg_poly_exists h0 h1 hrec m).choose_spec.1]; have := Finset.mem_range.1 hm; omega)
  let p : Polynomial ℝ := sp * sp
  have hp_deg : p.natDegree ≤ 2 * q :=
    (Polynomial.natDegree_mul_le).trans (by omega)
  obtain ⟨c, hcs, hce, hci⟩ := leg_expansion_of_poly h0 h1 hrec (2 * q) p hp_deg
  have hts : ∀ u, ∑' l, c l * P l u = (∑ m ∈ Finset.range (q + 1), (2 * (m : ℝ) + 1) * P m u) ^ 2 := fun u => by
    rw [tsum_eq_sum (s := Finset.range (2 * q + 1)) (fun l hl => by
      simp [hcs l (by simp only [Finset.mem_range, not_lt] at hl; omega)])]
    rw [← hce u]; dsimp [p]; rw [Polynomial.eval_mul, hsp_ev u, sq]
  have hc0 : c 0 = ((q : ℝ) + 1) ^ 2 := by
    have := hci 0
    simp only [Nat.cast_zero, mul_zero, zero_add, h0, mul_one] at this
    rw [this]
    have hev : ∀ u, p.eval u = ∑ m ∈ Finset.range (q + 1), ∑ n ∈ Finset.range (q + 1),
        (2 * (m : ℝ) + 1) * (2 * (n : ℝ) + 1) * (P m u * P n u) := fun u => by
      dsimp [p]; rw [Polynomial.eval_mul, hsp_ev u, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
    simp_rw [hev]
    have hsum_int : ∫ u in (-1 : ℝ)..1, ∑ m ∈ Finset.range (q + 1), ∑ n ∈ Finset.range (q + 1),
        (2 * (m : ℝ) + 1) * (2 * (n : ℝ) + 1) * (P m u * P n u) =
        ∑ m ∈ Finset.range (q + 1), ∑ n ∈ Finset.range (q + 1),
          (2 * (m : ℝ) + 1) * (2 * (n : ℝ) + 1) * ∫ u in (-1 : ℝ)..1, P m u * P n u := by
      -- Two clean inductions using Finset.induction
      have hpull : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℝ), (∀ i ∈ s, Continuous (f i)) →
          ∫ u in (-1 : ℝ)..1, ∑ i ∈ s, f i u = ∑ i ∈ s, ∫ u in (-1 : ℝ)..1, f i u := by
        have hcont_s : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℝ), (∀ i ∈ s, Continuous (f i)) →
            Continuous (fun u => ∑ i ∈ s, f i u) := fun s f hcf => by
          induction s using Finset.induction with
          | empty => simpa using continuous_const
          | insert a t hat ih =>
            have hrw : (fun u => ∑ i ∈ insert a t, f i u) = fun u => f a u + ∑ i ∈ t, f i u := by
              ext u; exact Finset.sum_insert hat
            rw [hrw]
            exact (hcf a (Finset.mem_insert_self a t)).add
              (ih fun i hi => hcf i (Finset.mem_insert_of_mem hi))
        intro s f hcf; induction s using Finset.induction with
        | empty => simp
        | insert a t hat ihs =>
          have hadd : (fun u => ∑ i ∈ insert a t, f i u) = fun u => f a u + ∑ i ∈ t, f i u := by
            ext u; exact Finset.sum_insert hat
          rw [hadd, intervalIntegral.integral_add ((hcf a (Finset.mem_insert_self a t)).intervalIntegrable _ _)
            ((hcont_s t f fun i hi => hcf i (Finset.mem_insert_of_mem hi)).intervalIntegrable _ _),
            Finset.sum_insert hat, ihs fun i hi => hcf i (Finset.mem_insert_of_mem hi)]
      have hcont_s : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℝ), (∀ i ∈ s, Continuous (f i)) →
          Continuous (fun u => ∑ i ∈ s, f i u) := fun s f hcf => by
        induction s using Finset.induction with
        | empty => simpa using continuous_const
        | insert a t hat ih =>
          have hrw : (fun u => ∑ i ∈ insert a t, f i u) = fun u => f a u + ∑ i ∈ t, f i u := by
            ext u; exact Finset.sum_insert hat
          rw [hrw]
          exact (hcf a (Finset.mem_insert_self a t)).add
            (ih fun i hi => hcf i (Finset.mem_insert_of_mem hi))
      rw [hpull (Finset.range (q + 1))
        (fun m u => ∑ n ∈ Finset.range (q + 1), (2 * (m : ℝ) + 1) * (2 * (n : ℝ) + 1) * (P m u * P n u))
        (fun m _ => hcont_s _ _ fun n _ =>
          continuous_const.mul ((leg_cont h0 h1 hrec m).mul (leg_cont h0 h1 hrec n)))]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hpull _ (fun n u => (2 * (m : ℝ) + 1) * (2 * (n : ℝ) + 1) * (P m u * P n u))
        (fun n _ => continuous_const.mul ((leg_cont h0 h1 hrec m).mul (leg_cont h0 h1 hrec n)))]
      refine Finset.sum_congr rfl fun n _ => intervalIntegral.integral_const_mul _ _
    rw [hsum_int]
    simp_rw [leg_orthog h0 h1 hrec]
    have hdiag : ∀ m ∈ Finset.range (q + 1),
        ∑ n ∈ Finset.range (q + 1),
          (2 * (m : ℝ) + 1) * (2 * (n : ℝ) + 1) * (if m = n then 2 / (2 * (m : ℝ) + 1) else 0) =
        2 * (2 * (m : ℝ) + 1) := fun m hm => by
      rw [Finset.sum_eq_single m]
      · simp only [↓reduceIte]; have hne : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      · intro n _ hne; simp [hne.symm]
      · intro h; exact absurd hm h
    rw [Finset.sum_congr rfl hdiag, ← Finset.mul_sum]
    have hodd : ∀ k : ℕ, ∑ m ∈ Finset.range (k + 1), (2 * (m : ℝ) + 1) = ((k : ℝ) + 1) ^ 2 := fun k => by
      induction k with
      | zero => simp
      | succ r ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    rw [hodd q]; ring
  have hc1 : ∑' l, c l * P l 1 = ((q : ℝ) + 1) ^ 4 := by
    rw [hts 1]; simp_rw [leg_one h0 h1 hrec, mul_one]
    have hodd : ∀ k : ℕ, ∑ m ∈ Finset.range (k + 1), (2 * (m : ℝ) + 1) = ((k : ℝ) + 1) ^ 2 := fun k => by
      induction k with
      | zero => simp
      | succ r ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    rw [hodd q]; ring
  exact ⟨c, hcs, hts, hc0, hc1, summable_of_ne_finset_zero (s := Finset.range (2 * q + 1)) fun l hl => by
    simp [hcs l (by simp only [Finset.mem_range, not_lt] at hl; omega)]⟩

/-- Midpoint-rule error on `[m, m + 1]`: `|φ(m+1/2) - ∫_m^{m+1} φ(t) dt| ≤ B / 8` when `‖φ''‖ ≤ B`! -/
lemma midpoint_error_le {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {a B : ℝ} (hB : 0 ≤ B)
    (hbd : ∀ t ∈ Set.Icc a (a + 1), |iteratedDeriv 2 φ t| ≤ B) :
    |φ (a + 1 / 2) - ∫ t in a..(a + 1), φ t| ≤ B / 8 := by
  have hd1 : ∀ x, HasDerivAt φ (deriv φ x) x := fun x =>
    (hφ.differentiable (by norm_num) x).hasDerivAt
  have hd2 : ∀ x, HasDerivAt (deriv φ) (iteratedDeriv 2 φ x) x := fun x => by
    rw [iteratedDeriv_succ', iteratedDeriv_one]
    have h1d : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv (n := (1 : ℕ))).1 (by simpa only [Nat.cast_one, one_add_one_eq_two] using hφ) |>.2.2
    exact (h1d.differentiable (by norm_num) x).hasDerivAt
  have hsym : ∫ t in a..(a + 1), φ t = ∫ s in (0 : ℝ)..(1 / 2), (φ (a + 1 / 2 + s) + φ (a + 1 / 2 - s)) := by
    have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hφ.continuous.intervalIntegrable a (a + 1 / 2))
      (hφ.continuous.intervalIntegrable (a + 1 / 2) (a + 1))
    rw [← hsp]
    have h1 := intervalIntegral.integral_comp_add_left φ (a + 1 / 2) (a := (0 : ℝ)) (b := 1 / 2)
    simp only [add_zero, show a + 1 / 2 + 1 / 2 = a + 1 by ring] at h1
    have h2 := intervalIntegral.integral_comp_sub_left φ (a + 1 / 2) (a := (0 : ℝ)) (b := 1 / 2)
    simp only [sub_zero, show a + 1 / 2 - 1 / 2 = a by ring] at h2
    rw [← h1, ← h2, add_comm, ← intervalIntegral.integral_add
      (f := fun s => φ (a + 1 / 2 + s)) (g := fun s => φ (a + 1 / 2 - s))
      ((hφ.continuous.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
      ((hφ.continuous.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)]
  have hconst : φ (a + 1 / 2) = ∫ _ in (0 : ℝ)..(1 / 2), 2 * φ (a + 1 / 2) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [hconst, hsym, ← intervalIntegral.integral_sub (μ := volume)
    (f := fun _ : ℝ => 2 * φ (a + 1 / 2))
    (g := fun s : ℝ => φ (a + 1 / 2 + s) + φ (a + 1 / 2 - s))
    intervalIntegrable_const
    (((hφ.continuous.comp (continuous_const.add continuous_id)).add
      (hφ.continuous.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _)]
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2),
      |2 * φ (a + 1 / 2) - (φ (a + 1 / 2 + s) + φ (a + 1 / 2 - s))| ≤ B * s ^ 2 := by
    intro s hs
    have hderiv_le : ∀ r ∈ Set.Icc (0 : ℝ) s,
        |deriv φ (a + 1 / 2 + r) - deriv φ (a + 1 / 2 - r)| ≤ 2 * B * r := fun r hr => by
      have hm1 : a + 1 / 2 + r ∈ Set.Icc a (a + 1) := ⟨by linarith [hr.1], by linarith [hr.2, hs.2]⟩
      have hm2 : a + 1 / 2 - r ∈ Set.Icc a (a + 1) := ⟨by linarith [hr.2, hs.2], by linarith [hr.1]⟩
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc a (a + 1))
        (f := deriv φ) (f' := iteratedDeriv 2 φ) (C := B)
        (fun x _ => (hd2 x).hasDerivWithinAt) (fun x hx => by rw [Real.norm_eq_abs]; exact hbd x hx)
        (convex_Icc _ _) hm2 hm1
      rw [Real.norm_eq_abs, Real.norm_eq_abs, show a + 1 / 2 + r - (a + 1 / 2 - r) = 2 * r by ring,
        abs_of_nonneg (show 0 ≤ 2 * r by linarith [hr.1])] at hmv
      calc |deriv φ (a + 1 / 2 + r) - deriv φ (a + 1 / 2 - r)| ≤ B * (2 * r) := hmv
        _ = 2 * B * r := by ring
    let ψ : ℝ → ℝ := fun r => φ (a + 1 / 2 + r) + φ (a + 1 / 2 - r) - 2 * φ (a + 1 / 2)
    have hψd : ∀ r, HasDerivAt ψ (deriv φ (a + 1 / 2 + r) - deriv φ (a + 1 / 2 - r)) r := fun r => by
      have ha := (hd1 (a + 1 / 2 + r)).comp r ((hasDerivAt_id r).const_add (a + 1 / 2))
      have hb := (hd1 (a + 1 / 2 - r)).comp r ((hasDerivAt_const r (a + 1 / 2)).sub (hasDerivAt_id r))
      exact ((ha.add hb).sub (hasDerivAt_const r _)).congr_deriv (by ring)
    have hc1 : Continuous (deriv φ) :=
      ((contDiff_succ_iff_deriv (n := (1 : ℕ))).1 (by simpa only [Nat.cast_one, one_add_one_eq_two] using hφ)).2.2.continuous
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hψd r)
      ((by fun_prop : Continuous _).intervalIntegrable 0 s)
    have hψ0 : ψ 0 = 0 := by dsimp [ψ]; ring
    rw [hψ0, sub_zero] at hint
    rw [show 2 * φ (a + 1 / 2) - (φ (a + 1 / 2 + s) + φ (a + 1 / 2 - s)) = -ψ s by dsimp [ψ]; ring,
      abs_neg, ← hint]
    have hnm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (f := fun r : ℝ => deriv φ (a + 1 / 2 + r) - deriv φ (a + 1 / 2 - r))
      (g := fun r : ℝ => 2 * B * r) hs.1
      (ae_of_all volume fun r hr => by rw [Real.norm_eq_abs]; exact hderiv_le r ⟨hr.1.le, hr.2⟩)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 s)
    have hval : ∫ r in (0 : ℝ)..s, 2 * B * r = B * s ^ 2 := by
      have hd : ∀ r ∈ Set.uIcc (0 : ℝ) s, HasDerivAt (fun x => B * x ^ 2) (2 * B * r) r := fun r _ =>
        ((hasDerivAt_pow 2 r).const_mul B).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_const.mul continuous_id).intervalIntegrable 0 s)]
      ring
    rw [Real.norm_eq_abs, hval] at hnm; exact hnm
  have hnm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (f := fun s : ℝ => 2 * φ (a + 1 / 2) - (φ (a + 1 / 2 + s) + φ (a + 1 / 2 - s)))
    (g := fun s : ℝ => B * s ^ 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (ae_of_all volume fun s hs => by rw [Real.norm_eq_abs]; exact hpt s ⟨hs.1.le, hs.2⟩)
    ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 (1 / 2))
  have hval : ∫ s in (0 : ℝ)..(1 / 2), B * s ^ 2 = B / 24 := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) (1 / 2), HasDerivAt (fun x => B * x ^ 3 / 3) (B * s ^ 2) s := fun s _ =>
      (((hasDerivAt_pow 3 s).const_mul B).div_const 3).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous _).intervalIntegrable 0 (1 / 2))]
    ring
  rw [Real.norm_eq_abs, hval] at hnm; linarith

/-- Elementary derivative bound for `f * g` using Leibniz rule (`iteratedDeriv_mul`). -/
lemma iteratedDeriv_mul_bound {f g : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (j : ℕ) {Bf Bg : ℝ} (hBf : 0 ≤ Bf) (_hBg : 0 ≤ Bg)
    (hfb : ∀ s ≤ j, ∀ t, |iteratedDeriv s f t| ≤ Bf)
    (hgb : ∀ s ≤ j, ∀ t, |iteratedDeriv s g t| ≤ Bg) (t : ℝ) :
    |iteratedDeriv j (fun x => f x * g x) t| ≤ (2 : ℝ) ^ j * Bf * Bg := by
  have heq := iteratedDeriv_mul (x := t) (n := j)
    (hf.contDiffAt.of_le (by exact_mod_cast le_top : (j : WithTop ℕ∞) ≤ (⊤ : ℕ∞)))
    (hg.contDiffAt.of_le (by exact_mod_cast le_top : (j : WithTop ℕ∞) ≤ (⊤ : ℕ∞)))
  rw [show (fun x => f x * g x) = f * g from rfl, heq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ Finset.range (j + 1), |(j.choose i : ℝ) * iteratedDeriv i f t * iteratedDeriv (j - i) g t|
      ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Bf * Bg := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi_le : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have h1 := hfb i hi_le t
        have h2 := hgb (j - i) (Nat.sub_le j i) t
        have hnn : 0 ≤ (j.choose i : ℝ) := Nat.cast_nonneg _
        calc (j.choose i : ℝ) * |iteratedDeriv i f t| * |iteratedDeriv (j - i) g t|
            = (j.choose i : ℝ) * (|iteratedDeriv i f t| * |iteratedDeriv (j - i) g t|) := by ring
          _ ≤ (j.choose i : ℝ) * (Bf * Bg) :=
              mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) hBf) hnn
          _ = (j.choose i : ℝ) * Bf * Bg := by ring
    _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * (Bf * Bg) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    _ = (2 : ℝ) ^ j * Bf * Bg := by
        have hch : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = (2 : ℝ) ^ j := by
          exact_mod_cast Nat.sum_range_choose j
        rw [hch]; ring

lemma lapL_iter_sup_le (r : ℕ) (d : ℕ → ℝ) (m : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hd : ∀ j : ℕ, m ≤ j + r → j ≤ m + r → |d j| ≤ B) :
    |(lapL^[r] d) m| ≤ (2 : ℝ) ^ r * B := by
  induction r generalizing d m B with
  | zero => simpa using hd m (by omega) (by omega)
  | succ r ih =>
    rw [Function.iterate_succ_apply]
    refine (ih (lapL d) m (B := 2 * B) (by positivity) (fun j hj1 hj2 => ?_)).trans_eq (by rw [pow_succ]; ring)
    dsimp [lapL]
    have hm1 : |d j| ≤ B := hd j (by omega) (by omega)
    have hm2 : |d (j + 1)| ≤ B := hd (j + 1) (by omega) (by omega)
    have hden : 0 < 2 * (j : ℝ) + 1 := by positivity
    split_ifs with h0
    · subst h0
      simp only [Nat.cast_zero, zero_add, mul_zero, div_one, one_mul, sub_zero]
      exact (abs_sub _ _).trans (by linarith)
    · have hm3 : |d (j - 1)| ≤ B := hd (j - 1) (by omega) (by omega)
      calc |d j - ((j : ℝ) + 1) / (2 * (j : ℝ) + 1) * d (j + 1) - (j : ℝ) / (2 * (j : ℝ) + 1) * d (j - 1)|
          ≤ |d j| + |((j : ℝ) + 1) / (2 * (j : ℝ) + 1) * d (j + 1)| + |(j : ℝ) / (2 * (j : ℝ) + 1) * d (j - 1)| := by
            have h1 := abs_sub (d j - ((j : ℝ) + 1) / (2 * (j : ℝ) + 1) * d (j + 1)) ((j : ℝ) / (2 * (j : ℝ) + 1) * d (j - 1))
            have h2 := abs_sub (d j) (((j : ℝ) + 1) / (2 * (j : ℝ) + 1) * d (j + 1))
            linarith only [h1, h2]
        _ = |d j| + ((j : ℝ) + 1) / (2 * (j : ℝ) + 1) * |d (j + 1)| + (j : ℝ) / (2 * (j : ℝ) + 1) * |d (j - 1)| := by
            rw [abs_mul, abs_mul,
              abs_of_nonneg (div_nonneg (by positivity) hden.le),
              abs_of_nonneg (div_nonneg (Nat.cast_nonneg (α := ℝ) j) hden.le)]
        _ ≤ B + ((j : ℝ) + 1) / (2 * (j : ℝ) + 1) * B + (j : ℝ) / (2 * (j : ℝ) + 1) * B := by
            have h1d : ((j : ℝ) + 1) / (2 * (j : ℝ) + 1) * |d (j + 1)| ≤ ((j : ℝ) + 1) / (2 * (j : ℝ) + 1) * B :=
              mul_le_mul_of_nonneg_left hm2 (div_nonneg (by positivity) hden.le)
            have h2d : (j : ℝ) / (2 * (j : ℝ) + 1) * |d (j - 1)| ≤ (j : ℝ) / (2 * (j : ℝ) + 1) * B :=
              mul_le_mul_of_nonneg_left hm3 (div_nonneg (Nat.cast_nonneg (α := ℝ) j) hden.le)
            linarith only [hm1, h1d, h2d]
        _ = 2 * B := by field_simp [hden.ne']; ring

end GeoDCP
