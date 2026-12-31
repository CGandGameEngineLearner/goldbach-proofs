import Mathlib

namespace GeoShootAux

/-- Scaled Taylor coefficients of a solution of `u'' = v^2 u`, `v'' = u^2 v` with step `1/H`. -/
structure IsCoef (H u0 u1 v0 v1 : ℝ) (α β γ : ℕ → ℝ) : Prop where
  a0 : α 0 = u0
  a1 : α 1 = u1 / H
  b0 : β 0 = v0
  b1 : β 1 = v1 / H
  c : ∀ k : ℕ, γ k = ∑ j ∈ Finset.range (k+1), α (k - j) * β j
  a : ∀ k : ℕ, α (k+2) = (∑ j ∈ Finset.range (k+1), γ (k - j) * β j) / (H^2 * ((k:ℝ)+1) * ((k:ℝ)+2))
  b : ∀ k : ℕ, β (k+2) = (∑ j ∈ Finset.range (k+1), γ (k - j) * α j) / (H^2 * ((k:ℝ)+1) * ((k:ℝ)+2))

noncomputable def tailR (A H : ℝ) (N : ℕ) : ℝ :=
  A * H * (A/H)^(N+1) * ((N:ℝ) + 1 - N * (A/H)) / (1 - A/H)^2


section

theorem pw_summable_u (M ρ r : ℝ) (hr : 0 ≤ ρ * r) (hr1 : ρ * r < 1) :
    Summable (fun k : ℕ => M / r * ((k:ℝ) * (ρ*r)^k)) := by
  have h0 : ‖ρ * r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hr]; exact hr1
  have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 h0
  have h2 := h.mul_left (M / r)
  simpa using h2

theorem pw_bound {a : ℕ → ℝ} {M ρ r : ℝ} (hM : 0 ≤ M) (hρ : 0 < ρ) (hr : 0 < r)
    (ha : ∀ k : ℕ, |a k| ≤ M * ρ^k) (k : ℕ) {y : ℝ} (hy : |y| ≤ r) :
    ‖a k * ((k:ℝ) * y^(k-1))‖ ≤ M / r * ((k:ℝ) * (ρ*r)^k) := by
  rcases k with _ | n
  · simp
  · have h1 : |a (n+1)| ≤ M * ρ^(n+1) := ha (n+1)
    have h2 : |y|^n ≤ r^n := pow_le_pow_left₀ (abs_nonneg y) hy n
    have h3 : |((n+1 : ℕ) : ℝ)| = (n:ℝ) + 1 := by
      push_cast
      exact abs_of_nonneg (by positivity)
    have h4 : 0 ≤ M * ρ^(n+1) := by positivity
    have h5 : ‖a (n+1) * (((n+1 : ℕ) : ℝ) * y^(n+1-1))‖ = |a (n+1)| * (((n:ℝ)+1) * |y|^n) := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, h3, Nat.add_sub_cancel]
    rw [h5]
    have h6 : M / r * (((n+1 : ℕ) : ℝ) * (ρ*r)^(n+1)) = (M * ρ^(n+1)) * (((n:ℝ)+1) * r^n) := by
      push_cast
      field_simp
      ring
    rw [h6]
    have h7 : 0 ≤ ((n:ℝ)+1) * |y|^n := by positivity
    have h8 : ((n:ℝ)+1) * |y|^n ≤ ((n:ℝ)+1) * r^n :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    exact mul_le_mul h1 h8 h7 h4

theorem pw_summable_pt {a : ℕ → ℝ} {M ρ : ℝ} (hρ : 0 < ρ)
    (ha : ∀ k : ℕ, |a k| ≤ M * ρ^k) {s : ℝ} (hs : |s| * ρ < 1) :
    Summable (fun k : ℕ => a k * s^k) := by
  have hg : Summable (fun k : ℕ => M * (|s| * ρ)^k) :=
    (summable_geometric_of_lt_one (by positivity) hs).mul_left M
  refine Summable.of_norm_bounded hg ?_
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have h1 : |a k| ≤ M * ρ^k := ha k
  have h2 : 0 ≤ |s|^k := by positivity
  calc |a k| * |s|^k ≤ (M * ρ^k) * |s|^k := mul_le_mul_of_nonneg_right h1 h2
    _ = M * (|s| * ρ)^k := by rw [mul_pow]; ring

theorem pw_deriv_term (c : ℝ) (k : ℕ) (y : ℝ) :
    HasDerivAt (fun x : ℝ => c * x^k) (c * ((k:ℝ) * y^(k-1))) y :=
  (hasDerivAt_pow k y).const_mul c

theorem hasDerivAt_powser {a : ℕ → ℝ} {M ρ : ℝ} (hM : 0 ≤ M) (hρ : 0 < ρ)
    (ha : ∀ k : ℕ, |a k| ≤ M * ρ^k) {s : ℝ} (hs : |s| * ρ < 1) :
    HasDerivAt (fun x : ℝ => ∑' k : ℕ, a k * x^k) (∑' k : ℕ, ((k:ℝ)+1) * a (k+1) * s^k) s := by
  have hs' : |s| < 1 / ρ := by
    rw [lt_div_iff₀ hρ]; exact hs
  obtain ⟨r, hsr, hrρ⟩ : ∃ r : ℝ, |s| < r ∧ r < 1 / ρ := exists_between hs'
  have hr : 0 < r := lt_of_le_of_lt (abs_nonneg s) hsr
  have hr1 : ρ * r < 1 := by
    have := (lt_div_iff₀ hρ).mp hrρ
    linarith
  have hr0 : 0 ≤ ρ * r := by positivity
  have hu := pw_summable_u M ρ r hr0 hr1
  have hmem : s ∈ Set.Ioo (-r) r := by
    rw [Set.mem_Ioo]; exact abs_lt.mp hsr
  have hbd : ∀ (n : ℕ) (y : ℝ), y ∈ Set.Ioo (-r) r →
      ‖a n * ((n:ℝ) * y^(n-1))‖ ≤ M / r * ((n:ℝ) * (ρ*r)^n) := by
    intro n y hy
    exact pw_bound hM hρ hr ha n (abs_le.mpr ⟨hy.1.le, hy.2.le⟩)
  have hmain : HasDerivAt (fun x : ℝ => ∑' k : ℕ, a k * x^k)
      (∑' k : ℕ, a k * ((k:ℝ) * s^(k-1))) s :=
    hasDerivAt_tsum_of_isPreconnected (g := fun (k : ℕ) (x : ℝ) => a k * x^k)
      (g' := fun (k : ℕ) (x : ℝ) => a k * ((k:ℝ) * x^(k-1)))
      hu isOpen_Ioo isPreconnected_Ioo
      (fun n y _ => pw_deriv_term (a n) n y) hbd hmem (pw_summable_pt hρ ha hs) hmem
  have hsum : Summable (fun k : ℕ => a k * ((k:ℝ) * s^(k-1))) :=
    Summable.of_norm_bounded hu (fun k => hbd k s hmem)
  have heq : (∑' k : ℕ, a k * ((k:ℝ) * s^(k-1))) = ∑' k : ℕ, ((k:ℝ)+1) * a (k+1) * s^k := by
    rw [hsum.tsum_eq_zero_add]
    have h0 : a 0 * (((0:ℕ):ℝ) * s^(0-1)) = 0 := by simp
    rw [h0, zero_add]
    refine tsum_congr ?_
    intro k
    rw [Nat.add_sub_cancel]
    push_cast
    ring
  rw [← heq]
  exact hmain

end

section

theorem cf_sum (m : ℕ) :
    ∑ j ∈ Finset.range (m+1), (((m - j : ℕ) : ℝ) + 1) = ((m:ℝ)+1)*((m:ℝ)+2)/2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have h : ∀ j ∈ Finset.range (m+1),
        (((m + 1 - (j+1) : ℕ) : ℝ) + 1) = (((m - j : ℕ) : ℝ) + 1) := by
      intro j _
      rw [Nat.add_sub_add_right]
    rw [Finset.sum_congr rfl h, ih, Nat.sub_zero]
    push_cast
    ring

theorem cf_conv {A q : ℝ} (hA : 0 ≤ A) (hq : 0 ≤ q) (a b : ℕ → ℝ) (m : ℕ)
    (ha : ∀ i ≤ m, |a i| ≤ A * q^i) (hb : ∀ i ≤ m, |b i| ≤ A * q^i) :
    |∑ j ∈ Finset.range (m+1), a (m - j) * b j| ≤ ((m:ℝ)+1) * A^2 * q^m := by
  calc |∑ j ∈ Finset.range (m+1), a (m - j) * b j|
      ≤ ∑ j ∈ Finset.range (m+1), |a (m - j) * b j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (m+1), A^2 * q^m := by
        apply Finset.sum_le_sum
        intro j hj
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [abs_mul]
        have h1 := ha (m - j) (Nat.sub_le m j)
        have h2 := hb j hjm
        have h3 : q^m = q^(m-j) * q^j := by rw [← pow_add, Nat.sub_add_cancel hjm]
        have h4 : 0 ≤ A * q^(m-j) := by positivity
        calc |a (m-j)| * |b j| ≤ (A * q^(m-j)) * (A * q^j) :=
              mul_le_mul h1 h2 (abs_nonneg _) h4
          _ = A^2 * q^m := by rw [h3]; ring
    _ = ((m:ℝ)+1) * A^2 * q^m := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

theorem cf_conv2 {A q : ℝ} (hq : 0 ≤ q) (g b : ℕ → ℝ) (k : ℕ)
    (hg : ∀ i ≤ k, |g i| ≤ ((i:ℝ)+1) * A^2 * q^i) (hb : ∀ i ≤ k, |b i| ≤ A * q^i) :
    |∑ j ∈ Finset.range (k+1), g (k - j) * b j|
      ≤ A^3 * q^k * (((k:ℝ)+1)*((k:ℝ)+2)/2) := by
  calc |∑ j ∈ Finset.range (k+1), g (k - j) * b j|
      ≤ ∑ j ∈ Finset.range (k+1), |g (k - j) * b j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (k+1), (A^3 * q^k) * (((k - j : ℕ) : ℝ) + 1) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [abs_mul]
        have h1 := hg (k - j) (Nat.sub_le k j)
        have h2 := hb j hjk
        have h3 : q^k = q^(k-j) * q^j := by rw [← pow_add, Nat.sub_add_cancel hjk]
        have h4 : 0 ≤ (((k - j : ℕ) : ℝ) + 1) * A^2 * q^(k-j) := by positivity
        calc |g (k-j)| * |b j|
              ≤ ((((k - j : ℕ) : ℝ) + 1) * A^2 * q^(k-j)) * (A * q^j) :=
              mul_le_mul h1 h2 (abs_nonneg _) h4
          _ = (A^3 * q^k) * (((k - j : ℕ) : ℝ) + 1) := by rw [h3]; ring
    _ = A^3 * q^k * (((k:ℝ)+1)*((k:ℝ)+2)/2) := by
        rw [← Finset.mul_sum, cf_sum]

theorem cf_step {A H : ℝ} (hA : 0 < A) (hH : 0 < H) (g b : ℕ → ℝ) (k : ℕ)
    (hg : ∀ i ≤ k, |g i| ≤ ((i:ℝ)+1) * A^2 * (A/H)^i)
    (hb : ∀ i ≤ k, |b i| ≤ A * (A/H)^i) :
    |(∑ j ∈ Finset.range (k+1), g (k - j) * b j) / (H^2 * ((k:ℝ)+1) * ((k:ℝ)+2))|
      ≤ A * (A/H)^(k+2) := by
  have hD : 0 < H^2 * ((k:ℝ)+1) * ((k:ℝ)+2) := by positivity
  have h := cf_conv2 (div_pos hA hH).le g b k hg hb
  rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]
  refine le_trans h ?_
  have hq : (A/H)^(k+2) = (A/H)^k * (A^2 / H^2) := by rw [pow_add, div_pow A H 2]
  rw [hq]
  have hqk : 0 ≤ (A/H)^k := by positivity
  generalize (A/H)^k = Q at hqk ⊢
  have hH2 : H^2 ≠ 0 := by positivity
  have e : A * (Q * (A^2 / H^2)) * (H^2 * ((k:ℝ)+1) * ((k:ℝ)+2))
      = A^3 * Q * (((k:ℝ)+1) * ((k:ℝ)+2)) := by
    have e1 : A^2 / H^2 * H^2 = A^2 := div_mul_cancel₀ _ hH2
    calc A * (Q * (A^2 / H^2)) * (H^2 * ((k:ℝ)+1) * ((k:ℝ)+2))
        = A * Q * (A^2 / H^2 * H^2) * (((k:ℝ)+1) * ((k:ℝ)+2)) := by ring
      _ = A^3 * Q * (((k:ℝ)+1) * ((k:ℝ)+2)) := by rw [e1]; ring
  rw [e]
  have hp : 0 ≤ A^3 * Q * (((k:ℝ)+1) * ((k:ℝ)+2)) := by positivity
  linarith

theorem coef_bound {A H u0 u1 v0 v1 : ℝ} {α β γ : ℕ → ℝ} (hc : IsCoef H u0 u1 v0 v1 α β γ)
    (hA : 0 < A) (hAH : A < H) (hu0 : |u0| ≤ A) (hv0 : |v0| ≤ A)
    (hu1 : |u1| ≤ A^2) (hv1 : |v1| ≤ A^2) :
    ∀ k : ℕ, |α k| ≤ A * (A/H)^k ∧ |β k| ≤ A * (A/H)^k := by
  have hH : 0 < H := lt_trans hA hAH
  have h0a : |α 0| ≤ A * (A/H)^0 := by rw [hc.a0, pow_zero, mul_one]; exact hu0
  have h0b : |β 0| ≤ A * (A/H)^0 := by rw [hc.b0, pow_zero, mul_one]; exact hv0
  have e1 : A * (A/H)^1 = A^2 / H := by rw [pow_one]; ring
  have h1a : |α 1| ≤ A * (A/H)^1 := by
    rw [hc.a1, e1, abs_div, abs_of_pos hH]
    exact div_le_div_of_nonneg_right hu1 hH.le
  have h1b : |β 1| ≤ A * (A/H)^1 := by
    rw [hc.b1, e1, abs_div, abs_of_pos hH]
    exact div_le_div_of_nonneg_right hv1 hH.le
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | k
    · exact ⟨h0a, h0b⟩
    · exact ⟨h1a, h1b⟩
    · have ha : ∀ i ≤ k, |α i| ≤ A * (A/H)^i := fun i hi => (ih i (by omega)).1
      have hb : ∀ i ≤ k, |β i| ≤ A * (A/H)^i := fun i hi => (ih i (by omega)).2
      have hg : ∀ i ≤ k, |γ i| ≤ ((i:ℝ)+1) * A^2 * (A/H)^i := by
        intro i hi
        rw [hc.c i]
        exact cf_conv hA.le (div_pos hA hH).le α β i
          (fun m hm => ha m (le_trans hm hi)) (fun m hm => hb m (le_trans hm hi))
      constructor
      · rw [hc.a k]
        exact cf_step hA hH γ β k hg hb
      · rw [hc.b k]
        exact cf_step hA hH γ α k hg ha

/-- One step of the coefficient recursion, from guarded earlier values. -/
noncomputable def cf_next (H : ℝ) (k : ℕ) (a b : ℕ → ℝ) : ℝ × ℝ :=
  ((∑ j ∈ Finset.range (k+1),
      (∑ i ∈ Finset.range (k - j + 1), a (k - j - i) * b i) * b j)
      / (H^2 * ((k:ℝ)+1) * ((k:ℝ)+2)),
   (∑ j ∈ Finset.range (k+1),
      (∑ i ∈ Finset.range (k - j + 1), a (k - j - i) * b i) * a j)
      / (H^2 * ((k:ℝ)+1) * ((k:ℝ)+2)))

theorem cf_next_congr (H : ℝ) (k : ℕ) (a b a' b' : ℕ → ℝ)
    (ha : ∀ j ≤ k, a j = a' j) (hb : ∀ j ≤ k, b j = b' j) :
    cf_next H k a b = cf_next H k a' b' := by
  have hin : ∀ j ∈ Finset.range (k+1),
      (∑ i ∈ Finset.range (k - j + 1), a (k - j - i) * b i)
        = ∑ i ∈ Finset.range (k - j + 1), a' (k - j - i) * b' i := by
    intro j _
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ k - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [ha (k - j - i) (by omega), hb i (by omega)]
  have h1 : (∑ j ∈ Finset.range (k+1),
      (∑ i ∈ Finset.range (k - j + 1), a (k - j - i) * b i) * b j)
      = ∑ j ∈ Finset.range (k+1),
      (∑ i ∈ Finset.range (k - j + 1), a' (k - j - i) * b' i) * b' j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hin j hj, hb j hj']
  have h2 : (∑ j ∈ Finset.range (k+1),
      (∑ i ∈ Finset.range (k - j + 1), a (k - j - i) * b i) * a j)
      = ∑ j ∈ Finset.range (k+1),
      (∑ i ∈ Finset.range (k - j + 1), a' (k - j - i) * b' i) * a' j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hin j hj, ha j hj']
  unfold cf_next
  rw [h1, h2]

noncomputable def cf_seq (H u0 u1 v0 v1 : ℝ) : ℕ → ℝ × ℝ
  | 0 => (u0, v0)
  | 1 => (u1 / H, v1 / H)
  | (k+2) =>
      cf_next H k
        (fun j => if _h : j < k + 2 then (cf_seq H u0 u1 v0 v1 j).1 else 0)
        (fun j => if _h : j < k + 2 then (cf_seq H u0 u1 v0 v1 j).2 else 0)
  decreasing_by all_goals assumption

theorem cf_seq_succ (H u0 u1 v0 v1 : ℝ) (k : ℕ) :
    cf_seq H u0 u1 v0 v1 (k+2) = cf_next H k (fun j => (cf_seq H u0 u1 v0 v1 j).1)
      (fun j => (cf_seq H u0 u1 v0 v1 j).2) := by
  rw [cf_seq]
  apply cf_next_congr
  · intro j hj
    exact dite_eq_left (by omega)
  · intro j hj
    exact dite_eq_left (by omega)

theorem exists_isCoef (H u0 u1 v0 v1 : ℝ) : ∃ α β γ : ℕ → ℝ, IsCoef H u0 u1 v0 v1 α β γ := by
  refine ⟨fun k => (cf_seq H u0 u1 v0 v1 k).1, fun k => (cf_seq H u0 u1 v0 v1 k).2,
    fun k => ∑ j ∈ Finset.range (k+1),
      (cf_seq H u0 u1 v0 v1 (k - j)).1 * (cf_seq H u0 u1 v0 v1 j).2, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (cf_seq H u0 u1 v0 v1 0).1 = u0
    rw [cf_seq]
  · show (cf_seq H u0 u1 v0 v1 1).1 = u1 / H
    rw [cf_seq]
  · show (cf_seq H u0 u1 v0 v1 0).2 = v0
    rw [cf_seq]
  · show (cf_seq H u0 u1 v0 v1 1).2 = v1 / H
    rw [cf_seq]
  · intro k
    rfl
  · intro k
    show (cf_seq H u0 u1 v0 v1 (k+2)).1 = _
    rw [cf_seq_succ]
    rfl
  · intro k
    show (cf_seq H u0 u1 v0 v1 (k+2)).2 = _
    rw [cf_seq_succ]
    rfl

end

section

theorem ser_kpow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (k : ℕ) :
    ((k:ℝ)+1) * x^k * (1 - x) ≤ 1 := by
  have h : ((k:ℝ)+1) * x^k * (1 - x) ≤ 1 - x^(k+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hxk : x^(k+1) ≤ 1 := pow_le_one₀ hx0 hx1.le
      have hxk0 : 0 ≤ x^(k+1) := pow_nonneg hx0 _
      push_cast
      have e : ((k:ℝ)+1+1) * x^(k+1) * (1-x)
          = x * (((k:ℝ)+1) * x^k * (1-x)) + x^(k+1) * (1-x) := by ring
      rw [e]
      have h1 : x * (((k:ℝ)+1) * x^k * (1-x)) ≤ x * (1 - x^(k+1)) :=
        mul_le_mul_of_nonneg_left ih hx0
      have e2 : x^(k+1+1) = x * x^(k+1) := by ring
      rw [e2]
      nlinarith [mul_nonneg (sub_nonneg.2 hxk) (sub_nonneg.2 hx1.le)]
  have h2 : 0 ≤ x^(k+1) := pow_nonneg hx0 _
  linarith

theorem ser_shift_bound {a : ℕ → ℝ} {M ρ s : ℝ} (hM : 0 ≤ M) (hρ : 0 < ρ)
    (ha : ∀ k : ℕ, |a k| ≤ M * ρ^k) (hs : |s| * ρ < 1) :
    ∃ M' ρ' : ℝ, 0 ≤ M' ∧ 0 < ρ' ∧ |s| * ρ' < 1 ∧
      ∀ k : ℕ, |((k:ℝ)+1) * a (k+1)| ≤ M' * ρ'^k := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = |s| * ρ := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; exact mul_nonneg (abs_nonneg s) hρ.le
  have ht1 : t < 1 := by rw [ht]; exact hs
  have h1t : 0 < 1 + t := by linarith
  have h1t' : 0 < 1 - t := by linarith
  refine ⟨M * ρ * (2 / (1 - t)), 2 * ρ / (1 + t), ?_, ?_, ?_, ?_⟩
  · positivity
  · positivity
  · have e : |s| * (2 * ρ / (1 + t)) = 2 * t / (1 + t) := by rw [ht]; ring
    rw [e, div_lt_one h1t]; linarith
  · intro k
    have hx0 : 0 ≤ (1 + t)/2 := by positivity
    have hx1 : (1+t)/2 < 1 := by linarith
    have key := ser_kpow hx0 hx1 k
    have hk0 : (0:ℝ) ≤ (k:ℝ)+1 := by positivity
    rw [abs_mul, abs_of_nonneg hk0]
    have h1 : ((k:ℝ)+1) * |a (k+1)| ≤ ((k:ℝ)+1) * (M * ρ^(k+1)) :=
      mul_le_mul_of_nonneg_left (ha (k+1)) hk0
    refine h1.trans ?_
    have e : (2 * ρ / (1 + t))^k * ((1+t)/2)^k = ρ^k := by
      rw [← mul_pow]; congr 1; field_simp
    have hpos : 0 < (2 * ρ / (1 + t))^k := by positivity
    have h2 : ((k:ℝ)+1) * ρ^k ≤ (2 / (1 - t)) * (2 * ρ / (1 + t))^k := by
      rw [← e]
      have h1x : 1 - (1+t)/2 = (1 - t)/2 := by ring
      rw [h1x] at key
      rw [div_mul_eq_mul_div, le_div_iff₀ h1t']
      have h3 := mul_le_mul_of_nonneg_left key hpos.le
      nlinarith [h3]
    have hMρ : 0 ≤ M * ρ := mul_nonneg hM hρ.le
    calc ((k:ℝ)+1) * (M * ρ^(k+1)) = M * ρ * (((k:ℝ)+1) * ρ^k) := by ring
      _ ≤ M * ρ * ((2 / (1 - t)) * (2 * ρ / (1 + t))^k) :=
          mul_le_mul_of_nonneg_left h2 hMρ
      _ = M * ρ * (2 / (1 - t)) * (2 * ρ / (1 + t))^k := by ring

theorem ser_summable {a : ℕ → ℝ} {M ρ x : ℝ} (hρ : 0 ≤ ρ)
    (ha : ∀ k : ℕ, |a k| ≤ M * ρ^k) (hx : |x| * ρ < 1) :
    Summable (fun k : ℕ => ‖a k * x^k‖) := by
  have hg : Summable (fun k : ℕ => M * (|x| * ρ)^k) :=
    (summable_geometric_of_lt_one (mul_nonneg (abs_nonneg x) hρ) hx).mul_left M
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_) hg
  rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_pow]
  calc |a k| * |x|^k ≤ M * ρ^k * |x|^k :=
        mul_le_mul_of_nonneg_right (ha k) (pow_nonneg (abs_nonneg x) k)
    _ = M * (|x|^k * ρ^k) := by ring

theorem ser_cauchy {a b : ℕ → ℝ} {x : ℝ} (ha : Summable (fun k : ℕ => ‖a k * x^k‖))
    (hb : Summable (fun k : ℕ => ‖b k * x^k‖)) :
    Summable (fun n : ℕ => ‖(∑ j ∈ Finset.range (n+1), a (n-j) * b j) * x^n‖) ∧
    ∑' n : ℕ, (∑ j ∈ Finset.range (n+1), a (n-j) * b j) * x^n
      = (∑' k : ℕ, b k * x^k) * (∑' k : ℕ, a k * x^k) := by
  have e : ∀ n : ℕ, (∑ j ∈ Finset.range (n+1), a (n-j) * b j) * x^n =
      ∑ j ∈ Finset.range (n+1), (b j * x^j) * (a (n-j) * x^(n-j)) := by
    intro n
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have e1 : x^n = x^j * x^(n-j) := by
      rw [← pow_add]; congr 1; omega
    rw [e1]; ring
  constructor
  · have h := summable_norm_sum_mul_range_of_summable_norm
      (f := fun j : ℕ => b j * x^j) (g := fun j : ℕ => a j * x^j) hb ha
    refine h.congr (fun n => ?_)
    rw [e n]
  · rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
      (f := fun j : ℕ => b j * x^j) (g := fun j : ℕ => a j * x^j) hb ha]
    exact tsum_congr e

theorem ser_tail_gen {d w : ℕ → ℝ} {S : ℝ} (n : ℕ) (hd : ∀ k, |d k| ≤ w k)
    (hw : HasSum (fun k => w (k + n)) S) :
    Summable d ∧ |∑' k, d k - ∑ k ∈ Finset.range n, d k| ≤ S := by
  have hd' : ∀ k : ℕ, ‖d (k + n)‖ ≤ w (k + n) := fun k => by
    rw [Real.norm_eq_abs]; exact hd (k + n)
  have hs : Summable (fun k => d (k + n)) :=
    Summable.of_norm_bounded hw.summable hd'
  have hs' : Summable d := (summable_nat_add_iff n).1 hs
  refine ⟨hs', ?_⟩
  have h1 := hs'.sum_add_tsum_nat_add n
  have e : ∑' k, d k - ∑ k ∈ Finset.range n, d k = ∑' k, d (k + n) := by linarith
  rw [e, ← Real.norm_eq_abs]
  exact tsum_of_norm_bounded hw hd'

theorem ser_geo_tail {A q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    HasSum (fun k : ℕ => A * q^(k + n)) (A * q^n / (1 - q)) := by
  have h := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (A * q^n)
  convert h using 1
  · ext k; ring
  · rw [div_eq_mul_inv]

theorem ser_geo_tail1 {A q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    HasSum (fun k : ℕ => ((k + n : ℕ) : ℝ) * (A * q^(k + n)))
      (A * q^n * (q + n * (1 - q)) / (1 - q)^2) := by
  have h1 : HasSum (fun k : ℕ => (k:ℝ) * q^k) (q / (1-q)^2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one
      (by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1)
  have h0 := hasSum_geometric_of_lt_one hq0 hq1
  have h := (h1.add (h0.mul_left (n:ℝ))).mul_left (A * q^n)
  convert h using 1
  · ext k; push_cast; ring
  · have h1q : (1 - q) ≠ 0 := by linarith
    field_simp


theorem ser_pair {A H : ℝ} {a b c : ℕ → ℝ} (hA : 0 < A) (hAH : A < H)
    (ha : ∀ k : ℕ, |a k| ≤ A * (A/H)^k) (hb : ∀ k : ℕ, |b k| ≤ A * (A/H)^k)
    (hc : ∀ k : ℕ, c k = ∑ j ∈ Finset.range (k+1), a (k-j) * b j)
    (hr : ∀ k : ℕ, a (k+2) = (∑ j ∈ Finset.range (k+1), c (k-j) * b j)
        / (H^2 * ((k:ℝ)+1) * ((k:ℝ)+2)))
    {τ : ℝ} (hτ : |τ| < 1/A) :
    HasDerivAt (fun t : ℝ => ∑' k : ℕ, a k * (H*t)^k)
      (H * ∑' k : ℕ, ((k:ℝ)+1) * a (k+1) * (H*τ)^k) τ ∧
    HasDerivAt (fun t : ℝ => H * ∑' k : ℕ, ((k:ℝ)+1) * a (k+1) * (H*t)^k)
      ((∑' k : ℕ, b k * (H*τ)^k)^2 * (∑' k : ℕ, a k * (H*τ)^k)) τ := by
  have hH : 0 < H := hA.trans hAH
  have hq : 0 < A/H := div_pos hA hH
  have hs : |H*τ| * (A/H) < 1 := by
    rw [abs_mul, abs_of_pos hH]
    have e : H * |τ| * (A/H) = |τ| * A := by field_simp
    rw [e]
    rwa [lt_div_iff₀ hA] at hτ
  have hlin : HasDerivAt (fun t : ℝ => H * t) H τ := by
    simpa using (hasDerivAt_id τ).const_mul H
  have d1 := hasDerivAt_powser hA.le hq ha hs
  obtain ⟨M', ρ', hM', hρ', hs', ha'⟩ := ser_shift_bound hA.le hq ha hs
  have d2 := hasDerivAt_powser (a := fun k : ℕ => ((k:ℝ)+1) * a (k+1)) hM' hρ' ha' hs'
  have sa := ser_summable hq.le ha hs
  have sb := ser_summable hq.le hb hs
  obtain ⟨sc0, ec⟩ := ser_cauchy sa sb
  have sc : Summable (fun k : ℕ => ‖c k * (H*τ)^k‖) := by
    refine sc0.congr (fun n => ?_)
    rw [hc n]
  have ec' : ∑' n : ℕ, c n * (H*τ)^n
      = (∑' k : ℕ, b k * (H*τ)^k) * (∑' k : ℕ, a k * (H*τ)^k) := by
    rw [← ec]; exact tsum_congr (fun n => by rw [hc n])
  obtain ⟨_, ed⟩ := ser_cauchy sc sb
  constructor
  · have h := HasDerivAt.comp τ d1 hlin
    rw [mul_comm]
    exact h
  · have h2 := (HasDerivAt.comp τ d2 hlin).const_mul H
    have ev : H * ((∑' k : ℕ, ((k:ℝ)+1) * ((((k+1 : ℕ):ℝ)+1) * a (k+1+1)) * (H*τ)^k) * H)
        = (∑' k : ℕ, b k * (H*τ)^k)^2 * (∑' k : ℕ, a k * (H*τ)^k) := by
      have e1 : H * ((∑' k : ℕ, ((k:ℝ)+1) * ((((k+1 : ℕ):ℝ)+1) * a (k+1+1)) * (H*τ)^k) * H)
          = ∑' k : ℕ, (H * H) * (((k:ℝ)+1) * ((((k+1 : ℕ):ℝ)+1) * a (k+1+1)) * (H*τ)^k) := by
        rw [tsum_mul_left]; ring
      have e2 : (∑' k : ℕ, b k * (H*τ)^k)^2 * (∑' k : ℕ, a k * (H*τ)^k)
          = (∑' k : ℕ, b k * (H*τ)^k) *
            ((∑' k : ℕ, b k * (H*τ)^k) * (∑' k : ℕ, a k * (H*τ)^k)) := by ring
      rw [e1, e2, ← ec', ← ed]
      refine tsum_congr (fun k => ?_)
      have hk : a (k+1+1) = (∑ j ∈ Finset.range (k+1), c (k-j) * b j)
        / (H^2 * ((k:ℝ)+1) * ((k:ℝ)+2)) := hr k
      have hk1 : (0:ℝ) < (k:ℝ)+1 := by positivity
      have hk2 : (0:ℝ) < (k:ℝ)+2 := by positivity
      have hden : H^2 * ((k:ℝ)+1) * ((k:ℝ)+2) ≠ 0 := by positivity
      rw [eq_div_iff hden] at hk
      rw [← hk]; push_cast; ring
    exact h2.congr_deriv ev

theorem ser_vals {A H : ℝ} {a : ℕ → ℝ} (hA : 0 < A) (hAH : A < H) (hH : 1 ≤ H)
    (ha : ∀ k : ℕ, |a k| ≤ A * (A/H)^k) (N : ℕ) :
    |(∑' k : ℕ, a k * (H*(1/H))^k) - ∑ k ∈ Finset.range (N+1), a k| ≤ tailR A H N ∧
    |(H * ∑' k : ℕ, ((k:ℝ)+1) * a (k+1) * (H*(1/H))^k)
        - H * ∑ k ∈ Finset.range (N+1), (k:ℝ) * a k| ≤ tailR A H N := by
  have hH0 : 0 < H := hA.trans hAH
  have hq0 : 0 < A/H := div_pos hA hH0
  have hq1 : A/H < 1 := (div_lt_one hH0).2 hAH
  have htail0 : tailR A H N
      = A * H * (A/H)^(N+1) * ((N:ℝ) + 1 - N * (A/H)) / (1 - A/H)^2 := rfl
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = A/H := ⟨_, rfl⟩
  rw [← hq] at hq0 hq1 ha htail0
  have h1q : 0 < 1 - q := by linarith
  have hone : H * (1/H) = 1 := by field_simp
  have hNq : 0 ≤ (N:ℝ) * (1 - q) := mul_nonneg (Nat.cast_nonneg N) h1q.le
  have htail : tailR A H N
      = H * (A * q^(N+1) * (q + ((N+1 : ℕ):ℝ) * (1 - q)) / (1 - q)^2) := by
    rw [htail0]; push_cast; ring
  constructor
  · obtain ⟨_, h2⟩ := ser_tail_gen (d := a) (w := fun k : ℕ => A * q^k) (N+1) ha
      (ser_geo_tail hq0.le hq1 (N+1))
    have e : ∑' k : ℕ, a k * (H*(1/H))^k = ∑' k : ℕ, a k := by
      refine tsum_congr (fun k => ?_); rw [hone, one_pow, mul_one]
    rw [e]
    refine h2.trans ?_
    have hB : 0 ≤ A * q^(N+1) / (1 - q) := by positivity
    have hF : 1 ≤ (q + ((N+1 : ℕ):ℝ) * (1 - q)) / (1 - q) := by
      rw [le_div_iff₀ h1q]; push_cast; nlinarith
    rw [htail]
    calc A * q^(N+1) / (1 - q) = 1 * (A * q^(N+1) / (1 - q) * 1) := by ring
      _ ≤ H * (A * q^(N+1) / (1 - q) * ((q + ((N+1 : ℕ):ℝ) * (1 - q)) / (1 - q))) :=
          mul_le_mul hH (mul_le_mul_of_nonneg_left hF hB) (by positivity) (by positivity)
      _ = H * (A * q^(N+1) * (q + ((N+1 : ℕ):ℝ) * (1 - q)) / (1 - q)^2) := by
          have h1q' : (1 - q) ≠ 0 := h1q.ne'
          field_simp
  · have hd : ∀ k : ℕ, |(k:ℝ) * a k| ≤ (k:ℝ) * (A * q^k) := fun k => by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
      exact mul_le_mul_of_nonneg_left (ha k) (Nat.cast_nonneg k)
    obtain ⟨h1, h2⟩ := ser_tail_gen (d := fun k : ℕ => (k:ℝ) * a k)
      (w := fun k : ℕ => (k:ℝ) * (A * q^k)) (N+1) hd (ser_geo_tail1 hq0.le hq1 (N+1))
    have e0 : ∑' k : ℕ, (k:ℝ) * a k = ∑' k : ℕ, ((k:ℝ)+1) * a (k+1) := by
      have h3 := h1.tsum_eq_zero_add
      simpa using h3
    have e : ∑' k : ℕ, ((k:ℝ)+1) * a (k+1) * (H*(1/H))^k = ∑' k : ℕ, (k:ℝ) * a k := by
      rw [e0]
      refine tsum_congr (fun k => ?_); rw [hone, one_pow, mul_one]
    rw [e, ← mul_sub, abs_mul, abs_of_pos hH0, htail]
    exact mul_le_mul_of_nonneg_left h2 hH0.le

theorem series_step {A H u0 u1 v0 v1 : ℝ} {α β γ : ℕ → ℝ} (hc : IsCoef H u0 u1 v0 v1 α β γ)
    (hA : 0 < A) (hAH : A < H) (hH : 1 ≤ H)
    (hb : ∀ k : ℕ, |α k| ≤ A * (A/H)^k ∧ |β k| ≤ A * (A/H)^k) :
    ∃ U U1 V V1 : ℝ → ℝ,
      (∀ τ : ℝ, |τ| < 1/A → HasDerivAt U (U1 τ) τ ∧ HasDerivAt U1 (V τ ^ 2 * U τ) τ ∧
          HasDerivAt V (V1 τ) τ ∧ HasDerivAt V1 (U τ ^ 2 * V τ) τ) ∧
      U 0 = u0 ∧ U1 0 = u1 ∧ V 0 = v0 ∧ V1 0 = v1 ∧
      ∀ N : ℕ,
        |U (1/H) - ∑ k ∈ Finset.range (N+1), α k| ≤ tailR A H N ∧
        |U1 (1/H) - H * ∑ k ∈ Finset.range (N+1), (k:ℝ) * α k| ≤ tailR A H N ∧
        |V (1/H) - ∑ k ∈ Finset.range (N+1), β k| ≤ tailR A H N ∧
        |V1 (1/H) - H * ∑ k ∈ Finset.range (N+1), (k:ℝ) * β k| ≤ tailR A H N := by
  have hH0 : 0 < H := hA.trans hAH
  have hbα : ∀ k : ℕ, |α k| ≤ A * (A/H)^k := fun k => (hb k).1
  have hbβ : ∀ k : ℕ, |β k| ≤ A * (A/H)^k := fun k => (hb k).2
  have hc' : ∀ k : ℕ, γ k = ∑ j ∈ Finset.range (k+1), β (k-j) * α j := by
    intro k
    rw [hc.c k, ← Finset.sum_range_reflect (fun j => β (k - j) * α j) (k+1)]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have e1 : k + 1 - 1 - j = k - j := by omega
    have e2 : k - (k - j) = j := by omega
    show α (k - j) * β j = β (k - (k + 1 - 1 - j)) * α (k + 1 - 1 - j)
    rw [e1, e2, mul_comm]
  refine ⟨fun τ => ∑' k : ℕ, α k * (H*τ)^k,
    fun τ => H * ∑' k : ℕ, ((k:ℝ)+1) * α (k+1) * (H*τ)^k,
    fun τ => ∑' k : ℕ, β k * (H*τ)^k,
    fun τ => H * ∑' k : ℕ, ((k:ℝ)+1) * β (k+1) * (H*τ)^k, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ hτ
    obtain ⟨h1, h2⟩ := ser_pair hA hAH hbα hbβ hc.c hc.a hτ
    obtain ⟨h3, h4⟩ := ser_pair hA hAH hbβ hbα hc' hc.b hτ
    exact ⟨h1, h2, h3, h4⟩
  · show ∑' k : ℕ, α k * (H*0)^k = u0
    rw [tsum_eq_single 0 (fun k hk => by rw [mul_zero, zero_pow hk, mul_zero])]
    rw [pow_zero, mul_one, hc.a0]
  · show H * ∑' k : ℕ, ((k:ℝ)+1) * α (k+1) * (H*0)^k = u1
    rw [tsum_eq_single 0 (fun k hk => by rw [mul_zero, zero_pow hk, mul_zero])]
    rw [pow_zero, mul_one, Nat.cast_zero, zero_add, one_mul, hc.a1]
    field_simp
  · show ∑' k : ℕ, β k * (H*0)^k = v0
    rw [tsum_eq_single 0 (fun k hk => by rw [mul_zero, zero_pow hk, mul_zero])]
    rw [pow_zero, mul_one, hc.b0]
  · show H * ∑' k : ℕ, ((k:ℝ)+1) * β (k+1) * (H*0)^k = v1
    rw [tsum_eq_single 0 (fun k hk => by rw [mul_zero, zero_pow hk, mul_zero])]
    rw [pow_zero, mul_one, Nat.cast_zero, zero_add, one_mul, hc.b1]
    field_simp
  · intro N
    obtain ⟨h1, h2⟩ := ser_vals hA hAH hH hbα N
    obtain ⟨h3, h4⟩ := ser_vals hA hAH hH hbβ N
    exact ⟨h1, h2, h3, h4⟩

end

end GeoShootAux
