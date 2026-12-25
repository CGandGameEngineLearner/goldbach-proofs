import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

private def T_c (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

private def V_c (k x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T_c y) k

private lemma V_c_add (a b x : ℕ) : V_c (a + b) x = V_c b (V_c a x) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change T_c (V_c (a + b) x) = T_c (V_c b (V_c a x))
    rw [ih]

private def J_c (t x : ℕ) : ℕ := ((Finset.range t).filter (fun i => V_c i x % 2 = 1)).card

private lemma J_c_succ (n x : ℕ) :
    J_c (n + 1) x = J_c n x + if V_c n x % 2 = 1 then 1 else 0 := by
  dsimp only [J_c]
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

private lemma J_c_add (a b x : ℕ) : J_c (a + b) x = J_c a x + J_c b (V_c a x) := by
  induction b with
  | zero => simp [J_c]
  | succ b ih =>
    rw [← Nat.add_assoc, J_c_succ (a + b) x, J_c_succ b (V_c a x), ih, V_c_add]
    omega

private noncomputable def d_c (j x : ℕ) : ℝ := (3 : ℝ) ^ J_c j x / (2 : ℝ) ^ j

private lemma d_c_pos (j x : ℕ) : 0 < d_c j x := by
  dsimp only [d_c]; positivity

private lemma d_c_zero (x : ℕ) : d_c 0 x = 1 := by
  simp [d_c, J_c]

private lemma d_c_succ_even (r x : ℕ) (he : V_c r x % 2 = 0) :
    d_c (r + 1) x = d_c r x / 2 := by
  dsimp only [d_c]
  rw [J_c_succ, if_neg (by omega), add_zero, pow_succ]
  ring

private lemma d_c_succ_odd (r x : ℕ) (ho : V_c r x % 2 = 1) :
    d_c (r + 1) x = (3 / 2 : ℝ) * d_c r x := by
  dsimp only [d_c]
  rw [J_c_succ, if_pos ho, pow_succ, pow_succ]
  ring

private lemma d_c_succ_ge_half (r x : ℕ) : d_c r x / 2 ≤ d_c (r + 1) x := by
  by_cases h : V_c r x % 2 = 0
  · rw [d_c_succ_even r x h]
  · rw [d_c_succ_odd r x (by omega)]
    have hp := d_c_pos r x
    linarith only [hp]

private lemma stopping_error_bounds (x j : ℕ) (z : ℝ) (hz : 0 < z)
    (hge : ∀ r < j, z ≤ d_c r x) (hlt : d_c j x < z) :
    0 ≤ (V_c j x : ℝ) - d_c j x * (x : ℝ) ∧
      (V_c j x : ℝ) - d_c j x * (x : ℝ) ≤ (j : ℝ) / 2 := by
  let e : ℕ → ℝ := fun r => (V_c r x : ℝ) - d_c r x * (x : ℝ)
  have he_nn : ∀ r : ℕ, 0 ≤ e r := by
    intro r
    induction r with
    | zero => simp [e, V_c, d_c_zero]
    | succ r ih =>
      dsimp only [e] at ih ⊢
      have hV : V_c (r + 1) x = T_c (V_c r x) := rfl
      rw [hV]
      by_cases h : V_c r x % 2 = 0
      · have hT : (T_c (V_c r x) : ℝ) = (V_c r x : ℝ) / 2 := by
          have h2 : 2 * T_c (V_c r x) = V_c r x := by simp [T_c, h]; omega
          have h2R : (2 : ℝ) * (T_c (V_c r x) : ℝ) = (V_c r x : ℝ) := by exact_mod_cast h2
          linarith only [h2R]
        rw [hT, d_c_succ_even r x h]
        linarith only [ih]
      · have hT : (T_c (V_c r x) : ℝ) = (3 * (V_c r x : ℝ) + 1) / 2 := by
          have h2 : 2 * T_c (V_c r x) = 3 * V_c r x + 1 := by simp [T_c, h]; omega
          have h2R : (2 : ℝ) * (T_c (V_c r x) : ℝ) = 3 * (V_c r x : ℝ) + 1 := by exact_mod_cast h2
          linarith only [h2R]
        rw [hT, d_c_succ_odd r x (by omega)]
        linarith only [ih]
  have hratio : ∀ r ≤ j, e r / d_c r x ≤ (r : ℝ) / (2 * z) := by
    intro r
    induction r with
    | zero =>
      intro _
      simp [e, V_c, d_c_zero]
    | succ r ih =>
      intro hrj
      have ihr := ih (by omega)
      have hdr : 0 < d_c r x := d_c_pos r x
      by_cases h : V_c r x % 2 = 0
      · have hT : (V_c (r + 1) x : ℝ) = (V_c r x : ℝ) / 2 := by
          have h2 : 2 * V_c (r + 1) x = V_c r x := by change 2 * T_c (V_c r x) = _; simp [T_c, h]; omega
          have h2R : (2 : ℝ) * (V_c (r + 1) x : ℝ) = (V_c r x : ℝ) := by exact_mod_cast h2
          linarith only [h2R]
        have heq : e (r + 1) / d_c (r + 1) x = e r / d_c r x := by
          dsimp only [e]
          rw [hT, d_c_succ_even r x h]
          have hne : d_c r x ≠ 0 := ne_of_gt hdr
          field_simp
        rw [heq]
        have hstep : (r : ℝ) / (2 * z) ≤ ((r + 1 : ℕ) : ℝ) / (2 * z) := by
          apply div_le_div_of_nonneg_right _ (by linarith only [hz])
          push_cast; linarith
        linarith only [ihr, hstep]
      · have ho : V_c r x % 2 = 1 := by omega
        have hT : (V_c (r + 1) x : ℝ) = (3 * (V_c r x : ℝ) + 1) / 2 := by
          have h2 : 2 * V_c (r + 1) x = 3 * V_c r x + 1 := by change 2 * T_c (V_c r x) = _; simp [T_c, h]; omega
          have h2R : (2 : ℝ) * (V_c (r + 1) x : ℝ) = 3 * (V_c r x : ℝ) + 1 := by exact_mod_cast h2
          linarith only [h2R]
        have hlt_j : r + 1 < j := by
          by_contra hnot
          have heq_j : r + 1 = j := by omega
          have hr_ge : z ≤ d_c r x := hge r (by omega)
          have hdj : d_c j x = (3 / 2 : ℝ) * d_c r x := by rw [← heq_j]; exact d_c_succ_odd r x ho
          linarith only [hr_ge, hdj, hlt, hz]
        have hd_next_ge : z ≤ d_c (r + 1) x := hge (r + 1) hlt_j
        have hd_next_pos : 0 < d_c (r + 1) x := d_c_pos (r + 1) x
        have heq : e (r + 1) / d_c (r + 1) x = e r / d_c r x + 1 / (2 * d_c (r + 1) x) := by
          dsimp only [e]
          rw [hT, d_c_succ_odd r x ho]
          have hne : d_c r x ≠ 0 := ne_of_gt hdr
          field_simp; ring
        have hinv : 1 / (2 * d_c (r + 1) x) ≤ 1 / (2 * z) :=
          div_le_div_of_nonneg_left (by norm_num) (by linarith only [hz]) (by linarith only [hd_next_ge])
        rw [heq]
        have hadd : (r : ℝ) / (2 * z) + 1 / (2 * z) = ((r + 1 : ℕ) : ℝ) / (2 * z) := by
          push_cast; ring
        linarith only [ihr, hinv, hadd]
  refine ⟨he_nn j, ?_⟩
  have h1 := hratio j le_rfl
  have hdj_pos : 0 < d_c j x := d_c_pos j x
  have h2 : e j ≤ ((j : ℝ) / (2 * z)) * d_c j x := (div_le_iff₀ hdj_pos).mp h1
  have h3 : ((j : ℝ) / (2 * z)) * d_c j x ≤ ((j : ℝ) / (2 * z)) * z :=
    mul_le_mul_of_nonneg_left (le_of_lt hlt) (by positivity)
  have h4 : ((j : ℝ) / (2 * z)) * z = (j : ℝ) / 2 := by
    have hne : z ≠ 0 := ne_of_gt hz
    field_simp
  linarith only [h2, h3, h4]

private lemma unique_J_of_band (j x₁ x₂ : ℕ) (z : ℝ) (hz : 0 < z)
    (h1_lo : z / 2 ≤ d_c j x₁) (h1_hi : d_c j x₁ < z)
    (h2_lo : z / 2 ≤ d_c j x₂) (h2_hi : d_c j x₂ < z) :
    J_c j x₁ = J_c j x₂ := by
  have hcontra : ∀ u v : ℕ, J_c j u < J_c j v → z / 2 ≤ d_c j u → d_c j v < z → False := by
    intro u v hlt hu hv
    have hpow : (3 : ℝ) ^ (J_c j u + 1) ≤ (3 : ℝ) ^ J_c j v :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
    have hd_le : 3 * d_c j u ≤ d_c j v := by
      dsimp only [d_c]
      rw [show 3 * ((3 : ℝ) ^ J_c j u / (2 : ℝ) ^ j) = (3 : ℝ) ^ (J_c j u + 1) / (2 : ℝ) ^ j by
        rw [pow_succ]; ring]
      exact div_le_div_of_nonneg_right hpow (by positivity)
    linarith only [hu, hv, hd_le, hz]
  rcases lt_trichotomy (J_c j x₁) (J_c j x₂) with hlt | heq | hgt
  · exact absurd (hcontra x₁ x₂ hlt h1_lo h2_hi) id
  · exact heq
  · exact absurd (hcontra x₂ x₁ hgt h2_lo h1_hi) id

private lemma sq_le_four_mul_two_pow (k : ℕ) : k * k ≤ 4 * 2 ^ k := by
  by_cases hk : k ≤ 4
  · rcases k with _ | _ | _ | _ | _ | k
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · omega
  · have hk4 : 4 ≤ k := by omega
    clear hk
    induction k, hk4 using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have h1 : (m + 1) * (m + 1) ≤ 2 * (m * m) := by nlinarith
      calc (m + 1) * (m + 1) ≤ 2 * (m * m) := h1
        _ ≤ 2 * (4 * 2 ^ m) := Nat.mul_le_mul_left 2 ih
        _ = 4 * 2 ^ (m + 1) := by rw [pow_succ]; ring

private lemma pick_inj_reps {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β) :
    ∃ X : Finset α, X ⊆ S ∧ Set.InjOn f (↑X : Set α) ∧ X.card = (S.image f).card := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨x0, _⟩ := hne
    let img := S.image f
    let pick : β → α := fun y => if h : ∃ x ∈ S, f x = y then Classical.choose h else x0
    have hpick_mem : ∀ y ∈ img, pick y ∈ S := by
      intro y hy
      have hex : ∃ x ∈ S, f x = y := Finset.mem_image.mp hy
      dsimp only [pick]
      rw [dif_pos hex]
      exact (Classical.choose_spec hex).1
    have hpick_eq : ∀ y ∈ img, f (pick y) = y := by
      intro y hy
      have hex : ∃ x ∈ S, f x = y := Finset.mem_image.mp hy
      dsimp only [pick]
      rw [dif_pos hex]
      exact (Classical.choose_spec hex).2
    refine ⟨img.image pick, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      exact hpick_mem y hy
    · intro x₁ hx₁ x₂ hx₂ hf
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx₁) with ⟨y₁, hy₁, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx₂) with ⟨y₂, hy₂, rfl⟩
      rw [hpick_eq y₁ hy₁, hpick_eq y₂ hy₂] at hf
      rw [hf]
    · apply Finset.card_image_of_injOn
      intro y₁ hy₁ y₂ hy₂ hp
      have := congr_arg f hp
      rw [hpick_eq y₁ hy₁, hpick_eq y₂ hy₂] at this
      exact this
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩

private lemma exists_N0_params (a θ L D : ℝ) (ha : 0 < a) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hL : 0 ≤ L) (hD : 0 < D) :
    ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → ∀ s : ℝ, (θ + a) / (1 + a) ≤ s →
      let m : ℕ := Nat.floor (s * (n : ℝ) - Real.log ((n : ℝ) + 1) / (θ * Real.log 2) - D)
      1 ≤ m ∧ (1 : ℝ) + (L * (n : ℝ) + 1) / 2 ≤ (2 : ℝ) ^ (m - 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c0 : ℝ := (θ + a) / (2 * (1 + a))
  have hc0 : 0 < c0 := by positivity
  set α : ℝ := c0 * θ * Real.log 2 / 2
  have hα : 0 < α := by positivity
  set K1 : ℝ := c0 / 2 + (-Real.log α) / (θ * Real.log 2) + D + 2
  have hlog_bd : ∀ n : ℕ,
      Real.log ((n : ℝ) + 1) / (θ * Real.log 2) ≤ (c0 / 2) * (n : ℝ) + c0 / 2 + (-Real.log α) / (θ * Real.log 2) := by
    intro n
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : Real.log (α * ((n : ℝ) + 1)) ≤ α * ((n : ℝ) + 1) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_mul (ne_of_gt hα) (ne_of_gt hn1)] at h1
    have h2 : Real.log ((n : ℝ) + 1) ≤ α * ((n : ℝ) + 1) + (-Real.log α) := by linarith only [h1]
    have h3 : Real.log ((n : ℝ) + 1) / (θ * Real.log 2) ≤
        (α * ((n : ℝ) + 1) + (-Real.log α)) / (θ * Real.log 2) :=
      div_le_div_of_nonneg_right h2 (by positivity)
    have h4 : (α * ((n : ℝ) + 1) + (-Real.log α)) / (θ * Real.log 2) =
        (c0 / 2) * (n : ℝ) + c0 / 2 + (-Real.log α) / (θ * Real.log 2) := by
      dsimp only [α]
      have hne1 : θ ≠ 0 := ne_of_gt hθ0
      have hne2 : Real.log 2 ≠ 0 := ne_of_gt hlog2
      field_simp
    linarith only [h3, h4]
  set N1 : ℕ := Nat.ceil (max (max 1 (max K1 0 / c0)) (16 * (L + 3) / (c0 * c0) + 4))
  refine ⟨N1, ?_⟩
  intro n hn s hs
  dsimp only
  set x : ℝ := s * (n : ℝ) - Real.log ((n : ℝ) + 1) / (θ * Real.log 2) - D
  set m : ℕ := Nat.floor x
  have hnR : (N1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hN1_1 : (1 : ℝ) ≤ (n : ℝ) := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (Nat.le_ceil _)) hnR
  have hN1_K : max K1 0 / c0 ≤ (n : ℝ) := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (Nat.le_ceil _)) hnR
  have hN1_Q : 16 * (L + 3) / (c0 * c0) + 4 ≤ (n : ℝ) := le_trans (le_trans (le_max_right _ _) (Nat.le_ceil _)) hnR
  have hc0n_ge : K1 ≤ c0 * (n : ℝ) := by
    have h1 : max K1 0 ≤ c0 * (n : ℝ) := by
      have := (div_le_iff₀ hc0).mp hN1_K; linarith only [this]
    linarith only [h1, le_max_left K1 0]
  have hx_ge : (c0 / 2) * (n : ℝ) + 2 ≤ x := by
    have hs2 : 2 * c0 ≤ s := by
      have heq : 2 * c0 = (θ + a) / (1 + a) := by dsimp only [c0]; field_simp
      linarith only [heq, hs]
    have hsn : 2 * c0 * (n : ℝ) ≤ s * (n : ℝ) := mul_le_mul_of_nonneg_right hs2 (Nat.cast_nonneg n)
    have hlg := hlog_bd n
    dsimp only [x, K1] at hc0n_ge ⊢
    linarith only [hsn, hlg, hc0n_ge]
  have hm_ge_real : (c0 / 2) * (n : ℝ) + 1 ≤ (m : ℝ) := by
    have hfl : x - 1 < (m : ℝ) := by have := Nat.lt_floor_add_one x; linarith only [this]
    linarith only [hx_ge, hfl]
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ (m : ℝ) := by nlinarith only [hm_ge_real, hc0, hN1_1]
    exact_mod_cast this
  refine ⟨hm1, ?_⟩
  have hm1_ge : (c0 / 2) * (n : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hm1, Nat.cast_one]
    linarith only [hm_ge_real]
  have hsq : (((m - 1 : ℕ) : ℝ) ^ 2) / 4 ≤ (2 : ℝ) ^ (m - 1) := by
    have hN : (((m - 1) * (m - 1) : ℕ) : ℝ) ≤ ((4 * 2 ^ (m - 1) : ℕ) : ℝ) := by
      exact_mod_cast sq_le_four_mul_two_pow (m - 1)
    push_cast at hN
    linarith only [hN]
  have hsq2 : (c0 * c0 / 16) * ((n : ℝ) * (n : ℝ)) ≤ (((m - 1 : ℕ) : ℝ) ^ 2) / 4 := by
    have h1 : ((c0 / 2) * (n : ℝ)) ^ 2 ≤ ((m - 1 : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hm1_ge 2
    linarith only [h1]
  have hquad : (1 : ℝ) + (L * (n : ℝ) + 1) / 2 ≤ (c0 * c0 / 16) * ((n : ℝ) * (n : ℝ)) := by
    have h1 : 16 * (L + 3) ≤ (c0 * c0) * (n : ℝ) := by
      have h2 : 16 * (L + 3) / (c0 * c0) ≤ (n : ℝ) := by linarith only [hN1_Q]
      have := (div_le_iff₀ (by positivity : 0 < c0 * c0)).mp h2
      linarith only [this]
    have h2 : (L + 3) * (n : ℝ) ≤ (c0 * c0 / 16) * ((n : ℝ) * (n : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) n)
      linarith only [hm]
    nlinarith only [h2, hN1_1, hL]
  linarith only [hquad, hsq2, hsq]

theorem Conjectures.Collatz.ImageWeightedIteration : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let J : ℕ → ℕ → ℕ := fun t x => ((Finset.range t).filter (fun i => V i x % 2 = 1)).card; let P : ℕ → ℕ → ℕ × ℕ := fun t x => (V t x, J t x); let I : ℕ → ℕ → Finset ℕ := fun n b => Finset.Ico b (b + 2 ^ n); let N : ℕ → ℕ → ℕ → ℝ := fun t n b => (((I n b).image (P t)).card : ℝ); let d : ℕ → ℕ → ℝ := fun j x => (3 : ℝ) ^ J j x / 2 ^ j; let μ : ℕ → ℕ → ℝ := fun A x => (Finset.range (A + 1)).inf' (by simp) (fun j => d j x); let R : (ℕ → ℕ) → ℝ → ℝ → Prop := fun A a θ => ∃ B : ℝ, 0 < B ∧ ∀ n b : ℕ, ∀ X ⊆ I n b, Set.InjOn (P (A n)) (↑X : Set ℕ) → (∑ x ∈ X, (μ (A n) x) ^ a) ≤ B * (2 : ℝ) ^ (θ * n); ∀ A : ℕ → ℕ, ∀ a θ L : ℝ, 0 < a → 0 < θ → θ < 1 → 0 ≤ L → (∀ n : ℕ, (A n : ℝ) ≤ L * n + 1) → R A a θ → ∀ Q E : ℕ → ℝ, θ ≤ Q 0 → Q 0 ≤ 1 → 0 ≤ E 0 → (∀ k : ℕ, let s : ℝ := (θ + a) / (Q k + a); Q (k + 1) = s * Q k ∧ E (k + 1) = L + s * E k) → let F : ℝ → ℕ → ℝ := fun q n => ((n : ℝ) + 1) ^ (a / θ) * (2 : ℝ) ^ (q * n); (∃ C : ℝ, 0 < C ∧ ∀ n b t : ℕ, E 0 * n ≤ t → N t n b ≤ C * F (Q 0) n) → ∃ C : ℝ, 0 < C ∧ ∀ n b t k : ℕ, E k * n + k ≤ (t : ℝ) → N t n b ≤ C * F (Q k) n)) := by
  classical
  dsimp only
  intro A a θ L ha hθ0 hθ1 hL hA_le hR Q E hQ0_lo hQ0_hi hE0_nn hrec hbase
  let P : ℕ → ℕ → ℕ × ℕ := fun t x => (V_c t x, J_c t x)
  let I : ℕ → ℕ → Finset ℕ := fun n b => Finset.Ico b (b + 2 ^ n)
  let N : ℕ → ℕ → ℕ → ℝ := fun t n b => (((I n b).image (P t)).card : ℝ)
  let μ : ℕ → ℕ → ℝ := fun M x => (Finset.range (M + 1)).inf' (by simp) (fun j => d_c j x)
  let F : ℝ → ℕ → ℝ := fun q n => ((n : ℝ) + 1) ^ (a / θ) * (2 : ℝ) ^ (q * (n : ℝ))
  obtain ⟨B, hB_pos, hR_bd⟩ := hR
  obtain ⟨C0, hC0_pos, hC0_bd⟩ := hbase
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Bounds on Q k and E k for all k
  have hQE : ∀ k : ℕ, θ ≤ Q k ∧ Q k ≤ 1 ∧ 0 ≤ E k := by
    intro k
    induction k with
    | zero => exact ⟨hQ0_lo, hQ0_hi, hE0_nn⟩
    | succ k ih =>
      rcases ih with ⟨hlo, hhi, he⟩
      have hqk := hrec k
      have hqa : 0 < Q k + a := by linarith only [hlo, hθ0, ha]
      have hs_pos : 0 < (θ + a) / (Q k + a) := by positivity
      refine ⟨?_, ?_, ?_⟩
      · rw [hqk.1, div_mul_eq_mul_div, le_div_iff₀ hqa]; nlinarith only [hlo, ha]
      · rw [hqk.1, div_mul_eq_mul_div, div_le_iff₀ hqa]; nlinarith only [hlo, hhi, hθ0, hθ1, ha]
      · rw [hqk.2]; nlinarith only [hL, hs_pos, he]
  -- Choose fixed D > 0 so that (L + 1) * 2 ^ (-(θ * D)) ≤ 1 / 2
  set D : ℝ := max 1 (Real.log (2 * (L + 1)) / (θ * Real.log 2) + 1)
  have hD_pos : 0 < D := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hD_kill : (L + 1) * (2 : ℝ) ^ (-(θ * D)) ≤ 1 / 2 := by
    have hD_ge : Real.log (2 * (L + 1)) / (θ * Real.log 2) ≤ D := by
      have := le_max_right (1 : ℝ) (Real.log (2 * (L + 1)) / (θ * Real.log 2) + 1)
      linarith only [this]
    have hmul : Real.log (2 * (L + 1)) ≤ θ * D * Real.log 2 := by
      have := (div_le_iff₀ (by positivity : 0 < θ * Real.log 2)).mp hD_ge
      linarith only [this]
    have hexp : 2 * (L + 1) ≤ (2 : ℝ) ^ (θ * D) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * (L + 1) = Real.exp (Real.log (2 * (L + 1))) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (Real.log 2 * (θ * D)) := Real.exp_le_exp.mpr (by linarith only [hmul])
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    have h2pos : 0 < (2 : ℝ) ^ (θ * D) := by positivity
    rw [← div_eq_mul_inv, div_le_iff₀ h2pos]
    linarith only [hexp]
  -- Choose N0 from exists_N0_params
  obtain ⟨N0, hN0⟩ := exists_N0_params a θ L D ha hθ0 hθ1 hL hD_pos
  -- Choose C ≥ max C0 (max (2 * B * 2 ^ (a * (D + 2))) (2 ^ N0))
  have hC_ex : ∃ C : ℝ, 0 < C ∧ C0 ≤ C ∧ 2 * B * (2 : ℝ) ^ (a * (D + 2)) ≤ C ∧ (2 : ℝ) ^ N0 ≤ C :=
    ⟨max C0 (max (2 * B * (2 : ℝ) ^ (a * (D + 2))) ((2 : ℝ) ^ N0)),
      lt_of_lt_of_le hC0_pos (le_max_left _ _),
      le_max_left _ _,
      le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  obtain ⟨C, hC_pos, hC_C0, hC_high, hC_sm⟩ := hC_ex
  refine ⟨C, hC_pos, ?_⟩
  -- Prove by induction on k
  have hmain : ∀ k n b t : ℕ, E k * (n : ℝ) + (k : ℝ) ≤ (t : ℝ) → N t n b ≤ C * F (Q k) n := by
    intro k
    induction k with
    | zero =>
      intro n b t ht
      simp only [Nat.cast_zero, add_zero] at ht
      have h1 : N t n b ≤ C0 * F (Q 0) n := hC0_bd n b t ht
      have hF_nn : 0 ≤ F (Q 0) n := by dsimp only [F]; positivity
      have h2 : C0 * F (Q 0) n ≤ C * F (Q 0) n := mul_le_mul_of_nonneg_right hC_C0 hF_nn
      linarith only [h1, h2]
    | succ k ih =>
      intro n b t ht
      have hQE_k := hQE k
      have hQE_k1 := hQE (k + 1)
      have hrec_k := hrec k
      set sk : ℝ := (θ + a) / (Q k + a)
      have hqa_pos : 0 < Q k + a := by linarith only [hQE_k.1, hθ0, ha]
      have hsk_lo : (θ + a) / (1 + a) ≤ sk :=
        div_le_div_of_nonneg_left (by linarith only [hθ0, ha]) hqa_pos (by linarith only [hQE_k.2.1])
      have hsk_le1 : sk ≤ 1 := by
        dsimp only [sk]; rw [div_le_one hqa_pos]; linarith only [hQE_k.1]
      have hsk_pos : 0 < sk := by dsimp only [sk]; positivity
      -- Small n < N0
      by_cases hn_sm : n < N0
      · have hcard : ((I n b).image (P t)).card ≤ 2 ^ n := by
          calc ((I n b).image (P t)).card ≤ (I n b).card := Finset.card_image_le
            _ = 2 ^ n := by simp [I]
        have hcardR : N t n b ≤ (2 : ℝ) ^ n := by dsimp only [N]; exact_mod_cast hcard
        have hpow_le : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ N0 := pow_le_pow_right₀ (by norm_num) (le_of_lt hn_sm)
        have hF_ge1 : (1 : ℝ) ≤ F (Q (k + 1)) n := by
          dsimp only [F]
          have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (a / θ) :=
            Real.one_le_rpow (by linarith only [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
          have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (Q (k + 1) * (n : ℝ)) :=
            Real.one_le_rpow (by norm_num) (mul_nonneg (by linarith only [hQE_k1.1, hθ0]) (Nat.cast_nonneg n))
          nlinarith only [h1, h2]
        nlinarith only [hcardR, hpow_le, hC_sm, hF_ge1, hC_pos]
      -- Large n ≥ N0
      have hn_ge : N0 ≤ n := by omega
      have hN0_n := hN0 n hn_ge sk hsk_lo
      dsimp only at hN0_n
      set x_cut : ℝ := sk * (n : ℝ) - Real.log ((n : ℝ) + 1) / (θ * Real.log 2) - D
      set m : ℕ := Nat.floor x_cut
      have hm1 : 1 ≤ m := hN0_n.1
      have h_lin_le : (1 : ℝ) + (L * (n : ℝ) + 1) / 2 ≤ (2 : ℝ) ^ (m - 1) := hN0_n.2
      have hm_le_xcut : (m : ℝ) ≤ x_cut := Nat.floor_le (by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have hlt : x_cut < (m : ℝ) + 1 := Nat.lt_floor_add_one x_cut
        by_contra hx_neg
        push Not at hx_neg
        have : m = 0 := Nat.floor_eq_zero.mpr (by linarith only [hx_neg])
        omega)
      have hm_gt_xcut : x_cut - 1 < (m : ℝ) := by
        have := Nat.lt_floor_add_one x_cut; linarith only [this]
      have hm_le_skn : (m : ℝ) ≤ sk * (n : ℝ) := by
        have hlg_nn : 0 ≤ Real.log ((n : ℝ) + 1) / (θ * Real.log 2) :=
          div_nonneg (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) n])) (by positivity)
        dsimp only [x_cut] at hm_le_xcut
        linarith only [hm_le_xcut, hlg_nn, hD_pos]
      have hm_le_n : m ≤ n := by
        have h1 : (m : ℝ) ≤ (n : ℝ) := by nlinarith only [hm_le_skn, hsk_le1, Nat.cast_nonneg (α := ℝ) n]
        exact_mod_cast h1
      -- Pick injective representatives X ⊆ I n b with |X| = N t n b
      obtain ⟨X, hX_sub, hX_inj, hX_card⟩ := pick_inj_reps (I n b) (P t)
      have hN_eq : N t n b = (X.card : ℝ) := by dsimp only [N]; rw [hX_card]
      -- A n ≤ t
      have hAn_le_t : A n ≤ t := by
        have h1 : (A n : ℝ) ≤ L * (n : ℝ) + 1 := hA_le n
        have h2 : L * (n : ℝ) + 1 ≤ E (k + 1) * (n : ℝ) + ((k + 1 : ℕ) : ℝ) := by
          rw [hrec_k.2]
          push_cast
          have hterm : 0 ≤ sk * E k * (n : ℝ) := mul_nonneg (mul_nonneg (le_of_lt hsk_pos) hQE_k.2.2) (Nat.cast_nonneg n)
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          linarith only [hterm, hk_nn]
        have h3 : (A n : ℝ) ≤ (t : ℝ) := by linarith only [h1, h2, ht]
        exact_mod_cast h3
      -- Pullback of injectivity: P (A n) is injective on X
      have hX_inj_A : Set.InjOn (P (A n)) (↑X : Set ℕ) := by
        intro x hx y hy hPA
        apply hX_inj hx hy
        have hVeq : V_c (A n) x = V_c (A n) y := congr_arg Prod.fst hPA
        have hJeq : J_c (A n) x = J_c (A n) y := congr_arg Prod.snd hPA
        have ht_sp : t = A n + (t - A n) := (Nat.add_sub_of_le hAn_le_t).symm
        dsimp only [P]
        rw [ht_sp, V_c_add, V_c_add, J_c_add, J_c_add, hVeq, hJeq]
      -- Split X at threshold z = 2 ^ ((m : ℝ) - 1 - n)
      set z : ℝ := (2 : ℝ) ^ ((m : ℝ) - 1 - (n : ℝ))
      have hz_pos : 0 < z := by positivity
      have hz_lt1 : z < 1 := by
        dsimp only [z]
        have hexp : (m : ℝ) - 1 - (n : ℝ) < 0 := by
          have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_le_n
          linarith only [this]
        calc (2 : ℝ) ^ ((m : ℝ) - 1 - (n : ℝ)) < (2 : ℝ) ^ (0 : ℝ) :=
              Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
          _ = 1 := Real.rpow_zero 2
      set X_hi := X.filter (fun x => z ≤ μ (A n) x)
      set X_lo := X.filter (fun x => ¬(z ≤ μ (A n) x))
      have hX_split : (X.card : ℝ) = (X_hi.card : ℝ) + (X_lo.card : ℝ) := by
        have h := (Finset.sum_filter_add_sum_filter_not X (fun x => z ≤ μ (A n) x) (fun _ => (1 : ℝ))).symm
        simpa [X_hi, X_lo] using h
      -- Bound |X_hi| ≤ (1 / 2) * C * F (Q (k + 1)) n
      have hX_hi_bd : (X_hi.card : ℝ) ≤ (1 / 2) * C * F (Q (k + 1)) n := by
        have hsub_hi : X_hi ⊆ I n b := Finset.Subset.trans (Finset.filter_subset _ _) hX_sub
        have hinj_hi : Set.InjOn (P (A n)) (↑X_hi : Set ℕ) :=
          hX_inj_A.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
        have hR_hi := hR_bd n b X_hi hsub_hi hinj_hi
        have hsum_ge : (X_hi.card : ℝ) * z ^ a ≤ ∑ x ∈ X_hi, (μ (A n) x) ^ a := by
          have hterm : ∀ x ∈ X_hi, z ^ a ≤ (μ (A n) x) ^ a := fun x hx =>
            Real.rpow_le_rpow (le_of_lt hz_pos) (Finset.mem_filter.mp hx).2 (le_of_lt ha)
          calc (X_hi.card : ℝ) * z ^ a = ∑ _x ∈ X_hi, z ^ a := by simp
            _ ≤ ∑ x ∈ X_hi, (μ (A n) x) ^ a := Finset.sum_le_sum hterm
        have hza_inv : (z ^ a)⁻¹ = (2 : ℝ) ^ (a * ((n : ℝ) + 1 - (m : ℝ))) := by
          dsimp only [z]
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; ring
        have hcard_le : (X_hi.card : ℝ) ≤ B * (2 : ℝ) ^ (θ * (n : ℝ) + a * ((n : ℝ) + 1 - (m : ℝ))) := by
          have h1 : (X_hi.card : ℝ) * z ^ a ≤ B * (2 : ℝ) ^ (θ * (n : ℝ)) := le_trans hsum_ge hR_hi
          have h2 : (X_hi.card : ℝ) ≤ (B * (2 : ℝ) ^ (θ * (n : ℝ))) * (z ^ a)⁻¹ := by
            have hza_pos : 0 < z ^ a := by positivity
            have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos.mpr hza_pos))
            rwa [mul_assoc, mul_inv_cancel₀ (ne_of_gt hza_pos), mul_one] at hm
          rw [hza_inv, mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at h2
          exact h2
        have hexp_le : θ * (n : ℝ) + a * ((n : ℝ) + 1 - (m : ℝ)) ≤
            Q (k + 1) * (n : ℝ) + (a / θ) * (Real.log ((n : ℝ) + 1) / Real.log 2) + a * (D + 2) := by
          have hcoeff : θ + a - a * sk = Q (k + 1) := by
            rw [hrec_k.1]; dsimp only [sk]
            have hne : Q k + a ≠ 0 := ne_of_gt hqa_pos
            field_simp; ring
          have hlg_eq : a * (Real.log ((n : ℝ) + 1) / (θ * Real.log 2)) =
              (a / θ) * (Real.log ((n : ℝ) + 1) / Real.log 2) := by ring
          have hm_bd : -a * (m : ℝ) ≤ -a * (x_cut - 1) := by nlinarith only [hm_gt_xcut, ha]
          dsimp only [x_cut] at hm_bd
          calc θ * (n : ℝ) + a * ((n : ℝ) + 1 - (m : ℝ))
              = (θ + a) * (n : ℝ) + a + (-a * (m : ℝ)) := by ring
            _ ≤ (θ + a) * (n : ℝ) + a + (-a * (sk * (n : ℝ) - Real.log ((n : ℝ) + 1) / (θ * Real.log 2) - D - 1)) := by
                  linarith only [hm_bd]
            _ = (θ + a - a * sk) * (n : ℝ) + a * (Real.log ((n : ℝ) + 1) / (θ * Real.log 2)) + a * (D + 2) := by ring
            _ = Q (k + 1) * (n : ℝ) + (a / θ) * (Real.log ((n : ℝ) + 1) / Real.log 2) + a * (D + 2) := by
                  rw [hcoeff, hlg_eq]
        have h2lg : (2 : ℝ) ^ ((a / θ) * (Real.log ((n : ℝ) + 1) / Real.log 2)) = ((n : ℝ) + 1) ^ (a / θ) := by
          have hbase2 : (2 : ℝ) ^ (Real.log ((n : ℝ) + 1) / Real.log 2) = (n : ℝ) + 1 := by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
                mul_div_cancel₀ _ (ne_of_gt hlog2), Real.exp_log (by positivity)]
          rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), hbase2]
        have hpow_le : (2 : ℝ) ^ (θ * (n : ℝ) + a * ((n : ℝ) + 1 - (m : ℝ))) ≤
            (2 : ℝ) ^ (a * (D + 2)) * F (Q (k + 1)) n := by
          calc (2 : ℝ) ^ (θ * (n : ℝ) + a * ((n : ℝ) + 1 - (m : ℝ)))
              ≤ (2 : ℝ) ^ (Q (k + 1) * (n : ℝ) + (a / θ) * (Real.log ((n : ℝ) + 1) / Real.log 2) + a * (D + 2)) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
            _ = (2 : ℝ) ^ (Q (k + 1) * (n : ℝ)) * (2 : ℝ) ^ ((a / θ) * (Real.log ((n : ℝ) + 1) / Real.log 2)) *
                (2 : ℝ) ^ (a * (D + 2)) := by
                  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            _ = (2 : ℝ) ^ (a * (D + 2)) * F (Q (k + 1)) n := by rw [h2lg]; dsimp only [F]; ring
        have hF_pos : 0 < F (Q (k + 1)) n := by dsimp only [F]; positivity
        calc (X_hi.card : ℝ) ≤ B * (2 : ℝ) ^ (θ * (n : ℝ) + a * ((n : ℝ) + 1 - (m : ℝ))) := hcard_le
          _ ≤ B * ((2 : ℝ) ^ (a * (D + 2)) * F (Q (k + 1)) n) := mul_le_mul_of_nonneg_left hpow_le (le_of_lt hB_pos)
          _ = (B * (2 : ℝ) ^ (a * (D + 2))) * F (Q (k + 1)) n := by ring
          _ ≤ ((1 / 2) * C) * F (Q (k + 1)) n := mul_le_mul_of_nonneg_right (by linarith only [hC_high]) (le_of_lt hF_pos)
          _ = (1 / 2) * C * F (Q (k + 1)) n := by ring
      -- Bound |X_lo| ≤ (1 / 2) * C * F (Q (k + 1)) n via stopped cover
      have hX_lo_bd : (X_lo.card : ℝ) ≤ (1 / 2) * C * F (Q (k + 1)) n := by
        have hex_stop : ∀ x ∈ X_lo, ∃ j, j ≤ A n ∧ d_c j x < z := by
          intro x hx
          have hlt : μ (A n) x < z := lt_of_not_ge (Finset.mem_filter.mp hx).2
          rcases Finset.exists_mem_eq_inf' (by simp : (Finset.range (A n + 1)).Nonempty) (fun j => d_c j x) with ⟨j, hj, heq⟩
          exact ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), by rw [← heq]; exact hlt⟩
        let τ : ℕ → ℕ := fun x =>
          if h : ∃ j, j ≤ A n ∧ d_c j x < z then Nat.find h else 0
        have hτ_spec : ∀ x ∈ X_lo, 1 ≤ τ x ∧ τ x ≤ A n ∧ d_c (τ x) x < z ∧ ∀ r < τ x, z ≤ d_c r x := by
          intro x hx
          have h := hex_stop x hx
          have hτ_eq : τ x = Nat.find h := dif_pos h
          have hspec := Nat.find_spec h
          have hmin : ∀ r < Nat.find h, z ≤ d_c r x := by
            intro r hr
            have hnot := Nat.find_min h hr
            push Not at hnot
            exact hnot (by omega)
          have hpos : 1 ≤ Nat.find h := by
            by_contra h0
            have hzero : Nat.find h = 0 := by omega
            have hlt0 := hspec.2
            rw [hzero, d_c_zero] at hlt0
            linarith only [hlt0, hz_lt1]
          rw [hτ_eq]
          exact ⟨hpos, hspec.1, hspec.2, hmin⟩
        have hmaps_τ : ∀ x ∈ X_lo, τ x ∈ Finset.Icc 1 (A n) := by
          intro x hx
          have hs := hτ_spec x hx
          exact Finset.mem_Icc.mpr ⟨hs.1, hs.2.1⟩
        have hpart : X_lo.card = ∑ j ∈ Finset.Icc 1 (A n), (X_lo.filter (fun x => τ x = j)).card :=
          Finset.card_eq_sum_card_fiberwise hmaps_τ
        have hslice_bd : ∀ j ∈ Finset.Icc 1 (A n),
            ((X_lo.filter (fun x => τ x = j)).card : ℝ) ≤ C * F (Q k) m := by
          intro j hj
          set Xj := X_lo.filter (fun x => τ x = j)
          by_cases hne : Xj.Nonempty
          · obtain ⟨x0, hx0⟩ := hne
            have hx0_lo : x0 ∈ X_lo := (Finset.mem_filter.mp hx0).1
            have hx0_τ : τ x0 = j := (Finset.mem_filter.mp hx0).2
            have hs0 := hτ_spec x0 hx0_lo
            rw [hx0_τ] at hs0
            set s0 : ℕ := J_c j x0
            set d0 : ℝ := d_c j x0
            set Bj : ℕ := Nat.floor (d0 * (b : ℝ))
            have hd0_lo : z / 2 ≤ d0 := by
              have hj1 : 1 ≤ j := hs0.1
              have hprev : z ≤ d_c (j - 1) x0 := hs0.2.2.2 (j - 1) (by omega)
              have hstep := d_c_succ_ge_half (j - 1) x0
              rw [Nat.sub_add_cancel hj1] at hstep
              linarith only [hprev, hstep]
            have hJ_eq : ∀ x ∈ Xj, J_c j x = s0 ∧ d_c j x = d0 := by
              intro x hx
              have hx_lo : x ∈ X_lo := (Finset.mem_filter.mp hx).1
              have hx_τ : τ x = j := (Finset.mem_filter.mp hx).2
              have hsx := hτ_spec x hx_lo
              rw [hx_τ] at hsx
              have hdx_lo : z / 2 ≤ d_c j x := by
                have hprev : z ≤ d_c (j - 1) x := hsx.2.2.2 (j - 1) (by omega)
                have hstep := d_c_succ_ge_half (j - 1) x
                rw [Nat.sub_add_cancel hsx.1] at hstep
                linarith only [hprev, hstep]
              have hJe : J_c j x = s0 := unique_J_of_band j x x0 z hz_pos hdx_lo hsx.2.2.1 hd0_lo hs0.2.2.1
              refine ⟨hJe, ?_⟩
              dsimp only [d0, d_c]; rw [hJe]
            have hV_in : ∀ x ∈ Xj, V_c j x ∈ I m Bj := by
              intro x hx
              have hx_lo : x ∈ X_lo := (Finset.mem_filter.mp hx).1
              have hx_τ : τ x = j := (Finset.mem_filter.mp hx).2
              have hx_I := Finset.mem_Ico.mp (hX_sub (Finset.mem_filter.mp hx_lo).1)
              have hsx := hτ_spec x hx_lo
              rw [hx_τ] at hsx
              obtain ⟨_, hdx_eq⟩ := hJ_eq x hx
              obtain ⟨he_lo, he_hi⟩ := stopping_error_bounds x j z hz_pos hsx.2.2.2 hsx.2.2.1
              have hBj_le : (Bj : ℝ) ≤ d0 * (b : ℝ) := Nat.floor_le (mul_nonneg (le_of_lt (d_c_pos j x0)) (Nat.cast_nonneg b))
              have hBj_gt : d0 * (b : ℝ) - 1 < (Bj : ℝ) := by
                have := Nat.lt_floor_add_one (d0 * (b : ℝ)); linarith only [this]
              have hV_lo : Bj ≤ V_c j x := by
                have hb_le : (b : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx_I.1
                have hd0_pos : 0 < d0 := d_c_pos j x0
                have h1 : d0 * (b : ℝ) ≤ d0 * (x : ℝ) := mul_le_mul_of_nonneg_left hb_le (le_of_lt hd0_pos)
                have h2 : (Bj : ℝ) ≤ (V_c j x : ℝ) := by rw [hdx_eq] at he_lo; linarith only [hBj_le, h1, he_lo]
                exact_mod_cast h2
              have hV_hi : V_c j x < Bj + 2 ^ m := by
                have hx_lt : (x : ℝ) < (b : ℝ) + (2 : ℝ) ^ n := by exact_mod_cast hx_I.2
                have hd0_pos : 0 < d0 := d_c_pos j x0
                have hdx_lt : d0 * (x : ℝ) < d0 * (b : ℝ) + z * (2 : ℝ) ^ n := by
                  have h1 : d0 * (x : ℝ) < d0 * ((b : ℝ) + (2 : ℝ) ^ n) := mul_lt_mul_of_pos_left hx_lt hd0_pos
                  have h2 : d0 * (2 : ℝ) ^ n < z * (2 : ℝ) ^ n := mul_lt_mul_of_pos_right hs0.2.2.1 (by positivity)
                  linarith only [h1, h2]
                have hz2n : z * (2 : ℝ) ^ n = (2 : ℝ) ^ (m - 1) := by
                  dsimp only [z]
                  rw [← Real.rpow_natCast 2 n, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                  have hexp : (m : ℝ) - 1 - (n : ℝ) + (n : ℝ) = ((m - 1 : ℕ) : ℝ) := by
                    rw [Nat.cast_sub hm1, Nat.cast_one]; ring
                  rw [hexp, Real.rpow_natCast]
                have hj_le : (j : ℝ) / 2 ≤ (L * (n : ℝ) + 1) / 2 := by
                  have hjA : (j : ℝ) ≤ (A n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
                  have hAn := hA_le n
                  linarith only [hjA, hAn]
                have h2m_split : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 1) + (2 : ℝ) ^ (m - 1) := by
                  have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm1).symm
                  conv_lhs => rw [hm_eq, pow_succ]
                  ring
                have hV_ltR : (V_c j x : ℝ) < (Bj : ℝ) + (2 : ℝ) ^ m := by
                  rw [hdx_eq] at he_hi
                  linarith only [he_hi, hdx_lt, hBj_gt, hz2n, hj_le, h_lin_le, h2m_split]
                have hV_ltR' : (V_c j x : ℝ) < ((Bj + 2 ^ m : ℕ) : ℝ) := by push_cast; exact hV_ltR
                exact_mod_cast hV_ltR'
              exact Finset.mem_Ico.mpr ⟨hV_lo, hV_hi⟩
            -- Relate Xj.card to N (t - j) m Bj
            have hj_le_t : j ≤ t := le_trans (Finset.mem_Icc.mp hj).2 hAn_le_t
            let shift : ℕ × ℕ → ℕ × ℕ := fun q => (q.1, s0 + q.2)
            have hsub_img : Xj.image (P t) ⊆ ((I m Bj).image (P (t - j))).image shift := by
              intro w hw
              rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
              have hP_eq : P t x = shift (P (t - j) (V_c j x)) := by
                have ht_sp : t = j + (t - j) := (Nat.add_sub_of_le hj_le_t).symm
                dsimp only [P, shift]
                conv_lhs => rw [ht_sp]
                rw [V_c_add, J_c_add, (hJ_eq x hx).1]
              rw [hP_eq]
              exact Finset.mem_image_of_mem shift (Finset.mem_image_of_mem (P (t - j)) (hV_in x hx))
            have hinj_Xj : Set.InjOn (P t) (↑Xj : Set ℕ) :=
              hX_inj.mono (Finset.coe_subset.mpr (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)))
            have hcard_nat : Xj.card ≤ ((I m Bj).image (P (t - j))).card := by
              calc Xj.card = (Xj.image (P t)).card := (Finset.card_image_of_injOn hinj_Xj).symm
                _ ≤ (((I m Bj).image (P (t - j))).image shift).card := Finset.card_le_card hsub_img
                _ ≤ ((I m Bj).image (P (t - j))).card := Finset.card_image_le
            have hcardR : (Xj.card : ℝ) ≤ N (t - j) m Bj := by dsimp only [N]; exact_mod_cast hcard_nat
            have ht_rem : E k * (m : ℝ) + (k : ℝ) ≤ ((t - j : ℕ) : ℝ) := by
              rw [Nat.cast_sub hj_le_t]
              have h1 : E k * (m : ℝ) ≤ E k * (sk * (n : ℝ)) :=
                mul_le_mul_of_nonneg_left hm_le_skn hQE_k.2.2
              have h2 : (j : ℝ) ≤ L * (n : ℝ) + 1 :=
                le_trans (by exact_mod_cast (Finset.mem_Icc.mp hj).2) (hA_le n)
              have h3 : E (k + 1) * (n : ℝ) + ((k + 1 : ℕ) : ℝ) =
                  E k * (sk * (n : ℝ)) + (k : ℝ) + (L * (n : ℝ) + 1) := by
                rw [hrec_k.2]; push_cast; ring
              linarith only [h1, h2, h3, ht]
            exact le_trans hcardR (ih m Bj (t - j) ht_rem)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
            have hF_nn : 0 ≤ F (Q k) m := by dsimp only [F]; positivity
            exact mul_nonneg (le_of_lt hC_pos) hF_nn
        have hsum_lo : (X_lo.card : ℝ) ≤ (A n : ℝ) * (C * F (Q k) m) := by
          rw [hpart, Nat.cast_sum]
          calc ∑ j ∈ Finset.Icc 1 (A n), ((X_lo.filter (fun x => τ x = j)).card : ℝ)
              ≤ ∑ _j ∈ Finset.Icc 1 (A n), (C * F (Q k) m) := Finset.sum_le_sum hslice_bd
            _ = ((Finset.Icc 1 (A n)).card : ℝ) * (C * F (Q k) m) := by simp
            _ = (A n : ℝ) * (C * F (Q k) m) := by simp [Nat.card_Icc]
        -- Compare A n * F (Q k) m to (1 / 2) * F (Q (k + 1)) n
        have hAn_bd : (A n : ℝ) ≤ (L + 1) * ((n : ℝ) + 1) := by
          have h1 := hA_le n
          have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          linarith only [h1, hL, hn_nn]
        have hF_comp : ((n : ℝ) + 1) * F (Q k) m ≤ (2 : ℝ) ^ (-(θ * D)) * F (Q (k + 1)) n := by
          dsimp only [F]
          have hm_poly : ((m : ℝ) + 1) ^ (a / θ) ≤ ((n : ℝ) + 1) ^ (a / θ) := by
            have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_le_n
            exact Real.rpow_le_rpow (by positivity) (by linarith only [hmnR]) (by positivity)
          have h2lg : (2 : ℝ) ^ (Real.log ((n : ℝ) + 1) / Real.log 2) = (n : ℝ) + 1 := by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
                mul_div_cancel₀ _ (ne_of_gt hlog2), Real.exp_log (by positivity)]
          have hexp_m : Q k * (m : ℝ) ≤ Q (k + 1) * (n : ℝ) - Real.log ((n : ℝ) + 1) / Real.log 2 - θ * D := by
            have hQk_pos : 0 < Q k := by linarith only [hQE_k.1, hθ0]
            have h1 : Q k * (m : ℝ) ≤ Q k * x_cut := mul_le_mul_of_nonneg_left hm_le_xcut (le_of_lt hQk_pos)
            have h2 : Q k * sk = Q (k + 1) := by rw [hrec_k.1]; ring
            have h3 : Real.log ((n : ℝ) + 1) / Real.log 2 ≤ Q k * (Real.log ((n : ℝ) + 1) / (θ * Real.log 2)) := by
              have hlg_nn : 0 ≤ Real.log ((n : ℝ) + 1) / Real.log 2 :=
                div_nonneg (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) n])) (le_of_lt hlog2)
              have hq_div : (1 : ℝ) ≤ Q k / θ := (one_le_div hθ0).mpr hQE_k.1
              have heq : Q k * (Real.log ((n : ℝ) + 1) / (θ * Real.log 2)) = (Q k / θ) * (Real.log ((n : ℝ) + 1) / Real.log 2) := by ring
              rw [heq]; nlinarith only [hq_div, hlg_nn]
            have h4 : θ * D ≤ Q k * D := mul_le_mul_of_nonneg_right hQE_k.1 (le_of_lt hD_pos)
            dsimp only [x_cut] at h1
            have h5 : Q k * (sk * (n : ℝ) - Real.log ((n : ℝ) + 1) / (θ * Real.log 2) - D) =
                Q (k + 1) * (n : ℝ) - Q k * (Real.log ((n : ℝ) + 1) / (θ * Real.log 2)) - Q k * D := by
              rw [← h2]; ring
            linarith only [h1, h3, h4, h5]
          have hpow_m : ((n : ℝ) + 1) * (2 : ℝ) ^ (Q k * (m : ℝ)) ≤
              (2 : ℝ) ^ (-(θ * D)) * (2 : ℝ) ^ (Q (k + 1) * (n : ℝ)) := by
            have h1 : (2 : ℝ) ^ (Q k * (m : ℝ)) ≤
                (2 : ℝ) ^ (Q (k + 1) * (n : ℝ)) * (((n : ℝ) + 1)⁻¹) * (2 : ℝ) ^ (-(θ * D)) := by
              calc (2 : ℝ) ^ (Q k * (m : ℝ))
                  ≤ (2 : ℝ) ^ (Q (k + 1) * (n : ℝ) - Real.log ((n : ℝ) + 1) / Real.log 2 - θ * D) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_m
                _ = (2 : ℝ) ^ (Q (k + 1) * (n : ℝ) + (-(Real.log ((n : ℝ) + 1) / Real.log 2)) + (-(θ * D))) := by
                    rw [sub_eq_add_neg, sub_eq_add_neg]
                _ = (2 : ℝ) ^ (Q (k + 1) * (n : ℝ)) * (2 : ℝ) ^ (-(Real.log ((n : ℝ) + 1) / Real.log 2)) *
                    (2 : ℝ) ^ (-(θ * D)) := by
                    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                _ = (2 : ℝ) ^ (Q (k + 1) * (n : ℝ)) * (((n : ℝ) + 1)⁻¹) * (2 : ℝ) ^ (-(θ * D)) := by
                    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), h2lg]
            have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
            have hne : (n : ℝ) + 1 ≠ 0 := by positivity
            have heq : ((n : ℝ) + 1) * ((2 : ℝ) ^ (Q (k + 1) * (n : ℝ)) * ((n : ℝ) + 1)⁻¹ * (2 : ℝ) ^ (-(θ * D))) =
                (2 : ℝ) ^ (-(θ * D)) * (2 : ℝ) ^ (Q (k + 1) * (n : ℝ)) := by
              field_simp
            linarith only [hmul, heq]
          calc ((n : ℝ) + 1) * (((m : ℝ) + 1) ^ (a / θ) * (2 : ℝ) ^ (Q k * (m : ℝ)))
              = ((m : ℝ) + 1) ^ (a / θ) * (((n : ℝ) + 1) * (2 : ℝ) ^ (Q k * (m : ℝ))) := by ring
            _ ≤ ((n : ℝ) + 1) ^ (a / θ) * ((2 : ℝ) ^ (-(θ * D)) * (2 : ℝ) ^ (Q (k + 1) * (n : ℝ))) :=
                mul_le_mul hm_poly hpow_m (by positivity) (by positivity)
            _ = (2 : ℝ) ^ (-(θ * D)) * (((n : ℝ) + 1) ^ (a / θ) * (2 : ℝ) ^ (Q (k + 1) * (n : ℝ))) := by ring
        have hF_nn_m : 0 ≤ F (Q k) m := by dsimp only [F]; positivity
        have hF_nn_n : 0 ≤ F (Q (k + 1)) n := by dsimp only [F]; positivity
        calc (X_lo.card : ℝ) ≤ (A n : ℝ) * (C * F (Q k) m) := hsum_lo
          _ ≤ ((L + 1) * ((n : ℝ) + 1)) * (C * F (Q k) m) :=
              mul_le_mul_of_nonneg_right hAn_bd (mul_nonneg (le_of_lt hC_pos) hF_nn_m)
          _ = C * (L + 1) * (((n : ℝ) + 1) * F (Q k) m) := by ring
          _ ≤ C * (L + 1) * ((2 : ℝ) ^ (-(θ * D)) * F (Q (k + 1)) n) :=
              mul_le_mul_of_nonneg_left hF_comp (by positivity)
          _ = C * ((L + 1) * (2 : ℝ) ^ (-(θ * D))) * F (Q (k + 1)) n := by ring
          _ ≤ C * (1 / 2) * F (Q (k + 1)) n :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD_kill (le_of_lt hC_pos)) hF_nn_n
          _ = (1 / 2) * C * F (Q (k + 1)) n := by ring
      linarith only [hN_eq, hX_split, hX_hi_bd, hX_lo_bd]
  intro n b t k ht
  exact hmain k n b t ht
