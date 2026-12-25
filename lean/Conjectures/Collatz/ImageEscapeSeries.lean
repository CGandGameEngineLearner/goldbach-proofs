import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Log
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

private lemma image_weighted_iteration : (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let J : ℕ → ℕ → ℕ := fun t x => ((Finset.range t).filter (fun i => V i x % 2 = 1)).card; let P : ℕ → ℕ → ℕ × ℕ := fun t x => (V t x, J t x); let I : ℕ → ℕ → Finset ℕ := fun n b => Finset.Ico b (b + 2 ^ n); let N : ℕ → ℕ → ℕ → ℝ := fun t n b => (((I n b).image (P t)).card : ℝ); let d : ℕ → ℕ → ℝ := fun j x => (3 : ℝ) ^ J j x / 2 ^ j; let μ : ℕ → ℕ → ℝ := fun A x => (Finset.range (A + 1)).inf' (by simp) (fun j => d j x); let R : (ℕ → ℕ) → ℝ → ℝ → Prop := fun A a θ => ∃ B : ℝ, 0 < B ∧ ∀ n b : ℕ, ∀ X ⊆ I n b, Set.InjOn (P (A n)) (↑X : Set ℕ) → (∑ x ∈ X, (μ (A n) x) ^ a) ≤ B * (2 : ℝ) ^ (θ * n); ∀ A : ℕ → ℕ, ∀ a θ L : ℝ, 0 < a → 0 < θ → θ < 1 → 0 ≤ L → (∀ n : ℕ, (A n : ℝ) ≤ L * n + 1) → R A a θ → ∀ Q E : ℕ → ℝ, θ ≤ Q 0 → Q 0 ≤ 1 → 0 ≤ E 0 → (∀ k : ℕ, let s : ℝ := (θ + a) / (Q k + a); Q (k + 1) = s * Q k ∧ E (k + 1) = L + s * E k) → let F : ℝ → ℕ → ℝ := fun q n => ((n : ℝ) + 1) ^ (a / θ) * (2 : ℝ) ^ (q * n); (∃ C : ℝ, 0 < C ∧ ∀ n b t : ℕ, E 0 * n ≤ t → N t n b ≤ C * F (Q 0) n) → ∃ C : ℝ, 0 < C ∧ ∀ n b t k : ℕ, E k * n + k ≤ (t : ℝ) → N t n b ≤ C * F (Q k) n) := by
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


private lemma my_geom_sum_eq {r : ℝ} (hr : r ≠ 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, r ^ k = (r ^ N - 1) / (r - 1) := by
  have hmul : (∑ k ∈ Finset.range N, r ^ k) * (r - 1) = r ^ N - 1 := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  rw [eq_div_iff hne]
  exact hmul

private lemma tail_sq_bound (m : ℕ) : (6 * (m * m) + 1) * 5 ^ m ≤ 1300 * 6 ^ m := by
  by_cases hm : m ≤ 12
  · have h1 : 6 * (m * m) + 1 ≤ 1300 := by nlinarith
    have h2 : 5 ^ m ≤ 6 ^ m := Nat.pow_le_pow_left (by decide) m
    exact Nat.mul_le_mul h1 h2
  · have hm12 : 12 ≤ m := by omega
    clear hm
    induction m, hm12 using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hstep : (6 * ((k + 1) * (k + 1)) + 1) * 5 ≤ 6 * (6 * (k * k) + 1) := by nlinarith
      calc (6 * ((k + 1) * (k + 1)) + 1) * 5 ^ (k + 1)
          = ((6 * ((k + 1) * (k + 1)) + 1) * 5) * 5 ^ k := by rw [pow_succ]; ring
        _ ≤ (6 * (6 * (k * k) + 1)) * 5 ^ k := Nat.mul_le_mul_right _ hstep
        _ = 6 * ((6 * (k * k) + 1) * 5 ^ k) := by ring
        _ ≤ 6 * (1300 * 6 ^ k) := Nat.mul_le_mul_left 6 ih
        _ = 1300 * 6 ^ (k + 1) := by rw [pow_succ]; ring

private lemma tail_series_theta (θ : ℝ) (hθ : 2 / 3 < θ) (M : ℕ) :
    ∑ m ∈ Finset.range M, ((5 * m * m + m : ℕ) : ℝ) * (2 : ℝ) ^ (-(θ * (m : ℝ))) ≤ 6500 := by
  have h2r : (2 : ℝ) ^ (-θ) ≤ 2 / 3 := by
    have h1 : (2 : ℝ) ^ (-θ) ≤ (2 : ℝ) ^ (-(2 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hθ])
    have h2 : ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ 3 ≤ (2 / 3 : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(2 / 3 : ℝ))) 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hexp : -(2 / 3 : ℝ) * (3 : ℕ) = -2 := by norm_num
      rw [hexp, Real.rpow_neg (by norm_num), show (2 : ℝ) ^ (2 : ℝ) = 4 by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num]
      norm_num
    have h3 : (2 : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 2 / 3 := by
      by_contra hlt
      push Not at hlt
      have : (2 / 3 : ℝ) ^ 3 < ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ 3 :=
        pow_lt_pow_left₀ hlt (by norm_num) (by decide)
      linarith only [h2, this]
    linarith only [h1, h3]
  have hterm : ∀ m ∈ Finset.range M,
      ((5 * m * m + m : ℕ) : ℝ) * (2 : ℝ) ^ (-(θ * (m : ℝ))) ≤ 1300 * (4 / 5 : ℝ) ^ m := by
    intro m _
    have hpow : (2 : ℝ) ^ (-(θ * (m : ℝ))) = ((2 : ℝ) ^ (-θ)) ^ m := by
      rw [show -(θ * (m : ℝ)) = (-θ) * (m : ℝ) by ring,
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    rw [hpow]
    have h1 : ((2 : ℝ) ^ (-θ)) ^ m ≤ (2 / 3 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) h2r m
    have hle_m : 5 * m * m + m ≤ 6 * (m * m) + 1 := by nlinarith
    have h2 : ((6 * (m * m) + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ m ≤ 1300 * (4 / 5 : ℝ) ^ m := by
      have hN : (((6 * (m * m) + 1) * 5 ^ m : ℕ) : ℝ) ≤ ((1300 * 6 ^ m : ℕ) : ℝ) := by
        exact_mod_cast tail_sq_bound m
      push_cast at hN
      have hmul := mul_le_mul_of_nonneg_right hN (show (0 : ℝ) ≤ (2 / 15 : ℝ) ^ m by positivity)
      have hl : (6 * ((m : ℝ) * (m : ℝ)) + 1) * (5 : ℝ) ^ m * (2 / 15 : ℝ) ^ m =
          (6 * ((m : ℝ) * (m : ℝ)) + 1) * (2 / 3 : ℝ) ^ m := by
        rw [mul_assoc, ← mul_pow]; norm_num
      have hr : 1300 * (6 : ℝ) ^ m * (2 / 15 : ℝ) ^ m = 1300 * (4 / 5 : ℝ) ^ m := by
        rw [mul_assoc, ← mul_pow]; norm_num
      push_cast
      linarith only [hmul, hl, hr]
    have h3 : ((5 * m * m + m : ℕ) : ℝ) * ((2 : ℝ) ^ (-θ)) ^ m ≤
        ((6 * (m * m) + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ m :=
      mul_le_mul (by exact_mod_cast hle_m) h1 (by positivity) (Nat.cast_nonneg _)
    linarith only [h2, h3]
  have hsum : ∑ m ∈ Finset.range M, ((5 * m * m + m : ℕ) : ℝ) * (2 : ℝ) ^ (-(θ * (m : ℝ))) ≤
      1300 * ∑ m ∈ Finset.range M, (4 / 5 : ℝ) ^ m := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hgeom : ∑ m ∈ Finset.range M, (4 / 5 : ℝ) ^ m ≤ 5 := by
    rw [my_geom_sum_eq (by norm_num : (4 / 5 : ℝ) ≠ 1) M]
    have hpow_nn : (0 : ℝ) ≤ (4 / 5 : ℝ) ^ M := by positivity
    rw [div_le_iff_of_neg (by norm_num : (4 / 5 : ℝ) - 1 < 0)]
    linarith only [hpow_nn]
  linarith only [hsum, hgeom]

private noncomputable def Q_seq (a θ : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => ((θ + a) / (Q_seq a θ k + a)) * Q_seq a θ k

private noncomputable def E_seq (a θ : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => 5 + ((θ + a) / (Q_seq a θ k + a)) * E_seq a θ k

private lemma nat_le_two_pow (m : ℕ) : m ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide); rw [pow_succ]; omega

theorem Conjectures.Collatz.ImageEscapeSeries : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let J : ℕ → ℕ → ℕ := fun t x => ((Finset.range t).filter (fun i => V i x % 2 = 1)).card; let P : ℕ → ℕ → ℕ × ℕ := fun t x => (V t x, J t x); let I : ℕ → ℕ → Finset ℕ := fun n b => Finset.Ico b (b + 2 ^ n); let d : ℕ → ℕ → ℝ := fun j x => (3 : ℝ) ^ J j x / 2 ^ j; let μ : ℕ → ℕ → ℝ := fun A x => (Finset.range (A + 1)).inf' (by simp) (fun j => d j x); let R : (ℕ → ℕ) → ℝ → ℝ → Prop := fun A a θ => ∃ B : ℝ, 0 < B ∧ ∀ n b : ℕ, ∀ X ⊆ I n b, Set.InjOn (P (A n)) (↑X : Set ℕ) → (∑ x ∈ X, (μ (A n) x) ^ a) ≤ B * (2 : ℝ) ^ (θ * n); R (fun n => 5 * n) (396 / 1000) (9316198 / 10000000) → ∀ u : ℝ, 1 + (396 / 1000 : ℝ) / (9316198 / 10000000) < u → ∃ C : ℝ, 0 < C ∧ ∀ x z L : ℕ, Set.InjOn (fun i => V i x) (Set.Iio L) → (∑ i ∈ Finset.range L, let y : ℝ := 1 + |(V i x : ℝ) - z|; 1 / (y ^ (9316198 / 10000000 : ℝ) * (1 + Real.log y) ^ u)) ≤ C)) := by
  classical
  dsimp only
  intro hR u hu
  set a : ℝ := 396 / 1000
  set θ : ℝ := 9316198 / 10000000
  have ha : 0 < a := by norm_num [a]
  have hθ0 : 0 < θ := by norm_num [θ]
  have hθ1 : θ < 1 := by norm_num [θ]
  have hθ23 : 2 / 3 < θ := by norm_num [θ]
  have hratio : a / (θ + a) ≤ 1 / 2 := by norm_num [a, θ]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by
    have h1 : Real.log 2 < Real.log (Real.exp 1) :=
      Real.log_lt_log (by norm_num) (by have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith)
    rwa [Real.log_exp] at h1
  let P : ℕ → ℕ → ℕ × ℕ := fun t x => (V_c t x, J_c t x)
  let I : ℕ → ℕ → Finset ℕ := fun n b => Finset.Ico b (b + 2 ^ n)
  let N : ℕ → ℕ → ℕ → ℝ := fun t n b => (((I n b).image (P t)).card : ℝ)
  have hbase : ∃ C : ℝ, 0 < C ∧ ∀ n b t : ℕ, E_seq a θ 0 * (n : ℝ) ≤ (t : ℝ) →
      N t n b ≤ C * (((n : ℝ) + 1) ^ (a / θ) * (2 : ℝ) ^ (Q_seq a θ 0 * (n : ℝ))) := by
    refine ⟨1, by norm_num, ?_⟩
    intro n b t _
    have hcard : ((I n b).image (P t)).card ≤ 2 ^ n := by
      calc ((I n b).image (P t)).card ≤ (I n b).card := Finset.card_image_le
        _ = 2 ^ n := by simp [I]
    have hcardR : N t n b ≤ (2 : ℝ) ^ n := by dsimp only [N]; exact_mod_cast hcard
    have hpoly : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (a / θ) :=
      Real.one_le_rpow (by linarith only [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    have hQ0 : Q_seq a θ 0 = 1 := rfl
    rw [hQ0, one_mul, one_mul, Real.rpow_natCast]
    have h2_nn : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    nlinarith only [hcardR, hpoly, h2_nn]
  have hiter := image_weighted_iteration (fun n => 5 * n) a θ 5 ha hθ0 hθ1 (by norm_num)
    (fun n => by push_cast; linarith) hR (Q_seq a θ) (E_seq a θ) (le_of_lt hθ1) le_rfl le_rfl
    (fun k => ⟨rfl, rfl⟩) hbase
  obtain ⟨C0, hC0_pos, hC0_bd⟩ := hiter
  -- Bounds on Q_seq and E_seq
  have hQE : ∀ k : ℕ, θ ≤ Q_seq a θ k ∧ Q_seq a θ k ≤ 1 ∧
      Q_seq a θ k - θ ≤ (1 - θ) * (1 / 2 : ℝ) ^ k ∧ E_seq a θ k ≤ 5 * (k : ℝ) := by
    intro k
    induction k with
    | zero =>
      simp only [Q_seq, E_seq, pow_zero, mul_one, Nat.cast_zero, mul_zero]
      exact ⟨le_of_lt hθ1, le_rfl, le_rfl, le_rfl⟩
    | succ k ih =>
      rcases ih with ⟨hlo, hhi, hdiff, hE⟩
      set q := Q_seq a θ k
      have hqa : 0 < q + a := by linarith only [hlo, hθ0, ha]
      have hs_le1 : (θ + a) / (q + a) ≤ 1 := by rw [div_le_one hqa]; linarith only [hlo]
      have hs_pos : 0 < (θ + a) / (q + a) := by positivity
      have hq'_lo : θ ≤ (θ + a) / (q + a) * q := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hqa]; nlinarith only [hlo, ha]
      have hq'_hi : (θ + a) / (q + a) * q ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hqa]; nlinarith only [hlo, hhi, hθ0, hθ1, ha]
      have hq'_diff : (θ + a) / (q + a) * q - θ ≤ (1 - θ) * (1 / 2 : ℝ) ^ (k + 1) := by
        have hid : (θ + a) / (q + a) * q - θ = (a / (q + a)) * (q - θ) := by
          have hne : q + a ≠ 0 := ne_of_gt hqa
          field_simp; ring
        have hdiv : a / (q + a) ≤ a / (θ + a) :=
          div_le_div_of_nonneg_left (le_of_lt ha) (by linarith only [hθ0, ha]) (by linarith only [hlo])
        rw [hid, pow_succ]
        calc (a / (q + a)) * (q - θ) ≤ (1 / 2) * ((1 - θ) * (1 / 2 : ℝ) ^ k) :=
              mul_le_mul (le_trans hdiv hratio) hdiff (by linarith only [hlo]) (by norm_num)
          _ = (1 - θ) * ((1 / 2 : ℝ) ^ k * (1 / 2)) := by ring
      have hE_nn : 0 ≤ E_seq a θ k := by
        clear hlo hhi hdiff hE q hqa hs_le1 hs_pos hq'_lo hq'_hi hq'_diff
        induction k with
        | zero => simp [E_seq]
        | succ m ihm =>
          change 0 ≤ 5 + ((θ + a) / (Q_seq a θ m + a)) * E_seq a θ m
          have hq_nn : 0 ≤ Q_seq a θ m := by
            clear ihm
            induction m with
            | zero => simp [Q_seq]
            | succ j ihj =>
              change 0 ≤ ((θ + a) / (Q_seq a θ j + a)) * Q_seq a θ j
              positivity
          positivity
      have hE' : 5 + (θ + a) / (q + a) * E_seq a θ k ≤ 5 * ((k + 1 : ℕ) : ℝ) := by
        have h1 : (θ + a) / (q + a) * E_seq a θ k ≤ 1 * E_seq a θ k :=
          mul_le_mul_of_nonneg_right hs_le1 hE_nn
        rw [one_mul] at h1
        calc 5 + (θ + a) / (q + a) * E_seq a θ k ≤ 5 + E_seq a θ k := add_le_add le_rfl h1
          _ ≤ 5 + 5 * (k : ℝ) := add_le_add le_rfl hE
          _ = 5 * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      exact ⟨hq'_lo, hq'_hi, hq'_diff, hE'⟩
  -- Shell bound on N (5 * m * m + m) m b
  have hN_shell : ∀ m b : ℕ,
      N (5 * m * m + m) m b ≤ 2 * C0 * ((m : ℝ) + 1) ^ (a / θ) * (2 : ℝ) ^ (θ * (m : ℝ)) := by
    intro m b
    have hqem := hQE m
    have ht_ok : E_seq a θ m * (m : ℝ) + (m : ℝ) ≤ ((5 * m * m + m : ℕ) : ℝ) := by
      push_cast
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hmul : E_seq a θ m * (m : ℝ) ≤ (5 * (m : ℝ)) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right hqem.2.2.2 hm_nn
      linarith only [hmul]
    have h1 : N (5 * m * m + m) m b ≤ C0 * (((m : ℝ) + 1) ^ (a / θ) * (2 : ℝ) ^ (Q_seq a θ m * (m : ℝ))) :=
      hC0_bd m b (5 * m * m + m) m ht_ok
    have hpow : (2 : ℝ) ^ (Q_seq a θ m * (m : ℝ)) ≤ 2 * (2 : ℝ) ^ (θ * (m : ℝ)) := by
      have hsp : Q_seq a θ m * (m : ℝ) = θ * (m : ℝ) + (Q_seq a θ m - θ) * (m : ℝ) := by ring
      rw [hsp, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      have hexp : (Q_seq a θ m - θ) * (m : ℝ) ≤ 1 := by
        have hm_pow : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast nat_le_two_pow m
        have hmul : (Q_seq a θ m - θ) * (m : ℝ) ≤ ((1 - θ) * (1 / 2 : ℝ) ^ m) * (2 : ℝ) ^ m :=
          mul_le_mul hqem.2.2.1 hm_pow (Nat.cast_nonneg m) (by positivity)
        have hcan : (1 / 2 : ℝ) ^ m * (2 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
        rw [mul_assoc, hcan, mul_one] at hmul
        linarith only [hmul, hθ0]
      have h2e : (2 : ℝ) ^ ((Q_seq a θ m - θ) * (m : ℝ)) ≤ 2 := by
        calc (2 : ℝ) ^ ((Q_seq a θ m - θ) * (m : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
          _ = 2 := Real.rpow_one 2
      nlinarith only [h2e, Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (θ * (m : ℝ))]
    have hmul2 : C0 * (((m : ℝ) + 1) ^ (a / θ) * (2 : ℝ) ^ (Q_seq a θ m * (m : ℝ))) ≤
        C0 * (((m : ℝ) + 1) ^ (a / θ) * (2 * (2 : ℝ) ^ (θ * (m : ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) (le_of_lt hC0_pos)
    have heq : C0 * (((m : ℝ) + 1) ^ (a / θ) * (2 * (2 : ℝ) ^ (θ * (m : ℝ)))) =
        2 * C0 * ((m : ℝ) + 1) ^ (a / θ) * (2 : ℝ) ^ (θ * (m : ℝ)) := by ring
    linarith only [h1, hmul2, heq]
  -- Summable p-series with exponent u - a / θ > 1
  have hu_pos : 0 < u := by
    have : (0 : ℝ) < a / θ := by positivity
    linarith only [hu, this]
  have hp_gt1 : 1 < u - a / θ := by linarith only [hu]
  have hsumm : Summable (fun k : ℕ => ((k : ℝ) ^ (u - a / θ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hp_gt1
  set S_inf : ℝ := ∑' k : ℕ, ((k : ℝ) ^ (u - a / θ))⁻¹
  have hS_inf_nn : 0 ≤ S_inf := tsum_nonneg (fun k => by positivity)
  set Cfinal : ℝ := 6500 + (8 * C0 / (Real.log 2) ^ u) * S_inf
  refine ⟨Cfinal, by positivity, ?_⟩
  intro x z L hinj
  let d : ℕ → ℕ := fun i => 1 + Int.natAbs ((V_c i x : ℤ) - (z : ℤ))
  let sh : ℕ → ℕ := fun i => Nat.log 2 (d i)
  let M : ℕ := (Finset.range L).sup sh + 1
  let fval : ℕ → ℝ := fun i =>
    let y : ℝ := 1 + |(V_c i x : ℝ) - (z : ℝ)|
    1 / (y ^ θ * (1 + Real.log y) ^ u)
  change ∑ i ∈ Finset.range L, fval i ≤ Cfinal
  have hy_eq : ∀ i : ℕ, 1 + |(V_c i x : ℝ) - (z : ℝ)| = (d i : ℝ) := by
    intro i
    dsimp only [d]
    have habs : |(V_c i x : ℝ) - (z : ℝ)| = (Int.natAbs ((V_c i x : ℤ) - (z : ℤ)) : ℝ) := by
      have h1 : (V_c i x : ℝ) - (z : ℝ) = (((V_c i x : ℤ) - (z : ℤ) : ℤ) : ℝ) := by push_cast; rfl
      rw [h1, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs]; push_cast; rfl
  have hmaps_sh : ∀ i ∈ Finset.range L, sh i ∈ Finset.range M := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hi))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_sh]
  have hshell_bd : ∀ m ∈ Finset.range M,
      ∑ i ∈ (Finset.range L).filter (fun i => sh i = m), fval i ≤
        ((5 * m * m + m : ℕ) : ℝ) * (2 : ℝ) ^ (-(θ * (m : ℝ))) +
          (8 * C0 / (Real.log 2) ^ u) * ((((m + 1 : ℕ) : ℝ) ^ (u - a / θ))⁻¹) := by
    intro m _
    set tm : ℕ := 5 * m * m + m
    set Em := (Finset.range L).filter (fun i => sh i = m)
    set E_main := Em.filter (fun i => i + tm < L)
    set E_tail := Em.filter (fun i => ¬(i + tm < L))
    have hEm_split : ∑ i ∈ Em, fval i = (∑ i ∈ E_main, fval i) + (∑ i ∈ E_tail, fval i) :=
      (Finset.sum_filter_add_sum_filter_not Em (fun i => i + tm < L) fval).symm
    have hy_ge : ∀ i ∈ Em, (2 : ℝ) ^ m ≤ (d i : ℝ) := by
      intro i hi
      have hsh : Nat.log 2 (d i) = m := (Finset.mem_filter.mp hi).2
      have hd_ne : d i ≠ 0 := by dsimp only [d]; omega
      have hnat : 2 ^ m ≤ d i := by rw [← hsh]; exact Nat.pow_log_le_self 2 hd_ne
      exact_mod_cast hnat
    have hf_le_pow : ∀ i ∈ Em, fval i ≤ (2 : ℝ) ^ (-(θ * (m : ℝ))) := by
      intro i hi
      dsimp only [fval]; rw [hy_eq i]
      have h1 : (2 : ℝ) ^ (θ * (m : ℝ)) ≤ (d i : ℝ) ^ θ := by
        have h := Real.rpow_le_rpow (by positivity) (hy_ge i hi) (le_of_lt hθ0)
        rw [← Real.rpow_natCast 2 m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm] at h
        exact h
      have hd1 : 1 ≤ d i := by dsimp only [d]; omega
      have hlog_nn : 0 ≤ Real.log (d i : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
      have h2 : (1 : ℝ) ≤ (1 + Real.log (d i : ℝ)) ^ u :=
        Real.one_le_rpow (by linarith only [hlog_nn]) (le_of_lt hu_pos)
      have hden : (2 : ℝ) ^ (θ * (m : ℝ)) ≤ (d i : ℝ) ^ θ * (1 + Real.log (d i : ℝ)) ^ u := by
        nlinarith only [h1, h2, Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (θ * (m : ℝ))]
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div]
      exact inv_anti₀ (by positivity) hden
    have hf_le_full : ∀ i ∈ Em,
        fval i ≤ (2 : ℝ) ^ (-(θ * (m : ℝ))) / ((Real.log 2) ^ u * (((m + 1 : ℕ) : ℝ) ^ u)) := by
      intro i hi
      dsimp only [fval]; rw [hy_eq i]
      have h1 : (2 : ℝ) ^ (θ * (m : ℝ)) ≤ (d i : ℝ) ^ θ := by
        have h := Real.rpow_le_rpow (by positivity) (hy_ge i hi) (le_of_lt hθ0)
        rw [← Real.rpow_natCast 2 m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm] at h
        exact h
      have hlog_ge : (m : ℝ) * Real.log 2 ≤ Real.log (d i : ℝ) := by
        have h := Real.log_le_log (by positivity) (hy_ge i hi); rwa [Real.log_pow] at h
      have hlin : Real.log 2 * ((m + 1 : ℕ) : ℝ) ≤ 1 + Real.log (d i : ℝ) := by
        push_cast; linarith only [hlog_ge, hlog2_lt1]
      have h2 : (Real.log 2) ^ u * (((m + 1 : ℕ) : ℝ) ^ u) ≤ (1 + Real.log (d i : ℝ)) ^ u := by
        rw [← Real.mul_rpow (le_of_lt hlog2_pos) (Nat.cast_nonneg _)]
        exact Real.rpow_le_rpow (by positivity) hlin (le_of_lt hu_pos)
      have hden : (2 : ℝ) ^ (θ * (m : ℝ)) * ((Real.log 2) ^ u * (((m + 1 : ℕ) : ℝ) ^ u)) ≤
          (d i : ℝ) ^ θ * (1 + Real.log (d i : ℝ)) ^ u :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div, div_eq_mul_inv]
      have hinv := inv_anti₀ (by positivity) hden
      have hrew : ((2 : ℝ) ^ (θ * (m : ℝ)) * ((Real.log 2) ^ u * (((m + 1 : ℕ) : ℝ) ^ u)))⁻¹ =
          ((2 : ℝ) ^ (θ * (m : ℝ)))⁻¹ * ((Real.log 2) ^ u * (((m + 1 : ℕ) : ℝ) ^ u))⁻¹ := by rw [mul_inv]
      linarith only [hinv, hrew]
    have htail_card : E_tail.card ≤ tm := by
      have hsub : E_tail ⊆ Finset.Ico (L - tm) L := by
        intro i hi
        have hiL : i < L := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
        have hnot : ¬(i + tm < L) := (Finset.mem_filter.mp hi).2
        exact Finset.mem_Ico.mpr ⟨by omega, hiL⟩
      calc E_tail.card ≤ (Finset.Ico (L - tm) L).card := Finset.card_le_card hsub
        _ = L - (L - tm) := Nat.card_Ico _ _
        _ ≤ tm := by omega
    have hsum_tail : ∑ i ∈ E_tail, fval i ≤ (tm : ℝ) * (2 : ℝ) ^ (-(θ * (m : ℝ))) := by
      calc ∑ i ∈ E_tail, fval i
          ≤ ∑ _i ∈ E_tail, (2 : ℝ) ^ (-(θ * (m : ℝ))) :=
            Finset.sum_le_sum (fun i hi => hf_le_pow i (Finset.mem_filter.mp hi).1)
        _ = (E_tail.card : ℝ) * (2 : ℝ) ^ (-(θ * (m : ℝ))) := by simp
        _ ≤ (tm : ℝ) * (2 : ℝ) ^ (-(θ * (m : ℝ))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast htail_card) (by positivity)
    -- Bound E_main.card via 4 intervals and N tm m B
    have hmain_card : (E_main.card : ℝ) ≤ 8 * C0 * ((m : ℝ) + 1) ^ (a / θ) * (2 : ℝ) ^ (θ * (m : ℝ)) := by
      set A0 : ℕ := z - 2 ^ (m + 1)
      let Ij : ℕ → Finset ℕ := fun j =>
        (Finset.range L).filter (fun i => i + tm < L ∧ A0 + j * 2 ^ m ≤ V_c i x ∧ V_c i x < (A0 + j * 2 ^ m) + 2 ^ m)
      have hcov : E_main ⊆ Ij 0 ∪ Ij 1 ∪ Ij 2 ∪ Ij 3 := by
        intro i hi
        have hiEm := (Finset.mem_filter.mp hi).1
        have hiL : i < L := Finset.mem_range.mp (Finset.mem_filter.mp hiEm).1
        have hsh : Nat.log 2 (d i) = m := (Finset.mem_filter.mp hiEm).2
        have him : i + tm < L := (Finset.mem_filter.mp hi).2
        have hd_lt : d i < 2 ^ (m + 1) := by rw [← hsh]; exact Nat.lt_pow_succ_log_self (by decide) (d i)
        have hdiff_lt : Int.natAbs ((V_c i x : ℤ) - (z : ℤ)) < 2 ^ (m + 1) := by dsimp only [d] at hd_lt; omega
        have hV_lo : A0 ≤ V_c i x := by dsimp only [A0]; omega
        have hV_hi : V_c i x < A0 + 4 * 2 ^ m := by
          have h2m : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
          dsimp only [A0]; omega
        simp only [Finset.mem_union, Ij, Finset.mem_filter, Finset.mem_range]
        by_cases h1 : V_c i x < A0 + 2 ^ m
        · left; left; left; exact ⟨hiL, him, by omega, by omega⟩
        · by_cases h2 : V_c i x < A0 + 2 * 2 ^ m
          · left; left; right; exact ⟨hiL, him, by omega, by omega⟩
          · by_cases h3 : V_c i x < A0 + 3 * 2 ^ m
            · left; right; exact ⟨hiL, him, by omega, by omega⟩
            · right; exact ⟨hiL, him, by omega, by omega⟩
      have hIj_le : ∀ j : ℕ, ((Ij j).card : ℝ) ≤ N tm m (A0 + j * 2 ^ m) := by
        intro j
        have hmaps : ∀ i ∈ Ij j, P tm (V_c i x) ∈ (I m (A0 + j * 2 ^ m)).image (P tm) := by
          intro i hi
          have hf := (Finset.mem_filter.mp hi).2
          exact Finset.mem_image_of_mem (P tm) (Finset.mem_Ico.mpr ⟨hf.2.1, hf.2.2⟩)
        have hinj_j : Set.InjOn (fun i => P tm (V_c i x)) (Ij j) := by
          intro i₁ hi₁ i₂ hi₂ heq
          have h1 : i₁ + tm < L := (Finset.mem_filter.mp hi₁).2.1
          have h2 : i₂ + tm < L := (Finset.mem_filter.mp hi₂).2.1
          have hVeq : V_c (i₁ + tm) x = V_c (i₂ + tm) x := by
            rw [V_c_add i₁ tm x, V_c_add i₂ tm x]
            dsimp only [P] at heq
            exact congr_arg Prod.fst (show (V_c tm (V_c i₁ x), J_c tm (V_c i₁ x)) = (V_c tm (V_c i₂ x), J_c tm (V_c i₂ x)) from heq)
          have hidx := hinj h1 h2 hVeq
          omega
        have hc := Finset.card_le_card_of_injOn (fun i => P tm (V_c i x)) hmaps hinj_j
        dsimp only [N]; exact_mod_cast hc
      have hc : E_main.card ≤ (Ij 0).card + (Ij 1).card + (Ij 2).card + (Ij 3).card := by
        calc E_main.card ≤ (Ij 0 ∪ Ij 1 ∪ Ij 2 ∪ Ij 3).card := Finset.card_le_card hcov
          _ ≤ (Ij 0 ∪ Ij 1 ∪ Ij 2).card + (Ij 3).card := Finset.card_union_le _ _
          _ ≤ (Ij 0 ∪ Ij 1).card + (Ij 2).card + (Ij 3).card := by linarith [Finset.card_union_le (Ij 0 ∪ Ij 1) (Ij 2)]
          _ ≤ (Ij 0).card + (Ij 1).card + (Ij 2).card + (Ij 3).card := by linarith [Finset.card_union_le (Ij 0) (Ij 1)]
      have hcR : (E_main.card : ℝ) ≤ ((Ij 0).card : ℝ) + ((Ij 1).card : ℝ) + ((Ij 2).card : ℝ) + ((Ij 3).card : ℝ) := by
        exact_mod_cast hc
      have h0 := le_trans (hIj_le 0) (hN_shell m (A0 + 0 * 2 ^ m))
      have h1 := le_trans (hIj_le 1) (hN_shell m (A0 + 1 * 2 ^ m))
      have h2 := le_trans (hIj_le 2) (hN_shell m (A0 + 2 * 2 ^ m))
      have h3 := le_trans (hIj_le 3) (hN_shell m (A0 + 3 * 2 ^ m))
      linarith only [hcR, h0, h1, h2, h3]
    have hsum_main : ∑ i ∈ E_main, fval i ≤
        (8 * C0 / (Real.log 2) ^ u) * ((((m + 1 : ℕ) : ℝ) ^ (u - a / θ))⁻¹) := by
      have h1 : ∑ i ∈ E_main, fval i ≤
          (E_main.card : ℝ) * ((2 : ℝ) ^ (-(θ * (m : ℝ))) / ((Real.log 2) ^ u * (((m + 1 : ℕ) : ℝ) ^ u))) := by
        calc ∑ i ∈ E_main, fval i
            ≤ ∑ _i ∈ E_main, ((2 : ℝ) ^ (-(θ * (m : ℝ))) / ((Real.log 2) ^ u * (((m + 1 : ℕ) : ℝ) ^ u))) :=
              Finset.sum_le_sum (fun i hi => hf_le_full i (Finset.mem_filter.mp hi).1)
          _ = _ := by simp
      have h2 : (E_main.card : ℝ) * ((2 : ℝ) ^ (-(θ * (m : ℝ))) / ((Real.log 2) ^ u * (((m + 1 : ℕ) : ℝ) ^ u))) ≤
          (8 * C0 * ((m : ℝ) + 1) ^ (a / θ) * (2 : ℝ) ^ (θ * (m : ℝ))) *
            ((2 : ℝ) ^ (-(θ * (m : ℝ))) / ((Real.log 2) ^ u * (((m + 1 : ℕ) : ℝ) ^ u))) :=
        mul_le_mul_of_nonneg_right hmain_card (by positivity)
      have hcancel : (2 : ℝ) ^ (θ * (m : ℝ)) * (2 : ℝ) ^ (-(θ * (m : ℝ))) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
      have hm1_eq : (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; rfl
      have hpow_ratio : (((m + 1 : ℕ) : ℝ) ^ (a / θ)) / (((m + 1 : ℕ) : ℝ) ^ u) =
          ((((m + 1 : ℕ) : ℝ) ^ (u - a / θ))⁻¹) := by
        rw [← Real.rpow_sub (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)),
            ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ))]
        congr 1; ring
      have heq : (8 * C0 * ((m : ℝ) + 1) ^ (a / θ) * (2 : ℝ) ^ (θ * (m : ℝ))) *
          ((2 : ℝ) ^ (-(θ * (m : ℝ))) / ((Real.log 2) ^ u * (((m + 1 : ℕ) : ℝ) ^ u))) =
          (8 * C0 / (Real.log 2) ^ u) * ((((m + 1 : ℕ) : ℝ) ^ (u - a / θ))⁻¹) := by
        rw [hm1_eq]
        calc _ = (8 * C0 / (Real.log 2) ^ u) * ((2 : ℝ) ^ (θ * (m : ℝ)) * (2 : ℝ) ^ (-(θ * (m : ℝ)))) *
              ((((m + 1 : ℕ) : ℝ) ^ (a / θ)) / (((m + 1 : ℕ) : ℝ) ^ u)) := by ring
          _ = (8 * C0 / (Real.log 2) ^ u) * 1 * ((((m + 1 : ℕ) : ℝ) ^ (u - a / θ))⁻¹) := by rw [hcancel, hpow_ratio]
          _ = (8 * C0 / (Real.log 2) ^ u) * ((((m + 1 : ℕ) : ℝ) ^ (u - a / θ))⁻¹) := by ring
      linarith only [h1, h2, heq]
    change ∑ i ∈ Em, fval i ≤ _
    rw [hEm_split]
    have hadd := add_le_add hsum_main hsum_tail
    dsimp only [tm] at hadd
    linarith only [hadd]
  have htot1 := Finset.sum_le_sum hshell_bd
  rw [Finset.sum_add_distrib] at htot1
  have hm_fac : ∑ m ∈ Finset.range M, (8 * C0 / (Real.log 2) ^ u) * ((((m + 1 : ℕ) : ℝ) ^ (u - a / θ))⁻¹) =
      (8 * C0 / (Real.log 2) ^ u) * ∑ m ∈ Finset.range M, ((((m + 1 : ℕ) : ℝ) ^ (u - a / θ))⁻¹) :=
    (Finset.mul_sum _ _ _).symm
  rw [hm_fac] at htot1
  have htail := tail_series_theta θ hθ23 M
  have hpser : ∑ m ∈ Finset.range M, ((((m + 1 : ℕ) : ℝ) ^ (u - a / θ))⁻¹) ≤ S_inf := by
    have hmap : ∑ m ∈ Finset.range M, ((((m + 1 : ℕ) : ℝ) ^ (u - a / θ))⁻¹) =
        ∑ k ∈ (Finset.range M).map ⟨Nat.succ, Nat.succ_injective⟩, (((k : ℝ) ^ (u - a / θ))⁻¹) := by
      rw [Finset.sum_map]; rfl
    rw [hmap]
    exact hsumm.sum_le_tsum _ (fun k _ => by positivity)
  have hmain_tot : (8 * C0 / (Real.log 2) ^ u) * ∑ m ∈ Finset.range M, ((((m + 1 : ℕ) : ℝ) ^ (u - a / θ))⁻¹) ≤
      (8 * C0 / (Real.log 2) ^ u) * S_inf :=
    mul_le_mul_of_nonneg_left hpser (by positivity)
  exact le_trans htot1 (add_le_add htail hmain_tot)
