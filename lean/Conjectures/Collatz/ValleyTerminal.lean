import Mathlib
import Conjectures.Collatz.ValleyCrossing
import Conjectures.Collatz.ValleyAbsolute
import Conjectures.Collatz.ValleyReplay
import Conjectures.Collatz.ValleyGroup

set_option maxHeartbeats 1000000 in
theorem Conjectures.Collatz.ValleyTerminal : (by
  classical
  exact (
    let T : ℕ → ℕ := fun a => if a % 2 = 0 then a / 2 else (3 * a + 1) / 2
    let path : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun m x k e =>
      (∀ i : ℕ, i ≤ m → x i % 2 = 1) ∧
      (∀ i : ℕ, i < m → 0 < k i ∧ 0 < e i ∧
        2 ^ k i * (2 ^ e i * x (i + 1) + 1) = 3 ^ k i * (x i + 1))
    let K : (ℕ → ℕ) → ℕ → ℕ := fun k j => ∑ i ∈ Finset.range j, k i
    let N : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ := fun k e j =>
      ∑ i ∈ Finset.range j, (k i + e i)
    let G : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → ℝ := fun m x k e =>
      (2 : ℝ) ^ (N k e m) * (x m : ℝ) / (3 ^ (K k m) * (x 0 : ℝ))
    let dist : ℕ → ℕ → ℕ := fun a d => min (a % d) (d - a % d)
    ∀ (m : ℕ) (x k e : ℕ → ℕ), 0 < m → path m x k e →
    
    ∀ (τ t X R H F A D M V C : ℕ) (B : ℕ → ℕ) (L U : ℝ),
    τ < t → t < m → 0 < X → 0 < R → 0 < H → 0 < F → 0 < D →
    (∀ i : ℕ, i ≤ m → X ≤ x i) → x 0 < A →
    3 ^ (H-1) * (X+1) ≤ 2 ^ H * R * X →
    F * 2 ^ H < 3 ^ H → F * m * (X+1) + m < R * X →
    x τ < B τ →
    (∀ i : ℕ, τ ≤ i → i < t → R * B i ≤ B (i+1)) →
    (∀ i : ℕ, t ≤ i → i < m → B t ≤ x i) →
    K k (t-1) ≤ M → N k e (t-1) ≤ V →
    L ≤ G m x k e → G m x k e ≤ U →
    (C ≤ N k e m ∨ x m = x 0) →
    let ρ := F * 2 ^ H
    (∀ s v : ℕ, s ≤ M → s ≤ v → v ≤ V →
      ∃ n w g : ℕ, n ≤ v ∧ v ≤ n+w ∧
        (g : ℝ) * 2 ^ (n+H) ≤ D * L * 3 ^ s ∧
        D * U * 3 ^ s < ((g : ℝ) + 2) * 2 ^ (n+H) ∧
        ∀ a : ℕ, X ≤ a → a < A → a % 2 = 1 →
        ρ * dist (g * a) D < D * 2 ^ w + 2 * a * ρ →
        ∃ u : ℕ, u ≤ C ∧ T^[u] a < X) → False)) := by
  dsimp only
  intro m x k e hm hpath τ t X R H F A D M V C B L U
    hτt htm hX hR hH hF hD hlow hx0A hpow hFH hbudget hxτB hgrow htail
    hKM hNV hLG hGU hCm hcov
  have hodd : ∀ i ≤ m, x i % 2 = 1 := hpath.1
  have hx0pos : 0 < x 0 := by have := hodd 0 (Nat.zero_le m); omega
  have hxmpos : 0 < x m := by have := hodd m le_rfl; omega
  have htail' : ∀ i : ℕ, t ≤ i → i ≤ m - 1 → B t ≤ x i := by
    intro i hti hi
    apply htail i hti
    omega
  have hcross := Conjectures.Collatz.ValleyCrossing
  dsimp only at hcross
  obtain ⟨j, hj1, hj2, hj3, hj4, hj5, hj6⟩ := hcross m x k e hm hpath τ t (m - 1) X R H B
    hτt (by omega) (by omega) hX hR hH hlow hpow hxτB hgrow htail'
  have hjm : j < m := by omega
  have hj_le_tm1 : j ≤ t - 1 := by omega
  let s : ℕ := ∑ i ∈ Finset.range j, k i
  let v : ℕ := ∑ i ∈ Finset.range j, (k i + e i)
  have hs_le_v : s ≤ v := by
    apply Finset.sum_le_sum
    intro i hi
    omega
  have hs_le_tm1 : s ≤ ∑ i ∈ Finset.range (t - 1), k i := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      simp only [Finset.mem_range] at hi ⊢
      omega
    · intro i hi hi2
      omega
  have hv_le_tm1 : v ≤ ∑ i ∈ Finset.range (t - 1), (k i + e i) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      simp only [Finset.mem_range] at hi ⊢
      omega
    · intro i hi hi2
      omega
  have hs_le_M : s ≤ M := le_trans hs_le_tm1 hKM
  have hv_le_V : v ≤ V := le_trans hv_le_tm1 hNV
  obtain ⟨n, w, g, hn_le_v, hv_le_nw, hcov1, hcov2, hres⟩ :=
    hcov s v hs_le_M hs_le_v hv_le_V
  have habs := Conjectures.Collatz.ValleyAbsolute
  dsimp only at habs
  have hW_abs := habs m x k e hm hpath j m X R H F hjm (Or.inl rfl) hX (hlow j (le_of_lt hjm)) hF hj4 hFH hbudget
    (by
      intro i hji him
      exact hj6 i hji (by omega))
  -- Simplify W at b = m: δ = 0 and 1 - 0 = 1
  have hδ0 : (if m = m then (0 : ℝ) else
      ((3 : ℝ) ^ k m - 2 ^ k m) / 2 ^ (k m + e m)) = 0 := by simp
  simp only [if_true, zero_div, sub_zero, mul_one] at hW_abs
  have hx0R : (0 : ℝ) < (x 0 : ℝ) := by exact_mod_cast hx0pos
  have hxmR : (0 : ℝ) < (x m : ℝ) := by exact_mod_cast hxmpos
  have h2Npos : (0 : ℝ) < (2 : ℝ) ^ v := by positivity
  have h3spos : (0 : ℝ) < (3 : ℝ) ^ s := by positivity
  -- Let Wval be the simplified W expression
  let Wval : ℝ := ((2 : ℝ) ^ (∑ i ∈ Finset.range m, (k i + e i)) * (x m : ℝ) /
      (3 ^ (∑ i ∈ Finset.range m, k i) * (x 0 : ℝ))) * (x 0 : ℝ) * (3 : ℝ) ^ s / (2 : ℝ) ^ v
  have hF_W : (F : ℝ) * |Wval - ((x j : ℝ) + 1)| < 1 := hW_abs
  let Gval : ℝ := (2 : ℝ) ^ (∑ i ∈ Finset.range m, (k i + e i)) * (x m : ℝ) /
      (3 ^ (∑ i ∈ Finset.range m, k i) * (x 0 : ℝ))
  have hGval_eq : Gval = Wval * (2 : ℝ) ^ v / ((x 0 : ℝ) * (3 : ℝ) ^ s) := by
    simp only [Gval, Wval]
    field_simp
  have hLGval : L ≤ Gval := hLG
  have hGUval : Gval ≤ U := hGU
  let θ : ℝ := Gval * (3 : ℝ) ^ s / (2 : ℝ) ^ (n + H)
  have hnH_pos : (0 : ℝ) < (2 : ℝ) ^ (n + H) := by positivity
  have h2N_v_pos : (0 : ℝ) < (2 : ℝ) ^ v := h2Npos
  have hgDθ : (g : ℝ) ≤ (D : ℝ) * θ := by
    have hD3_pos : (0 : ℝ) < (D : ℝ) * (3 : ℝ) ^ s := by positivity
    have h1 : (g : ℝ) * (2 : ℝ) ^ (n + H) ≤ (D : ℝ) * Gval * (3 : ℝ) ^ s := by
      have hLG_mul := mul_le_mul_of_nonneg_right hLGval (le_of_lt h3spos)
      nlinarith [hcov1, hLG_mul]
    have h2 : (D : ℝ) * Gval * (3 : ℝ) ^ s = ((D : ℝ) * θ) * (2 : ℝ) ^ (n + H) := by
      simp only [θ]
      field_simp <;> ring
    rw [h2] at h1
    exact le_of_mul_le_mul_right (by linarith) hnH_pos
  have hDθg : (D : ℝ) * θ < (g : ℝ) + 2 := by
    have h3spos' : (0 : ℝ) < (3 : ℝ) ^ s := h3spos
    have hGU_mul := mul_le_mul_of_nonneg_left hGUval (le_of_lt (show (0 : ℝ) < (D : ℝ) * (3 : ℝ) ^ s by positivity))
    have h2 : (D : ℝ) * Gval * (3 : ℝ) ^ s = ((D : ℝ) * θ) * (2 : ℝ) ^ (n + H) := by
      simp only [θ]
      field_simp <;> ring
    have hU_ineq : (D : ℝ) * U * (3 : ℝ) ^ s < ((g : ℝ) + 2) * (2 : ℝ) ^ (n + H) := hcov2
    have hchain : ((D : ℝ) * θ) * (2 : ℝ) ^ (n + H) < ((g : ℝ) + 2) * (2 : ℝ) ^ (n + H) := by
      have hDmul : (D : ℝ) * Gval * (3 : ℝ) ^ s ≤ (D : ℝ) * U * (3 : ℝ) ^ s := by
        have h' := mul_le_mul_of_nonneg_left hGUval (le_of_lt (show (0 : ℝ) < (D : ℝ) by exact_mod_cast hD))
        nlinarith [h']
      rw [h2] at hDmul
      linarith
    exact lt_of_mul_lt_mul_right hchain (le_of_lt hnH_pos)
  -- Compute θ * x0 = Wval * 2^v / 2^(n+H)
  have hθx0 : θ * (x 0 : ℝ) = Wval * (2 : ℝ) ^ v / (2 : ℝ) ^ (n + H) := by
    simp only [θ]
    rw [hGval_eq]
    field_simp
  -- Choose z = (x j + 1) / 2^H using 2^H ∣ x j + 1
  have hz_def : (2 : ℝ) ^ H * (((x j + 1) / 2 ^ H : ℕ) : ℝ) = (x j : ℝ) + 1 := by
    have hnat : 2 ^ H * ((x j + 1) / 2 ^ H) = x j + 1 := Nat.mul_div_cancel' hj5
    have hcast := congrArg (fun t : ℕ => (t : ℝ)) hnat
    push_cast at hcast
    push_cast at hcast ⊢
    linarith
  let z : ℕ := (x j + 1) / 2 ^ H
  have hv_nat : n + (v - n) = v := by omega
  have hv_eq : v = ∑ i ∈ Finset.range j, (k i + e i) := rfl
  let hv_idx : ℕ := ∑ i ∈ Finset.range j, (k i + e i)
  have hv_eq2 : v = hv_idx := rfl
  have hvsub_eq : v - n = ∑ i ∈ Finset.range j, (k i + e i) - n := by omega
  let hExp : ℕ := v - n
  have hh_le_w : hExp ≤ w := by
    have h1 : v ≤ n + w := hv_le_nw
    dsimp only [hExp]
    omega
  have hθ_err : ((F * 2 ^ H : ℕ) : ℝ) * |θ * (x 0 : ℝ) / (1 : ℕ) - (2 : ℝ) ^ hExp * (z : ℝ)| < (2 : ℝ) ^ hExp := by
    have hd1 : θ * (x 0 : ℝ) / ((1 : ℕ) : ℝ) = θ * (x 0 : ℝ) := by norm_num
    rw [hd1, hθx0, mul_div_assoc]
    have hsplit : (2 : ℝ) ^ v / (2 : ℝ) ^ (n + H) = (2 : ℝ) ^ hExp / (2 : ℝ) ^ H := by
      have h1 : v = n + hExp := by dsimp only [hExp]; omega
      have h2 : n + H + hExp = n + (hExp + H) := by ring
      rw [h1]
      rw [pow_add (2 : ℝ) n hExp, pow_add (2 : ℝ) n H]
      field_simp
    rw [hsplit]
    have hzR : (2 : ℝ) ^ H * (z : ℝ) = (x j : ℝ) + 1 := hz_def
    have hcombine : Wval * ((2 : ℝ) ^ hExp / (2 : ℝ) ^ H) - (2 : ℝ) ^ hExp * (z : ℝ)
        = ((2 : ℝ) ^ hExp / (2 : ℝ) ^ H) * (Wval - ((x j : ℝ) + 1)) := by
      have h2H : (2 : ℝ) ^ H ≠ 0 := by positivity
      rw [← hzR]
      field_simp <;> ring
    rw [hcombine]
    have habs_eq : |((2 : ℝ) ^ hExp / (2 : ℝ) ^ H) * (Wval - ((x j : ℝ) + 1))|
        = ((2 : ℝ) ^ hExp / (2 : ℝ) ^ H) * |Wval - ((x j : ℝ) + 1)| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ hExp / (2 : ℝ) ^ H)]
    rw [habs_eq]
    have hF_abs : (F : ℝ) * |Wval - ((x j : ℝ) + 1)| < 1 := hF_W
    have hcast_ρ : ((F * 2 ^ H : ℕ) : ℝ) = (F : ℝ) * (2 : ℝ) ^ H := by push_cast; ring
    rw [hcast_ρ]
    have hpos_factor : (0 : ℝ) < (2 : ℝ) ^ hExp / (2 : ℝ) ^ H := by positivity
    have h2h_pos : (0 : ℝ) < (2 : ℝ) ^ hExp := by positivity
    have hstep : (F : ℝ) * (2 : ℝ) ^ H * (((2 : ℝ) ^ hExp / (2 : ℝ) ^ H) * |Wval - ((x j : ℝ) + 1)|)
        = (2 : ℝ) ^ hExp * ((F : ℝ) * |Wval - ((x j : ℝ) + 1)|) := by
      field_simp <;> ring
    rw [hstep]
    have hmul := mul_lt_mul_of_pos_left hF_abs h2h_pos
    simpa using hmul
  have hvg := Conjectures.Collatz.ValleyGroup
  dsimp only at hvg
  have hdist_bound := hvg (x 0) 1 D (F * 2 ^ H) g hExp w z θ
    hx0pos (by norm_num) hD (by positivity) hh_le_w hgDθ hDθg hθ_err
  have hdist_bound' : (F * 2 ^ H) * (min ((g * x 0) % D) (D - (g * x 0) % D)) < D * 2 ^ w + 2 * x 0 * (F * 2 ^ H) := by
    simpa using hdist_bound
  have hx0_odd : x 0 % 2 = 1 := hodd 0 (Nat.zero_le m)
  obtain ⟨u, hu_C, hu_lt⟩ := hres (x 0) (hlow 0 (Nat.zero_le m)) hx0A hx0_odd hdist_bound'
  -- Contradict via ValleyReplay
  have hrep := Conjectures.Collatz.ValleyReplay
  dsimp only at hrep
  have hrep2 := (hrep m x k e hm hpath X hlow).2 u
  have hcase : u ≤ (∑ i ∈ Finset.range m, (k i + e i)) ∨ x m = x 0 := by
    rcases hCm with hC | hxm
    · exact Or.inl (le_trans hu_C hC)
    · exact Or.inr hxm
  have hge := hrep2 hcase
  exact not_lt_of_ge hge hu_lt
