import Conjectures.Goldbach.DswBreachCut.CellModelClosure

noncomputable section

open Polynomial Finset UniqueFactorizationMonoid
open BreachPort
open scoped BigOperators Classical Polynomial ComplexConjugate

namespace DswBreach.Grid

open OddTwin
open Conjectures.Goldbach.DswProp26Bridge
open DswBreach.Types
open DswBreach.CellDecomp
open DswBreach.CellClosure

/-! ## Section 1: Finite Positive Minimum and Disjoint 1D Cell Partition of `interval` -/

theorem exists_pos_le_finset {α : Type*} (S : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ S, 0 < f x) :
    ∃ k : ℝ, 0 < k ∧ ∀ x ∈ S, k ≤ f x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, fun _ h => absurd h (notMem_empty _)⟩
  | @insert a s _ ih =>
    obtain ⟨ks, hks_pos, hks⟩ := ih (fun x hx => hf x (mem_insert_of_mem hx))
    refine ⟨min (f a) ks, lt_min (hf a (mem_insert_self a s)) hks_pos, fun x hx => ?_⟩
    rcases mem_insert.mp hx with rfl | hxs
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hks x hxs)

def cellIdx (l r : ℝ) (M n i : ℕ) : ℕ :=
  min (M - 1) ⌊((i : ℝ) - l * (n : ℝ)) * (M : ℝ) / ((r - l) * (n : ℝ))⌋₊

theorem cellIdx_mem_range {M : ℕ} (hM : 1 ≤ M) (l r : ℝ) (n i : ℕ) :
    cellIdx l r M n i ∈ Finset.range M := by
  unfold cellIdx
  have hle : min (M - 1) ⌊((i : ℝ) - l * (n : ℝ)) * (M : ℝ) / ((r - l) * (n : ℝ))⌋₊ ≤ M - 1 :=
    min_le_left _ _
  exact mem_range.mpr (by omega)

theorem cellIdx_fiber_subset_interval {l r : ℝ} (hlr : l < r) {M n : ℕ}
    (hM : 1 ≤ M) (hn : 1 ≤ n) (idx : ℕ) :
    let step := (r - l) / (M : ℝ)
    let lo := l + (idx : ℝ) * step
    let hi := l + ((idx + 1 : ℕ) : ℝ) * step
    (interval n l r).filter (fun i => cellIdx l r M n i = idx) ⊆ interval n lo hi := by
  intro step lo hi i hi_mem
  obtain ⟨hi_int, hidx⟩ := mem_filter.mp hi_mem
  obtain ⟨hi_rng, h_lo_i, h_i_hi⟩ := mem_filter.mp hi_int
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hrl_pos : 0 < r - l := sub_pos.mpr hlr
  let Δ : ℝ := (r - l) * (n : ℝ)
  have hΔ_pos : 0 < Δ := mul_pos hrl_pos hn_pos
  let x : ℝ := ((i : ℝ) - l * (n : ℝ)) * (M : ℝ) / Δ
  have hx_nn : 0 ≤ x := by
    dsimp only [x]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr h_lo_i) hM_pos.le) hΔ_pos.le
  have hidx_le_floor : (idx : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
    rw [← hidx]
    unfold cellIdx
    exact_mod_cast (min_le_right (M - 1) ⌊x⌋₊)
  have hidx_le_x : (idx : ℝ) ≤ x := hidx_le_floor.trans (Nat.floor_le hx_nn)
  refine mem_filter.mpr ⟨hi_rng, ?_, ?_⟩
  · -- Lower bound `lo * n ≤ i`!
    dsimp only [lo, step]
    have h1 : (idx : ℝ) * Δ ≤ ((i : ℝ) - l * (n : ℝ)) * (M : ℝ) := by
      rwa [le_div_iff₀ hΔ_pos] at hidx_le_x
    have h2 : (idx : ℝ) * ((r - l) / (M : ℝ)) * (n : ℝ) ≤ (i : ℝ) - l * (n : ℝ) := by
      have hrew : (idx : ℝ) * ((r - l) / (M : ℝ)) * (n : ℝ) = ((idx : ℝ) * Δ) / (M : ℝ) := by
        dsimp only [Δ]; ring
      rw [hrew, div_le_iff₀ hM_pos]
      exact h1
    linarith
  · -- Upper bound `i ≤ hi * n`!
    dsimp only [hi, step]
    by_cases hcase : ⌊x⌋₊ ≤ M - 1
    · have hidx_eq : idx = ⌊x⌋₊ := by
        rw [← hidx]; unfold cellIdx; exact min_eq_right hcase
      have hx_lt : x < ((idx + 1 : ℕ) : ℝ) := by
        rw [hidx_eq]; push_cast; exact Nat.lt_floor_add_one x
      have h1 : ((i : ℝ) - l * (n : ℝ)) * (M : ℝ) ≤ ((idx + 1 : ℕ) : ℝ) * Δ := by
        dsimp only [x] at hx_lt
        exact ((div_lt_iff₀ hΔ_pos).mp hx_lt).le
      have h2 : (i : ℝ) - l * (n : ℝ) ≤ ((idx + 1 : ℕ) : ℝ) * ((r - l) / (M : ℝ)) * (n : ℝ) := by
        have hrew : ((idx + 1 : ℕ) : ℝ) * ((r - l) / (M : ℝ)) * (n : ℝ) =
            (((idx + 1 : ℕ) : ℝ) * Δ) / (M : ℝ) := by
          dsimp only [Δ]; ring
        rw [hrew, le_div_iff₀ hM_pos]
        exact h1
      linarith
    · push Not at hcase
      have hidx_eq : idx = M - 1 := by
        rw [← hidx]; unfold cellIdx; exact min_eq_left hcase.le
      have hidx1 : (idx + 1 : ℕ) = M := by omega
      rw [hidx1]
      have hhi_eq : (l + (M : ℝ) * ((r - l) / (M : ℝ))) * (n : ℝ) = r * (n : ℝ) := by
        have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
        field_simp [hM_ne]; ring
      linarith

/-! ## Section 2: Main Grid Assembly Theorem (`dsw_breach_cut_main`) -/

set_option maxHeartbeats 2500000 in
theorem dsw_breach_cut_main
    (K : Type) [Field K] [Fintype K] (p : ℕ) [CharP K p] (hp : 3 ≤ p)
    (u U v W : ℝ)
    (hu13 : 1 / 3 ≤ u) (huU : u < U) (hUv : U < v) (hvW : v < W) (hW19 : W ≤ 19 / 40)
    (_hWu : W < 4 * u - 1) (h5W2U : 5 * W + 2 * U < 3)
    (h14u8v : 14 * u + 8 * v > 9) (hu6v : u + 6 * v > 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * (n : ℝ)⌋₊
    ∀ (a : K), a ≠ 0 → ∀ h : K[X], h ≠ 0 →
    h - C (1 - a) * X ^ n ∈ dswV K n →
    ‖∑ F ∈ dswM K n,
      let G := C a * F + h
      if dswRough K y (F * G) then dswZ K n v W F * dswZ K n u U G else 0‖ ≤
      ε * (Fintype.card K : ℝ) ^ n * ((y : ℝ) + 1) ^ 2 * dswDensity K y h / (n : ℝ) ^ 2 := by
  let m₀ : ℝ := margin u U v W
  have hm₀ : 0 < m₀ := margin_pos hUv h5W2U h14u8v hu6v
  let η₀ : ℝ := m₀ / 1000000000
  have hη₀ : 0 < η₀ := by dsimp only [η₀]; positivity
  let M_grid : ℕ := max 1 (max ⌈(U - u) / (10 * η₀)⌉₊ ⌈(W - v) / (10 * η₀)⌉₊)
  have hM1 : 1 ≤ M_grid := le_max_left 1 _
  have hM_pos : (0 : ℝ) < (M_grid : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM1)
  let step_u : ℝ := (U - u) / (M_grid : ℝ)
  let step_v : ℝ := (W - v) / (M_grid : ℝ)
  have hstep_u_pos : 0 < step_u := div_pos (sub_pos.mpr huU) hM_pos
  have hstep_v_pos : 0 < step_v := div_pos (sub_pos.mpr hvW) hM_pos
  have hstep_u_le : step_u ≤ 10 * η₀ := by
    dsimp only [step_u]
    rw [div_le_iff₀ hM_pos, mul_comm (10 * η₀), ← div_le_iff₀ (by positivity)]
    have h1 : ⌈(U - u) / (10 * η₀)⌉₊ ≤ M_grid :=
      (le_max_left _ _).trans (le_max_right 1 _)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hstep_v_le : step_v ≤ 10 * η₀ := by
    dsimp only [step_v]
    rw [div_le_iff₀ hM_pos, mul_comm (10 * η₀), ← div_le_iff₀ (by positivity)]
    have h1 : ⌈(W - v) / (10 * η₀)⌉₊ ≤ M_grid :=
      (le_max_right _ _).trans (le_max_right 1 _)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  let u_lo (a_idx : ℕ) : ℝ := u + (a_idx : ℝ) * step_u
  let u_hi (a_idx : ℕ) : ℝ := u + ((a_idx + 1 : ℕ) : ℝ) * step_u
  let v_lo (b_idx : ℕ) : ℝ := v + (b_idx : ℝ) * step_v
  let v_hi (b_idx : ℕ) : ℝ := v + ((b_idx + 1 : ℕ) : ℝ) * step_v
  let ε_cell : ℝ := ε / ((M_grid : ℝ) ^ 2)
  have hε_cell : 0 < ε_cell := div_pos hε (by positivity)
  let S_grid : Finset (ℕ × ℕ) := (Finset.range M_grid) ×ˢ (Finset.range M_grid)
  -- Every grid cell `(b_idx, a_idx) ∈ S_grid` satisfies all single-cell hypotheses!
  have hcell_bound : ∀ idx ∈ S_grid,
      ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let y := ⌊κ * (n : ℝ)⌋₊
      ∀ V_sub U_sub : Finset ℕ,
        V_sub ⊆ interval n (v_lo idx.1) (v_hi idx.1) →
        U_sub ⊆ interval n (u_lo idx.2) (u_hi idx.2) →
        ∀ (a : K), a ≠ 0 → ∀ h : K[X], h ≠ 0 →
        h - C (1 - a) * X ^ n ∈ dswV K n →
        ‖cellRawSum K n y V_sub U_sub h‖ ≤ targetScale n y h ε_cell := by
    intro ⟨b_idx, a_idx⟩ hidx
    obtain ⟨hb_rng, ha_rng⟩ := mem_product.mp hidx
    have hb_lt : b_idx + 1 ≤ M_grid := mem_range.mp hb_rng
    have ha_lt : a_idx + 1 ≤ M_grid := mem_range.mp ha_rng
    have hu_ge : u ≤ u_lo a_idx := by
      dsimp only [u_lo]; linarith [mul_nonneg (Nat.cast_nonneg a_idx) hstep_u_pos.le]
    have hv_ge : v ≤ v_lo b_idx := by
      dsimp only [v_lo]; linarith [mul_nonneg (Nat.cast_nonneg b_idx) hstep_v_pos.le]
    have hu_le : u_hi a_idx ≤ U := by
      dsimp only [u_hi, step_u]
      have ha_R : ((a_idx + 1 : ℕ) : ℝ) ≤ (M_grid : ℝ) := by exact_mod_cast ha_lt
      have h1 : ((a_idx + 1 : ℕ) : ℝ) * ((U - u) / (M_grid : ℝ)) ≤ U - u := by
        rw [← mul_div_assoc, div_le_iff₀ hM_pos, mul_comm (U - u)]
        exact mul_le_mul_of_nonneg_right ha_R (sub_pos.mpr huU).le
      linarith
    have hv_le : v_hi b_idx ≤ W := by
      dsimp only [v_hi, step_v]
      have hb_R : ((b_idx + 1 : ℕ) : ℝ) ≤ (M_grid : ℝ) := by exact_mod_cast hb_lt
      have h1 : ((b_idx + 1 : ℕ) : ℝ) * ((W - v) / (M_grid : ℝ)) ≤ W - v := by
        rw [← mul_div_assoc, div_le_iff₀ hM_pos, mul_comm (W - v)]
        exact mul_le_mul_of_nonneg_right hb_R (sub_pos.mpr hvW).le
      linarith
    have hu_lt_hi : u_lo a_idx < u_hi a_idx := by
      dsimp only [u_lo, u_hi]; push_cast; linarith
    have hv_lt_hi : v_lo b_idx < v_hi b_idx := by
      dsimp only [v_lo, v_hi]; push_cast; linarith
    have hw_u : u_hi a_idx - u_lo a_idx ≤ 10 * η₀ := by
      have heq : u_hi a_idx - u_lo a_idx = step_u := by dsimp only [u_lo, u_hi]; push_cast; ring
      rwa [heq]
    have hw_v : v_hi b_idx - v_lo b_idx ≤ 10 * η₀ := by
      have heq : v_hi b_idx - v_lo b_idx = step_v := by dsimp only [v_lo, v_hi]; push_cast; ring
      rwa [heq]
    have hm_sub : m₀ ≤ margin (u_lo a_idx) (u_hi a_idx) (v_lo b_idx) (v_hi b_idx) := by
      dsimp only [m₀]
      unfold margin
      refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
      · exact ((min_le_left _ _).trans (min_le_left _ _)).trans (by linarith)
      · exact ((min_le_left _ _).trans (min_le_right _ _)).trans (by linarith)
      · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (by linarith)
      · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith)
    exact single_cell_raw_bound K p hp
      (u_lo a_idx) (u_hi a_idx) (v_lo b_idx) (v_hi b_idx) m₀ η₀ ε_cell
      hm₀ rfl hm_sub hw_u hw_v
      (hu13.trans hu_ge) hu_lt_hi (lt_of_le_of_lt hu_le (lt_of_lt_of_le hUv hv_ge))
      hv_lt_hi (hv_le.trans hW19) hε_cell
  -- Extract uniform `k > 0` across all `(b_idx, a_idx) ∈ S_grid`!
  let k_cell (idx : ℕ × ℕ) : ℝ :=
    if h : idx ∈ S_grid then Classical.choose (hcell_bound idx h) else 1
  have hk_cell_pos : ∀ idx ∈ S_grid, 0 < k_cell idx := fun idx hidx => by
    dsimp only [k_cell]; rw [dite_eq_left hidx]
    exact (Classical.choose_spec (hcell_bound idx hidx)).1
  obtain ⟨k, hk_pos, hk_le⟩ := exists_pos_le_finset S_grid k_cell hk_cell_pos
  refine ⟨k, hk_pos, fun κ hκ0 hκk => ?_⟩
  have hcell_κ : ∀ idx ∈ S_grid,
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let y := ⌊κ * (n : ℝ)⌋₊
      ∀ V_sub U_sub : Finset ℕ,
        V_sub ⊆ interval n (v_lo idx.1) (v_hi idx.1) →
        U_sub ⊆ interval n (u_lo idx.2) (u_hi idx.2) →
        ∀ (a : K), a ≠ 0 → ∀ h : K[X], h ≠ 0 →
        h - C (1 - a) * X ^ n ∈ dswV K n →
        ‖cellRawSum K n y V_sub U_sub h‖ ≤ targetScale n y h ε_cell := by
    intro idx hidx
    have hk_idx : κ < Classical.choose (hcell_bound idx hidx) := by
      have hle := hk_le idx hidx
      dsimp only [k_cell] at hle
      rw [dite_eq_left hidx] at hle
      exact lt_of_lt_of_le hκk hle
    exact (Classical.choose_spec (hcell_bound idx hidx)).2 κ hκ0 hk_idx
  let N_cell (idx : ℕ × ℕ) : ℕ :=
    if h : idx ∈ S_grid then Classical.choose (hcell_κ idx h) else 0
  let N_max : ℕ := 1 + ∑ idx ∈ S_grid, N_cell idx
  refine ⟨N_max, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (Nat.le_add_right 1 _) hn
  intro y a ha h hh0 hh
  -- 1. Rewrite the target sum as `cellRawSum K n y (interval n v W) (interval n u U) h`!
  have htarget_eq :
      (∑ F ∈ dswM K n,
        let G := C a * F + h
        if dswRough K y (F * G) then dswZ K n v W F * dswZ K n u U G else 0) =
      cellRawSum K n y (interval n v W) (interval n u U) h := by
    rw [target_sum_eq_deg_slices ha hh]
    unfold cellRawSum interval
    refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
    have hn_pos_R : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
    have hd₁_hi : (d₁ : ℝ) ≤ W * (n : ℝ) := (mem_filter.mp hd₁).2.2
    have hd₂_hi : (d₂ : ℝ) ≤ U * (n : ℝ) := (mem_filter.mp hd₂).2.2
    have h2d₁ : 2 * d₁ ≠ n := by
      intro heq
      have hR : 2 * (d₁ : ℝ) = (n : ℝ) := by exact_mod_cast heq
      have hWn := mul_le_mul_of_nonneg_right hW19 hn_pos_R.le
      linarith
    have h2d₂ : 2 * d₂ ≠ n := by
      intro heq
      have hR : 2 * (d₂ : ℝ) = (n : ℝ) := by exact_mod_cast heq
      have hUn : U ≤ 19 / 40 := (lt_trans hUv hvW).le.trans hW19
      have hUn_n := mul_le_mul_of_nonneg_right hUn hn_pos_R.le
      linarith
    rw [ite_eq_right h2d₁, ite_eq_right h2d₂, one_mul, one_mul]
  rw [htarget_eq]
  -- 2. Partition `interval n v W` and `interval n u U` fiberwise into `M_grid × M_grid` cells!
  let V_cell (b_idx : ℕ) : Finset ℕ :=
    (interval n v W).filter (fun v' => cellIdx v W M_grid n v' = b_idx)
  let U_cell (a_idx : ℕ) : Finset ℕ :=
    (interval n u U).filter (fun u' => cellIdx u U M_grid n u' = a_idx)
  have hpart :
      cellRawSum K n y (interval n v W) (interval n u U) h =
        ∑ idx ∈ S_grid, cellRawSum K n y (V_cell idx.1) (U_cell idx.2) h := by
    unfold cellRawSum
    rw [← Finset.sum_fiberwise_of_maps_to (g := cellIdx v W M_grid n)
      (fun v' _ => cellIdx_mem_range hM1 v W n v')]
    have hinner : ∀ b_idx ∈ Finset.range M_grid,
        (∑ v' ∈ V_cell b_idx, ∑ u' ∈ interval n u U,
          ∑ A₀ : OddTwin.M K (n - v'), ∑ J : OddTwin.M K u', ∑ B : OddTwin.M K (n - u'),
            if A₀.val ∣ J.val * B.val - h ∧ dswRough K y ((J.val * B.val - h) * (J.val * B.val)) then
              (OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K B.val : ℂ) else 0) =
        ∑ a_idx ∈ Finset.range M_grid,
          ∑ v' ∈ V_cell b_idx, ∑ u' ∈ U_cell a_idx,
            ∑ A₀ : OddTwin.M K (n - v'), ∑ J : OddTwin.M K u', ∑ B : OddTwin.M K (n - u'),
              if A₀.val ∣ J.val * B.val - h ∧ dswRough K y ((J.val * B.val - h) * (J.val * B.val)) then
                (OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K B.val : ℂ) else 0 := by
      intro b_idx _
      have hu_part : ∀ v' ∈ V_cell b_idx,
          (∑ u' ∈ interval n u U,
            ∑ A₀ : OddTwin.M K (n - v'), ∑ J : OddTwin.M K u', ∑ B : OddTwin.M K (n - u'),
              if A₀.val ∣ J.val * B.val - h ∧ dswRough K y ((J.val * B.val - h) * (J.val * B.val)) then
                (OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K B.val : ℂ) else 0) =
          ∑ a_idx ∈ Finset.range M_grid, ∑ u' ∈ U_cell a_idx,
            ∑ A₀ : OddTwin.M K (n - v'), ∑ J : OddTwin.M K u', ∑ B : OddTwin.M K (n - u'),
              if A₀.val ∣ J.val * B.val - h ∧ dswRough K y ((J.val * B.val - h) * (J.val * B.val)) then
                (OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K B.val : ℂ) else 0 :=
        fun _ _ => (Finset.sum_fiberwise_of_maps_to (g := cellIdx u U M_grid n)
          (fun u' _ => cellIdx_mem_range hM1 u U n u') _).symm
      rw [Finset.sum_congr rfl hu_part, Finset.sum_comm]
    dsimp only [S_grid, V_cell] at hinner ⊢
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl hinner
  rw [hpart]
  -- 3. Sum `S_grid.card = M_grid ^ 2` cell bounds!
  have hcell_pt : ∀ idx ∈ S_grid,
      ‖cellRawSum K n y (V_cell idx.1) (U_cell idx.2) h‖ ≤ targetScale n y h ε_cell := by
    intro idx hidx
    have hN_le : Classical.choose (hcell_κ idx hidx) ≤ n := by
      have h1 : N_cell idx ≤ ∑ q_idx ∈ S_grid, N_cell q_idx :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hidx
      have h2 : N_cell idx ≤ n := le_trans h1 (le_trans (Nat.le_add_left _ 1) hn)
      dsimp only [N_cell] at h2
      rwa [dite_eq_left hidx] at h2
    have hV_sub : V_cell idx.1 ⊆ interval n (v_lo idx.1) (v_hi idx.1) :=
      cellIdx_fiber_subset_interval hvW hM1 hn1 idx.1
    have hU_sub : U_cell idx.2 ⊆ interval n (u_lo idx.2) (u_hi idx.2) :=
      cellIdx_fiber_subset_interval huU hM1 hn1 idx.2
    exact Classical.choose_spec (hcell_κ idx hidx) n hN_le
      (V_cell idx.1) (U_cell idx.2) hV_sub hU_sub a ha h hh0 hh
  have hcard_S : (S_grid.card : ℝ) = (M_grid : ℝ) ^ 2 := by
    dsimp only [S_grid]
    rw [Finset.card_product, Finset.card_range, Nat.cast_mul, sq]
  calc
    ‖∑ idx ∈ S_grid, cellRawSum K n y (V_cell idx.1) (U_cell idx.2) h‖
      ≤ ∑ idx ∈ S_grid, ‖cellRawSum K n y (V_cell idx.1) (U_cell idx.2) h‖ := norm_sum_le _ _
    _ ≤ ∑ _idx ∈ S_grid, targetScale n y h ε_cell := Finset.sum_le_sum hcell_pt
    _ = (S_grid.card : ℝ) * targetScale n y h ε_cell := by simp
    _ = ε * (Fintype.card K : ℝ) ^ n * ((y : ℝ) + 1) ^ 2 * dswDensity K y h / (n : ℝ) ^ 2 := by
        rw [hcard_S]
        unfold targetScale
        dsimp only [ε_cell]
        have hM_ne : (M_grid : ℝ) ^ 2 ≠ 0 := by positivity
        field_simp [hM_ne]

end DswBreach.Grid

end
