import Conjectures.Goldbach.DswBreachCut.GridAssembly
import Conjectures.TwinPrimes.OddtwinFourMarginCell.Weighted
import Conjectures.TwinPrimes.OddtwinFourMarginCell.Swap
import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.PortalSplit

noncomputable section

open Polynomial Finset UniqueFactorizationMonoid
open scoped BigOperators Classical Polynomial

namespace OddtwinSevenDiscardedCellsCore

private theorem norm_abel_1d (g : ℕ → ℂ) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {n p₀ p₁ : ℕ} (hn : 1 ≤ n) (hp : p₀ ≤ p₁) (hpn : p₁ ≤ n)
    {B : ℝ} (hB : 0 ≤ B)
    (hpref : ∀ m ∈ Finset.Icc p₀ p₁, ‖∑ d ∈ Finset.Icc p₀ m, g d‖ ≤ B) :
    ‖∑ d ∈ Finset.Icc p₀ p₁, ((((d : ℝ) / (n : ℝ) - c : ℝ) : ℂ) * g d)‖ ≤ 2 * B := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hident :
      (∑ d ∈ Finset.Icc p₀ p₁, ((((d : ℝ) / (n : ℝ) - c : ℝ) : ℂ) * g d)) =
        (((p₁ : ℝ) / (n : ℝ) - c : ℝ) : ℂ) * (∑ d ∈ Finset.Icc p₀ p₁, g d) -
        ((1 / (n : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Ico p₀ p₁, (∑ d ∈ Finset.Icc p₀ m, g d) := by
    induction p₁, hp using Nat.le_induction with
    | base =>
      rw [Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton,
        Finset.Ico_self, Finset.sum_empty, mul_zero, sub_zero]
    | succ m hm ih =>
      have hIcc : Finset.Icc p₀ (m + 1) = insert (m + 1) (Finset.Icc p₀ m) := by
        ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIco : Finset.Ico p₀ (m + 1) = insert m (Finset.Ico p₀ m) := by
        ext d; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnm1 : m + 1 ∉ Finset.Icc p₀ m := by simp
      have hnm2 : m ∉ Finset.Ico p₀ m := by simp
      have hpref' : ∀ k ∈ Finset.Icc p₀ m, ‖∑ d ∈ Finset.Icc p₀ k, g d‖ ≤ B :=
        fun k hk => hpref k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans (Nat.le_succ m)⟩)
      rw [hIcc, Finset.sum_insert hnm1, Finset.sum_insert hnm1, ih (by omega) hpref',
        hIco, Finset.sum_insert hnm2]
      push_cast
      ring
  rw [hident]
  have hw_le : |((p₁ : ℝ) / (n : ℝ) - c)| ≤ 1 := by
    have h0 : 0 ≤ (p₁ : ℝ) / (n : ℝ) := by positivity
    have h1 : (p₁ : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hpn)
    rw [abs_le]; constructor <;> linarith
  have hterm1 : ‖(((p₁ : ℝ) / (n : ℝ) - c : ℝ) : ℂ) * (∑ d ∈ Finset.Icc p₀ p₁, g d)‖ ≤ B := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |((p₁ : ℝ) / (n : ℝ) - c)| * ‖∑ d ∈ Finset.Icc p₀ p₁, g d‖
        ≤ 1 * B := mul_le_mul hw_le (hpref p₁ (Finset.mem_Icc.mpr ⟨hp, le_rfl⟩)) (norm_nonneg _) zero_le_one
      _ = B := one_mul B
  have hterm2 : ‖((1 / (n : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Ico p₀ p₁, (∑ d ∈ Finset.Icc p₀ m, g d)‖ ≤ B := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ))]
    have hsum_le : ‖∑ m ∈ Finset.Ico p₀ p₁, (∑ d ∈ Finset.Icc p₀ m, g d)‖ ≤ ((p₁ - p₀ : ℕ) : ℝ) * B := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ m ∈ Finset.Ico p₀ p₁, ‖∑ d ∈ Finset.Icc p₀ m, g d‖
          ≤ ∑ _m ∈ Finset.Ico p₀ p₁, B := Finset.sum_le_sum fun m hm =>
            hpref m (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hm).1, (Finset.mem_Ico.mp hm).2.le⟩)
        _ = ((p₁ - p₀ : ℕ) : ℝ) * B := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hcard_le : ((p₁ - p₀ : ℕ) : ℝ) / (n : ℝ) ≤ 1 :=
      (div_le_one hn_pos).mpr (by exact_mod_cast (show p₁ - p₀ ≤ n by omega))
    calc (1 / (n : ℝ)) * ‖∑ m ∈ Finset.Ico p₀ p₁, (∑ d ∈ Finset.Icc p₀ m, g d)‖
        ≤ (1 / (n : ℝ)) * (((p₁ - p₀ : ℕ) : ℝ) * B) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (((p₁ - p₀ : ℕ) : ℝ) / (n : ℝ)) * B := by ring
      _ ≤ 1 * B := mul_le_mul_of_nonneg_right hcard_le hB
      _ = B := one_mul B
  exact (norm_sub_le _ _).trans (by linarith)

private theorem norm_abel_2d (S : ℕ → ℕ → ℂ) (c d : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    {n p₀ p₁ q₀ q₁ : ℕ} (hn : 1 ≤ n) (hp : p₀ ≤ p₁) (hpn : p₁ ≤ n) (hq : q₀ ≤ q₁) (hqn : q₁ ≤ n)
    {B : ℝ} (hB : 0 ≤ B)
    (hpref : ∀ m₁ ∈ Finset.Icc p₀ p₁, ∀ m₂ ∈ Finset.Icc q₀ q₁,
      ‖∑ x ∈ Finset.Icc p₀ m₁, ∑ y ∈ Finset.Icc q₀ m₂, S x y‖ ≤ B) :
    ‖∑ x ∈ Finset.Icc p₀ p₁, ∑ y ∈ Finset.Icc q₀ q₁,
      ((((x : ℝ) / (n : ℝ) - c : ℝ) : ℂ) * (((y : ℝ) / (n : ℝ) - d : ℝ) : ℂ)) * S x y‖ ≤ 4 * B := by
  let g (x : ℕ) : ℂ := ∑ y ∈ Finset.Icc q₀ q₁, (((y : ℝ) / (n : ℝ) - d : ℝ) : ℂ) * S x y
  have hrew : (∑ x ∈ Finset.Icc p₀ p₁, ∑ y ∈ Finset.Icc q₀ q₁,
      ((((x : ℝ) / (n : ℝ) - c : ℝ) : ℂ) * (((y : ℝ) / (n : ℝ) - d : ℝ) : ℂ)) * S x y) =
      ∑ x ∈ Finset.Icc p₀ p₁, (((x : ℝ) / (n : ℝ) - c : ℝ) : ℂ) * g x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [g]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [hrew]
  have hgp : ∀ m₁ ∈ Finset.Icc p₀ p₁, ‖∑ x ∈ Finset.Icc p₀ m₁, g x‖ ≤ 2 * B := by
    intro m₁ hm₁
    have hsw : (∑ x ∈ Finset.Icc p₀ m₁, g x) =
        ∑ y ∈ Finset.Icc q₀ q₁, (((y : ℝ) / (n : ℝ) - d : ℝ) : ℂ) *
          (∑ x ∈ Finset.Icc p₀ m₁, S x y) := by
      dsimp only [g]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    rw [hsw]
    refine norm_abel_1d (fun y => ∑ x ∈ Finset.Icc p₀ m₁, S x y) d hd0 hd1 hn hq hqn hB ?_
    intro m₂ hm₂
    rw [Finset.sum_comm]
    exact hpref m₁ hm₁ m₂ hm₂
  calc ‖∑ x ∈ Finset.Icc p₀ p₁, (((x : ℝ) / (n : ℝ) - c : ℝ) : ℂ) * g x‖
      ≤ 2 * (2 * B) := norm_abel_1d g c hc0 hc1 hn hp hpn (by positivity) hgp
    _ = 4 * B := by ring

private lemma cellIdx_mono {l r : ℝ} (hlr : l < r) {M n : ℕ} (hn : 1 ≤ n)
    {x y : ℕ} (hxy : x ≤ y) :
    DswBreach.Grid.cellIdx l r M n x ≤ DswBreach.Grid.cellIdx l r M n y := by
  unfold DswBreach.Grid.cellIdx
  refine min_le_min_left _ (Nat.floor_mono ?_)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < (r - l) * (n : ℝ) := mul_pos (sub_pos.mpr hlr) hn_pos
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg M)) hden.le
  have hxyR : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast hxy
  linarith

private lemma fiber_eq_Icc {l r : ℝ} (hlr : l < r) {M n idx : ℕ} (hn : 1 ≤ n)
    (hne : (((Finset.range (n + 1)).filter (fun d : ℕ => ((d : ℝ) / (n : ℝ)) ∈ Set.Ico l r)).filter
      (fun d => DswBreach.Grid.cellIdx l r M n d = idx)).Nonempty) :
    let F := ((Finset.range (n + 1)).filter (fun d : ℕ => ((d : ℝ) / (n : ℝ)) ∈ Set.Ico l r)).filter
      (fun d => DswBreach.Grid.cellIdx l r M n d = idx)
    F = Finset.Icc (F.min' hne) (F.max' hne) := by
  intro F
  ext d
  constructor
  · intro hd
    exact Finset.mem_Icc.mpr ⟨Finset.min'_le F d hd, Finset.le_max' F d hd⟩
  · intro hd
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hd
    have hm1 := Finset.mem_filter.mp (Finset.min'_mem F hne)
    have hm2 := Finset.mem_filter.mp (Finset.max'_mem F hne)
    have hb1 := Finset.mem_filter.mp hm1.1
    have hb2 := Finset.mem_filter.mp hm2.1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hidx_eq : DswBreach.Grid.cellIdx l r M n d = idx :=
      le_antisymm ((cellIdx_mono hlr hn h2).trans_eq hm2.2) (hm1.2.symm.trans_le (cellIdx_mono hlr hn h1))
    have hdrng : d ∈ Finset.range (n + 1) := by
      have hmax := Finset.mem_range.mp hb2.1
      exact Finset.mem_range.mpr (by omega)
    have hd_ge : l ≤ (d : ℝ) / (n : ℝ) :=
      hb1.2.1.trans (div_le_div_of_nonneg_right (by exact_mod_cast h1) hn_pos.le)
    have hd_lt : (d : ℝ) / (n : ℝ) < r :=
      (div_le_div_of_nonneg_right (by exact_mod_cast h2) hn_pos.le).trans_lt hb2.2.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hdrng, hd_ge, hd_lt⟩, hidx_eq⟩

private lemma dswRough_breach_iff {K : Type} [Field K] [Fintype K] (y : ℕ) (f : K[X]) :
    Conjectures.Goldbach.DswProp26Bridge.dswRough K y f ↔
      BreachPort.Conjectures.Goldbach.DswProp26Bridge.dswRough K y f := by
  have hM : ∀ d, Conjectures.Goldbach.DswProp26Bridge.dswM K d =
      BreachPort.Conjectures.Goldbach.DswProp26Bridge.dswM K d := fun _ => rfl
  have hU : Conjectures.Goldbach.DswProp26Bridge.dswUpto K y =
      BreachPort.Conjectures.Goldbach.DswProp26Bridge.dswUpto K y := by
    ext x
    simp [Conjectures.Goldbach.DswProp26Bridge.dswUpto,
      BreachPort.Conjectures.Goldbach.DswProp26Bridge.dswUpto, hM]
  unfold Conjectures.Goldbach.DswProp26Bridge.dswRough
    BreachPort.Conjectures.Goldbach.DswProp26Bridge.dswRough
  simp [hU]

private lemma dswDensity_breach_eq {K : Type} [Field K] [Fintype K] (y : ℕ) (h : K[X]) :
    Conjectures.Goldbach.DswProp26Bridge.dswDensity K y h =
      BreachPort.Conjectures.Goldbach.DswProp26Bridge.dswDensity K y h := by
  have hM : ∀ d, Conjectures.Goldbach.DswProp26Bridge.dswM K d =
      BreachPort.Conjectures.Goldbach.DswProp26Bridge.dswM K d := fun _ => rfl
  have hU : Conjectures.Goldbach.DswProp26Bridge.dswUpto K y =
      BreachPort.Conjectures.Goldbach.DswProp26Bridge.dswUpto K y := by
    ext x
    simp [Conjectures.Goldbach.DswProp26Bridge.dswUpto,
      BreachPort.Conjectures.Goldbach.DswProp26Bridge.dswUpto, hM]
  unfold Conjectures.Goldbach.DswProp26Bridge.dswDensity
    BreachPort.Conjectures.Goldbach.DswProp26Bridge.dswDensity
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext P; simp [hU]

private lemma dswRaw_eq_cellRawSum {K : Type} [Field K] [Fintype K]
    (n y : ℕ) (V_sub U_sub : Finset ℕ) (h : K[X]) :
    (∑ d₁ ∈ V_sub, ∑ d₂ ∈ U_sub,
      ∑ A₀ : OddTwin.M K (n - d₁), ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K (n - d₂),
        if A₀.val ∣ J.val * C.val - h ∧
            Conjectures.Goldbach.DswProp26Bridge.dswRough K y ((J.val * C.val - h) * (J.val * C.val))
        then (OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K C.val : ℂ)
        else 0) =
    DswBreach.CellDecomp.cellRawSum K n y V_sub U_sub h := by
  unfold DswBreach.CellDecomp.cellRawSum
  refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
  refine Finset.sum_congr rfl fun A₀ _ => Finset.sum_congr rfl fun J _ =>
    Finset.sum_congr rfl fun C _ => ?_
  have hr := dswRough_breach_iff (K := K) y ((J.val * C.val - h) * (J.val * C.val))
  exact if_congr (and_congr Iff.rfl hr) rfl rfl

private theorem breach_raw_weighted_bound
    (K : Type) [Field K] [Fintype K] (p : ℕ) [CharP K p] (hp : 3 ≤ p)
    (a b l e c d : ℝ)
    (hl13 : 1 / 3 ≤ l) (hle : l < e) (hea : e < a) (hab : a < b) (hb19 : b ≤ 19 / 40)
    (hb4l : b < 4 * l - 1) (h5b2e : 5 * b + 2 * e < 3)
    (h14l8a : 14 * l + 8 * a > 9) (hl6a : l + 6 * a > 3)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * (n : ℝ)⌋₊
    ∀ (s : K), s ≠ 0 → ∀ h : K[X], h ≠ 0 →
    h - Polynomial.C (1 - s) * Polynomial.X ^ n ∈ Conjectures.Goldbach.DswProp26Bridge.dswV K n →
    ‖∑ F ∈ Conjectures.Goldbach.DswProp26Bridge.dswM K n,
      let G := Polynomial.C s * F + h
      if Conjectures.Goldbach.DswProp26Bridge.dswRough K y (F * G) then
        ((OddtwinFourMarginCellProof.ZcBox n a b c ((normalizedFactors F).map Polynomial.natDegree) : ℝ) : ℂ) *
        ((OddtwinFourMarginCellProof.ZcBox n l e d ((normalizedFactors G).map Polynomial.natDegree) : ℝ) : ℂ)
      else 0‖ ≤
      ε * (Fintype.card K : ℝ) ^ n * ((y : ℝ) + 1) ^ 2 *
        Conjectures.Goldbach.DswProp26Bridge.dswDensity K y h / (n : ℝ) ^ 2 := by
  let m₀ : ℝ := DswBreach.Types.margin l e a b
  have hm₀ : 0 < m₀ := DswBreach.Types.margin_pos hea h5b2e h14l8a hl6a
  let η₀ : ℝ := m₀ / 1000000000
  have hη₀ : 0 < η₀ := by dsimp only [η₀]; positivity
  let M_grid : ℕ := max 1 (max ⌈(e - l) / (10 * η₀)⌉₊ ⌈(b - a) / (10 * η₀)⌉₊)
  have hM1 : 1 ≤ M_grid := le_max_left 1 _
  have hM_pos : (0 : ℝ) < (M_grid : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM1)
  let step_u : ℝ := (e - l) / (M_grid : ℝ)
  let step_v : ℝ := (b - a) / (M_grid : ℝ)
  have hstep_u_pos : 0 < step_u := div_pos (sub_pos.mpr hle) hM_pos
  have hstep_v_pos : 0 < step_v := div_pos (sub_pos.mpr hab) hM_pos
  have hstep_u_le : step_u ≤ 10 * η₀ := by
    dsimp only [step_u]
    rw [div_le_iff₀ hM_pos, mul_comm (10 * η₀), ← div_le_iff₀ (by positivity)]
    exact (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_left _ _).trans (le_max_right 1 _)))
  have hstep_v_le : step_v ≤ 10 * η₀ := by
    dsimp only [step_v]
    rw [div_le_iff₀ hM_pos, mul_comm (10 * η₀), ← div_le_iff₀ (by positivity)]
    exact (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans (le_max_right 1 _)))
  let u_lo (idx : ℕ) : ℝ := l + (idx : ℝ) * step_u
  let u_hi (idx : ℕ) : ℝ := l + ((idx + 1 : ℕ) : ℝ) * step_u
  let v_lo (idx : ℕ) : ℝ := a + (idx : ℝ) * step_v
  let v_hi (idx : ℕ) : ℝ := a + ((idx + 1 : ℕ) : ℝ) * step_v
  let ε_cell : ℝ := ε / (4 * (M_grid : ℝ) ^ 2)
  have hε_cell : 0 < ε_cell := div_pos hε (by positivity)
  let S_grid : Finset (ℕ × ℕ) := (Finset.range M_grid) ×ˢ (Finset.range M_grid)
  have hcell_bound : ∀ idx ∈ S_grid,
      ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let y := ⌊κ * (n : ℝ)⌋₊
      ∀ V_sub U_sub : Finset ℕ,
        V_sub ⊆ DswBreach.Types.interval n (v_lo idx.1) (v_hi idx.1) →
        U_sub ⊆ DswBreach.Types.interval n (u_lo idx.2) (u_hi idx.2) →
        ∀ (s : K), s ≠ 0 → ∀ h : K[X], h ≠ 0 →
        h - Polynomial.C (1 - s) * Polynomial.X ^ n ∈ BreachPort.Conjectures.Goldbach.DswProp26Bridge.dswV K n →
        ‖DswBreach.CellDecomp.cellRawSum K n y V_sub U_sub h‖ ≤
          DswBreach.Types.targetScale n y h ε_cell := by
    intro ⟨b_idx, a_idx⟩ hidx
    obtain ⟨hb_rng, ha_rng⟩ := Finset.mem_product.mp hidx
    have hb_lt : b_idx + 1 ≤ M_grid := Finset.mem_range.mp hb_rng
    have ha_lt : a_idx + 1 ≤ M_grid := Finset.mem_range.mp ha_rng
    have hu_ge : l ≤ u_lo a_idx := by
      dsimp only [u_lo]; linarith [mul_nonneg (Nat.cast_nonneg a_idx) hstep_u_pos.le]
    have hv_ge : a ≤ v_lo b_idx := by
      dsimp only [v_lo]; linarith [mul_nonneg (Nat.cast_nonneg b_idx) hstep_v_pos.le]
    have hu_le : u_hi a_idx ≤ e := by
      dsimp only [u_hi, step_u]
      have ha_R : ((a_idx + 1 : ℕ) : ℝ) ≤ (M_grid : ℝ) := by exact_mod_cast ha_lt
      have h1 : ((a_idx + 1 : ℕ) : ℝ) * ((e - l) / (M_grid : ℝ)) ≤ e - l := by
        rw [← mul_div_assoc, div_le_iff₀ hM_pos, mul_comm (e - l)]
        exact mul_le_mul_of_nonneg_right ha_R (sub_pos.mpr hle).le
      linarith
    have hv_le : v_hi b_idx ≤ b := by
      dsimp only [v_hi, step_v]
      have hb_R : ((b_idx + 1 : ℕ) : ℝ) ≤ (M_grid : ℝ) := by exact_mod_cast hb_lt
      have h1 : ((b_idx + 1 : ℕ) : ℝ) * ((b - a) / (M_grid : ℝ)) ≤ b - a := by
        rw [← mul_div_assoc, div_le_iff₀ hM_pos, mul_comm (b - a)]
        exact mul_le_mul_of_nonneg_right hb_R (sub_pos.mpr hab).le
      linarith
    have hu_lt_hi : u_lo a_idx < u_hi a_idx := by dsimp only [u_lo, u_hi]; push_cast; linarith
    have hv_lt_hi : v_lo b_idx < v_hi b_idx := by dsimp only [v_lo, v_hi]; push_cast; linarith
    have hw_u : u_hi a_idx - u_lo a_idx ≤ 10 * η₀ := by
      have heq : u_hi a_idx - u_lo a_idx = step_u := by dsimp only [u_lo, u_hi]; push_cast; ring
      rwa [heq]
    have hw_v : v_hi b_idx - v_lo b_idx ≤ 10 * η₀ := by
      have heq : v_hi b_idx - v_lo b_idx = step_v := by dsimp only [v_lo, v_hi]; push_cast; ring
      rwa [heq]
    have hm_sub : m₀ ≤ DswBreach.Types.margin (u_lo a_idx) (u_hi a_idx) (v_lo b_idx) (v_hi b_idx) := by
      dsimp only [m₀]; unfold DswBreach.Types.margin
      refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
      · exact ((min_le_left _ _).trans (min_le_left _ _)).trans (by linarith)
      · exact ((min_le_left _ _).trans (min_le_right _ _)).trans (by linarith)
      · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (by linarith)
      · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith)
    exact DswBreach.CellClosure.single_cell_raw_bound K p hp
      (u_lo a_idx) (u_hi a_idx) (v_lo b_idx) (v_hi b_idx) m₀ η₀ ε_cell
      hm₀ rfl hm_sub hw_u hw_v
      (hl13.trans hu_ge) hu_lt_hi (lt_of_le_of_lt hu_le (lt_of_lt_of_le hea hv_ge))
      hv_lt_hi (hv_le.trans hb19) hε_cell
  let k_cell (idx : ℕ × ℕ) : ℝ :=
    if h : idx ∈ S_grid then Classical.choose (hcell_bound idx h) else 1
  have hk_cell_pos : ∀ idx ∈ S_grid, 0 < k_cell idx := fun idx hidx => by
    dsimp only [k_cell]; rw [dite_eq_left hidx]
    exact (Classical.choose_spec (hcell_bound idx hidx)).1
  obtain ⟨k, hk_pos, hk_le⟩ := DswBreach.Grid.exists_pos_le_finset S_grid k_cell hk_cell_pos
  refine ⟨k, hk_pos, fun κ hκ0 hκk => ?_⟩
  have hcell_κ : ∀ idx ∈ S_grid,
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let y := ⌊κ * (n : ℝ)⌋₊
      ∀ V_sub U_sub : Finset ℕ,
        V_sub ⊆ DswBreach.Types.interval n (v_lo idx.1) (v_hi idx.1) →
        U_sub ⊆ DswBreach.Types.interval n (u_lo idx.2) (u_hi idx.2) →
        ∀ (s : K), s ≠ 0 → ∀ h : K[X], h ≠ 0 →
        h - Polynomial.C (1 - s) * Polynomial.X ^ n ∈ BreachPort.Conjectures.Goldbach.DswProp26Bridge.dswV K n →
        ‖DswBreach.CellDecomp.cellRawSum K n y V_sub U_sub h‖ ≤
          DswBreach.Types.targetScale n y h ε_cell := by
    intro idx hidx
    have hle_k := hk_le idx hidx
    dsimp only [k_cell] at hle_k
    rw [dite_eq_left hidx] at hle_k
    exact (Classical.choose_spec (hcell_bound idx hidx)).2 κ hκ0 (lt_of_lt_of_le hκk hle_k)
  let N_cell (idx : ℕ × ℕ) : ℕ :=
    if h : idx ∈ S_grid then Classical.choose (hcell_κ idx h) else 0
  let N_max : ℕ := 1 + ∑ idx ∈ S_grid, N_cell idx
  refine ⟨N_max, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (Nat.le_add_right 1 _) hn
  intro y s hs h hh0 hh
  have hb_half : b < 1 / 2 := by linarith
  have he_half : e < 1 / 2 := by linarith
  rw [OddtwinFourMarginCellProof.weighted_sum_eq_deg_slices hb_half he_half hs hh]
  let Dbox := (Finset.range (n + 1)).filter (fun t : ℕ => ((t : ℝ) / (n : ℝ)) ∈ Set.Ico a b)
  let Dbox' := (Finset.range (n + 1)).filter (fun t : ℕ => ((t : ℝ) / (n : ℝ)) ∈ Set.Ico l e)
  let V_cell (b_idx : ℕ) : Finset ℕ :=
    Dbox.filter (fun v' => DswBreach.Grid.cellIdx a b M_grid n v' = b_idx)
  let U_cell (a_idx : ℕ) : Finset ℕ :=
    Dbox'.filter (fun u' => DswBreach.Grid.cellIdx l e M_grid n u' = a_idx)
  let S_term (d₁ d₂ : ℕ) : ℂ :=
    ∑ A₀ : OddTwin.M K (n - d₁), ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K (n - d₂),
      if A₀.val ∣ J.val * C.val - h ∧
          Conjectures.Goldbach.DswProp26Bridge.dswRough K y ((J.val * C.val - h) * (J.val * C.val))
      then (OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K C.val : ℂ)
      else 0
  let W_term (d₁ d₂ : ℕ) : ℂ :=
    ((((d₁ : ℝ) / (n : ℝ) - c : ℝ) : ℂ) * (((d₂ : ℝ) / (n : ℝ) - d : ℝ) : ℂ)) * S_term d₁ d₂
  have hpart : (∑ d₁ ∈ Dbox, ∑ d₂ ∈ Dbox', W_term d₁ d₂) =
      ∑ idx ∈ S_grid, ∑ d₁ ∈ V_cell idx.1, ∑ d₂ ∈ U_cell idx.2, W_term d₁ d₂ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := DswBreach.Grid.cellIdx a b M_grid n)
      (fun v' _ => DswBreach.Grid.cellIdx_mem_range hM1 a b n v')]
    dsimp only [S_grid, V_cell]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun b_idx _ => ?_
    have hu_part : ∀ v' ∈ Dbox.filter (fun t => DswBreach.Grid.cellIdx a b M_grid n t = b_idx),
        (∑ d₂ ∈ Dbox', W_term v' d₂) =
          ∑ a_idx ∈ Finset.range M_grid, ∑ d₂ ∈ U_cell a_idx, W_term v' d₂ :=
      fun _ _ => (Finset.sum_fiberwise_of_maps_to (g := DswBreach.Grid.cellIdx l e M_grid n)
        (fun u' _ => DswBreach.Grid.cellIdx_mem_range hM1 l e n u') _).symm
    rw [Finset.sum_congr rfl hu_part, Finset.sum_comm]
  change ‖∑ d₁ ∈ Dbox, ∑ d₂ ∈ Dbox', W_term d₁ d₂‖ ≤ _
  rw [hpart]
  have hdens_nn : 0 ≤ BreachPort.Conjectures.Goldbach.DswProp26Bridge.dswDensity K y h := by
    unfold BreachPort.Conjectures.Goldbach.DswProp26Bridge.dswDensity
    refine Finset.prod_nonneg fun P hPm => ?_
    have hq3 : (3 : ℝ) ≤ (Fintype.card K : ℝ) := by
      have hp_dvd : p ∣ Fintype.card K := by
        have hord : addOrderOf (1 : K) = p := CharP.eq K (CharP.addOrderOf_one K) inferInstance
        rw [← hord]; exact addOrderOf_dvd_card
      exact_mod_cast hp.trans (Nat.le_of_dvd Fintype.card_pos hp_dvd)
    have hP_pos : (0 : ℝ) < (Fintype.card K : ℝ) ^ P.natDegree := by positivity
    have hP_ge : (2 : ℝ) ≤ (Fintype.card K : ℝ) ^ P.natDegree := by
      have hPi : Irreducible P := (Finset.mem_filter.mp hPm).2
      exact (show (2 : ℝ) ≤ 3 by norm_num).trans
        (hq3.trans (le_self_pow₀ (by linarith) hPi.natDegree_pos.ne'))
    have hnum_le : (if P ∣ h then (1 : ℝ) else 2) ≤ 2 := by split_ifs <;> norm_num
    have hdiv_le : (if P ∣ h then (1 : ℝ) else 2) / (Fintype.card K : ℝ) ^ P.natDegree ≤ 1 :=
      (div_le_one hP_pos).mpr (hnum_le.trans hP_ge)
    linarith
  have hB_nn : 0 ≤ DswBreach.Types.targetScale n y h ε_cell := by
    unfold DswBreach.Types.targetScale
    positivity
  have hDbox_sub : Dbox ⊆ DswBreach.Types.interval n a b := by
    intro t ht
    obtain ⟨hrng, hlo, hhi⟩ := Finset.mem_filter.mp ht
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    exact Finset.mem_filter.mpr ⟨hrng, (le_div_iff₀ hn_pos).mp hlo, ((div_lt_iff₀ hn_pos).mp hhi).le⟩
  have hDbox'_sub : Dbox' ⊆ DswBreach.Types.interval n l e := by
    intro t ht
    obtain ⟨hrng, hlo, hhi⟩ := Finset.mem_filter.mp ht
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    exact Finset.mem_filter.mpr ⟨hrng, (le_div_iff₀ hn_pos).mp hlo, ((div_lt_iff₀ hn_pos).mp hhi).le⟩
  have hcell_pt : ∀ idx ∈ S_grid,
      ‖∑ d₁ ∈ V_cell idx.1, ∑ d₂ ∈ U_cell idx.2, W_term d₁ d₂‖ ≤
        4 * DswBreach.Types.targetScale n y h ε_cell := by
    intro idx hidx
    by_cases hVne : (V_cell idx.1).Nonempty
    · by_cases hUne : (U_cell idx.2).Nonempty
      · have hVeq : V_cell idx.1 = Finset.Icc ((V_cell idx.1).min' hVne) ((V_cell idx.1).max' hVne) :=
          fiber_eq_Icc hab hn1 hVne
        have hUeq : U_cell idx.2 = Finset.Icc ((U_cell idx.2).min' hUne) ((U_cell idx.2).max' hUne) :=
          fiber_eq_Icc hle hn1 hUne
        have hVmax_n : (V_cell idx.1).max' hVne ≤ n :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.max'_mem _ hVne)).1).1)
        have hUmax_n : (U_cell idx.2).max' hUne ≤ n :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.max'_mem _ hUne)).1).1)
        have hVle : (V_cell idx.1).min' hVne ≤ (V_cell idx.1).max' hVne :=
          Finset.min'_le _ _ (Finset.max'_mem _ hVne)
        have hUle : (U_cell idx.2).min' hUne ≤ (U_cell idx.2).max' hUne :=
          Finset.min'_le _ _ (Finset.max'_mem _ hUne)
        have hV_int : V_cell idx.1 ⊆ DswBreach.Types.interval n (v_lo idx.1) (v_hi idx.1) :=
          (Finset.filter_subset_filter _ hDbox_sub).trans
            (DswBreach.Grid.cellIdx_fiber_subset_interval hab hM1 hn1 idx.1)
        have hU_int : U_cell idx.2 ⊆ DswBreach.Types.interval n (u_lo idx.2) (u_hi idx.2) :=
          (Finset.filter_subset_filter _ hDbox'_sub).trans
            (DswBreach.Grid.cellIdx_fiber_subset_interval hle hM1 hn1 idx.2)
        have hN_le : Classical.choose (hcell_κ idx hidx) ≤ n := by
          have h1 : N_cell idx ≤ ∑ q_idx ∈ S_grid, N_cell q_idx :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hidx
          have h2 : N_cell idx ≤ n := le_trans h1 (le_trans (Nat.le_add_left _ 1) hn)
          dsimp only [N_cell] at h2
          rwa [dite_eq_left hidx] at h2
        rw [hVeq, hUeq]
        refine norm_abel_2d S_term c d hc0 hc1 hd0 hd1 hn1 hVle hVmax_n hUle hUmax_n hB_nn ?_
        intro m₁ hm₁ m₂ hm₂
        have hm₁_sub : Finset.Icc ((V_cell idx.1).min' hVne) m₁ ⊆
            DswBreach.Types.interval n (v_lo idx.1) (v_hi idx.1) := by
          intro x hx
          have hx' := Finset.mem_Icc.mp hx
          have hxV : x ∈ V_cell idx.1 := by
            rw [hVeq]; exact Finset.mem_Icc.mpr ⟨hx'.1, hx'.2.trans (Finset.mem_Icc.mp hm₁).2⟩
          exact hV_int hxV
        have hm₂_sub : Finset.Icc ((U_cell idx.2).min' hUne) m₂ ⊆
            DswBreach.Types.interval n (u_lo idx.2) (u_hi idx.2) := by
          intro y' hy'
          have hy'' := Finset.mem_Icc.mp hy'
          have hyU : y' ∈ U_cell idx.2 := by
            rw [hUeq]; exact Finset.mem_Icc.mpr ⟨hy''.1, hy''.2.trans (Finset.mem_Icc.mp hm₂).2⟩
          exact hU_int hyU
        change ‖∑ d₁ ∈ _, ∑ d₂ ∈ _, _‖ ≤ _
        rw [dswRaw_eq_cellRawSum]
        exact Classical.choose_spec (hcell_κ idx hidx) n hN_le _ _ hm₁_sub hm₂_sub s hs h hh0 hh
      · rw [Finset.not_nonempty_iff_eq_empty.mp hUne]
        simp only [Finset.sum_empty, Finset.sum_const_zero, norm_zero]
        positivity
    · rw [Finset.not_nonempty_iff_eq_empty.mp hVne]
      simp only [Finset.sum_empty, norm_zero]
      positivity
  have hcard_S : (S_grid.card : ℝ) = (M_grid : ℝ) ^ 2 := by
    dsimp only [S_grid]; rw [Finset.card_product, Finset.card_range, Nat.cast_mul, sq]
  calc ‖∑ idx ∈ S_grid, ∑ d₁ ∈ V_cell idx.1, ∑ d₂ ∈ U_cell idx.2, W_term d₁ d₂‖
      ≤ ∑ idx ∈ S_grid, ‖∑ d₁ ∈ V_cell idx.1, ∑ d₂ ∈ U_cell idx.2, W_term d₁ d₂‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _idx ∈ S_grid, (4 * DswBreach.Types.targetScale n y h ε_cell) :=
        Finset.sum_le_sum hcell_pt
    _ = (S_grid.card : ℝ) * (4 * DswBreach.Types.targetScale n y h ε_cell) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ε * (Fintype.card K : ℝ) ^ n * ((y : ℝ) + 1) ^ 2 *
          Conjectures.Goldbach.DswProp26Bridge.dswDensity K y h / (n : ℝ) ^ 2 := by
        rw [hcard_S]
        unfold DswBreach.Types.targetScale
        rw [← dswDensity_breach_eq]
        dsimp only [ε_cell]
        have hMne : (M_grid : ℝ) ≠ 0 := hM_pos.ne'
        field_simp [hMne]

theorem breach_form (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    {a b l e c d : ℝ}
    (hl13 : 1 / 3 ≤ l) (hle : l < e) (hea : e < a) (hab : a < b) (hb19 : b ≤ 19 / 40)
    (hb4l : b < 4 * l - 1) (h5b2e : 5 * b + 2 * e < 3)
    (h14l8a : 14 * l + 8 * a > 9) (hl6a : l + 6 * a > 3)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    FruitG1.Cartier.form F a b l e c d := by
  classical
  let p : ℕ := ringChar F
  have : CharP F p := inferInstance
  have hp_prime : p.Prime := CharP.char_is_prime F p
  have hp_ne2 : p ≠ 2 := by
    intro h
    apply h2
    have hcast : ((p : ℕ) : F) = 0 := CharP.cast_eq_zero F p
    rw [h] at hcast
    simpa using hcast
  have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
  have hq3_nat : 3 ≤ Fintype.card F := by
    have hp_dvd : p ∣ Fintype.card F := by
      have hord : addOrderOf (1 : F) = p := CharP.eq F (CharP.addOrderOf_one F) inferInstance
      rw [← hord]; exact addOrderOf_dvd_card
    exact hp3.trans (Nat.le_of_dvd Fintype.card_pos hp_dvd)
  have hq2 : 2 < Fintype.card F := by omega
  have hs1_pos : 0 < OddTwin.singularSeries F 1 :=
    OddTwin.singularSeries_pos F hq2 one_ne_zero
  intro ε hε
  obtain ⟨k₁, hk₁, mod₁⟩ := OddtwinFourMarginCellProof.model_bound_on_box a b c
    (by linarith) hab hb19 hc.1 hc.2 (ε := Real.sqrt (ε / 2)) (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨k₂, hk₂, mod₂⟩ := OddtwinFourMarginCellProof.model_bound_on_box l e d
    (by linarith) hle (by linarith) hd.1 hd.2 (ε := Real.sqrt (ε / 2)) (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨k_e, hk_e, hemp_e⟩ := breach_raw_weighted_bound F p hp3 a b l e c d
    hl13 hle hea hab hb19 hb4l h5b2e h14l8a hl6a hc.1 hc.2 hd.1 hd.2
    (ε := (ε / 2) * OddTwin.singularSeries F 1) (by positivity)
  refine ⟨min (min k₁ k₂) (min (k_e / 2) (1 / 2)), by positivity, fun κ hκ0 hκle => ?_⟩
  obtain ⟨hk₁₂, hkehalf⟩ := le_min_iff.mp hκle
  obtain ⟨hk₁', hk₂'⟩ := le_min_iff.mp hk₁₂
  obtain ⟨hκ_e, hκ_half⟩ := le_min_iff.mp hkehalf
  obtain ⟨N_e, hN_e⟩ := hemp_e κ hκ0 (by linarith)
  filter_upwards [mod₁ κ hκ0 hk₁', mod₂ κ hκ0 hk₂',
    Filter.eventually_ge_atTop (max N_e 4)] with n hm₁ hm₂ hn
  have hn_e : N_e ≤ n := (le_max_left _ _).trans hn
  have hn4 : 4 ≤ n := (le_max_right _ _).trans hn
  intro s h hgood
  obtain ⟨hh_ne, hh_deg⟩ := hgood
  have hh_V : h - Polynomial.C (1 - (s : F)) * Polynomial.X ^ n ∈
      Conjectures.Goldbach.DswProp26Bridge.dswV F n :=
    Conjectures.Goldbach.DswProp26Bridge.mem_dswV_iff.mpr hh_deg
  have hy_eq : Hat.y κ n = ⌊κ * (n : ℝ)⌋₊ := by
    dsimp only [Hat.y]
    apply min_eq_left
    have h1 : (⌊κ * (n : ℝ)⌋₊ : ℝ) ≤ κ * (n : ℝ) := Nat.floor_le (by positivity)
    have h2 : κ * (n : ℝ) ≤ (n : ℝ) - 1 := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      nlinarith
    exact_mod_cast (show (⌊κ * (n : ℝ)⌋₊ : ℝ) ≤ ((n - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith)
  have hsing_eq : Hat.sing h = OddTwin.singularSeries F h := by
    unfold Hat.sing OddTwin.singularSeries
    refine tprod_congr fun π => ?_
    dsimp only [OddTwin.singularLocalFactor, OddTwin.polyNorm]
    rw [ite_eq_right π.property.1.ne_zero, Nat.cast_pow]
  have hsing_pos : 0 < Hat.sing h := hsing_eq ▸ OddTwin.singularSeries_pos F hq2 hh_ne
  let f := OddtwinFourMarginCellProof.ZcBox n a b c
  let g := OddtwinFourMarginCellProof.ZcBox n l e d
  have hZc_eq (a' b' c' : ℝ) :
      FruitG1.PrimeBand.Zc n c' (Set.Ico a' b') = OddtwinFourMarginCellProof.ZcBox n a' b' c' := by
    have _ := hb4l
    funext m
    unfold FruitG1.PrimeBand.Zc OddtwinFourMarginCellProof.ZcBox
      DswCubicOT.RoughDiscrepancy.partLabels DswCubicOT.RoughDiscrepancy.partWeight
      OddtwinFourMarginCellProof.mLabels
    refine Finset.sum_congr rfl fun S _ => ?_
    dsimp only
    split_ifs <;> rfl
  have hf_eq : FruitG1.PrimeBand.Zc n c (Set.Ico a b) = f := hZc_eq a b c
  have hg_eq : FruitG1.PrimeBand.Zc n d (Set.Ico l e) = g := hZc_eq l e d
  rw [hf_eq, hg_eq]
  have hmod : |Hat.model κ n f * Hat.model κ n g| ≤ ε / 2 := by
    rw [abs_mul]
    exact (mul_le_mul hm₁ hm₂ (abs_nonneg _) (by positivity)).trans_eq
      (by rw [← sq, Real.sq_sqrt (by positivity)])
  let y₀ := ⌊κ * (n : ℝ)⌋₊
  let raw (s₀ : F) (h₀ : F[X]) (u v : Multiset ℕ → ℝ) : ℝ :=
    ∑ P ∈ Conjectures.Goldbach.DswProp26Bridge.dswM F n,
      let G := Polynomial.C s₀ * P + h₀
      if Conjectures.Goldbach.DswProp26Bridge.dswRough F y₀ (P * G)
      then u (Hat.typ P) * v (Hat.typ G) else 0
  let R (h₀ : F[X]) : ℝ :=
    (ε / 2) * OddTwin.singularSeries F 1 * (Fintype.card F : ℝ) ^ n *
      ((y₀ : ℝ) + 1) ^ 2 * Conjectures.Goldbach.DswProp26Bridge.dswDensity F y₀ h₀ / (n : ℝ) ^ 2
  have hraw (s₀ : Fˣ) (h₀ : F[X]) (hne : h₀ ≠ 0)
      (hv : h₀ - Polynomial.C (1 - (s₀ : F)) * Polynomial.X ^ n ∈
        Conjectures.Goldbach.DswProp26Bridge.dswV F n) :
      |raw s₀ h₀ f g| ≤ R h₀ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    dsimp only [raw]
    simp only [Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_mul, Complex.ofReal_zero]
    exact hN_e n hn_e s₀ s₀.ne_zero h₀ hne hv
  have hraw₁ := hraw s h hh_ne hh_V
  have hraw₂ : |raw s h g f| ≤ R h := by
    have hswap : raw s h g f = raw ((↑s : F)⁻¹) (-Polynomial.C (↑s : F)⁻¹ * h) f g :=
      OddtwinFourMarginCellProof.dsw_swap (y := y₀) s.ne_zero hh_V
        (fun P => g (Hat.typ P)) (fun P => f (Hat.typ P))
    rw [hswap]
    have hinv : (↑(s⁻¹) : F) = (s : F)⁻¹ := by simp
    have hmem : -Polynomial.C (↑s : F)⁻¹ * h - Polynomial.C (1 - (↑(s⁻¹) : F)) * Polynomial.X ^ n ∈
        Conjectures.Goldbach.DswProp26Bridge.dswV F n := by
      rw [hinv]; exact OddtwinFourMarginCellProof.dsw_swap_mem s.ne_zero hh_V
    have hrev := hraw s⁻¹ (-Polynomial.C (↑s : F)⁻¹ * h)
      (OddtwinFourMarginCellProof.dsw_swap_ne s.ne_zero hh_ne) hmem
    rw [hinv] at hrev
    unfold R at hrev
    rw [OddtwinFourMarginCellProof.dsw_swap_density s.ne_zero h] at hrev
    exact hrev
  have scale (u v : Multiset ℕ → ℝ) (hraw' : |raw s h u v| ≤ R h) :
      |Hat.emp κ n s h u v| ≤ ε / 2 := by
    have hemp_sum_eq :
        (∑ x : Fin n → F,
          let X := Hat.enc n x
          let Y := Polynomial.C (s : F) * X + h
          if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
              (∀ j ∈ Hat.typ X, Hat.y κ n < j) ∧ (∀ j ∈ Hat.typ Y, Hat.y κ n < j)
          then u (Hat.typ X) * v (Hat.typ Y) else 0) = raw s h u v := by
      unfold raw y₀
      refine Finset.sum_bij (fun x _ => Hat.enc n x)
        (fun x _ => Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, rfl⟩)
        (fun _ _ _ _ heq => OddtwinFourMarginCellProof.enc_inj n heq)
        (fun Fp hFp => by
          obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hFp
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv'
          exact ⟨x, Finset.mem_univ _, rfl⟩)
        (fun x _ => ?_)
      have hXm : Hat.enc n x ∈ OddTwin.M F n :=
        Conjectures.Goldbach.DswProp26Bridge.mem_dswM_iff.mp
          (Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, rfl⟩)
      have hYm : Polynomial.C (s : F) * Hat.enc n x + h ∈ OddTwin.M F n :=
        Conjectures.Goldbach.DswProp26Bridge.affine_mem_M hh_V hXm
      have hcond :
          ((Polynomial.C (s : F) * Hat.enc n x + h).Monic ∧
            (Polynomial.C (s : F) * Hat.enc n x + h).natDegree = n ∧
            Squarefree (Hat.enc n x * (Polynomial.C (s : F) * Hat.enc n x + h)) ∧
            (∀ j ∈ Hat.typ (Hat.enc n x), Hat.y κ n < j) ∧
            (∀ j ∈ Hat.typ (Polynomial.C (s : F) * Hat.enc n x + h), Hat.y κ n < j)) ↔
          Conjectures.Goldbach.DswProp26Bridge.dswRough F ⌊κ * (n : ℝ)⌋₊
            (Hat.enc n x * (Polynomial.C (s : F) * Hat.enc n x + h)) := by
        rw [hy_eq]
        constructor
        · intro hc; exact (OddtwinFourMarginCellProof.rough_iff_typ hXm.1 hYm.1).mp hc.2.2
        · intro hr; exact ⟨hYm.1, hYm.2, (OddtwinFourMarginCellProof.rough_iff_typ hXm.1 hYm.1).mpr hr⟩
      by_cases hr : Conjectures.Goldbach.DswProp26Bridge.dswRough F ⌊κ * (n : ℝ)⌋₊
          (Hat.enc n x * (Polynomial.C (s : F) * Hat.enc n x + h))
      · rw [ite_eq_left (hcond.mpr hr), ite_eq_left hr]
      · rw [ite_eq_right (fun hc => hr (hcond.mp hc)), ite_eq_right hr]
    have hemp_abs := hraw'
    rw [← hemp_sum_eq] at hemp_abs
    dsimp only [Hat.emp]
    have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
    have hscale_pos : 0 < (n : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ n * Hat.sing h) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      positivity
    rw [abs_mul, abs_of_pos hscale_pos]
    have hdens := OddtwinFourMarginCellProof.density_mul_y_succ_sq_le hq3_nat ⌊κ * (n : ℝ)⌋₊ hh_ne
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    calc (n : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ n * Hat.sing h) * |∑ x : Fin n → F, _|
        ≤ (n : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ n * Hat.sing h) * R h :=
          mul_le_mul_of_nonneg_left hemp_abs hscale_pos.le
      _ = ((ε / 2) * OddTwin.singularSeries F 1 / Hat.sing h) *
            (((y₀ : ℝ) + 1) ^ 2 * Conjectures.Goldbach.DswProp26Bridge.dswDensity F y₀ h) := by
          unfold R; field_simp [hn_ne, (pow_pos hq_pos n).ne', hsing_pos.ne']
      _ ≤ ((ε / 2) * OddTwin.singularSeries F 1 / Hat.sing h) *
            ((OddTwin.singularSeries F 1)⁻¹ * OddTwin.singularSeries F h) :=
          mul_le_mul_of_nonneg_left hdens (by positivity)
      _ = ε / 2 := by
          rw [← hsing_eq]; field_simp [hs1_pos.ne', hsing_pos.ne']
  have he₁ := scale f g hraw₁
  have he₂ := scale g f hraw₂
  change |(Hat.emp κ n s h f g - Hat.model κ n f * Hat.model κ n g +
    (Hat.emp κ n s h g f - Hat.model κ n g * Hat.model κ n f)) / 2| ≤ ε
  rw [mul_comm (Hat.model κ n g)]
  rcases abs_le.mp he₁ with ⟨he₁a, he₁b⟩
  rcases abs_le.mp he₂ with ⟨he₂a, he₂b⟩
  rcases abs_le.mp hmod with ⟨hma, hmb⟩
  exact abs_le.mpr (by constructor <;> linarith only [he₁a, he₁b, he₂a, he₂b, hma, hmb])

end OddtwinSevenDiscardedCellsCore
