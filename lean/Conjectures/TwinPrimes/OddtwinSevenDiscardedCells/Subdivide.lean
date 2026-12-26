import Conjectures.TwinPrimes.OddtwinSevenDiscardedCells.BreachBridge
import Conjectures.TwinPrimes.OddtwinSevenDiscardedCells.ThinStrip
import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.PortalComplete
import Conjectures.TwinPrimes.OddtwinFourMarginCell.Linear

noncomputable section

open Finset
open scoped BigOperators Classical Polynomial

namespace OddtwinSevenDiscardedCellsCore

private lemma Zc_split_grid (n : ℕ) (c a δ : ℝ) (hδ : 0 ≤ δ) (K : ℕ) :
    FruitG1.PrimeBand.Zc n c (Set.Ico a (a + (K : ℝ) * δ)) =
      fun m => ∑ p ∈ Finset.range K,
        FruitG1.PrimeBand.Zc n c (Set.Ico (a + (p : ℝ) * δ) (a + ((p + 1 : ℕ) : ℝ) * δ)) m := by
  induction K with
  | zero =>
    funext m
    simp [FruitG1.PrimeBand.Zc]
  | succ K ih =>
    have h1 : a ≤ a + (K : ℝ) * δ := by linarith [mul_nonneg (Nat.cast_nonneg K) hδ]
    have h2 : a + (K : ℝ) * δ ≤ a + ((K + 1 : ℕ) : ℝ) * δ := by push_cast; linarith
    rw [FruitG1.Cartier.split c h1 h2 n, ih]
    funext m
    rw [Finset.sum_range_succ]

private lemma D_zero_left {F : Type} [Field F] [Fintype F]
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (g : Multiset ℕ → ℝ) :
    Hat.D κ n s h (fun _ => 0) g = 0 := by
  simp [Hat.D, Hat.dir, Hat.emp, Hat.model]

private lemma D_sum_left {F : Type} [Field F] [Fintype F] {α : Type}
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F)
    (S : Finset α) (f : α → Multiset ℕ → ℝ) (g : Multiset ℕ → ℝ) :
    Hat.D κ n s h (fun m => ∑ a ∈ S, f a m) g = ∑ a ∈ S, Hat.D κ n s h (f a) g := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact D_zero_left κ n s h g
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    rw [FruitG1.Cartier.D_add_left, ih]

private lemma D_sum_right {F : Type} [Field F] [Fintype F] {α : Type}
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F)
    (S : Finset α) (f : Multiset ℕ → ℝ) (g : α → Multiset ℕ → ℝ) :
    Hat.D κ n s h f (fun m => ∑ b ∈ S, g b m) = ∑ b ∈ S, Hat.D κ n s h f (g b) := by
  rw [FruitG1.Cartier.D_symm, D_sum_left]
  exact Finset.sum_congr rfl fun b _ => FruitG1.Cartier.D_symm κ n s h (g b) f

private lemma card_straddle_le_two (i j K : ℕ) :
    (((Finset.range K) ×ˢ (Finset.range K)).filter (fun pq =>
      5 * (i * K + pq.1) + 2 * (j * K + pq.2) ≤ 3 * 7200 * K ∧
      3 * 7200 * K ≤ 5 * (i * K + pq.1 + 1) + 2 * (j * K + pq.2 + 1))).card ≤ 2 * K := by
  let P (q p : ℕ) : Prop :=
    5 * (i * K + p) + 2 * (j * K + q) ≤ 3 * 7200 * K ∧
    3 * 7200 * K ≤ 5 * (i * K + p + 1) + 2 * (j * K + q + 1)
  have hrow : ∀ q ∈ Finset.range K, ((Finset.range K).filter (P q)).card ≤ 2 := by
    intro q _
    let R := (Finset.range K).filter (P q)
    by_cases hne : R.Nonempty
    · let p₀ := R.min' hne
      have hsub : R ⊆ {p₀, p₀ + 1} := by
        intro p hp
        have hmin : p₀ ≤ p := Finset.min'_le R p hp
        have hp₀ := (Finset.mem_filter.mp (Finset.min'_mem R hne)).2
        have hp' := (Finset.mem_filter.mp hp).2
        have hle1 : p ≤ p₀ + 1 := by omega
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _ |>.trans (by simp))
    · change R.card ≤ 2
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
  calc (((Finset.range K) ×ˢ (Finset.range K)).filter (fun pq => P pq.2 pq.1)).card
      = ∑ q ∈ Finset.range K, ((Finset.range K).filter (P q)).card := by
        rw [Finset.card_filter, Finset.sum_product_right]
        exact Finset.sum_congr rfl fun q _ => (Finset.card_filter _ _).symm
    _ ≤ ∑ _q ∈ Finset.range K, 2 := Finset.sum_le_sum hrow
    _ = 2 * K := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

private lemma exists_pos_le_finset {α : Type} (S : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ S, 0 < f x) :
    ∃ k : ℝ, 0 < k ∧ ∀ x ∈ S, k ≤ f x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert a s _ ih =>
    obtain ⟨ks, hks_pos, hks⟩ := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    refine ⟨min (f a) ks, lt_min (hf a (Finset.mem_insert_self a s)) hks_pos, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hks x hxs)

private lemma cell_vanish_pair (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (i j : ℕ) (hj : 2400 ≤ j) (hji : j ≤ i) (hi : i < 3420)
    (h1 : 5 * i + 2 * j ≤ 3 * 7200) (h2_bnd : i + 7200 ≤ 4 * (j + 1))
    (h3 : 8 * j ≥ 3 * 7200) (h4 : 14 * j + 8 * i > 9 * 7200) (h5 : j + 6 * i > 3 * 7200)
    (c d : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    Hat.Vanish (F := F) (fun κ n s h =>
      Hat.D κ n s h (FruitG1.PrimeBand.Zc n c (Set.Ico ((i : ℝ) / 7200) ((i + 1 : ℝ) / 7200)))
        (FruitG1.PrimeBand.Zc n d (Set.Ico ((j : ℝ) / 7200) ((j + 1 : ℝ) / 7200)))) := by
  intro ε hε
  let C := stripConst i j
  have hC_pos : 0 < C := stripConst_pos hi hji h3
  let K : ℕ := max 1 ⌈4 * C / ((7200 : ℝ) ^ 2 * ε)⌉₊
  have hK1 : 1 ≤ K := le_max_left 1 _
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK1)
  have hK_ge : 4 * C / ((7200 : ℝ) ^ 2 * ε) ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  let δ : ℝ := 1 / (7200 * (K : ℝ))
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  let ε_sub : ℝ := ε / (2 * (K : ℝ) ^ 2)
  have hε_sub : 0 < ε_sub := by dsimp only [ε_sub]; positivity
  let loI (p : ℕ) : ℝ := (i : ℝ) / 7200 + (p : ℝ) * δ
  let hiI (p : ℕ) : ℝ := (i : ℝ) / 7200 + ((p + 1 : ℕ) : ℝ) * δ
  let loJ (q : ℕ) : ℝ := (j : ℝ) / 7200 + (q : ℝ) * δ
  let hiJ (q : ℕ) : ℝ := (j : ℝ) / 7200 + ((q + 1 : ℕ) : ℝ) * δ
  let isStrad (pq : ℕ × ℕ) : Prop :=
    5 * (i * K + pq.1) + 2 * (j * K + pq.2) ≤ 3 * 7200 * K ∧
    3 * 7200 * K ≤ 5 * (i * K + pq.1 + 1) + 2 * (j * K + pq.2 + 1)
  let G : Finset (ℕ × ℕ) := (Finset.range K) ×ˢ (Finset.range K)
  have hsub_bound : ∀ pq ∈ G,
      ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
        ∀ᶠ n in Filter.atTop, ∀ (s : Fˣ) (h : Polynomial F), Hat.good n s h →
          |Hat.D κ n s h (FruitG1.PrimeBand.Zc n c (Set.Ico (loI pq.1) (hiI pq.1)))
            (FruitG1.PrimeBand.Zc n d (Set.Ico (loJ pq.2) (hiJ pq.2)))| ≤
            (if isStrad pq then C * δ ^ 2 else 0) + ε_sub := by
    intro ⟨p, q⟩ hpq
    obtain ⟨hp_rng, hq_rng⟩ := Finset.mem_product.mp hpq
    have hp_lt : p + 1 ≤ K := Finset.mem_range.mp hp_rng
    have hq_lt : q + 1 ≤ K := Finset.mem_range.mp hq_rng
    have hNK_pos : (0 : ℝ) < 7200 * (K : ℝ) := by positivity
    have hloI_eq : loI p = ((i * K + p : ℕ) : ℝ) / (7200 * (K : ℝ)) := by
      dsimp only [loI, δ]; push_cast; field_simp [hK_pos.ne']
    have hhiI_eq : hiI p = ((i * K + p + 1 : ℕ) : ℝ) / (7200 * (K : ℝ)) := by
      dsimp only [hiI, δ]; push_cast; field_simp [hK_pos.ne']; ring
    have hloJ_eq : loJ q = ((j * K + q : ℕ) : ℝ) / (7200 * (K : ℝ)) := by
      dsimp only [loJ, δ]; push_cast; field_simp [hK_pos.ne']
    have hhiJ_eq : hiJ q = ((j * K + q + 1 : ℕ) : ℝ) / (7200 * (K : ℝ)) := by
      dsimp only [hiJ, δ]; push_cast; field_simp [hK_pos.ne']; ring
    have ha_lo : (i : ℝ) / 7200 ≤ loI p := by dsimp only [loI]; linarith [mul_nonneg (Nat.cast_nonneg p) hδ_pos.le]
    have hl_lo : (j : ℝ) / 7200 ≤ loJ q := by dsimp only [loJ]; linarith [mul_nonneg (Nat.cast_nonneg q) hδ_pos.le]
    have hab : loI p < hiI p := by dsimp only [loI, hiI]; push_cast; linarith
    have hle : loJ q < hiJ q := by dsimp only [loJ, hiJ]; push_cast; linarith
    have hb_hi : hiI p ≤ (i + 1 : ℝ) / 7200 := by
      rw [hhiI_eq, div_le_div_iff₀ hNK_pos (by norm_num : (0 : ℝ) < 7200)]
      have hnat : i * K + p + 1 ≤ (i + 1) * K := by rw [add_mul, one_mul]; omega
      have hR : ((i * K + p + 1 : ℕ) : ℝ) ≤ (((i + 1) * K : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      push_cast at hR ⊢; have := mul_le_mul_of_nonneg_right hR (by norm_num : (0 : ℝ) ≤ 7200); linarith
    have he_hi : hiJ q ≤ (j + 1 : ℝ) / 7200 := by
      rw [hhiJ_eq, div_le_div_iff₀ hNK_pos (by norm_num : (0 : ℝ) < 7200)]
      have hnat : j * K + q + 1 ≤ (j + 1) * K := by rw [add_mul, one_mul]; omega
      have hR : ((j * K + q + 1 : ℕ) : ℝ) ≤ (((j + 1) * K : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      push_cast at hR ⊢; have := mul_le_mul_of_nonneg_right hR (by norm_num : (0 : ℝ) ≤ 7200); linarith
    have hjR : (2700 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 2700 ≤ j by omega)
    have hjiR : (j : ℝ) ≤ (i : ℝ) := by exact_mod_cast hji
    have hiR : (i : ℝ) ≤ 3419 := by exact_mod_cast (show i ≤ 3419 by omega)
    have ha13 : 1 / 3 ≤ loI p := by linarith
    have hl13 : 1 / 3 ≤ loJ q := by linarith
    have hb19 : hiI p ≤ 19 / 40 := by linarith
    have he19 : hiJ q ≤ 19 / 40 := by linarith
    by_cases hB : 5 * (i * K + p + 1) + 2 * (j * K + q + 1) < 3 * 7200 * K
    · have hnot : ¬ isStrad (p, q) := fun hs => by omega
      have h5b2e : 5 * hiI p + 2 * hiJ q < 3 := by
        rw [hhiI_eq, hhiJ_eq]
        have hR : ((5 * (i * K + p + 1) + 2 * (j * K + q + 1) : ℕ) : ℝ) < ((3 * 7200 * K : ℕ) : ℝ) := by
          exact_mod_cast hB
        push_cast at hR
        have h1 : 5 * (((i * K + p + 1 : ℕ) : ℝ) / (7200 * (K : ℝ))) +
            2 * (((j * K + q + 1 : ℕ) : ℝ) / (7200 * (K : ℝ))) =
            (5 * ((i * K + p + 1 : ℕ) : ℝ) + 2 * ((j * K + q + 1 : ℕ) : ℝ)) / (7200 * (K : ℝ)) := by ring
        rw [h1, div_lt_iff₀ hNK_pos]
        push_cast; linarith
      have hea_nat : j * K + q + 1 < i * K + p := by
        by_cases hgt : j + 2 ≤ i
        · have h1K : (j + 2) * K ≤ i * K := Nat.mul_le_mul_right K hgt
          have h2K : (j + 1) * K < (j + 2) * K := by
            calc (j + 1) * K < (j + 1) * K + K := Nat.lt_add_of_pos_right (by omega)
              _ = (j + 2) * K := by ring
          have h3K : j * K + q + 1 ≤ (j + 1) * K := by rw [add_mul, one_mul]; omega
          omega
        · have hij : i = j + 1 := by omega
          subst hij
          have hj3085 : j = 3085 := by omega
          subst hj3085
          by_contra hge
          push Not at hge
          have hpq' : p = 0 ∧ q = K - 1 := by omega
          rcases hpq' with ⟨rfl, rfl⟩
          omega
      have hea : hiJ q < loI p := by
        rw [hhiJ_eq, hloI_eq]
        exact div_lt_div_of_pos_right (by exact_mod_cast hea_nat) hNK_pos
      have hb4l : hiI p < 4 * loJ q - 1 := by
        have hnat0 : i + 7200 + 2 ≤ 4 * j := by omega
        have hnat1 : (i + 7200 + 2) * K ≤ 4 * j * K := Nat.mul_le_mul_right K hnat0
        have hnat2 : i * K + p + 1 + 7200 * K < (i + 7200 + 2) * K := by
          have hp1 : i * K + p + 1 ≤ (i + 1) * K := by rw [add_mul, one_mul]; omega
          calc i * K + p + 1 + 7200 * K ≤ (i + 1) * K + 7200 * K := Nat.add_le_add_right hp1 _
            _ = (i + 7200 + 1) * K := by ring
            _ < (i + 7200 + 1) * K + K := Nat.lt_add_of_pos_right (by omega)
            _ = (i + 7200 + 2) * K := by ring
        have hnat : i * K + p + 1 + 7200 * K < 4 * (j * K + q) := by
          have : 4 * j * K ≤ 4 * (j * K + q) := by
            calc 4 * j * K = 4 * (j * K) := by ring
              _ ≤ 4 * (j * K + q) := Nat.mul_le_mul_left 4 (Nat.le_add_right _ _)
          omega
        have hR : ((i * K + p + 1 : ℕ) : ℝ) + 7200 * (K : ℝ) < 4 * ((j * K + q : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [hhiI_eq, hloJ_eq]
        have h1 : 4 * (((j * K + q : ℕ) : ℝ) / (7200 * (K : ℝ))) - 1 =
            (4 * ((j * K + q : ℕ) : ℝ) - 7200 * (K : ℝ)) / (7200 * (K : ℝ)) := by
          field_simp [hNK_pos.ne']
        rw [h1]
        exact div_lt_div_of_pos_right (by linarith) hNK_pos
      have h14 : 14 * loJ q + 8 * loI p > 9 := by
        have hR : 14 * (j : ℝ) + 8 * (i : ℝ) > 9 * 7200 := by exact_mod_cast h4
        linarith
      have h6 : loJ q + 6 * loI p > 3 := by
        have hR : (j : ℝ) + 6 * (i : ℝ) > 3 * 7200 := by exact_mod_cast h5
        linarith
      obtain ⟨k, hk, H⟩ := breach_form F h2 hl13 hle hea hab hb19 hb4l h5b2e h14 h6 hc hd ε_sub hε_sub
      refine ⟨k, hk, fun κ hκ0 hκk => ?_⟩
      filter_upwards [H κ hκ0 hκk] with n hn s h hgood
      rw [if_neg hnot, zero_add]
      exact hn s h hgood
    · by_cases hC_cusp : 3 * 7200 * K < 5 * (i * K + p) + 2 * (j * K + q)
      · have hnot : ¬ isStrad (p, q) := fun hs => by omega
        have h5a2l : 3 < 5 * loI p + 2 * loJ q := by
          rw [hloI_eq, hloJ_eq]
          have hR : ((3 * 7200 * K : ℕ) : ℝ) < ((5 * (i * K + p) + 2 * (j * K + q) : ℕ) : ℝ) := by
            exact_mod_cast hC_cusp
          push_cast at hR
          have h1 : 5 * (((i * K + p : ℕ) : ℝ) / (7200 * (K : ℝ))) +
              2 * (((j * K + q : ℕ) : ℝ) / (7200 * (K : ℝ))) =
              (5 * ((i * K + p : ℕ) : ℝ) + 2 * ((j * K + q : ℕ) : ℝ)) / (7200 * (K : ℝ)) := by ring
          rw [h1, lt_div_iff₀ hNK_pos]
          push_cast; linarith
        obtain ⟨k, hk, H⟩ := FruitG1.Long.complete F h2 ha13 hl13 hab hle hb19 he19 h5a2l hc hd ε_sub hε_sub
        refine ⟨k, hk, fun κ hκ0 hκk => ?_⟩
        filter_upwards [H κ hκ0 hκk] with n hn s h hgood
        rw [if_neg hnot, zero_add]
        exact hn s h hgood
      · have hst : isStrad (p, q) := ⟨by omega, by omega⟩
        obtain ⟨k, hk, H⟩ := thin_strip_bound F h2 i j hj hji hi h3 ha_lo hab hb_hi hl_lo hle he_hi hc hd hε_sub
        refine ⟨k, hk, fun κ hκ0 hκk => ?_⟩
        filter_upwards [H κ hκ0 hκk] with n hn s h hgood
        rw [if_pos hst]
        have hw1 : hiI p - loI p = δ := by dsimp only [hiI, loI]; push_cast; ring
        have hw2 : hiJ q - loJ q = δ := by dsimp only [hiJ, loJ]; push_cast; ring
        have h' := hn s h hgood
        rw [hw1, hw2, mul_assoc, ← sq] at h'
        exact h'
  let k_sub (pq : ℕ × ℕ) : ℝ :=
    if h : pq ∈ G then Classical.choose (hsub_bound pq h) else 1
  have hk_sub_pos : ∀ pq ∈ G, 0 < k_sub pq := fun pq hpq => by
    dsimp only [k_sub]; rw [dif_pos hpq]
    exact (Classical.choose_spec (hsub_bound pq hpq)).1
  obtain ⟨k, hk_pos, hk_le⟩ := exists_pos_le_finset G k_sub hk_sub_pos
  refine ⟨k, hk_pos, fun κ hκ0 hκk => ?_⟩
  have hEv : ∀ pq ∈ G, ∀ᶠ n in Filter.atTop, ∀ (s : Fˣ) (h : Polynomial F), Hat.good n s h →
      |Hat.D κ n s h (FruitG1.PrimeBand.Zc n c (Set.Ico (loI pq.1) (hiI pq.1)))
        (FruitG1.PrimeBand.Zc n d (Set.Ico (loJ pq.2) (hiJ pq.2)))| ≤
        (if isStrad pq then C * δ ^ 2 else 0) + ε_sub := by
    intro pq hpq
    have hle_k := hk_le pq hpq
    dsimp only [k_sub] at hle_k
    rw [dif_pos hpq] at hle_k
    exact (Classical.choose_spec (hsub_bound pq hpq)).2 κ hκ0 (hκk.trans hle_k)
  have hEv_all : ∀ (S : Finset (ℕ × ℕ)),
      (∀ pq ∈ S, ∀ᶠ n in Filter.atTop, ∀ (s : Fˣ) (h : Polynomial F), Hat.good n s h →
        |Hat.D κ n s h (FruitG1.PrimeBand.Zc n c (Set.Ico (loI pq.1) (hiI pq.1)))
          (FruitG1.PrimeBand.Zc n d (Set.Ico (loJ pq.2) (hiJ pq.2)))| ≤
          (if isStrad pq then C * δ ^ 2 else 0) + ε_sub) →
      ∀ᶠ n in Filter.atTop, ∀ pq ∈ S, ∀ (s : Fˣ) (h : Polynomial F), Hat.good n s h →
        |Hat.D κ n s h (FruitG1.PrimeBand.Zc n c (Set.Ico (loI pq.1) (hiI pq.1)))
          (FruitG1.PrimeBand.Zc n d (Set.Ico (loJ pq.2) (hiJ pq.2)))| ≤
          (if isStrad pq then C * δ ^ 2 else 0) + ε_sub := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => exact Filter.Eventually.of_forall fun _ _ hpq => absurd hpq (Finset.notMem_empty _)
    | @insert a S _ ih =>
      filter_upwards [hS a (Finset.mem_insert_self a S),
        ih (fun pq hpq => hS pq (Finset.mem_insert_of_mem hpq))] with n hna hnS pq hpq
      rcases Finset.mem_insert.mp hpq with rfl | hpqS
      · exact hna
      · exact hnS pq hpqS
  filter_upwards [hEv_all G hEv] with n hn s h hgood
  have hI_eq : ((i + 1 : ℝ) / 7200) = (i : ℝ) / 7200 + (K : ℝ) * δ := by
    dsimp only [δ]; field_simp [hK_pos.ne']
  have hJ_eq : ((j + 1 : ℝ) / 7200) = (j : ℝ) / 7200 + (K : ℝ) * δ := by
    dsimp only [δ]; field_simp [hK_pos.ne']
  rw [hI_eq, hJ_eq, Zc_split_grid n c ((i : ℝ) / 7200) δ hδ_pos.le K,
    Zc_split_grid n d ((j : ℝ) / 7200) δ hδ_pos.le K, D_sum_left]
  have hrew : (∑ p ∈ Finset.range K,
      Hat.D κ n s h (FruitG1.PrimeBand.Zc n c (Set.Ico (loI p) (hiI p)))
        (fun m => ∑ q ∈ Finset.range K, FruitG1.PrimeBand.Zc n d (Set.Ico (loJ q) (hiJ q)) m)) =
      ∑ pq ∈ G, Hat.D κ n s h (FruitG1.PrimeBand.Zc n c (Set.Ico (loI pq.1) (hiI pq.1)))
        (FruitG1.PrimeBand.Zc n d (Set.Ico (loJ pq.2) (hiJ pq.2))) := by
    dsimp only [G]; rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun p _ => D_sum_right κ n s h _ _ _
  rw [hrew]
  have hcard_G : (G.card : ℝ) = (K : ℝ) ^ 2 := by
    dsimp only [G]; rw [Finset.card_product, Finset.card_range, Nat.cast_mul, sq]
  have hcard_st : ((G.filter isStrad).card : ℝ) ≤ 2 * (K : ℝ) := by
    exact_mod_cast card_straddle_le_two i j K
  have hsum_eps : (G.card : ℝ) * ε_sub = ε / 2 := by
    rw [hcard_G]; dsimp only [ε_sub]; field_simp [hK_pos.ne']
  have hsum_st : ((G.filter isStrad).card : ℝ) * (C * δ ^ 2) ≤ ε / 2 := by
    calc ((G.filter isStrad).card : ℝ) * (C * δ ^ 2)
        ≤ (2 * (K : ℝ)) * (C * δ ^ 2) := mul_le_mul_of_nonneg_right hcard_st (by positivity)
      _ = (2 * C / (7200 : ℝ) ^ 2) / (K : ℝ) := by dsimp only [δ]; field_simp [hK_pos.ne']
      _ ≤ ε / 2 := by
          rw [div_le_iff₀ hK_pos]
          have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < (7200 : ℝ) ^ 2 * ε)).mp hK_ge
          have h2' : 4 * C / (7200 : ℝ) ^ 2 ≤ (K : ℝ) * ε := by
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < (7200 : ℝ) ^ 2)]; linarith
          linarith
  calc |∑ pq ∈ G, Hat.D κ n s h (FruitG1.PrimeBand.Zc n c (Set.Ico (loI pq.1) (hiI pq.1)))
          (FruitG1.PrimeBand.Zc n d (Set.Ico (loJ pq.2) (hiJ pq.2)))|
      ≤ ∑ pq ∈ G, |Hat.D κ n s h (FruitG1.PrimeBand.Zc n c (Set.Ico (loI pq.1) (hiI pq.1)))
          (FruitG1.PrimeBand.Zc n d (Set.Ico (loJ pq.2) (hiJ pq.2)))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ pq ∈ G, ((if isStrad pq then C * δ ^ 2 else 0) + ε_sub) :=
        Finset.sum_le_sum fun pq hpq => hn pq hpq s h hgood
    _ = ((G.filter isStrad).card : ℝ) * (C * δ ^ 2) + (G.card : ℝ) * ε_sub := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
          nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ ε / 2 + ε / 2 := add_le_add hsum_st hsum_eps.le
    _ = ε := add_halves ε

theorem fourth_moment_cell_proof : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    let q : ℝ := Fintype.card F
    let sing := fun h : Polynomial F => ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
      if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
      else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
    let good := fun (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      h ≠ 0 ∧ h - Polynomial.C (1-(s:F)) * Polynomial.X^n ∈ Polynomial.degreeLT F n
    let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
    let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
    let Z := fun (n : ℕ) (I : Set ℝ) (f : ℝ → ℝ) (m : Multiset ℕ) =>
      ∑ S : Finset ↥(labels m),
        let t := (∑ a ∈ S, wt n m a)
        if t ∈ I then (if t = 1/2 then (1:ℝ)/2 else 1) * f t * (-1:ℝ)^Sᶜ.card else 0
    let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
    let typ := fun X : Polynomial F => (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree
    let emp := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) * g (typ Y) else 0
    let vanish := fun H : ℝ → ℕ → Fˣ → Polynomial F → ℝ =>
      ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
        ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |H κ n s h| ≤ ε
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let dir := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      emp κ n s h f g - model κ n f * model κ n g
    let D := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (dir κ n s h f g + dir κ n s h g f)/2
    let box := fun i : ℕ => Set.Ico ((i:ℝ)/7200) ((i+1:ℝ)/7200)
    ∀ (i j : ℕ), 2400 ≤ j → j ≤ i → i < 3420 →
      (5*i+2*j ≤ 3*7200 ∧ i+7200 ≤ 4*(j+1) ∧ 8*j ≥ 3*7200 ∧ 14*j+8*i > 9*7200 ∧ j+6*i > 3*7200) →
      ∀ c k α β : ℝ, vanish (fun κ n s h =>
        let pair := fun (f g : ℝ → ℝ) => D κ n s h (Z n (box i) f) (Z n (box j) g)
        let t := fun x : ℝ => x-c
        let b := fun x : ℝ => x-1/3
        let o := fun _ : ℝ => (1:ℝ)
        (if i=j then (1:ℝ) else 2) *
          (pair t t - α * pair o b - β * pair b o - k * pair o o))) := by
  classical
  intro F _ _ h2 q sing enc good labels wt Z y typ emp vanish model dir D box i j hj hji hi hgeom
  obtain ⟨h1, h2b, h3, h4, h5⟩ := hgeom
  refine OddtwinFourMarginCellProof.linear F i j ?_
  intro c d hc hd
  exact cell_vanish_pair F h2 i j hj hji hi h1 h2b h3 h4 h5 c d hc hd

end OddtwinSevenDiscardedCellsCore
