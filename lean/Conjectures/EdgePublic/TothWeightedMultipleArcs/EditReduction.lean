import Mathlib

/-!
  Step 1 for `TothWeightedMultipleArcs`:
  1. Reduction from at most `h` outgoing-edge edits (`|{x | σ x ≠ π x}| ≤ h`) to `h = 0`
     via cutting any `σ`-arc into at most `h + 1` pairwise disjoint `π`-arcs.
  2. Multilinearity of `lhs` and `rhs` under pairwise disjoint decompositions of each arc `I i`.
  3. Reduction from signed bounded `Y` (`|Y p| ≤ M`) to nonnegative `Y₊, Y₋ ∈ [0, M]`.
-/

namespace TothWeightedMultipleArcs.EditReduction

open Finset MeasureTheory
open scoped BigOperators Classical

/-- Length of the cycle of `σ` containing `x`, defined via `Function.minimalPeriod`. -/
noncomputable def permLen {α : Type*} [Fintype α] (σ : Equiv.Perm α) (x : α) : ℕ :=
  Function.minimalPeriod σ x

/-- Arc of length `n` starting at `x` under `σ`. -/
noncomputable def permArc {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) (x : α) (n : ℕ) : Finset α :=
  (Finset.range n).image (fun k => (σ : α → α)^[k] x)

lemma permLen_pos {α : Type*} [Fintype α] (σ : Equiv.Perm α) (x : α) : 0 < permLen σ x :=
  Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts x)

lemma permLen_le_card {α : Type*} [Fintype α] (σ : Equiv.Perm α) (x : α) :
    permLen σ x ≤ Fintype.card α := by
  have hmem : x ∈ Function.periodicPts σ := σ.injective.mem_periodicPts x
  have hcard : (Finset.range (permLen σ x)).card ≤ Fintype.card α := by
    have hinj : Set.InjOn (fun k => (σ : α → α)^[k] x) (Finset.range (permLen σ x)) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      exact Function.iterate_injOn_Iio_minimalPeriod ha hb hab
    calc (Finset.range (permLen σ x)).card
        = ((Finset.range (permLen σ x)).image (fun k => (σ : α → α)^[k] x)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ Finset.univ.card := Finset.card_le_univ _
      _ = Fintype.card α := Finset.card_univ
  simpa using hcard

lemma permArc_eq_min_len {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x : α) (n : ℕ) :
    permArc σ x n = permArc σ x (min n (permLen σ x)) := by
  unfold permArc
  ext y
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨Nat.mod k (permLen σ x), ?_, ?_⟩
    · have hpos := permLen_pos σ x
      exact lt_min (lt_of_le_of_lt (Nat.mod_le k _) hk) (Nat.mod_lt k hpos)
    · exact Function.iterate_mod_minimalPeriod_eq
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, lt_of_lt_of_le hk (min_le_left _ _), rfl⟩

/-- Any arc of `σ` of length `n ≤ permLen σ x`, where `σ` differs from `π` at `≤ h` points,
can be partitioned into `h + 1` pairwise disjoint arcs of `π` (each of length `≤ permLen π y`). -/
lemma decompose_edited_arc {α : Type*} [Fintype α] [DecidableEq α]
    (π σ : Equiv.Perm α) (h : ℕ)
    (hedit : (Finset.univ.filter (fun x : α => σ x ≠ π x)).card ≤ h)
    (x : α) (n : ℕ) :
    ∃ (xs : Fin (h + 1) → α) (ns : Fin (h + 1) → ℕ),
      (∀ m, ns m ≤ permLen π (xs m)) ∧
      (Pairwise fun m₁ m₂ => Disjoint (permArc π (xs m₁) (ns m₁)) (permArc π (xs m₂) (ns m₂))) ∧
      permArc σ x n = Finset.univ.biUnion (fun m => permArc π (xs m) (ns m)) := by
  -- First reduce `n` to `n' = min n (permLen σ x)` so that `k ↦ σ^[k] x` is injective on `range n'`.
  rw [permArc_eq_min_len σ x n]
  set n' := min n (permLen σ x) with hn'_def
  have hn'_le : n' ≤ permLen σ x := min_le_right _ _
  have hinj : ∀ a b, a < n' → b < n' → (σ : α → α)^[a] x = (σ : α → α)^[b] x → a = b := by
    intro a b ha hb hab
    exact Function.iterate_injOn_Iio_minimalPeriod
      (lt_of_lt_of_le ha hn'_le) (lt_of_lt_of_le hb hn'_le) hab
  -- Bad indices in `range n'` where `σ` differs from `π`:
  let badIdx : Finset ℕ := (Finset.range n').filter (fun k => σ ((σ : α → α)^[k] x) ≠ π ((σ : α → α)^[k] x))
  have hbad_card : badIdx.card ≤ h := by
    have hinj_bad : Set.InjOn (fun k => (σ : α → α)^[k] x) badIdx := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
      exact hinj a b ha.1 hb.1 hab
    have hsub : badIdx.image (fun k => (σ : α → α)^[k] x) ⊆
        Finset.univ.filter (fun y : α => σ y ≠ π y) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
    calc badIdx.card
        = (badIdx.image (fun k => (σ : α → α)^[k] x)).card :=
          (Finset.card_image_of_injOn hinj_bad).symm
      _ ≤ (Finset.univ.filter (fun y : α => σ y ≠ π y)).card := Finset.card_le_card hsub
      _ ≤ h := hedit
  -- Helper: on any interval `[a, b)` of `range n'` containing no bad index `< b - 1`,
  -- the image of `[a, b)` under `σ^[·] x` is `permArc π (σ^[a] x) (b - a)`.
  have hseg : ∀ a b : ℕ, a ≤ b → b ≤ n' →
      (∀ k, a ≤ k → k + 1 < b → k ∉ badIdx) →
      ∀ j, j < b - a → (π : α → α)^[j] ((σ : α → α)^[a] x) = (σ : α → α)^[a + j] x := by
    intro a b hab hbn hnobad j
    induction j with
    | zero =>
      intro _
      simp
    | succ j ih =>
      intro hj
      have hj' : j < b - a := by omega
      rw [Function.iterate_succ_apply', ih hj', ← Nat.add_assoc, Function.iterate_succ_apply']
      have hk_not_bad : a + j ∉ badIdx := hnobad (a + j) (by omega) (by omega)
      have hk_range : a + j ∈ Finset.range n' := Finset.mem_range.mpr (by omega)
      simp only [badIdx, Finset.mem_filter, hk_range, true_and, not_not] at hk_not_bad
      exact hk_not_bad.symm
  -- Build the sorted list of cutpoints `0 ≤ c_0 ≤ c_1 ≤ ... ≤ c_{h+1} = n'`:
  -- Let `L` be `badIdx.sort (· ≤ ·)` mapped by `· + 1`, padded on the right with `n'` to length `h`.
  let S : List ℕ := badIdx.sort (· ≤ ·)
  have hS_len : S.length ≤ h := by
    simpa [S, Finset.length_sort] using hbad_card
  have hS_sorted : S.Pairwise (· ≤ ·) := Finset.pairwise_sort badIdx (· ≤ ·)
  have hS_mem : ∀ k, k ∈ S ↔ k ∈ badIdx := fun k => Finset.mem_sort (· ≤ ·)
  -- Define boundary sequence `cut : ℕ → ℕ` with `cut 0 = 0`, `cut (i+1) = (S.getD i (n' - 1)) + 1`?
  -- Cleaner: `cut 0 = 0`, for `1 ≤ m ≤ S.length`, `cut m = S[m-1] + 1`, for `m > S.length`, `cut m = n'`.
  let cut : ℕ → ℕ := fun m =>
    if hm0 : m = 0 then 0
    else if hmS : m - 1 < S.length then S.get ⟨m - 1, hmS⟩ + 1
    else n'
  have hcut_le_n' : ∀ m, cut m ≤ n' := by
    intro m
    dsimp only [cut]
    split_ifs with h1 h2
    · omega
    · have hm : S.get ⟨m - 1, h2⟩ ∈ badIdx := (hS_mem _).mp (List.get_mem S ⟨m - 1, h2⟩)
      have hr : S.get ⟨m - 1, h2⟩ < n' := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
      omega
    · exact le_rfl
  have hcut_mono : ∀ m₁ m₂, m₁ ≤ m₂ → cut m₁ ≤ cut m₂ := by
    intro m₁ m₂ h12
    dsimp only [cut]
    by_cases h1 : m₁ = 0
    · rw [dif_pos h1]; exact Nat.zero_le _
    · rw [dif_neg h1]
      have h2 : m₂ ≠ 0 := by omega
      rw [dif_neg h2]
      by_cases hS1 : m₁ - 1 < S.length
      · rw [dif_pos hS1]
        by_cases hS2 : m₂ - 1 < S.length
        · rw [dif_pos hS2]
          have hlt : m₁ - 1 ≤ m₂ - 1 := by omega
          have hpw := List.pairwise_iff_get.mp hS_sorted
          rcases eq_or_lt_of_le hlt with heq | hstrict
          · have : (⟨m₁ - 1, hS1⟩ : Fin S.length) = ⟨m₂ - 1, hS2⟩ := Fin.ext heq
            rw [this]
          · exact Nat.add_le_add_right (hpw ⟨m₁ - 1, hS1⟩ ⟨m₂ - 1, hS2⟩ hstrict) 1
        · rw [dif_neg hS2]
          have hm : S.get ⟨m₁ - 1, hS1⟩ ∈ badIdx := (hS_mem _).mp (List.get_mem S ⟨m₁ - 1, hS1⟩)
          have hr : S.get ⟨m₁ - 1, hS1⟩ < n' := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
          omega
      · rw [dif_neg hS1]
        have hS2 : ¬ (m₂ - 1 < S.length) := by omega
        rw [dif_neg hS2]
  have hcut_top : cut (h + 1) = n' := by
    dsimp only [cut]
    rw [dif_neg (Nat.succ_ne_zero h), dif_neg (by omega)]
  have hcut_nobad : ∀ (m : Fin (h + 1)) (k : ℕ), cut m.val ≤ k → k + 1 < cut (m.val + 1) → k ∉ badIdx := by
    intro m k hlo hhi hk
    have hkS : k ∈ S := (hS_mem k).mpr hk
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hkS
    have hidx_isLt : idx.val < S.length := idx.isLt
    have hk_lt_n' : k < n' := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    have hidx_lt : idx.val < m.val → False := by
      intro hlt
      have hm_ne : m.val ≠ 0 := by omega
      by_cases hm_lt : m.val - 1 < S.length
      · have hcm : cut m.val = S.get ⟨m.val - 1, hm_lt⟩ + 1 := by
          dsimp only [cut]; rw [dif_neg hm_ne, dif_pos hm_lt]
        have hpw := List.pairwise_iff_get.mp hS_sorted
        have hle_val : S.get idx ≤ S.get ⟨m.val - 1, hm_lt⟩ := by
          rcases eq_or_lt_of_le (show idx.val ≤ m.val - 1 by omega) with heq | hstrict
          · have : idx = ⟨m.val - 1, hm_lt⟩ := Fin.ext heq
            rw [this]
          · exact hpw idx ⟨m.val - 1, hm_lt⟩ hstrict
        rw [hidx] at hle_val
        omega
      · have hcm : cut m.val = n' := by
          dsimp only [cut]; rw [dif_neg hm_ne, dif_neg hm_lt]
        omega
    have hidx_ge : m.val ≤ idx.val := Nat.le_of_not_lt hidx_lt
    have hm1_lt : m.val < S.length := lt_of_le_of_lt hidx_ge idx.isLt
    have hcm1 : cut (m.val + 1) = S.get ⟨m.val, hm1_lt⟩ + 1 := by
      dsimp only [cut]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel, hm1_lt]
    have hpw := List.pairwise_iff_get.mp hS_sorted
    have hge_val : S.get ⟨m.val, hm1_lt⟩ ≤ S.get idx := by
      rcases eq_or_lt_of_le hidx_ge with heq | hstrict
      · have : (⟨m.val, hm1_lt⟩ : Fin S.length) = idx := Fin.ext heq
        rw [this]
      · exact hpw ⟨m.val, hm1_lt⟩ idx hstrict
    rw [hidx] at hge_val
    omega
  -- Now construct `xs` and `ns`:
  let xs : Fin (h + 1) → α := fun m => (σ : α → α)^[cut m.val] x
  let ns : Fin (h + 1) → ℕ := fun m => cut (m.val + 1) - cut m.val
  have hpiece : ∀ m : Fin (h + 1),
      permArc π (xs m) (ns m) =
        (Finset.Ico (cut m.val) (cut (m.val + 1))).image (fun k => (σ : α → α)^[k] x) := by
    intro m
    unfold permArc
    ext y
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨j, hj, rfl⟩
      dsimp only [ns] at hj
      refine ⟨cut m.val + j, ⟨by omega, by omega⟩, ?_⟩
      exact (hseg (cut m.val) (cut (m.val + 1)) (hcut_mono _ _ (by omega))
        (hcut_le_n' _) (hcut_nobad m) j hj).symm
    · rintro ⟨k, ⟨hlo, hhi⟩, rfl⟩
      refine ⟨k - cut m.val, by dsimp only [ns]; omega, ?_⟩
      have heq := hseg (cut m.val) (cut (m.val + 1)) (hcut_mono _ _ (by omega))
        (hcut_le_n' _) (hcut_nobad m) (k - cut m.val) (by omega)
      rw [Nat.add_sub_cancel' hlo] at heq
      exact heq
  have hns_le : ∀ m : Fin (h + 1), ns m ≤ permLen π (xs m) := by
    intro m
    by_contra hgt
    push Not at hgt
    have hp := permLen_pos π (xs m)
    have h0_lt : 0 < ns m := by omega
    have hper_lt : permLen π (xs m) < ns m := hgt
    have h0 := hseg (cut m.val) (cut (m.val + 1)) (hcut_mono _ _ (by omega))
      (hcut_le_n' _) (hcut_nobad m) 0 h0_lt
    have hp_eq := hseg (cut m.val) (cut (m.val + 1)) (hcut_mono _ _ (by omega))
      (hcut_le_n' _) (hcut_nobad m) (permLen π (xs m)) hper_lt
    have hiter : (π : α → α)^[permLen π (xs m)] (xs m) = xs m :=
      Function.iterate_minimalPeriod
    have hsame : (σ : α → α)^[cut m.val + permLen π (xs m)] x = (σ : α → α)^[cut m.val] x := by
      rw [← hp_eq, hiter]
    have hcm_le : cut m.val ≤ cut (m.val + 1) := hcut_mono _ _ (by omega)
    have hcn_le : cut (m.val + 1) ≤ n' := hcut_le_n' (m.val + 1)
    dsimp only [ns] at hper_lt h0_lt
    have hidx_eq := hinj (cut m.val + permLen π (xs m)) (cut m.val) (by omega) (by omega) hsame
    omega
  refine ⟨xs, ns, hns_le, ?_, ?_⟩
  · intro m₁ m₂ hne
    rw [hpiece m₁, hpiece m₂, Finset.disjoint_left]
    intro y hy₁ hy₂
    rcases Finset.mem_image.mp hy₁ with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp hy₂ with ⟨k₂, hk₂, heq⟩
    rw [Finset.mem_Ico] at hk₁ hk₂
    have hk1_lt : k₁ < n' := lt_of_lt_of_le hk₁.2 (hcut_le_n' _)
    have hk2_lt : k₂ < n' := lt_of_lt_of_le hk₂.2 (hcut_le_n' _)
    have heq_k : k₂ = k₁ := hinj k₂ k₁ hk2_lt hk1_lt heq
    subst heq_k
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have := hcut_mono (m₁.val + 1) m₂.val (by omega); omega
    · have := hcut_mono (m₂.val + 1) m₁.val (by omega); omega
  · ext y
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, hpiece]
    unfold permArc
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨k, hk, rfl⟩
      -- Find `m : Fin (h + 1)` with `cut m ≤ k < cut (m + 1)`.
      have hex : ∃ m : ℕ, m < h + 1 ∧ cut m ≤ k ∧ k < cut (m + 1) := by
        -- Take the largest `m ≤ h` with `cut m ≤ k`.
        let P : Finset ℕ := (Finset.range (h + 1)).filter (fun m => cut m ≤ k)
        have h0P : 0 ∈ P := by
          simp only [P, Finset.mem_filter, Finset.mem_range]
          exact ⟨Nat.succ_pos h, by simp [cut]⟩
        let m := P.max' ⟨0, h0P⟩
        have hmP : m ∈ P := Finset.max'_mem P ⟨0, h0P⟩
        have hm_lt : m < h + 1 := (Finset.mem_filter.mp hmP).1 |> Finset.mem_range.mp
        have hm_le : cut m ≤ k := (Finset.mem_filter.mp hmP).2
        refine ⟨m, hm_lt, hm_le, ?_⟩
        by_contra hnot
        push Not at hnot
        rcases eq_or_lt_of_le (show m + 1 ≤ h + 1 by omega) with htop | hlt'
        · rw [htop, hcut_top] at hnot; omega
        · have hm1P : m + 1 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt', hnot⟩
          have := Finset.le_max' P (m + 1) hm1P
          omega
      rcases hex with ⟨m, hm, hlo, hhi⟩
      exact ⟨⟨m, hm⟩, k, ⟨hlo, hhi⟩, rfl⟩
    · rintro ⟨m, k, ⟨_, hhi⟩, rfl⟩
      exact ⟨k, lt_of_lt_of_le hhi (hcut_le_n' _), rfl⟩

/-- Multilinearity of `lhs` under pairwise disjoint decomposition of each coordinate `I i`. -/
lemma lhs_biUnion {α : Type*} [Fintype α] [DecidableEq α] {j m : ℕ}
    (shiftA : α → Fin j → α) (w : α → ℝ)
    (J : Fin j → Fin m → Finset α)
    (hdisj : ∀ i, Pairwise fun a b => Disjoint (J i a) (J i b)) :
    (∑ z : α, if ∀ i, shiftA z i ∈ Finset.univ.biUnion (J i) then w z else 0) =
      ∑ f : Fin j → Fin m, ∑ z : α, if ∀ i, shiftA z i ∈ J i (f i) then w z else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : ∀ i, shiftA z i ∈ Finset.univ.biUnion (J i)
  · rw [ite_eq_left hz]
    have hex : ∀ i, ∃ a : Fin m, shiftA z i ∈ J i a := by
      intro i
      simpa [Finset.mem_biUnion] using hz i
    choose f₀ hf₀ using hex
    rw [Finset.sum_eq_single f₀]
    · rw [ite_eq_left hf₀]
    · intro f _ hne
      rw [ite_eq_right]
      intro hf
      apply hne
      funext i
      by_contra hfi
      exact Finset.disjoint_left.mp (hdisj i hfi) (hf i) (hf₀ i)
    · intro h; exact absurd (Finset.mem_univ f₀) h
  · rw [ite_eq_right hz]
    symm
    refine Finset.sum_eq_zero fun f _ => ?_
    rw [ite_eq_right]
    intro hf
    apply hz
    intro i
    exact Finset.mem_biUnion.mpr ⟨f i, Finset.mem_univ _, hf i⟩

/-- Multilinearity of the block-product factor inside `rhs` under pairwise disjoint decompositions. -/
lemma prod_blocks_biUnion {α : Type*} [Fintype α] [DecidableEq α] {j m : ℕ}
    (blocks : Finset (Finset (Fin j)))
    (hpart : ∀ i : Fin j, ∃! G ∈ blocks, i ∈ G)
    (c : ℝ)
    (J : Fin j → Fin m → Finset α)
    (hdisj : ∀ i, Pairwise fun a b => Disjoint (J i a) (J i b)) :
    (∏ G ∈ blocks, ((Finset.univ.filter (fun x : α => ∀ i ∈ G, x ∈ Finset.univ.biUnion (J i))).card : ℝ) / c) =
      ∑ f : Fin j → Fin m,
        ∏ G ∈ blocks, ((Finset.univ.filter (fun x : α => ∀ i ∈ G, x ∈ J i (f i))).card : ℝ) / c := by
  -- For each block `G`, the filtered set is a disjoint union over `g : G → Fin m`.
  have hblock : ∀ G ∈ blocks,
      ((Finset.univ.filter (fun x : α => ∀ i ∈ G, x ∈ Finset.univ.biUnion (J i))).card : ℝ) / c =
        ∑ g : G → Fin m,
          ((Finset.univ.filter (fun x : α => ∀ i : G, x ∈ J i.val (g i))).card : ℝ) / c := by
    intro G _
    rw [← Finset.sum_div]
    congr 1
    rw [← Nat.cast_sum]
    congr 1
    have hset : Finset.univ.filter (fun x : α => ∀ i ∈ G, x ∈ Finset.univ.biUnion (J i)) =
        Finset.univ.biUnion (fun g : G → Fin m =>
          Finset.univ.filter (fun x : α => ∀ i : G, x ∈ J i.val (g i))) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro hx
        have hex : ∀ i : G, ∃ a : Fin m, x ∈ J i.val a := fun i => by
          simpa [Finset.mem_biUnion] using hx i.val i.property
        choose g hg using hex
        exact ⟨g, hg⟩
      · rintro ⟨g, hg⟩ i hi
        exact ⟨g ⟨i, hi⟩, hg ⟨i, hi⟩⟩
    rw [hset, Finset.card_biUnion]
    intro g₁ _ g₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_filter] at hx₁ hx₂
    apply hne
    funext i
    by_contra hgi
    exact Finset.disjoint_left.mp (hdisj i.val hgi) (hx₁.2 i) (hx₂.2 i)
  calc
    (∏ G ∈ blocks, ((Finset.univ.filter (fun x : α => ∀ i ∈ G, x ∈ Finset.univ.biUnion (J i))).card : ℝ) / c)
        = ∏ G ∈ blocks, ∑ g : G → Fin m,
            ((Finset.univ.filter (fun x : α => ∀ i : G, x ∈ J i.val (g i))).card : ℝ) / c :=
          Finset.prod_congr rfl hblock
    _ = ∑ gs : (G : blocks) → (G.val → Fin m),
          ∏ G : blocks,
            ((Finset.univ.filter (fun x : α => ∀ i : G.val, x ∈ J i.val (gs G i))).card : ℝ) / c := by
          rw [← Finset.prod_attach blocks]
          exact Fintype.prod_sum (fun (G : blocks) (g : G.val → Fin m) =>
            ((Finset.univ.filter (fun x : α => ∀ i : G.val, x ∈ J i.val (g i))).card : ℝ) / c)
    _ = ∑ f : Fin j → Fin m,
          ∏ G ∈ blocks, ((Finset.univ.filter (fun x : α => ∀ i ∈ G, x ∈ J i (f i))).card : ℝ) / c := by
          let toGs : (Fin j → Fin m) → ((G : blocks) → (G.val → Fin m)) :=
            fun f G i => f i.val
          let ofGs : ((G : blocks) → (G.val → Fin m)) → (Fin j → Fin m) :=
            fun gs i => gs ⟨(hpart i).choose, (hpart i).choose_spec.1.1⟩
              ⟨i, (hpart i).choose_spec.1.2⟩
          have hgs_eq : ∀ (gs : (G : blocks) → (G.val → Fin m)) (G : blocks) (i : Fin j) (hi : i ∈ G.val),
              ofGs gs i = gs G ⟨i, hi⟩ := by
            intro gs G i hi
            rcases G with ⟨Gval, hGmem⟩
            dsimp only [ofGs]
            have hval : (hpart i).choose = Gval := ((hpart i).choose_spec.2 Gval ⟨hGmem, hi⟩).symm
            subst hval
            rfl
          let eGs : ((G : blocks) → (G.val → Fin m)) ≃ (Fin j → Fin m) :=
            { toFun := ofGs
              invFun := toGs
              left_inv := fun gs => by
                funext G i
                exact hgs_eq gs G i.val i.property
              right_inv := fun f => by
                funext i
                rfl }
          refine Fintype.sum_equiv eGs _ _ ?_
          intro gs
          rw [← Finset.prod_attach blocks]
          refine Finset.prod_congr rfl fun G _ => ?_
          congr 2
          congr 1
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hx i hi
            change x ∈ J i (ofGs gs i)
            rw [hgs_eq gs G i hi]
            exact hx ⟨i, hi⟩
          · intro hx i
            have hxi : x ∈ J i.val (ofGs gs i.val) := hx i.val i.property
            rwa [hgs_eq gs G i.val i.property] at hxi

end TothWeightedMultipleArcs.EditReduction
