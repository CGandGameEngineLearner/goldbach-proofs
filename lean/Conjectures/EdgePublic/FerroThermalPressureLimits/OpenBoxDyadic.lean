import Mathlib
import Conjectures.EdgePublic.FerroThermalTraceUniformBound.DyadicBound
import Conjectures.EdgePublic.FerroThermalPressureLimits.SpinDict

namespace Conjectures.EdgePublic.FerroThermalPressureLimits

open scoped Classical BigOperators
open Conjectures.EdgePublic.FerroThermalTraceUniformBound

/-! ### Part A: Open-box dyadic uniform thermal trace bound -/

/-- Dyadic sub-box inside `[a 0, b 0) × [a 1, b 1) × [a 2, b 2)`. -/
def boxDyBox (l : ℕ) (a b : Fin 3 → ℕ) (k : ℕ) (m : Fin 3 → ℕ) : Finset (ferroX l) :=
  boxSet l (fun i => a i + dyLo (b i - a i) k (m i)) (fun i => a i + dyHi (b i - a i) k (m i))

def boxDyBoxEdges (l : ℕ) (a b : Fin 3 → ℕ) (k : ℕ) (m : Fin 3 → ℕ) : Finset (ferroE l) :=
  boxEdges l (fun i => a i + dyLo (b i - a i) k (m i)) (fun i => a i + dyHi (b i - a i) k (m i))

lemma boxDyBox_zero (l : ℕ) (a b : Fin 3 → ℕ) :
    boxDyBox l a b 0 (fun _ => 0) = boxSet l a b := by
  ext x
  simp only [boxDyBox, boxSet, dyLo, dyHi, pow_zero, mul_zero, zero_add, mul_one, Nat.div_one,
    Finset.mem_filter, Finset.mem_univ, true_and, add_zero]
  refine forall_congr' fun i => ?_
  by_cases h : a i ≤ b i
  · rw [Nat.add_sub_cancel' h]
  · constructor <;> intro hx <;> omega

lemma boxDyBox_disjoint {l : ℕ} {a b : Fin 3 → ℕ} {k : ℕ} {m₁ m₂ : Fin 3 → ℕ} (hne : m₁ ≠ m₂) :
    Disjoint (boxDyBox l a b k m₁) (boxDyBox l a b k m₂) := by
  rw [Finset.disjoint_left]; intro x h1 h2
  simp only [boxDyBox, boxSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  have hex : ∃ i : Fin 3, m₁ i ≠ m₂ i := by by_contra hall; push Not at hall; exact hne (funext hall)
  rcases hex with ⟨i, hi⟩
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have hle : dyHi (b i - a i) k (m₁ i) ≤ dyLo (b i - a i) k (m₂ i) := by
      unfold dyHi dyLo; exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
    have := (h1 i).2; have := (h2 i).1; omega
  · have hle : dyHi (b i - a i) k (m₂ i) ≤ dyLo (b i - a i) k (m₁ i) := by
      unfold dyHi dyLo; exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
    have := (h2 i).2; have := (h1 i).1; omega

lemma boxDyBox_children_union (l : ℕ) (a b : Fin 3 → ℕ) (k : ℕ) (m : Fin 3 → ℕ) :
    boxDyBox l a b k m = Finset.univ.biUnion (fun c : Fin 3 → Fin 2 =>
      boxDyBox l a b (k + 1) (fun i => 2 * m i + (c i).val)) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, boxDyBox, boxSet, Finset.mem_filter]
  constructor
  · intro hx
    refine ⟨fun i => if (x i).val < a i + dyLo (b i - a i) (k + 1) (2 * m i + 1) then 0 else 1, fun i => ?_⟩
    have hxi := hx i; dsimp only
    split_ifs with hlt
    · simp only [Fin.val_zero, add_zero, dyLo_child_even, dyHi_child_even_eq_dyLo_odd]
      exact ⟨hxi.1, hlt⟩
    · simp only [Fin.val_one, dyHi_child_odd]
      exact ⟨by omega, hxi.2⟩
  · rintro ⟨c, hc⟩ i
    have hci := hc i; have hlt2 := (c i).isLt
    by_cases h0 : (c i).val = 0
    · rw [h0] at hci
      simp only [add_zero, dyLo_child_even, dyHi_child_even_eq_dyLo_odd] at hci
      have hle : dyLo (b i - a i) (k + 1) (2 * m i + 1) ≤ dyHi (b i - a i) k (m i) := by
        rw [← dyHi_child_odd]; exact dyLo_le_dyHi _ _ _
      exact ⟨hci.1, by omega⟩
    · have h1 : (c i).val = 1 := by omega
      rw [h1] at hci
      simp only [dyHi_child_odd] at hci
      have hle : dyLo (b i - a i) k (m i) ≤ dyLo (b i - a i) (k + 1) (2 * m i + 1) := by
        rw [← dyLo_child_even, ← dyHi_child_even_eq_dyLo_odd]; exact dyLo_le_dyHi _ _ _
      exact ⟨by omega, hci.2⟩

/-- Build a dyadic `MergeTree` on any box `boxSet l a b` with sides `≤ 2 ^ J`. -/
noncomputable def buildBoxDyadicTree (l : ℕ) (a b : Fin 3 → ℕ) (J : ℕ)
    (hJ : ∀ i, b i - a i ≤ 2 ^ J) :
    (d : ℕ) → (k : ℕ) → k + d = J → (m : Fin 3 → ℕ) → Option (MergeTree (ferroX l))
  | 0, k, _, m =>
    if hne : (boxDyBox l a b k m).Nonempty then some (MergeTree.leaf hne.choose) else none
  | d + 1, k, hk, m =>
    let childList : List (MergeTree (ferroX l)) :=
      (Finset.univ : Finset (Fin 3 → Fin 2)).toList.filterMap fun c =>
        buildBoxDyadicTree l a b J hJ d (k + 1) (by omega) (fun i => 2 * m i + (c i).val)
    if hne : childList ≠ [] then some (foldTrees childList hne) else none

lemma buildBoxDyadicTree_spec (l : ℕ) (a b : Fin 3 → ℕ) (J : ℕ) (hJ : ∀ i, b i - a i ≤ 2 ^ J) :
    ∀ (d k : ℕ) (hk : k + d = J) (m : Fin 3 → ℕ),
      (buildBoxDyadicTree l a b J hJ d k hk m = none → boxDyBox l a b k m = ∅) ∧
      (∀ T, buildBoxDyadicTree l a b J hJ d k hk m = some T → T.Valid ∧ T.leaves = boxDyBox l a b k m) := by
  intro d; induction d with
  | zero =>
    intro k hk m; have hkeq : k = J := by omega
    subst k
    constructor
    · intro h; unfold buildBoxDyadicTree at h; split_ifs at h with hne
      exact Finset.not_nonempty_iff_eq_empty.mp hne
    · intro T hT; unfold buildBoxDyadicTree at hT; split_ifs at hT with hne
      have hT_eq : T = MergeTree.leaf hne.choose := Option.some.inj hT.symm; subst hT_eq
      refine ⟨trivial, ?_⟩
      set x0 := hne.choose; have hx0 := hne.choose_spec
      ext y; simp only [MergeTree.leaves, Finset.mem_singleton]
      refine ⟨fun hy => hy ▸ hx0, fun hy => ?_⟩
      simp only [boxDyBox, boxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy hx0
      ext i
      have hdiff := dyHi_sub_dyLo_le_one (b i - a i) J (m i) (hJ i)
      have h1 := hy i; have h2 := hx0 i
      exact ZMod.val_injective (l + 3) (by
        change a i + dyLo (b i - a i) J (m i) ≤ (y i).val ∧ (y i).val < a i + dyHi (b i - a i) J (m i) at h1
        change a i + dyLo (b i - a i) J (m i) ≤ (x0 i).val ∧ (x0 i).val < a i + dyHi (b i - a i) J (m i) at h2
        omega)
  | succ d ih_spec =>
    intro k hk m; unfold buildBoxDyadicTree
    set bs : List (Fin 3 → Fin 2) := (Finset.univ : Finset (Fin 3 → Fin 2)).toList
    set childList : List (MergeTree (ferroX l)) :=
      bs.filterMap fun c => buildBoxDyadicTree l a b J hJ d (k + 1) (by omega) (fun i => 2 * m i + (c i).val)
    have hchild_spec : ∀ T ∈ childList,
        ∃ c : Fin 3 → Fin 2, buildBoxDyadicTree l a b J hJ d (k + 1) (by omega) (fun i => 2 * m i + (c i).val) = some T ∧
          T.Valid ∧ T.leaves = boxDyBox l a b (k + 1) (fun i => 2 * m i + (c i).val) := by
      intro T hT; rw [List.mem_filterMap] at hT; rcases hT with ⟨c, _, hc⟩
      exact ⟨c, hc, (ih_spec (k + 1) (by omega) _).2 T hc⟩
    have hunion_eq : (childList.map MergeTree.leaves).foldr (· ∪ ·) ∅ = boxDyBox l a b k m := by
      rw [boxDyBox_children_union l a b k m]; ext x
      have hfm : ∀ L : List (Finset (ferroX l)), x ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ S ∈ L, x ∈ S := by
        intro L; induction L with | nil => simp | cons h tl ih => simp [ih]
      rw [hfm]; simp only [List.mem_map, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨S, ⟨T, hT, rfl⟩, hxS⟩
        rcases hchild_spec T hT with ⟨c, _, _, hl⟩; exact ⟨c, hl ▸ hxS⟩
      · rintro ⟨c, hxc⟩
        cases hopt : buildBoxDyadicTree l a b J hJ d (k + 1) (by omega) (fun i => 2 * m i + (c i).val) with
        | none => have hemp := (ih_spec (k + 1) (by omega) _).1 hopt; rw [hemp] at hxc; simp at hxc
        | some T =>
          refine ⟨T.leaves, ⟨T, List.mem_filterMap.mpr ⟨c, Finset.mem_toList.mpr (Finset.mem_univ c), hopt⟩, rfl⟩, ?_⟩
          rw [((ih_spec (k + 1) (by omega) _).2 T hopt).2]; exact hxc
    dsimp only; split_ifs with hne
    · refine ⟨(fun h => by cases h), fun T hT => ?_⟩
      have hT_eq : T = foldTrees childList hne := Option.some.inj hT.symm; subst hT_eq
      have hpw : childList.Pairwise (fun T₁ T₂ => Disjoint T₁.leaves T₂.leaves) := by
        have hfm : ∀ (L : List (Fin 3 → Fin 2)), L.Pairwise (· ≠ ·) →
            (L.filterMap fun c => buildBoxDyadicTree l a b J hJ d (k + 1) (by omega) (fun i => 2 * m i + (c i).val)).Pairwise
              (fun T₁ T₂ => Disjoint T₁.leaves T₂.leaves) := by
          intro L hL; induction L with
          | nil => simp
          | cons c tl ihL =>
            rw [List.pairwise_cons] at hL; simp only [List.filterMap_cons]
            cases hopt : buildBoxDyadicTree l a b J hJ d (k + 1) (by omega) (fun i => 2 * m i + (c i).val) with
            | none => exact ihL hL.2
            | some T₁ =>
              rw [List.pairwise_cons]
              refine ⟨fun T₂ hT₂ => ?_, ihL hL.2⟩
              rw [List.mem_filterMap] at hT₂; rcases hT₂ with ⟨c₂, hc₂, hopt₂⟩
              have hne_m : (fun i => 2 * m i + (c i).val) ≠ (fun i => 2 * m i + (c₂ i).val) := by
                intro h; apply hL.1 c₂ hc₂; ext i; have := congr_fun h i; omega
              rw [((ih_spec (k + 1) (by omega) _).2 T₁ hopt).2, ((ih_spec (k + 1) (by omega) _).2 T₂ hopt₂).2]
              exact boxDyBox_disjoint hne_m
        exact hfm bs (Finset.nodup_toList _)
      refine ⟨foldTrees_valid childList hne (fun X hX => by rcases hchild_spec X hX with ⟨_, _, hv, _⟩; exact hv) hpw, ?_⟩
      rw [foldTrees_leaves, hunion_eq]
    · refine ⟨fun _ => ?_, fun T hT => by cases hT⟩
      have hemp : childList = [] := by
        by_contra hnn; exact hne hnn
      rw [hemp] at hunion_eq; simpa using hunion_eq.symm

/-- Open-box dyadic level of a subtree `S`. -/
noncomputable def boxDyLevel (l : ℕ) (a b : Fin 3 → ℕ) (J : ℕ) (S : MergeTree (ferroX l)) : ℕ :=
  if h : ((Finset.range J).filter fun k => ∃ m : Fin 3 → ℕ, S.leaves ⊆ boxDyBox l a b k m).Nonempty then
    ((Finset.range J).filter fun k => ∃ m : Fin 3 → ℕ, S.leaves ⊆ boxDyBox l a b k m).max' h
  else 0

private lemma leaves_ne {α : Type*} [DecidableEq α] : ∀ T : MergeTree α, T.leaves.Nonempty
  | .leaf x => ⟨x, Finset.mem_singleton_self x⟩
  | .node A _ => (leaves_ne A).mono Finset.subset_union_left

lemma boxDyLevel_eq_of_split {l : ℕ} {a b : Fin 3 → ℕ} {J k : ℕ} (hk : k < J) (m : Fin 3 → ℕ)
    (S : MergeTree (ferroX l)) (hsub : S.leaves ⊆ boxDyBox l a b k m)
    (hnot_child : ¬ ∃ c : Fin 3 → Fin 2, S.leaves ⊆ boxDyBox l a b (k + 1) (fun i => 2 * m i + (c i).val)) :
    boxDyLevel l a b J S = k := by
  set F := (Finset.range J).filter fun j => ∃ m' : Fin 3 → ℕ, S.leaves ⊆ boxDyBox l a b j m'
  have hk_mem : k ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, m, hsub⟩
  have hne : F.Nonempty := ⟨k, hk_mem⟩
  unfold boxDyLevel; dsimp only [F] at hne; simp only [hne, ↓reduceDIte]
  refine le_antisymm ?_ (Finset.le_max' F k hk_mem)
  rw [Finset.max'_le_iff]; intro j hj; by_contra hgt; push Not at hgt
  rcases (Finset.mem_filter.mp hj).2 with ⟨m', hm'⟩
  have hbox_sub : ∀ (d : ℕ) (m0 : Fin 3 → ℕ),
      boxDyBox l a b (k + 1 + d) m0 ⊆ boxDyBox l a b (k + 1) (fun i => m0 i / 2 ^ d) := by
    intro d; induction d with
    | zero => intro m0; simp
    | succ d ih =>
      intro m0
      have h1 : boxDyBox l a b (k + 1 + d + 1) m0 ⊆ boxDyBox l a b (k + 1 + d) (fun i => m0 i / 2) := by
        rw [boxDyBox_children_union l a b (k + 1 + d)]; intro x hx; rw [Finset.mem_biUnion]
        refine ⟨fun i => ⟨m0 i % 2, Nat.mod_lt _ (by norm_num)⟩, Finset.mem_univ _, ?_⟩
        have heq : (fun i => 2 * (m0 i / 2) + (⟨m0 i % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2).val) = m0 := by
          ext i; dsimp only; omega
        rwa [heq]
      refine h1.trans ((ih _).trans ?_)
      have heq : (fun i => m0 i / 2 / 2 ^ d) = (fun i => m0 i / 2 ^ (d + 1)) := by
        ext i; rw [Nat.div_div_eq_div_mul, pow_succ']
      rw [heq]
  have hsub_k1 : S.leaves ⊆ boxDyBox l a b (k + 1) (fun i => m' i / 2 ^ (j - (k + 1))) := by
    have heq : k + 1 + (j - (k + 1)) = j := by omega
    refine hm'.trans ?_; simpa only [heq] using hbox_sub (j - (k + 1)) m'
  rcases leaves_ne S with ⟨x0, hx0⟩
  have hx0_k : x0 ∈ boxDyBox l a b k m := hsub hx0
  have hx0_k1 : x0 ∈ boxDyBox l a b (k + 1) (fun i => m' i / 2 ^ (j - (k + 1))) := hsub_k1 hx0
  rw [boxDyBox_children_union l a b k m, Finset.mem_biUnion] at hx0_k
  rcases hx0_k with ⟨c, _, hx0_c⟩
  have hm1_eq : (fun i => m' i / 2 ^ (j - (k + 1))) = fun i => 2 * m i + (c i).val := by
    by_contra hne_m; exact Finset.disjoint_left.mp (boxDyBox_disjoint hne_m) hx0_k1 hx0_c
  rw [hm1_eq] at hsub_k1; exact hnot_child ⟨c, hsub_k1⟩

/-- Helper: elementary dyadic `min u u⁻¹` sum bound (public copy). -/
lemma open_dyadic_min_sum_le {J : ℕ} {u : ℕ → ℝ} (hu_pos : ∀ k, 0 < u k)
    (hstep : ∀ k, u (k + 1) = u k / 2) :
    (∑ k ∈ (Finset.range J).filter (fun k => u k ≤ 1), u k) ≤ 2 ∧
    (∑ k ∈ (Finset.range J).filter (fun k => 1 < u k), (u k)⁻¹) ≤ 2 := by
  have hpow : ∀ a b : ℕ, a ≤ b → u b = u a * (1 / 2 : ℝ) ^ (b - a) := by
    intro a b hab; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab; rw [Nat.add_sub_cancel_left]
    induction d with | zero => simp | succ d ih => rw [← add_assoc, hstep, ih, pow_succ]; ring
  constructor
  · set S := (Finset.range J).filter (fun k => u k ≤ 1)
    by_cases hne : S.Nonempty
    · set k0 := S.min' hne
      have hk0_le1 : u k0 ≤ 1 := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
      calc ∑ k ∈ S, u k ≤ ∑ k ∈ S, (1 / 2 : ℝ) ^ (k - k0) := Finset.sum_le_sum fun k hk => by
              rw [hpow k0 k (Finset.min'_le S k hk)]; exact mul_le_of_le_one_left (by positivity) hk0_le1
        _ = ∑ d ∈ S.image (fun k => k - k0), (1 / 2 : ℝ) ^ d :=
              (Finset.sum_image fun a ha b hb h => by
                have := Finset.min'_le S a ha; have := Finset.min'_le S b hb; omega).symm
        _ ≤ ∑ d ∈ Finset.range J, (1 / 2 : ℝ) ^ d :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => by
                rcases Finset.mem_image.mp hd with ⟨k, hk, rfl⟩
                have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1; exact Finset.mem_range.mpr (by omega))
                fun _ _ _ => by positivity
        _ ≤ 2 := by
              rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
              have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ J := by positivity
              have hsub : ((1 / 2 : ℝ) ^ J - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ J := by ring
              rw [hsub]; linarith only [hnn]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; norm_num
  · set S := (Finset.range J).filter (fun k => 1 < u k)
    by_cases hne : S.Nonempty
    · set k1 := S.max' hne
      have hk1_mem := Finset.max'_mem S hne
      have hk1_gt1 : 1 < u k1 := (Finset.mem_filter.mp hk1_mem).2
      calc ∑ k ∈ S, (u k)⁻¹ ≤ ∑ k ∈ S, (1 / 2 : ℝ) ^ (k1 - k) := Finset.sum_le_sum fun k hk => by
              have h1 := hpow k k1 (Finset.le_max' S k hk)
              have hinv : (u k)⁻¹ = (u k1)⁻¹ * (1 / 2 : ℝ) ^ (k1 - k) := by
                rw [h1, mul_inv]; field_simp [(hu_pos k).ne', (by positivity : (1 / 2 : ℝ) ^ (k1 - k) ≠ 0)]
              rw [hinv]; exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hk1_gt1.le)
        _ = ∑ d ∈ S.image (fun k => k1 - k), (1 / 2 : ℝ) ^ d :=
              (Finset.sum_image fun a ha b hb h => by
                have := Finset.le_max' S a ha; have := Finset.le_max' S b hb; omega).symm
        _ ≤ ∑ d ∈ Finset.range J, (1 / 2 : ℝ) ^ d :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => by
                rcases Finset.mem_image.mp hd with ⟨k, hk, rfl⟩
                have := Finset.mem_range.mp (Finset.mem_filter.mp hk1_mem).1; exact Finset.mem_range.mpr (by omega))
                fun _ _ _ => by positivity
        _ ≤ 2 := by
              rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
              have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ J := by positivity
              have hsub : ((1 / 2 : ℝ) ^ J - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ J := by ring
              rw [hsub]; linarith only [hnn]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; norm_num

/-- Helper: single-scale log-geometric bound. -/
lemma open_log_geom_term_bound {u lam : ℝ} (hu_pos : 0 < u)
    (hlam_eq : lam = (1 / 384 : ℝ) * min u u⁻¹ / u ^ 2) :
    u ^ (-3 : ℤ) * Real.log (1 / (1 - Real.exp (-lam))) ≤
      if u ≤ 1 then (385 * 24 * (384 : ℝ) ^ 4) * u else 388 * u⁻¹ := by
  have hmin_pos : 0 < min u u⁻¹ := lt_min hu_pos (inv_pos.mpr hu_pos)
  have hlam_pos : 0 < lam := by rw [hlam_eq]; positivity
  split_ifs with hu1
  · have hlam_val : lam = 1 / (384 * u) := by
      rw [hlam_eq, min_eq_left (hu1.trans ((one_le_inv₀ hu_pos).mpr hu1))]; field_simp [hu_pos.ne']
    have hlam_ge : (1 / 384 : ℝ) ≤ lam := by rw [hlam_val, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have h1sub : (1 / 385 : ℝ) ≤ 1 - Real.exp (-lam) := by
      rw [Real.exp_neg]
      have hinv : (Real.exp lam)⁻¹ ≤ 384 / 385 := by
        rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith [Real.add_one_le_exp lam]
      linarith
    have hlog_le : Real.log (1 / (1 - Real.exp (-lam))) ≤ 385 * Real.exp (-lam) := by
      have hlt1 : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam_pos)
      have h1 := Real.log_le_sub_one_of_pos (div_pos one_pos (by linarith : 0 < 1 - Real.exp (-lam)))
      have h2 : 1 / (1 - Real.exp (-lam)) - 1 = Real.exp (-lam) / (1 - Real.exp (-lam)) := by
        field_simp [(by linarith : 1 - Real.exp (-lam) ≠ 0)]; ring
      have h3 := div_le_div_of_nonneg_left (Real.exp_pos (-lam)).le (by norm_num : (0 : ℝ) < 1 / 385) h1sub
      linarith
    have hexp_neg_le : Real.exp (-lam) ≤ 24 * (384 : ℝ) ^ 4 * u ^ 4 := by
      have h4 := Real.pow_div_factorial_le_exp lam hlam_pos.le 4
      rw [show ((Nat.factorial 4 : ℕ) : ℝ) = 24 by norm_num] at h4
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
      calc (24 * (384 : ℝ) ^ 4 * u ^ 4)⁻¹ = lam ^ 4 / 24 := by rw [hlam_val]; field_simp [hu_pos.ne']
        _ ≤ Real.exp lam := h4
    have h1 := mul_le_mul_of_nonneg_left (hlog_le.trans (mul_le_mul_of_nonneg_left hexp_neg_le (by norm_num)))
      (zpow_nonneg hu_pos.le (-3 : ℤ))
    exact h1.trans_eq (by simp only [zpow_neg]; field_simp [hu_pos.ne'])
  · push Not at hu1
    have hlam_val : lam = 1 / (384 * u ^ 3) := by
      rw [hlam_eq, min_eq_right ((inv_le_one_of_one_le₀ hu1.le).trans hu1.le)]; field_simp [hu_pos.ne']
    have h1sub : lam / (1 + lam) ≤ 1 - Real.exp (-lam) := by
      rw [Real.exp_neg]
      have h1 : (Real.exp lam)⁻¹ ≤ (1 + lam)⁻¹ := inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp lam])
      have h2 : lam / (1 + lam) = 1 - (1 + lam)⁻¹ := by field_simp [(by linarith : 1 + lam ≠ 0)]; ring
      linarith
    have hdiv_le : 1 / (1 - Real.exp (-lam)) ≤ 385 * u ^ 3 := by
      have h1 := div_le_div_of_nonneg_left zero_le_one (div_pos hlam_pos (by linarith)) h1sub
      have h2 : 1 / (lam / (1 + lam)) = 1 + 1 / lam := by field_simp [hlam_pos.ne', (by linarith : 1 + lam ≠ 0)]; ring
      have h3 : 1 / lam = 384 * u ^ 3 := by rw [hlam_val]; field_simp [hu_pos.ne']
      linarith [one_le_pow₀ hu1.le (n := 3)]
    have hlog_le : Real.log (1 / (1 - Real.exp (-lam))) ≤ 388 * u := by
      have hlt1 : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam_pos)
      have h1 := Real.log_le_log (div_pos one_pos (by linarith)) hdiv_le
      rw [Real.log_mul (by norm_num) (pow_ne_zero 3 hu_pos.ne'), Real.log_pow] at h1
      push_cast at h1
      nlinarith [h1, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 385), Real.log_le_sub_one_of_pos hu_pos, hu1]
    have h1 := mul_le_mul_of_nonneg_left hlog_le (zpow_nonneg hu_pos.le (-3 : ℤ))
    have h2 : u ^ (-3 : ℤ) * (388 * u) = 388 * (u ^ 2)⁻¹ := by simp only [zpow_neg]; field_simp [hu_pos.ne']
    have h3 : (u ^ 2)⁻¹ ≤ u⁻¹ := inv_anti₀ hu_pos (by nlinarith [hu1])
    nlinarith [h1, h2, h3]

private lemma open_geom_prod_bound {M J : ℕ} (hM2 : 2 ≤ M) {t : ℝ} (ht_pos : 0 < t) :
    let lk : ℕ → ℝ := fun k => (M : ℝ) / ((2 : ℝ) ^ k)
    let uk : ℕ → ℝ := fun k => lk k / Real.sqrt t
    let ak : ℕ → ℝ := fun k => (1 / 4 : ℝ) * min (uk k) ((uk k)⁻¹)
    let muk : ℕ → ℝ := fun k => ak k / (96 * (lk k) ^ 2)
    ∏ j ∈ Finset.Ico 0 J, (1 / (1 - Real.exp (-(t * muk j)))) ^ (7 * 8 ^ (j - 0)) ≤
      Real.exp (ferroC * (M : ℝ) ^ 3 * t ^ (-(3 : ℝ) / 2)) := by
  intro lk uk ak muk
  have hlk_pos : ∀ k, 0 < lk k := fun k => div_pos (Nat.cast_pos.mpr (by omega)) (by positivity)
  have huk_pos : ∀ k, 0 < uk k := fun k => div_pos (hlk_pos k) (Real.sqrt_pos.mpr ht_pos)
  have huk_step : ∀ k, uk (k + 1) = uk k / 2 := fun k => by dsimp only [uk, lk]; rw [pow_succ]; ring
  have hak_pos : ∀ k, 0 < ak k := fun k => mul_pos (by norm_num) (lt_min (huk_pos k) (inv_pos.mpr (huk_pos k)))
  have hmuk_pos : ∀ k, 0 < muk k := fun k => div_pos (hak_pos k) (by positivity)
  rw [Nat.Ico_zero_eq_range]
  have hprod_pos : ∀ j ∈ Finset.range J, 0 < (1 / (1 - Real.exp (-(t * muk j)))) ^ (7 * 8 ^ (j - 0)) := fun j _ =>
    pow_pos (div_pos one_pos (by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos ht_pos (hmuk_pos j)))])) _
  rw [← Real.exp_log (Finset.prod_pos hprod_pos)]
  refine Real.exp_le_exp.mpr ?_
  rw [Real.log_prod fun j hj => (hprod_pos j hj).ne']
  have hterm_log : ∀ j ∈ Finset.range J,
      Real.log ((1 / (1 - Real.exp (-(t * muk j)))) ^ (7 * 8 ^ (j - 0))) ≤
      7 * (M : ℝ) ^ 3 * t ^ (-(3 : ℝ) / 2) *
        (if uk j ≤ 1 then (385 * 24 * (384 : ℝ) ^ 4) * uk j else 388 * (uk j)⁻¹) := by
    intro j _; rw [Nat.sub_zero, Real.log_pow]
    have hlam_eq : t * muk j = (1 / 384 : ℝ) * min (uk j) ((uk j)⁻¹) / (uk j) ^ 2 := by
      dsimp only [muk, ak, uk]; field_simp [(hlk_pos j).ne', (Real.sqrt_pos.mpr ht_pos).ne']
      rw [Real.sq_sqrt ht_pos.le]; ring
    have h8_eq : ((8 ^ j : ℕ) : ℝ) = (M : ℝ) ^ 3 * t ^ (-(3 : ℝ) / 2) * (uk j) ^ (-3 : ℤ) := by
      have ht32 : t ^ (-(3 : ℝ) / 2) = (Real.sqrt t) ^ (-3 : ℤ) := by
        rw [Real.sqrt_eq_rpow, show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast,
          ← Real.rpow_natCast (t ^ ((1 : ℝ) / 2)) 3, ← Real.rpow_mul ht_pos.le, ← Real.rpow_neg ht_pos.le]
        congr 1; norm_num
      rw [ht32]; dsimp only [uk, lk]
      rw [show ((8 ^ j : ℕ) : ℝ) = ((2 : ℝ) ^ j) ^ 3 by push_cast; rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul, mul_comm, pow_mul]]
      simp only [zpow_neg]; field_simp [(Nat.cast_pos.mpr (by omega : 0 < M)).ne', (by positivity : (2 : ℝ) ^ j ≠ 0), (Real.sqrt_pos.mpr ht_pos).ne']
    rw [show ((7 * 8 ^ j : ℕ) : ℝ) = 7 * (M : ℝ) ^ 3 * t ^ (-(3 : ℝ) / 2) * (uk j) ^ (-3 : ℤ) by rw [Nat.cast_mul, Nat.cast_ofNat, h8_eq]; ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left (open_log_geom_term_bound (huk_pos j) hlam_eq) (by positivity)
  refine (Finset.sum_le_sum hterm_log).trans ?_
  rw [← Finset.mul_sum]
  have hsum_dy : (∑ j ∈ Finset.range J, if uk j ≤ 1 then (385 * 24 * (384 : ℝ) ^ 4) * uk j else 388 * (uk j)⁻¹) ≤
      2 * 385 * 24 * (384 : ℝ) ^ 4 + 776 := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range J) (fun j => uk j ≤ 1)]
    have h1 : (∑ j ∈ (Finset.range J).filter (fun j => uk j ≤ 1),
        if uk j ≤ 1 then (385 * 24 * (384 : ℝ) ^ 4) * uk j else 388 * (uk j)⁻¹) =
        (385 * 24 * (384 : ℝ) ^ 4) * ∑ j ∈ (Finset.range J).filter (fun j => uk j ≤ 1), uk j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
    have h2 : (∑ j ∈ (Finset.range J).filter (fun j => ¬ uk j ≤ 1),
        if uk j ≤ 1 then (385 * 24 * (384 : ℝ) ^ 4) * uk j else 388 * (uk j)⁻¹) =
        388 * ∑ j ∈ (Finset.range J).filter (fun j => 1 < uk j), (uk j)⁻¹ := by
      rw [show (Finset.range J).filter (fun j => ¬ uk j ≤ 1) = (Finset.range J).filter (fun j => 1 < uk j) by ext j; simp [not_le],
          Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => by simp [not_le.mpr (Finset.mem_filter.mp hj).2]
    rw [h1, h2]; have hmin := open_dyadic_min_sum_le (J := J) huk_pos huk_step; linarith [hmin.1, hmin.2]
  exact (mul_le_mul_of_nonneg_left hsum_dy (by positivity)).trans_eq (by unfold ferroC; ring)

private lemma open_box_tree_energy_geom {l : ℕ} {a b : Fin 3 → ℕ} {J : ℕ}
    (hJ_side : ∀ i, b i - a i ≤ 2 ^ J) (muk : ℕ → ℝ) (hmuk_pos : ∀ k, 0 < muk k)
    {t : ℝ} (ht_pos : 0 < t)
    (d k : ℕ) (hk : k + d = J) (m : Fin 3 → ℕ) (hm : ∀ i, m i < 2 ^ k)
    (T : MergeTree (ferroX l))
    (hT : buildBoxDyadicTree l a b J hJ_side d k hk m = some T) :
    let w_u : MergeTree (ferroX l) → ℝ := fun S => muk (boxDyLevel l a b J S)
    let w_t : MergeTree (ferroX l) → ℝ := fun S => t * w_u S
    let c_box : MergeTree (ferroX l) → ℝ := fun S =>
      ∑ k ∈ Finset.range J, ∑ m : Fin 3 → Fin (2 ^ k),
        if S.leaves = boxDyBox l a b k (fun i => (m i).val) then muk k else 0
    (∀ i : ChainIdx T, treeEnergy w_u T i ≤ subtreeDefectSum c_box T i) ∧
    treeGeomProd w_t T ≤ ∏ j ∈ Finset.Ico k J, (1 / (1 - Real.exp (-(t * muk j)))) ^ (7 * 8 ^ (j - k)) := by
  intro w_u w_t c_box
  have hw_u_pos : ∀ S, 0 < w_u S := fun S => hmuk_pos _
  have hw_t_pos : ∀ S, 0 < w_t S := fun S => mul_pos ht_pos (hw_u_pos S)
  have hc_box_nn : ∀ S, 0 ≤ c_box S := fun S =>
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun m _ => by
      split_ifs; exact (hmuk_pos k).le; exact le_rfl
  induction d generalizing k m T with
  | zero =>
    have hkeq : k = J := by omega
    subst k
    unfold buildBoxDyadicTree at hT; split_ifs at hT with hne
    have hT_eq : T = MergeTree.leaf hne.choose := Option.some.inj hT.symm; subst hT_eq
    exact ⟨fun ⟨_, lbl⟩ => by cases lbl; simp [treeEnergy, treeEnergyLabel, subtreeDefectSum, subtreeDefectSumLabel], by simp [treeGeomProd]⟩
  | succ d ih =>
    have hkJ : k < J := by omega
    unfold buildBoxDyadicTree at hT; dsimp only at hT
    set bs : List (Fin 3 → Fin 2) := (Finset.univ : Finset (Fin 3 → Fin 2)).toList
    set childList : List (MergeTree (ferroX l)) :=
      bs.filterMap fun c => buildBoxDyadicTree l a b J hJ_side d (k + 1) (by omega) (fun i => 2 * m i + (c i).val)
    split_ifs at hT with hne
    have hT_eq : T = foldTrees childList hne := Option.some.inj hT.symm; subst hT_eq
    have hT_leaves : (foldTrees childList hne).leaves = boxDyBox l a b k m :=
      ((buildBoxDyadicTree_spec l a b J hJ_side (d + 1) k hk m).2 _ (by unfold buildBoxDyadicTree; simp [bs, childList, hne])).2
    have hchild_spec : ∀ C ∈ childList,
        ∃ c : Fin 3 → Fin 2, buildBoxDyadicTree l a b J hJ_side d (k + 1) (by omega) (fun i => 2 * m i + (c i).val) = some C ∧
          C.Valid ∧ C.leaves = boxDyBox l a b (k + 1) (fun i => 2 * m i + (c i).val) := by
      intro C hC; rw [List.mem_filterMap] at hC; rcases hC with ⟨c, _, hc⟩
      exact ⟨c, hc, (buildBoxDyadicTree_spec l a b J hJ_side d (k + 1) (by omega) _).2 C hc⟩
    have hchild_ih : ∀ C ∈ childList,
        (∀ i : ChainIdx C, treeEnergy w_u C i ≤ subtreeDefectSum c_box C i) ∧
        treeGeomProd w_t C ≤ ∏ j ∈ Finset.Ico (k + 1) J, (1 / (1 - Real.exp (-(t * muk j)))) ^ (7 * 8 ^ (j - (k + 1))) := by
      intro C hC; rcases hchild_spec C hC with ⟨c, hc, _, _⟩
      exact ih (k + 1) (by omega) _ (fun i => by have := hm i; have := (c i).isLt; rw [pow_succ']; omega) C hc
    have hchild_pw : childList.Pairwise (fun T₁ T₂ => Disjoint T₁.leaves T₂.leaves) := by
      have hfm : ∀ (L : List (Fin 3 → Fin 2)), L.Pairwise (· ≠ ·) →
          (L.filterMap fun c => buildBoxDyadicTree l a b J hJ_side d (k + 1) (by omega) (fun i => 2 * m i + (c i).val)).Pairwise
            (fun T₁ T₂ => Disjoint T₁.leaves T₂.leaves) := by
        intro L hL; induction L with
        | nil => simp
        | cons c tl ihL =>
          rw [List.pairwise_cons] at hL; simp only [List.filterMap_cons]
          cases hopt : buildBoxDyadicTree l a b J hJ_side d (k + 1) (by omega) (fun i => 2 * m i + (c i).val) with
          | none => exact ihL hL.2
          | some T1 =>
            refine List.pairwise_cons.mpr ⟨fun T2 hT2 => ?_, ihL hL.2⟩
            rcases List.mem_filterMap.mp hT2 with ⟨c2, hc2, hopt2⟩
            rw [((buildBoxDyadicTree_spec l a b J hJ_side d (k + 1) (by omega) _).2 T1 hopt).2,
                ((buildBoxDyadicTree_spec l a b J hJ_side d (k + 1) (by omega) _).2 T2 hopt2).2]
            exact boxDyBox_disjoint fun heq => hL.1 c2 hc2 (funext fun i => Fin.ext (by have := congr_fun heq i; omega))
      exact hfm bs (Finset.nodup_toList _)
    have hlevel_merge : ∀ S : MergeTree (ferroX l),
        (∃ A' B', S = MergeTree.node A' B' ∧ A'.leaves ∪ B'.leaves ⊆ (foldTrees childList hne).leaves ∧
          ¬ ∃ C ∈ childList, S.leaves ⊆ C.leaves) →
        boxDyLevel l a b J S = k := by
      rintro S ⟨A', B', rfl, hsub_root, hnot_in⟩
      rw [hT_leaves] at hsub_root
      refine boxDyLevel_eq_of_split hkJ m (MergeTree.node A' B') hsub_root ?_
      intro ⟨c, hsub_c⟩; apply hnot_in
      have hne_S : (A'.leaves ∪ B'.leaves).Nonempty := by
        have : ∀ T' : MergeTree (ferroX l), T'.leaves.Nonempty := fun T' => by
          induction T' with
          | leaf x => exact ⟨x, by simp [MergeTree.leaves]⟩
          | node L _ ihL _ => exact ihL.mono Finset.subset_union_left
        exact (this A').mono Finset.subset_union_left
      cases hopt : buildBoxDyadicTree l a b J hJ_side d (k + 1) (by omega) (fun i => 2 * m i + (c i).val) with
      | none =>
        have hemp := (buildBoxDyadicTree_spec l a b J hJ_side d (k + 1) (by omega) _).1 hopt
        rw [hemp] at hsub_c; rcases hne_S with ⟨x, hx⟩; exact absurd (hsub_c hx) (Finset.notMem_empty x)
      | some C =>
        refine ⟨C, List.mem_filterMap.mpr ⟨c, Finset.mem_toList.mpr (Finset.mem_univ c), hopt⟩, ?_⟩
        rw [((buildBoxDyadicTree_spec l a b J hJ_side d (k + 1) (by omega) _).2 C hopt).2]
        exact hsub_c
    have hc_root : muk k ≤ c_box (foldTrees childList hne) := by
      dsimp only [c_box]; rw [hT_leaves]
      let mFin : Fin 3 → Fin (2 ^ k) := fun i => ⟨m i, hm i⟩
      have h1 : muk k = if boxDyBox l a b k m = boxDyBox l a b k (fun i => (mFin i).val) then muk k else 0 := by simp [mFin]
      rw [h1]
      refine le_trans (Finset.single_le_sum (f := fun m' : Fin 3 → Fin (2 ^ k) =>
        if boxDyBox l a b k m = boxDyBox l a b k (fun i => (m' i).val) then muk k else 0)
        (fun m' _ => by split_ifs; exact (hmuk_pos k).le; exact le_rfl) (Finset.mem_univ mFin)) ?_
      exact Finset.single_le_sum
        (f := fun j => ∑ m' : Fin 3 → Fin (2 ^ j),
          if boxDyBox l a b k m = boxDyBox l a b j (fun i => (m' i).val) then muk j else 0)
        (fun j _ => Finset.sum_nonneg fun m' _ => by split_ifs; exact (hmuk_pos j).le; exact le_rfl)
        (Finset.mem_range.mpr hkJ)
    have hfold_aux : ∀ (acc : MergeTree (ferroX l)) (rest : List (MergeTree (ferroX l))),
        acc.Valid → (∀ C ∈ rest, C.Valid) →
        (acc :: rest).Pairwise (fun T₁ T₂ => Disjoint T₁.leaves T₂.leaves) →
        (∀ S : MergeTree (ferroX l),
          (∃ A' B', S = MergeTree.node A' B' ∧ A'.leaves ∪ B'.leaves ⊆ (foldTreesAux acc rest).leaves ∧
            ¬ (S.leaves ⊆ acc.leaves ∨ ∃ C ∈ rest, S.leaves ⊆ C.leaves)) → w_u S = muk k) →
        (∀ i : ChainIdx (foldTreesAux acc rest),
          ∃ (i0 : ChainIdx acc) (f : ∀ C ∈ rest, ChainIdx C),
            treeEnergy w_u (foldTreesAux acc rest) i =
              treeEnergy w_u acc i0 + (rest.attach.map fun p => treeEnergy w_u p.1 (f p.1 p.2)).sum +
              muk k * ((chainD (foldTreesAux acc rest) i : ℝ) -
                ((chainD acc i0 : ℝ) + (rest.attach.map fun p => (chainD p.1 (f p.1 p.2) : ℝ)).sum)) ∧
            subtreeDefectSum c_box acc i0 + (rest.attach.map fun p => subtreeDefectSum c_box p.1 (f p.1 p.2)).sum +
              (if rest = [] then 0 else c_box (foldTreesAux acc rest) * (chainD (foldTreesAux acc rest) i : ℝ)) ≤
              subtreeDefectSum c_box (foldTreesAux acc rest) i) ∧
        treeGeomProd w_t (foldTreesAux acc rest) =
          treeGeomProd w_t acc * (rest.map (treeGeomProd w_t)).prod * (1 / (1 - Real.exp (-(t * muk k)))) ^ rest.length := by
      intro acc rest; induction rest generalizing acc with
      | nil =>
        intro _ _ _ _
        exact ⟨fun i => ⟨i, fun _ h => False.elim (by cases h), by simp [foldTreesAux], by simp [foldTreesAux]⟩, by simp [foldTreesAux]⟩
      | cons U rest ihr =>
        intro hacc hrest hpw hlev
        rw [List.pairwise_cons] at hpw
        have hpw_U : ∀ C ∈ rest, Disjoint U.leaves C.leaves := (List.pairwise_cons.mp hpw.2).1
        have hdisj_aU : Disjoint acc.leaves U.leaves := hpw.1 U (by simp)
        have hsub_aU : (MergeTree.node acc U).leaves ⊆ (foldTreesAux (MergeTree.node acc U) rest).leaves := by
          have hg : ∀ (A : MergeTree (ferroX l)) (L : List (MergeTree (ferroX l))), A.leaves ⊆ (foldTreesAux A L).leaves := by
            intro A L; induction L generalizing A with
            | nil => exact Finset.Subset.refl _
            | cons h tl ihl => exact Finset.subset_union_left.trans (ihl (MergeTree.node A h))
          exact hg _ rest
        have leaves_ne : ∀ T' : MergeTree (ferroX l), T'.leaves.Nonempty := fun T' => by
          induction T' with
          | leaf x => exact ⟨x, by simp [MergeTree.leaves]⟩
          | node L _ ihL _ => exact ihL.mono Finset.subset_union_left
        have hw_aU : w_u (MergeTree.node acc U) = muk k := hlev _ ⟨acc, U, rfl, hsub_aU, by
          rintro (h1 | ⟨C, hC, h2⟩)
          · rcases leaves_ne U with ⟨x, hx⟩; exact Finset.disjoint_left.mp hdisj_aU (h1 (Finset.mem_union_right _ hx)) hx
          · rcases List.mem_cons.mp hC with rfl | hCr
            · rcases leaves_ne acc with ⟨x, hx⟩; exact Finset.disjoint_left.mp hdisj_aU hx (h2 (Finset.mem_union_left _ hx))
            · rcases leaves_ne U with ⟨x, hx⟩; exact Finset.disjoint_left.mp (hpw_U C hCr) hx (h2 (Finset.mem_union_right _ hx))⟩
        have hpw_new : (MergeTree.node acc U :: rest).Pairwise (fun T₁ T₂ => Disjoint T₁.leaves T₂.leaves) :=
          List.pairwise_cons.mpr ⟨fun C hC => Finset.disjoint_union_left.mpr ⟨hpw.1 C (by simp [hC]), hpw_U C hC⟩, (List.pairwise_cons.mp hpw.2).2⟩
        have hlev_new : ∀ S : MergeTree (ferroX l),
            (∃ A' B', S = MergeTree.node A' B' ∧ A'.leaves ∪ B'.leaves ⊆ (foldTreesAux (MergeTree.node acc U) rest).leaves ∧
              ¬ (S.leaves ⊆ (MergeTree.node acc U).leaves ∨ ∃ C ∈ rest, S.leaves ⊆ C.leaves)) → w_u S = muk k := by
          rintro S ⟨A', B', rfl, hs, hn⟩
          exact hlev _ ⟨A', B', rfl, hs, by
            rintro (h1 | ⟨C, hC, h2⟩)
            · exact hn (Or.inl (h1.trans Finset.subset_union_left))
            · rcases List.mem_cons.mp hC with rfl | hCr
              · exact hn (Or.inl (h2.trans Finset.subset_union_right))
              · exact hn (Or.inr ⟨C, hCr, h2⟩)⟩
        obtain ⟨hih_i, hih_g⟩ := ihr (MergeTree.node acc U) ⟨hacc, hrest U (by simp), hdisj_aU⟩
          (fun C hC => hrest C (by simp [hC])) hpw_new hlev_new
        constructor
        · intro i
          by_cases hrn : rest = []
          · subst hrn; rcases i with ⟨_, lbl⟩; cases lbl with
            | node iAL iUL d =>
              refine ⟨⟨_, iAL⟩, fun C hC => (List.mem_singleton.mp hC) ▸ ⟨_, iUL⟩, ?_, ?_⟩
              · simp [treeEnergy, treeEnergyLabel, chainD, chainDLabel, hw_aU]
              · rw [ite_eq_right (List.cons_ne_nil U [])]; simp [foldTreesAux, subtreeDefectSum, subtreeDefectSumLabel, chainD, chainDLabel]; linarith
          · obtain ⟨⟨_, lbl⟩, f, hEi, hDi⟩ := hih_i i; cases lbl with
            | node iAL iUL d =>
              have hneU : ∀ C ∈ rest, C ≠ U := fun C hC h => by
                subst h; rcases leaves_ne C with ⟨x, hx⟩; exact Finset.disjoint_left.mp (hpw_U C hC) hx hx
              let iU : ChainIdx U := ⟨_, iUL⟩
              let fU : ∀ p : {x // x ∈ U :: rest}, ChainIdx p.1 := fun p =>
                if h : p.1 = U then h.symm ▸ iU else f p.1 ((List.mem_cons.mp p.2).resolve_left h)
              refine ⟨⟨_, iAL⟩, fun C hC => fU ⟨C, hC⟩, ?_, ?_⟩
              · simp only [List.attach_cons, List.map_cons, List.sum_cons, List.map_map]
                have hfU_U : fU ⟨U, List.mem_cons_self⟩ = iU := by simp [fU]
                have he1 : (List.map ((fun p : {x // x ∈ U :: rest} => (chainD p.1 (fU p) : ℝ)) ∘ fun x => ⟨x.1, List.mem_cons_of_mem U x.2⟩) rest.attach).sum =
                    (rest.attach.map fun p => (chainD p.1 (f p.1 p.2) : ℝ)).sum :=
                  congr_arg List.sum (List.map_congr_left fun ⟨C, hC⟩ _ => by simp [fU, hneU C hC])
                have he2 : (List.map ((fun p : {x // x ∈ U :: rest} => treeEnergy w_u p.1 (fU p)) ∘ fun x => ⟨x.1, List.mem_cons_of_mem U x.2⟩) rest.attach).sum =
                    (rest.attach.map fun p => treeEnergy w_u p.1 (f p.1 p.2)).sum :=
                  congr_arg List.sum (List.map_congr_left fun ⟨C, hC⟩ _ => by simp [fU, hneU C hC])
                rw [hfU_U, he1, he2]
                have hE_node : treeEnergy w_u (MergeTree.node acc U) ⟨_, .node iAL iUL d⟩ =
                    treeEnergyLabel w_u iAL + treeEnergyLabel w_u iUL + muk k * (d.val : ℝ) := by
                  simp [treeEnergy, treeEnergyLabel, hw_aU]
                have hD_node : (chainD (MergeTree.node acc U) ⟨_, .node iAL iUL d⟩ : ℝ) =
                    (chainDLabel iAL : ℝ) + (chainDLabel iUL : ℝ) + (d.val : ℝ) := by
                  simp [chainD, chainDLabel]
                have hch_eq : (chainD (foldTreesAux acc (U :: rest)) i : ℝ) =
                    (chainD (foldTreesAux (MergeTree.node acc U) rest) i : ℝ) := rfl
                have hE_eq : treeEnergy w_u (foldTreesAux acc (U :: rest)) i =
                    treeEnergy w_u (foldTreesAux (MergeTree.node acc U) rest) i := rfl
                rw [hE_eq, hEi, hE_node, hD_node, ← hch_eq]
                simp only [treeEnergy, treeEnergyLabel, chainD, chainDLabel, iU]; ring
              · simp only [List.attach_cons, List.map_cons, List.sum_cons, List.map_map]
                have hfU_U : fU ⟨U, List.mem_cons_self⟩ = iU := by simp [fU]
                have he3 : (List.map ((fun p : {x // x ∈ U :: rest} => subtreeDefectSum c_box p.1 (fU p)) ∘ fun x => ⟨x.1, List.mem_cons_of_mem U x.2⟩) rest.attach).sum =
                    (rest.attach.map fun p => subtreeDefectSum c_box p.1 (f p.1 p.2)).sum :=
                  congr_arg List.sum (List.map_congr_left fun ⟨C, hC⟩ _ => by simp [fU, hneU C hC])
                rw [hfU_U, he3, ite_eq_right (List.cons_ne_nil U rest)]
                have hDi' : subtreeDefectSum c_box (MergeTree.node acc U) ⟨_, .node iAL iUL d⟩ +
                    (rest.attach.map fun p => subtreeDefectSum c_box p.1 (f p.1 p.2)).sum +
                    c_box (foldTreesAux acc (U :: rest)) * (chainD (foldTreesAux acc (U :: rest)) i : ℝ) ≤
                    subtreeDefectSum c_box (foldTreesAux acc (U :: rest)) i := by
                  have htmp := hDi
                  by_cases hrest0 : rest = []
                  · exact absurd hrest0 hrn
                  · rw [ite_eq_right hrest0] at htmp
                    simpa [foldTreesAux] using htmp
                have hD_sub : subtreeDefectSum c_box (MergeTree.node acc U) ⟨_, .node iAL iUL d⟩ =
                    subtreeDefectSumLabel c_box iAL + subtreeDefectSumLabel c_box iUL +
                      c_box (MergeTree.node acc U) * (chainDLabel (.node iAL iUL d) : ℝ) := by
                  simp [subtreeDefectSum, subtreeDefectSumLabel]; ring
                have hnn : 0 ≤ c_box (MergeTree.node acc U) * (chainDLabel (.node iAL iUL d) : ℝ) :=
                  mul_nonneg (hc_box_nn _) (Nat.cast_nonneg _)
                simp only [subtreeDefectSum, subtreeDefectSumLabel, iU] at hDi' hD_sub ⊢
                linarith [hDi', hD_sub, hnn]
        · change treeGeomProd w_t (foldTreesAux (MergeTree.node acc U) rest) = _
          rw [hih_g, treeGeomProd]; simp only [w_t, hw_aU, List.map_cons, List.prod_cons, List.length_cons, pow_succ]; ring
    have hwrap : ∀ (cl : List (MergeTree (ferroX l))) (hcl : cl ≠ []),
        (∀ C ∈ cl, C.Valid) →
        cl.Pairwise (fun T₁ T₂ => Disjoint T₁.leaves T₂.leaves) →
        (∀ C ∈ cl, (∀ i : ChainIdx C, treeEnergy w_u C i ≤ subtreeDefectSum c_box C i) ∧
          treeGeomProd w_t C ≤ ∏ j ∈ Finset.Ico (k + 1) J, (1 / (1 - Real.exp (-(t * muk j)))) ^ (7 * 8 ^ (j - (k + 1)))) →
        (∀ S, (∃ A' B', S = MergeTree.node A' B' ∧
          A'.leaves ∪ B'.leaves ⊆ (foldTrees cl hcl).leaves ∧
          ¬ ∃ C ∈ cl, S.leaves ⊆ C.leaves) → w_u S = muk k) →
        cl.length ≤ 8 →
        muk k ≤ c_box (foldTrees cl hcl) →
        (∀ i : ChainIdx (foldTrees cl hcl), treeEnergy w_u (foldTrees cl hcl) i ≤ subtreeDefectSum c_box (foldTrees cl hcl) i) ∧
        treeGeomProd w_t (foldTrees cl hcl) ≤ ∏ j ∈ Finset.Ico k J, (1 / (1 - Real.exp (-(t * muk j)))) ^ (7 * 8 ^ (j - k)) := by
      intro cl hcl hv_all hpw_all hih_all hlev_all hlen_le8 hc_r
      match cl, hcl with
      | [], hcl => exact absurd rfl hcl
      | acc :: rest, _ =>
        obtain ⟨hfi, hfg⟩ := hfold_aux acc rest (hv_all acc (by simp)) (fun C hC => hv_all C (by simp [hC])) hpw_all
          (by rintro S ⟨A', B', rfl, hs, hn⟩; exact hlev_all _ ⟨A', B', rfl, hs, by
            rintro ⟨C, hC, h2⟩; rcases List.mem_cons.mp hC with rfl | hCr
            · exact hn (Or.inl h2)
            · exact hn (Or.inr ⟨C, hCr, h2⟩)⟩)
        constructor
        · intro i; obtain ⟨i0, f, hE, hD⟩ := hfi i
          by_cases hrn : rest = []
          · subst hrn; exact (hih_all acc (by simp)).1 i
          · rw [ite_eq_right hrn] at hD
            have hsum_le : (rest.attach.map fun p => treeEnergy w_u p.1 (f p.1 p.2)).sum ≤
                (rest.attach.map fun p => subtreeDefectSum c_box p.1 (f p.1 p.2)).sum := by
              have hg : ∀ L : List {x // x ∈ rest}, (L.map fun p => treeEnergy w_u p.1 (f p.1 p.2)).sum ≤
                  (L.map fun p => subtreeDefectSum c_box p.1 (f p.1 p.2)).sum := by
                intro L; induction L with | nil => simp | cons h tl ihl =>
                  simp only [List.map_cons, List.sum_cons]
                  exact add_le_add ((hih_all h.1 (by simp [h.2])).1 _) ihl
              exact hg rest.attach
            have hacc_le := (hih_all acc (by simp)).1 i0
            have hD_nn : 0 ≤ (chainD acc i0 : ℝ) + (rest.attach.map fun p => (chainD p.1 (f p.1 p.2) : ℝ)).sum := add_nonneg (Nat.cast_nonneg _) (List.sum_nonneg fun x hx => by
                rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact Nat.cast_nonneg _)
            have htl : muk k * (chainD (foldTreesAux acc rest) i : ℝ) ≤
                c_box (foldTreesAux acc rest) * (chainD (foldTreesAux acc rest) i : ℝ) :=
              mul_le_mul_of_nonneg_right hc_r (Nat.cast_nonneg _)
            change treeEnergy w_u (foldTreesAux acc rest) i ≤ subtreeDefectSum c_box (foldTreesAux acc rest) i
            nlinarith [hE, hD, hsum_le, hD_nn, hacc_le, htl, hmuk_pos k]
        · have hgeom_eq : treeGeomProd w_t (foldTrees (acc :: rest) (List.cons_ne_nil _ _)) =
              ((acc :: rest).map (treeGeomProd w_t)).prod * (1 / (1 - Real.exp (-(t * muk k)))) ^ rest.length := by
            simp only [foldTrees, List.map_cons, List.prod_cons]; rw [hfg]
          rw [hgeom_eq]
          have hge1 : ∀ j, 1 ≤ 1 / (1 - Real.exp (-(t * muk j))) := fun j => by
            have hlt1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos ht_pos (hmuk_pos j)))
            have hpos := Real.exp_pos (-(t * muk j))
            rw [le_div_iff₀ (by linarith)]; linarith
          set P_child : ℝ := ∏ j ∈ Finset.Ico (k + 1) J, (1 / (1 - Real.exp (-(t * muk j)))) ^ (7 * 8 ^ (j - (k + 1)))
          have hP_ge1 : 1 ≤ P_child := Finset.prod_induction _ (fun x => 1 ≤ x)
            (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl (fun j _ => one_le_pow₀ (hge1 j))
          have hprod_le : ((acc :: rest).map (treeGeomProd w_t)).prod ≤ P_child ^ 8 := by
            have hgen : ∀ L : List (MergeTree (ferroX l)), (∀ C ∈ L, treeGeomProd w_t C ≤ P_child) →
                (L.map (treeGeomProd w_t)).prod ≤ P_child ^ L.length := by
              intro L hL; induction L with | nil => simp | cons h tl ihl =>
                simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
                exact mul_le_mul (hL h (by simp)) (ihl fun C hC => hL C (by simp [hC]))
                  (List.prod_nonneg fun x hx => by rcases List.mem_map.mp hx with ⟨C, _, rfl⟩; exact (treeGeomProd_pos w_t hw_t_pos C).le)
                  (by linarith)
            exact (hgen (acc :: rest) fun C hC => (hih_all C hC).2).trans (pow_le_pow_right₀ hP_ge1 hlen_le8)
          have hpow7 : (1 / (1 - Real.exp (-(t * muk k)))) ^ rest.length ≤ (1 / (1 - Real.exp (-(t * muk k)))) ^ 7 :=
            pow_le_pow_right₀ (hge1 k) (by simp at hlen_le8; omega)
          have hsplit_ico : ∏ j ∈ Finset.Ico k J, (1 / (1 - Real.exp (-(t * muk j)))) ^ (7 * 8 ^ (j - k)) =
              P_child ^ 8 * (1 / (1 - Real.exp (-(t * muk k)))) ^ 7 := by
            rw [show Finset.Ico k J = insert k (Finset.Ico (k + 1) J) by ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
                Finset.prod_insert (by simp), Nat.sub_self, pow_zero, mul_one, mul_comm]
            congr 1; dsimp only [P_child]; rw [← Finset.prod_pow]
            refine Finset.prod_congr rfl fun j hj => by
              rw [Finset.mem_Ico] at hj; rw [← pow_mul]; congr 1
              rw [show j - k = (j - (k + 1)) + 1 by omega, pow_succ]; ring
          rw [hsplit_ico]
          exact mul_le_mul hprod_le hpow7 (pow_nonneg (by linarith [hge1 k]) _) (by linarith [pow_nonneg (by linarith : (0 : ℝ) ≤ P_child) 8])
    exact hwrap childList hne (fun C hC => by rcases hchild_spec C hC with ⟨_, _, hv, _⟩; exact hv)
      hchild_pw hchild_ih (by rintro S ⟨A', B', rfl, hs, hn⟩; dsimp only [w_u]; rw [hlevel_merge _ ⟨A', B', rfl, hs, hn⟩])
      ((List.length_filterMap_le _ _).trans_eq ((Finset.length_toList _).trans (by simp))) hc_root

/-- Main open-box uniform thermal trace upper bounds (both full trace `Z_B(t)` and highest-weight trace `F_B(0, t)`):
for any box `B = boxSet l a b` with `b i ≤ l + 3`, `b i - a i ≤ M`, `2 ≤ M`, and `1 ≤ t`,
`Z_B(t) ≤ (B.card + 1) * exp (ferroC * M^3 * t^(-3/2))` AND
`subTrace (graphHB B E_B) _ (hwAllSub B) _ t ≤ exp (ferroC * M^3 * t^(-3/2))`! -/
private theorem boxZ_and_boxF_le_uniform_bound {l : ℕ} {a b : Fin 3 → ℕ} (hb : ∀ i, b i ≤ l + 3)
    {M : ℕ} (hM2 : 2 ≤ M) (hside : ∀ i, b i - a i ≤ M) (hBne : (boxSet l a b).Nonempty)
    (E_B : Finset (boxSet l a b × boxSet l a b))
    (hE_eq : E_B = (boxEdges l a b).attach.image fun ⟨e, he⟩ =>
      (⟨e.1, (boxEdges_subset_endpoints hb he).1⟩, ⟨ferroTip e, (boxEdges_subset_endpoints hb he).2⟩))
    {t : ℝ} (ht : 1 ≤ t) :
    (∑ i : boxSet l a b → Bool, Real.exp (-t * (graphHB_isHermitian (boxSet l a b) E_B).eigenvalues i) ≤
      ((boxSet l a b).card + 1 : ℝ) * Real.exp (ferroC * (M : ℝ) ^ 3 * t ^ (-(3 : ℝ) / 2))) ∧
    (subTrace (graphHB (boxSet l a b) E_B) (graphHB_isHermitian (boxSet l a b) E_B)
      (hwAllSub (boxSet l a b)) (fun _ => graphHB_preserves_hwAllSub (boxSet l a b) E_B) t ≤
      Real.exp (ferroC * (M : ℝ) ^ 3 * t ^ (-(3 : ℝ) / 2))) := by
  have ht_pos : 0 < t := by linarith
  let B := boxSet l a b
  set J : ℕ := Nat.clog 2 M
  have hM_le : M ≤ 2 ^ J := Nat.le_pow_clog (by norm_num) M
  have hM_gt : 2 ^ (J - 1) < M := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < M)
  have hJ_ge1 : 1 ≤ J := by
    by_contra h0; have : J = 0 := by omega
    rw [this, pow_zero] at hM_le; omega
  have hpow_lt : ∀ k < J, 2 ^ k < M := fun k hk =>
    lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) hM_gt
  have hJ_side : ∀ i, b i - a i ≤ 2 ^ J := fun i => (hside i).trans hM_le
  -- Build root tree `T0` covering `B`
  have hT0_opt : ∃ T0, buildBoxDyadicTree l a b J hJ_side J 0 (by omega) (fun _ => 0) = some T0 := by
    cases hopt : buildBoxDyadicTree l a b J hJ_side J 0 (by omega) (fun _ => 0) with
    | none =>
      exfalso
      have hemp := (buildBoxDyadicTree_spec l a b J hJ_side J 0 (by omega) (fun _ => 0)).1 hopt
      rw [boxDyBox_zero] at hemp; exact Finset.not_nonempty_iff_eq_empty.mpr hemp hBne
    | some T0 => exact ⟨T0, rfl⟩
  rcases hT0_opt with ⟨T0, hT0_eq⟩
  obtain ⟨hT0_valid, hT0_leaves⟩ := (buildBoxDyadicTree_spec l a b J hJ_side J 0 (by omega) (fun _ => 0)).2 T0 hT0_eq
  rw [boxDyBox_zero] at hT0_leaves
  -- Dyadic scale parameters
  let lk : ℕ → ℝ := fun k => (M : ℝ) / ((2 : ℝ) ^ k)
  let uk : ℕ → ℝ := fun k => lk k / Real.sqrt t
  let ak : ℕ → ℝ := fun k => (1 / 4 : ℝ) * min (uk k) ((uk k)⁻¹)
  let muk : ℕ → ℝ := fun k => ak k / (96 * (lk k) ^ 2)
  have hlk_pos : ∀ k, 0 < lk k := fun k => div_pos (Nat.cast_pos.mpr (by omega)) (by positivity)
  have huk_pos : ∀ k, 0 < uk k := fun k => div_pos (hlk_pos k) (Real.sqrt_pos.mpr ht_pos)
  have huk_step : ∀ k, uk (k + 1) = uk k / 2 := fun k => by dsimp only [uk, lk]; rw [pow_succ]; ring
  have hak_pos : ∀ k, 0 < ak k := fun k => mul_pos (by norm_num) (lt_min (huk_pos k) (inv_pos.mpr (huk_pos k)))
  have hmuk_pos : ∀ k, 0 < muk k := fun k => div_pos (hak_pos k) (by positivity)
  have hsum_ak : ∑ k ∈ Finset.range J, ak k ≤ 1 := by
    have hmin := open_dyadic_min_sum_le (J := J) huk_pos huk_step
    have hsplit : ∑ k ∈ Finset.range J, min (uk k) ((uk k)⁻¹) ≤
        (∑ k ∈ (Finset.range J).filter (fun k => uk k ≤ 1), uk k) +
        (∑ k ∈ (Finset.range J).filter (fun k => 1 < uk k), (uk k)⁻¹) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range J) (fun k => uk k ≤ 1)]
      refine add_le_add (Finset.sum_le_sum fun _ _ => min_le_left _ _) ?_
      rw [show (Finset.range J).filter (fun k => ¬ uk k ≤ 1) = (Finset.range J).filter (fun k => 1 < uk k) by
        ext k; simp [not_le]]
      exact Finset.sum_le_sum fun _ _ => min_le_right _ _
    have : ∑ k ∈ Finset.range J, ak k = (1 / 4 : ℝ) * ∑ k ∈ Finset.range J, min (uk k) ((uk k)⁻¹) := by
      dsimp only [ak]; rw [← Finset.mul_sum]
    linarith [hmin.1, hmin.2, hsplit, this]
  let w_u : MergeTree (ferroX l) → ℝ := fun S => muk (boxDyLevel l a b J S)
  let w_t : MergeTree (ferroX l) → ℝ := fun S => t * w_u S
  let c_box : MergeTree (ferroX l) → ℝ := fun S =>
    ∑ k ∈ Finset.range J, ∑ m : Fin 3 → Fin (2 ^ k),
      if S.leaves = boxDyBox l a b k (fun i => (m i).val) then muk k else 0
  have hw_u_pos : ∀ S, 0 < w_u S := fun S => hmuk_pos _
  have hw_t_pos : ∀ S, 0 < w_t S := fun S => mul_pos ht_pos (hw_u_pos S)
  have hc_box_nn : ∀ S, 0 ≤ c_box S := fun S =>
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun m _ => by
      split_ifs; exact (hmuk_pos k).le; exact le_rfl
  obtain ⟨hT0_energy, hT0_geom⟩ :=
    open_box_tree_energy_geom hJ_side muk hmuk_pos ht_pos J 0 (by omega) (fun _ => 0) (fun _ => by simp) T0 hT0_eq
  -- Transport `treeOrthonormalBasis T0 hT0_valid` to `B → Bool`
  let φB : (B → Bool) ≃ (T0.leaves → Bool) :=
    { toFun := fun η x => η ⟨x.1, by change x.1 ∈ boxSet l a b; rw [← hT0_leaves]; exact x.2⟩
      invFun := fun η x => η ⟨x.1, by rw [hT0_leaves]; exact x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e_lin : EuclideanSpace ℝ (T0.leaves → Bool) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (B → Bool) :=
    { toFun := fun v => WithLp.toLp 2 (fun η => v.ofLp (φB η))
      invFun := fun v => WithLp.toLp 2 (fun η => v.ofLp (φB.symm η))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      norm_map' := fun v => by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
        exact Fintype.sum_equiv φB _ _ fun _ => rfl }
  let b_full : OrthonormalBasis (BasisIdx T0) ℝ (EuclideanSpace ℝ (B → Bool)) :=
    (treeOrthonormalBasis T0 hT0_valid).map e_lin
  -- Prove `weightedCasimirOp c_box T0 ≤ graphHB B E_B` via `box_casimir_le`
  have hcas_le_ham : ∀ v : EuclideanSpace ℝ (B → Bool),
      ∑ idx : BasisIdx T0, treeEnergy w_u T0 idx.1 * (inner ℝ (b_full idx) v) ^ 2 ≤
        dotProduct v.ofLp ((graphHB B E_B).mulVec v.ofLp) := by
    intro v; set v' := e_lin.symm v
    have hin : ∀ idx, inner ℝ (b_full idx) v = inner ℝ (treeOrthonormalBasis T0 hT0_valid idx) v' := fun idx => by
      dsimp only [b_full, v', OrthonormalBasis.map_apply]
      rw [← e_lin.inner_map_map (treeOrthonormalBasis T0 hT0_valid idx) (e_lin.symm v), LinearIsometryEquiv.apply_symm_apply]
    simp_rw [hin]
    refine ((Finset.sum_le_sum fun idx _ => mul_le_mul_of_nonneg_right (hT0_energy idx.1) (sq_nonneg _)).trans
      (subtreeDefectSum_le_weightedCasimirQuad c_box hc_box_nn T0 hT0_valid v')).trans ?_
    -- Extend `v` to `w : (ferroX l → Bool) → ℝ` so we can apply `box_casimir_le` directly!
    let w : (ferroX l → Bool) → ℝ := fun η => v.ofLp (fun x => η x.1)
    have hpos_pow : (0 : ℝ) < (2 : ℝ) ^ (ferroV l - B.card) := by positivity
    have hq_edge : ∀ (x y : ferroX l) (hx : x ∈ B) (hy : y ∈ B),
        dotProduct w ((edgeH x y).mulVec w) =
        (2 : ℝ) ^ (ferroV l - B.card) * dotProduct v.ofLp ((edgeHB B ⟨x, hx⟩ ⟨y, hy⟩).mulVec v.ofLp) := by
      intro x y hx hy
      rw [edgeH_quad_eq, edgeHB_quad_eq]
      let hsp : (ferroX l → Bool) ≃ ((B → Bool) × ({z : ferroX l // z ∉ B} → Bool)) :=
        { toFun := fun η => (fun z => η z.1, fun z => η z.1)
          invFun := fun p z => if hz : z ∈ B then p.1 ⟨z, hz⟩ else p.2 ⟨z, hz⟩
          left_inv := fun η => by ext z; by_cases hz : z ∈ B <;> simp [hz]
          right_inv := fun ⟨p1, p2⟩ => by ext ⟨z, hz⟩ <;> simp [hz] }
      rw [Fintype.sum_equiv hsp _ (fun q => (v.ofLp q.1 - v.ofLp (q.1 ∘ Equiv.swap ⟨x, hx⟩ ⟨y, hy⟩)) ^ 2) fun η => by
        have h1 : w η = v.ofLp (hsp η).1 := by simp [w, hsp]
        have h2 : w (η ∘ Equiv.swap x y) = v.ofLp ((hsp η).1 ∘ Equiv.swap ⟨x, hx⟩ ⟨y, hy⟩) := by
          dsimp only [w, hsp]; apply congr_arg v.ofLp; ext ⟨z, hz⟩
          simp only [Function.comp, Equiv.swap_apply_def]
          by_cases h1' : z = x
          · subst h1'; simp
          · by_cases h2' : z = y
            · subst h2'; simp [h1']
            · have h1'' : (⟨z, hz⟩ : B) ≠ ⟨x, hx⟩ := fun h => h1' (congr_arg Subtype.val h)
              have h2'' : (⟨z, hz⟩ : B) ≠ ⟨y, hy⟩ := fun h => h2' (congr_arg Subtype.val h)
              simp [h1', h2', h1'', h2'']
        rw [h1, h2]]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hcard_c : Fintype.card ({z : ferroX l // z ∉ B} → Bool) = 2 ^ (ferroV l - B.card) := by
        rw [Fintype.card_fun, Fintype.card_bool]
        have : Fintype.card {z : ferroX l // z ∉ B} = (Finset.univ \ B).card := by
          rw [Fintype.card_subtype]; congr 1; ext z; simp
        rw [this, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ B), Finset.card_univ, card_ferroX]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_c]; push_cast; ring
    have hsub_cas : ∀ (S : Finset (ferroX l)) (hS : S ⊆ T0.leaves),
        (2 : ℝ) ^ (ferroV l - B.card) * dotProduct v'.ofLp (casimirSub hS v'.ofLp) =
        (1 / 2 : ℝ) * ∑ x ∈ S, ∑ y ∈ S, dotProduct w ((edgeH x y).mulVec w) := by
      intro S hS
      have hquad : ∀ x y : S,
          (2 : ℝ) ^ (ferroV l - B.card) *
            ∑ η : T0.leaves → Bool, v'.ofLp η * (v'.ofLp η - v'.ofLp (η ∘ Equiv.swap ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩)) =
          2 * dotProduct w ((edgeH x.1 y.1).mulVec w) := by
        intro x y
        rw [edgeH_quad_eq]
        have hsum_v : ∑ η : T0.leaves → Bool,
            v'.ofLp η * (v'.ofLp η - v'.ofLp (η ∘ Equiv.swap ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩)) =
            (1 / 2 : ℝ) * ∑ η : T0.leaves → Bool,
              (v'.ofLp η - v'.ofLp (η ∘ Equiv.swap ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩)) ^ 2 := by
          have hsq : ∑ η : T0.leaves → Bool, v'.ofLp (η ∘ Equiv.swap ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩) ^ 2 =
              ∑ η : T0.leaves → Bool, v'.ofLp η ^ 2 := by
            let ψ : (T0.leaves → Bool) ≃ (T0.leaves → Bool) :=
              { toFun := fun η => η ∘ Equiv.swap ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩
                invFun := fun η => η ∘ Equiv.swap ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩
                left_inv := fun η => by ext z; simp
                right_inv := fun η => by ext z; simp }
            exact Fintype.sum_equiv ψ _ _ fun _ => rfl
          have hexp : ∑ η : T0.leaves → Bool, (v'.ofLp η - v'.ofLp (η ∘ Equiv.swap ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩)) ^ 2 =
              2 * ∑ η : T0.leaves → Bool, v'.ofLp η * (v'.ofLp η - v'.ofLp (η ∘ Equiv.swap ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩)) := by
            have hA : ∀ η : T0.leaves → Bool, (v'.ofLp η - v'.ofLp (η ∘ Equiv.swap ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩)) ^ 2 =
                v'.ofLp η ^ 2 + v'.ofLp (η ∘ Equiv.swap ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩) ^ 2 -
                2 * (v'.ofLp η * v'.ofLp (η ∘ Equiv.swap ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩)) := fun _ => by ring
            have hB' : ∀ η : T0.leaves → Bool, v'.ofLp η * (v'.ofLp η - v'.ofLp (η ∘ Equiv.swap ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩)) =
                v'.ofLp η ^ 2 - v'.ofLp η * v'.ofLp (η ∘ Equiv.swap ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩) := fun _ => by ring
            simp_rw [hA, hB', Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsq]; ring
          linarith
        have hlift : ∑ θ : ferroX l → Bool, (w θ - w (θ ∘ Equiv.swap x.1 y.1)) ^ 2 =
            (2 : ℝ) ^ (ferroV l - B.card) * ∑ η : T0.leaves → Bool,
              (v'.ofLp η - v'.ofLp (η ∘ Equiv.swap ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩)) ^ 2 := by
          let hsp : (ferroX l → Bool) ≃ ((T0.leaves → Bool) × ({z : ferroX l // z ∉ B} → Bool)) :=
            { toFun := fun θ => (fun z => θ z.1, fun z => θ z.1)
              invFun := fun p z => if hz : z ∈ B then p.1 ⟨z, by rw [hT0_leaves]; exact hz⟩ else p.2 ⟨z, hz⟩
              left_inv := fun θ => by ext z; by_cases hz : z ∈ B <;> simp [hz]
              right_inv := fun ⟨p1, p2⟩ => by
                refine Prod.ext (funext fun ⟨z, hz⟩ => ?_) (funext fun ⟨z, hz⟩ => ?_)
                · dsimp only; rw [dite_eq_left (show z ∈ B by change z ∈ boxSet l a b; rw [← hT0_leaves]; exact hz)]
                · dsimp only; rw [dite_eq_right hz] }
          rw [Fintype.sum_equiv hsp _ (fun q => (v'.ofLp q.1 - v'.ofLp (q.1 ∘ Equiv.swap ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩)) ^ 2) fun θ => by
            have h1 : w θ = v'.ofLp (hsp θ).1 := rfl
            have h2 : w (θ ∘ Equiv.swap x.1 y.1) = v'.ofLp ((hsp θ).1 ∘ Equiv.swap ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩) := by
              change v.ofLp _ = v.ofLp _; apply congr_arg v.ofLp; funext ⟨z, hz⟩
              change θ (Equiv.swap x.1 y.1 z) = θ ((Equiv.swap (⟨x.1, hS x.2⟩ : T0.leaves) (⟨y.1, hS y.2⟩ : T0.leaves) ⟨z, by rw [hT0_leaves]; exact hz⟩).1)
              simp only [Equiv.swap_apply_def]
              by_cases h1' : z = x.1
              · subst h1'; simp
              · by_cases h2' : z = y.1
                · subst h2'
                  have hyx : (⟨y.1, hS y.2⟩ : T0.leaves) ≠ ⟨x.1, hS x.2⟩ := fun h => h1' (congr_arg (fun w : T0.leaves => w.1) h)
                  simp [h1', hyx]
                · have h1'' : (⟨z, by rw [hT0_leaves]; exact hz⟩ : T0.leaves) ≠ ⟨x.1, hS x.2⟩ := fun h => h1' (congr_arg (fun w : T0.leaves => w.1) h)
                  have h2'' : (⟨z, by rw [hT0_leaves]; exact hz⟩ : T0.leaves) ≠ ⟨y.1, hS y.2⟩ := fun h => h2' (congr_arg (fun w : T0.leaves => w.1) h)
                  simp [h1', h2', h1'', h2'']
            rw [h1, h2]]
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          have hcard_c : Fintype.card ({z : ferroX l // z ∉ B} → Bool) = 2 ^ (ferroV l - B.card) := by
            rw [Fintype.card_fun, Fintype.card_bool]
            have : Fintype.card {z : ferroX l // z ∉ B} = (Finset.univ \ B).card := by
              rw [Fintype.card_subtype]; congr 1; ext z; simp
            rw [this, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ B), Finset.card_univ, card_ferroX]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_c]; push_cast; ring
        rw [hsum_v, hlift]; ring
      have hlhs_rw : dotProduct v'.ofLp (casimirSub hS v'.ofLp) =
          (1 / 4 : ℝ) * ∑ x : S, ∑ y : S, ∑ η : T0.leaves → Bool,
            v'.ofLp η * (v'.ofLp η - v'.ofLp (η ∘ Equiv.swap ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩)) := by
        unfold dotProduct casimirSub
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        refine Finset.sum_congr rfl fun η _ => by ring
      rw [hlhs_rw, ← mul_assoc, mul_comm ((2 : ℝ) ^ (ferroV l - B.card)) (1 / 4 : ℝ), mul_assoc, Finset.mul_sum]
      calc (1 / 4 : ℝ) * ∑ x : S, (2 : ℝ) ^ (ferroV l - B.card) * ∑ y : S, ∑ η : T0.leaves → Bool,
              v'.ofLp η * (v'.ofLp η - v'.ofLp (η ∘ Equiv.swap ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩))
          = (1 / 4 : ℝ) * ∑ x : S, ∑ y : S, 2 * dotProduct w ((edgeH x.1 y.1).mulVec w) := by
            congr 1; refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => hquad x y
        _ = (1 / 2 : ℝ) * ∑ x ∈ S, ∑ y ∈ S, dotProduct w ((edgeH x y).mulVec w) := by
            have h1 : ∑ x : S, ∑ y : S, (2 : ℝ) * dotProduct w ((edgeH x.1 y.1).mulVec w) =
                2 * ∑ x ∈ S, ∑ y ∈ S, dotProduct w ((edgeH x y).mulVec w) := by
              simp only [← Finset.mul_sum]; congr 1
              rw [← Finset.sum_attach S]
              exact Finset.sum_congr rfl fun x _ => Finset.sum_coe_sort S (fun y => dotProduct w ((edgeH x.1 y).mulVec w))
            rw [h1]; ring
    have hwc_le : ∀ (T : MergeTree (ferroX l)) (_hT : T.Valid) (hsub : T.leaves ⊆ T0.leaves),
        (2 : ℝ) ^ (ferroV l - B.card) * dotProduct v'.ofLp (weightedCasimirOp c_box T hsub v'.ofLp) ≤
        ∑ k ∈ Finset.range J, ∑ m : Fin 3 → Fin (2 ^ k),
          if boxDyBox l a b k (fun i => (m i).val) ⊆ T.leaves ∧ (boxDyBox l a b k (fun i => (m i).val)).Nonempty then
            muk k * (4 / ((boxDyBox l a b k (fun i => (m i).val)).card : ℝ)) *
              ((1 / 2 : ℝ) * ∑ x ∈ boxDyBox l a b k (fun i => (m i).val), ∑ y ∈ boxDyBox l a b k (fun i => (m i).val),
                dotProduct w ((edgeH x y).mulVec w))
          else 0 := by
      intro T; induction T with
      | leaf x =>
        intro _ _
        simp only [weightedCasimirOp, dotProduct_zero, mul_zero]
        refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun m _ => ?_
        split_ifs
        · exact mul_nonneg (mul_nonneg (hmuk_pos k).le (by positivity))
            (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => edgeH_quad_nonneg _ _ _))
        · exact le_rfl
      | node L R ihL ihR =>
        intro ⟨hL, hR, hdisj⟩ hsub
        rw [weightedCasimirOp, dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul,
          mul_add, mul_add, mul_left_comm ((2 : ℝ) ^ (ferroV l - B.card)), hsub_cas _ hsub]
        simp only [MergeTree.leaves]
        have hihL := ihL hL (Finset.subset_union_left.trans hsub)
        have hihR := ihR hR (Finset.subset_union_right.trans hsub)
        have hterm_top : c_box (MergeTree.node L R) * (4 / ((L.leaves ∪ R.leaves).card : ℝ)) *
            ((1 / 2 : ℝ) * ∑ x ∈ L.leaves ∪ R.leaves, ∑ y ∈ L.leaves ∪ R.leaves, dotProduct w ((edgeH x y).mulVec w)) =
            ∑ k ∈ Finset.range J, ∑ m : Fin 3 → Fin (2 ^ k),
              if (L.leaves ∪ R.leaves) = boxDyBox l a b k (fun i => (m i).val) then
                muk k * (4 / ((boxDyBox l a b k (fun i => (m i).val)).card : ℝ)) *
                  ((1 / 2 : ℝ) * ∑ x ∈ boxDyBox l a b k (fun i => (m i).val), ∑ y ∈ boxDyBox l a b k (fun i => (m i).val),
                    dotProduct w ((edgeH x y).mulVec w))
              else 0 := by
          dsimp only [c_box, MergeTree.leaves]
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          by_cases heq : (L.leaves ∪ R.leaves) = boxDyBox l a b k (fun i => (m i).val)
          · simp only [heq, ↓reduceIte]
          · simp only [heq, ↓reduceIte, zero_mul]
        rw [hterm_top]
        refine (add_le_add (add_le_add le_rfl hihL) hihR).trans ?_
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun m _ => ?_
        set S := boxDyBox l a b k (fun i => (m i).val)
        set val := muk k * (4 / (S.card : ℝ)) *
          ((1 / 2 : ℝ) * ∑ x ∈ S, ∑ y ∈ S, dotProduct w ((edgeH x y).mulVec w))
        have hval_nn : 0 ≤ val :=
          mul_nonneg (mul_nonneg (hmuk_pos k).le (by positivity))
            (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => edgeH_quad_nonneg _ _ _))
        have hLne : L.leaves.Nonempty := by
          have : ∀ T : MergeTree (ferroX l), T.leaves.Nonempty := fun T => by
            induction T with | leaf x => exact ⟨x, by simp [MergeTree.leaves]⟩ | node A _ ihA _ => exact ihA.mono Finset.subset_union_left
          exact this L
        have hRne : R.leaves.Nonempty := by
          have : ∀ T : MergeTree (ferroX l), T.leaves.Nonempty := fun T => by
            induction T with | leaf x => exact ⟨x, by simp [MergeTree.leaves]⟩ | node A _ ihA _ => exact ihA.mono Finset.subset_union_left
          exact this R
        have hLR_ne : (L.leaves ∪ R.leaves).Nonempty := hLne.mono Finset.subset_union_left
        by_cases h1 : L.leaves ∪ R.leaves = S
        · have hnotL : ¬ (S ⊆ L.leaves) := by
            intro hBL; rcases hRne with ⟨x, hx⟩
            exact Finset.disjoint_left.mp hdisj (hBL (h1 ▸ Finset.mem_union_right _ hx)) hx
          have hnotR : ¬ (S ⊆ R.leaves) := by
            intro hBR; rcases hLne with ⟨x, hx⟩
            exact Finset.disjoint_left.mp hdisj hx (hBR (h1 ▸ Finset.mem_union_left _ hx))
          have hok : S ⊆ L.leaves ∪ R.leaves ∧ S.Nonempty := ⟨h1.symm.subset, h1 ▸ hLR_ne⟩
          simp [h1, hnotL, hnotR, hok]
        · by_cases h2 : S ⊆ L.leaves ∧ S.Nonempty
          · have hnotR : ¬ (S ⊆ R.leaves) := by
              intro hBR; rcases h2.2 with ⟨x, hx⟩
              exact Finset.disjoint_left.mp hdisj (h2.1 hx) (hBR hx)
            have hok : S ⊆ L.leaves ∪ R.leaves ∧ S.Nonempty := ⟨h2.1.trans Finset.subset_union_left, h2.2⟩
            simp [h1, h2, hnotR, hok]
          · by_cases h3 : S ⊆ R.leaves ∧ S.Nonempty
            · have hnotL : ¬ (S ⊆ L.leaves) := fun hBL => h2 ⟨hBL, h3.2⟩
              have hok : S ⊆ L.leaves ∪ R.leaves ∧ S.Nonempty := ⟨h3.1.trans Finset.subset_union_right, h3.2⟩
              simp [h1, hnotL, h3, hok]
            · simp only [h1, h2, h3, ↓reduceIte, add_zero]
              exact ite_nonneg hval_nn le_rfl
    have hE_sum : ∑ e ∈ boxEdges l a b, dotProduct w ((edgeH e.1 (ferroTip e)).mulVec w) =
        (2 : ℝ) ^ (ferroV l - B.card) * dotProduct v.ofLp ((graphHB B E_B).mulVec v.ofLp) := by
      have hE' : E_B = (boxEdges l a b).attach.image fun ⟨e, he⟩ =>
        (⟨e.1, (boxEdges_subset_endpoints hb he).1⟩, ⟨ferroTip e, (boxEdges_subset_endpoints hb he).2⟩) := hE_eq
      rw [hE', graphHB, Matrix.sum_mulVec, dotProduct_sum, Finset.sum_image]
      · rw [Finset.mul_sum, ← Finset.sum_attach (boxEdges l a b)]
        exact Finset.sum_congr rfl fun ⟨e, he⟩ _ =>
          hq_edge e.1 (ferroTip e) (boxEdges_subset_endpoints hb he).1 (boxEdges_subset_endpoints hb he).2
      · intro ⟨e₁, _⟩ _ ⟨e₂, _⟩ _ h
        exact Subtype.ext (ferroTip_inj (congr_arg Subtype.val (congr_arg Prod.fst h)) (congr_arg Subtype.val (congr_arg Prod.snd h)))
    have hmul_le : (2 : ℝ) ^ (ferroV l - B.card) * dotProduct v'.ofLp (weightedCasimirOp c_box T0 (Finset.Subset.refl _) v'.ofLp) ≤
        (2 : ℝ) ^ (ferroV l - B.card) * dotProduct v.ofLp ((graphHB B E_B).mulVec v.ofLp) := by
      refine (hwc_le T0 hT0_valid (Finset.Subset.refl _)).trans ?_
      rw [← hE_sum]
      have ha_le_b : ∀ i, a i ≤ b i := by
        rcases hBne with ⟨x0, hx0⟩
        intro i; have := (Finset.mem_filter.mp hx0).2 i; omega
      have hlevel_le : ∀ k ∈ Finset.range J,
          (∑ m : Fin 3 → Fin (2 ^ k),
            if boxDyBox l a b k (fun i => (m i).val) ⊆ T0.leaves ∧ (boxDyBox l a b k (fun i => (m i).val)).Nonempty then
              muk k * (4 / ((boxDyBox l a b k (fun i => (m i).val)).card : ℝ)) *
                ((1 / 2 : ℝ) * ∑ x ∈ boxDyBox l a b k (fun i => (m i).val), ∑ y ∈ boxDyBox l a b k (fun i => (m i).val),
                  dotProduct w ((edgeH x y).mulVec w))
            else 0) ≤
          ak k * ∑ e ∈ boxEdges l a b, dotProduct w ((edgeH e.1 (ferroTip e)).mulVec w) := by
        intro k hk
        have hkJ : k < J := Finset.mem_range.mp hk
        have hbox_le : ∀ m : Fin 3 → Fin (2 ^ k),
            (if boxDyBox l a b k (fun i => (m i).val) ⊆ T0.leaves ∧ (boxDyBox l a b k (fun i => (m i).val)).Nonempty then
              muk k * (4 / ((boxDyBox l a b k (fun i => (m i).val)).card : ℝ)) *
                ((1 / 2 : ℝ) * ∑ x ∈ boxDyBox l a b k (fun i => (m i).val), ∑ y ∈ boxDyBox l a b k (fun i => (m i).val),
                  dotProduct w ((edgeH x y).mulVec w))
            else 0) ≤
            ak k * ∑ e ∈ boxDyBoxEdges l a b k (fun i => (m i).val), dotProduct w ((edgeH e.1 (ferroTip e)).mulVec w) := by
          intro m
          split_ifs with hcond
          · have hBpos : (0 : ℝ) < ((boxDyBox l a b k (fun i => (m i).val)).card : ℝ) :=
              Nat.cast_pos.mpr (Finset.Nonempty.card_pos hcond.2)
            have hbc := box_casimir_le (l := l)
              (a := fun i => a i + dyLo (b i - a i) k (m i).val)
              (b := fun i => a i + dyHi (b i - a i) k (m i).val)
              (fun i => by have := dyHi_le (b i - a i) k (m i).val (m i).isLt; have := hb i; have := ha_le_b i; omega)
              (L := 2 * lk k) (by positivity)
              (fun i => by
                have hle : b i - a i ≤ M := hside i
                have hdy : ((dyHi (b i - a i) k (m i).val - dyLo (b i - a i) k (m i).val : ℕ) : ℝ) ≤
                    2 * lk k := by
                  by_cases hlt : 2 ^ k < b i - a i
                  · have h1 := dyHi_sub_dyLo_le (b i - a i) k (m i).val hlt
                    have h2 : ((b i - a i : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ lk k :=
                      div_le_div_of_nonneg_right (by exact_mod_cast hle) (by positivity)
                    linarith
                  · push Not at hlt
                    have h1 : ((dyHi (b i - a i) k (m i).val - dyLo (b i - a i) k (m i).val : ℕ) : ℝ) ≤ 1 := by
                      exact_mod_cast dyHi_sub_dyLo_le_one (b i - a i) k (m i).val hlt
                    have h2 : (1 : ℝ) ≤ lk k := by
                      dsimp only [lk]; rw [one_le_div (by positivity)]; exact_mod_cast (hpow_lt k hkJ).le
                    linarith
                have hsub_eq : a i + dyHi (b i - a i) k (m i).val - (a i + dyLo (b i - a i) k (m i).val) =
                    dyHi (b i - a i) k (m i).val - dyLo (b i - a i) k (m i).val := by omega
                rw [hsub_eq]; exact hdy) w
            change (1 / 2 : ℝ) * ∑ x ∈ boxDyBox l a b k (fun i => (m i).val), ∑ y ∈ boxDyBox l a b k (fun i => (m i).val),
                dotProduct w ((edgeH x y).mulVec w) ≤
              6 * (2 * lk k) ^ 2 * ((boxDyBox l a b k (fun i => (m i).val)).card : ℝ) *
                ∑ e ∈ boxDyBoxEdges l a b k (fun i => (m i).val), dotProduct w ((edgeH e.1 (ferroTip e)).mulVec w) at hbc
            have hmul : muk k * (4 / ((boxDyBox l a b k (fun i => (m i).val)).card : ℝ)) *
                (6 * (2 * lk k) ^ 2 * ((boxDyBox l a b k (fun i => (m i).val)).card : ℝ) *
                  ∑ e ∈ boxDyBoxEdges l a b k (fun i => (m i).val), dotProduct w ((edgeH e.1 (ferroTip e)).mulVec w)) =
                ak k * ∑ e ∈ boxDyBoxEdges l a b k (fun i => (m i).val), dotProduct w ((edgeH e.1 (ferroTip e)).mulVec w) := by
              dsimp only [muk]; field_simp [hBpos.ne', (hlk_pos k).ne']; ring
            exact (mul_le_mul_of_nonneg_left hbc (mul_nonneg (hmuk_pos k).le (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hBpos.le))).trans_eq hmul
          · exact mul_nonneg (hak_pos k).le (Finset.sum_nonneg fun _ _ => edgeH_quad_nonneg _ _ _)
        refine (Finset.sum_le_sum fun m _ => hbox_le m).trans ?_
        rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (hak_pos k).le
        have hdisj_e : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 3 → Fin (2 ^ k))) : Set (Fin 3 → Fin (2 ^ k)))
            (fun m => boxDyBoxEdges l a b k (fun i => (m i).val)) := by
          intro m₁ _ m₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
          intro e he₁ he₂
          have h1 : e.1 ∈ boxDyBox l a b k (fun i => (m₁ i).val) := (Finset.mem_filter.mp he₁).2.1
          have h2 : e.1 ∈ boxDyBox l a b k (fun i => (m₂ i).val) := (Finset.mem_filter.mp he₂).2.1
          exact Finset.disjoint_left.mp (boxDyBox_disjoint fun h => hne (funext fun i => Fin.ext (congr_fun h i))) h1 h2
        rw [← Finset.sum_biUnion hdisj_e]
        have hsub_e : (Finset.univ : Finset (Fin 3 → Fin (2 ^ k))).biUnion (fun m => boxDyBoxEdges l a b k (fun i => (m i).val)) ⊆ boxEdges l a b := by
          intro e he; rcases Finset.mem_biUnion.mp he with ⟨m, _, hm⟩
          have hmem := Finset.mem_filter.mp hm
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, Finset.mem_filter.mpr ⟨Finset.mem_univ e.1, fun i => ?_⟩, ?_⟩
          · have h1 := (Finset.mem_filter.mp hmem.2.1).2 i
            dsimp only at h1
            have h2 := dyHi_le (b i - a i) k (m i).val (m i).isLt
            have h3 := ha_le_b i; omega
          · have h1 := hmem.2.2
            dsimp only at h1
            have h2 := dyHi_le (b e.2 - a e.2) k (m e.2).val (m e.2).isLt
            have h3 := ha_le_b e.2; omega
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub_e fun _ _ _ => edgeH_quad_nonneg _ _ _
      have hham_nn : 0 ≤ ∑ e ∈ boxEdges l a b, dotProduct w ((edgeH e.1 (ferroTip e)).mulVec w) :=
        Finset.sum_nonneg fun _ _ => edgeH_quad_nonneg _ _ _
      calc ∑ k ∈ Finset.range J, _ ≤ ∑ k ∈ Finset.range J, ak k * ∑ e ∈ boxEdges l a b, dotProduct w ((edgeH e.1 (ferroTip e)).mulVec w) :=
            Finset.sum_le_sum hlevel_le
        _ = (∑ k ∈ Finset.range J, ak k) * _ := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hsum_ak hham_nn
        _ = _ := one_mul _
    exact le_of_mul_le_mul_left hmul_le hpos_pow
  -- Apply `weyl_exp_trace_le` and bound `∏ (1 / (1 - exp (-t * muk j))) ^ (7 * 8 ^ j)` by `exp (ferroC * M^3 * t^(-3/2))`!
  have hscale_E : ∀ (X : MergeTree (ferroX l)) (idx : ChainIdx X), treeEnergy w_t X idx = t * treeEnergy w_u X idx := by
    intro X ⟨_, lbl⟩; induction lbl with
    | leaf _ => simp [treeEnergy, treeEnergyLabel]
    | node _ _ _ ihA ihB => simp only [treeEnergy, treeEnergyLabel, w_t] at ihA ihB ⊢; linarith
  have hgeom_le : treeGeomProd w_t T0 ≤ Real.exp (ferroC * (M : ℝ) ^ 3 * t ^ (-(3 : ℝ) / 2)) :=
    hT0_geom.trans (open_geom_prod_bound hM2 ht_pos)
  constructor
  · have hweyl := weyl_exp_trace_le (graphHB_isHermitian B E_B) b_full (fun idx => treeEnergy w_u T0 idx.1) hcas_le_ham ht_pos.le
    have hweyl' : ∑ i : B → Bool, Real.exp (-t * (graphHB_isHermitian B E_B).eigenvalues i) ≤
        ∑ idx : BasisIdx T0, Real.exp (-treeEnergy w_t T0 idx.1) :=
      hweyl.trans_eq (Finset.sum_congr rfl fun idx _ => congr_arg Real.exp (by rw [hscale_E]; ring))
    refine hweyl'.trans ?_
    refine (sum_basisIdx_exp_neg_treeEnergy_le w_t hw_t_pos T0 hT0_valid).trans ?_
    rw [hT0_leaves]
    exact mul_le_mul_of_nonneg_left hgeom_le (by positivity)
  · -- Highest-weight bound: top (`k = 0`) vectors of `b_full` form an ONB of `hwAllSub B`!
    have hgeneric : ∀ {S B' : Finset (ferroX l)} (hSB : S = B')
        (E' : Finset (B' × B'))
        (b_f : OrthonormalBasis (BasisIdx T0) ℝ (EuclideanSpace ℝ (B' → Bool)))
        (ch_f : ∀ i : ChainIdx T0, SpinChain S (chainM T0 i))
        (hb_tr : ∀ (i : ChainIdx T0) (k : Fin (chainM T0 i + 1)) (η : B' → Bool),
          (b_f ⟨i, k⟩).ofLp η = (ch_f i).vec k (fun x => η ⟨x.1, hSB ▸ x.2⟩))
        (hlb : ∀ v : EuclideanSpace ℝ (B' → Bool),
          ∑ idx : BasisIdx T0, treeEnergy w_u T0 idx.1 * (inner ℝ (b_f idx) v) ^ 2 ≤
            dotProduct v.ofLp ((graphHB B' E').mulVec v.ofLp)),
        subTrace (graphHB B' E') (graphHB_isHermitian B' E')
          (hwAllSub B') (fun _ => graphHB_preserves_hwAllSub B' E') t ≤
        ∑ i : ChainIdx T0, Real.exp (-t * treeEnergy w_u T0 i) := by
      rintro S _ rfl E' b_f ch_f hb_tr hlb
      have hkill : ∀ (v : hwAllSub S) (i : ChainIdx T0) (k : Fin (chainM T0 i + 1)),
          k.val ≠ 0 → inner ℝ (b_f ⟨i, k⟩) v.1 = 0 := by
        intro v i k hk
        rcases Nat.exists_eq_succ_of_ne_zero hk with ⟨r, hr⟩
        have hr1 : r < chainM T0 i := by have := k.isLt; omega
        have hkeq : k = ⟨r + 1, by omega⟩ := Fin.ext hr
        have hsm_orig := (ch_f i).sMinus_lt r hr1
        have hsqrt_ne : Real.sqrt (((r + 1) * (chainM T0 i - r) : ℕ) : ℝ) ≠ 0 :=
          (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos r) (by omega)))).ne'
        have hsm : (b_f ⟨i, k⟩).ofLp =
            (Real.sqrt (((r + 1) * (chainM T0 i - r) : ℕ) : ℝ))⁻¹ •
              sMinus S (b_f ⟨i, ⟨r, by omega⟩⟩).ofLp := by
          ext η
          have h1 : (b_f ⟨i, k⟩).ofLp η = (ch_f i).vec ⟨r + 1, by omega⟩ η :=
            (congr_arg (fun x => (b_f ⟨i, x⟩).ofLp η) hkeq).trans (hb_tr i _ η)
          have h2 : (b_f ⟨i, ⟨r, by omega⟩⟩).ofLp = (ch_f i).vec ⟨r, by omega⟩ := funext (hb_tr i _)
          have h3 := congr_fun hsm_orig η
          simp only [Pi.smul_apply, smul_eq_mul] at h3 ⊢
          rw [h1, h2, h3, inv_mul_cancel_left₀ hsqrt_ne]
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial]
        rw [hsm, dotProduct_smul, dotProduct_comm, ← dotProduct_sPlus_eq_sMinus, v.2, dotProduct_zero, smul_eq_mul, mul_zero]
      let u : ChainIdx T0 → hwAllSub S := fun i =>
        ⟨b_f ⟨i, 0⟩, by
          change sPlus S (b_f ⟨i, 0⟩).ofLp = 0
          rw [show (b_f ⟨i, 0⟩).ofLp = (ch_f i).vec 0 from funext (hb_tr i 0)]
          exact (ch_f i).sPlus_zero⟩
      have hu_orth : Orthonormal ℝ u := by
        rw [orthonormal_iff_ite]; intro i₁ i₂
        change inner ℝ (b_f ⟨i₁, 0⟩) (b_f ⟨i₂, 0⟩) = _
        rw [orthonormal_iff_ite.mp b_f.orthonormal]
        by_cases h : i₁ = i₂
        · subst h; simp
        · simp [h]
      let b_hw : OrthonormalBasis (ChainIdx T0) ℝ (hwAllSub S) := OrthonormalBasis.mk hu_orth (by
        intro ⟨v, hv⟩ _
        have hv_exp : v = ∑ idx : BasisIdx T0, inner ℝ (b_f idx) v • b_f idx := (b_f.sum_repr' v).symm
        have hv_eq : (⟨v, hv⟩ : hwAllSub S) = ∑ i : ChainIdx T0, inner ℝ (b_f ⟨i, 0⟩) v • u i := by
          apply Subtype.ext; change v = (∑ i : ChainIdx T0, inner ℝ (b_f ⟨i, 0⟩) v • u i).1
          conv_lhs => rw [hv_exp]
          rw [Fintype.sum_sigma]; simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single (0 : Fin (chainM T0 i + 1))]
          · intro k _ hk0; rw [hkill ⟨v, hv⟩ i k (fun h => hk0 (Fin.ext h)), zero_smul]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hv_eq]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      refine subTrace_le_of_basis_lb (graphHB_isHermitian S E') (hwAllSub S) (fun _ => graphHB_preserves_hwAllSub S E')
        b_hw (fun i => treeEnergy w_u T0 i) (fun v => ?_) ht_pos.le
      have heq_s : ∑ i : ChainIdx T0, treeEnergy w_u T0 i * (inner ℝ (b_hw i) v) ^ 2 =
          ∑ idx : BasisIdx T0, treeEnergy w_u T0 idx.1 * (inner ℝ (b_f idx) v.1) ^ 2 := by
        rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single (0 : Fin (chainM T0 i + 1))]
        · simp [b_hw, u]
        · intro k _ hk0; rw [hkill v i k (fun h => hk0 (Fin.ext h)), zero_pow (by norm_num), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [heq_s]; exact hlb v.1
    refine (hgeneric hT0_leaves E_B b_full (treeSpinChain T0 hT0_valid)
      (fun i k η => by
        change ((treeOrthonormalBasis T0 hT0_valid) ⟨i, k⟩).ofLp (φB η) = _
        simp [treeOrthonormalBasis, OrthonormalBasis.coe_mk, treeBasisVec, φB])
      hcas_le_ham).trans ?_
    rw [show ∑ i : ChainIdx T0, Real.exp (-t * treeEnergy w_u T0 i) =
        ∑ i : ChainIdx T0, Real.exp (-treeEnergy w_t T0 i) from
      Finset.sum_congr rfl fun i _ => congr_arg Real.exp (by rw [hscale_E]; ring)]
    exact (sum_exp_neg_treeEnergy_le w_t hw_t_pos T0).trans hgeom_le

theorem boxZ_le_uniform_bound {l : ℕ} {a b : Fin 3 → ℕ} (hb : ∀ i, b i ≤ l + 3)
    {M : ℕ} (hM2 : 2 ≤ M) (hside : ∀ i, b i - a i ≤ M) (hBne : (boxSet l a b).Nonempty)
    (E_B : Finset (boxSet l a b × boxSet l a b))
    (hE_eq : E_B = (boxEdges l a b).attach.image fun ⟨e, he⟩ =>
      (⟨e.1, (boxEdges_subset_endpoints hb he).1⟩, ⟨ferroTip e, (boxEdges_subset_endpoints hb he).2⟩))
    {t : ℝ} (ht : 1 ≤ t) :
    ∑ i : boxSet l a b → Bool, Real.exp (-t * (graphHB_isHermitian (boxSet l a b) E_B).eigenvalues i) ≤
      ((boxSet l a b).card + 1 : ℝ) * Real.exp (ferroC * (M : ℝ) ^ 3 * t ^ (-(3 : ℝ) / 2)) :=
  (boxZ_and_boxF_le_uniform_bound hb hM2 hside hBne E_B hE_eq ht).1

theorem boxF_le_uniform_bound {l : ℕ} {a b : Fin 3 → ℕ} (hb : ∀ i, b i ≤ l + 3)
    {M : ℕ} (hM2 : 2 ≤ M) (hside : ∀ i, b i - a i ≤ M) (hBne : (boxSet l a b).Nonempty)
    (E_B : Finset (boxSet l a b × boxSet l a b))
    (hE_eq : E_B = (boxEdges l a b).attach.image fun ⟨e, he⟩ =>
      (⟨e.1, (boxEdges_subset_endpoints hb he).1⟩, ⟨ferroTip e, (boxEdges_subset_endpoints hb he).2⟩))
    {t : ℝ} (ht : 1 ≤ t) :
    subTrace (graphHB (boxSet l a b) E_B) (graphHB_isHermitian (boxSet l a b) E_B)
      (hwAllSub (boxSet l a b)) (fun _ => graphHB_preserves_hwAllSub (boxSet l a b) E_B) t ≤
      Real.exp (ferroC * (M : ℝ) ^ 3 * t ^ (-(3 : ℝ) / 2)) :=
  (boxZ_and_boxF_le_uniform_bound hb hM2 hside hBne E_B hE_eq ht).2

end Conjectures.EdgePublic.FerroThermalPressureLimits
