import Mathlib
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.SpectralWeightRep

/-
Uniform open-box 2-color fixed-particle thermal trace bound for
FerroCoolingBridgeWindow.
-/

noncomputable section

namespace FerroBridge

open Finset BigOperators Matrix
open scoped Classical ComplexOrder

open Conjectures.EdgePublic.FerroThermalTraceUniformBound
  (dyLo dyHi dyHi_le dyLo_le_dyHi dyLo_child_even dyHi_child_odd
   dyHi_child_even_eq_dyLo_odd dyHi_sub_dyLo_le dyHi_sub_dyLo_le_one
   boxSet boxEdges boxEdges_subset_endpoints ferroX ferroE ferroTip
   edgeH edgeH_quad_eq edgeH_quad_nonneg box_casimir_le
   MergeTree ChainIdx ChainLabel BasisIdx chainD chainM chainDLabel
   treeBasisVec treeOrthonormalBasis treeSpinChain treeSpinChainLabel
   treeEnergy treeEnergyLabel treeGeomProd treeGeomProd_pos
   subtreeDefectSum subtreeDefectSumLabel subtreeDefectSum_le_weightedCasimirQuad
   weightedCasimirOp casimirSub foldTrees foldTreesAux foldTrees_leaves foldTrees_valid
   sum_exp_neg_treeEnergy_le ferroC ferroC_pos two_mul_chainD_add_chainM sZ
   weyl_exp_trace_le)

/-- Open-box side lengths as a `Fin 3 → ℕ` tuple. -/
private def sideVec (s0 s1 s2 : ℕ) : Fin 3 → ℕ :=
  fun i => if i = 0 then s0 else if i = 1 then s1 else s2

/-- Dyadic sub-box of the open box `[0, s0) × [0, s1) × [0, s2)` inside `ferroX (boxSide s0 s1 s2)`. -/
private def dyBoxOpen (s0 s1 s2 k : ℕ) (m : Fin 3 → ℕ) :
    Finset (ferroX (boxSide s0 s1 s2)) :=
  boxSet (boxSide s0 s1 s2)
    (fun i => min (sideVec s0 s1 s2 i) (dyLo (boxSide s0 s1 s2) k (m i)))
    (fun i => min (sideVec s0 s1 s2 i) (dyHi (boxSide s0 s1 s2) k (m i)))

private def dyBoxOpenEdges (s0 s1 s2 k : ℕ) (m : Fin 3 → ℕ) :
    Finset (ferroE (boxSide s0 s1 s2)) :=
  boxEdges (boxSide s0 s1 s2)
    (fun i => min (sideVec s0 s1 s2 i) (dyLo (boxSide s0 s1 s2) k (m i)))
    (fun i => min (sideVec s0 s1 s2 i) (dyHi (boxSide s0 s1 s2) k (m i)))

private lemma mem_dyBoxOpen_iff (s0 s1 s2 k : ℕ) (m : Fin 3 → ℕ)
    (x : ferroX (boxSide s0 s1 s2)) :
    x ∈ dyBoxOpen s0 s1 s2 k m ↔
      (∀ i : Fin 3, (x i).val < sideVec s0 s1 s2 i ∧
        dyLo (boxSide s0 s1 s2) k (m i) ≤ (x i).val ∧
        (x i).val < dyHi (boxSide s0 s1 s2) k (m i)) := by
  simp only [dyBoxOpen, boxSet, Finset.mem_filter, Finset.mem_univ, true_and]
  refine forall_congr' fun i => ?_
  constructor
  · rintro ⟨hlo, hhi⟩
    have h1 : (x i).val < sideVec s0 s1 s2 i := lt_of_lt_of_le hhi (min_le_left _ _)
    have h2 : (x i).val < dyHi (boxSide s0 s1 s2) k (m i) := lt_of_lt_of_le hhi (min_le_right _ _)
    have h3 : dyLo (boxSide s0 s1 s2) k (m i) ≤ (x i).val := by
      rcases le_total (sideVec s0 s1 s2 i) (dyLo (boxSide s0 s1 s2) k (m i)) with hle | hle
      · rw [min_eq_left hle] at hlo; omega
      · rw [min_eq_right hle] at hlo; exact hlo
    exact ⟨h1, h3, h2⟩
  · rintro ⟨h1, h3, h2⟩
    exact ⟨le_trans (min_le_right _ _) h3, lt_min h1 h2⟩

private lemma dyBoxOpen_zero (s0 s1 s2 : ℕ) :
    dyBoxOpen s0 s1 s2 0 (fun _ => 0) =
      boxSet (boxSide s0 s1 s2) (fun _ => 0) (sideVec s0 s1 s2) := by
  ext x
  rw [mem_dyBoxOpen_iff]
  simp only [boxSet, Finset.mem_filter, Finset.mem_univ, true_and, dyLo, dyHi,
    pow_zero, mul_zero, zero_add, mul_one, Nat.div_one, Nat.zero_le, true_and]
  refine forall_congr' fun i => ?_
  have hs : sideVec s0 s1 s2 i ≤ boxSide s0 s1 s2 := by
    fin_cases i <;> simp [sideVec, boxSide]
  exact ⟨fun h => h.1, fun h => ⟨h, lt_of_lt_of_le h hs⟩⟩

private lemma dyBoxOpen_disjoint {s0 s1 s2 k : ℕ} {m₁ m₂ : Fin 3 → ℕ} (hne : m₁ ≠ m₂) :
    Disjoint (dyBoxOpen s0 s1 s2 k m₁) (dyBoxOpen s0 s1 s2 k m₂) := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  rw [mem_dyBoxOpen_iff] at h1 h2
  have hex : ∃ i : Fin 3, m₁ i ≠ m₂ i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  rcases hex with ⟨i, hi⟩
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have hle : dyHi (boxSide s0 s1 s2) k (m₁ i) ≤ dyLo (boxSide s0 s1 s2) k (m₂ i) := by
      unfold dyHi dyLo; exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
    have := (h1 i).2.2; have := (h2 i).2.1; omega
  · have hle : dyHi (boxSide s0 s1 s2) k (m₂ i) ≤ dyLo (boxSide s0 s1 s2) k (m₁ i) := by
      unfold dyHi dyLo; exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
    have := (h2 i).2.2; have := (h1 i).2.1; omega

private lemma dyBoxOpen_children_union (s0 s1 s2 k : ℕ) (m : Fin 3 → ℕ) :
    dyBoxOpen s0 s1 s2 k m = Finset.univ.biUnion (fun b : Fin 3 → Fin 2 =>
      dyBoxOpen s0 s1 s2 (k + 1) (fun i => 2 * m i + (b i).val)) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_dyBoxOpen_iff]
  constructor
  · intro hx
    refine ⟨fun i => if (x i).val < dyLo (boxSide s0 s1 s2) (k + 1) (2 * m i + 1) then 0 else 1,
      fun i => ?_⟩
    have hxi := hx i
    dsimp only
    split_ifs with hlt
    · simp only [Fin.val_zero, add_zero, dyLo_child_even, dyHi_child_even_eq_dyLo_odd]
      exact ⟨hxi.1, hxi.2.1, hlt⟩
    · simp only [Fin.val_one, dyHi_child_odd]
      exact ⟨hxi.1, by omega, hxi.2.2⟩
  · rintro ⟨b, hb⟩ i
    have hbi := hb i
    have hlt2 := (b i).isLt
    by_cases h0 : (b i).val = 0
    · rw [h0] at hbi
      simp only [add_zero, dyLo_child_even, dyHi_child_even_eq_dyLo_odd] at hbi
      have hle : dyLo (boxSide s0 s1 s2) (k + 1) (2 * m i + 1) ≤ dyHi (boxSide s0 s1 s2) k (m i) := by
        rw [← dyHi_child_odd]; exact dyLo_le_dyHi _ _ _
      exact ⟨hbi.1, hbi.2.1, lt_of_lt_of_le hbi.2.2 hle⟩
    · have h1 : (b i).val = 1 := by omega
      rw [h1] at hbi
      simp only [dyHi_child_odd] at hbi
      have hle : dyLo (boxSide s0 s1 s2) k (m i) ≤ dyLo (boxSide s0 s1 s2) (k + 1) (2 * m i + 1) := by
        rw [← dyLo_child_even, ← dyHi_child_even_eq_dyLo_odd]; exact dyLo_le_dyHi _ _ _
      exact ⟨hbi.1, le_trans hle hbi.2.1, hbi.2.2⟩

private lemma mergeTree_leaves_nonempty {α : Type*} [DecidableEq α] :
    ∀ T : MergeTree α, T.leaves.Nonempty
  | .leaf x => ⟨x, Finset.mem_singleton_self x⟩
  | .node A _ => (mergeTree_leaves_nonempty A).mono Finset.subset_union_left

private def buildDyadicTreeOpen (s0 s1 s2 J : ℕ) (hJ : boxSide s0 s1 s2 ≤ 2 ^ J) :
    (d : ℕ) → (k : ℕ) → k + d = J → (m : Fin 3 → ℕ) →
    Option (MergeTree (ferroX (boxSide s0 s1 s2)))
  | 0, k, _, m =>
    if hne : (dyBoxOpen s0 s1 s2 k m).Nonempty then
      some (MergeTree.leaf hne.choose)
    else
      none
  | d + 1, k, hk, m =>
    let childList : List (MergeTree (ferroX (boxSide s0 s1 s2))) :=
      (Finset.univ : Finset (Fin 3 → Fin 2)).toList.filterMap fun b =>
        buildDyadicTreeOpen s0 s1 s2 J hJ d (k + 1) (by omega) (fun i => 2 * m i + (b i).val)
    if hne : childList ≠ [] then
      some (foldTrees childList hne)
    else
      none

private lemma buildDyadicTreeOpen_spec (s0 s1 s2 J : ℕ) (hJ : boxSide s0 s1 s2 ≤ 2 ^ J) :
    ∀ (d k : ℕ) (hk : k + d = J) (m : Fin 3 → ℕ),
      (buildDyadicTreeOpen s0 s1 s2 J hJ d k hk m = none → dyBoxOpen s0 s1 s2 k m = ∅) ∧
      (∀ T, buildDyadicTreeOpen s0 s1 s2 J hJ d k hk m = some T →
        T.Valid ∧ T.leaves = dyBoxOpen s0 s1 s2 k m) := by
  intro d; induction d with
  | zero =>
    intro k hk m
    have hkeq : k = J := by omega
    subst k
    constructor
    · intro h
      unfold buildDyadicTreeOpen at h
      split_ifs at h with hne
      exact Finset.not_nonempty_iff_eq_empty.mp hne
    · intro T hT
      unfold buildDyadicTreeOpen at hT
      split_ifs at hT with hne
      have hT_eq : T = MergeTree.leaf hne.choose := Option.some.inj hT.symm
      subst hT_eq
      refine ⟨trivial, ?_⟩
      set x0 := hne.choose
      have hx0 : x0 ∈ dyBoxOpen s0 s1 s2 J m := hne.choose_spec
      have hcard1 : ∀ y ∈ dyBoxOpen s0 s1 s2 J m, y = x0 := by
        intro y hy
        rw [mem_dyBoxOpen_iff] at hy hx0
        ext i
        have hdiff := dyHi_sub_dyLo_le_one (boxSide s0 s1 s2) J (m i) hJ
        have hyi := hy i
        have hchi := hx0 i
        have hval : (y i).val = (x0 i).val := by omega
        exact ZMod.val_injective (boxSide s0 s1 s2 + 3) hval
      ext y; simp only [MergeTree.leaves, Finset.mem_singleton]
      exact ⟨fun hy => hy ▸ hx0, hcard1 y⟩
  | succ d ih_spec =>
    intro k hk m
    unfold buildDyadicTreeOpen
    set bs : List (Fin 3 → Fin 2) := (Finset.univ : Finset (Fin 3 → Fin 2)).toList
    set childList := bs.filterMap fun b =>
      buildDyadicTreeOpen s0 s1 s2 J hJ d (k + 1) (by omega) (fun i => 2 * m i + (b i).val)
    have hmem_bs : ∀ b : Fin 3 → Fin 2, b ∈ bs := fun b => Finset.mem_toList.mpr (Finset.mem_univ b)
    have hnd_bs : bs.Nodup := Finset.nodup_toList _
    have hchild_spec : ∀ T ∈ childList,
        ∃ b : Fin 3 → Fin 2,
          buildDyadicTreeOpen s0 s1 s2 J hJ d (k + 1) (by omega) (fun i => 2 * m i + (b i).val) = some T ∧
          T.Valid ∧ T.leaves = dyBoxOpen s0 s1 s2 (k + 1) (fun i => 2 * m i + (b i).val) := by
      intro T hT
      rw [List.mem_filterMap] at hT
      rcases hT with ⟨b, _, hb⟩
      exact ⟨b, hb, (ih_spec (k + 1) (by omega) _).2 T hb⟩
    have hunion_eq : (childList.map MergeTree.leaves).foldr (· ∪ ·) ∅ = dyBoxOpen s0 s1 s2 k m := by
      rw [dyBoxOpen_children_union s0 s1 s2 k m]
      ext x
      have hfold_mem : ∀ (L : List (Finset (ferroX (boxSide s0 s1 s2)))),
          x ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ S ∈ L, x ∈ S := by
        intro L; induction L with
        | nil => simp
        | cons a tl ih => simp [ih]
      rw [hfold_mem]
      simp only [List.mem_map, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨S, ⟨T, hT, rfl⟩, hxS⟩
        rcases hchild_spec T hT with ⟨b, _, _, hleaves⟩
        rw [hleaves] at hxS
        exact ⟨b, hxS⟩
      · rintro ⟨b, hxb⟩
        cases hopt : buildDyadicTreeOpen s0 s1 s2 J hJ d (k + 1) (by omega) (fun i => 2 * m i + (b i).val) with
        | none =>
          have hemp := (ih_spec (k + 1) (by omega) _).1 hopt
          rw [hemp] at hxb; simp at hxb
        | some T =>
          have hT_mem : T ∈ childList := List.mem_filterMap.mpr ⟨b, hmem_bs b, hopt⟩
          have hleaves := ((ih_spec (k + 1) (by omega) _).2 T hopt).2
          exact ⟨T.leaves, ⟨T, hT_mem, rfl⟩, hleaves.symm ▸ hxb⟩
    dsimp only
    split_ifs with hne
    · refine ⟨(fun h => by cases h), fun T hT => ?_⟩
      have hT_eq : T = foldTrees childList hne := Option.some.inj hT.symm
      subst hT_eq
      have hpw : childList.Pairwise (fun T₁ T₂ => Disjoint T₁.leaves T₂.leaves) := by
        have hfm : ∀ (L : List (Fin 3 → Fin 2)), L.Pairwise (· ≠ ·) →
            (L.filterMap fun b =>
              buildDyadicTreeOpen s0 s1 s2 J hJ d (k + 1) (by omega) (fun i => 2 * m i + (b i).val)).Pairwise
              (fun T₁ T₂ => Disjoint T₁.leaves T₂.leaves) := by
          intro L hL; induction L with
          | nil => simp
          | cons b tl ih =>
            rw [List.pairwise_cons] at hL
            simp only [List.filterMap_cons]
            cases hopt : buildDyadicTreeOpen s0 s1 s2 J hJ d (k + 1) (by omega) (fun i => 2 * m i + (b i).val) with
            | none => exact ih hL.2
            | some T₁ =>
              rw [List.pairwise_cons]
              refine ⟨fun T₂ hT₂ => ?_, ih hL.2⟩
              rw [List.mem_filterMap] at hT₂
              rcases hT₂ with ⟨b₂, hb₂, hopt₂⟩
              have hne_b : b ≠ b₂ := hL.1 b₂ hb₂
              have hne_m : (fun i => 2 * m i + (b i).val) ≠ (fun i => 2 * m i + (b₂ i).val) := by
                intro h; apply hne_b; ext i; have hi := congr_fun h i; omega
              rw [((ih_spec (k + 1) (by omega) _).2 T₁ hopt).2,
                  ((ih_spec (k + 1) (by omega) _).2 T₂ hopt₂).2]
              exact dyBoxOpen_disjoint hne_m
        exact hfm bs hnd_bs
      refine ⟨foldTrees_valid childList hne (fun X hX => by
        rcases hchild_spec X hX with ⟨_, _, hv, _⟩; exact hv) hpw, ?_⟩
      rw [foldTrees_leaves, hunion_eq]
    · refine ⟨fun _ => ?_, fun T hT => by cases hT⟩
      push Not at hne
      rw [hne] at hunion_eq
      simpa using hunion_eq.symm

private def dyadicLevelOpen (s0 s1 s2 J : ℕ) (S : MergeTree (ferroX (boxSide s0 s1 s2))) : ℕ :=
  if h : ((Finset.range J).filter fun k => ∃ m : Fin 3 → ℕ, S.leaves ⊆ dyBoxOpen s0 s1 s2 k m).Nonempty then
    ((Finset.range J).filter fun k => ∃ m : Fin 3 → ℕ, S.leaves ⊆ dyBoxOpen s0 s1 s2 k m).max' h
  else 0

private lemma dyadicLevelOpen_eq_of_split {s0 s1 s2 J k : ℕ} (hk : k < J) (m : Fin 3 → ℕ)
    (S : MergeTree (ferroX (boxSide s0 s1 s2)))
    (hsub : S.leaves ⊆ dyBoxOpen s0 s1 s2 k m)
    (hnot_child : ¬ ∃ b : Fin 3 → Fin 2,
      S.leaves ⊆ dyBoxOpen s0 s1 s2 (k + 1) (fun i => 2 * m i + (b i).val)) :
    dyadicLevelOpen s0 s1 s2 J S = k := by
  set F := (Finset.range J).filter fun j => ∃ m' : Fin 3 → ℕ, S.leaves ⊆ dyBoxOpen s0 s1 s2 j m'
  have hk_mem : k ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, m, hsub⟩
  have hne : F.Nonempty := ⟨k, hk_mem⟩
  unfold dyadicLevelOpen
  dsimp only [F] at hne
  simp only [hne, ↓reduceDIte]
  refine le_antisymm ?_ (Finset.le_max' F k hk_mem)
  rw [Finset.max'_le_iff]
  intro j hj
  by_contra hgt
  push Not at hgt
  rcases (Finset.mem_filter.mp hj).2 with ⟨m', hm'⟩
  have hbox_sub : ∀ (d : ℕ) (m0 : Fin 3 → ℕ),
      dyBoxOpen s0 s1 s2 (k + 1 + d) m0 ⊆ dyBoxOpen s0 s1 s2 (k + 1) (fun i => m0 i / 2 ^ d) := by
    intro d; induction d with
    | zero => intro m0; simp
    | succ d ih =>
      intro m0
      have h1 : dyBoxOpen s0 s1 s2 (k + 1 + d + 1) m0 ⊆
          dyBoxOpen s0 s1 s2 (k + 1 + d) (fun i => m0 i / 2) := by
        rw [dyBoxOpen_children_union s0 s1 s2 (k + 1 + d)]
        intro x hx
        rw [Finset.mem_biUnion]
        refine ⟨fun i => ⟨m0 i % 2, Nat.mod_lt _ (by norm_num)⟩, Finset.mem_univ _, ?_⟩
        have heq : (fun i => 2 * (m0 i / 2) + (⟨m0 i % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2).val) = m0 := by
          ext i; dsimp only; omega
        rwa [heq]
      refine h1.trans ((ih _).trans ?_)
      have heq : (fun i => m0 i / 2 / 2 ^ d) = (fun i => m0 i / 2 ^ (d + 1)) := by
        ext i; rw [Nat.div_div_eq_div_mul, pow_succ']
      rw [heq]
  have hsub_k1 : S.leaves ⊆ dyBoxOpen s0 s1 s2 (k + 1) (fun i => m' i / 2 ^ (j - (k + 1))) := by
    have heq : k + 1 + (j - (k + 1)) = j := by omega
    refine hm'.trans ?_
    simpa only [heq] using hbox_sub (j - (k + 1)) m'
  rcases mergeTree_leaves_nonempty S with ⟨x0, hx0⟩
  set m1 : Fin 3 → ℕ := fun i => m' i / 2 ^ (j - (k + 1))
  have hx0_k : x0 ∈ dyBoxOpen s0 s1 s2 k m := hsub hx0
  have hx0_k1 : x0 ∈ dyBoxOpen s0 s1 s2 (k + 1) m1 := hsub_k1 hx0
  rw [dyBoxOpen_children_union s0 s1 s2 k m, Finset.mem_biUnion] at hx0_k
  rcases hx0_k with ⟨b, _, hx0_b⟩
  have hm1_eq : m1 = fun i => 2 * m i + (b i).val := by
    by_contra hne_m
    exact Finset.disjoint_left.mp (dyBoxOpen_disjoint hne_m) hx0_k1 hx0_b
  rw [hm1_eq] at hsub_k1
  exact hnot_child ⟨b, hsub_k1⟩

private lemma foldTrees_energy_geom_defect' {α : Type*} [DecidableEq α]
    (w c : MergeTree α → ℝ) (hc_nn : ∀ S, 0 ≤ c S)
    {w0 : ℝ} (hw0_pos : 0 < w0) :
    ∀ (L : List (MergeTree α)) (hL : L ≠ []),
      (∀ T ∈ L, T.Valid) →
      L.Pairwise (fun T₁ T₂ => Disjoint T₁.leaves T₂.leaves) →
      (∀ S, (∃ A B, S = MergeTree.node A B ∧ A.leaves ∪ B.leaves ⊆ (foldTrees L hL).leaves ∧
          ¬ ∃ T ∈ L, S.leaves ⊆ T.leaves) → w S = w0) →
      (∀ T ∈ L, ∀ i : ChainIdx T, treeEnergy w T i ≤ subtreeDefectSum c T i) →
      (2 ≤ L.length → w0 ≤ c (foldTrees L hL)) →
      (∀ i : ChainIdx (foldTrees L hL),
        treeEnergy w (foldTrees L hL) i ≤ subtreeDefectSum c (foldTrees L hL) i) ∧
      treeGeomProd w (foldTrees L hL) =
        (L.map (treeGeomProd w)).prod * (1 / (1 - Real.exp (-w0))) ^ (L.length - 1) := by
  intro L hL hv hpw hw_merge hchild_le hc_root
  have hfold_gen : ∀ (acc : MergeTree α) (rest : List (MergeTree α)),
      acc.Valid → (∀ T ∈ rest, T.Valid) →
      (acc :: rest).Pairwise (fun T₁ T₂ => Disjoint T₁.leaves T₂.leaves) →
      (∀ S, (∃ A B, S = MergeTree.node A B ∧
          A.leaves ∪ B.leaves ⊆ (foldTrees (acc :: rest) (List.cons_ne_nil _ _)).leaves ∧
          ¬ (S.leaves ⊆ acc.leaves ∨ ∃ T ∈ rest, S.leaves ⊆ T.leaves)) → w S = w0) →
      (∀ i : ChainIdx (foldTrees (acc :: rest) (List.cons_ne_nil _ _)),
        ∃ (i0 : ChainIdx acc) (f : ∀ T ∈ rest, ChainIdx T),
          treeEnergy w (foldTrees (acc :: rest) (List.cons_ne_nil _ _)) i +
            w0 * ((chainD acc i0 : ℝ) + (rest.attach.map fun ⟨T, hT⟩ => (chainD T (f T hT) : ℝ)).sum) =
          treeEnergy w acc i0 + (rest.attach.map fun ⟨T, hT⟩ => treeEnergy w T (f T hT)).sum +
            w0 * (chainD (foldTrees (acc :: rest) (List.cons_ne_nil _ _)) i : ℝ) ∧
          subtreeDefectSum c acc i0 + (rest.attach.map fun ⟨T, hT⟩ => subtreeDefectSum c T (f T hT)).sum +
            (if rest ≠ [] then c (foldTrees (acc :: rest) (List.cons_ne_nil _ _)) *
              (chainD (foldTrees (acc :: rest) (List.cons_ne_nil _ _)) i : ℝ) else 0) ≤
          subtreeDefectSum c (foldTrees (acc :: rest) (List.cons_ne_nil _ _)) i) ∧
      treeGeomProd w (foldTrees (acc :: rest) (List.cons_ne_nil _ _)) =
        treeGeomProd w acc * (rest.map (treeGeomProd w)).prod * (1 / (1 - Real.exp (-w0))) ^ rest.length := by
    intro acc rest
    induction rest generalizing acc with
    | nil =>
      intro _ _ _ _
      refine ⟨fun i => ⟨i, fun _ h => by simp at h, by simp [foldTrees, foldTreesAux],
        by simp [foldTrees, foldTreesAux]⟩, by simp [foldTrees, foldTreesAux]⟩
    | cons U rest ih =>
      intro hacc hrest hpw' hw'
      have hpw_acc := (List.pairwise_cons.mp hpw').1
      have hpw_U := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw').2).1
      have hpw_rest := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw').2).2
      have hU_valid : U.Valid := hrest U (by simp)
      have hdisj_aU : Disjoint acc.leaves U.leaves := hpw_acc U (by simp)
      have hnode_valid : (MergeTree.node acc U).Valid := ⟨hacc, hU_valid, hdisj_aU⟩
      have hnode_pw : (MergeTree.node acc U :: rest).Pairwise (fun T₁ T₂ => Disjoint T₁.leaves T₂.leaves) := by
        rw [List.pairwise_cons]
        refine ⟨fun X hX => ?_, hpw_rest⟩
        rw [MergeTree.leaves, Finset.disjoint_union_left]
        exact ⟨hpw_acc X (by simp [hX]), hpw_U X hX⟩
      have hfold_eq : foldTrees (acc :: U :: rest) (List.cons_ne_nil _ _) =
          foldTrees (MergeTree.node acc U :: rest) (List.cons_ne_nil _ _) := rfl
      have hw_aU : w (MergeTree.node acc U) = w0 := by
        apply hw'
        refine ⟨acc, U, rfl, ?_, ?_⟩
        · rw [hfold_eq, foldTrees_leaves]
          simp only [List.map_cons, List.foldr_cons, MergeTree.leaves]
          exact Finset.subset_union_left
        · rintro (hsub | ⟨T, hT, hsub⟩)
          · rcases mergeTree_leaves_nonempty U with ⟨x, hx⟩
            exact Finset.disjoint_left.mp hdisj_aU (hsub (Finset.mem_union_right _ hx)) hx
          · simp only [List.mem_cons] at hT
            rcases hT with rfl | hTrest
            · rcases mergeTree_leaves_nonempty acc with ⟨x, hx⟩
              exact Finset.disjoint_left.mp hdisj_aU hx (hsub (Finset.mem_union_left _ hx))
            · rcases mergeTree_leaves_nonempty acc with ⟨x, hx⟩
              exact Finset.disjoint_left.mp (hpw_acc T (by simp [hTrest])) hx (hsub (Finset.mem_union_left _ hx))
      have hw_next : ∀ S, (∃ A B, S = MergeTree.node A B ∧
          A.leaves ∪ B.leaves ⊆ (foldTrees (MergeTree.node acc U :: rest) (List.cons_ne_nil _ _)).leaves ∧
          ¬ (S.leaves ⊆ (MergeTree.node acc U).leaves ∨ ∃ T ∈ rest, S.leaves ⊆ T.leaves)) → w S = w0 := by
        rintro S ⟨A, B, rfl, hsub, hnot⟩
        apply hw'
        refine ⟨A, B, rfl, hsub, ?_⟩
        rintro (h1 | ⟨T, hT, h2⟩)
        · exact hnot (Or.inl (h1.trans Finset.subset_union_left))
        · simp only [List.mem_cons] at hT
          rcases hT with rfl | hTrest
          · exact hnot (Or.inl (h2.trans Finset.subset_union_right))
          · exact hnot (Or.inr ⟨T, hTrest, h2⟩)
      obtain ⟨hih_idx, hih_geom⟩ := ih (MergeTree.node acc U) hnode_valid
        (fun X hX => hrest X (by simp [hX])) hnode_pw hw_next
      constructor
      · intro i
        by_cases hrest_nil : rest = []
        · subst hrest_nil
          rcases i with ⟨_, lbl⟩
          cases lbl with
          | node iAccL iUL d =>
          let iAcc : ChainIdx acc := ⟨_, iAccL⟩
          let iU : ChainIdx U := ⟨_, iUL⟩
          refine ⟨iAcc, fun T hT => (List.mem_singleton.mp hT) ▸ iU, ?_, ?_⟩
          · simp only [List.attach_cons, List.attach_nil, List.map_cons,
              List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              treeEnergy, treeEnergyLabel, chainD, chainDLabel, hw_aU, Nat.cast_add, iAcc, iU]
            ring
          · rw [ite_eq_left (List.cons_ne_nil U [])]
            simp only [foldTrees, foldTreesAux, List.attach_cons, List.attach_nil, List.map_cons,
              List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              subtreeDefectSum, subtreeDefectSumLabel, chainD, chainDLabel, iAcc, iU]
            linarith
        · obtain ⟨⟨_, lbl⟩, f, hE_ih, hD_ih⟩ := hih_idx i
          cases lbl with
          | node iAccL iUL d =>
          let iAcc : ChainIdx acc := ⟨_, iAccL⟩
          let iU : ChainIdx U := ⟨_, iUL⟩
          have hne_U_rest : ∀ T ∈ rest, T ≠ U := fun T hT h => by
            subst h
            rcases mergeTree_leaves_nonempty T with ⟨x, hx⟩
            exact Finset.disjoint_left.mp (hpw_U T hT) hx hx
          refine ⟨iAcc, fun T hT => if hTU : T = U then hTU ▸ iU else f T (by
            simp only [List.mem_cons] at hT; exact hT.resolve_left hTU), ?_, ?_⟩
          · have hmap_eq : ((U :: rest).attach.map fun ⟨T, hT⟩ =>
                (chainD T (if hTU : T = U then hTU ▸ iU else f T (by simp only [List.mem_cons] at hT; exact hT.resolve_left hTU)) : ℝ)).sum =
                (chainD U iU : ℝ) + (rest.attach.map fun ⟨T, hT⟩ => (chainD T (f T hT) : ℝ)).sum := by
              simp only [List.attach_cons, List.map_cons, List.sum_cons, ↓reduceDIte, List.map_map]
              congr 1
              refine congr_arg List.sum (List.map_congr_left fun ⟨T, hT⟩ _ => ?_)
              simp [hne_U_rest T hT]
            have hmap_E : ((U :: rest).attach.map fun ⟨T, hT⟩ =>
                treeEnergy w T (if hTU : T = U then hTU ▸ iU else f T (by simp only [List.mem_cons] at hT; exact hT.resolve_left hTU))).sum =
                treeEnergy w U iU + (rest.attach.map fun ⟨T, hT⟩ => treeEnergy w T (f T hT)).sum := by
              simp only [List.attach_cons, List.map_cons, List.sum_cons, ↓reduceDIte, List.map_map]
              congr 1
              refine congr_arg List.sum (List.map_congr_left fun ⟨T, hT⟩ _ => ?_)
              simp [hne_U_rest T hT]
            rw [hmap_eq, hmap_E]
            simp only [treeEnergy, treeEnergyLabel, chainD, chainDLabel, hw_aU, Nat.cast_add, iAcc, iU] at hE_ih ⊢
            dsimp only [foldTrees, foldTreesAux] at hE_ih ⊢
            linarith [hE_ih]
          · have hmap_D : ((U :: rest).attach.map fun ⟨T, hT⟩ =>
                subtreeDefectSum c T (if hTU : T = U then hTU ▸ iU else f T (by simp only [List.mem_cons] at hT; exact hT.resolve_left hTU))).sum =
                subtreeDefectSum c U iU + (rest.attach.map fun ⟨T, hT⟩ => subtreeDefectSum c T (f T hT)).sum := by
              simp only [List.attach_cons, List.map_cons, List.sum_cons, ↓reduceDIte, List.map_map]
              congr 1
              refine congr_arg List.sum (List.map_congr_left fun ⟨T, hT⟩ _ => ?_)
              simp [hne_U_rest T hT]
            rw [hmap_D]
            have hD_ih' : subtreeDefectSum c (MergeTree.node acc U) ⟨_, .node iAccL iUL d⟩ +
                (rest.attach.map fun ⟨T, hT⟩ => subtreeDefectSum c T (f T hT)).sum +
                c (foldTreesAux (MergeTree.node acc U) rest) *
                  (chainD (foldTreesAux (MergeTree.node acc U) rest) i : ℝ) ≤
                subtreeDefectSum c (foldTreesAux (MergeTree.node acc U) rest) i := by
              rw [ite_eq_left hrest_nil] at hD_ih
              exact hD_ih
            have hgoal_eq : (if U :: rest ≠ [] then
                c (foldTrees (acc :: U :: rest) (List.cons_ne_nil _ _)) *
                  (chainD (foldTrees (acc :: U :: rest) (List.cons_ne_nil _ _)) i : ℝ) else 0) =
                c (foldTreesAux (MergeTree.node acc U) rest) *
                  (chainD (foldTreesAux (MergeTree.node acc U) rest) i : ℝ) := by
              rw [ite_eq_left (List.cons_ne_nil U rest)]; rfl
            rw [hgoal_eq]
            change subtreeDefectSum c acc iAcc +
                (subtreeDefectSum c U iU + (rest.attach.map fun ⟨T, hT⟩ => subtreeDefectSum c T (f T hT)).sum) +
                c (foldTreesAux (MergeTree.node acc U) rest) *
                  (chainD (foldTreesAux (MergeTree.node acc U) rest) i : ℝ) ≤
                subtreeDefectSum c (foldTreesAux (MergeTree.node acc U) rest) i
            simp only [subtreeDefectSum, subtreeDefectSumLabel, iAcc, iU] at hD_ih' ⊢
            have hnn : 0 ≤ c (MergeTree.node acc U) * (chainDLabel (.node iAccL iUL d) : ℝ) :=
              mul_nonneg (hc_nn _) (Nat.cast_nonneg _)
            linarith [hD_ih', hnn]
      · rw [hfold_eq, hih_geom, treeGeomProd, hw_aU]
        simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
        ring
  cases L with
  | nil => exact absurd rfl hL
  | cons acc rest =>
    obtain ⟨hidx, hgeom⟩ := hfold_gen acc rest (hv acc (by simp)) (fun X hX => hv X (by simp [hX])) hpw (by
      rintro S ⟨A, B, rfl, hsub, hnot⟩
      apply hw_merge
      refine ⟨A, B, rfl, hsub, ?_⟩
      rintro ⟨T, hT, hST⟩
      simp only [List.mem_cons] at hT
      rcases hT with rfl | hTrest
      · exact hnot (Or.inl hST)
      · exact hnot (Or.inr ⟨T, hTrest, hST⟩))
    constructor
    · intro i
      obtain ⟨i0, f, hE, hD⟩ := hidx i
      by_cases hrest_nil : rest = []
      · subst hrest_nil
        simp only [foldTrees] at hE hD ⊢
        exact hchild_le acc (by simp) i
      · have hlen2 : 2 ≤ (acc :: rest).length := by
          cases rest with
          | nil => exact absurd rfl hrest_nil
          | cons _ _ => simp
        have hc_ge : w0 ≤ c (foldTrees (acc :: rest) (List.cons_ne_nil _ _)) := hc_root hlen2
        have hsum_le : (rest.attach.map fun ⟨T, hT⟩ => treeEnergy w T (f T hT)).sum ≤
            (rest.attach.map fun ⟨T, hT⟩ => subtreeDefectSum c T (f T hT)).sum := by
          have hgen : ∀ (L' : List {x // x ∈ rest}),
              (L'.map fun p => treeEnergy w p.1 (f p.1 p.2)).sum ≤
              (L'.map fun p => subtreeDefectSum c p.1 (f p.1 p.2)).sum := by
            intro L'; induction L' with
            | nil => simp
            | cons a tl ih =>
              simp only [List.map_cons, List.sum_cons]
              exact add_le_add (hchild_le a.1 (by simp [a.2]) (f a.1 a.2)) ih
          exact hgen rest.attach
        have hsum_D_nn : 0 ≤ (chainD acc i0 : ℝ) + (rest.attach.map fun ⟨T, hT⟩ => (chainD T (f T hT) : ℝ)).sum := by
          refine add_nonneg (Nat.cast_nonneg _) ?_
          exact List.sum_nonneg (by intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨p, _, rfl⟩; exact Nat.cast_nonneg _)
        have hacc_le := hchild_le acc (by simp) i0
        rw [ite_eq_left hrest_nil] at hD
        have hterm_le : w0 * (chainD (foldTrees (acc :: rest) (List.cons_ne_nil _ _)) i : ℝ) ≤
            c (foldTrees (acc :: rest) (List.cons_ne_nil _ _)) *
              (chainD (foldTrees (acc :: rest) (List.cons_ne_nil _ _)) i : ℝ) :=
          mul_le_mul_of_nonneg_right hc_ge (Nat.cast_nonneg _)
        nlinarith [hE, hD, hsum_le, hsum_D_nn, hacc_le, hterm_le, hw0_pos]
    · simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.add_sub_cancel]
      exact hgeom

private lemma dyadic_tree_open_ind_bound (s0 s1 s2 J : ℕ) (hR_le : boxSide s0 s1 s2 ≤ 2 ^ J)
    {t : ℝ} (ht_pos : 0 < t) (muk : ℕ → ℝ) (hmuk_pos : ∀ k, 0 < muk k) :
    let w_u : MergeTree (ferroX (boxSide s0 s1 s2)) → ℝ := fun S => muk (dyadicLevelOpen s0 s1 s2 J S)
    let w_t : MergeTree (ferroX (boxSide s0 s1 s2)) → ℝ := fun S => t * w_u S
    let c_box : MergeTree (ferroX (boxSide s0 s1 s2)) → ℝ := fun S =>
      ∑ k ∈ Finset.range J, ∑ m : Fin 3 → Fin (2 ^ k),
        if S.leaves = dyBoxOpen s0 s1 s2 k (fun i => (m i).val) then muk k else 0
    ∀ (d k : ℕ) (hk : k + d = J) (m : Fin 3 → ℕ) (_hm : ∀ i, m i < 2 ^ k)
      (T : MergeTree (ferroX (boxSide s0 s1 s2))),
      buildDyadicTreeOpen s0 s1 s2 J hR_le d k hk m = some T →
      (∀ i : ChainIdx T, treeEnergy w_u T i ≤ subtreeDefectSum c_box T i) ∧
      treeGeomProd w_t T ≤ ∏ j ∈ Finset.Ico k J, (1 / (1 - Real.exp (-(t * muk j)))) ^ (7 * 8 ^ (j - k)) := by
  intro w_u w_t c_box
  have hw_t_pos : ∀ S, 0 < w_t S := fun S => mul_pos ht_pos (hmuk_pos _)
  have hc_box_nn : ∀ S, 0 ≤ c_box S := fun S =>
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun m _ => by
      split_ifs
      · exact (hmuk_pos k).le
      · exact le_rfl
  intro d; induction d with
  | zero =>
    intro k hk m _ T hT
    have hkeq : k = J := by omega
    subst k
    unfold buildDyadicTreeOpen at hT
    split_ifs at hT with hne
    have hT_eq : T = MergeTree.leaf hne.choose := Option.some.inj hT.symm
    subst hT_eq
    refine ⟨fun ⟨_, lbl⟩ => by cases lbl; simp [treeEnergy, treeEnergyLabel, subtreeDefectSum, subtreeDefectSumLabel], ?_⟩
    simp [treeGeomProd]
  | succ d ih =>
    intro k hk m hm T hT
    have hkJ : k < J := by omega
    unfold buildDyadicTreeOpen at hT
    dsimp only at hT
    set bs : List (Fin 3 → Fin 2) := (Finset.univ : Finset (Fin 3 → Fin 2)).toList
    set childList := bs.filterMap fun b =>
      buildDyadicTreeOpen s0 s1 s2 J hR_le d (k + 1) (by omega) (fun i => 2 * m i + (b i).val)
    split_ifs at hT with hne
    have hT_eq : T = foldTrees childList hne := Option.some.inj hT.symm
    subst hT_eq
    have hT_leaves : (foldTrees childList hne).leaves = dyBoxOpen s0 s1 s2 k m :=
      ((buildDyadicTreeOpen_spec s0 s1 s2 J hR_le (d + 1) k hk m).2 _
        (by unfold buildDyadicTreeOpen; simp [bs, childList, hne])).2
    have hchild_valid : ∀ C ∈ childList, C.Valid := by
      intro C hC; rw [List.mem_filterMap] at hC
      rcases hC with ⟨b, _, hb⟩
      exact ((buildDyadicTreeOpen_spec s0 s1 s2 J hR_le d (k + 1) (by omega) _).2 C hb).1
    have hchild_pw : childList.Pairwise (fun T₁ T₂ => Disjoint T₁.leaves T₂.leaves) := by
      have hnd : bs.Nodup := Finset.nodup_toList _
      have hfm : ∀ (L : List (Fin 3 → Fin 2)), L.Pairwise (· ≠ ·) →
          (L.filterMap fun b =>
            buildDyadicTreeOpen s0 s1 s2 J hR_le d (k + 1) (by omega) (fun i => 2 * m i + (b i).val)).Pairwise
            (fun T₁ T₂ => Disjoint T₁.leaves T₂.leaves) := by
        intro L hL; induction L with
        | nil => simp
        | cons b tl ihL =>
          rw [List.pairwise_cons] at hL
          simp only [List.filterMap_cons]
          cases hopt : buildDyadicTreeOpen s0 s1 s2 J hR_le d (k + 1) (by omega) (fun i => 2 * m i + (b i).val) with
          | none => exact ihL hL.2
          | some T₁ =>
            rw [List.pairwise_cons]
            refine ⟨fun T₂ hT₂ => ?_, ihL hL.2⟩
            rw [List.mem_filterMap] at hT₂
            rcases hT₂ with ⟨b₂, hb₂, hopt₂⟩
            have hne_b : b ≠ b₂ := hL.1 b₂ hb₂
            have hne_m : (fun i => 2 * m i + (b i).val) ≠ (fun i => 2 * m i + (b₂ i).val) := by
              intro h; apply hne_b; ext i; have := congr_fun h i; omega
            rw [((buildDyadicTreeOpen_spec s0 s1 s2 J hR_le d (k + 1) (by omega) _).2 T₁ hopt).2,
                ((buildDyadicTreeOpen_spec s0 s1 s2 J hR_le d (k + 1) (by omega) _).2 T₂ hopt₂).2]
            exact dyBoxOpen_disjoint hne_m
      exact hfm bs hnd
    have hchild_ih : ∀ C ∈ childList,
        (∀ i : ChainIdx C, treeEnergy w_u C i ≤ subtreeDefectSum c_box C i) ∧
        treeGeomProd w_t C ≤ ∏ j ∈ Finset.Ico (k + 1) J, (1 / (1 - Real.exp (-(t * muk j)))) ^ (7 * 8 ^ (j - (k + 1))) := by
      intro C hC; rw [List.mem_filterMap] at hC
      rcases hC with ⟨b, _, hb⟩
      exact ih (k + 1) (by omega) (fun i => 2 * m i + (b i).val)
        (fun i => by have := hm i; have := (b i).isLt; rw [pow_succ']; omega) C hb
    have hlevel_merge : ∀ S, (∃ A B, S = MergeTree.node A B ∧
        A.leaves ∪ B.leaves ⊆ (foldTrees childList hne).leaves ∧
        ¬ ∃ C ∈ childList, S.leaves ⊆ C.leaves) → dyadicLevelOpen s0 s1 s2 J S = k := by
      rintro S ⟨A, B, rfl, hsub, hnot⟩
      rw [hT_leaves] at hsub
      refine dyadicLevelOpen_eq_of_split hkJ m (MergeTree.node A B) hsub ?_
      rintro ⟨b, hb_sub⟩
      cases hopt : buildDyadicTreeOpen s0 s1 s2 J hR_le d (k + 1) (by omega) (fun i => 2 * m i + (b i).val) with
      | none =>
        have hemp := (buildDyadicTreeOpen_spec s0 s1 s2 J hR_le d (k + 1) (by omega) _).1 hopt
        rw [hemp] at hb_sub
        rcases mergeTree_leaves_nonempty A with ⟨x, hx⟩
        exact Finset.notMem_empty x (hb_sub (Finset.mem_union_left _ hx))
      | some C =>
        have hC_mem : C ∈ childList := List.mem_filterMap.mpr ⟨b, Finset.mem_toList.mpr (Finset.mem_univ b), hopt⟩
        have hC_leaves := ((buildDyadicTreeOpen_spec s0 s1 s2 J hR_le d (k + 1) (by omega) _).2 C hopt).2
        exact hnot ⟨C, hC_mem, hC_leaves.symm ▸ hb_sub⟩
    have hc_root : muk k ≤ c_box (foldTrees childList hne) := by
      dsimp only [c_box]
      let g : ℕ → ℝ := fun k' => ∑ m' : Fin 3 → Fin (2 ^ k'),
        if (foldTrees childList hne).leaves = dyBoxOpen s0 s1 s2 k' (fun i => (m' i).val) then muk k' else 0
      have h1 : g k ≤ ∑ k' ∈ Finset.range J, g k' :=
        Finset.single_le_sum (f := g) (fun k' _ => Finset.sum_nonneg fun m' _ => by
          split_ifs
          · exact (hmuk_pos k').le
          · exact le_rfl) (Finset.mem_range.mpr hkJ)
      have h2 : muk k ≤ g k := by
        dsimp only [g]
        let m0 : Fin 3 → Fin (2 ^ k) := fun i => ⟨m i, hm i⟩
        have hm0_val : (if (foldTrees childList hne).leaves = dyBoxOpen s0 s1 s2 k (fun i => (m0 i).val) then muk k else 0) = muk k := by
          rw [hT_leaves]; simp [m0]
        calc muk k = (if (foldTrees childList hne).leaves = dyBoxOpen s0 s1 s2 k (fun i => (m0 i).val) then muk k else 0) := hm0_val.symm
          _ ≤ ∑ m' : Fin 3 → Fin (2 ^ k),
                if (foldTrees childList hne).leaves = dyBoxOpen s0 s1 s2 k (fun i => (m' i).val) then muk k else 0 :=
              Finset.single_le_sum
                (f := fun m' : Fin 3 → Fin (2 ^ k) => if (foldTrees childList hne).leaves = dyBoxOpen s0 s1 s2 k (fun i => (m' i).val) then muk k else 0)
                (fun m' _ => by split_ifs; exact (hmuk_pos k).le; exact le_rfl) (Finset.mem_univ m0)
      exact h2.trans h1
    have hfold_u := foldTrees_energy_geom_defect' w_u c_box hc_box_nn (hmuk_pos k)
      childList hne hchild_valid hchild_pw
      (fun S hS => by dsimp only [w_u]; rw [hlevel_merge S hS])
      (fun C hC => (hchild_ih C hC).1)
      (fun _ => hc_root)
    have hfold_t := foldTrees_energy_geom_defect' w_t (fun S => t * c_box S)
      (fun S => mul_nonneg ht_pos.le (hc_box_nn S)) (mul_pos ht_pos (hmuk_pos k))
      childList hne hchild_valid hchild_pw
      (fun S hS => by dsimp only [w_t, w_u]; rw [hlevel_merge S hS])
      (fun C hC i => by
        have hscale_E : ∀ (X : MergeTree (ferroX (boxSide s0 s1 s2))) (idx : ChainIdx X),
            treeEnergy w_t X idx = t * treeEnergy w_u X idx := by
          intro X ⟨_, lbl⟩
          induction lbl with
          | leaf _ => simp [treeEnergy, treeEnergyLabel]
          | node _ _ _ ihA ihB => simp only [treeEnergy, treeEnergyLabel, w_t] at ihA ihB ⊢; linarith
        have hscale_D : ∀ (X : MergeTree (ferroX (boxSide s0 s1 s2))) (idx : ChainIdx X),
            subtreeDefectSum (fun S => t * c_box S) X idx = t * subtreeDefectSum c_box X idx := by
          intro X ⟨_, lbl⟩
          induction lbl with
          | leaf _ => simp [subtreeDefectSum, subtreeDefectSumLabel]
          | node _ _ _ ihA ihB => simp only [subtreeDefectSum, subtreeDefectSumLabel] at ihA ihB ⊢; linarith
        rw [hscale_E, hscale_D]
        exact mul_le_mul_of_nonneg_left ((hchild_ih C hC).1 i) ht_pos.le)
      (fun _ => mul_le_mul_of_nonneg_left hc_root ht_pos.le)
    refine ⟨hfold_u.1, ?_⟩
    rw [hfold_t.2]
    have hlen_le8 : childList.length ≤ 8 := by
      calc childList.length ≤ bs.length := List.length_filterMap_le _ _
        _ = (Finset.univ : Finset (Fin 3 → Fin 2)).card := Finset.length_toList _
        _ = 8 := by simp
    have hge1 : ∀ j, 1 ≤ 1 / (1 - Real.exp (-(t * muk j))) := by
      intro j
      have hpos : 0 < Real.exp (-(t * muk j)) := Real.exp_pos _
      have hlt1 : Real.exp (-(t * muk j)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos ht_pos (hmuk_pos j)))
      rw [le_div_iff₀ (by linarith)]; linarith
    set P_child : ℝ := ∏ j ∈ Finset.Ico (k + 1) J, (1 / (1 - Real.exp (-(t * muk j)))) ^ (7 * 8 ^ (j - (k + 1)))
    have hP_ge1 : 1 ≤ P_child :=
      Finset.prod_induction _ (fun x => 1 ≤ x)
        (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
        (fun j _ => one_le_pow₀ (hge1 j))
    have hprod_le : (childList.map (treeGeomProd w_t)).prod ≤ P_child ^ 8 := by
      have hlen_pow : (childList.map (treeGeomProd w_t)).prod ≤ P_child ^ childList.length := by
        have hgen : ∀ (L' : List (MergeTree (ferroX (boxSide s0 s1 s2)))),
            (∀ C ∈ L', treeGeomProd w_t C ≤ P_child) →
            (L'.map (treeGeomProd w_t)).prod ≤ P_child ^ L'.length := by
          intro L' hL'; induction L' with
          | nil => simp
          | cons a tl ihL =>
            simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
            have hnn : 0 ≤ (tl.map (treeGeomProd w_t)).prod :=
              List.prod_nonneg (by intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨C, _, rfl⟩; exact (treeGeomProd_pos w_t hw_t_pos C).le)
            exact mul_le_mul (hL' a (by simp)) (ihL fun C hC => hL' C (by simp [hC])) hnn (by linarith)
        exact hgen childList (fun C hC => (hchild_ih C hC).2)
      exact hlen_pow.trans (pow_le_pow_right₀ hP_ge1 hlen_le8)
    have hpow7 : (1 / (1 - Real.exp (-(t * muk k)))) ^ (childList.length - 1) ≤
        (1 / (1 - Real.exp (-(t * muk k)))) ^ 7 :=
      pow_le_pow_right₀ (hge1 k) (by omega)
    have hsplit_ico : ∏ j ∈ Finset.Ico k J, (1 / (1 - Real.exp (-(t * muk j)))) ^ (7 * 8 ^ (j - k)) =
        P_child ^ 8 * (1 / (1 - Real.exp (-(t * muk k)))) ^ 7 := by
      have hins : Finset.Ico k J = insert k (Finset.Ico (k + 1) J) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hins, Finset.prod_insert (by simp), Nat.sub_self, pow_zero, mul_one, mul_comm]
      congr 1
      dsimp only [P_child]
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      rw [← pow_mul]
      congr 1
      have hsub : j - k = (j - (k + 1)) + 1 := by omega
      rw [hsub, pow_succ]; ring
    rw [hsplit_ico]
    exact mul_le_mul hprod_le hpow7 (pow_nonneg (by linarith [hge1 k]) _)
      (by linarith [pow_nonneg (by linarith : (0 : ℝ) ≤ P_child) 8])

set_option maxHeartbeats 1200000 in
/-- Uniform open-box 2-color fixed-particle sector thermal trace bound at `t = r^2`:
for any open box `BoxPt s0 s1 s2` (`s0, s1, s2 ≥ 1`, `r = boxSide s0 s1 s2`) and any particle
number `p ≤ s0 * s1 * s2`,
`Tr_{S_p}(exp(-r^2 H_B^{(2)})) ≤ exp(ferroC)`. -/
theorem openBox_twoColor_exp_trace_le {s0 s1 s2 : ℕ}
    (hs0 : 1 ≤ s0) (hs1 : 1 ≤ s1) (hs2 : 1 ≤ s2)
    (p : ℕ) (hp : p ≤ Fintype.card (FerroPermCmp.BoxPt s0 s1 s2)) :
    (hermFunc
      (URep.evalAlg_isHermitian (twoColorSectorRep (FerroPermCmp.BoxPt s0 s1 s2) p hp)
        (openBoxLapAlg_symm s0 s1 s2))
      (fun x => Real.exp (-((boxSide s0 s1 s2 : ℝ) ^ 2) * x))).trace.re ≤
      Real.exp ferroC := by
  let B := FerroPermCmp.BoxPt s0 s1 s2
  let r := boxSide s0 s1 s2
  have hr1 : 1 ≤ r := le_trans hs0 (le_max_left _ _)
  let ρ := twoColorSectorRep B p hp
  let hH := URep.evalAlg_isHermitian ρ (openBoxLapAlg_symm s0 s1 s2)
  -- Case `r ≤ 1`: the box has a single vertex, so `dim ρ ≤ 2 ≤ exp ferroC`.
  by_cases hr_lt2 : r < 2
  · have hr_eq1 : r = 1 := by omega
    have hs_eq1 : s0 = 1 ∧ s1 = 1 ∧ s2 = 1 := by
      have h0 : s0 ≤ r := le_max_left _ _
      have h1 : s1 ≤ r := le_trans (le_max_left _ _) (le_max_right _ _)
      have h2 : s2 ≤ r := le_trans (le_max_right _ _) (le_max_right _ _)
      omega
    have hcardB : Fintype.card B = 1 := by
      simp [B, FerroPermCmp.BoxPt, hs_eq1.1, hs_eq1.2.1, hs_eq1.2.2]
    have hdim_le : ρ.dim ≤ 2 := by
      change Fintype.card (TwoColorSector B p) ≤ 2
      have hle : Fintype.card (TwoColorSector B p) ≤ Fintype.card (B → Bool) :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      simpa [Fintype.card_fun, hcardB] using hle
    have heig_nn : ∀ i : Fin ρ.dim, 0 ≤ hH.eigenvalues i := by
      intro i
      let v : EuclideanSpace ℂ (Fin ρ.dim) := hH.eigenvectorBasis i
      have hv_norm : ‖v‖ ^ 2 = 1 := by
        have := hH.eigenvectorBasis.orthonormal.1 i; rw [this]; norm_num
      have hq : (star v.ofLp ⬝ᵥ (URep.evalAlg ρ (openBoxLapAlg s0 s1 s2) *ᵥ v.ofLp)).re =
          hH.eigenvalues i := by
        rw [herm_quad_eq_sum_eigenvalues hH v]
        rw [Finset.sum_eq_single i]
        · have h1 : inner ℂ (hH.eigenvectorBasis i) v = 1 := by
            simpa [v] using (orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal) i i
          simp [h1]
        · intro j _ hj
          have h0 : inner ℂ (hH.eigenvectorBasis j) v = 0 := by
            simpa [v, hj] using (orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal) j i
          simp [h0]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← hq]
      exact evalAlg_graphLapAlg_quad_nonneg ρ _ v
    rw [hermFunc_trace_re]
    have hsum_le : ∑ i : Fin ρ.dim, Real.exp (-((r : ℝ) ^ 2) * hH.eigenvalues i) ≤ (ρ.dim : ℝ) := by
      calc ∑ i : Fin ρ.dim, Real.exp (-((r : ℝ) ^ 2) * hH.eigenvalues i)
          ≤ ∑ _ : Fin ρ.dim, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
              Real.exp_le_one_iff.mpr (by nlinarith [heig_nn i, sq_nonneg (r : ℝ)])
        _ = (ρ.dim : ℝ) := by simp
    have h2_le : (2 : ℝ) ≤ Real.exp ferroC := by
      have hf : (1 : ℝ) ≤ ferroC := by unfold ferroC; norm_num
      linarith [Real.add_one_le_exp ferroC]
    exact hsum_le.trans ((by exact_mod_cast hdim_le : (ρ.dim : ℝ) ≤ 2).trans h2_le)
  -- Main case: `2 ≤ r`. Embed `B` into `ferroX r` as `B0 = boxSet r 0 (sideVec s0 s1 s2)`.
  push Not at hr_lt2
  let l : ℕ := r
  let B0 : Finset (ferroX l) := boxSet l (fun _ => 0) (sideVec s0 s1 s2)
  have hs_le_r : ∀ i : Fin 3, sideVec s0 s1 s2 i ≤ r := by
    intro i; fin_cases i <;> simp [sideVec, r, boxSide]
  have hs_pos : ∀ i : Fin 3, 1 ≤ sideVec s0 s1 s2 i := by
    intro i; fin_cases i <;> simp [sideVec, hs0, hs1, hs2]
  haveI : NeZero (l + 3) := ⟨by omega⟩
  -- Equivalence `eB : B ≃ B0`
  let eB : B ≃ B0 :=
    { toFun := fun q => ⟨fun i =>
        if i = 0 then (q.1.1 : ZMod (l + 3))
        else if i = 1 then (q.2.1.1 : ZMod (l + 3))
        else (q.2.2.1 : ZMod (l + 3)), by
        simp only [B0, boxSet, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i; fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceEq, ↓reduceIte, sideVec, Nat.zero_le, true_and]
          rw [ZMod.val_natCast_of_lt (by have := q.1.isLt; have := hs_le_r 0; simp [sideVec] at this; omega)]
          exact q.1.isLt
        · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, sideVec, Nat.zero_le, true_and]
          rw [ZMod.val_natCast_of_lt (by have := q.2.1.isLt; have := hs_le_r 1; simp [sideVec] at this; omega)]
          exact q.2.1.isLt
        · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, sideVec, Nat.zero_le, true_and]
          rw [ZMod.val_natCast_of_lt (by have := q.2.2.isLt; have := hs_le_r 2; simp [sideVec] at this; omega)]
          exact q.2.2.isLt⟩
      invFun := fun x =>
        have hx := (Finset.mem_filter.mp x.2).2
        (⟨(x.1 0).val, (hx 0).2⟩, ⟨(x.1 1).val, (hx 1).2⟩, ⟨(x.1 2).val, (hx 2).2⟩)
      left_inv := fun ⟨a, b, c⟩ => by
        ext
        · dsimp only; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
          rw [ZMod.val_natCast_of_lt (by have := a.isLt; have := hs_le_r 0; simp [sideVec] at this; omega)]
        · dsimp only; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
          rw [ZMod.val_natCast_of_lt (by have := b.isLt; have := hs_le_r 1; simp [sideVec] at this; omega)]
        · dsimp only; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
          rw [ZMod.val_natCast_of_lt (by have := c.isLt; have := hs_le_r 2; simp [sideVec] at this; omega)]
      right_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext; funext i; fin_cases i <;> simp }
  -- Dyadic depth `J = Nat.clog 2 r ≥ 1`
  let J : ℕ := Nat.clog 2 r
  have hR_le : r ≤ 2 ^ J := Nat.le_pow_clog (by norm_num) r
  have hR_gt : 2 ^ (J - 1) < r := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < r)
  have hJ_ge1 : 1 ≤ J := by
    by_contra h0; push Not at h0
    have hJ0 : J = 0 := by omega
    rw [hJ0, pow_zero] at hR_le; omega
  have hpow_lt : ∀ k < J, 2 ^ k < r := fun k hk =>
    lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega : k ≤ J - 1)) hR_gt
  have hB0_ne : B0.Nonempty := ⟨(eB (⟨0, hs0⟩, ⟨0, hs1⟩, ⟨0, hs2⟩)).1, (eB _).2⟩
  have hT0_opt : ∃ T0, buildDyadicTreeOpen s0 s1 s2 J hR_le J 0 (by omega) (fun _ => 0) = some T0 := by
    cases hopt : buildDyadicTreeOpen s0 s1 s2 J hR_le J 0 (by omega) (fun _ => 0) with
    | none =>
      exfalso
      have hemp := (buildDyadicTreeOpen_spec s0 s1 s2 J hR_le J 0 (by omega) (fun _ => 0)).1 hopt
      rw [dyBoxOpen_zero] at hemp
      exact Finset.Nonempty.ne_empty hB0_ne hemp
    | some T0 => exact ⟨T0, rfl⟩
  rcases hT0_opt with ⟨T0, hT0_eq⟩
  obtain ⟨hT0_valid, hT0_leaves⟩ :=
    (buildDyadicTreeOpen_spec s0 s1 s2 J hR_le J 0 (by omega) (fun _ => 0)).2 T0 hT0_eq
  rw [dyBoxOpen_zero] at hT0_leaves
  -- Scale parameters at `t = r^2` (so `uk k = 2^(-k) ≤ 1` for all `k`!)
  let t : ℝ := (r : ℝ) ^ 2
  have ht_pos : 0 < t := sq_pos_of_pos (Nat.cast_pos.mpr (by omega))
  let lk : ℕ → ℝ := fun k => (r : ℝ) / ((2 : ℝ) ^ k)
  let uk : ℕ → ℝ := fun k => (1 : ℝ) / ((2 : ℝ) ^ k)
  let ak : ℕ → ℝ := fun k => (1 / 4 : ℝ) * uk k
  let muk : ℕ → ℝ := fun k => ak k / (96 * (lk k) ^ 2)
  have hlk_pos : ∀ k, 0 < lk k := fun k => div_pos (Nat.cast_pos.mpr (by omega)) (by positivity)
  have huk_pos : ∀ k, 0 < uk k := fun k => by positivity
  have huk_le1 : ∀ k, uk k ≤ 1 := fun k => by
    dsimp only [uk]; rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have hak_pos : ∀ k, 0 < ak k := fun k => mul_pos (by norm_num) (huk_pos k)
  have hmuk_pos : ∀ k, 0 < muk k := fun k => div_pos (hak_pos k) (by positivity)
  have hsum_ak : ∑ k ∈ Finset.range J, ak k ≤ 1 := by
    have hgeom : ∑ k ∈ Finset.range J, (1 / 2 : ℝ) ^ k ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have h1 : ((1 / 2 : ℝ) ^ J - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ J) := by ring
      have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ J := by positivity
      linarith
    have heq : ∑ k ∈ Finset.range J, ak k = (1 / 4 : ℝ) * ∑ k ∈ Finset.range J, (1 / 2 : ℝ) ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [ak, uk]; rw [div_pow, one_pow]
    linarith
  let w_u : MergeTree (ferroX l) → ℝ := fun S => muk (dyadicLevelOpen s0 s1 s2 J S)
  let w_t : MergeTree (ferroX l) → ℝ := fun S => t * w_u S
  let c_box : MergeTree (ferroX l) → ℝ := fun S =>
    ∑ k ∈ Finset.range J, ∑ m : Fin 3 → Fin (2 ^ k),
      if S.leaves = dyBoxOpen s0 s1 s2 k (fun i => (m i).val) then muk k else 0
  have hw_t_pos : ∀ S, 0 < w_t S := fun S => mul_pos ht_pos (hmuk_pos _)
  have hc_box_nn : ∀ S, 0 ≤ c_box S := fun S =>
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun m _ => by
      split_ifs; exact (hmuk_pos k).le; exact le_rfl
  obtain ⟨hT0_energy, hT0_geom⟩ :=
    dyadic_tree_open_ind_bound s0 s1 s2 J hR_le ht_pos muk hmuk_pos J 0 (by omega)
      (fun _ => 0) (fun _ => by simp) T0 hT0_eq
  -- Transport `TwoColorSector B p ≃ TwoColorSector T0.leaves p`
  let eB_T : B ≃ T0.leaves := eB.trans (Equiv.subtypeEquivRight fun x => by rw [hT0_leaves])
  let eSec : TwoColorSector B p ≃ TwoColorSector T0.leaves p :=
    { toFun := fun η => ⟨fun x => η.1 (eB_T.symm x), by
        refine Eq.trans ?_ η.2
        refine Finset.card_bij (fun x _ => eB_T.symm x) ?_ ?_ ?_
        · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx
        · intro x₁ _ x₂ _ h; exact eB_T.symm.injective h
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          exact ⟨eB_T y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hy]⟩, by simp⟩⟩
      invFun := fun η => ⟨fun y => η.1 (eB_T y), by
        refine Eq.trans ?_ η.2
        refine Finset.card_bij (fun y _ => eB_T y) ?_ ?_ ?_
        · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hy
        · intro y₁ _ y₂ _ h; exact eB_T.injective h
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact ⟨eB_T.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hx]⟩, by simp⟩⟩
      left_inv := fun ⟨η, _⟩ => Subtype.ext (funext fun y => by simp)
      right_inv := fun ⟨η, _⟩ => Subtype.ext (funext fun x => by simp) }
  -- Define the real symmetric sector Hamiltonian `H_real` on `TwoColorSector T0.leaves p`
  let H_real : Matrix (TwoColorSector T0.leaves p) (TwoColorSector T0.leaves p) ℝ :=
    ∑ e ∈ boxEdges l (fun _ => 0) (sideVec s0 s1 s2),
      if he : e ∈ boxEdges l (fun _ => 0) (sideVec s0 s1 s2) then
        (1 / 2 : ℝ) • ((1 : Matrix (TwoColorSector T0.leaves p) (TwoColorSector T0.leaves p) ℝ) -
          Matrix.of fun η ζ =>
            if ζ.1 = η.1 ∘ Equiv.swap
                ⟨e.1, hT0_leaves.symm ▸ (boxEdges_subset_endpoints (fun i => by have := hs_le_r i; omega) he).1⟩
                ⟨ferroTip e, hT0_leaves.symm ▸ (boxEdges_subset_endpoints (fun i => by have := hs_le_r i; omega) he).2⟩
            then 1 else 0)
      else 0
  have hH_real_herm : H_real.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp only [H_real]
    rw [Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    simp only [he, ↓reduceDIte]
    rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one]
    congr 2; ext η ζ
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    set x : T0.leaves := ⟨e.1, hT0_leaves.symm ▸ (boxEdges_subset_endpoints (fun i => by have := hs_le_r i; omega) he).1⟩
    set y : T0.leaves := ⟨ferroTip e, hT0_leaves.symm ▸ (boxEdges_subset_endpoints (fun i => by have := hs_le_r i; omega) he).2⟩
    have hiff : η.1 = ζ.1 ∘ Equiv.swap x y ↔ ζ.1 = η.1 ∘ Equiv.swap x y := by
      constructor <;> intro h <;> ext z <;> rw [h] <;> simp [Function.comp]
    simp [hiff]
  -- Step 1: Complex `evalAlg ρ (openBoxLapAlg s0 s1 s2)` has the exact same exponential trace as `H_real`
  have htrace_eq :
      (hermFunc hH (fun x => Real.exp (-t * x))).trace.re =
        ∑ j : TwoColorSector T0.leaves p, Real.exp (-t * hH_real_herm.eigenvalues j) := by
    let eIdx : Fin ρ.dim ≃ TwoColorSector T0.leaves p :=
      (twoColorSectorEquiv B p hp).trans eSec
    have hmat_eq : ∀ (i j : Fin ρ.dim),
        URep.evalAlg ρ (openBoxLapAlg s0 s1 s2) i j = (H_real (eIdx i) (eIdx j) : ℂ) := by
      intro i j
      rw [openBoxLapAlg, evalAlg_graphLapAlg]
      simp only [H_real, Matrix.sum_apply, Complex.ofReal_sum]
      -- Bijection between `BoxEdge s0 s1 s2` and `boxEdges l 0 (sideVec s0 s1 s2)`
      let fE : BoxEdge s0 s1 s2 → ferroE l := fun e => ((eB e.1.1).1, e.1.2)
      refine Finset.sum_bij (fun e _ => fE e) ?_ ?_ ?_ ?_
      · intro e _
        simp only [fE, boxEdges, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨(eB e.1.1).2, ?_⟩
        rcases e with ⟨⟨⟨a, b, c⟩, d⟩, hd0, hd1, hd2⟩
        fin_cases d
        · have hlt := hd0 rfl
          simp only [Fin.zero_eta, Fin.isValue, eB, Equiv.coe_fn_mk, ↓reduceIte, sideVec]
          rw [ZMod.val_natCast_of_lt (by have := a.isLt; have := hs_le_r 0; simp [sideVec] at this; omega)]
          exact hlt
        · have hlt := hd1 rfl
          simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, eB, Equiv.coe_fn_mk, ↓reduceIte, sideVec]
          rw [ZMod.val_natCast_of_lt (by have := b.isLt; have := hs_le_r 1; simp [sideVec] at this; omega)]
          exact hlt
        · have hlt := hd2 rfl
          simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, eB, Equiv.coe_fn_mk, ↓reduceIte, sideVec]
          rw [ZMod.val_natCast_of_lt (by have := c.isLt; have := hs_le_r 2; simp [sideVec] at this; omega)]
          exact hlt
      · intro e₁ _ e₂ _ heq
        have h1 : (eB e₁.1.1).1 = (eB e₂.1.1).1 := congr_arg (fun p : ferroE l => p.1) heq
        have h2 : e₁.1.2 = e₂.1.2 := congr_arg (fun p : ferroE l => p.2) heq
        exact Subtype.ext (Prod.ext (eB.injective (Subtype.ext h1)) h2)
      · intro e he
        simp only [boxEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
        let pB : B := eB.symm ⟨e.1, he.1⟩
        have hp_ok : (e.2 = 0 → pB.1.1 + 1 < s0) ∧
            (e.2 = 1 → pB.2.1.1 + 1 < s1) ∧ (e.2 = 2 → pB.2.2.1 + 1 < s2) := by
          refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_⟩
          · rw [h0] at he; exact he.2
          · rw [h1] at he; exact he.2
          · rw [h2] at he; exact he.2
        refine ⟨⟨(pB, e.2), hp_ok⟩, Finset.mem_univ _, ?_⟩
        simp only [fE, pB, eB.apply_symm_apply]
      · intro e _
        have hhe : fE e ∈ boxEdges l (fun _ => 0) (sideVec s0 s1 s2) := by
          simp only [fE, boxEdges, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨(eB e.1.1).2, ?_⟩
          rcases e with ⟨⟨⟨a, b, c⟩, d⟩, hd0, hd1, hd2⟩
          fin_cases d
          · have hlt := hd0 rfl
            simp only [Fin.zero_eta, Fin.isValue, eB, Equiv.coe_fn_mk, ↓reduceIte, sideVec]
            rw [ZMod.val_natCast_of_lt (by have := a.isLt; have := hs_le_r 0; simp [sideVec] at this; omega)]
            exact hlt
          · have hlt := hd1 rfl
            simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, eB, Equiv.coe_fn_mk, ↓reduceIte, sideVec]
            rw [ZMod.val_natCast_of_lt (by have := b.isLt; have := hs_le_r 1; simp [sideVec] at this; omega)]
            exact hlt
          · have hlt := hd2 rfl
            simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, eB, Equiv.coe_fn_mk, ↓reduceIte, sideVec]
            rw [ZMod.val_natCast_of_lt (by have := c.isLt; have := hs_le_r 2; simp [sideVec] at this; omega)]
            exact hlt
        simp only [hhe, ↓reduceDIte, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
          Matrix.of_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sub]
        congr 1
        have h1 : (if i = j then (1 : ℂ) else 0) = ((if eIdx i = eIdx j then (1 : ℝ) else 0 : ℝ) : ℂ) := by
          by_cases hij : i = j <;> simp [hij, eIdx.injective.eq_iff]
        rw [h1]; congr 1
        rw [twoColorSectorRep_mat_apply]
        have htip : ferroTip (fE e) = (eB (boxEdgeEnds e).2).1 := by
          rcases e with ⟨⟨⟨a, b, c⟩, d⟩, hd0, hd1, hd2⟩
          fin_cases d
          · ext k; fin_cases k <;> simp [ferroTip, fE, eB, boxEdgeEnds]
          · ext k; fin_cases k <;> simp [ferroTip, fE, eB, boxEdgeEnds]
          · ext k; fin_cases k <;> simp [ferroTip, fE, eB, boxEdgeEnds]
        have hsrc : (fE e).1 = (eB (boxEdgeEnds e).1).1 := by
          rcases e with ⟨⟨⟨a, b, c⟩, d⟩, hd0, hd1, hd2⟩
          fin_cases d <;> simp [fE, boxEdgeEnds]
        have hsw_iff : (twoColorSectorEquiv B p hp j).1 =
            (twoColorSectorEquiv B p hp i).1 ∘ ⇑(Equiv.swap (boxEdgeEnds e).1 (boxEdgeEnds e).2) ↔
            (eIdx j).1 = (eIdx i).1 ∘ ⇑(Equiv.swap
              ⟨(fE e).1, hT0_leaves.symm ▸ (boxEdges_subset_endpoints (fun i' => by have := hs_le_r i'; omega) hhe).1⟩
              ⟨ferroTip (fE e), hT0_leaves.symm ▸ (boxEdges_subset_endpoints (fun i' => by have := hs_le_r i'; omega) hhe).2⟩) := by
          constructor
          · intro h; ext x
            have h1' := congr_fun h (eB_T.symm x)
            simp only [eIdx, Equiv.trans_apply, eSec, Equiv.coe_fn_mk, Function.comp_apply] at h1' ⊢
            rw [h1']; congr 1
            have he1 : (⟨(fE e).1, hT0_leaves.symm ▸ (boxEdges_subset_endpoints (fun i' => by have := hs_le_r i'; omega) hhe).1⟩ : T0.leaves) =
                eB_T (boxEdgeEnds e).1 := Subtype.ext hsrc
            have he2 : (⟨ferroTip (fE e), hT0_leaves.symm ▸ (boxEdges_subset_endpoints (fun i' => by have := hs_le_r i'; omega) hhe).2⟩ : T0.leaves) =
                eB_T (boxEdgeEnds e).2 := Subtype.ext htip
            rw [he1, he2]
            by_cases hx1 : x = eB_T (boxEdgeEnds e).1
            · subst hx1; simp
            · by_cases hx2 : x = eB_T (boxEdgeEnds e).2
              · subst hx2; simp
              · have hs1' : eB_T.symm x ≠ (boxEdgeEnds e).1 := fun h => hx1 (by rw [← h, eB_T.apply_symm_apply])
                have hs2' : eB_T.symm x ≠ (boxEdgeEnds e).2 := fun h => hx2 (by rw [← h, eB_T.apply_symm_apply])
                simp [Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne hs1' hs2']
          · intro h; ext y
            have h1' := congr_fun h (eB_T y)
            simp only [eIdx, Equiv.trans_apply, eSec, Equiv.coe_fn_mk, Function.comp_apply,
              eB_T.symm_apply_apply] at h1' ⊢
            rw [h1']; congr 1
            have he1 : (⟨(fE e).1, hT0_leaves.symm ▸ (boxEdges_subset_endpoints (fun i' => by have := hs_le_r i'; omega) hhe).1⟩ : T0.leaves) =
                eB_T (boxEdgeEnds e).1 := Subtype.ext hsrc
            have he2 : (⟨ferroTip (fE e), hT0_leaves.symm ▸ (boxEdges_subset_endpoints (fun i' => by have := hs_le_r i'; omega) hhe).2⟩ : T0.leaves) =
                eB_T (boxEdgeEnds e).2 := Subtype.ext htip
            rw [he1, he2]
            by_cases hy1 : y = (boxEdgeEnds e).1
            · subst hy1; simp
            · by_cases hy2 : y = (boxEdgeEnds e).2
              · subst hy2; simp
              · have hs1' : eB_T y ≠ eB_T (boxEdgeEnds e).1 := fun h => hy1 (eB_T.injective h)
                have hs2' : eB_T y ≠ eB_T (boxEdgeEnds e).2 := fun h => hy2 (eB_T.injective h)
                simp [Equiv.swap_apply_of_ne_of_ne hy1 hy2, Equiv.swap_apply_of_ne_of_ne hs1' hs2']
        by_cases hc : (twoColorSectorEquiv B p hp j).1 =
            (twoColorSectorEquiv B p hp i).1 ∘ ⇑(Equiv.swap (boxEdgeEnds e).1 (boxEdgeEnds e).2)
        · simp [hc, hsw_iff.mp hc]
        · have hc' : ¬ _ := fun h => hc (hsw_iff.mpr h)
          simp [hc, hc']
    -- Complexify the real eigenbasis of `H_real` to get an eigenbasis of `evalAlg ρ (openBoxLapAlg s0 s1 s2)`
    let bVec : TwoColorSector T0.leaves p → EuclideanSpace ℂ (Fin ρ.dim) :=
      fun j => WithLp.toLp 2 (fun i => ((hH_real_herm.eigenvectorBasis j).ofLp (eIdx i) : ℂ))
    have horthC : Orthonormal ℂ bVec := by
      rw [orthonormal_iff_ite]
      intro j₁ j₂
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      change ∑ i : Fin ρ.dim,
          star ((hH_real_herm.eigenvectorBasis j₁).ofLp (eIdx i) : ℂ) *
            ((hH_real_herm.eigenvectorBasis j₂).ofLp (eIdx i) : ℂ) = _
      have hre : ∑ i : Fin ρ.dim,
            star ((hH_real_herm.eigenvectorBasis j₁).ofLp (eIdx i) : ℂ) *
              ((hH_real_herm.eigenvectorBasis j₂).ofLp (eIdx i) : ℂ) =
          (((∑ η : TwoColorSector T0.leaves p,
              (hH_real_herm.eigenvectorBasis j₁).ofLp η *
                (hH_real_herm.eigenvectorBasis j₂).ofLp η : ℝ)) : ℂ) := by
        rw [Complex.ofReal_sum, ← Fintype.sum_equiv eIdx _ _ (fun _ => rfl)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
      rw [hre]
      have ho := (orthonormal_iff_ite.mp hH_real_herm.eigenvectorBasis.orthonormal) j₁ j₂
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at ho
      have hdot : ∑ η : TwoColorSector T0.leaves p,
          (hH_real_herm.eigenvectorBasis j₁).ofLp η *
            (hH_real_herm.eigenvectorBasis j₂).ofLp η = if j₁ = j₂ then 1 else 0 := by
        simpa [dotProduct, star_trivial] using ho
      rw [hdot]; split_ifs <;> simp
    let bC : OrthonormalBasis (TwoColorSector T0.leaves p) ℂ (EuclideanSpace ℂ (Fin ρ.dim)) :=
      OrthonormalBasis.mkOfOrthogonalEqBot horthC (by
        rw [Submodule.orthogonal_eq_bot_iff]
        have hd : Module.finrank ℂ (Submodule.span ℂ (Set.range bVec)) =
            Module.finrank ℂ (EuclideanSpace ℂ (Fin ρ.dim)) := by
          rw [finrank_span_eq_card horthC.linearIndependent, ← Fintype.card_congr eIdx]; simp
        exact Submodule.eq_top_of_finrank_eq hd)
    have heigC : ∀ j : TwoColorSector T0.leaves p,
        URep.evalAlg ρ (openBoxLapAlg s0 s1 s2) *ᵥ (bC j).ofLp =
          (hH_real_herm.eigenvalues j : ℂ) • (bC j).ofLp := by
      intro j
      have hbj : bC j = bVec j := by simp only [bC, OrthonormalBasis.mkOfOrthogonalEqBot, OrthonormalBasis.coe_mk]
      rw [hbj]
      ext i
      simp only [Matrix.mulVec, dotProduct, bVec, WithLp.ofLp_toLp, Pi.smul_apply, smul_eq_mul]
      simp_rw [hmat_eq i]
      rw [Fintype.sum_equiv eIdx
        (fun k => (H_real (eIdx i) (eIdx k) : ℂ) * ((hH_real_herm.eigenvectorBasis j).ofLp (eIdx k) : ℂ))
        (fun η => (H_real (eIdx i) η : ℂ) * ((hH_real_herm.eigenvectorBasis j).ofLp η : ℂ))
        (fun _ => rfl)]
      have hreal_ev := congr_fun (hH_real_herm.mulVec_eigenvectorBasis j) (eIdx i)
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hreal_ev
      have hcast := congr_arg (fun x : ℝ => (x : ℂ)) hreal_ev
      simpa [Complex.ofReal_sum, Complex.ofReal_mul] using hcast
    -- Use the unitary change-of-basis matrix from `bC` to express `hermFunc` trace!
    let U : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ :=
      Matrix.of fun i k => (bC (eIdx k)).ofLp i
    have hU1 : Uᴴ * U = 1 := by
      ext k₁ k₂
      simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
      have ho := (orthonormal_iff_ite.mp bC.orthonormal) (eIdx k₁) (eIdx k₂)
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at ho
      simpa [dotProduct, eIdx.injective.eq_iff] using ho
    have hU2 : U * Uᴴ = 1 := mul_eq_one_comm.mp hU1
    have hdiag : Uᴴ * URep.evalAlg ρ (openBoxLapAlg s0 s1 s2) * U =
        Matrix.diagonal (fun k => (hH_real_herm.eigenvalues (eIdx k) : ℂ)) := by
      ext k₁ k₂
      simp only [Matrix.mul_apply, Matrix.diagonal_apply]
      have hcol : ∀ i : Fin ρ.dim,
          ∑ a : Fin ρ.dim, URep.evalAlg ρ (openBoxLapAlg s0 s1 s2) i a * U a k₂ =
            (hH_real_herm.eigenvalues (eIdx k₂) : ℂ) * U i k₂ := by
        intro i
        have h1 := congr_fun (heigC (eIdx k₂)) i
        simpa [Matrix.mulVec, dotProduct, U, Pi.smul_apply, smul_eq_mul] using h1
      calc ∑ a : Fin ρ.dim, (Uᴴ * URep.evalAlg ρ (openBoxLapAlg s0 s1 s2)) k₁ a * U a k₂
          = ∑ i : Fin ρ.dim, Uᴴ k₁ i *
              ∑ a : Fin ρ.dim, URep.evalAlg ρ (openBoxLapAlg s0 s1 s2) i a * U a k₂ := by
              simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
              exact Finset.sum_comm
        _ = (hH_real_herm.eigenvalues (eIdx k₂) : ℂ) * ∑ i : Fin ρ.dim, Uᴴ k₁ i * U i k₂ := by
              simp_rw [hcol]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = (hH_real_herm.eigenvalues (eIdx k₂) : ℂ) * (if k₁ = k₂ then 1 else 0) := by
              have h1 := congrArg (fun M : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ => M k₁ k₂) hU1
              have h2 : ∑ i : Fin ρ.dim, Uᴴ k₁ i * U i k₂ = if k₁ = k₂ then 1 else 0 := by
                simpa [Matrix.mul_apply, Matrix.one_apply] using h1
              rw [h2]
        _ = if k₁ = k₂ then (hH_real_herm.eigenvalues (eIdx k₁) : ℂ) else 0 := by
              by_cases h : k₁ = k₂ <;> simp [h]
    have hexp_eq : hermFunc hH (fun x => Real.exp (-t * x)) =
        U * Matrix.diagonal (fun k => ((Real.exp (-t * hH_real_herm.eigenvalues (eIdx k)) : ℝ) : ℂ)) * Uᴴ := by
      rw [hermFunc_exp]
      let u : (Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)ˣ := ⟨U, Uᴴ, hU2, hU1⟩
      have hA_eq : (-t : ℂ) • URep.evalAlg ρ (openBoxLapAlg s0 s1 s2) =
          U * Matrix.diagonal (fun k => ((-t * hH_real_herm.eigenvalues (eIdx k) : ℝ) : ℂ)) * Uᴴ := by
        have h1 : URep.evalAlg ρ (openBoxLapAlg s0 s1 s2) =
            U * Matrix.diagonal (fun k => (hH_real_herm.eigenvalues (eIdx k) : ℂ)) * Uᴴ := by
          rw [← hdiag]
          simp only [Matrix.mul_assoc, hU2, Matrix.mul_one]
          rw [← Matrix.mul_assoc U, hU2, Matrix.one_mul]
        rw [h1, ← Matrix.smul_mul, ← Matrix.mul_smul]
        congr 2; ext i j; by_cases h : i = j <;> simp [h]
      have hA_u : (-t : ℂ) • URep.evalAlg ρ (openBoxLapAlg s0 s1 s2) =
          (u : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) *
            Matrix.diagonal (fun k => ((-t * hH_real_herm.eigenvalues (eIdx k) : ℝ) : ℂ)) *
            ((u⁻¹ : (Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)ˣ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) := hA_eq
      rw [hA_u, Matrix.exp_units_conj u, Matrix.exp_diagonal]
      congr 2; ext i j; by_cases h : i = j
      · subst h; simp [Complex.ofReal_exp, Complex.exp_eq_exp_ℂ]
      · simp [h]
    rw [hexp_eq, Matrix.trace_mul_cycle, hU1, Matrix.one_mul, Matrix.trace_diagonal,
      Complex.re_sum]
    simp_rw [Complex.ofReal_re]
    exact Fintype.sum_equiv eIdx _ _ (fun _ => rfl)
  -- Step 2: Quadratic form domination on `TwoColorSector T0.leaves p` via `box_casimir_le`
  let b_sec := sectorTreeBasis T0 hT0_valid p
  have hquad_dom : ∀ u : EuclideanSpace ℝ (TwoColorSector T0.leaves p),
      ∑ idx : {idx : BasisIdx T0 // chainD T0 idx.1 + idx.2.val = p},
        treeEnergy w_u T0 idx.1.1 * (inner ℝ (b_sec idx) u) ^ 2 ≤
        dotProduct u.ofLp (H_real *ᵥ u.ofLp) := by
    intro u
    let u_ext : EuclideanSpace ℝ (T0.leaves → Bool) :=
      WithLp.toLp 2 (fun η =>
        if h : (Finset.univ.filter fun x : T0.leaves => η x = false).card = p then
          u.ofLp ⟨η, h⟩
        else 0)
    -- Match inner products with `treeOrthonormalBasis T0 hT0_valid`
    have hsum_inner :
        ∑ idx : {idx : BasisIdx T0 // chainD T0 idx.1 + idx.2.val = p},
          treeEnergy w_u T0 idx.1.1 * (inner ℝ (b_sec idx) u) ^ 2 =
        ∑ idx : BasisIdx T0,
          treeEnergy w_u T0 idx.1 * (inner ℝ (treeOrthonormalBasis T0 hT0_valid idx) u_ext) ^ 2 := by
      have hterm_eq : ∀ idx : {idx : BasisIdx T0 // chainD T0 idx.1 + idx.2.val = p},
          inner ℝ (b_sec idx) u = inner ℝ (treeOrthonormalBasis T0 hT0_valid idx.1) u_ext := by
        intro idx
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        have hbi : (b_sec idx).ofLp = fun η => treeBasisVec T0 hT0_valid idx.1 η.1 := by
          simp [b_sec, sectorTreeBasis, OrthonormalBasis.mkOfOrthogonalEqBot]
        have hti : (treeOrthonormalBasis T0 hT0_valid idx.1).ofLp = treeBasisVec T0 hT0_valid idx.1 := by
          simp [treeOrthonormalBasis]
        rw [hbi, hti]
        simp only [dotProduct, star_trivial]
        symm
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun η : T0.leaves → Bool =>
            (Finset.univ.filter fun x : T0.leaves => η x = false).card = p))]
        · refine (Finset.sum_bij (fun (η : TwoColorSector T0.leaves p) _ => η.1)
            (fun η _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, η.2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun η hη => ⟨⟨η, (Finset.mem_filter.mp hη).2⟩, Finset.mem_univ _, rfl⟩)
            (fun η _ => by simp only [u_ext, η.2, ↓reduceDIte])).symm
        · intro η _ hnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          simp only [u_ext, hnot, ↓reduceDIte, zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun idx : BasisIdx T0 =>
          chainD T0 idx.1 + idx.2.val = p))]
      · refine Finset.sum_bij (fun (idx : {idx : BasisIdx T0 // chainD T0 idx.1 + idx.2.val = p}) _ => idx.1)
          (fun idx _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, idx.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun idx hidx => ⟨⟨idx, (Finset.mem_filter.mp hidx).2⟩, Finset.mem_univ _, rfl⟩)
          (fun idx _ => by rw [hterm_eq idx])
      · intro idx _ hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        have h0 : inner ℝ (treeOrthonormalBasis T0 hT0_valid idx) u_ext = 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
          simp only [dotProduct, star_trivial, treeOrthonormalBasis, OrthonormalBasis.coe_mk,
            WithLp.ofLp_toLp]
          refine Finset.sum_eq_zero fun η _ => ?_
          by_cases hη : (Finset.univ.filter fun x : T0.leaves => η x = false).card = p
          · rw [treeBasisVec_support_falseCount T0 hT0_valid idx η (by omega), zero_mul]
          · simp only [u_ext, hη, ↓reduceDIte, mul_zero]
        rw [h0]; ring
    rw [hsum_inner]
    have hstep1 : ∑ idx : BasisIdx T0,
          treeEnergy w_u T0 idx.1 * (inner ℝ (treeOrthonormalBasis T0 hT0_valid idx) u_ext) ^ 2 ≤
        dotProduct u_ext.ofLp (weightedCasimirOp c_box T0 (Finset.Subset.refl _) u_ext.ofLp) :=
      (Finset.sum_le_sum fun idx _ =>
        mul_le_mul_of_nonneg_right (hT0_energy idx.1) (sq_nonneg _)).trans
        (subtreeDefectSum_le_weightedCasimirQuad c_box hc_box_nn T0 hT0_valid u_ext)
    -- Extend `u_ext` to `F : (ferroX l → Bool) → ℝ` by requiring `η z = true` for all `z ∉ T0.leaves`!
    let F : (ferroX l → Bool) → ℝ := fun η =>
      if ∀ z : ferroX l, z ∉ T0.leaves → η z = true then
        u_ext.ofLp (fun x : T0.leaves => η x.1)
      else 0
    have hedge_F : ∀ (x y : T0.leaves),
        dotProduct F ((edgeH x.1 y.1).mulVec F) =
          (1 / 4 : ℝ) * ∑ η : T0.leaves → Bool,
            (u_ext.ofLp η - u_ext.ofLp (η ∘ Equiv.swap x y)) ^ 2 := by
      intro x y
      rw [edgeH_quad_eq]
      congr 1
      let S_true : Finset (ferroX l → Bool) :=
        Finset.univ.filter fun η : ferroX l → Bool => ∀ z : ferroX l, z ∉ T0.leaves → η z = true
      have hsw_pres : ∀ (η : ferroX l → Bool),
          (∀ z : ferroX l, z ∉ T0.leaves → (η ∘ Equiv.swap x.1 y.1) z = true) ↔
          (∀ z : ferroX l, z ∉ T0.leaves → η z = true) := by
        intro η
        refine forall₂_congr fun z hz => ?_
        have hzx : z ≠ x.1 := fun h => hz (h ▸ x.2)
        have hzy : z ≠ y.1 := fun h => hz (h ▸ y.2)
        simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hzx hzy]
      rw [← Finset.sum_subset (Finset.subset_univ S_true)]
      · refine Finset.sum_bij (fun η _ (z : T0.leaves) => η z.1) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro η₁ h₁ η₂ h₂ heq
          have h1' := (Finset.mem_filter.mp h₁).2
          have h2' := (Finset.mem_filter.mp h₂).2
          funext z
          by_cases hz : z ∈ T0.leaves
          · exact congr_fun heq ⟨z, hz⟩
          · rw [h1' z hz, h2' z hz]
        · intro θ _
          let η : ferroX l → Bool := fun z => if hz : z ∈ T0.leaves then θ ⟨z, hz⟩ else true
          refine ⟨η, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz => by simp [η, hz]⟩,
            funext fun z => by simp [η, z.2]⟩
        · intro η hη
          have h1' := (Finset.mem_filter.mp hη).2
          have h2' : ∀ z : ferroX l, z ∉ T0.leaves → (η ∘ ⇑(Equiv.swap x.1 y.1)) z = true :=
            (hsw_pres η).mpr h1'
          dsimp only [F]
          rw [ite_eq_left_iff.mpr (fun h => absurd h1' h),
            ite_eq_left_iff.mpr (fun h => absurd h2' h)]
          have harg : (fun z : T0.leaves => (η ∘ ⇑(Equiv.swap x.1 y.1)) z.1) =
              (fun z : T0.leaves => η z.1) ∘ ⇑(Equiv.swap x y) := by
            funext z
            simp only [Function.comp_apply]
            by_cases hzx : z = x
            · subst hzx; simp
            · by_cases hzy : z = y
              · subst hzy; simp
              · have h1'' : z.1 ≠ x.1 := fun h => hzx (Subtype.ext h)
                have h2'' : z.1 ≠ y.1 := fun h => hzy (Subtype.ext h)
                simp [Equiv.swap_apply_of_ne_of_ne h1'' h2'', Equiv.swap_apply_of_ne_of_ne hzx hzy]
          rw [harg]
      · intro η _ hnot
        simp only [S_true, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        have hnot2 : ¬ (∀ z : ferroX l, z ∉ T0.leaves → (η ∘ ⇑(Equiv.swap x.1 y.1)) z = true) :=
          fun h => hnot ((hsw_pres η).mp h)
        dsimp only [F]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnot),
          ite_eq_right_iff.mpr (fun h => absurd h hnot2)]
        ring
    have hsub_cas : ∀ (S : Finset (ferroX l)) (hS : S ⊆ T0.leaves),
        dotProduct u_ext.ofLp (casimirSub hS u_ext.ofLp) =
          (1 / 2 : ℝ) * ∑ x ∈ S, ∑ y ∈ S, dotProduct F ((edgeH x y).mulVec F) := by
      intro S hS
      have hquad : ∀ x y : S,
          ∑ η : T0.leaves → Bool, u_ext.ofLp η *
            (u_ext.ofLp η - u_ext.ofLp (η ∘ Equiv.swap ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩)) =
          2 * dotProduct F ((edgeH x.1 y.1).mulVec F) := by
        intro x y
        rw [hedge_F ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩]
        have hsq : ∑ η : T0.leaves → Bool,
              u_ext.ofLp (η ∘ Equiv.swap ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩) ^ 2 =
            ∑ η : T0.leaves → Bool, u_ext.ofLp η ^ 2 := by
          let ψ : (T0.leaves → Bool) ≃ (T0.leaves → Bool) :=
            { toFun := fun η => η ∘ Equiv.swap ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩
              invFun := fun η => η ∘ Equiv.swap ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩
              left_inv := fun η => by ext z; simp
              right_inv := fun η => by ext z; simp }
          exact Fintype.sum_equiv ψ _ _ (fun _ => rfl)
        have hexp : ∑ η : T0.leaves → Bool,
              (u_ext.ofLp η - u_ext.ofLp (η ∘ Equiv.swap ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩)) ^ 2 =
            2 * ∑ η : T0.leaves → Bool, u_ext.ofLp η *
              (u_ext.ofLp η - u_ext.ofLp (η ∘ Equiv.swap ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩)) := by
          have hA : ∀ η : T0.leaves → Bool,
              (u_ext.ofLp η - u_ext.ofLp (η ∘ Equiv.swap ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩)) ^ 2 =
              u_ext.ofLp η ^ 2 + u_ext.ofLp (η ∘ Equiv.swap ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩) ^ 2 -
              2 * (u_ext.ofLp η * u_ext.ofLp (η ∘ Equiv.swap ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩)) := fun _ => by ring
          have hB : ∀ η : T0.leaves → Bool,
              u_ext.ofLp η * (u_ext.ofLp η - u_ext.ofLp (η ∘ Equiv.swap ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩)) =
              u_ext.ofLp η ^ 2 - u_ext.ofLp η * u_ext.ofLp (η ∘ Equiv.swap ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩) := fun _ => by ring
          simp_rw [hA, hB, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsq]
          ring
        rw [hexp]; ring
      conv_lhs => unfold dotProduct casimirSub; simp only [Finset.mul_sum]
      calc ∑ η : T0.leaves → Bool, ∑ x : S, ∑ y : S,
              u_ext.ofLp η * ((1 / 4 : ℝ) * (u_ext.ofLp η - u_ext.ofLp (η ∘ Equiv.swap ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩)))
          = (1 / 4 : ℝ) * ∑ x : S, ∑ y : S, ∑ η : T0.leaves → Bool,
              u_ext.ofLp η * (u_ext.ofLp η - u_ext.ofLp (η ∘ Equiv.swap ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩)) := by
            rw [Finset.mul_sum, Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum, Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun η _ => by ring
        _ = (1 / 4 : ℝ) * ∑ x : S, ∑ y : S, 2 * dotProduct F ((edgeH x.1 y.1).mulVec F) := by
            congr 1; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hquad x y
        _ = (1 / 2 : ℝ) * ∑ x ∈ S, ∑ y ∈ S, dotProduct F ((edgeH x y).mulVec F) := by
            have h1 : ∑ x : S, ∑ y : S, (2 : ℝ) * dotProduct F ((edgeH x.1 y.1).mulVec F) =
                2 * ∑ x ∈ S, ∑ y ∈ S, dotProduct F ((edgeH x y).mulVec F) := by
              simp only [← Finset.mul_sum]; congr 1
              rw [← Finset.sum_attach S]
              exact Finset.sum_congr rfl fun x _ =>
                Finset.sum_coe_sort S (fun y => dotProduct F ((edgeH x.1 y).mulVec F))
            rw [h1]; ring
    -- Bound `weightedCasimirOp` by open-box edges via `box_casimir_le`
    have hwc_le : ∀ (T : MergeTree (ferroX l)) (_hT : T.Valid) (hsub : T.leaves ⊆ T0.leaves),
        dotProduct u_ext.ofLp (weightedCasimirOp c_box T hsub u_ext.ofLp) ≤
        ∑ k ∈ Finset.range J, ∑ m : Fin 3 → Fin (2 ^ k),
          if dyBoxOpen s0 s1 s2 k (fun i => (m i).val) ⊆ T.leaves ∧
              (dyBoxOpen s0 s1 s2 k (fun i => (m i).val)).Nonempty then
            muk k * (4 / ((dyBoxOpen s0 s1 s2 k (fun i => (m i).val)).card : ℝ)) *
              ((1 / 2 : ℝ) * ∑ x ∈ dyBoxOpen s0 s1 s2 k (fun i => (m i).val),
                ∑ y ∈ dyBoxOpen s0 s1 s2 k (fun i => (m i).val), dotProduct F ((edgeH x y).mulVec F))
          else 0 := by
      intro T; induction T with
      | leaf x =>
        intro _ _
        simp only [weightedCasimirOp, dotProduct_zero]
        refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun m _ => ?_
        split_ifs
        · exact mul_nonneg (mul_nonneg (hmuk_pos k).le (by positivity))
            (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => edgeH_quad_nonneg _ _ _))
        · exact le_rfl
      | node L R ihL ihR =>
        intro ⟨hL, hR, hdisj⟩ hsub
        rw [weightedCasimirOp, dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul, hsub_cas _ hsub]
        simp only [MergeTree.leaves]
        have hihL := ihL hL (Finset.subset_union_left.trans hsub)
        have hihR := ihR hR (Finset.subset_union_right.trans hsub)
        have hterm_top : c_box (MergeTree.node L R) * (4 / ((L.leaves ∪ R.leaves).card : ℝ)) *
            ((1 / 2 : ℝ) * ∑ x ∈ L.leaves ∪ R.leaves, ∑ y ∈ L.leaves ∪ R.leaves, dotProduct F ((edgeH x y).mulVec F)) =
            ∑ k ∈ Finset.range J, ∑ m : Fin 3 → Fin (2 ^ k),
              if (L.leaves ∪ R.leaves) = dyBoxOpen s0 s1 s2 k (fun i => (m i).val) then
                muk k * (4 / ((dyBoxOpen s0 s1 s2 k (fun i => (m i).val)).card : ℝ)) *
                  ((1 / 2 : ℝ) * ∑ x ∈ dyBoxOpen s0 s1 s2 k (fun i => (m i).val),
                    ∑ y ∈ dyBoxOpen s0 s1 s2 k (fun i => (m i).val), dotProduct F ((edgeH x y).mulVec F))
              else 0 := by
          dsimp only [c_box, MergeTree.leaves]
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          by_cases heq : (L.leaves ∪ R.leaves) = dyBoxOpen s0 s1 s2 k (fun i => (m i).val)
          · simp only [heq, ↓reduceIte]
            rfl
          · simp only [heq, ↓reduceIte, zero_mul]
        rw [hterm_top]
        refine (add_le_add (add_le_add le_rfl hihL) hihR).trans ?_
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun m _ => ?_
        set B' := dyBoxOpen s0 s1 s2 k (fun i => (m i).val)
        set val := muk k * (4 / (B'.card : ℝ)) *
          ((1 / 2 : ℝ) * ∑ x ∈ B', ∑ y ∈ B', dotProduct F ((edgeH x y).mulVec F))
        have hval_nn : 0 ≤ val :=
          mul_nonneg (mul_nonneg (hmuk_pos k).le (by positivity))
            (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => edgeH_quad_nonneg _ _ _))
        have hLne := mergeTree_leaves_nonempty L
        have hRne := mergeTree_leaves_nonempty R
        have hLR_ne : (L.leaves ∪ R.leaves).Nonempty := hLne.mono Finset.subset_union_left
        by_cases h1 : L.leaves ∪ R.leaves = B'
        · have hnotL : ¬ (B' ⊆ L.leaves) := by
            intro hBL; rcases hRne with ⟨x, hx⟩
            exact Finset.disjoint_left.mp hdisj (hBL (h1 ▸ Finset.mem_union_right _ hx)) hx
          have hnotR : ¬ (B' ⊆ R.leaves) := by
            intro hBR; rcases hLne with ⟨x, hx⟩
            exact Finset.disjoint_left.mp hdisj hx (hBR (h1 ▸ Finset.mem_union_left _ hx))
          have hok : B' ⊆ L.leaves ∪ R.leaves ∧ B'.Nonempty := ⟨h1.symm.subset, h1 ▸ hLR_ne⟩
          simp [h1, hnotL, hnotR, hok]
        · by_cases h2 : B' ⊆ L.leaves ∧ B'.Nonempty
          · have hnotR : ¬ (B' ⊆ R.leaves) := by
              intro hBR; rcases h2.2 with ⟨x, hx⟩
              exact Finset.disjoint_left.mp hdisj (h2.1 hx) (hBR hx)
            have hok : B' ⊆ L.leaves ∪ R.leaves ∧ B'.Nonempty := ⟨h2.1.trans Finset.subset_union_left, h2.2⟩
            simp [h1, h2, hnotR, hok]
          · by_cases h3 : B' ⊆ R.leaves ∧ B'.Nonempty
            · have hnotL : ¬ (B' ⊆ L.leaves) := fun hBL => h2 ⟨hBL, h3.2⟩
              have hok : B' ⊆ L.leaves ∪ R.leaves ∧ B'.Nonempty := ⟨h3.1.trans Finset.subset_union_right, h3.2⟩
              simp [h1, hnotL, h3, hok]
            · simp only [h1, h2, h3, ↓reduceIte, add_zero]
              have hite_nn : ∀ (P : Prop) (d : Decidable P), (0 : ℝ) ≤ @ite ℝ P d val 0 := fun P d => by
                cases d <;> [exact le_rfl; exact hval_nn]
              exact hite_nn _ _
    have hH_real_quad : dotProduct u.ofLp (H_real *ᵥ u.ofLp) =
        ∑ e ∈ boxEdges l (fun _ => 0) (sideVec s0 s1 s2), dotProduct F ((edgeH e.1 (ferroTip e)).mulVec F) := by
      dsimp only [H_real]
      rw [Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      simp only [he, ↓reduceDIte]
      set x : T0.leaves := ⟨e.1, hT0_leaves.symm ▸ (boxEdges_subset_endpoints (fun i => by have := hs_le_r i; omega) he).1⟩
      set y : T0.leaves := ⟨ferroTip e, hT0_leaves.symm ▸ (boxEdges_subset_endpoints (fun i => by have := hs_le_r i; omega) he).2⟩
      rw [hedge_F x y, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sub_mulVec,
        Matrix.one_mulVec, dotProduct_sub]
      have hterm : dotProduct u.ofLp u.ofLp -
          dotProduct u.ofLp ((Matrix.of fun η ζ : TwoColorSector T0.leaves p =>
            if ζ.1 = η.1 ∘ Equiv.swap x y then (1 : ℝ) else 0) *ᵥ u.ofLp) =
          (1 / 2 : ℝ) * ∑ η : T0.leaves → Bool, (u_ext.ofLp η - u_ext.ofLp (η ∘ Equiv.swap x y)) ^ 2 := by
        have hmv : ∀ η : TwoColorSector T0.leaves p,
            ((Matrix.of fun η' ζ : TwoColorSector T0.leaves p =>
              if ζ.1 = η'.1 ∘ Equiv.swap x y then (1 : ℝ) else 0) *ᵥ u.ofLp) η =
            u.ofLp ⟨η.1 ∘ Equiv.swap x y, by rw [falseCount_comp_perm, η.2]⟩ := by
          intro η
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
          let η' : TwoColorSector T0.leaves p := ⟨η.1 ∘ Equiv.swap x y, by rw [falseCount_comp_perm, η.2]⟩
          rw [Finset.sum_eq_single η']
          · simp [η']
          · intro ζ _ hζ
            have hne : ζ.1 ≠ η.1 ∘ Equiv.swap x y := fun h => hζ (Subtype.ext h)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hsub : ∑ η : T0.leaves → Bool, (u_ext.ofLp η - u_ext.ofLp (η ∘ Equiv.swap x y)) ^ 2 =
            ∑ η : TwoColorSector T0.leaves p,
              (u.ofLp η - u.ofLp ⟨η.1 ∘ Equiv.swap x y, by rw [falseCount_comp_perm, η.2]⟩) ^ 2 := by
          symm
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun η : T0.leaves → Bool =>
            (Finset.univ.filter fun z : T0.leaves => η z = false).card = p))]
          · refine Finset.sum_bij (fun (η : TwoColorSector T0.leaves p) _ => η.1)
              (fun η _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, η.2⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun η hη => ⟨⟨η, (Finset.mem_filter.mp hη).2⟩, Finset.mem_univ _, rfl⟩)
              (fun η _ => ?_)
            have h2 : (Finset.univ.filter fun z : T0.leaves => (η.1 ∘ Equiv.swap x y) z = false).card = p := by
              rw [falseCount_comp_perm, η.2]
            simp only [u_ext, η.2, h2, ↓reduceDIte]
          · intro η _ hnot
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
            have hnot2 : (Finset.univ.filter fun z : T0.leaves => (η ∘ Equiv.swap x y) z = false).card ≠ p := by
              rw [falseCount_comp_perm]; exact hnot
            simp only [u_ext, hnot, hnot2, ↓reduceDIte, sub_self, ne_eq, OfNat.ofNat_ne_zero,
              not_false_eq_true, zero_pow]
        rw [hsub]
        have hsq : ∑ η : TwoColorSector T0.leaves p,
              u.ofLp ⟨η.1 ∘ Equiv.swap x y, by rw [falseCount_comp_perm, η.2]⟩ ^ 2 =
            ∑ η : TwoColorSector T0.leaves p, u.ofLp η ^ 2 := by
          let ψ : TwoColorSector T0.leaves p ≃ TwoColorSector T0.leaves p :=
            { toFun := fun η => ⟨η.1 ∘ Equiv.swap x y, by rw [falseCount_comp_perm, η.2]⟩
              invFun := fun η => ⟨η.1 ∘ Equiv.swap x y, by rw [falseCount_comp_perm, η.2]⟩
              left_inv := fun η => Subtype.ext (funext fun z => by simp)
              right_inv := fun η => Subtype.ext (funext fun z => by simp) }
          exact Fintype.sum_equiv ψ _ _ (fun _ => rfl)
        have hexp : ∑ η : TwoColorSector T0.leaves p,
              (u.ofLp η - u.ofLp ⟨η.1 ∘ Equiv.swap x y, by rw [falseCount_comp_perm, η.2]⟩) ^ 2 =
            2 * ∑ η : TwoColorSector T0.leaves p,
              (u.ofLp η * u.ofLp η -
                u.ofLp η * u.ofLp ⟨η.1 ∘ Equiv.swap x y, by rw [falseCount_comp_perm, η.2]⟩) := by
          have hA : ∀ η : TwoColorSector T0.leaves p,
              (u.ofLp η - u.ofLp ⟨η.1 ∘ Equiv.swap x y, by rw [falseCount_comp_perm, η.2]⟩) ^ 2 =
              u.ofLp η ^ 2 + u.ofLp ⟨η.1 ∘ Equiv.swap x y, by rw [falseCount_comp_perm, η.2]⟩ ^ 2 -
              2 * (u.ofLp η * u.ofLp ⟨η.1 ∘ Equiv.swap x y, by rw [falseCount_comp_perm, η.2]⟩) := fun _ => by ring
          simp_rw [hA, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsq]
          have hsq' : ∀ η : TwoColorSector T0.leaves p, u.ofLp η * u.ofLp η = u.ofLp η ^ 2 := fun _ => by ring
          simp_rw [hsq']; ring
        rw [hexp]; unfold dotProduct
        simp_rw [hmv, ← Finset.sum_sub_distrib]; ring
      rw [hterm]; ring
    have hstep2 : dotProduct u_ext.ofLp (weightedCasimirOp c_box T0 (Finset.Subset.refl _) u_ext.ofLp) ≤
        dotProduct u.ofLp (H_real *ᵥ u.ofLp) := by
      refine (hwc_le T0 hT0_valid (Finset.Subset.refl _)).trans ?_
      rw [hH_real_quad]
      have hlevel_le : ∀ k ∈ Finset.range J,
          (∑ m : Fin 3 → Fin (2 ^ k),
            if dyBoxOpen s0 s1 s2 k (fun i => (m i).val) ⊆ T0.leaves ∧
                (dyBoxOpen s0 s1 s2 k (fun i => (m i).val)).Nonempty then
              muk k * (4 / ((dyBoxOpen s0 s1 s2 k (fun i => (m i).val)).card : ℝ)) *
                ((1 / 2 : ℝ) * ∑ x ∈ dyBoxOpen s0 s1 s2 k (fun i => (m i).val),
                  ∑ y ∈ dyBoxOpen s0 s1 s2 k (fun i => (m i).val), dotProduct F ((edgeH x y).mulVec F))
            else 0) ≤
          ak k * ∑ e ∈ boxEdges l (fun _ => 0) (sideVec s0 s1 s2),
            dotProduct F ((edgeH e.1 (ferroTip e)).mulVec F) := by
        intro k hk
        have hkJ : k < J := Finset.mem_range.mp hk
        have hbox_le : ∀ m : Fin 3 → Fin (2 ^ k),
            (if dyBoxOpen s0 s1 s2 k (fun i => (m i).val) ⊆ T0.leaves ∧
                (dyBoxOpen s0 s1 s2 k (fun i => (m i).val)).Nonempty then
              muk k * (4 / ((dyBoxOpen s0 s1 s2 k (fun i => (m i).val)).card : ℝ)) *
                ((1 / 2 : ℝ) * ∑ x ∈ dyBoxOpen s0 s1 s2 k (fun i => (m i).val),
                  ∑ y ∈ dyBoxOpen s0 s1 s2 k (fun i => (m i).val), dotProduct F ((edgeH x y).mulVec F))
            else 0) ≤
            ak k * ∑ e ∈ dyBoxOpenEdges s0 s1 s2 k (fun i => (m i).val),
              dotProduct F ((edgeH e.1 (ferroTip e)).mulVec F) := by
          intro m
          split_ifs with hcond
          · have hBpos : (0 : ℝ) < ((dyBoxOpen s0 s1 s2 k (fun i => (m i).val)).card : ℝ) :=
              Nat.cast_pos.mpr (Finset.Nonempty.card_pos hcond.2)
            have hside : ∀ i : Fin 3,
                ((min (sideVec s0 s1 s2 i) (dyHi r k (m i).val) -
                  min (sideVec s0 s1 s2 i) (dyLo r k (m i).val) : ℕ) : ℝ) ≤ 2 * lk k := by
              intro i
              have hnat : min (sideVec s0 s1 s2 i) (dyHi r k (m i).val) -
                  min (sideVec s0 s1 s2 i) (dyLo r k (m i).val) ≤
                  dyHi r k (m i).val - dyLo r k (m i).val := by
                have hle := dyLo_le_dyHi r k (m i).val
                omega
              exact (by exact_mod_cast hnat : _ ≤ ((dyHi r k (m i).val - dyLo r k (m i).val : ℕ) : ℝ)).trans
                (dyHi_sub_dyLo_le r k (m i).val (hpow_lt k hkJ))
            have hbc := box_casimir_le (l := l)
              (a := fun i => min (sideVec s0 s1 s2 i) (dyLo r k (m i).val))
              (b := fun i => min (sideVec s0 s1 s2 i) (dyHi r k (m i).val))
              (fun i => le_trans (min_le_left _ _) (by have := hs_le_r i; omega))
              (L := 2 * lk k) (by positivity) hside F
            have hmul : muk k * (4 / ((dyBoxOpen s0 s1 s2 k (fun i => (m i).val)).card : ℝ)) *
                (6 * (2 * lk k) ^ 2 * ((dyBoxOpen s0 s1 s2 k (fun i => (m i).val)).card : ℝ) *
                  ∑ e ∈ dyBoxOpenEdges s0 s1 s2 k (fun i => (m i).val),
                    dotProduct F ((edgeH e.1 (ferroTip e)).mulVec F)) =
                ak k * ∑ e ∈ dyBoxOpenEdges s0 s1 s2 k (fun i => (m i).val),
                  dotProduct F ((edgeH e.1 (ferroTip e)).mulVec F) := by
              dsimp only [muk]
              have hlk_ne : lk k ≠ 0 := (hlk_pos k).ne'
              field_simp [hBpos.ne', hlk_ne]; ring
            exact (mul_le_mul_of_nonneg_left hbc
              (mul_nonneg (hmuk_pos k).le (div_nonneg (by norm_num) hBpos.le))).trans_eq hmul
          · exact mul_nonneg (hak_pos k).le (Finset.sum_nonneg fun _ _ => edgeH_quad_nonneg _ _ _)
        refine (Finset.sum_le_sum fun m _ => hbox_le m).trans ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (hak_pos k).le
        have hdisj_e : Set.PairwiseDisjoint
            (↑(Finset.univ : Finset (Fin 3 → Fin (2 ^ k))) : Set (Fin 3 → Fin (2 ^ k)))
            (fun m => dyBoxOpenEdges s0 s1 s2 k (fun i => (m i).val)) := by
          intro m₁ _ m₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro e he₁ he₂
          have h1 : e.1 ∈ dyBoxOpen s0 s1 s2 k (fun i => (m₁ i).val) := (Finset.mem_filter.mp he₁).2.1
          have h2 : e.1 ∈ dyBoxOpen s0 s1 s2 k (fun i => (m₂ i).val) := (Finset.mem_filter.mp he₂).2.1
          have hne_val : (fun i => (m₁ i).val) ≠ (fun i => (m₂ i).val) := by
            intro h; apply hne; ext i; exact congr_fun h i
          exact Finset.disjoint_left.mp (dyBoxOpen_disjoint hne_val) h1 h2
        rw [← Finset.sum_biUnion hdisj_e]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => edgeH_quad_nonneg _ _ _)
        intro e he
        rw [Finset.mem_biUnion] at he
        rcases he with ⟨m, _, hm⟩
        simp only [dyBoxOpenEdges, boxEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
        refine ⟨?_, lt_of_lt_of_le hm.2 (min_le_left _ _)⟩
        have hx := (mem_dyBoxOpen_iff s0 s1 s2 k (fun i => (m i).val) e.1).mp hm.1
        simp only [boxSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun i => ⟨Nat.zero_le _, (hx i).1⟩
      have hham_nn : 0 ≤ ∑ e ∈ boxEdges l (fun _ => 0) (sideVec s0 s1 s2),
          dotProduct F ((edgeH e.1 (ferroTip e)).mulVec F) :=
        Finset.sum_nonneg fun _ _ => edgeH_quad_nonneg _ _ _
      calc ∑ k ∈ Finset.range J, _
          ≤ ∑ k ∈ Finset.range J, ak k * ∑ e ∈ boxEdges l (fun _ => 0) (sideVec s0 s1 s2),
              dotProduct F ((edgeH e.1 (ferroTip e)).mulVec F) := Finset.sum_le_sum hlevel_le
        _ = (∑ k ∈ Finset.range J, ak k) * _ := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hsum_ak hham_nn
        _ = _ := one_mul _
    exact hstep1.trans hstep2
  -- Step 3: Apply Weyl exponential trace inequality on the fixed-particle sector!
  rw [htrace_eq]
  have hweyl := weyl_exp_trace_le hH_real_herm b_sec (fun idx => treeEnergy w_u T0 idx.1.1) hquad_dom ht_pos.le
  have hscale_E : ∀ (X : MergeTree (ferroX l)) (idx : ChainIdx X),
      treeEnergy w_t X idx = t * treeEnergy w_u X idx := by
    intro X ⟨_, lbl⟩
    induction lbl with
    | leaf _ => simp [treeEnergy, treeEnergyLabel]
    | node _ _ _ ihA ihB => simp only [treeEnergy, treeEnergyLabel, w_t] at ihA ihB ⊢; linarith
  have hweyl' : ∑ j : TwoColorSector T0.leaves p, Real.exp (-t * hH_real_herm.eigenvalues j) ≤
      ∑ idx : {idx : BasisIdx T0 // chainD T0 idx.1 + idx.2.val = p},
        Real.exp (-treeEnergy w_t T0 idx.1.1) := by
    refine hweyl.trans_eq (Finset.sum_congr rfl fun idx _ => ?_)
    rw [hscale_E, neg_mul]
  refine (hweyl'.trans (sum_sector_exp_neg_treeEnergy_le w_t hw_t_pos T0 p)).trans ?_
  refine hT0_geom.trans ?_
  -- Step 4: Bound `∏ j ∈ range J, (1 / (1 - exp (-t * muk j))) ^ (7 * 8^j) ≤ exp ferroC`
  rw [Nat.Ico_zero_eq_range]
  have hprod_pos : ∀ j ∈ Finset.range J, 0 < (1 / (1 - Real.exp (-(t * muk j)))) ^ (7 * 8 ^ (j - 0)) := by
    intro j _
    have hlt1 : Real.exp (-(t * muk j)) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos ht_pos (hmuk_pos j)))
    exact pow_pos (div_pos one_pos (by linarith)) _
  rw [← Real.exp_log (Finset.prod_pos hprod_pos)]
  refine Real.exp_le_exp.mpr ?_
  rw [Real.log_prod (fun j hj => (hprod_pos j hj).ne')]
  have hterm_log : ∀ j ∈ Finset.range J,
      Real.log ((1 / (1 - Real.exp (-(t * muk j)))) ^ (7 * 8 ^ (j - 0))) ≤
        7 * (385 * 24 * (384 : ℝ) ^ 4) * (1 / 2 : ℝ) ^ j := by
    intro j _
    rw [Nat.sub_zero, Real.log_pow]
    set lam : ℝ := t * muk j
    have hlam_val : lam = 1 / (384 * uk j) := by
      dsimp only [lam, t, muk, ak, lk, uk]
      have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2_ne : ((2 : ℝ) ^ j) ≠ 0 := by positivity
      field_simp [hr_ne, h2_ne]; ring
    have hlam_pos : 0 < lam := by rw [hlam_val]; positivity
    have hlam_ge : (1 / 384 : ℝ) ≤ lam := by
      rw [hlam_val, div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith [huk_le1 j]
    have h1sub : (1 / 385 : ℝ) ≤ 1 - Real.exp (-lam) := by
      rw [Real.exp_neg]
      have hexp_ge : (385 / 384 : ℝ) ≤ Real.exp lam := by linarith [Real.add_one_le_exp lam]
      have hinv : (Real.exp lam)⁻¹ ≤ 384 / 385 := by
        rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
      linarith
    have hlog_le : Real.log (1 / (1 - Real.exp (-lam))) ≤ 385 * Real.exp (-lam) := by
      have hlt1 : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam_pos)
      have h1 := Real.log_le_sub_one_of_pos (div_pos one_pos (by linarith : 0 < 1 - Real.exp (-lam)))
      have h2 : 1 / (1 - Real.exp (-lam)) - 1 = Real.exp (-lam) / (1 - Real.exp (-lam)) := by
        field_simp [(by linarith : 1 - Real.exp (-lam) ≠ 0)]; ring
      have h3 : Real.exp (-lam) / (1 - Real.exp (-lam)) ≤ Real.exp (-lam) / (1 / 385) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) h1sub
      linarith
    have hexp_neg_le : Real.exp (-lam) ≤ 24 * (384 : ℝ) ^ 4 * (uk j) ^ 4 := by
      have h4 := Real.pow_div_factorial_le_exp lam hlam_pos.le 4
      have hfac : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num
      rw [hfac] at h4
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
      refine le_trans ?_ h4
      rw [hlam_val]
      have hne : (384 : ℝ) * uk j ≠ 0 := by positivity
      have heq : (24 * (384 : ℝ) ^ 4 * (uk j) ^ 4)⁻¹ = (1 / (384 * uk j)) ^ 4 / 24 := by
        field_simp [hne]
      rw [heq]
    have h8_uk : ((8 ^ j : ℕ) : ℝ) * (uk j) ^ 4 = (1 / 2 : ℝ) ^ j := by
      dsimp only [uk]
      rw [div_pow, one_pow, div_pow, one_pow, Nat.cast_pow, Nat.cast_ofNat]
      have h2_ne : ((2 : ℝ) ^ j) ≠ 0 := by positivity
      have h8 : (8 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 3 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul, mul_comm, pow_mul]
      rw [h8]
      field_simp [h2_ne]
    calc ((7 * 8 ^ j : ℕ) : ℝ) * Real.log (1 / (1 - Real.exp (-lam)))
        ≤ ((7 * 8 ^ j : ℕ) : ℝ) * (385 * (24 * (384 : ℝ) ^ 4 * (uk j) ^ 4)) := by
          refine mul_le_mul_of_nonneg_left (hlog_le.trans (mul_le_mul_of_nonneg_left hexp_neg_le (by norm_num)))
            (Nat.cast_nonneg _)
      _ = 7 * (385 * 24 * (384 : ℝ) ^ 4) * (((8 ^ j : ℕ) : ℝ) * (uk j) ^ 4) := by
          push_cast; ring
      _ = 7 * (385 * 24 * (384 : ℝ) ^ 4) * (1 / 2 : ℝ) ^ j := by rw [h8_uk]
  refine (Finset.sum_le_sum hterm_log).trans ?_
  rw [← Finset.mul_sum]
  have hgeom : ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have h1 : ((1 / 2 : ℝ) ^ J - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ J) := by ring
    have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ J := by positivity
    linarith
  have hstep : 7 * (385 * 24 * (384 : ℝ) ^ 4) * ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j ≤
      7 * (385 * 24 * (384 : ℝ) ^ 4) * 2 :=
    mul_le_mul_of_nonneg_left hgeom (by positivity)
  unfold ferroC
  linarith

end FerroBridge
