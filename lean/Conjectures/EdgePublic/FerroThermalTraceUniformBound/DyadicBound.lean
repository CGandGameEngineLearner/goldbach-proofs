import Mathlib
import Conjectures.EdgePublic.FerroThermalTraceUniformBound.ClebschGordan

namespace Conjectures.EdgePublic.FerroThermalTraceUniformBound

open scoped Classical

/-- 1D dyadic interval endpoints `[dyLo R k r, dyHi R k r)` partitioning `[0, R)`. -/
def dyLo (R k r : ℕ) : ℕ := (R * r) / 2 ^ k
def dyHi (R k r : ℕ) : ℕ := (R * (r + 1)) / 2 ^ k

/-- 3D dyadic box at level `k` indexed by `m : Fin 3 → ℕ`. -/
def dyBox (l k : ℕ) (m : Fin 3 → ℕ) : Finset (ferroX l) :=
  boxSet l (fun i => dyLo (l + 3) k (m i)) (fun i => dyHi (l + 3) k (m i))

/-- Internal edges of the dyadic box `(k, m)`. -/
def dyBoxEdges (l k : ℕ) (m : Fin 3 → ℕ) : Finset (ferroE l) :=
  boxEdges l (fun i => dyLo (l + 3) k (m i)) (fun i => dyHi (l + 3) k (m i))

lemma dyHi_le (R k r : ℕ) (hr : r < 2 ^ k) : dyHi R k r ≤ R := by
  unfold dyHi
  rw [Nat.div_le_iff_le_mul_add_pred (pow_pos (by norm_num) k)]
  have h1 : R * (r + 1) ≤ R * 2 ^ k := Nat.mul_le_mul_left R (by omega)
  have h2 : R * 2 ^ k = 2 ^ k * R := mul_comm _ _
  omega

lemma dyLo_le_dyHi (R k r : ℕ) : dyLo R k r ≤ dyHi R k r :=
  Nat.div_le_div_right (Nat.mul_le_mul_left R (Nat.le_succ r))

lemma dyLo_child_even (R k r : ℕ) : dyLo R (k + 1) (2 * r) = dyLo R k r := by
  unfold dyLo
  rw [pow_succ', show R * (2 * r) = 2 * (R * r) by ring, Nat.mul_div_mul_left _ _ (by norm_num)]

lemma dyHi_child_odd (R k r : ℕ) : dyHi R (k + 1) (2 * r + 1) = dyHi R k r := by
  unfold dyHi
  rw [pow_succ', show R * (2 * r + 1 + 1) = 2 * (R * (r + 1)) by ring, Nat.mul_div_mul_left _ _ (by norm_num)]

lemma dyHi_child_even_eq_dyLo_odd (R k r : ℕ) : dyHi R (k + 1) (2 * r) = dyLo R (k + 1) (2 * r + 1) := rfl

lemma dyHi_sub_dyLo_le (R k r : ℕ) (hR : 2 ^ k < R) :
    ((dyHi R k r - dyLo R k r : ℕ) : ℝ) ≤ 2 * ((R : ℝ) / ((2 : ℝ) ^ k)) := by
  have hpow : 0 < 2 ^ k := pow_pos (by norm_num) k
  have hnat : dyHi R k r - dyLo R k r ≤ R / 2 ^ k + 1 := by
    unfold dyHi dyLo
    have h1 : (R * r) / 2 ^ k * 2 ^ k + R * r % 2 ^ k = R * r := Nat.div_add_mod' _ _
    have h2 : R / 2 ^ k * 2 ^ k + R % 2 ^ k = R := Nat.div_add_mod' _ _
    have hm1 : R * r % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpow
    have hm2 : R % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpow
    have hlt : R * (r + 1) < ((R * r) / 2 ^ k + R / 2 ^ k + 2) * 2 ^ k := by
      have : R * (r + 1) = R * r + R := by ring
      nlinarith
    have hdiv : (R * (r + 1)) / 2 ^ k < (R * r) / 2 ^ k + R / 2 ^ k + 2 :=
      (Nat.div_lt_iff_lt_mul hpow).mpr hlt
    exact Nat.sub_le_of_le_add (Nat.le_of_lt_succ (lt_of_lt_of_eq hdiv (by simp only [Nat.succ_eq_add_one]; ring)))
  have h1 : ((dyHi R k r - dyLo R k r : ℕ) : ℝ) ≤ ((R / 2 ^ k : ℕ) : ℝ) + 1 := by
    exact_mod_cast hnat
  have h2 : ((R / 2 ^ k : ℕ) : ℝ) ≤ (R : ℝ) / ((2 : ℝ) ^ k) := by
    rw [le_div_iff₀ (by positivity)]
    have : (R / 2 ^ k) * 2 ^ k ≤ R := Nat.div_mul_le_self R (2 ^ k)
    exact_mod_cast this
  have h3 : (1 : ℝ) ≤ (R : ℝ) / ((2 : ℝ) ^ k) := by
    rw [one_le_div (by positivity)]
    exact_mod_cast hR.le
  linarith

lemma dyHi_sub_dyLo_le_one (R k r : ℕ) (hR : R ≤ 2 ^ k) : dyHi R k r - dyLo R k r ≤ 1 := by
  unfold dyHi dyLo
  have hpow : 0 < 2 ^ k := pow_pos (by norm_num) k
  have h1 : (R * r) / 2 ^ k * 2 ^ k + R * r % 2 ^ k = R * r := Nat.div_add_mod' _ _
  have hm1 : R * r % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpow
  have hlt : R * (r + 1) < ((R * r) / 2 ^ k + 2) * 2 ^ k := by
    have : R * (r + 1) = R * r + R := by ring
    nlinarith
  have hdiv : (R * (r + 1)) / 2 ^ k < (R * r) / 2 ^ k + 2 :=
    (Nat.div_lt_iff_lt_mul hpow).mpr hlt
  omega

lemma dyBox_zero (l : ℕ) : dyBox l 0 (fun _ => 0) = Finset.univ := by
  ext x
  simp only [dyBox, boxSet, dyLo, dyHi, pow_zero, mul_zero, zero_add, mul_one, Nat.div_one,
    Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  intro i
  exact ⟨Nat.zero_le _, ZMod.val_lt (x i)⟩

lemma dyBox_disjoint {l k : ℕ} {m₁ m₂ : Fin 3 → ℕ} (hne : m₁ ≠ m₂) :
    Disjoint (dyBox l k m₁) (dyBox l k m₂) := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  simp only [dyBox, boxSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  have hex : ∃ i : Fin 3, m₁ i ≠ m₂ i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  rcases hex with ⟨i, hi⟩
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have hle : dyHi (l + 3) k (m₁ i) ≤ dyLo (l + 3) k (m₂ i) := by
      unfold dyHi dyLo; exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
    have := (h1 i).2; have := (h2 i).1; omega
  · have hle : dyHi (l + 3) k (m₂ i) ≤ dyLo (l + 3) k (m₁ i) := by
      unfold dyHi dyLo; exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
    have := (h2 i).2; have := (h1 i).1; omega

lemma dyBox_children_union (l k : ℕ) (m : Fin 3 → ℕ) :
    dyBox l k m = Finset.univ.biUnion (fun b : Fin 3 → Fin 2 =>
      dyBox l (k + 1) (fun i => 2 * m i + (b i).val)) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, dyBox, boxSet, Finset.mem_filter]
  constructor
  · intro hx
    refine ⟨fun i => if (x i).val < dyLo (l + 3) (k + 1) (2 * m i + 1) then 0 else 1, fun i => ?_⟩
    have hxi := hx i
    dsimp only
    split_ifs with hlt
    · simp only [Fin.val_zero, add_zero, dyLo_child_even, dyHi_child_even_eq_dyLo_odd]
      exact ⟨hxi.1, hlt⟩
    · simp only [Fin.val_one, dyHi_child_odd]
      exact ⟨by omega, hxi.2⟩
  · rintro ⟨b, hb⟩ i
    have hbi := hb i
    have hlt2 := (b i).isLt
    by_cases h0 : (b i).val = 0
    · rw [h0] at hbi
      simp only [add_zero, dyLo_child_even, dyHi_child_even_eq_dyLo_odd] at hbi
      have hle : dyLo (l + 3) (k + 1) (2 * m i + 1) ≤ dyHi (l + 3) k (m i) := by
        rw [← dyHi_child_odd]; exact dyLo_le_dyHi _ _ _
      exact ⟨hbi.1, lt_of_lt_of_le hbi.2 hle⟩
    · have h1 : (b i).val = 1 := by omega
      rw [h1] at hbi
      simp only [dyHi_child_odd] at hbi
      have hle : dyLo (l + 3) k (m i) ≤ dyLo (l + 3) (k + 1) (2 * m i + 1) := by
        rw [← dyLo_child_even, ← dyHi_child_even_eq_dyLo_odd]; exact dyLo_le_dyHi _ _ _
      exact ⟨le_trans hle hbi.1, hbi.2⟩

private lemma MergeTree.leaves_nonempty {α : Type*} [DecidableEq α] :
    ∀ T : MergeTree α, T.leaves.Nonempty
  | .leaf x => ⟨x, Finset.mem_singleton_self x⟩
  | .node A _ => (MergeTree.leaves_nonempty A).mono Finset.subset_union_left

/-- Structurally recursive helper for left-folding a nonempty list of `MergeTree α`. -/
def foldTreesAux {α : Type*} : MergeTree α → List (MergeTree α) → MergeTree α
  | acc, [] => acc
  | acc, U :: rest => foldTreesAux (MergeTree.node acc U) rest

/-- Left-fold a nonempty list of `MergeTree α` into a single `MergeTree α`. -/
def foldTrees {α : Type*} : (L : List (MergeTree α)) → L ≠ [] → MergeTree α
  | T :: rest, _ => foldTreesAux T rest

lemma foldTreesAux_leaves {α : Type*} [DecidableEq α] :
    ∀ (rest : List (MergeTree α)) (acc : MergeTree α),
      (foldTreesAux acc rest).leaves = acc.leaves ∪ (rest.map MergeTree.leaves).foldr (· ∪ ·) ∅
  | [], acc => by simp [foldTreesAux]
  | U :: rest, acc => by
    simp only [foldTreesAux, foldTreesAux_leaves rest (MergeTree.node acc U),
      MergeTree.leaves, List.map_cons, List.foldr_cons, Finset.union_assoc]

lemma foldTrees_leaves {α : Type*} [DecidableEq α] :
    ∀ (L : List (MergeTree α)) (hL : L ≠ []),
      (foldTrees L hL).leaves = (L.map MergeTree.leaves).foldr (· ∪ ·) ∅
  | T :: rest, _ => by
    simp only [foldTrees, foldTreesAux_leaves, List.map_cons, List.foldr_cons]

lemma foldTreesAux_valid {α : Type*} [DecidableEq α] :
    ∀ (rest : List (MergeTree α)) (acc : MergeTree α),
      acc.Valid → (∀ T ∈ rest, T.Valid) →
      (acc :: rest).Pairwise (fun T₁ T₂ => Disjoint T₁.leaves T₂.leaves) →
      (foldTreesAux acc rest).Valid
  | [], acc, hacc, _, _ => hacc
  | U :: rest, acc, hacc, hv, hpw => by
    simp only [foldTreesAux]
    rw [List.pairwise_cons] at hpw
    rcases hpw with ⟨hAcc, hpwU⟩
    rw [List.pairwise_cons] at hpwU
    rcases hpwU with ⟨hU, hpwRest⟩
    refine foldTreesAux_valid rest (MergeTree.node acc U)
      ⟨hacc, hv U (by simp), hAcc U (by simp)⟩
      (fun X hX => hv X (by simp [hX])) ?_
    rw [List.pairwise_cons]
    refine ⟨fun X hX => ?_, hpwRest⟩
    rw [MergeTree.leaves, Finset.disjoint_union_left]
    exact ⟨hAcc X (by simp [hX]), hU X hX⟩

lemma foldTrees_valid {α : Type*} [DecidableEq α] :
    ∀ (L : List (MergeTree α)) (hL : L ≠ []),
      (∀ T ∈ L, T.Valid) → L.Pairwise (fun T₁ T₂ => Disjoint T₁.leaves T₂.leaves) →
      (foldTrees L hL).Valid
  | T :: rest, _, hv, hpw =>
    foldTreesAux_valid rest T (hv T (by simp)) (fun X hX => hv X (by simp [hX])) hpw

/-- Build the dyadic `MergeTree (ferroX l)` for box `(k, m)` when it is nonempty (recursion on `J - k`). -/
noncomputable def buildDyadicTree (l J : ℕ) (hJ : l + 3 ≤ 2 ^ J) :
    (d : ℕ) → (k : ℕ) → k + d = J → (m : Fin 3 → ℕ) →
    Option (MergeTree (ferroX l))
  | 0, k, hk, m =>
    if hne : (dyBox l k m).Nonempty then
      some (MergeTree.leaf hne.choose)
    else
      none
  | d + 1, k, hk, m =>
    let childList : List (MergeTree (ferroX l)) :=
      (Finset.univ : Finset (Fin 3 → Fin 2)).toList.filterMap fun b =>
        buildDyadicTree l J hJ d (k + 1) (by omega) (fun i => 2 * m i + (b i).val)
    if hne : childList ≠ [] then
      some (foldTrees childList hne)
    else
      none

lemma buildDyadicTree_spec (l J : ℕ) (hJ : l + 3 ≤ 2 ^ J) :
    ∀ (d k : ℕ) (hk : k + d = J) (m : Fin 3 → ℕ),
      (buildDyadicTree l J hJ d k hk m = none → dyBox l k m = ∅) ∧
      (∀ T, buildDyadicTree l J hJ d k hk m = some T → T.Valid ∧ T.leaves = dyBox l k m) := by
  intro d; induction d with
  | zero =>
    intro k hk m
    have hkeq : k = J := by omega
    subst k
    constructor
    · intro h
      unfold buildDyadicTree at h
      split_ifs at h with hne
      exact Finset.not_nonempty_iff_eq_empty.mp hne
    · intro T hT
      unfold buildDyadicTree at hT
      split_ifs at hT with hne
      have hT_eq : T = MergeTree.leaf hne.choose := Option.some.inj hT.symm
      subst hT_eq
      refine ⟨trivial, ?_⟩
      set x0 : ferroX l := hne.choose
      have hx0 : x0 ∈ dyBox l J m := hne.choose_spec
      have hcard1 : ∀ y ∈ dyBox l J m, y = x0 := by
        intro y hy
        have hch := hx0
        simp only [dyBox, boxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy hch
        ext i
        have hdiff := dyHi_sub_dyLo_le_one (l + 3) J (m i) hJ
        have hyi := hy i
        have hchi := hch i
        have hval : (y i).val = (x0 i).val := by omega
        exact ZMod.val_injective (l + 3) hval
      ext y; simp only [MergeTree.leaves, Finset.mem_singleton]
      exact ⟨fun hy => hy ▸ hx0, hcard1 y⟩
  | succ d ih_spec =>
    intro k hk m
    unfold buildDyadicTree
    set bs : List (Fin 3 → Fin 2) := (Finset.univ : Finset (Fin 3 → Fin 2)).toList
    set childList : List (MergeTree (ferroX l)) :=
      bs.filterMap fun b => buildDyadicTree l J hJ d (k + 1) (by omega) (fun i => 2 * m i + (b i).val)
    have hmem_bs : ∀ b : Fin 3 → Fin 2, b ∈ bs := fun b => Finset.mem_toList.mpr (Finset.mem_univ b)
    have hnd_bs : bs.Nodup := Finset.nodup_toList _
    have hchild_spec : ∀ T ∈ childList,
        ∃ b : Fin 3 → Fin 2, buildDyadicTree l J hJ d (k + 1) (by omega) (fun i => 2 * m i + (b i).val) = some T ∧
          T.Valid ∧ T.leaves = dyBox l (k + 1) (fun i => 2 * m i + (b i).val) := by
      intro T hT
      rw [List.mem_filterMap] at hT
      rcases hT with ⟨b, _, hb⟩
      exact ⟨b, hb, (ih_spec (k + 1) (by omega) _).2 T hb⟩
    have hunion_eq : (childList.map MergeTree.leaves).foldr (· ∪ ·) ∅ = dyBox l k m := by
      rw [dyBox_children_union l k m]
      ext x
      have hfold_mem : ∀ (L : List (Finset (ferroX l))), x ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ S ∈ L, x ∈ S := by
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
        cases hopt : buildDyadicTree l J hJ d (k + 1) (by omega) (fun i => 2 * m i + (b i).val) with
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
        have hpw_b : bs.Pairwise (· ≠ ·) := hnd_bs
        have hfm : ∀ (L : List (Fin 3 → Fin 2)), L.Pairwise (· ≠ ·) →
            (L.filterMap fun b => buildDyadicTree l J hJ d (k + 1) (by omega) (fun i => 2 * m i + (b i).val)).Pairwise
              (fun T₁ T₂ => Disjoint T₁.leaves T₂.leaves) := by
          intro L hL; induction L with
          | nil => simp
          | cons b tl ih =>
            rw [List.pairwise_cons] at hL
            simp only [List.filterMap_cons]
            cases hopt : buildDyadicTree l J hJ d (k + 1) (by omega) (fun i => 2 * m i + (b i).val) with
            | none => exact ih hL.2
            | some T₁ =>
              rw [List.pairwise_cons]
              refine ⟨fun T₂ hT₂ => ?_, ih hL.2⟩
              rw [List.mem_filterMap] at hT₂
              rcases hT₂ with ⟨b₂, hb₂, hopt₂⟩
              have hne_b : b ≠ b₂ := hL.1 b₂ hb₂
              have hne_m : (fun i => 2 * m i + (b i).val) ≠ (fun i => 2 * m i + (b₂ i).val) := by
                intro h; apply hne_b; ext i
                have hi := congr_fun h i; omega
              rw [((ih_spec (k + 1) (by omega) _).2 T₁ hopt).2,
                  ((ih_spec (k + 1) (by omega) _).2 T₂ hopt₂).2]
              exact dyBox_disjoint hne_m
        exact hfm bs hpw_b
      refine ⟨foldTrees_valid childList hne (fun X hX => by
        rcases hchild_spec X hX with ⟨_, _, hv, _⟩; exact hv) hpw, ?_⟩
      rw [foldTrees_leaves, hunion_eq]
    · refine ⟨fun _ => ?_, fun T hT => by cases hT⟩
      push Not at hne
      rw [hne] at hunion_eq
      simpa using hunion_eq.symm

/-- For any valid tree `T` built by `foldTrees`, characterize `treeEnergy`, `treeGeomProd`,
and `subtreeDefectSum` in terms of the folded child list! -/
private lemma foldTrees_energy_geom_defect {α : Type*} [DecidableEq α]
    (w c : MergeTree α → ℝ) (hw_pos : ∀ S, 0 < w S) (hc_nn : ∀ S, 0 ≤ c S)
    {w0 : ℝ} (hw0_pos : 0 < w0) :
    ∀ (L : List (MergeTree α)) (hL : L ≠ []),
      (∀ T ∈ L, T.Valid) →
      L.Pairwise (fun T₁ T₂ => Disjoint T₁.leaves T₂.leaves) →
      -- Every merge node created by folding `L` has `w` equal to `w0`:
      (∀ S, (∃ A B, S = MergeTree.node A B ∧ A.leaves ∪ B.leaves ⊆ (foldTrees L hL).leaves ∧
          ¬ ∃ T ∈ L, S.leaves ⊆ T.leaves) → w S = w0) →
      -- Every child `T ∈ L` already satisfies `treeEnergy w T ≤ subtreeDefectSum c T`:
      (∀ T ∈ L, ∀ i : ChainIdx T, treeEnergy w T i ≤ subtreeDefectSum c T i) →
      -- If `2 ≤ L.length`, the root gets `w0 ≤ c (foldTrees L hL)`:
      (2 ≤ L.length → w0 ≤ c (foldTrees L hL)) →
      (∀ i : ChainIdx (foldTrees L hL),
        treeEnergy w (foldTrees L hL) i ≤ subtreeDefectSum c (foldTrees L hL) i) ∧
      treeGeomProd w (foldTrees L hL) =
        (L.map (treeGeomProd w)).prod * (1 / (1 - Real.exp (-w0))) ^ (L.length - 1) := by
  intro L hL hv hpw hw_merge hchild_le hc_root
  -- Stronger inductive statement on `L` with an explicit accumulator `acc`!
  have hfold_gen : ∀ (acc : MergeTree α) (rest : List (MergeTree α)),
      acc.Valid → (∀ T ∈ rest, T.Valid) →
      (acc :: rest).Pairwise (fun T₁ T₂ => Disjoint T₁.leaves T₂.leaves) →
      (∀ S, (∃ A B, S = MergeTree.node A B ∧ A.leaves ∪ B.leaves ⊆ (foldTrees (acc :: rest) (List.cons_ne_nil _ _)).leaves ∧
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
      refine ⟨fun i => ⟨i, fun _ h => by simp at h, by simp [foldTrees, foldTreesAux], by simp [foldTrees, foldTreesAux]⟩,
        by simp [foldTrees, foldTreesAux]⟩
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
          · rcases U.leaves_nonempty with ⟨x, hx⟩
            exact Finset.disjoint_left.mp hdisj_aU (hsub (Finset.mem_union_right _ hx)) hx
          · simp only [List.mem_cons] at hT
            rcases hT with rfl | hTrest
            · rcases acc.leaves_nonempty with ⟨x, hx⟩
              exact Finset.disjoint_left.mp hdisj_aU hx (hsub (Finset.mem_union_left _ hx))
            · rcases acc.leaves_nonempty with ⟨x, hx⟩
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
      obtain ⟨hih_idx, hih_geom⟩ := ih (MergeTree.node acc U) hnode_valid (fun X hX => hrest X (by simp [hX])) hnode_pw hw_next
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
            rcases T.leaves_nonempty with ⟨x, hx⟩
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

/-- Dyadic level of a subtree `S`: largest `k < J` such that `S.leaves ⊆ dyBox l k m` for some `m`. -/
noncomputable def dyadicLevel (l J : ℕ) (S : MergeTree (ferroX l)) : ℕ :=
  if h : ((Finset.range J).filter fun k => ∃ m : Fin 3 → ℕ, S.leaves ⊆ dyBox l k m).Nonempty then
    ((Finset.range J).filter fun k => ∃ m : Fin 3 → ℕ, S.leaves ⊆ dyBox l k m).max' h
  else 0

lemma dyadicLevel_lt {l J : ℕ} (hJ : 1 ≤ J) (S : MergeTree (ferroX l)) :
    dyadicLevel l J S < J := by
  unfold dyadicLevel
  split_ifs with h
  · exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ h)).1
  · omega

lemma dyadicLevel_eq_of_split {l J k : ℕ} (hk : k < J) (m : Fin 3 → ℕ)
    (S : MergeTree (ferroX l)) (hsub : S.leaves ⊆ dyBox l k m)
    (hnot_child : ¬ ∃ b : Fin 3 → Fin 2, S.leaves ⊆ dyBox l (k + 1) (fun i => 2 * m i + (b i).val)) :
    dyadicLevel l J S = k := by
  set F := (Finset.range J).filter fun j => ∃ m' : Fin 3 → ℕ, S.leaves ⊆ dyBox l j m'
  have hk_mem : k ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, m, hsub⟩
  have hne : F.Nonempty := ⟨k, hk_mem⟩
  unfold dyadicLevel
  dsimp only [F] at hne
  simp only [hne, ↓reduceDIte]
  refine le_antisymm ?_ (Finset.le_max' F k hk_mem)
  rw [Finset.max'_le_iff]
  intro j hj
  by_contra hgt
  push Not at hgt
  have hkj : k + 1 ≤ j := by omega
  rcases (Finset.mem_filter.mp hj).2 with ⟨m', hm'⟩
  -- Any box at level `j ≥ k + 1` is contained in some box at level `k + 1`!
  have hbox_sub : ∀ (d : ℕ) (m0 : Fin 3 → ℕ),
      dyBox l (k + 1 + d) m0 ⊆ dyBox l (k + 1) (fun i => m0 i / 2 ^ d) := by
    intro d; induction d with
    | zero => intro m0; simp
    | succ d ih =>
      intro m0
      have h1 : dyBox l (k + 1 + d + 1) m0 ⊆ dyBox l (k + 1 + d) (fun i => m0 i / 2) := by
        rw [dyBox_children_union l (k + 1 + d)]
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
  have hsub_k1 : S.leaves ⊆ dyBox l (k + 1) (fun i => m' i / 2 ^ (j - (k + 1))) := by
    have heq : k + 1 + (j - (k + 1)) = j := by omega
    refine hm'.trans ?_
    simpa only [heq] using hbox_sub (j - (k + 1)) m'
  -- Since `S.leaves` is nonempty, `dyBox l (k + 1) m1` intersects `dyBox l k m`, so `m1 i / 2 = m i`!
  have hS_ne : S.leaves.Nonempty := by
    have hgen : ∀ T : MergeTree (ferroX l), T.leaves.Nonempty := by
      intro T; induction T with
      | leaf x => exact ⟨x, Finset.mem_singleton_self x⟩
      | node A B ihA _ => rcases ihA with ⟨x, hx⟩; exact ⟨x, Finset.mem_union_left _ hx⟩
    exact hgen S
  rcases hS_ne with ⟨x0, hx0⟩
  set m1 : Fin 3 → ℕ := fun i => m' i / 2 ^ (j - (k + 1))
  have hx0_k : x0 ∈ dyBox l k m := hsub hx0
  have hx0_k1 : x0 ∈ dyBox l (k + 1) m1 := hsub_k1 hx0
  rw [dyBox_children_union l k m, Finset.mem_biUnion] at hx0_k
  rcases hx0_k with ⟨b, _, hx0_b⟩
  have hm1_eq : m1 = fun i => 2 * m i + (b i).val := by
    by_contra hne_m
    exact Finset.disjoint_left.mp (dyBox_disjoint hne_m) hx0_k1 hx0_b
  rw [hm1_eq] at hsub_k1
  exact hnot_child ⟨b, hsub_k1⟩

/-- Helper: elementary dyadic geometric series bound. -/
private lemma dyadic_min_sum_le {J : ℕ} {u : ℕ → ℝ} (hu_pos : ∀ k, 0 < u k)
    (hstep : ∀ k, u (k + 1) = u k / 2) :
    (∑ k ∈ (Finset.range J).filter (fun k => u k ≤ 1), u k) ≤ 2 ∧
    (∑ k ∈ (Finset.range J).filter (fun k => 1 < u k), (u k)⁻¹) ≤ 2 := by
  have hpow : ∀ a b : ℕ, a ≤ b → u b = u a * (1 / 2 : ℝ) ^ (b - a) := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    rw [Nat.add_sub_cancel_left]
    induction d with
    | zero => simp
    | succ d ih => rw [← add_assoc, hstep, ih, pow_succ]; ring
  constructor
  · set S := (Finset.range J).filter (fun k => u k ≤ 1)
    by_cases hne : S.Nonempty
    · set k0 := S.min' hne
      have hk0_mem : k0 ∈ S := Finset.min'_mem S hne
      have hk0_le1 : u k0 ≤ 1 := (Finset.mem_filter.mp hk0_mem).2
      have hterm : ∀ k ∈ S, u k ≤ (1 / 2 : ℝ) ^ (k - k0) := by
        intro k hk
        have hle : k0 ≤ k := Finset.min'_le S k hk
        rw [hpow k0 k hle]
        exact mul_le_of_le_one_left (by positivity) hk0_le1
      have hsub : S.image (fun k => k - k0) ⊆ Finset.range J := by
        intro d hd; rw [Finset.mem_image] at hd
        rcases hd with ⟨k, hk, rfl⟩
        have hkJ : k < J := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
        exact Finset.mem_range.mpr (by omega)
      have hinj : Set.InjOn (fun k => k - k0) S := by
        intro a ha b hb heq
        dsimp only at heq
        have ha' : k0 ≤ a := Finset.min'_le S a ha
        have hb' : k0 ≤ b := Finset.min'_le S b hb
        omega
      calc ∑ k ∈ S, u k ≤ ∑ k ∈ S, (1 / 2 : ℝ) ^ (k - k0) := Finset.sum_le_sum hterm
        _ = ∑ d ∈ S.image (fun k => k - k0), (1 / 2 : ℝ) ^ d := (Finset.sum_image hinj).symm
        _ ≤ ∑ d ∈ Finset.range J, (1 / 2 : ℝ) ^ d :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ 2 := by
            rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            have h1 : ((1 / 2 : ℝ) ^ J - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ J) := by ring
            have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ J := by positivity
            linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; norm_num
  · set S := (Finset.range J).filter (fun k => 1 < u k)
    by_cases hne : S.Nonempty
    · set k1 := S.max' hne
      have hk1_mem : k1 ∈ S := Finset.max'_mem S hne
      have hk1_gt1 : 1 < u k1 := (Finset.mem_filter.mp hk1_mem).2
      have hterm : ∀ k ∈ S, (u k)⁻¹ ≤ (1 / 2 : ℝ) ^ (k1 - k) := by
        intro k hk
        have hle : k ≤ k1 := Finset.le_max' S k hk
        have h1 := hpow k k1 hle
        have hinv : (u k)⁻¹ = (u k1)⁻¹ * (1 / 2 : ℝ) ^ (k1 - k) := by
          rw [h1, mul_inv]
          have hne0 : (1 / 2 : ℝ) ^ (k1 - k) ≠ 0 := by positivity
          have huk : u k ≠ 0 := (hu_pos k).ne'
          field_simp [hne0, huk]
        rw [hinv]
        have hle1 : (u k1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1_gt1.le
        exact mul_le_of_le_one_left (by positivity) hle1
      have hsub : S.image (fun k => k1 - k) ⊆ Finset.range J := by
        intro d hd; rw [Finset.mem_image] at hd
        rcases hd with ⟨k, hk, rfl⟩
        have hk1J : k1 < J := Finset.mem_range.mp (Finset.mem_filter.mp hk1_mem).1
        exact Finset.mem_range.mpr (by omega)
      have hinj : Set.InjOn (fun k => k1 - k) S := by
        intro a ha b hb heq
        dsimp only at heq
        have ha' : a ≤ k1 := Finset.le_max' S a ha
        have hb' : b ≤ k1 := Finset.le_max' S b hb
        omega
      calc ∑ k ∈ S, (u k)⁻¹ ≤ ∑ k ∈ S, (1 / 2 : ℝ) ^ (k1 - k) := Finset.sum_le_sum hterm
        _ = ∑ d ∈ S.image (fun k => k1 - k), (1 / 2 : ℝ) ^ d := (Finset.sum_image hinj).symm
        _ ≤ ∑ d ∈ Finset.range J, (1 / 2 : ℝ) ^ d :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ 2 := by
            rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            have h1 : ((1 / 2 : ℝ) ^ J - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ J) := by ring
            have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ J := by positivity
            linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; norm_num

/-- Explicit universal constant for the thermal trace upper bound. -/
def ferroC : ℝ := 7 * (2 * 385 * 24 * (384 : ℝ) ^ 4 + 776)

lemma ferroC_pos : 0 < ferroC := by unfold ferroC; norm_num

/-- Single-scale log-geometric factor bound at dyadic scale parameter `u > 0`. -/
private lemma log_geom_term_bound {u lam : ℝ} (hu_pos : 0 < u)
    (hlam_eq : lam = (1 / 384 : ℝ) * min u u⁻¹ / u ^ 2) :
    u ^ (-3 : ℤ) * Real.log (1 / (1 - Real.exp (-lam))) ≤
      if u ≤ 1 then (385 * 24 * (384 : ℝ) ^ 4) * u else 388 * u⁻¹ := by
  have hmin_pos : 0 < min u u⁻¹ := lt_min hu_pos (inv_pos.mpr hu_pos)
  have hlam_pos : 0 < lam := by rw [hlam_eq]; positivity
  split_ifs with hu1
  · have hmin_eq : min u u⁻¹ = u :=
      min_eq_left (hu1.trans (one_le_inv₀ hu_pos |>.mpr hu1))
    have hlam_val : lam = 1 / (384 * u) := by
      rw [hlam_eq, hmin_eq]; field_simp [hu_pos.ne']
    have hlam_ge : (1 / 384 : ℝ) ≤ lam := by
      rw [hlam_val, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have hexp_ge : (385 / 384 : ℝ) ≤ Real.exp lam := by
      linarith [Real.add_one_le_exp lam]
    have h1sub : (1 / 385 : ℝ) ≤ 1 - Real.exp (-lam) := by
      rw [Real.exp_neg]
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
    have hexp_neg_le : Real.exp (-lam) ≤ 24 * (384 : ℝ) ^ 4 * u ^ 4 := by
      have h4 := Real.pow_div_factorial_le_exp lam hlam_pos.le 4
      have hfac : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num
      rw [hfac] at h4
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
      refine le_trans ?_ h4
      rw [hlam_val]
      have hne : (384 : ℝ) * u ≠ 0 := by positivity
      have heq : (24 * (384 : ℝ) ^ 4 * u ^ 4)⁻¹ = (1 / (384 * u)) ^ 4 / 24 := by
        field_simp [hne]
      rw [heq]
    have h1 := mul_le_mul_of_nonneg_left (hlog_le.trans (mul_le_mul_of_nonneg_left hexp_neg_le (by norm_num)))
      (zpow_nonneg hu_pos.le (-3 : ℤ))
    refine h1.trans_eq ?_
    simp only [zpow_neg]
    field_simp [hu_pos.ne']
  · push Not at hu1
    have hmin_eq : min u u⁻¹ = u⁻¹ :=
      min_eq_right ((inv_le_one_of_one_le₀ hu1.le).trans hu1.le)
    have hlam_val : lam = 1 / (384 * u ^ 3) := by
      rw [hlam_eq, hmin_eq]; field_simp [hu_pos.ne']
    have h1sub : lam / (1 + lam) ≤ 1 - Real.exp (-lam) := by
      rw [Real.exp_neg]
      have h1 : (Real.exp lam)⁻¹ ≤ (1 + lam)⁻¹ := inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp lam])
      have h2 : lam / (1 + lam) = 1 - (1 + lam)⁻¹ := by field_simp [(by linarith : 1 + lam ≠ 0)]; ring
      linarith
    have hdiv_le : 1 / (1 - Real.exp (-lam)) ≤ 385 * u ^ 3 := by
      have hlt1 : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam_pos)
      have h1 : 1 / (1 - Real.exp (-lam)) ≤ 1 / (lam / (1 + lam)) :=
        div_le_div_of_nonneg_left zero_le_one (div_pos hlam_pos (by linarith)) h1sub
      have h2 : 1 / (lam / (1 + lam)) = 1 + 1 / lam := by
        field_simp [hlam_pos.ne', (by linarith : 1 + lam ≠ 0)]; ring
      have h3 : 1 / lam = 384 * u ^ 3 := by rw [hlam_val]; field_simp [hu_pos.ne']
      have h4 : (1 : ℝ) ≤ u ^ 3 := one_le_pow₀ hu1.le
      linarith
    have hlog_le : Real.log (1 / (1 - Real.exp (-lam))) ≤ 388 * u := by
      have hlt1 : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam_pos)
      have h1 : Real.log (1 / (1 - Real.exp (-lam))) ≤ Real.log (385 * u ^ 3) :=
        Real.log_le_log (div_pos one_pos (by linarith)) hdiv_le
      rw [Real.log_mul (by norm_num) (pow_ne_zero 3 hu_pos.ne'), Real.log_pow] at h1
      have hlog385 : Real.log 385 ≤ 385 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 385)]
      have hlogu : Real.log u ≤ u := by linarith [Real.log_le_sub_one_of_pos hu_pos]
      push_cast at h1; nlinarith [h1, hlog385, hlogu, hu1]
    have h1 := mul_le_mul_of_nonneg_left hlog_le (zpow_nonneg hu_pos.le (-3 : ℤ))
    have h2 : u ^ (-3 : ℤ) * (388 * u) = 388 * (u ^ 2)⁻¹ := by
      simp only [zpow_neg]
      field_simp [hu_pos.ne']
    have h3 : (u ^ 2)⁻¹ ≤ u⁻¹ := inv_anti₀ hu_pos (by nlinarith [hu1])
    nlinarith [h1, h2, h3]

/-- Induction on dyadic tree depth `d`: compares `treeEnergy` against `subtreeDefectSum`
and bounds `treeGeomProd` by the dyadic product over levels `[k, J)`. -/
private lemma dyadic_tree_ind_bound (l J : ℕ) (hR_le : l + 3 ≤ 2 ^ J)
    {t : ℝ} (ht_pos : 0 < t) (muk : ℕ → ℝ) (hmuk_pos : ∀ k, 0 < muk k) :
    let w_u : MergeTree (ferroX l) → ℝ := fun S => muk (dyadicLevel l J S)
    let w_t : MergeTree (ferroX l) → ℝ := fun S => t * w_u S
    let c_box : MergeTree (ferroX l) → ℝ := fun S =>
      ∑ k ∈ Finset.range J, ∑ m : Fin 3 → Fin (2 ^ k),
        if S.leaves = dyBox l k (fun i => (m i).val) then muk k else 0
    ∀ (d k : ℕ) (hk : k + d = J) (m : Fin 3 → ℕ) (_hm : ∀ i, m i < 2 ^ k) (T : MergeTree (ferroX l)),
      buildDyadicTree l J hR_le d k hk m = some T →
      (∀ i : ChainIdx T, treeEnergy w_u T i ≤ subtreeDefectSum c_box T i) ∧
      treeGeomProd w_t T ≤ ∏ j ∈ Finset.Ico k J, (1 / (1 - Real.exp (-(t * muk j)))) ^ (7 * 8 ^ (j - k)) := by
  intro w_u w_t c_box
  have hw_u_pos : ∀ S, 0 < w_u S := fun S => hmuk_pos _
  have hw_t_pos : ∀ S, 0 < w_t S := fun S => mul_pos ht_pos (hw_u_pos S)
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
    unfold buildDyadicTree at hT
    split_ifs at hT with hne
    have hT_eq : T = MergeTree.leaf hne.choose := Option.some.inj hT.symm
    subst hT_eq
    refine ⟨fun ⟨_, lbl⟩ => by cases lbl; simp [treeEnergy, treeEnergyLabel, subtreeDefectSum, subtreeDefectSumLabel], ?_⟩
    simp [treeGeomProd]
  | succ d ih =>
    intro k hk m hm T hT
    have hkJ : k < J := by omega
    unfold buildDyadicTree at hT
    dsimp only at hT
    set bs : List (Fin 3 → Fin 2) := (Finset.univ : Finset (Fin 3 → Fin 2)).toList
    set childList : List (MergeTree (ferroX l)) :=
      bs.filterMap fun b => buildDyadicTree l J hR_le d (k + 1) (by omega) (fun i => 2 * m i + (b i).val)
    split_ifs at hT with hne
    have hT_eq : T = foldTrees childList hne := Option.some.inj hT.symm
    subst hT_eq
    have hT_leaves : (foldTrees childList hne).leaves = dyBox l k m :=
      ((buildDyadicTree_spec l J hR_le (d + 1) k hk m).2 _ (by unfold buildDyadicTree; simp [bs, childList, hne])).2
    have hchild_valid : ∀ C ∈ childList, C.Valid := by
      intro C hC; rw [List.mem_filterMap] at hC
      rcases hC with ⟨b, _, hb⟩
      exact ((buildDyadicTree_spec l J hR_le d (k + 1) (by omega) _).2 C hb).1
    have hchild_pw : childList.Pairwise (fun T₁ T₂ => Disjoint T₁.leaves T₂.leaves) := by
      have hnd : bs.Nodup := Finset.nodup_toList _
      have hfm : ∀ (L : List (Fin 3 → Fin 2)), L.Pairwise (· ≠ ·) →
          (L.filterMap fun b => buildDyadicTree l J hR_le d (k + 1) (by omega) (fun i => 2 * m i + (b i).val)).Pairwise
            (fun T₁ T₂ => Disjoint T₁.leaves T₂.leaves) := by
        intro L hL; induction L with
        | nil => simp
        | cons b tl ihL =>
          rw [List.pairwise_cons] at hL
          simp only [List.filterMap_cons]
          cases hopt : buildDyadicTree l J hR_le d (k + 1) (by omega) (fun i => 2 * m i + (b i).val) with
          | none => exact ihL hL.2
          | some T₁ =>
            rw [List.pairwise_cons]
            refine ⟨fun T₂ hT₂ => ?_, ihL hL.2⟩
            rw [List.mem_filterMap] at hT₂
            rcases hT₂ with ⟨b₂, hb₂, hopt₂⟩
            have hne_b : b ≠ b₂ := hL.1 b₂ hb₂
            have hne_m : (fun i => 2 * m i + (b i).val) ≠ (fun i => 2 * m i + (b₂ i).val) := by
              intro h; apply hne_b; ext i; have := congr_fun h i; omega
            rw [((buildDyadicTree_spec l J hR_le d (k + 1) (by omega) _).2 T₁ hopt).2,
                ((buildDyadicTree_spec l J hR_le d (k + 1) (by omega) _).2 T₂ hopt₂).2]
            exact dyBox_disjoint hne_m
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
        ¬ ∃ C ∈ childList, S.leaves ⊆ C.leaves) → dyadicLevel l J S = k := by
      rintro S ⟨A, B, rfl, hsub, hnot⟩
      rw [hT_leaves] at hsub
      refine dyadicLevel_eq_of_split hkJ m (MergeTree.node A B) hsub ?_
      rintro ⟨b, hb_sub⟩
      cases hopt : buildDyadicTree l J hR_le d (k + 1) (by omega) (fun i => 2 * m i + (b i).val) with
      | none =>
        have hemp := (buildDyadicTree_spec l J hR_le d (k + 1) (by omega) _).1 hopt
        rw [hemp] at hb_sub
        rcases A.leaves_nonempty with ⟨x, hx⟩
        exact Finset.notMem_empty x (hb_sub (Finset.mem_union_left _ hx))
      | some C =>
        have hC_mem : C ∈ childList := List.mem_filterMap.mpr ⟨b, Finset.mem_toList.mpr (Finset.mem_univ b), hopt⟩
        have hC_leaves := ((buildDyadicTree_spec l J hR_le d (k + 1) (by omega) _).2 C hopt).2
        exact hnot ⟨C, hC_mem, hC_leaves.symm ▸ hb_sub⟩
    have hc_root : muk k ≤ c_box (foldTrees childList hne) := by
      dsimp only [c_box]
      let g : ℕ → ℝ := fun k' => ∑ m' : Fin 3 → Fin (2 ^ k'),
        if (foldTrees childList hne).leaves = dyBox l k' (fun i => (m' i).val) then muk k' else 0
      have h1 : g k ≤ ∑ k' ∈ Finset.range J, g k' :=
        Finset.single_le_sum (f := g) (fun k' _ => Finset.sum_nonneg fun m' _ => by
          split_ifs
          · exact (hmuk_pos k').le
          · exact le_rfl) (Finset.mem_range.mpr hkJ)
      have h2 : muk k ≤ g k := by
        dsimp only [g]
        let m0 : Fin 3 → Fin (2 ^ k) := fun i => ⟨m i, hm i⟩
        have hm0_val : (if (foldTrees childList hne).leaves = dyBox l k (fun i => (m0 i).val) then muk k else 0) = muk k := by
          rw [hT_leaves]; simp [m0]
        calc muk k = (if (foldTrees childList hne).leaves = dyBox l k (fun i => (m0 i).val) then muk k else 0) := hm0_val.symm
          _ ≤ ∑ m' : Fin 3 → Fin (2 ^ k),
                if (foldTrees childList hne).leaves = dyBox l k (fun i => (m' i).val) then muk k else 0 :=
              Finset.single_le_sum
                (f := fun m' : Fin 3 → Fin (2 ^ k) => if (foldTrees childList hne).leaves = dyBox l k (fun i => (m' i).val) then muk k else 0)
                (fun m' _ => by split_ifs; exact (hmuk_pos k).le; exact le_rfl) (Finset.mem_univ m0)
      exact h2.trans h1
    have hfold_u := foldTrees_energy_geom_defect w_u c_box hw_u_pos hc_box_nn (hmuk_pos k)
      childList hne hchild_valid hchild_pw
      (fun S hS => by dsimp only [w_u]; rw [hlevel_merge S hS])
      (fun C hC => (hchild_ih C hC).1)
      (fun _ => hc_root)
    have hfold_t := foldTrees_energy_geom_defect w_t (fun S => t * c_box S) hw_t_pos
      (fun S => mul_nonneg ht_pos.le (hc_box_nn S)) (mul_pos ht_pos (hmuk_pos k))
      childList hne hchild_valid hchild_pw
      (fun S hS => by dsimp only [w_t, w_u]; rw [hlevel_merge S hS])
      (fun C hC i => by
        have hscale_E : ∀ (X : MergeTree (ferroX l)) (idx : ChainIdx X),
            treeEnergy w_t X idx = t * treeEnergy w_u X idx := by
          intro X ⟨_, lbl⟩
          induction lbl with
          | leaf _ => simp [treeEnergy, treeEnergyLabel]
          | node _ _ _ ihA ihB =>
            simp only [treeEnergy, treeEnergyLabel, w_t] at ihA ihB ⊢; linarith
        have hscale_D : ∀ (X : MergeTree (ferroX l)) (idx : ChainIdx X),
            subtreeDefectSum (fun S => t * c_box S) X idx = t * subtreeDefectSum c_box X idx := by
          intro X ⟨_, lbl⟩
          induction lbl with
          | leaf _ => simp [subtreeDefectSum, subtreeDefectSumLabel]
          | node _ _ _ ihA ihB =>
            simp only [subtreeDefectSum, subtreeDefectSumLabel] at ihA ihB ⊢; linarith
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
        have hgen : ∀ (L' : List (MergeTree (ferroX l))),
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
    exact mul_le_mul hprod_le hpow7 (pow_nonneg (by linarith [hge1 k]) _) (by linarith [pow_nonneg (by linarith : (0 : ℝ) ≤ P_child) 8])

/-- Subtree weighted Casimir quadratic form is dominated by `⟨v, hamH l *ᵥ v⟩`. -/
private lemma dyadic_casimir_le_ham (l J : ℕ) (hpow_lt : ∀ k < J, 2 ^ k < l + 3)
    (T0 : MergeTree (ferroX l)) (hT0_valid : T0.Valid) (hT0_leaves : T0.leaves = Finset.univ)
    (ak muk : ℕ → ℝ) (hak_pos : ∀ k, 0 < ak k) (hmuk_pos : ∀ k, 0 < muk k)
    (hsum_ak : ∑ k ∈ Finset.range J, ak k ≤ 1)
    (hmuk_def : ∀ k, muk k = ak k / (96 * (((l + 3 : ℕ) : ℝ) / ((2 : ℝ) ^ k)) ^ 2))
    (v : EuclideanSpace ℝ (ferroX l → Bool)) :
    let φ_univ : (ferroX l → Bool) ≃ (T0.leaves → Bool) :=
      { toFun := fun η x => η x.1
        invFun := fun η x => η ⟨x, hT0_leaves.symm ▸ Finset.mem_univ x⟩
        left_inv := fun _ => by ext x; rfl
        right_inv := fun _ => by ext ⟨x, _⟩; rfl }
    let v' : (T0.leaves → Bool) → ℝ := fun η => v.ofLp (φ_univ.symm η)
    let c_box : MergeTree (ferroX l) → ℝ := fun S =>
      ∑ k ∈ Finset.range J, ∑ m : Fin 3 → Fin (2 ^ k),
        if S.leaves = dyBox l k (fun i => (m i).val) then muk k else 0
    dotProduct v' (weightedCasimirOp c_box T0 (Finset.Subset.refl _) v') ≤
      dotProduct v.ofLp ((hamH l).mulVec v.ofLp) := by
  intro φ_univ v' c_box
  set R : ℕ := l + 3
  let lk : ℕ → ℝ := fun k => (R : ℝ) / ((2 : ℝ) ^ k)
  have hlk_pos : ∀ k, 0 < lk k := fun k => div_pos (Nat.cast_pos.mpr (by omega)) (by positivity)
  have hsub_cas : ∀ (S : Finset (ferroX l)) (hS : S ⊆ T0.leaves),
      dotProduct v' (casimirSub hS v') =
      (1 / 2 : ℝ) * ∑ x ∈ S, ∑ y ∈ S, dotProduct v.ofLp ((edgeH x y).mulVec v.ofLp) := by
    intro S hS
    have hquad : ∀ x y : S,
        ∑ η : T0.leaves → Bool, v' η * (v' η - v' (η ∘ Equiv.swap ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩)) =
        2 * dotProduct v.ofLp ((edgeH x.1 y.1).mulVec v.ofLp) := by
      intro x y
      rw [edgeH_quad_eq x.1 y.1 v.ofLp]
      have heq_f : ∑ η : T0.leaves → Bool, v' η * (v' η - v' (η ∘ Equiv.swap ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩)) =
          ∑ θ : ferroX l → Bool, v.ofLp θ * (v.ofLp θ - v.ofLp (θ ∘ Equiv.swap x.1 y.1)) := by
        refine (Fintype.sum_equiv φ_univ _ _ fun θ => ?_).symm
        have h1 : v' (φ_univ θ) = v.ofLp θ := by dsimp only [v']; rw [Equiv.symm_apply_apply]
        have h2 : v' (φ_univ θ ∘ Equiv.swap ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩) = v.ofLp (θ ∘ Equiv.swap x.1 y.1) := by
          dsimp only [v']
          apply congr_arg v.ofLp
          ext z
          simp only [φ_univ, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, Function.comp, Equiv.swap_apply_def]
          by_cases hzx : z = x.1
          · subst hzx; simp
          · by_cases hzy : z = y.1
            · subst hzy; simp [hzx]
            · have h1' : (⟨z, hT0_leaves.symm ▸ Finset.mem_univ z⟩ : T0.leaves) ≠ ⟨x.1, hS x.2⟩ := by
                intro h; exact hzx (congr_arg Subtype.val h)
              have h2' : (⟨z, hT0_leaves.symm ▸ Finset.mem_univ z⟩ : T0.leaves) ≠ ⟨y.1, hS y.2⟩ := by
                intro h; exact hzy (congr_arg Subtype.val h)
              simp [hzx, hzy, h1', h2']
        rw [h1, h2]
      rw [heq_f]
      have hsq : ∑ θ : ferroX l → Bool, v.ofLp (θ ∘ Equiv.swap x.1 y.1) ^ 2 = ∑ θ : ferroX l → Bool, v.ofLp θ ^ 2 := by
        let ψ : (ferroX l → Bool) ≃ (ferroX l → Bool) :=
          { toFun := fun θ => θ ∘ Equiv.swap x.1 y.1
            invFun := fun θ => θ ∘ Equiv.swap x.1 y.1
            left_inv := fun θ => by ext z; simp
            right_inv := fun θ => by ext z; simp }
        exact Fintype.sum_equiv ψ _ _ (fun _ => rfl)
      have hexp : ∑ θ : ferroX l → Bool, (v.ofLp θ - v.ofLp (θ ∘ Equiv.swap x.1 y.1)) ^ 2 =
          2 * ∑ θ : ferroX l → Bool, v.ofLp θ * (v.ofLp θ - v.ofLp (θ ∘ Equiv.swap x.1 y.1)) := by
        have hA : ∀ θ, (v.ofLp θ - v.ofLp (θ ∘ Equiv.swap x.1 y.1)) ^ 2 =
            v.ofLp θ ^ 2 + v.ofLp (θ ∘ Equiv.swap x.1 y.1) ^ 2 - 2 * (v.ofLp θ * v.ofLp (θ ∘ Equiv.swap x.1 y.1)) := fun _ => by ring
        have hB : ∀ θ, v.ofLp θ * (v.ofLp θ - v.ofLp (θ ∘ Equiv.swap x.1 y.1)) =
            v.ofLp θ ^ 2 - v.ofLp θ * v.ofLp (θ ∘ Equiv.swap x.1 y.1) := fun _ => by ring
        simp_rw [hA, hB, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsq]
        ring
      rw [hexp]; ring
    conv_lhs =>
      unfold dotProduct casimirSub
      simp only [Finset.mul_sum]
    calc ∑ η : T0.leaves → Bool, ∑ x : S, ∑ y : S,
            v' η * ((1 / 4 : ℝ) * (v' η - v' (η ∘ Equiv.swap ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩)))
        = (1 / 4 : ℝ) * ∑ x : S, ∑ y : S,
            ∑ η : T0.leaves → Bool, v' η * (v' η - v' (η ∘ Equiv.swap ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩)) := by
          rw [Finset.mul_sum, Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum, Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun η _ => by ring
      _ = (1 / 4 : ℝ) * ∑ x : S, ∑ y : S, 2 * dotProduct v.ofLp ((edgeH x.1 y.1).mulVec v.ofLp) := by
          congr 1; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hquad x y
      _ = (1 / 2 : ℝ) * ∑ x ∈ S, ∑ y ∈ S, dotProduct v.ofLp ((edgeH x y).mulVec v.ofLp) := by
          have h1 : ∑ x : S, ∑ y : S, (2 : ℝ) * dotProduct v.ofLp ((edgeH x.1 y.1).mulVec v.ofLp) =
              2 * ∑ x ∈ S, ∑ y ∈ S, dotProduct v.ofLp ((edgeH x y).mulVec v.ofLp) := by
            simp only [← Finset.mul_sum]
            congr 1
            rw [← Finset.sum_attach S]
            exact Finset.sum_congr rfl fun x _ =>
              Finset.sum_coe_sort S (fun y => dotProduct v.ofLp ((edgeH x.1 y).mulVec v.ofLp))
          rw [h1]; ring
  have hwc_le : ∀ (T : MergeTree (ferroX l)) (_hT : T.Valid) (hsub : T.leaves ⊆ T0.leaves),
      dotProduct v' (weightedCasimirOp c_box T hsub v') ≤
      ∑ k ∈ Finset.range J, ∑ m : Fin 3 → Fin (2 ^ k),
        if dyBox l k (fun i => (m i).val) ⊆ T.leaves ∧ (dyBox l k (fun i => (m i).val)).Nonempty then
          muk k * (4 / ((dyBox l k (fun i => (m i).val)).card : ℝ)) *
            ((1 / 2 : ℝ) * ∑ x ∈ dyBox l k (fun i => (m i).val), ∑ y ∈ dyBox l k (fun i => (m i).val),
              dotProduct v.ofLp ((edgeH x y).mulVec v.ofLp))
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
          ((1 / 2 : ℝ) * ∑ x ∈ L.leaves ∪ R.leaves, ∑ y ∈ L.leaves ∪ R.leaves, dotProduct v.ofLp ((edgeH x y).mulVec v.ofLp)) =
          ∑ k ∈ Finset.range J, ∑ m : Fin 3 → Fin (2 ^ k),
            if (L.leaves ∪ R.leaves) = dyBox l k (fun i => (m i).val) then
              muk k * (4 / ((dyBox l k (fun i => (m i).val)).card : ℝ)) *
                ((1 / 2 : ℝ) * ∑ x ∈ dyBox l k (fun i => (m i).val), ∑ y ∈ dyBox l k (fun i => (m i).val),
                  dotProduct v.ofLp ((edgeH x y).mulVec v.ofLp))
            else 0 := by
        dsimp only [c_box, MergeTree.leaves]
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases heq : (L.leaves ∪ R.leaves) = dyBox l k (fun i => (m i).val)
        · simp only [heq, ↓reduceIte]
        · simp only [heq, ↓reduceIte, zero_mul]
      rw [hterm_top]
      refine (add_le_add (add_le_add le_rfl hihL) hihR).trans ?_
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun m _ => ?_
      set B := dyBox l k (fun i => (m i).val)
      set val := muk k * (4 / (B.card : ℝ)) *
        ((1 / 2 : ℝ) * ∑ x ∈ B, ∑ y ∈ B, dotProduct v.ofLp ((edgeH x y).mulVec v.ofLp))
      have hval_nn : 0 ≤ val :=
        mul_nonneg (mul_nonneg (hmuk_pos k).le (by positivity))
          (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => edgeH_quad_nonneg _ _ _))
      have hLne : L.leaves.Nonempty := L.leaves_nonempty
      have hRne : R.leaves.Nonempty := R.leaves_nonempty
      have hLR_ne : (L.leaves ∪ R.leaves).Nonempty := hLne.mono Finset.subset_union_left
      by_cases h1 : L.leaves ∪ R.leaves = B
      · have hnotL : ¬ (B ⊆ L.leaves) := by
          intro hBL; rcases hRne with ⟨x, hx⟩
          exact Finset.disjoint_left.mp hdisj (hBL (h1 ▸ Finset.mem_union_right _ hx)) hx
        have hnotR : ¬ (B ⊆ R.leaves) := by
          intro hBR; rcases hLne with ⟨x, hx⟩
          exact Finset.disjoint_left.mp hdisj hx (hBR (h1 ▸ Finset.mem_union_left _ hx))
        have hok : B ⊆ L.leaves ∪ R.leaves ∧ B.Nonempty := ⟨h1.symm.subset, h1 ▸ hLR_ne⟩
        simp [h1, hnotL, hnotR, hok]
      · by_cases h2 : B ⊆ L.leaves ∧ B.Nonempty
        · have hnotR : ¬ (B ⊆ R.leaves) := by
            intro hBR; rcases h2.2 with ⟨x, hx⟩
            exact Finset.disjoint_left.mp hdisj (h2.1 hx) (hBR hx)
          have hok : B ⊆ L.leaves ∪ R.leaves ∧ B.Nonempty := ⟨h2.1.trans Finset.subset_union_left, h2.2⟩
          simp [h1, h2, hnotR, hok]
        · by_cases h3 : B ⊆ R.leaves ∧ B.Nonempty
          · have hnotL : ¬ (B ⊆ L.leaves) := fun hBL => h2 ⟨hBL, h3.2⟩
            have hok : B ⊆ L.leaves ∪ R.leaves ∧ B.Nonempty := ⟨h3.1.trans Finset.subset_union_right, h3.2⟩
            simp [h1, hnotL, h3, hok]
          · simp only [h1, h2, h3, ↓reduceIte, add_zero]
            split_ifs <;> linarith [hval_nn]
  refine (hwc_le T0 hT0_valid (Finset.Subset.refl _)).trans ?_
  have hlevel_le : ∀ k ∈ Finset.range J,
      (∑ m : Fin 3 → Fin (2 ^ k),
        if dyBox l k (fun i => (m i).val) ⊆ T0.leaves ∧ (dyBox l k (fun i => (m i).val)).Nonempty then
          muk k * (4 / ((dyBox l k (fun i => (m i).val)).card : ℝ)) *
            ((1 / 2 : ℝ) * ∑ x ∈ dyBox l k (fun i => (m i).val), ∑ y ∈ dyBox l k (fun i => (m i).val),
              dotProduct v.ofLp ((edgeH x y).mulVec v.ofLp))
        else 0) ≤ ak k * dotProduct v.ofLp ((hamH l).mulVec v.ofLp) := by
    intro k hk
    have hkJ : k < J := Finset.mem_range.mp hk
    have hbox_le : ∀ m : Fin 3 → Fin (2 ^ k),
        (if dyBox l k (fun i => (m i).val) ⊆ T0.leaves ∧ (dyBox l k (fun i => (m i).val)).Nonempty then
          muk k * (4 / ((dyBox l k (fun i => (m i).val)).card : ℝ)) *
            ((1 / 2 : ℝ) * ∑ x ∈ dyBox l k (fun i => (m i).val), ∑ y ∈ dyBox l k (fun i => (m i).val),
              dotProduct v.ofLp ((edgeH x y).mulVec v.ofLp))
        else 0) ≤
        ak k * ∑ e ∈ dyBoxEdges l k (fun i => (m i).val), dotProduct v.ofLp ((edgeH e.1 (ferroTip e)).mulVec v.ofLp) := by
      intro m
      split_ifs with hcond
      · have hBpos : (0 : ℝ) < ((dyBox l k (fun i => (m i).val)).card : ℝ) :=
          Nat.cast_pos.mpr (Finset.Nonempty.card_pos hcond.2)
        have hbc := box_casimir_le (l := l) (a := fun i => dyLo R k (m i).val)
          (b := fun i => dyHi R k (m i).val)
          (fun i => dyHi_le R k (m i).val (m i).isLt)
          (L := 2 * lk k) (by positivity)
          (fun i => dyHi_sub_dyLo_le R k (m i).val (hpow_lt k hkJ)) v.ofLp
        change (1 / 2 : ℝ) * ∑ x ∈ dyBox l k (fun i => (m i).val), ∑ y ∈ dyBox l k (fun i => (m i).val),
            dotProduct v.ofLp ((edgeH x y).mulVec v.ofLp) ≤
          6 * (2 * lk k) ^ 2 * ((dyBox l k (fun i => (m i).val)).card : ℝ) *
            ∑ e ∈ dyBoxEdges l k (fun i => (m i).val), dotProduct v.ofLp ((edgeH e.1 (ferroTip e)).mulVec v.ofLp) at hbc
        have hmul : muk k * (4 / ((dyBox l k (fun i => (m i).val)).card : ℝ)) *
            (6 * (2 * lk k) ^ 2 * ((dyBox l k (fun i => (m i).val)).card : ℝ) *
              ∑ e ∈ dyBoxEdges l k (fun i => (m i).val), dotProduct v.ofLp ((edgeH e.1 (ferroTip e)).mulVec v.ofLp)) =
            ak k * ∑ e ∈ dyBoxEdges l k (fun i => (m i).val), dotProduct v.ofLp ((edgeH e.1 (ferroTip e)).mulVec v.ofLp) := by
          rw [hmuk_def k]
          have hlk_ne : lk k ≠ 0 := (hlk_pos k).ne'
          dsimp only [lk, R] at hlk_ne ⊢
          field_simp [hBpos.ne', hlk_ne]; ring
        have hstep := mul_le_mul_of_nonneg_left hbc
          (mul_nonneg (hmuk_pos k).le (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hBpos.le))
        exact hstep.trans_eq hmul
      · exact mul_nonneg (hak_pos k).le (Finset.sum_nonneg fun _ _ => edgeH_quad_nonneg _ _ _)
    refine (Finset.sum_le_sum fun m _ => hbox_le m).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hak_pos k).le
    have hdisj_e : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 3 → Fin (2 ^ k))) : Set (Fin 3 → Fin (2 ^ k)))
        (fun m => dyBoxEdges l k (fun i => (m i).val)) := by
      intro m₁ _ m₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      have h1 : e.1 ∈ dyBox l k (fun i => (m₁ i).val) := (Finset.mem_filter.mp he₁).2.1
      have h2 : e.1 ∈ dyBox l k (fun i => (m₂ i).val) := (Finset.mem_filter.mp he₂).2.1
      have hne_val : (fun i => (m₁ i).val) ≠ (fun i => (m₂ i).val) := by
        intro h; apply hne; ext i; exact congr_fun h i
      exact Finset.disjoint_left.mp (dyBox_disjoint hne_val) h1 h2
    rw [← Finset.sum_biUnion hdisj_e]
    have hham_quad : dotProduct v.ofLp ((hamH l).mulVec v.ofLp) =
        ∑ e : ferroE l, dotProduct v.ofLp ((edgeH e.1 (ferroTip e)).mulVec v.ofLp) := by
      unfold hamH; rw [Matrix.sum_mulVec, dotProduct_sum]
    rw [hham_quad]
    exact Finset.sum_le_univ_sum_of_nonneg fun e => edgeH_quad_nonneg _ _ _
  have hham_nn : 0 ≤ dotProduct v.ofLp ((hamH l).mulVec v.ofLp) := by
    unfold hamH; rw [Matrix.sum_mulVec, dotProduct_sum]
    exact Finset.sum_nonneg fun _ _ => edgeH_quad_nonneg _ _ _
  calc ∑ k ∈ Finset.range J, _ ≤ ∑ k ∈ Finset.range J, ak k * dotProduct v.ofLp ((hamH l).mulVec v.ofLp) :=
        Finset.sum_le_sum hlevel_le
    _ = (∑ k ∈ Finset.range J, ak k) * dotProduct v.ofLp ((hamH l).mulVec v.ofLp) := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * dotProduct v.ofLp ((hamH l).mulVec v.ofLp) := mul_le_mul_of_nonneg_right hsum_ak hham_nn
    _ = dotProduct v.ofLp ((hamH l).mulVec v.ofLp) := one_mul _

/-- Main uniform thermal trace upper bound `(Ht1)`:
for all `l : ℕ` and `1 ≤ t`, `ferroZ l t ≤ (ferroV l + 1) * exp (ferroC * ferroV l * t ^ (-3/2))`. -/
theorem ferroZ_le_uniform_bound (l : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    ferroZ l t ≤ ((ferroV l : ℝ) + 1) * Real.exp (ferroC * (ferroV l : ℝ) * t ^ (-(3 : ℝ) / 2)) := by
  have ht_pos : 0 < t := by linarith
  set R : ℕ := l + 3
  set J : ℕ := Nat.clog 2 R
  have hR_le : R ≤ 2 ^ J := Nat.le_pow_clog (by norm_num) R
  have hR_gt : 2 ^ (J - 1) < R := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < R)
  have hJ_ge1 : 1 ≤ J := by
    by_contra h0; push Not at h0
    have hJ0 : J = 0 := by omega
    rw [hJ0, pow_zero] at hR_le; omega
  have hpow_lt : ∀ k < J, 2 ^ k < R := fun k hk =>
    lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega : k ≤ J - 1)) hR_gt
  -- Build the root dyadic tree `T0` covering `Finset.univ : Finset (ferroX l)`
  have hT0_opt : ∃ T0, buildDyadicTree l J hR_le J 0 (by omega) (fun _ => 0) = some T0 := by
    cases hopt : buildDyadicTree l J hR_le J 0 (by omega) (fun _ => 0) with
    | none =>
      exfalso
      have hemp := (buildDyadicTree_spec l J hR_le J 0 (by omega) (fun _ => 0)).1 hopt
      rw [dyBox_zero] at hemp
      have : (0 : ferroX l) ∈ (Finset.univ : Finset (ferroX l)) := Finset.mem_univ _
      rw [hemp] at this; simp at this
    | some T0 => exact ⟨T0, rfl⟩
  rcases hT0_opt with ⟨T0, hT0_eq⟩
  obtain ⟨hT0_valid, hT0_leaves⟩ := (buildDyadicTree_spec l J hR_le J 0 (by omega) (fun _ => 0)).2 T0 hT0_eq
  rw [dyBox_zero] at hT0_leaves
  -- Define dyadic scale parameters `lk`, `uk`, `ak`, `muk`
  let lk : ℕ → ℝ := fun k => (R : ℝ) / ((2 : ℝ) ^ k)
  let uk : ℕ → ℝ := fun k => lk k / Real.sqrt t
  let ak : ℕ → ℝ := fun k => (1 / 4 : ℝ) * min (uk k) ((uk k)⁻¹)
  let muk : ℕ → ℝ := fun k => ak k / (96 * (lk k) ^ 2)
  have hlk_pos : ∀ k, 0 < lk k := fun k => div_pos (Nat.cast_pos.mpr (by omega)) (by positivity)
  have huk_pos : ∀ k, 0 < uk k := fun k => div_pos (hlk_pos k) (Real.sqrt_pos.mpr ht_pos)
  have huk_step : ∀ k, uk (k + 1) = uk k / 2 := fun k => by
    dsimp only [uk, lk]; rw [pow_succ]; ring
  have hak_pos : ∀ k, 0 < ak k := fun k =>
    mul_pos (by norm_num) (lt_min (huk_pos k) (inv_pos.mpr (huk_pos k)))
  have hmuk_pos : ∀ k, 0 < muk k := fun k => div_pos (hak_pos k) (by positivity)
  have hsum_ak : ∑ k ∈ Finset.range J, ak k ≤ 1 := by
    have hmin := dyadic_min_sum_le (J := J) huk_pos huk_step
    have hsplit : ∑ k ∈ Finset.range J, min (uk k) ((uk k)⁻¹) ≤
        (∑ k ∈ (Finset.range J).filter (fun k => uk k ≤ 1), uk k) +
        (∑ k ∈ (Finset.range J).filter (fun k => 1 < uk k), (uk k)⁻¹) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range J) (fun k => uk k ≤ 1)]
      refine add_le_add (Finset.sum_le_sum fun k _ => min_le_left _ _) ?_
      have heq : (Finset.range J).filter (fun k => ¬ uk k ≤ 1) = (Finset.range J).filter (fun k => 1 < uk k) := by
        ext k; simp [not_le]
      rw [heq]
      exact Finset.sum_le_sum fun k _ => min_le_right _ _
    have : ∑ k ∈ Finset.range J, ak k = (1 / 4 : ℝ) * ∑ k ∈ Finset.range J, min (uk k) ((uk k)⁻¹) := by
      dsimp only [ak]; rw [← Finset.mul_sum]
    linarith [hmin.1, hmin.2, hsplit, this]
  -- Define node weights `w S := t * muk (dyadicLevel l J S)` and `w_unscaled S := muk (dyadicLevel l J S)`
  -- and root box weights `c S`!
  let w_u : MergeTree (ferroX l) → ℝ := fun S => muk (dyadicLevel l J S)
  let w_t : MergeTree (ferroX l) → ℝ := fun S => t * w_u S
  let c_box : MergeTree (ferroX l) → ℝ := fun S =>
    ∑ k ∈ Finset.range J, ∑ m : Fin 3 → Fin (2 ^ k),
      if S.leaves = dyBox l k (fun i => (m i).val) then muk k else 0
  have hw_u_pos : ∀ S, 0 < w_u S := fun S => hmuk_pos _
  have hw_t_pos : ∀ S, 0 < w_t S := fun S => mul_pos ht_pos (hw_u_pos S)
  have hc_box_nn : ∀ S, 0 ≤ c_box S := fun S =>
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun m _ => by
      split_ifs
      · exact (hmuk_pos k).le
      · exact le_rfl
  -- Invoke `dyadic_tree_ind_bound` at root `(d = J, k = 0, m = 0)`
  obtain ⟨hT0_energy, hT0_geom⟩ := dyadic_tree_ind_bound l J hR_le ht_pos muk hmuk_pos J 0 (by omega)
    (fun _ => 0) (fun _ => by simp) T0 hT0_eq
  -- Transport orthonormal basis from `T0.leaves = Finset.univ` to `ferroX l → Bool`
  let φ_univ : (ferroX l → Bool) ≃ (T0.leaves → Bool) :=
    { toFun := fun η x => η x.1
      invFun := fun η x => η ⟨x, hT0_leaves.symm ▸ Finset.mem_univ x⟩
      left_inv := fun _ => by ext x; rfl
      right_inv := fun _ => by ext ⟨x, _⟩; rfl }
  let e_lin : EuclideanSpace ℝ (T0.leaves → Bool) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ferroX l → Bool) :=
    { toFun := fun v => WithLp.toLp 2 (fun η => v.ofLp (φ_univ η))
      invFun := fun v => WithLp.toLp 2 (fun η => v.ofLp (φ_univ.symm η))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => by ext η; simp [φ_univ]
      right_inv := fun v => by ext η; simp [φ_univ]
      norm_map' := fun v => by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        exact Fintype.sum_equiv φ_univ _ _ (fun _ => rfl) }
  let b_full : OrthonormalBasis (BasisIdx T0) ℝ (EuclideanSpace ℝ (ferroX l → Bool)) :=
    (treeOrthonormalBasis T0 hT0_valid).map e_lin
  have hcas_le_ham : ∀ v : EuclideanSpace ℝ (ferroX l → Bool),
      ∑ idx : BasisIdx T0, treeEnergy w_u T0 idx.1 * (inner ℝ (b_full idx) v) ^ 2 ≤
        dotProduct v.ofLp ((hamH l).mulVec v.ofLp) := by
    intro v
    set v' : EuclideanSpace ℝ (T0.leaves → Bool) := e_lin.symm v
    have hinner_eq : ∀ idx : BasisIdx T0, inner ℝ (b_full idx) v = inner ℝ (treeOrthonormalBasis T0 hT0_valid idx) v' := by
      intro idx
      dsimp only [b_full, v', OrthonormalBasis.map_apply]
      rw [← e_lin.inner_map_map (treeOrthonormalBasis T0 hT0_valid idx) (e_lin.symm v),
        LinearIsometryEquiv.apply_symm_apply]
    simp_rw [hinner_eq]
    have hstep1 : ∑ idx : BasisIdx T0, treeEnergy w_u T0 idx.1 * (inner ℝ (treeOrthonormalBasis T0 hT0_valid idx) v') ^ 2 ≤
        dotProduct v'.ofLp (weightedCasimirOp c_box T0 (Finset.Subset.refl _) v'.ofLp) :=
      (Finset.sum_le_sum fun idx _ =>
        mul_le_mul_of_nonneg_right (hT0_energy idx.1) (sq_nonneg _)).trans
        (subtreeDefectSum_le_weightedCasimirQuad c_box hc_box_nn T0 hT0_valid v')
    exact hstep1.trans (dyadic_casimir_le_ham l J hpow_lt T0 hT0_valid hT0_leaves ak muk hak_pos hmuk_pos hsum_ak
      (fun _ => rfl) v)
  -- Apply Weyl min-max exponential trace inequality!
  have hweyl := weyl_exp_trace_le (hamH_isHermitian l) b_full (fun idx => treeEnergy w_u T0 idx.1) hcas_le_ham ht_pos.le
  rw [← ferroZ_eq_sum_exp_eigenvalues] at hweyl
  have hscale_E : ∀ (X : MergeTree (ferroX l)) (idx : ChainIdx X),
      treeEnergy w_t X idx = t * treeEnergy w_u X idx := by
    intro X ⟨_, lbl⟩
    induction lbl with
    | leaf _ => simp [treeEnergy, treeEnergyLabel]
    | node _ _ _ ihA ihB =>
      simp only [treeEnergy, treeEnergyLabel, w_t] at ihA ihB ⊢; linarith
  have hweyl' : ferroZ l t ≤ ∑ idx : BasisIdx T0, Real.exp (-treeEnergy w_t T0 idx.1) := by
    refine hweyl.trans_eq ?_
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [hscale_E, neg_mul]
  have hgeom_all := hweyl'.trans (sum_basisIdx_exp_neg_treeEnergy_le w_t hw_t_pos T0 hT0_valid)
  have hcard_T0 : T0.leaves.card = ferroV l := by rw [hT0_leaves, Finset.card_univ, card_ferroX]
  rw [hcard_T0] at hgeom_all
  refine hgeom_all.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine hT0_geom.trans ?_
  -- Bound `∏ j ∈ Finset.Ico 0 J, (1 / (1 - exp (-t * muk j))) ^ (7 * 8 ^ j) ≤ exp (ferroC * ferroV l * t ^ (-3/2))`!
  have hico0 : Finset.Ico 0 J = Finset.range J := Nat.Ico_zero_eq_range J
  rw [hico0]
  have hprod_pos : ∀ j ∈ Finset.range J, 0 < (1 / (1 - Real.exp (-(t * muk j)))) ^ (7 * 8 ^ (j - 0)) := by
    intro j _
    have hlt1 : Real.exp (-(t * muk j)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos ht_pos (hmuk_pos j)))
    exact pow_pos (div_pos one_pos (by linarith)) _
  rw [← Real.exp_log (Finset.prod_pos hprod_pos)]
  refine Real.exp_le_exp.mpr ?_
  rw [Real.log_prod (fun j hj => (hprod_pos j hj).ne')]
  have hterm_log : ∀ j ∈ Finset.range J,
      Real.log ((1 / (1 - Real.exp (-(t * muk j)))) ^ (7 * 8 ^ (j - 0))) ≤
      7 * (ferroV l : ℝ) * t ^ (-(3 : ℝ) / 2) *
        (if uk j ≤ 1 then (385 * 24 * (384 : ℝ) ^ 4) * uk j else 388 * (uk j)⁻¹) := by
    intro j _
    rw [Nat.sub_zero, Real.log_pow]
    set lam := t * muk j
    have hlam_eq : lam = (1 / 384 : ℝ) * min (uk j) ((uk j)⁻¹) / (uk j) ^ 2 := by
      dsimp only [lam, muk, ak, uk]
      have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_pos.le
      have hlk_ne : lk j ≠ 0 := (hlk_pos j).ne'
      have hsqt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
      field_simp [hlk_ne, hsqt_ne]
      rw [hsq]; ring
    have h8_eq : ((8 ^ j : ℕ) : ℝ) = (ferroV l : ℝ) * t ^ (-(3 : ℝ) / 2) * (uk j) ^ (-3 : ℤ) := by
      have hV : (ferroV l : ℝ) = (R : ℝ) ^ 3 := by unfold ferroV; dsimp only [R]; push_cast; rfl
      have ht32 : t ^ (-(3 : ℝ) / 2) = (Real.sqrt t) ^ (-3 : ℤ) := by
        rw [Real.sqrt_eq_rpow, show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast,
          ← Real.rpow_natCast (t ^ ((1 : ℝ) / 2)) 3, ← Real.rpow_mul ht_pos.le, ← Real.rpow_neg ht_pos.le]
        congr 1; norm_num
      rw [hV, ht32]
      dsimp only [uk, lk]
      have hR_ne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2_ne : ((2 : ℝ) ^ j) ≠ 0 := by positivity
      have hst_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
      rw [show ((8 ^ j : ℕ) : ℝ) = ((2 : ℝ) ^ j) ^ 3 by push_cast; rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul, mul_comm, pow_mul]]
      simp only [zpow_neg]
      field_simp [hR_ne, h2_ne, hst_ne]
    have h78 : ((7 * 8 ^ j : ℕ) : ℝ) = 7 * (ferroV l : ℝ) * t ^ (-(3 : ℝ) / 2) * (uk j) ^ (-3 : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, h8_eq]; ring
    rw [h78, mul_assoc]
    exact mul_le_mul_of_nonneg_left (log_geom_term_bound (huk_pos j) hlam_eq) (by positivity)
  refine (Finset.sum_le_sum hterm_log).trans ?_
  rw [← Finset.mul_sum]
  have hsum_dy : (∑ j ∈ Finset.range J, if uk j ≤ 1 then (385 * 24 * (384 : ℝ) ^ 4) * uk j else 388 * (uk j)⁻¹) ≤
      2 * 385 * 24 * (384 : ℝ) ^ 4 + 776 := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range J) (fun j => uk j ≤ 1)]
    have h1 : (∑ j ∈ (Finset.range J).filter (fun j => uk j ≤ 1),
        if uk j ≤ 1 then (385 * 24 * (384 : ℝ) ^ 4) * uk j else 388 * (uk j)⁻¹) =
        (385 * 24 * (384 : ℝ) ^ 4) * ∑ j ∈ (Finset.range J).filter (fun j => uk j ≤ 1), uk j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [(Finset.mem_filter.mp hj).2]
    have h2 : (∑ j ∈ (Finset.range J).filter (fun j => ¬ uk j ≤ 1),
        if uk j ≤ 1 then (385 * 24 * (384 : ℝ) ^ 4) * uk j else 388 * (uk j)⁻¹) =
        388 * ∑ j ∈ (Finset.range J).filter (fun j => 1 < uk j), (uk j)⁻¹ := by
      have heq : (Finset.range J).filter (fun j => ¬ uk j ≤ 1) = (Finset.range J).filter (fun j => 1 < uk j) := by
        ext j; simp [not_le]
      rw [heq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hgt : 1 < uk j := (Finset.mem_filter.mp hj).2
      simp [not_le.mpr hgt]
    rw [h1, h2]
    have hmin := dyadic_min_sum_le (J := J) huk_pos huk_step
    linarith [hmin.1, hmin.2]
  have hfinal := mul_le_mul_of_nonneg_left hsum_dy (by positivity : (0 : ℝ) ≤ 7 * (ferroV l : ℝ) * t ^ (-(3 : ℝ) / 2))
  refine hfinal.trans_eq ?_
  unfold ferroC; ring

end Conjectures.EdgePublic.FerroThermalTraceUniformBound
