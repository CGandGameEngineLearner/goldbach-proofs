import Conjectures.SierksmaTverberg.BlagojevicCompositePartLowerBounds.DiagonalLift
import Conjectures.SierksmaTverberg.BlagojevicCompositePartLowerBounds.SingSubdiv

/-!
# Eilenberg-Zilber bridge and 1-shuffle cup-product collapse

Part 3 (entry module) of Wave-1 Module 4 for `BlagojevicCompositePartLowerBounds`:
Re-exports `EquivCarrier`, `DiagonalLift`, and `SingSubdiv`, and builds:
- Shuffle indexing (`horizPos`, `vertPos`, `shufInv`, `ezStdMap`, `ezSimplex`),
- `ezMap : TensorChain p G (SingSimplex · X) n →ₗ[ZMod p] DChain p G X n`,
- `ezMap_equiv`, `ezMap_comp_tensorDiff`, `ezMap_in`, `ezMap_small`,
- `dEval_dCup_ezMap_collapse` (1-shuffle collapse for degenerate-vanishing bar cocycles).
-/

noncomputable section
open scoped BigOperators Classical

namespace BlagojevicTverberg

private lemma card_sdiff_sub {α : Type*} [DecidableEq α] {A B : Finset α} (h : B ⊆ A) :
    (A \ B).card = A.card - B.card := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h]

/-! ### Shuffle positions, inversion counts, and Eilenberg-Zilber simplices -/

/-- Horizontal position (number of steps in `S` before vertex `k`). -/
def horizPos {a n : ℕ} (S : Finset (Fin n)) (hS : S.card = a) (k : Fin (n + 1)) : Fin (a + 1) :=
  ⟨(S.filter fun m => m.val < k.val).card, by
    have hle : (S.filter fun m => m.val < k.val).card ≤ S.card := Finset.card_filter_le _ _
    omega⟩

/-- Vertical position (number of steps outside `S` before vertex `k`). -/
def vertPos {a b n : ℕ} (S : Finset (Fin n)) (hS : S.card = a) (h : a + b = n) (k : Fin (n + 1)) :
    Fin (b + 1) :=
  ⟨k.val - (S.filter fun m => m.val < k.val).card, by
    let P : Finset (Fin n) := Finset.univ.filter fun m => m.val < k.val
    have hP_card : P.card = k.val := by
      have hbij : P.card = (Finset.univ : Finset (Fin k.val)).card := by
        refine Finset.card_bij (fun m hm => ⟨m.val, (Finset.mem_filter.mp hm).2⟩) ?_ ?_ ?_
        · intro m _; exact Finset.mem_univ _
        · intro m1 _ m2 _ h12; exact Fin.ext (congrArg (Fin.val (n := k.val)) h12)
        · intro j _; exact ⟨⟨j.val, by omega⟩, by simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]; exact j.isLt, Fin.ext rfl⟩
      simpa using hbij
    have hsub : S.filter (fun m => m.val < k.val) ⊆ P := fun m hm => by
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Finset.mem_filter.mp hm).2
    have hdiff : (P \ S.filter (fun m => m.val < k.val)).card =
        k.val - (S.filter fun m => m.val < k.val).card := by
      rw [card_sdiff_sub hsub, hP_card]
    have hsub2 : P \ S.filter (fun m => m.val < k.val) ⊆ Finset.univ \ S := by
      intro m hm
      rw [Finset.mem_sdiff] at hm ⊢
      refine ⟨Finset.mem_univ m, fun hmS => hm.2 ?_⟩
      exact Finset.mem_filter.mpr ⟨hmS, (Finset.mem_filter.mp hm.1).2⟩
    have hcard2 : (Finset.univ \ S).card = b := by
      rw [card_sdiff_sub (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hS]
      omega
    have hle := (Finset.card_le_card hsub2).trans_eq hcard2
    omega⟩

/-- Inversion set of a shuffle `S ⊆ Fin n`: pairs `(x, y)` with `x ∈ S`, `y ∉ S`, `y < x`. -/
def shufInvSet {n : ℕ} (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun q => q.1 ∈ S ∧ q.2 ∉ S ∧ q.2 < q.1

/-- Inversion count of a shuffle `S ⊆ Fin n`. -/
def shufInv {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  (shufInvSet S).card

/-- Affine projection `Δ^n → Δ^b` associated to shuffle `S`. -/
def ezStdMap {a b n : ℕ} (S : Finset (Fin n)) (hS : S.card = a) (h : a + b = n) :
    C(StdSimplex n, StdSimplex b) :=
  affineSimplex (fun k => sdStdVertex (vertPos S hS h k))

/-- Shuffle diagonal simplex `(ezBar, ezSing) : DSimplex G X n`. -/
def ezSimplex {G X : Type*} [TopologicalSpace X] {a b n : ℕ}
    (S : Finset (Fin n)) (hS : S.card = a) (h : a + b = n)
    (t : BarTuple G a) (s : SingSimplex b X) : DSimplex G X n :=
  (fun k => t (horizPos S hS k), s.comp (ezStdMap S hS h))

/-- Eilenberg-Zilber chain on a single tensor basis element `(t, s)` of bidegree `(a, b)`. -/
def ezBasis (p : ℕ) (G X : Type*) [TopologicalSpace X] {a b n : ℕ} (h : a + b = n)
    (t : BarTuple G a) (s : SingSimplex b X) : DChain p G X n :=
  ∑ S ∈ (Finset.univ.powersetCard a : Finset (Finset (Fin n))).attach,
    ((-1 : ZMod p) ^ shufInv S.val) •
      Finsupp.single (ezSimplex S.val (Finset.mem_powersetCard.mp S.property).2 h t s) (1 : ZMod p)

/-- Eilenberg-Zilber bridge `TensorChain p G (SingSimplex · X) n →ₗ[ZMod p] DChain p G X n`. -/
def ezMap (p : ℕ) (G X : Type*) [TopologicalSpace X] (n : ℕ) :
    TensorChain p G (fun k => SingSimplex k X) n →ₗ[ZMod p] DChain p G X n :=
  Finsupp.linearCombination (ZMod p) fun ⟨a, (t, s)⟩ =>
    ezBasis p G X (by omega : a.val + (n - a.val) = n) t s

lemma ezMap_tensorSingleAt (p : ℕ) (G X : Type*) [TopologicalSpace X]
    {a b n : ℕ} (h : a + b = n) (t : BarTuple G a) (s : SingSimplex b X) :
    ezMap p G X n (tensorSingleAt p G h t s) = ezBasis p G X h t s := by
  unfold ezMap tensorSingleAt
  rw [Finsupp.linearCombination_single, one_smul]
  have hb : n - a = b := by omega
  cases hb; rfl

lemma ezMap_tensorProdAt (p : ℕ) (G X : Type*) [TopologicalSpace X]
    {a b n : ℕ} (h : a + b = n) (x : BarChain p G a) (y : SingChain p X b) :
    ezMap p G X n (tensorProdAt p G h x y) =
      ∑ t ∈ x.support, ∑ s ∈ y.support, (x t * y s) • ezBasis p G X h t s := by
  conv_lhs => rw [← Finsupp.sum_single x]
  rw [Finsupp.sum, map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  conv_lhs => rw [← Finsupp.sum_single y]
  rw [Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  conv_lhs =>
    rw [← mul_one (x t), ← smul_eq_mul, ← Finsupp.smul_single,
      ← mul_one (y s), ← smul_eq_mul, ← Finsupp.smul_single]
  simp only [map_smul, LinearMap.smul_apply, tensorProdAt_single, ezMap_tensorSingleAt, smul_smul,
    mul_comm]

/-! ### Equivariance, support invariance, and smallness preservation of `ezMap` -/

theorem ezMap_equiv (p : ℕ) {G X : Type*} [TopologicalSpace X] [AddMonoid G]
    [AddAction G X] [ContinuousConstVAdd G X] (n : ℕ) (g : G) :
    (ezMap p G X n).comp (tensorAction p G (fun _ => singSimplexShift) n g) =
      (dAction p n g).comp (ezMap p G X n) := by
  apply Finsupp.lhom_ext'; rintro ⟨⟨a, ha⟩, ⟨t, s⟩⟩; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  have heq : (Finsupp.single ⟨⟨a, ha⟩, (t, s)⟩ (1 : ZMod p) :
      TensorChain p G (fun k => SingSimplex k X) n) =
      tensorSingleAt p G (by omega : a + (n - a) = n) t s := by simp [tensorSingleAt]
  rw [heq]
  have hmain : ∀ (a' b' : ℕ) (hab : a' + b' = n) (t' : BarTuple G a') (s' : SingSimplex b' X),
      ezMap p G X n (tensorAction p G (fun _ => singSimplexShift) n g (tensorSingleAt p G hab t' s')) =
      dAction p n g (ezMap p G X n (tensorSingleAt p G hab t' s')) := by
    intro a' b' hab t' s'
    rw [← tensorProdAt_single, tensorAction_tensorProdAt]
    simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, tensorProdAt_single]
    rw [ezMap_tensorSingleAt, ezMap_tensorSingleAt, ezBasis, ezBasis, map_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [map_smul]
    simp only [dAction, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    congr 2
  exact hmain a (n - a) (by omega) t s

private lemma mem_support_finset_sum_ez {ι α R : Type*} [DecidableEq α] [Semiring R]
    {I : Finset ι} {f : ι → α →₀ R} {x : α} (hx : x ∈ (∑ i ∈ I, f i).support) :
    ∃ i ∈ I, x ∈ (f i).support := by
  induction I using Finset.induction_on with
  | empty => simp at hx
  | insert a I ha ih =>
    rw [Finset.sum_insert ha] at hx
    rcases Finset.mem_union.mp (Finsupp.support_add hx) with h1 | h2
    · exact ⟨a, Finset.mem_insert_self _ _, h1⟩
    · obtain ⟨i, hi, hix⟩ := ih h2; exact ⟨i, Finset.mem_insert_of_mem hi, hix⟩

theorem ezMap_in {p : ℕ} {G X : Type*} [TopologicalSpace X] {S : Set X} {n : ℕ}
    {z : TensorChain p G (fun k => SingSimplex k X) n}
    (hz : ∀ b ∈ z.support, SingSimplexIn S b.2.2) :
    ∀ σ ∈ (ezMap p G X n z).support, SingSimplexIn S σ.2 := by
  intro σ hσ
  rw [← Finsupp.sum_single z, Finsupp.sum, map_sum] at hσ
  obtain ⟨b, hb, hbσ⟩ := mem_support_finset_sum_ez hσ
  rw [← mul_one (z b), ← smul_eq_mul, ← Finsupp.smul_single, map_smul] at hbσ
  have h1 := Finsupp.support_smul hbσ
  rcases b with ⟨⟨a, ha⟩, ⟨t, s⟩⟩
  have hsS : SingSimplexIn S s := hz ⟨⟨a, ha⟩, (t, s)⟩ hb
  have heq : (Finsupp.single ⟨⟨a, ha⟩, (t, s)⟩ (1 : ZMod p) :
      TensorChain p G (fun k => SingSimplex k X) n) =
      tensorSingleAt p G (by omega : a + (n - a) = n) t s := by simp [tensorSingleAt]
  rw [heq, ezMap_tensorSingleAt, ezBasis] at h1
  obtain ⟨T, _, hT⟩ := mem_support_finset_sum_ez h1
  have h2 := Finsupp.support_smul hT
  have hσe := Finset.mem_singleton.mp (Finsupp.support_single_subset h2)
  subst hσe
  rintro _ ⟨w, rfl⟩
  exact hsS ⟨ezStdMap T.val _ _ w, rfl⟩

theorem ezMap_small {p : ℕ} {G X : Type*} [PseudoMetricSpace X] {η : ℝ} {n : ℕ}
    {z : TensorChain p G (fun k => SingSimplex k X) n}
    (hz : ∀ b ∈ z.support, SingSimplexSmall η b.2.2) :
    ∀ σ ∈ (ezMap p G X n z).support, SingSimplexSmall η σ.2 := by
  intro σ hσ
  rw [← Finsupp.sum_single z, Finsupp.sum, map_sum] at hσ
  obtain ⟨b, hb, hbσ⟩ := mem_support_finset_sum_ez hσ
  rw [← mul_one (z b), ← smul_eq_mul, ← Finsupp.smul_single, map_smul] at hbσ
  have h1 := Finsupp.support_smul hbσ
  rcases b with ⟨⟨a, ha⟩, ⟨t, s⟩⟩
  have hsη : SingSimplexSmall η s := hz ⟨⟨a, ha⟩, (t, s)⟩ hb
  have heq : (Finsupp.single ⟨⟨a, ha⟩, (t, s)⟩ (1 : ZMod p) :
      TensorChain p G (fun k => SingSimplex k X) n) =
      tensorSingleAt p G (by omega : a + (n - a) = n) t s := by simp [tensorSingleAt]
  rw [heq, ezMap_tensorSingleAt, ezBasis] at h1
  obtain ⟨T, _, hT⟩ := mem_support_finset_sum_ez h1
  have h2 := Finsupp.support_smul hT
  have hσe := Finset.mem_singleton.mp (Finsupp.support_single_subset h2)
  subst hσe
  exact fun x y => hsη (ezStdMap T.val _ _ x) (ezStdMap T.val _ _ y)

/-! ### Combinatorial identities for `ezMap_comp_tensorDiff` -/

private lemma card_filter_lt_eq_of_eq_below {n : ℕ} (S1 S2 : Finset (Fin n)) (k : ℕ)
    (h : ∀ m : Fin n, m.val < k → (m ∈ S1 ↔ m ∈ S2)) :
    (S1.filter fun m => m.val < k).card = (S2.filter fun m => m.val < k).card := by
  congr 1; ext m; simp only [Finset.mem_filter]; constructor
  · rintro ⟨hm, hlt⟩; exact ⟨(h m hlt).mp hm, hlt⟩
  · rintro ⟨hm, hlt⟩; exact ⟨(h m hlt).mpr hm, hlt⟩

private lemma shufInv_swap_adj {n : ℕ} (S : Finset (Fin (n + 1))) (i : Fin (n + 2))
    (h0 : 0 < i.val) (h1 : i.val < n + 1)
    (hu : (⟨i.val - 1, by omega⟩ : Fin (n + 1)) ∈ S)
    (hv : (⟨i.val, h1⟩ : Fin (n + 1)) ∉ S) :
    shufInv (insert ⟨i.val, h1⟩ (S.erase ⟨i.val - 1, by omega⟩)) = shufInv S + 1 := by
  set u : Fin (n + 1) := ⟨i.val - 1, by omega⟩
  set v : Fin (n + 1) := ⟨i.val, h1⟩
  have huv : u < v := by simp only [Fin.lt_def, u, v]; omega
  have hne : u ≠ v := ne_of_lt huv
  set S' : Finset (Fin (n + 1)) := insert v (S.erase u)
  let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap u v
  have hτ_mem : ∀ x, τ x ∈ S' ↔ x ∈ S := by
    intro x
    by_cases hxu : x = u
    · subst hxu; simp [τ, S', hu]
    · by_cases hxv : x = v
      · subst hxv; simp [τ, S', hv, hne]
      · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv]
        simp [S', hxu, hxv]
  have hτ_lt : ∀ x y : Fin (n + 1), x ∈ S → y ∉ S → y < x → τ y < τ x := by
    intro x y hx hy hyx
    have hxv : x ≠ v := fun h => hv (h ▸ hx)
    have hyu : y ≠ u := fun h => hy (h ▸ hu)
    by_cases hxu : x = u
    · subst hxu
      have hyv : y ≠ v := fun h => by rw [h] at hyx; exact not_lt_of_gt huv hyx
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hyu hyv]
      exact hyx.trans huv
    · by_cases hyv : y = v
      · subst hyv
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hxu hxv]
        exact huv.trans hyx
      · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv, Equiv.swap_apply_of_ne_of_ne hyu hyv]
        exact hyx
  have hτ_lt_back : ∀ x y : Fin (n + 1), x ∈ S' → y ∉ S' → y < x → (x, y) ≠ (v, u) → τ y < τ x := by
    intro x y hx hy hyx hne_vu
    have hxu : x ≠ u := fun h => by
      have : u ∈ S' := h ▸ hx; simp [S', hne] at this
    have hyv : y ≠ v := fun h => hy (h ▸ Finset.mem_insert_self _ _)
    by_cases hxv : x = v
    · subst hxv
      have hyu : y ≠ u := fun h => hne_vu (Prod.ext rfl h)
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hyu hyv]
      simp only [Fin.lt_def, u, v] at hyx ⊢
      have hyne : y.val ≠ i.val - 1 := fun h => hyu (Fin.ext h)
      omega
    · by_cases hyu : y = u
      · subst hyu
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxu hxv]
        simp only [Fin.lt_def, u, v] at hyx ⊢
        have hxne : x.val ≠ i.val := fun h => hxv (Fin.ext h)
        omega
      · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv, Equiv.swap_apply_of_ne_of_ne hyu hyv]
        exact hyx
  let f : Fin (n + 1) × Fin (n + 1) → Fin (n + 1) × Fin (n + 1) := Prod.map τ τ
  have hf_inj : Function.Injective f := τ.injective.prodMap τ.injective
  have hvu_mem : (v, u) ∈ shufInvSet S' := by
    simp only [shufInvSet, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨Finset.mem_insert_self _ _, ?_, huv⟩
    simp [S', hne]
  have hvu_not : (v, u) ∉ (shufInvSet S).image f := by
    intro hm
    obtain ⟨⟨x, y⟩, hxy, hfeq⟩ := Finset.mem_image.mp hm
    have hx : τ x = v := congrArg Prod.fst hfeq
    have hy : τ y = u := congrArg Prod.snd hfeq
    have hxu : x = u := by simpa [τ] using congrArg τ hx
    have hyv : y = v := by simpa [τ] using congrArg τ hy
    subst hxu; subst hyv
    have hlt := (Finset.mem_filter.mp hxy).2.2.2
    exact not_lt_of_gt huv hlt
  have hset : shufInvSet S' = insert (v, u) ((shufInvSet S).image f) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_insert, Finset.mem_image, shufInvSet, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨hx, hy, hyx⟩
      by_cases heq : (x, y) = (v, u)
      · exact Or.inl heq
      · right
        refine ⟨(τ x, τ y), ⟨?_, ?_, hτ_lt_back x y hx hy hyx heq⟩, ?_⟩
        · exact (hτ_mem (τ x)).mp (by simpa [τ] using hx)
        · exact mt (hτ_mem (τ y)).mpr (by simpa [τ] using hy)
        · simp [f, τ]
    · rintro (heq | ⟨⟨a, b⟩, ⟨ha, hb, hba⟩, hfeq⟩)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨Finset.mem_insert_self _ _, by simp [S', hne], huv⟩
      · rcases Prod.mk.inj hfeq with ⟨rfl, rfl⟩
        exact ⟨(hτ_mem a).mpr ha, mt (hτ_mem b).mp hb, hτ_lt a b ha hb hba⟩
  unfold shufInv
  rw [hset, Finset.card_insert_of_notMem hvu_not, Finset.card_image_of_injective _ hf_inj]

private lemma shufInv_insert_horiz {n : ℕ} (S' : Finset (Fin n)) (step : Fin (n + 1)) :
    shufInv (insert step (S'.image step.succAbove)) =
      shufInv S' + (step.val - (S'.filter fun m => (step.succAbove m).val < step.val).card) := by
  set S : Finset (Fin (n + 1)) := insert step (S'.image step.succAbove)
  have hstep_not : step ∉ S'.image step.succAbove := by
    intro hm; obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hm
    exact Fin.succAbove_ne step x hx
  have hmem_succ : ∀ x : Fin n, step.succAbove x ∈ S ↔ x ∈ S' := by
    intro x; simp only [S, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro (h | ⟨y, hy, hyx⟩)
      · exact absurd h (Fin.succAbove_ne step x)
      · exact (Fin.succAbove_right_injective hyx) ▸ hy
    · intro hx; exact Or.inr ⟨x, hx, rfl⟩
  let A : Finset (Fin (n + 1) × Fin (n + 1)) := (shufInvSet S).filter fun q => q.1 ≠ step
  let B : Finset (Fin (n + 1) × Fin (n + 1)) := (shufInvSet S).filter fun q => q.1 = step
  have hsplit : (shufInvSet S).card = A.card + B.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext q; simp only [A, B, Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]; intro q h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hA : A.card = (shufInvSet S').card := by
    symm
    refine Finset.card_bij (fun q _ => (step.succAbove q.1, step.succAbove q.2)) ?_ ?_ ?_
    · rintro ⟨x, y⟩ hxy
      simp only [shufInvSet, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
      simp only [A, shufInvSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨(hmem_succ x).mpr hxy.1, mt (hmem_succ y).mp hxy.2.1,
        (Fin.succAbove_lt_succAbove_iff).mpr hxy.2.2⟩, Fin.succAbove_ne step x⟩
    · rintro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ h12
      rcases Prod.mk.inj h12 with ⟨h1, h2⟩
      exact Prod.ext (Fin.succAbove_right_injective h1) (Fin.succAbove_right_injective h2)
    · rintro ⟨x, y⟩ hxy
      simp only [A, shufInvSet, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
      obtain ⟨⟨hxS, hyS, hyx⟩, hxne⟩ := hxy
      have hyne : y ≠ step := fun h => hyS (h ▸ Finset.mem_insert_self _ _)
      obtain ⟨x', rfl⟩ := Fin.exists_succAbove_eq hxne
      obtain ⟨y', rfl⟩ := Fin.exists_succAbove_eq hyne
      refine ⟨(x', y'), ?_, rfl⟩
      simp only [shufInvSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(hmem_succ x').mp hxS, mt (hmem_succ y').mpr hyS,
        (Fin.succAbove_lt_succAbove_iff).mp hyx⟩
  have hB : B.card = step.val - (S'.filter fun m => (step.succAbove m).val < step.val).card := by
    let P : Finset (Fin (n + 1)) := Finset.univ.filter fun y => y.val < step.val
    let Q : Finset (Fin (n + 1)) := S.filter fun y => y.val < step.val
    have hB_eq : B.card = (P \ Q).card := by
      refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
      · rintro ⟨x, y⟩ hxy
        simp only [B, shufInvSet, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
        rcases hxy with ⟨⟨_, hyS, hyx⟩, rfl⟩
        simp only [Finset.mem_sdiff, P, Q, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hyx, fun h => hyS h.1⟩
      · rintro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 hy
        have hx1 : x1 = step := (Finset.mem_filter.mp h1).2
        have hx2 : x2 = step := (Finset.mem_filter.mp h2).2
        exact Prod.ext (hx1.trans hx2.symm) hy
      · intro y hy
        simp only [Finset.mem_sdiff, P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨(step, y), ?_, rfl⟩
        simp only [B, shufInvSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨Finset.mem_insert_self _ _, fun hyS => hy.2 ⟨hyS, hy.1⟩, hy.1⟩, trivial⟩
    have hP_card : P.card = step.val := by
      have hbij : P.card = (Finset.univ : Finset (Fin step.val)).card := by
        refine Finset.card_bij (fun m hm => ⟨m.val, (Finset.mem_filter.mp hm).2⟩) ?_ ?_ ?_
        · intro m _; exact Finset.mem_univ _
        · intro m1 _ m2 _ h12; exact Fin.ext (congrArg (Fin.val (n := step.val)) h12)
        · intro j _; exact ⟨⟨j.val, by omega⟩, by simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]; exact j.isLt, Fin.ext rfl⟩
      simpa using hbij
    have hQ_sub : Q ⊆ P := fun y hy => by
      simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hy.2
    have hQ_card : Q.card = (S'.filter fun m => (step.succAbove m).val < step.val).card := by
      symm
      refine Finset.card_bij (fun m _ => step.succAbove m) ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter] at hm
        simp only [Q, Finset.mem_filter]
        exact ⟨(hmem_succ m).mpr hm.1, hm.2⟩
      · intro m1 _ m2 _ h12; exact Fin.succAbove_right_injective h12
      · intro y hy
        simp only [Q, Finset.mem_filter] at hy
        have hyne : y ≠ step := fun h => by rw [h] at hy; exact lt_irrefl _ hy.2
        obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hyne
        exact ⟨m, Finset.mem_filter.mpr ⟨(hmem_succ m).mp hy.1, hy.2⟩, rfl⟩
    rw [hB_eq, card_sdiff_sub hQ_sub, hP_card, hQ_card]
  unfold shufInv; rw [hsplit, hA, hB]

private lemma shufInv_insert_vert {n : ℕ} (S' : Finset (Fin n)) (step : Fin (n + 1)) :
    shufInv (S'.image step.succAbove) =
      shufInv S' + (S'.card - (S'.filter fun m => (step.succAbove m).val < step.val).card) := by
  set S : Finset (Fin (n + 1)) := S'.image step.succAbove
  have hstep_not : step ∉ S := by
    intro hm; obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hm
    exact Fin.succAbove_ne step x hx
  have hmem_succ : ∀ x : Fin n, step.succAbove x ∈ S ↔ x ∈ S' := by
    intro x; simp only [S, Finset.mem_image]
    constructor
    · rintro ⟨y, hy, hyx⟩; exact (Fin.succAbove_right_injective hyx) ▸ hy
    · intro hx; exact ⟨x, hx, rfl⟩
  let A : Finset (Fin (n + 1) × Fin (n + 1)) := (shufInvSet S).filter fun q => q.2 ≠ step
  let B : Finset (Fin (n + 1) × Fin (n + 1)) := (shufInvSet S).filter fun q => q.2 = step
  have hsplit : (shufInvSet S).card = A.card + B.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext q; simp only [A, B, Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]; intro q h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hA : A.card = (shufInvSet S').card := by
    symm
    refine Finset.card_bij (fun q _ => (step.succAbove q.1, step.succAbove q.2)) ?_ ?_ ?_
    · rintro ⟨x, y⟩ hxy
      simp only [shufInvSet, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
      simp only [A, shufInvSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨(hmem_succ x).mpr hxy.1, mt (hmem_succ y).mp hxy.2.1,
        (Fin.succAbove_lt_succAbove_iff).mpr hxy.2.2⟩, Fin.succAbove_ne step y⟩
    · rintro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ h12
      rcases Prod.mk.inj h12 with ⟨h1, h2⟩
      exact Prod.ext (Fin.succAbove_right_injective h1) (Fin.succAbove_right_injective h2)
    · rintro ⟨x, y⟩ hxy
      simp only [A, shufInvSet, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
      obtain ⟨⟨hxS, hyS, hyx⟩, hyne⟩ := hxy
      have hxne : x ≠ step := fun h => hstep_not (h ▸ hxS)
      obtain ⟨x', rfl⟩ := Fin.exists_succAbove_eq hxne
      obtain ⟨y', rfl⟩ := Fin.exists_succAbove_eq hyne
      refine ⟨(x', y'), ?_, rfl⟩
      simp only [shufInvSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(hmem_succ x').mp hxS, mt (hmem_succ y').mpr hyS,
        (Fin.succAbove_lt_succAbove_iff).mp hyx⟩
  have hB : B.card = S'.card - (S'.filter fun m => (step.succAbove m).val < step.val).card := by
    let Q : Finset (Fin n) := S'.filter fun m => (step.succAbove m).val < step.val
    have hB_eq : B.card = (S' \ Q).card := by
      symm
      refine Finset.card_bij (fun m _ => (step.succAbove m, step)) ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_sdiff, Q, Finset.mem_filter] at hm
        have hnotlt : ¬ (step.succAbove m).val < step.val := fun h => hm.2 ⟨hm.1, h⟩
        have hne : step.succAbove m ≠ step := Fin.succAbove_ne step m
        have hgt : step < step.succAbove m := by
          simp only [Fin.lt_def]; have hval : (step.succAbove m).val ≠ step.val := fun h => hne (Fin.ext h)
          omega
        simp only [B, shufInvSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨(hmem_succ m).mpr hm.1, hstep_not, hgt⟩, trivial⟩
      · intro m1 _ m2 _ h12; exact Fin.succAbove_right_injective (congrArg Prod.fst h12)
      · rintro ⟨x, y⟩ hxy
        simp only [B, shufInvSet, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
        rcases hxy with ⟨⟨hxS, _, hyx⟩, hy_eq⟩
        subst y
        have hxne : x ≠ step := fun h => hstep_not (h ▸ hxS)
        obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hxne
        refine ⟨m, ?_, rfl⟩
        simp only [Finset.mem_sdiff, Q, Finset.mem_filter]
        exact ⟨(hmem_succ m).mp hxS, fun h => not_lt_of_gt hyx h.2⟩
    rw [hB_eq, card_sdiff_sub (Finset.filter_subset _ _)]
  unfold shufInv; rw [hsplit, hA, hB]

/-- Classification predicates for shuffle face deletions `(S, i)`. -/
private def IsHDel {n : ℕ} (S : Finset (Fin (n + 1))) (i : Fin (n + 2)) : Prop :=
  (i.val = 0 ∧ (0 : Fin (n + 1)) ∈ S) ∨
  (i.val = n + 1 ∧ Fin.last n ∈ S) ∨
  (∃ (h0 : 0 < i.val) (h1 : i.val < n + 1),
    (⟨i.val - 1, by omega⟩ : Fin (n + 1)) ∈ S ∧ (⟨i.val, h1⟩ : Fin (n + 1)) ∈ S)

private def IsVDel {n : ℕ} (S : Finset (Fin (n + 1))) (i : Fin (n + 2)) : Prop :=
  IsHDel (Finset.univ \ S) i

private def IsCornerHV {n : ℕ} (S : Finset (Fin (n + 1))) (i : Fin (n + 2)) : Prop :=
  ∃ (h0 : 0 < i.val) (h1 : i.val < n + 1),
    (⟨i.val - 1, by omega⟩ : Fin (n + 1)) ∈ S ∧ (⟨i.val, h1⟩ : Fin (n + 1)) ∉ S

private def IsCornerVH {n : ℕ} (S : Finset (Fin (n + 1))) (i : Fin (n + 2)) : Prop :=
  ∃ (h0 : 0 < i.val) (h1 : i.val < n + 1),
    (⟨i.val - 1, by omega⟩ : Fin (n + 1)) ∉ S ∧ (⟨i.val, h1⟩ : Fin (n + 1)) ∈ S

/-- Step index deleted when vertex `i : Fin (n + 2)` is removed in an HDel or VDel face. -/
private def delStep {n : ℕ} (i : Fin (n + 2)) : Fin (n + 1) :=
  if h : i.val < n + 1 then ⟨i.val, h⟩ else Fin.last n

private lemma delStep_mem_of_isHDel {n : ℕ} {S : Finset (Fin (n + 1))} {i : Fin (n + 2)}
    (h : IsHDel S i) : delStep i ∈ S := by
  rcases h with ⟨h0, hm⟩ | ⟨hn, hm⟩ | ⟨_, h1, _, hm⟩
  · have hlt : i.val < n + 1 := by omega
    simp only [delStep, dif_pos hlt]
    convert hm using 1; ext; exact h0
  · have hnot : ¬ (i.val < n + 1) := by omega
    simp only [delStep, dif_neg hnot]; exact hm
  · simp only [delStep, dif_pos h1]; exact hm

/-- Position in `Fin (n + 2)` where deleting `i` from `insert (delStep i) (S'.image (delStep i).succAbove)`
    drops the `r`-th rank (`r : Fin (m + 2)`) for a subset `S' ⊆ Fin n` of card `m`. -/
private def insVertex {m n : ℕ} (S' : Finset (Fin n)) (hS' : S'.card = m) (r : Fin (m + 2)) :
    Fin (n + 2) :=
  if h0 : r.val = 0 then 0
  else if hl : r.val = m + 1 then Fin.last (n + 1)
  else ((S'.orderEmbOfFin hS' ⟨r.val - 1, by omega⟩).succ).castSucc

/-- Preimage of a subset `S ⊆ Fin (n + 1)` under `step.succAbove`. -/
private def pullStep {n : ℕ} (step : Fin (n + 1)) (S : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter fun x => step.succAbove x ∈ S

private lemma pullStep_insert {n : ℕ} (step : Fin (n + 1)) (S' : Finset (Fin n)) :
    pullStep step (insert step (S'.image step.succAbove)) = S' := by
  ext x; simp only [pullStep, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_image]
  constructor
  · rintro (h | ⟨y, hy, hyx⟩)
    · exact absurd h (Fin.succAbove_ne step x)
    · exact (Fin.succAbove_right_injective hyx) ▸ hy
  · intro hx; exact Or.inr ⟨x, hx, rfl⟩

private lemma insert_pullStep {n : ℕ} (step : Fin (n + 1)) {S : Finset (Fin (n + 1))} (hs : step ∈ S) :
    insert step ((pullStep step S).image step.succAbove) = S := by
  ext y; simp only [Finset.mem_insert, Finset.mem_image, pullStep, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨x, hx, rfl⟩); exact hs; exact hx
  · intro hy
    by_cases hys : y = step
    · exact Or.inl hys
    · obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hys
      exact Or.inr ⟨x, hy, rfl⟩

private lemma pullStep_card {n m : ℕ} (step : Fin (n + 1)) {S : Finset (Fin (n + 1))}
    (hs : step ∈ S) (hcard : S.card = m + 1) : (pullStep step S).card = m := by
  have heq := insert_pullStep step hs
  have hnot : step ∉ (pullStep step S).image step.succAbove := by
    intro hm; obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hm
    exact Fin.succAbove_ne step x hx
  have h1 := congrArg Finset.card heq
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ Fin.succAbove_right_injective,
    hcard] at h1
  omega

private lemma orderEmbOfFin_lt_card {m n : ℕ} (S' : Finset (Fin n)) (hS' : S'.card = m)
    (j : Fin m) :
    (S'.filter fun x => x < S'.orderEmbOfFin hS' j).card = j.val := by
  have hbij : (S'.filter fun x => x < S'.orderEmbOfFin hS' j).card =
      (Finset.univ.filter fun k : Fin m => k < j).card := by
    symm
    refine Finset.card_bij (fun k _ => S'.orderEmbOfFin hS' k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact ⟨Finset.orderEmbOfFin_mem S' hS' k, (S'.orderEmbOfFin hS').strictMono hk⟩
    · intro k1 _ k2 _ h12; exact (S'.orderEmbOfFin hS').injective h12
    · intro x hx
      simp only [Finset.mem_filter] at hx
      have hmem : x ∈ Set.range (S'.orderEmbOfFin hS') := by
        rw [Finset.range_orderEmbOfFin]; exact hx.1
      obtain ⟨k, rfl⟩ := hmem
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (S'.orderEmbOfFin hS').lt_iff_lt.mp hx.2⟩, rfl⟩
  rw [hbij]
  have h2 : (Finset.univ.filter fun k : Fin m => k < j).card = (Finset.univ : Finset (Fin j.val)).card := by
    refine Finset.card_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_
    · intro k _; exact Finset.mem_univ _
    · intro k1 _ k2 _ h12; exact Fin.ext (congrArg (Fin.val (n := j.val)) h12)
    · intro x _; exact ⟨⟨x.val, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; exact x.isLt, Fin.ext rfl⟩
  simpa using h2

private lemma orderEmbOfFin_eq_of_lt_card {m n : ℕ} (S' : Finset (Fin n)) (hS' : S'.card = m)
    {x : Fin n} (hx : x ∈ S') (j : Fin m) (hcard : (S'.filter fun y => y < x).card = j.val) :
    S'.orderEmbOfFin hS' j = x := by
  have hmem : x ∈ Set.range (S'.orderEmbOfFin hS') := by
    rw [Finset.range_orderEmbOfFin]; exact hx
  obtain ⟨k, rfl⟩ := hmem
  have hk := orderEmbOfFin_lt_card S' hS' k
  have hkj : k = j := Fin.ext (hk.symm.trans hcard)
  rw [hkj]

/-- Master bijection for horizontal face deletions (and vertical ones via `S ↦ univ \ S`):
    `(S', r) ∈ powersetCard m × Fin (m + 2)` corresponds 1-to-1 with
    `(S, i) ∈ powersetCard (m + 1) × Fin (n + 2)` satisfying `IsHDel S i`. -/
private lemma hdel_insert_props {m n : ℕ} (S' : Finset (Fin n)) (hS' : S'.card = m) (r : Fin (m + 2)) :
    let i := insVertex S' hS' r
    let step := delStep i
    let S := insert step (S'.image step.succAbove)
    S.card = m + 1 ∧ IsHDel S i ∧
    (S.filter fun y => y.val < i.val).card = r.val ∧
    (S'.filter fun y => (step.succAbove y).val < step.val).card =
      if r.val = m + 1 then m else r.val := by
  intro i step S
  have hstep_not : step ∉ S'.image step.succAbove := by
    intro hm; obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hm
    exact Fin.succAbove_ne step x hx
  have hcard : S.card = m + 1 := by
    rw [Finset.card_insert_of_notMem hstep_not,
      Finset.card_image_of_injective _ Fin.succAbove_right_injective, hS']
  by_cases h0 : r.val = 0
  · have hi : i = 0 := by simp [i, insVertex, h0]
    have hst : step = 0 := by simp [step, delStep, hi]
    refine ⟨hcard, Or.inl ⟨by simp [hi], by rw [← hst]; exact Finset.mem_insert_self _ _⟩, ?_, ?_⟩
    · simp [hi, h0]
    · simp [h0, hst]
  · by_cases hl : r.val = m + 1
    · have hi : i = Fin.last (n + 1) := by simp [i, insVertex, hl]
      have hst : step = Fin.last n := by simp [step, delStep, hi]
      refine ⟨hcard, Or.inr (Or.inl ⟨by simp [hi], by rw [← hst]; exact Finset.mem_insert_self _ _⟩), ?_, ?_⟩
      · have hall : S.filter (fun y => y.val < i.val) = S := by
          ext y; simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro _; simp only [hi, Fin.val_last]; exact y.isLt
        rw [hall, hcard, hl]
      · simp only [hl, ite_true]
        have hall : (S'.filter fun y => (step.succAbove y).val < step.val) = S' := by
          ext y; simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro _; rw [hst, Fin.succAbove_last]; simp
        rw [hall, hS']
    · set x : Fin n := S'.orderEmbOfFin hS' ⟨r.val - 1, by omega⟩
      have hxS' : x ∈ S' := Finset.orderEmbOfFin_mem S' hS' _
      have hi : i = x.succ.castSucc := by simp [i, insVertex, h0, hl, x]
      have hst : step = x.succ := by
        simp only [step, delStep, hi, Fin.val_castSucc, Fin.val_succ]
        have hlt : x.val + 1 < n + 1 := by omega
        rw [dif_pos hlt]; ext; rfl
      have hlt_step : ∀ y : Fin n, (step.succAbove y).val < step.val ↔ y ≤ x := by
        intro y
        rw [hst]
        by_cases hy : y ≤ x
        · have hlt' : y.castSucc < x.succ := by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt']
          simp only [Fin.val_castSucc, Fin.val_succ, hy, iff_true]; omega
        · have hge' : x.succ ≤ y.castSucc := by simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega
          rw [Fin.succAbove_of_le_castSucc _ _ hge']
          simp only [Fin.val_succ, hy, iff_false]; omega
      have hprev : (⟨i.val - 1, by omega⟩ : Fin (n + 1)) = step.succAbove x := by
        rw [hst, Fin.succAbove_of_castSucc_lt _ _ (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)]
        ext; simp [hi]
      have hprev_mem : (⟨i.val - 1, by omega⟩ : Fin (n + 1)) ∈ S := by
        rw [hprev]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hxS')
      have hfilt_eq : (S'.filter fun y => (step.succAbove y).val < step.val) =
          insert x (S'.filter fun y => y < x) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_insert, hlt_step]
        constructor
        · rintro ⟨hyS', hyle⟩
          rcases lt_or_eq_of_le hyle with hlt | rfl
          · exact Or.inr ⟨hyS', hlt⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨hyS', hlt⟩)
          · exact ⟨hxS', le_rfl⟩
          · exact ⟨hyS', le_of_lt hlt⟩
      have hx_not : x ∉ S'.filter (fun y => y < x) := by simp
      have hcard_lt : (S'.filter fun y => (step.succAbove y).val < step.val).card = r.val := by
        rw [hfilt_eq, Finset.card_insert_of_notMem hx_not, orderEmbOfFin_lt_card S' hS' ⟨r.val - 1, by omega⟩]
        dsimp only; omega
      have hS_lt : (S.filter fun y => y.val < i.val).card =
          (S'.filter fun y => (step.succAbove y).val < step.val).card := by
        symm
        refine Finset.card_bij (fun y _ => step.succAbove y) ?_ ?_ ?_
        · intro y hy
          simp only [Finset.mem_filter] at hy ⊢
          refine ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy.1), ?_⟩
          simpa [hi, hst] using hy.2
        · intro y1 _ y2 _ h12; exact Fin.succAbove_right_injective h12
        · intro y hy
          simp only [Finset.mem_filter] at hy
          have hyne : y ≠ step := fun h => by
            rw [h, hst] at hy; simp [hi] at hy
          obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hyne
          have hzS' : z ∈ S' := by
            rcases Finset.mem_insert.mp hy.1 with h | h
            · exact absurd h (Fin.succAbove_ne step z)
            · obtain ⟨w, hw, hwz⟩ := Finset.mem_image.mp h
              exact (Fin.succAbove_right_injective hwz) ▸ hw
          exact ⟨z, Finset.mem_filter.mpr ⟨hzS', by simpa [hi, hst] using hy.2⟩, rfl⟩
      refine ⟨hcard, Or.inr (Or.inr ⟨by simp [hi], by simp [hi], hprev_mem, ?_⟩),
        hS_lt.trans hcard_lt, by rw [if_neg hl, hcard_lt]⟩
      convert Finset.mem_insert_self step (S'.image step.succAbove) using 1
      ext; simp [hi, hst]

private lemma hdel_insVertex_left_inv {m n : ℕ} {S : Finset (Fin (n + 1))} (hS : S.card = m + 1)
    {i : Fin (n + 2)} (hdel : IsHDel S i) :
    insVertex (pullStep (delStep i) S) (pullStep_card (delStep i) (delStep_mem_of_isHDel hdel) hS)
      (horizPos S hS i) = i := by
  set step := delStep i
  have hstep_mem : step ∈ S := delStep_mem_of_isHDel hdel
  set S' := pullStep step S
  have hS' : S'.card = m := pullStep_card step hstep_mem hS
  set r := horizPos S hS i
  rcases hdel with ⟨h0, hm⟩ | ⟨hn, hm⟩ | ⟨hpos, hlt, hprev, hcur⟩
  · have hr0 : r.val = 0 := by simp [r, horizPos, h0]
    simp only [insVertex, dif_pos hr0]; ext; exact h0.symm
  · have hrm : r.val = m + 1 := by
      have hall : S.filter (fun y => y.val < i.val) = S := by
        ext y; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro _; omega
      simp only [r, horizPos, hall, hS]
    have hne0 : r.val ≠ 0 := by omega
    simp only [insVertex, dif_neg hne0, dif_pos hrm]; ext; simp [hn]
  · have hr_pos : 0 < r.val := by
      have hmem : (⟨i.val - 1, by omega⟩ : Fin (n + 1)) ∈ S.filter (fun y => y.val < i.val) :=
        Finset.mem_filter.mpr ⟨hprev, by dsimp only; omega⟩
      exact Finset.card_pos.mpr ⟨_, hmem⟩
    have hr_le : r.val ≤ m := by
      have hnot : (⟨i.val, hlt⟩ : Fin (n + 1)) ∉ S.filter (fun y => y.val < i.val) := by simp
      have hss : S.filter (fun y => y.val < i.val) ⊂ S :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h => hnot (by rw [h]; exact hcur)⟩
      have hltc := Finset.card_lt_card hss
      rw [hS] at hltc; exact Nat.le_of_lt_succ hltc
    have hne0 : r.val ≠ 0 := by omega
    have hnel : r.val ≠ m + 1 := by omega
    simp only [insVertex, dif_neg hne0, dif_neg hnel]
    have hst : step = ⟨i.val, hlt⟩ := by simp [step, delStep, hlt]
    set x : Fin n := ⟨i.val - 1, by omega⟩
    have hx_succ : step.succAbove x = ⟨i.val - 1, by omega⟩ := by
      rw [hst, Fin.succAbove_of_castSucc_lt _ _ (by simp only [Fin.lt_def, Fin.val_castSucc, x]; omega)]; ext; rfl
    have hxS' : x ∈ S' := by simp only [S', pullStep, Finset.mem_filter, Finset.mem_univ, true_and, hx_succ]; exact hprev
    have hlt_eq : (S'.filter fun y => y < x).card = r.val - 1 := by
      have hbij : (S'.filter fun y => y < x).card =
          ((S.filter fun z => z.val < i.val).erase ⟨i.val - 1, by omega⟩).card := by
        refine Finset.card_bij (fun y _ => step.succAbove y) ?_ ?_ ?_
        · intro y hy
          simp only [Finset.mem_filter] at hy
          have hys : step.succAbove y = y.castSucc := by
            rw [hst, Fin.succAbove_of_castSucc_lt _ _ (by simp only [Fin.lt_def, Fin.val_castSucc, x] at hy ⊢; omega)]
          simp only [Finset.mem_erase, Finset.mem_filter]
          refine ⟨fun h => by have := congrArg Fin.val h; simp only [hys, Fin.val_castSucc] at this; simp only [Fin.lt_def, x] at hy; omega,
            ?_, by simp only [hys, Fin.val_castSucc]; simp only [Fin.lt_def, x] at hy; omega⟩
          exact (Finset.mem_filter.mp hy.1).2
        · intro y1 _ y2 _ h12; exact Fin.succAbove_right_injective h12
        · intro z hz
          simp only [Finset.mem_erase, Finset.mem_filter] at hz
          have hzne : z ≠ step := fun h => by rw [h, hst] at hz; exact lt_irrefl i.val hz.2.2
          obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hzne
          have hylt : y < x := by
            by_contra hge
            have hval : i.val - 1 ≤ y.val := by simp only [Fin.lt_def, x] at hge; omega
            by_cases heq : y.val = i.val - 1
            · have hyx : y = x := Fin.ext heq
              exact hz.1 (by rw [hyx, hx_succ])
            · have hge2 : step ≤ y.castSucc := by simp only [Fin.le_def, Fin.val_castSucc, hst]; omega
              have hval2 : (step.succAbove y).val = y.val + 1 := by
                rw [Fin.succAbove_of_le_castSucc _ _ hge2]; rfl
              have hltz := hz.2.2
              omega
          exact ⟨y, Finset.mem_filter.mpr ⟨by simp [S', pullStep, hz.2.1], hylt⟩, rfl⟩
      rw [hbij, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hprev, by dsimp only; omega⟩)]
      rfl
    have hemb : S'.orderEmbOfFin hS' ⟨r.val - 1, by omega⟩ = x :=
      orderEmbOfFin_eq_of_lt_card S' hS' hxS' ⟨r.val - 1, by omega⟩ hlt_eq
    rw [hemb]; ext; simp [x]; omega

private lemma hdel_face_positions {a1 b n : ℕ} (h : a1 + b = n)
    {S : Finset (Fin (n + 1))} (hS : S.card = a1 + 1)
    {i : Fin (n + 2)} (hdel : IsHDel S i) (k : Fin (n + 1)) :
    let S' := pullStep (delStep i) S
    have hS' : S'.card = a1 := pullStep_card (delStep i) (delStep_mem_of_isHDel hdel) hS
    horizPos S hS (i.succAbove k) = (horizPos S hS i).succAbove (horizPos S' hS' k) ∧
    vertPos S hS (by omega : (a1 + 1) + b = n + 1) (i.succAbove k) = vertPos S' hS' h k := by
  intro S' hS'
  set step := delStep i
  have hstep_mem : step ∈ S := delStep_mem_of_isHDel hdel
  have hS_eq : S = insert step (S'.image step.succAbove) := (insert_pullStep step hstep_mem).symm
  have hmem_succ : ∀ x : Fin n, step.succAbove x ∈ S ↔ x ∈ S' := fun x => by
    simp [S', pullStep, step]
  by_cases hlt : k.castSucc < i
  · have hik : i.succAbove k = k.castSucc := Fin.succAbove_of_castSucc_lt i k hlt
    have hk_le_step : k.val ≤ step.val := by
      simp only [Fin.lt_def, Fin.val_castSucc] at hlt
      by_cases hi : i.val < n + 1
      · simp [step, delStep, hi]; omega
      · simp [step, delStep, hi]; omega
    have hcard_eq : (S.filter fun m => m.val < k.val).card = (S'.filter fun m => m.val < k.val).card := by
      symm
      refine Finset.card_bij (fun x _ => step.succAbove x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter] at hx ⊢
        have hxs : step.succAbove x = x.castSucc :=
          Fin.succAbove_of_castSucc_lt _ _ (by simp only [Fin.lt_def, Fin.val_castSucc]; omega)
        exact ⟨(hmem_succ x).mpr hx.1, by simp [hxs, hx.2]⟩
      · intro x1 _ x2 _ h12; exact Fin.succAbove_right_injective h12
      · intro y hy
        simp only [Finset.mem_filter] at hy
        have hyne : y ≠ step := fun h => by rw [h] at hy; omega
        obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hyne
        have hxlt : x.val < k.val := by
          by_cases h1 : x.castSucc < step
          · rw [Fin.succAbove_of_castSucc_lt _ _ h1] at hy; simpa using hy.2
          · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h1)] at hy
            simp only [Fin.lt_def, Fin.val_castSucc, not_lt] at h1
            simp only [Fin.val_succ] at hy; omega
        exact ⟨x, Finset.mem_filter.mpr ⟨(hmem_succ x).mp hy.1, hxlt⟩, rfl⟩
    have hpos_lt : (horizPos S' hS' k).castSucc < horizPos S hS i := by
      simp only [Fin.lt_def, Fin.val_castSucc, horizPos, ← hcard_eq]
      rcases hdel with ⟨h0, _⟩ | ⟨hn, _⟩ | ⟨hpos, hlti, hprev, _⟩
      · simp only [Fin.lt_def, Fin.val_castSucc] at hlt; omega
      · have hss : S.filter (fun m => m.val < k.val) ⊂ S.filter (fun m => m.val < i.val) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun m hm => ?_, fun heq => ?_⟩
          · simp only [Finset.mem_filter] at hm ⊢; exact ⟨hm.1, hm.2.trans hlt⟩
          · have hlast : Fin.last n ∈ S.filter (fun m => m.val < i.val) :=
              Finset.mem_filter.mpr ⟨by rw [← (show step = Fin.last n by simp [step, delStep, hn])]; exact hstep_mem, by simp [hn]⟩
            rw [← heq] at hlast
            simp only [Finset.mem_filter, Fin.val_last] at hlast
            exact absurd hlast.2 (by omega)
        exact Finset.card_lt_card hss
      · have hss : S.filter (fun m => m.val < k.val) ⊂ S.filter (fun m => m.val < i.val) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun m hm => ?_, fun heq => ?_⟩
          · simp only [Finset.mem_filter] at hm ⊢; exact ⟨hm.1, hm.2.trans hlt⟩
          · have hp : (⟨i.val - 1, by omega⟩ : Fin (n + 1)) ∈ S.filter (fun m => m.val < i.val) :=
              Finset.mem_filter.mpr ⟨hprev, by dsimp only; omega⟩
            rw [← heq] at hp
            simp only [Finset.mem_filter] at hp
            simp only [Fin.lt_def, Fin.val_castSucc] at hlt; omega
        exact Finset.card_lt_card hss
    constructor
    · rw [Fin.succAbove_of_castSucc_lt _ _ hpos_lt]
      ext; simp only [horizPos, Fin.val_castSucc, hik, hcard_eq]
    · ext; simp only [vertPos, Fin.val_castSucc, hik, hcard_eq]
  · have hge : i ≤ k.castSucc := not_lt.mp hlt
    have hik : i.succAbove k = k.succ := Fin.succAbove_of_le_castSucc i k hge
    have hi_lt : i.val < n + 1 := by simp [Fin.le_def] at hge; omega
    have hst : step = ⟨i.val, hi_lt⟩ := by simp [step, delStep, hi_lt]
    have hcard_eq : (S.filter fun m => m.val < k.val + 1).card =
        (S'.filter fun m => m.val < k.val).card + 1 := by
      have hstep_in : step ∈ S.filter (fun m => m.val < k.val + 1) :=
        Finset.mem_filter.mpr ⟨hstep_mem, by simp [hst]; simp [Fin.le_def] at hge; omega⟩
      have hbij : ((S.filter fun m => m.val < k.val + 1).erase step).card =
          (S'.filter fun m => m.val < k.val).card := by
        symm
        refine Finset.card_bij (fun x _ => step.succAbove x) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter] at hx
          simp only [Finset.mem_erase, Finset.mem_filter]
          refine ⟨Fin.succAbove_ne step x, (hmem_succ x).mpr hx.1, ?_⟩
          by_cases h1 : x.castSucc < step
          · rw [Fin.succAbove_of_castSucc_lt _ _ h1]; simp; omega
          · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h1)]; simp; omega
        · intro x1 _ x2 _ h12; exact Fin.succAbove_right_injective h12
        · intro y hy
          simp only [Finset.mem_erase, Finset.mem_filter] at hy
          obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hy.1
          have hxlt : x.val < k.val := by
            by_cases h1 : x.castSucc < step
            · simp only [Fin.lt_def, Fin.val_castSucc, hst] at h1
              simp only [Fin.le_def, Fin.val_castSucc] at hge; omega
            · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h1)] at hy
              simp only [Fin.val_succ] at hy; omega
          exact ⟨x, Finset.mem_filter.mpr ⟨(hmem_succ x).mp hy.2.1, hxlt⟩, rfl⟩
      rw [← hbij, Finset.card_erase_add_one hstep_in]
    have hpos_ge : horizPos S hS i ≤ (horizPos S' hS' k).castSucc := by
      simp only [Fin.le_def, Fin.val_castSucc, horizPos]
      have hsub : S.filter (fun m => m.val < i.val) ⊆ (S.filter fun m => m.val < k.val + 1).erase step := by
        intro m hm
        simp only [Finset.mem_filter] at hm
        simp only [Finset.mem_erase, Finset.mem_filter]
        exact ⟨fun h => by rw [h, hst] at hm; exact lt_irrefl _ hm.2, hm.1,
          by simp [Fin.le_def] at hge; omega⟩
      have hle := Finset.card_le_card hsub
      have hcard_er : ((S.filter fun m => m.val < k.val + 1).erase step).card =
          (S'.filter fun m => m.val < k.val).card := by
        have hstep_in : step ∈ S.filter (fun m => m.val < k.val + 1) :=
          Finset.mem_filter.mpr ⟨hstep_mem, by simp [hst]; simp [Fin.le_def] at hge; omega⟩
        have h1 := Finset.card_erase_add_one hstep_in
        omega
      omega
    constructor
    · rw [Fin.succAbove_of_le_castSucc _ _ hpos_ge]
      ext; simp only [horizPos, Fin.val_succ, hik, hcard_eq]
    · ext; simp only [vertPos, Fin.val_succ, hik, hcard_eq]; omega

private lemma vdel_face_positions {a b1 n : ℕ} (h : a + b1 = n)
    {S : Finset (Fin (n + 1))} (hS : S.card = a)
    {i : Fin (n + 2)} (hdel : IsVDel S i) (k : Fin (n + 1)) :
    let S' := pullStep (delStep i) S
    have hS' : S'.card = a := by
      have hSc : (Finset.univ \ S).card = b1 + 1 := by
        rw [card_sdiff_sub (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hS]; omega
      have hcomp := pullStep_card (delStep i) (delStep_mem_of_isHDel hdel) hSc
      have hpeq : pullStep (delStep i) (Finset.univ \ S) = Finset.univ \ pullStep (delStep i) S := by
        ext x; simp [pullStep]
      rw [hpeq, card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at hcomp
      have hle : (pullStep (delStep i) S).card ≤ n := by
        simpa using Finset.card_le_univ (pullStep (delStep i) S)
      change (pullStep (delStep i) S).card = a
      omega
    horizPos S hS (i.succAbove k) = horizPos S' hS' k ∧
    vertPos S hS (by omega : a + (b1 + 1) = n + 1) (i.succAbove k) =
      (vertPos S hS (by omega : a + (b1 + 1) = n + 1) i).succAbove (vertPos S' hS' h k) := by
  intro S' hS'
  set Sc := Finset.univ \ S
  have hSc : Sc.card = b1 + 1 := by
    rw [card_sdiff_sub (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hS]; omega
  have hcompl_filt : ∀ (m : ℕ) (T : Finset (Fin m)) (j : Fin (m + 1)),
      ((Finset.univ \ T).filter fun x => x.val < j.val).card = j.val - (T.filter fun x => x.val < j.val).card := by
    intro m T j
    let P : Finset (Fin m) := Finset.univ.filter fun x => x.val < j.val
    have hP : P.card = j.val := by
      have hbij : P.card = (Finset.univ : Finset (Fin j.val)).card := by
        refine Finset.card_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
        · intro x _; exact Finset.mem_univ _
        · intro x1 _ x2 _ h12; exact Fin.ext (congrArg (Fin.val (n := j.val)) h12)
        · intro y _; exact ⟨⟨y.val, by omega⟩, by simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]; exact y.isLt, Fin.ext rfl⟩
      simpa using hbij
    have heq : (Finset.univ \ T).filter (fun x => x.val < j.val) = P \ (T.filter fun x => x.val < j.val) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, P]; tauto
    have hsub : T.filter (fun x => x.val < j.val) ⊆ P := fun x hx => by
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]; exact (Finset.mem_filter.mp hx).2
    rw [heq, card_sdiff_sub hsub, hP]
  have hdual := hdel_face_positions (a1 := b1) (b := a) (by omega) hSc hdel k
  have hpeq : pullStep (delStep i) Sc = Finset.univ \ S' := by
    ext x; simp [Sc, S', pullStep]
  rcases hdual with ⟨hH, hV⟩
  have hSc_pos : ∀ j : Fin (n + 2),
      (horizPos Sc hSc j).val = (vertPos S hS (by omega : a + (b1 + 1) = n + 1) j).val := fun j => by
    simp only [horizPos, vertPos, Sc, hcompl_filt]
  have hS'_pos : ∀ j : Fin (n + 1), (horizPos (pullStep (delStep i) Sc)
      (pullStep_card (delStep i) (delStep_mem_of_isHDel hdel) hSc) j).val = (vertPos S' hS' h j).val := fun j => by
    simp only [horizPos, vertPos, hpeq, hcompl_filt]
  have hV_pos : ∀ j : Fin (n + 2),
      (vertPos Sc hSc (by omega : (b1 + 1) + a = n + 1) j).val = (horizPos S hS j).val := fun j => by
    simp only [vertPos, horizPos, Sc, hcompl_filt]
    have hle : (S.filter fun x => x.val < j.val).card ≤ j.val := by
      have hsub : S.filter (fun x => x.val < j.val) ⊆ Finset.univ.filter (fun x => x.val < j.val) :=
        fun x hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (Finset.mem_filter.mp hx).2
      have hP : (Finset.univ.filter fun x : Fin (n + 1) => x.val < j.val).card = j.val := by
        have hbij : (Finset.univ.filter fun x : Fin (n + 1) => x.val < j.val).card =
            (Finset.univ : Finset (Fin j.val)).card := by
          refine Finset.card_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
          · intro x _; exact Finset.mem_univ _
          · intro x1 _ x2 _ h12; exact Fin.ext (congrArg (Fin.val (n := j.val)) h12)
          · intro y _; exact ⟨⟨y.val, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact y.isLt, Fin.ext rfl⟩
        simpa using hbij
      exact (Finset.card_le_card hsub).trans_eq hP
    omega
  have hV'_pos : ∀ j : Fin (n + 1), (vertPos (pullStep (delStep i) Sc)
      (pullStep_card (delStep i) (delStep_mem_of_isHDel hdel) hSc) (by omega : b1 + a = n) j).val = (horizPos S' hS' j).val := fun j => by
    simp only [vertPos, horizPos, hpeq, hcompl_filt]
    have hle : (S'.filter fun x => x.val < j.val).card ≤ j.val := by
      have hsub : S'.filter (fun x => x.val < j.val) ⊆ Finset.univ.filter (fun x => x.val < j.val) :=
        fun x hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (Finset.mem_filter.mp hx).2
      have hP : (Finset.univ.filter fun x : Fin n => x.val < j.val).card = j.val := by
        have hbij : (Finset.univ.filter fun x : Fin n => x.val < j.val).card =
            (Finset.univ : Finset (Fin j.val)).card := by
          refine Finset.card_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
          · intro x _; exact Finset.mem_univ _
          · intro x1 _ x2 _ h12; exact Fin.ext (congrArg (Fin.val (n := j.val)) h12)
          · intro y _; exact ⟨⟨y.val, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact y.isLt, Fin.ext rfl⟩
        simpa using hbij
      exact (Finset.card_le_card hsub).trans_eq hP
    omega
  constructor
  · exact Fin.ext ((hV_pos (i.succAbove k)).symm.trans ((congrArg Fin.val hV).trans (hV'_pos k)))
  · have h1 : horizPos Sc hSc i = vertPos S hS (by omega : a + (b1 + 1) = n + 1) i := Fin.ext (hSc_pos i)
    have h2 : horizPos (pullStep (delStep i) Sc) (pullStep_card (delStep i) (delStep_mem_of_isHDel hdel) hSc) k =
        vertPos S' hS' h k := Fin.ext (hS'_pos k)
    exact Fin.ext ((hSc_pos (i.succAbove k)).symm.trans (by rw [hH, h1, h2]))

/-- Main chain-map theorem for the Eilenberg-Zilber bridge `ezMap`. -/
theorem ezMap_comp_tensorDiff (p : ℕ) (G X : Type*) [TopologicalSpace X] (n : ℕ) :
    (dDiff p G X n).comp (ezMap p G X (n + 1)) =
      (ezMap p G X n).comp (tensorDiff p G (singDiff p X) n) := by
  apply Finsupp.lhom_ext'; rintro ⟨⟨a0, ha0⟩, ⟨t0, s0⟩⟩; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  have heq : (Finsupp.single ⟨⟨a0, ha0⟩, (t0, s0)⟩ (1 : ZMod p) :
      TensorChain p G (fun k => SingSimplex k X) (n + 1)) =
      tensorSingleAt p G (by omega : a0 + (n + 1 - a0) = n + 1) t0 s0 := by simp [tensorSingleAt]
  rw [heq]
  have hmain : ∀ (a b : ℕ) (hab : a + b = n + 1) (t : BarTuple G a) (s' : SingSimplex b X),
      dDiff p G X n (ezMap p G X (n + 1) (tensorSingleAt p G hab t s')) =
      ezMap p G X n (tensorDiff p G (singDiff p X) n (tensorSingleAt p G hab t s')) := by
    intro a b hab t s'
    rw [ezMap_tensorSingleAt, ezBasis, map_sum]
    -- Expand LHS as sum over `P := powersetCard a × Fin (n + 2)`
    let Ps : Finset (Finset (Fin (n + 1))) := Finset.univ.powersetCard a
    let term : {S : Finset (Fin (n + 1)) // S ∈ Ps} × Fin (n + 2) → DChain p G X n := fun q =>
      ((-1 : ZMod p) ^ (shufInv q.1.val + q.2.val)) •
        Finsupp.single (dFace q.2 (ezSimplex q.1.val (Finset.mem_powersetCard.mp q.1.property).2 hab t s')) 1
    have hlhs :
        (∑ S ∈ Ps.attach, dDiff p G X n (((-1 : ZMod p) ^ shufInv S.val) •
          Finsupp.single (ezSimplex S.val (Finset.mem_powersetCard.mp S.property).2 hab t s') 1)) =
        ∑ q ∈ Ps.attach ×ˢ (Finset.univ : Finset (Fin (n + 2))), term q := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [map_smul, dDiff, simpDiff_single, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [term, smul_smul, pow_add]
    rw [hlhs]
    -- Partition `Ps.attach ×ˢ univ` into HDel, VDel, CornerHV, CornerVH
    let U := Ps.attach ×ˢ (Finset.univ : Finset (Fin (n + 2)))
    let UH := U.filter fun q => IsHDel q.1.val q.2
    let UV := U.filter fun q => IsVDel q.1.val q.2
    let UHV := U.filter fun q => IsCornerHV q.1.val q.2
    let UVH := U.filter fun q => IsCornerVH q.1.val q.2
    have hpart_disj : ∀ q ∈ U,
        (IsHDel q.1.val q.2 ∨ IsVDel q.1.val q.2 ∨ IsCornerHV q.1.val q.2 ∨ IsCornerVH q.1.val q.2) ∧
        ¬ (IsHDel q.1.val q.2 ∧ IsVDel q.1.val q.2) ∧
        ¬ (IsHDel q.1.val q.2 ∧ IsCornerHV q.1.val q.2) ∧
        ¬ (IsHDel q.1.val q.2 ∧ IsCornerVH q.1.val q.2) ∧
        ¬ (IsVDel q.1.val q.2 ∧ IsCornerHV q.1.val q.2) ∧
        ¬ (IsVDel q.1.val q.2 ∧ IsCornerVH q.1.val q.2) ∧
        ¬ (IsCornerHV q.1.val q.2 ∧ IsCornerVH q.1.val q.2) := by
      rintro ⟨⟨S, hS⟩, i⟩ _
      by_cases h0 : i.val = 0
      · by_cases hm : (0 : Fin (n + 1)) ∈ S
        · refine ⟨Or.inl (Or.inl ⟨h0, hm⟩), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [IsHDel, IsVDel, IsCornerHV, IsCornerVH, h0, hm]
        · refine ⟨Or.inr (Or.inl (Or.inl ⟨h0, by simp [hm]⟩)), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [IsHDel, IsVDel, IsCornerHV, IsCornerVH, h0, hm]
      · by_cases hn : i.val = n + 1
        · by_cases hm : Fin.last n ∈ S
          · refine ⟨Or.inl (Or.inr (Or.inl ⟨hn, hm⟩)), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              simp [IsHDel, IsVDel, IsCornerHV, IsCornerVH, hn, hm]
          · refine ⟨Or.inr (Or.inl (Or.inr (Or.inl ⟨hn, by simp [hm]⟩))), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              simp [IsHDel, IsVDel, IsCornerHV, IsCornerVH, hn, hm]
        · have hpos : 0 < i.val := by omega
          have hlt : i.val < n + 1 := by omega
          by_cases hm1 : (⟨i.val - 1, by omega⟩ : Fin (n + 1)) ∈ S <;>
          by_cases hm2 : (⟨i.val, hlt⟩ : Fin (n + 1)) ∈ S
          · refine ⟨Or.inl (Or.inr (Or.inr ⟨hpos, hlt, hm1, hm2⟩)), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              simp [IsHDel, IsVDel, IsCornerHV, IsCornerVH, h0, hn, hm1, hm2]
          · refine ⟨Or.inr (Or.inr (Or.inl ⟨hpos, hlt, hm1, hm2⟩)), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              simp [IsHDel, IsVDel, IsCornerHV, IsCornerVH, h0, hn, hm1, hm2]
          · refine ⟨Or.inr (Or.inr (Or.inr ⟨hpos, hlt, hm1, hm2⟩)), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              simp [IsHDel, IsVDel, IsCornerHV, IsCornerVH, h0, hn, hm1, hm2]
          · refine ⟨Or.inr (Or.inl (Or.inr (Or.inr ⟨hpos, hlt, by simp [hm1], by simp [hm2]⟩))),
              ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              simp [IsHDel, IsVDel, IsCornerHV, IsCornerVH, h0, hn, hm1, hm2]
    have hsplit_sum :
        (∑ q ∈ U, term q) = (∑ q ∈ UH, term q) + (∑ q ∈ UV, term q) + ((∑ q ∈ UHV, term q) + (∑ q ∈ UVH, term q)) := by
      have hUeq : U = (UH ∪ UV) ∪ (UHV ∪ UVH) := by
        ext q; simp only [Finset.mem_union, UH, UV, UHV, UVH, Finset.mem_filter]
        constructor
        · intro hq; rcases (hpart_disj q hq).1 with h | h | h | h <;> simp [hq, h]
        · rintro ((⟨hq, _⟩ | ⟨hq, _⟩) | (⟨hq, _⟩ | ⟨hq, _⟩)) <;> exact hq
      have hd1 : Disjoint UH UV := Finset.disjoint_left.mpr fun q h1 h2 =>
        (hpart_disj q (Finset.mem_filter.mp h1).1).2.1 ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
      have hd2 : Disjoint UHV UVH := Finset.disjoint_left.mpr fun q h1 h2 =>
        (hpart_disj q (Finset.mem_filter.mp h1).1).2.2.2.2.2.2 ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
      have hd3 : Disjoint (UH ∪ UV) (UHV ∪ UVH) := by
        rw [Finset.disjoint_left]; intro q h1 h2
        rcases Finset.mem_union.mp h1 with h1 | h1 <;> rcases Finset.mem_union.mp h2 with h2 | h2
        · exact (hpart_disj q (Finset.mem_filter.mp h1).1).2.2.1 ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
        · exact (hpart_disj q (Finset.mem_filter.mp h1).1).2.2.2.1 ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
        · exact (hpart_disj q (Finset.mem_filter.mp h1).1).2.2.2.2.1 ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
        · exact (hpart_disj q (Finset.mem_filter.mp h1).1).2.2.2.2.2.1 ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
      rw [hUeq, Finset.sum_union hd3, Finset.sum_union hd1, Finset.sum_union hd2]
    rw [hsplit_sum]
    -- 1. Interior corners cancel identically: `∑ UHV + ∑ UVH = 0`
    have hcorners : (∑ q ∈ UHV, term q) + (∑ q ∈ UVH, term q) = 0 := by
      have hbij : (∑ q ∈ UVH, term q) = ∑ q ∈ UHV, -term q := by
        symm
        refine Finset.sum_bij
          (fun q hq =>
            have hC : IsCornerHV q.1.val q.2 := (Finset.mem_filter.mp hq).2
            have h0 : 0 < q.2.val := hC.choose
            have h1 : q.2.val < n + 1 := hC.choose_spec.choose
            have hmem : insert ⟨q.2.val, h1⟩ (q.1.val.erase ⟨q.2.val - 1, by omega⟩) ∈ Ps := by
              rw [Finset.mem_powersetCard]
              refine ⟨Finset.subset_univ _, ?_⟩
              have hu : (⟨q.2.val - 1, by omega⟩ : Fin (n + 1)) ∈ q.1.val := hC.choose_spec.choose_spec.1
              have hv : (⟨q.2.val, h1⟩ : Fin (n + 1)) ∉ q.1.val := hC.choose_spec.choose_spec.2
              rw [Finset.card_insert_of_notMem (fun h => hv (Finset.mem_of_mem_erase h)),
                Finset.card_erase_add_one hu, (Finset.mem_powersetCard.mp q.1.property).2]
            (⟨insert ⟨q.2.val, h1⟩ (q.1.val.erase ⟨q.2.val - 1, by omega⟩), hmem⟩, q.2)) ?_ ?_ ?_ ?_
        · intro q hq
          have hC : IsCornerHV q.1.val q.2 := (Finset.mem_filter.mp hq).2
          have h0 : 0 < q.2.val := hC.choose
          have h1 : q.2.val < n + 1 := hC.choose_spec.choose
          simp only [UVH, Finset.mem_filter, U, Finset.mem_product, Finset.mem_attach,
            Finset.mem_univ, and_self, true_and]
          refine ⟨h0, h1, ?_, Finset.mem_insert_self _ _⟩
          have hne : (⟨q.2.val - 1, by omega⟩ : Fin (n + 1)) ≠ ⟨q.2.val, h1⟩ := by
            intro h; have := congrArg Fin.val h; dsimp only at this; omega
          simp [hne]
        · rintro ⟨⟨S1, hS1⟩, i1⟩ hq1 ⟨⟨S2, hS2⟩, i2⟩ hq2 heq
          rcases Prod.mk.inj heq with ⟨hseq, rfl⟩
          have hC1 : IsCornerHV S1 i1 := (Finset.mem_filter.mp hq1).2
          have hC2 : IsCornerHV S2 i1 := (Finset.mem_filter.mp hq2).2
          have h0 : 0 < i1.val := hC1.choose
          have h1 : i1.val < n + 1 := hC1.choose_spec.choose
          have hu1 : (⟨i1.val - 1, by omega⟩ : Fin (n + 1)) ∈ S1 := hC1.choose_spec.choose_spec.1
          have hv1 : (⟨i1.val, h1⟩ : Fin (n + 1)) ∉ S1 := hC1.choose_spec.choose_spec.2
          have hu2 : (⟨i1.val - 1, by omega⟩ : Fin (n + 1)) ∈ S2 := hC2.choose_spec.choose_spec.1
          have hv2 : (⟨i1.val, h1⟩ : Fin (n + 1)) ∉ S2 := hC2.choose_spec.choose_spec.2
          have hval := congrArg Subtype.val hseq
          dsimp only at hval
          have hS12 : S1 = S2 := by
            ext x
            by_cases hxu : x = ⟨i1.val - 1, by omega⟩
            · subst hxu; simp [hu1, hu2]
            · by_cases hxv : x = ⟨i1.val, h1⟩
              · subst hxv; simp [hv1, hv2]
              · have hm := Finset.ext_iff.mp hval x
                simpa [hxu, hxv] using hm
          exact Prod.ext (Subtype.ext hS12) rfl
        · rintro ⟨⟨S', hS'⟩, i⟩ hq
          have hC : IsCornerVH S' i := (Finset.mem_filter.mp hq).2
          obtain ⟨h0, h1, hu', hv'⟩ := hC
          set u : Fin (n + 1) := ⟨i.val - 1, by omega⟩
          set v : Fin (n + 1) := ⟨i.val, h1⟩
          have hne : u ≠ v := fun h => by have := congrArg Fin.val h; simp [u, v] at this; omega
          set S := insert u (S'.erase v)
          have hSm : S ∈ Ps := by
            rw [Finset.mem_powersetCard]
            refine ⟨Finset.subset_univ _, ?_⟩
            rw [Finset.card_insert_of_notMem (fun h => hu' (Finset.mem_of_mem_erase h)),
              Finset.card_erase_add_one hv', (Finset.mem_powersetCard.mp hS').2]
          refine ⟨(⟨S, hSm⟩, i), ?_, ?_⟩
          · simp only [UHV, Finset.mem_filter, U, Finset.mem_product, Finset.mem_attach,
              Finset.mem_univ, and_self, true_and]
            exact ⟨h0, h1, Finset.mem_insert_self _ _, by change v ∉ S; simp [S, hne.symm]⟩
          · change ((⟨insert v (S.erase u), _⟩ : ↥Ps), i) = ((⟨S', hS'⟩ : ↥Ps), i)
            refine Prod.ext (Subtype.ext ?_) rfl
            dsimp only
            ext x
            by_cases hxu : x = u
            · subst hxu; simp [S, hu', hne]
            · by_cases hxv : x = v
              · subst hxv; simp [S, hv']
              · simp [S, hxu, hxv]
        · intro q hq
          have hC : IsCornerHV q.1.val q.2 := (Finset.mem_filter.mp hq).2
          have h0 : 0 < q.2.val := hC.choose
          have h1 : q.2.val < n + 1 := hC.choose_spec.choose
          have hu : (⟨q.2.val - 1, by omega⟩ : Fin (n + 1)) ∈ q.1.val := hC.choose_spec.choose_spec.1
          have hv : (⟨q.2.val, h1⟩ : Fin (n + 1)) ∉ q.1.val := hC.choose_spec.choose_spec.2
          set S' := insert ⟨q.2.val, h1⟩ (q.1.val.erase ⟨q.2.val - 1, by omega⟩)
          have hinv := shufInv_swap_adj q.1.val q.2 h0 h1 hu hv
          have hcard_k : ∀ k : Fin (n + 1),
              (S'.filter fun m => m.val < (q.2.succAbove k).val).card =
              (q.1.val.filter fun m => m.val < (q.2.succAbove k).val).card := by
            intro k
            by_cases hlt : k.castSucc < q.2
            · rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
              apply card_filter_lt_eq_of_eq_below
              intro m hm
              simp only [Fin.lt_def, Fin.val_castSucc] at hlt hm
              have hmu : m ≠ ⟨q.2.val - 1, by omega⟩ := fun h => by rw [h] at hm; dsimp only at hm; omega
              have hmv : m ≠ ⟨q.2.val, h1⟩ := fun h => by rw [h] at hm; dsimp only at hm; omega
              simp [S', hmu, hmv]
            · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hlt)]
              have hkgt : q.2.val < k.succ.val := by
                simp only [Fin.lt_def, Fin.val_castSucc] at hlt; simp only [Fin.val_succ]; omega
              have hfeq : S'.filter (fun m => m.val < k.succ.val) =
                  insert ⟨q.2.val, h1⟩ ((q.1.val.filter fun m => m.val < k.succ.val).erase ⟨q.2.val - 1, by omega⟩) := by
                ext m
                by_cases hmv : m = ⟨q.2.val, h1⟩
                · subst hmv
                  simp only [Finset.mem_filter, Finset.mem_insert, true_or, iff_true, S']
                  exact ⟨trivial, hkgt⟩
                · by_cases hmu : m = ⟨q.2.val - 1, by omega⟩
                  · subst hmu
                    have hne : (⟨q.2.val - 1, by omega⟩ : Fin (n + 1)) ≠ ⟨q.2.val, h1⟩ := fun h => by
                      have := congrArg Fin.val h; dsimp only at this; omega
                    simp [S', hne]
                  · simp [S', hmu, hmv]
              rw [hfeq, Finset.card_insert_of_notMem (fun h => hv (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1),
                Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hu, by dsimp only; omega⟩)]
          have hface : dFace q.2 (ezSimplex S' (by
                rw [Finset.card_insert_of_notMem (fun h => hv (Finset.mem_of_mem_erase h)),
                  Finset.card_erase_add_one hu, (Finset.mem_powersetCard.mp q.1.property).2]) hab t s') =
              dFace q.2 (ezSimplex q.1.val (Finset.mem_powersetCard.mp q.1.property).2 hab t s') := by
            apply Prod.ext
            · funext k; simp only [dFace, barFace, faceTuple, ezSimplex, Function.comp_apply]
              congr 1; exact Fin.ext (hcard_k k)
            · simp only [dFace, ezSimplex, ezStdMap]
              change (s'.comp (affineSimplex _)).comp (stdFaceMap q.2) =
                (s'.comp (affineSimplex _)).comp (stdFaceMap q.2)
              rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc]
              congr 1
              change singFace q.2 (affineSimplex _) = singFace q.2 (affineSimplex _)
              rw [singFace_affineSimplex, singFace_affineSimplex]
              congr 1; funext k; simp only [ordFace, faceTuple, Function.comp_apply]
              congr 1; exact Fin.ext (by simp only [vertPos, hcard_k k])
          change -(((-1 : ZMod p) ^ (shufInv q.1.val + q.2.val)) •
              Finsupp.single (dFace q.2 (ezSimplex q.1.val (Finset.mem_powersetCard.mp q.1.property).2 hab t s')) 1) =
            ((-1 : ZMod p) ^ (shufInv S' + q.2.val)) •
              Finsupp.single (dFace q.2 (ezSimplex S' (by
                rw [Finset.card_insert_of_notMem (fun h => hv (Finset.mem_of_mem_erase h)),
                  Finset.card_erase_add_one hu, (Finset.mem_powersetCard.mp q.1.property).2]) hab t s')) 1
          rw [hface, hinv, ← neg_smul]
          congr 1
          rw [show shufInv q.1.val + 1 + q.2.val = (shufInv q.1.val + q.2.val) + 1 by omega, pow_succ]
          ring
      rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]
    rw [hcorners, add_zero]
    -- 2. Match `∑ UH` with barDiff term and `∑ UV` with singDiff term
    have hrhs :
        ezMap p G X n (tensorDiff p G (singDiff p X) n (tensorSingleAt p G hab t s')) =
        (match a, hab, t with
         | 0, _, _ => 0
         | a1 + 1, _, t1 =>
             ∑ r : Fin (a1 + 2), ((-1 : ZMod p) ^ r.val) •
               ezBasis p G X (by omega : a1 + b = n) (barFace r t1) s') +
        (match b, hab, s' with
         | 0, _, _ => 0
         | b1 + 1, _, s1 =>
             ((-1 : ZMod p) ^ a) • ∑ q : Fin (b1 + 2), ((-1 : ZMod p) ^ q.val) •
               ezBasis p G X (by omega : a + b1 = n) t (singFace q s1)) := by
      rw [tensorDiff_tensorSingleAt, tensorDiffBasis.eq_def, map_add]
      congr 1
      · cases a with
        | zero => simp
        | succ a1 =>
          dsimp only
          rw [barDiff, simpDiff_single, map_sum, LinearMap.sum_apply, map_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [map_smul, LinearMap.smul_apply, map_smul, tensorProdAt_single, ezMap_tensorSingleAt]
      · cases b with
        | zero => simp
        | succ b1 =>
          dsimp only
          rw [map_smul, singDiff, simpDiff_single, map_sum, map_sum]
          congr 1
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [map_smul, map_smul, tensorProdAt_single, ezMap_tensorSingleAt]
    rw [hrhs]
    congr 1
    · -- Case H: `∑ UH` = barDiff term
      cases a with
      | zero =>
        refine Finset.sum_eq_zero fun q hq => ?_
        have hS0 : q.1.val = ∅ := Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp q.1.property).2
        have hm := delStep_mem_of_isHDel (Finset.mem_filter.mp hq).2
        rw [hS0] at hm; simp at hm
      | succ a1 =>
        dsimp only
        let Ps' : Finset (Finset (Fin n)) := Finset.univ.powersetCard a1
        simp_rw [ezBasis, Finset.smul_sum]
        rw [← Finset.sum_product']
        symm
        refine Finset.sum_bij
          (fun p' _ =>
            have hS' : p'.2.val.card = a1 := (Finset.mem_powersetCard.mp p'.2.property).2
            let i := insVertex p'.2.val hS' p'.1
            let step := delStep i
            let S := insert step (p'.2.val.image step.succAbove)
            have hSm : S ∈ Ps := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
              (hdel_insert_props p'.2.val hS' p'.1).1⟩
            (⟨S, hSm⟩, i)) ?_ ?_ ?_ ?_
        · rintro ⟨r, ⟨S', hS'm⟩⟩ _
          have hS' : S'.card = a1 := (Finset.mem_powersetCard.mp hS'm).2
          simp only [UH, Finset.mem_filter, U, Finset.mem_product, Finset.mem_attach,
            Finset.mem_univ, and_self, true_and]
          exact (hdel_insert_props S' hS' r).2.1
        · rintro ⟨r1, ⟨S1, hS1m⟩⟩ _ ⟨r2, ⟨S2, hS2m⟩⟩ _ heq
          have hS1 : S1.card = a1 := (Finset.mem_powersetCard.mp hS1m).2
          have hS2 : S2.card = a1 := (Finset.mem_powersetCard.mp hS2m).2
          rcases Prod.mk.inj heq with ⟨hseq, hieq⟩
          have hval := congrArg Subtype.val hseq; dsimp only at hval
          have hS12 : S1 = S2 := by
            have := congrArg (pullStep (delStep (insVertex S1 hS1 r1))) hval
            rw [pullStep_insert, hieq, pullStep_insert] at this; exact this
          have hr12 : r1 = r2 := by
            have p1 := (hdel_insert_props S1 hS1 r1).2.2.1
            have p2 := (hdel_insert_props S2 hS2 r2).2.2.1
            rw [hval, hieq] at p1
            exact Fin.ext (p1.symm.trans p2)
          exact Prod.ext hr12 (Subtype.ext hS12)
        · rintro ⟨⟨S, hSm⟩, i⟩ hq
          have hS : S.card = a1 + 1 := (Finset.mem_powersetCard.mp hSm).2
          have hdel : IsHDel S i := (Finset.mem_filter.mp hq).2
          set S' := pullStep (delStep i) S
          have hS' : S'.card = a1 := pullStep_card (delStep i) (delStep_mem_of_isHDel hdel) hS
          have hS'm : S' ∈ Ps' := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS'⟩
          refine ⟨(horizPos S hS i, ⟨S', hS'm⟩), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_attach _ _⟩, ?_⟩
          have hi_inv := hdel_insVertex_left_inv hS hdel
          apply Prod.ext _ hi_inv
          apply Subtype.ext
          dsimp only
          rw [hi_inv]
          exact insert_pullStep (delStep i) (delStep_mem_of_isHDel hdel)
        · rintro ⟨r, ⟨S', hS'm⟩⟩ _
          have hS' : S'.card = a1 := (Finset.mem_powersetCard.mp hS'm).2
          set i := insVertex S' hS' r
          set step := delStep i
          set S := insert step (S'.image step.succAbove)
          have hprops := hdel_insert_props S' hS' r
          have hpos := hdel_face_positions (by omega : a1 + b = n) hprops.1 hprops.2.1
          have hpull : pullStep step S = S' := pullStep_insert step S'
          have hface : dFace i (ezSimplex S hprops.1 hab t s') =
              ezSimplex S' hS' (by omega : a1 + b = n) (barFace r t) s' := by
            apply Prod.ext
            · funext k
              have hp : horizPos S hprops.1 (i.succAbove k) =
                  (horizPos S hprops.1 i).succAbove
                    (horizPos (pullStep step S) (pullStep_card step (delStep_mem_of_isHDel hprops.2.1) hprops.1) k) :=
                (hpos k).1
              have hr_eq : horizPos S hprops.1 i = r := Fin.ext hprops.2.2.1
              have hpull_pos : horizPos (pullStep step S) (pullStep_card step (delStep_mem_of_isHDel hprops.2.1) hprops.1) k =
                  horizPos S' hS' k := by ext; simp [horizPos, hpull]
              simp only [dFace, barFace, faceTuple, ezSimplex, Function.comp_apply, hp, hr_eq, hpull_pos]
            · simp only [dFace, ezSimplex, ezStdMap]
              change (s'.comp (affineSimplex _)).comp (stdFaceMap i) = s'.comp (affineSimplex _)
              rw [ContinuousMap.comp_assoc]; congr 1
              change singFace i (affineSimplex _) = affineSimplex _
              rw [singFace_affineSimplex]; congr 1; funext k
              have hp : vertPos S hprops.1 hab (i.succAbove k) =
                  vertPos (pullStep step S) (pullStep_card step (delStep_mem_of_isHDel hprops.2.1) hprops.1)
                    (by omega : a1 + b = n) k := (hpos k).2
              have hpull_pos : vertPos (pullStep step S) (pullStep_card step (delStep_mem_of_isHDel hprops.2.1) hprops.1)
                  (by omega : a1 + b = n) k = vertPos S' hS' (by omega : a1 + b = n) k := by
                ext; simp [vertPos, hpull]
              simp only [ordFace, faceTuple, Function.comp_apply, hp, hpull_pos]
          change ((-1 : ZMod p) ^ r.val) • (((-1 : ZMod p) ^ shufInv S') •
              Finsupp.single (ezSimplex S' hS' (by omega : a1 + b = n) (barFace r t) s') 1) =
            ((-1 : ZMod p) ^ (shufInv S + i.val)) •
              Finsupp.single (dFace i (ezSimplex S hprops.1 hab t s')) 1
          rw [smul_smul, hface, shufInv_insert_horiz, hprops.2.2.2]
          congr 1
          have hparity : (shufInv S' + (step.val - if r.val = a1 + 1 then a1 else r.val)) + i.val =
              (r.val + shufInv S') + 2 * (step.val - if r.val = a1 + 1 then a1 else r.val) := by
            by_cases hl : r.val = a1 + 1
            · have hi : i = Fin.last (n + 1) := by simp [i, insVertex, hl]
              have hst : step = Fin.last n := by simp [step, delStep, hi]
              have hle : a1 ≤ n := by omega
              simp only [hl, ite_true, hi, hst, Fin.val_last]; omega
            · have hi_lt : i.val < n + 1 := by
                by_cases h0 : r.val = 0
                · simp [i, insVertex, h0]
                · simp [i, insVertex, h0, hl]
              have hst : step.val = i.val := by simp [step, delStep, hi_lt]
              have hle : r.val ≤ i.val := by
                have hSr : (S.filter fun m => m.val < i.val).card = r.val := hprops.2.2.1
                have hcard_le : (S.filter fun m => m.val < i.val).card ≤ i.val := by
                  have hsub : S.filter (fun m => m.val < i.val) ⊆ Finset.univ.filter (fun m => m.val < i.val) :=
                    fun m hm => by simp [(Finset.mem_filter.mp hm).2]
                  have hP : (Finset.univ.filter fun m : Fin (n + 1) => m.val < i.val).card = i.val := by
                    have hbij : (Finset.univ.filter fun m : Fin (n + 1) => m.val < i.val).card =
                        (Finset.univ : Finset (Fin i.val)).card := by
                      refine Finset.card_bij (fun m hm => ⟨m.val, (Finset.mem_filter.mp hm).2⟩) ?_ ?_ ?_
                      · intro m _; exact Finset.mem_univ _
                      · intro m1 _ m2 _ h12; exact Fin.ext (congrArg (Fin.val (n := i.val)) h12)
                      · intro j _; exact ⟨⟨j.val, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact j.isLt, Fin.ext rfl⟩
                    simpa using hbij
                  exact (Finset.card_le_card hsub).trans_eq hP
                omega
              simp only [hl, ite_false, hst]; omega
          rw [hparity, pow_add (-1 : ZMod p) (r.val + shufInv S'), pow_mul, ← pow_add]
          have hsq : (-1 : ZMod p) ^ 2 = 1 := by norm_num
          rw [hsq, one_pow, mul_one]
    · -- Case V: `∑ UV` = `(-1)^a • singDiff` term
      cases b with
      | zero =>
        refine Finset.sum_eq_zero fun q hq => ?_
        have hSc0 : Finset.univ \ q.1.val = ∅ := by
          apply Finset.card_eq_zero.mp
          rw [card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
            (Finset.mem_powersetCard.mp q.1.property).2]; omega
        have hm := delStep_mem_of_isHDel (Finset.mem_filter.mp hq).2
        rw [hSc0] at hm; simp at hm
      | succ b1 =>
        dsimp only
        let Ps' : Finset (Finset (Fin n)) := Finset.univ.powersetCard a
        rw [Finset.smul_sum]
        simp_rw [ezBasis, Finset.smul_sum]
        rw [← Finset.sum_product']
        symm
        refine Finset.sum_bij
          (fun p' _ =>
            have hS' : p'.2.val.card = a := (Finset.mem_powersetCard.mp p'.2.property).2
            let Sc' := Finset.univ \ p'.2.val
            have hSc' : Sc'.card = b1 := by
              rw [card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS']; omega
            let i := insVertex Sc' hSc' p'.1
            let step := delStep i
            let S := p'.2.val.image step.succAbove
            have hSm : S ∈ Ps := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
              by rw [Finset.card_image_of_injective _ Fin.succAbove_right_injective, hS']⟩
            (⟨S, hSm⟩, i)) ?_ ?_ ?_ ?_
        · rintro ⟨q, ⟨S', hS'm⟩⟩ _
          have hS' : S'.card = a := (Finset.mem_powersetCard.mp hS'm).2
          set Sc' := Finset.univ \ S'
          have hSc' : Sc'.card = b1 := by
            rw [card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS']; omega
          set i := insVertex Sc' hSc' q
          set step := delStep i
          have hcomp : Finset.univ \ (S'.image step.succAbove) = insert step (Sc'.image step.succAbove) := by
            ext y; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_image, Sc']
            by_cases hys : y = step
            · subst hys; simp [Fin.succAbove_ne]
            · obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hys
              simp [Fin.succAbove_right_injective.eq_iff, hys]
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩, ?_⟩
          change IsHDel (Finset.univ \ S'.image step.succAbove) i
          rw [hcomp]
          exact (hdel_insert_props Sc' hSc' q).2.1
        · rintro ⟨q1, ⟨S1, hS1m⟩⟩ _ ⟨q2, ⟨S2, hS2m⟩⟩ _ heq
          have hS1 : S1.card = a := (Finset.mem_powersetCard.mp hS1m).2
          have hS2 : S2.card = a := (Finset.mem_powersetCard.mp hS2m).2
          set Sc1 := Finset.univ \ S1
          set Sc2 := Finset.univ \ S2
          have hSc1 : Sc1.card = b1 := by
            rw [card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS1]; omega
          have hSc2 : Sc2.card = b1 := by
            rw [card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS2]; omega
          rcases Prod.mk.inj heq with ⟨hseq, hieq⟩
          have hval := congrArg Subtype.val hseq; dsimp only at hval
          have hS12 : S1 = S2 := by
            ext x
            have hm := Finset.ext_iff.mp hval ((delStep (insVertex Sc1 hSc1 q1)).succAbove x)
            rw [hieq] at hm
            simpa [Finset.mem_image, Fin.succAbove_right_injective.eq_iff] using hm
          have hq12 : q1 = q2 := by
            have hcomp : ∀ (T : Finset (Fin n)) (st : Fin (n + 1)),
                Finset.univ \ (T.image st.succAbove) = insert st ((Finset.univ \ T).image st.succAbove) := by
              intro T st; ext y; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and,
                Finset.mem_insert, Finset.mem_image]
              by_cases hys : y = st
              · subst hys; simp [Fin.succAbove_ne]
              · obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hys
                simp [Fin.succAbove_right_injective.eq_iff, hys]
            have p1 := (hdel_insert_props Sc1 hSc1 q1).2.2.1
            have p2 := (hdel_insert_props Sc2 hSc2 q2).2.2.1
            rw [← hcomp S1, hval, hieq, hcomp S2] at p1
            exact Fin.ext (p1.symm.trans p2)
          exact Prod.ext hq12 (Subtype.ext hS12)
        · rintro ⟨⟨S, hSm⟩, i⟩ hq
          have hS : S.card = a := (Finset.mem_powersetCard.mp hSm).2
          have hdel : IsVDel S i := (Finset.mem_filter.mp hq).2
          set step := delStep i
          set Sc := Finset.univ \ S
          have hSc : Sc.card = b1 + 1 := by
            rw [card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS]; omega
          set S' := pullStep step S
          have hpeq : pullStep step Sc = Finset.univ \ S' := by ext x; simp [Sc, S', pullStep]
          have hS' : S'.card = a := by
            have hcomp := pullStep_card step (delStep_mem_of_isHDel hdel) hSc
            rw [hpeq, card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at hcomp
            have hle : S'.card ≤ n := by simpa using Finset.card_le_univ S'
            omega
          have hS'm : S' ∈ Ps' := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS'⟩
          set q := vertPos S hS hab i
          refine ⟨(q, ⟨S', hS'm⟩), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_attach _ _⟩, ?_⟩
          have hSc' : (Finset.univ \ S').card = b1 := by
            rw [card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS']; omega
          have hq_eq : q = horizPos Sc hSc i := by
            ext; simp only [q, vertPos, horizPos, Sc]
            let P : Finset (Fin (n + 1)) := Finset.univ.filter fun x => x.val < i.val
            have hP : P.card = i.val := by
              have hbij : P.card = (Finset.univ : Finset (Fin i.val)).card := by
                refine Finset.card_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
                · intro x _; exact Finset.mem_univ _
                · intro x1 _ x2 _ h12; exact Fin.ext (congrArg (Fin.val (n := i.val)) h12)
                · intro y _; exact ⟨⟨y.val, by omega⟩, by simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]; exact y.isLt, Fin.ext rfl⟩
              simpa using hbij
            have heq1 : (Finset.univ \ S).filter (fun x => x.val < i.val) = P \ (S.filter fun x => x.val < i.val) := by
              ext x; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, P]; tauto
            have hsub : S.filter (fun x => x.val < i.val) ⊆ P := fun x hx => by
              simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]; exact (Finset.mem_filter.mp hx).2
            rw [heq1, card_sdiff_sub hsub, hP]
          have hi_inv : insVertex (Finset.univ \ S') hSc' q = i := by
            have hli := hdel_insVertex_left_inv hSc hdel
            have haux : ∀ (T : Finset (Fin n)) (hT : T = Finset.univ \ S') (hc : T.card = b1) (r1 r2 : Fin (b1 + 2)),
                r1 = r2 → insVertex T hc r1 = insVertex (Finset.univ \ S') hSc' r2 := by
              rintro _ rfl _ _ _ rfl; rfl
            exact (haux (pullStep step Sc) hpeq (pullStep_card step (delStep_mem_of_isHDel hdel) hSc)
              (horizPos Sc hSc i) q hq_eq.symm).symm.trans hli
          apply Prod.ext _ hi_inv
          apply Subtype.ext
          dsimp only
          rw [hi_inv]
          have hstep_notS : step ∉ S := (Finset.mem_sdiff.mp (delStep_mem_of_isHDel hdel)).2
          ext y; simp only [Finset.mem_image, S', pullStep, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨x, hx, rfl⟩; exact hx
          · intro hy
            have hyne : y ≠ step := fun h => hstep_notS (h ▸ hy)
            obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hyne
            exact ⟨x, hy, rfl⟩
        · rintro ⟨q, ⟨S', hS'm⟩⟩ _
          have hS' : S'.card = a := (Finset.mem_powersetCard.mp hS'm).2
          set Sc' := Finset.univ \ S'
          have hSc' : Sc'.card = b1 := by
            rw [card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS']; omega
          set i := insVertex Sc' hSc' q
          set step := delStep i
          set S := S'.image step.succAbove
          have hS : S.card = a := by
            rw [Finset.card_image_of_injective _ Fin.succAbove_right_injective, hS']
          have hcomp : Finset.univ \ S = insert step (Sc'.image step.succAbove) := by
            ext y; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_image, Sc', S]
            by_cases hys : y = step
            · subst hys; simp [Fin.succAbove_ne]
            · obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hys
              simp [Fin.succAbove_right_injective.eq_iff, hys]
          have hprops := hdel_insert_props Sc' hSc' q
          have hvdel : IsVDel S i := by rw [IsVDel, hcomp]; exact hprops.2.1
          have hpos := vdel_face_positions (by omega : a + b1 = n) hS hvdel
          have hpull : pullStep step S = S' := by
            ext x; simp [pullStep, S, Fin.succAbove_right_injective.eq_iff]
          have hq_eq : vertPos S hS hab i = q := by
            ext
            have hSc_filt : ((Finset.univ \ S).filter fun m => m.val < i.val).card = q.val := by
              rw [hcomp]; exact hprops.2.2.1
            have hP : (Finset.univ.filter fun x : Fin (n + 1) => x.val < i.val).card = i.val := by
              have hbij : (Finset.univ.filter fun x : Fin (n + 1) => x.val < i.val).card =
                  (Finset.univ : Finset (Fin i.val)).card := by
                refine Finset.card_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
                · intro x _; exact Finset.mem_univ _
                · intro x1 _ x2 _ h12; exact Fin.ext (congrArg (Fin.val (n := i.val)) h12)
                · intro y _; exact ⟨⟨y.val, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact y.isLt, Fin.ext rfl⟩
              simpa using hbij
            have heq1 : (Finset.univ \ S).filter (fun x => x.val < i.val) =
                (Finset.univ.filter fun x => x.val < i.val) \ (S.filter fun x => x.val < i.val) := by
              ext x; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
            have hsub : S.filter (fun x => x.val < i.val) ⊆ Finset.univ.filter (fun x => x.val < i.val) :=
              fun x hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (Finset.mem_filter.mp hx).2
            rw [heq1, card_sdiff_sub hsub, hP] at hSc_filt
            exact hSc_filt
          have hface : dFace i (ezSimplex S hS hab t s') =
              ezSimplex S' hS' (by omega : a + b1 = n) t (singFace q s') := by
            apply Prod.ext
            · funext k
              have hp : horizPos S hS (i.succAbove k) =
                  horizPos (pullStep step S) (show (pullStep step S).card = a by rw [hpull]; exact hS') k := (hpos k).1
              have hpull_pos : horizPos (pullStep step S) (show (pullStep step S).card = a by rw [hpull]; exact hS') k =
                  horizPos S' hS' k := by ext; simp [horizPos, hpull]
              simp only [dFace, barFace, faceTuple, ezSimplex, Function.comp_apply, hp, hpull_pos]
            · simp only [dFace, ezSimplex, ezStdMap]
              change (s'.comp (affineSimplex _)).comp (stdFaceMap i) =
                (s'.comp (stdFaceMap q)).comp (affineSimplex _)
              rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc]; congr 1
              change singFace i (affineSimplex _) = (stdFaceMap q).comp (affineSimplex _)
              rw [singFace_affineSimplex, stdFaceMap_eq_affineSimplex,
                affineSimplex_comp_affineSimplex]
              congr 1; funext k
              have hp : vertPos S hS hab (i.succAbove k) =
                  (vertPos S hS hab i).succAbove
                    (vertPos (pullStep step S) (show (pullStep step S).card = a by rw [hpull]; exact hS')
                      (by omega : a + b1 = n) k) := (hpos k).2
              have hpull_pos : vertPos (pullStep step S) (show (pullStep step S).card = a by rw [hpull]; exact hS')
                  (by omega : a + b1 = n) k = vertPos S' hS' (by omega : a + b1 = n) k := by
                ext; simp [vertPos, hpull]
              simp only [ordFace, faceTuple, Function.comp_apply, hp, hq_eq, hpull_pos,
                affineSimplex_stdVertex, stdIdTuple]
          change ((-1 : ZMod p) ^ a) • (((-1 : ZMod p) ^ q.val) • (((-1 : ZMod p) ^ shufInv S') •
              Finsupp.single (ezSimplex S' hS' (by omega : a + b1 = n) t (singFace q s')) 1)) =
            ((-1 : ZMod p) ^ (shufInv S + i.val)) •
              Finsupp.single (dFace i (ezSimplex S hS hab t s')) 1
          rw [smul_smul, smul_smul, hface, shufInv_insert_vert]
          congr 1
          -- Check exact sign: `(shufInv S' + (a - h)) + i.val = a + q.val + shufInv S'`
          have hfilt_compl : (S'.filter fun y => (step.succAbove y).val < step.val).card =
              step.val - (if q.val = b1 + 1 then b1 else q.val) := by
            have hP : (Finset.univ.filter fun y : Fin n => (step.succAbove y).val < step.val).card = step.val := by
              have hbij : (Finset.univ.filter fun y : Fin n => (step.succAbove y).val < step.val).card =
                  (Finset.univ : Finset (Fin step.val)).card := by
                refine Finset.card_bij (fun y hy => ⟨(step.succAbove y).val, (Finset.mem_filter.mp hy).2⟩) ?_ ?_ ?_
                · intro y _; exact Finset.mem_univ _
                · intro y1 _ y2 _ h12; exact Fin.succAbove_right_injective (Fin.ext (congrArg (Fin.val (n := step.val)) h12))
                · intro j _
                  refine ⟨⟨j.val, by omega⟩, ?_, ?_⟩
                  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    rw [Fin.succAbove_of_castSucc_lt _ _ (by simp only [Fin.lt_def, Fin.val_castSucc]; exact j.isLt)]
                    exact j.isLt
                  · ext; dsimp only
                    rw [Fin.succAbove_of_castSucc_lt _ _ (by simp only [Fin.lt_def, Fin.val_castSucc]; exact j.isLt)]; rfl
              simpa using hbij
            have heq1 : (S'.filter fun y => (step.succAbove y).val < step.val) =
                (Finset.univ.filter fun y => (step.succAbove y).val < step.val) \
                  (Sc'.filter fun y => (step.succAbove y).val < step.val) := by
              ext y; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, Sc']; tauto
            have hsub : (Sc'.filter fun y => (step.succAbove y).val < step.val) ⊆
                Finset.univ.filter fun y => (step.succAbove y).val < step.val :=
              fun y hy => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (Finset.mem_filter.mp hy).2
            rw [heq1, card_sdiff_sub hsub, hP, hprops.2.2.2]
          have hsum_eq : (shufInv S' + (S'.card - (S'.filter fun y => (step.succAbove y).val < step.val).card)) + i.val =
              a + (q.val + shufInv S') := by
            rw [hS', hfilt_compl]
            by_cases hl : q.val = b1 + 1
            · have hi : i = Fin.last (n + 1) := by simp [i, insVertex, hl]
              have hst : step = Fin.last n := by simp [step, delStep, hi]
              simp only [hl, ite_true, hi, hst, Fin.val_last]; omega
            · have hi_lt : i.val < n + 1 := by
                by_cases h0 : q.val = 0
                · simp [i, insVertex, h0]
                · simp [i, insVertex, h0, hl]
              have hst : step.val = i.val := by simp [step, delStep, hi_lt]
              have hq_le : q.val ≤ i.val := by
                have hle2 : q.val ≤ step.val := by
                  have h1 : (Sc'.filter fun y => (step.succAbove y).val < step.val).card ≤ step.val := by
                    have hsub : Sc'.filter (fun y => (step.succAbove y).val < step.val) ⊆
                        Finset.univ.filter (fun y => (step.succAbove y).val < step.val) :=
                      fun y hy => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (Finset.mem_filter.mp hy).2
                    have hP : (Finset.univ.filter fun y : Fin n => (step.succAbove y).val < step.val).card = step.val := by
                      have hbij : (Finset.univ.filter fun y : Fin n => (step.succAbove y).val < step.val).card =
                          (Finset.univ : Finset (Fin step.val)).card := by
                        refine Finset.card_bij (fun y hy => ⟨(step.succAbove y).val, (Finset.mem_filter.mp hy).2⟩) ?_ ?_ ?_
                        · intro y _; exact Finset.mem_univ _
                        · intro y1 _ y2 _ h12; exact Fin.succAbove_right_injective (Fin.ext (congrArg (Fin.val (n := step.val)) h12))
                        · intro j _
                          refine ⟨⟨j.val, by omega⟩, ?_, ?_⟩
                          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                            rw [Fin.succAbove_of_castSucc_lt _ _ (by simp only [Fin.lt_def, Fin.val_castSucc]; exact j.isLt)]
                            exact j.isLt
                          · ext; dsimp only
                            rw [Fin.succAbove_of_castSucc_lt _ _ (by simp only [Fin.lt_def, Fin.val_castSucc]; exact j.isLt)]; rfl
                      simpa using hbij
                    exact (Finset.card_le_card hsub).trans_eq hP
                  have h2 : (Sc'.filter fun y => (step.succAbove y).val < step.val).card =
                      if q.val = b1 + 1 then b1 else q.val := hprops.2.2.2
                  simp only [hl, ite_false] at h2; omega
                omega
              have hdiff_le : step.val - q.val ≤ a := by
                have hle : (S'.filter fun y => (step.succAbove y).val < step.val).card ≤ S'.card :=
                  Finset.card_filter_le _ _
                rw [hfilt_compl, hS'] at hle; simp only [hl, ite_false] at hle; exact hle
              simp only [hl, ite_false, hst] at hdiff_le ⊢; omega
          rw [← pow_add, ← pow_add, hsum_eq, add_assoc]
  exact hmain a0 (n + 1 - a0) (by omega) t0 s0

/-! ### 1-Shuffle Collapse Theorem (`dEval_dCup_ezMap_collapse`) -/

/-- Canonical identity shuffle `S0 = {0, ..., a - 1} ⊆ Fin (a + b)`. -/
private def initShuffle (a b : ℕ) : Finset (Fin (a + b)) :=
  Finset.univ.filter fun m => m.val < a

private lemma card_initShuffle (a b : ℕ) : (initShuffle a b).card = a := by
  have hbij : (initShuffle a b).card = (Finset.univ : Finset (Fin a)).card := by
    refine Finset.card_bij (fun m hm => ⟨m.val, (Finset.mem_filter.mp hm).2⟩) ?_ ?_ ?_
    · intro m _; exact Finset.mem_univ _
    · intro m1 _ m2 _ h12; exact Fin.ext (congrArg (Fin.val (n := a)) h12)
    · intro j _; exact ⟨⟨j.val, by omega⟩, by simp only [initShuffle, Finset.mem_filter, Finset.mem_univ, true_and]; exact j.isLt, Fin.ext rfl⟩
  simpa using hbij

private lemma shufInv_initShuffle (a b : ℕ) : shufInv (initShuffle a b) = 0 := by
  unfold shufInv; apply Finset.card_eq_zero.mpr; ext ⟨x, y⟩
  simp only [shufInvSet, initShuffle, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false, not_and]
  intro hx hy hlt; exact hy (lt_trans hlt hx)

/-- **1-Shuffle Collapse Theorem**: on `ezMap (z_G ⊗ c_X)`, the cup product `u ⌣ v` of a
    degenerate-vanishing bar-only cocycle `u` and a singular-only cocycle `v` collapses to
    the single identity shuffle `S0 = {0, ..., a - 1}`, giving `(evalBar u z_G) * (evalSing v c_X)`! -/
theorem dEval_dCup_ezMap_collapse {p : ℕ} {G X : Type*} [TopologicalSpace X] {a b : ℕ}
    (u : DCochain p G X a) (v : DCochain p G X b)
    (uBar : BarTuple G a → ZMod p) (vSing : SingSimplex b X → ZMod p)
    (hu : ∀ t σ, u (t, σ) = uBar t)
    (hv : ∀ t σ, v (t, σ) = vSing σ)
    (hu_degen : ∀ t : BarTuple G a, (∃ i : Fin a, t i.castSucc = t i.succ) → uBar t = 0)
    (zG : BarChain p G a) (cX : SingChain p X b) :
    dEval (dCup (rfl : a + b = a + b) u v) (ezMap p G X (a + b) (tensorProd p G a b zG cX)) =
      (Finsupp.linearCombination (ZMod p) uBar zG) * (Finsupp.linearCombination (ZMod p) vSing cX) := by
  rw [ezMap_tensorProdAt, map_sum]
  have hsingle : ∀ (t : BarTuple G a) (s : SingSimplex b X),
      dEval (dCup (rfl : a + b = a + b) u v) (ezBasis p G X rfl t s) = uBar t * vSing s := by
    intro t s
    rw [ezBasis, map_sum]
    set S0 := initShuffle a b
    have hS0m : S0 ∈ (Finset.univ.powersetCard a : Finset (Finset (Fin (a + b)))) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_initShuffle a b⟩
    rw [Finset.sum_eq_single ⟨S0, hS0m⟩]
    · rw [map_smul, dEval_single, shufInv_initShuffle, pow_zero, one_smul, dCup, hu, hv]
      have hbar : barFront a (by omega) (ezSimplex S0 (card_initShuffle a b) rfl t s).1 = t := by
        funext k; simp only [barFront, ezSimplex]
        congr 1; ext; simp only [horizPos]
        have hbij : (S0.filter fun m => m.val < k.val).card = (Finset.univ : Finset (Fin k.val)).card := by
          refine Finset.card_bij (fun m hm => ⟨m.val, (Finset.mem_filter.mp hm).2⟩) ?_ ?_ ?_
          · intro m _; exact Finset.mem_univ _
          · intro m1 _ m2 _ h12; exact Fin.ext (congrArg (Fin.val (n := k.val)) h12)
          · intro j _; exact ⟨⟨j.val, by omega⟩, by simp only [S0, initShuffle, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨by omega, j.isLt⟩, Fin.ext rfl⟩
        simpa using hbij
      have hsing : (ezSimplex S0 (card_initShuffle a b) rfl t s).2.comp (stdBackMap a b rfl) = s := by
        simp only [ezSimplex, ContinuousMap.comp_assoc]
        have hstd : (ezStdMap S0 (card_initShuffle a b) rfl).comp (stdBackMap a b rfl) = ContinuousMap.id _ := by
          ext w j
          change ∑ m : Fin (a + b + 1), (stdBackMap a b rfl w).val m *
            (sdStdVertex (vertPos S0 (card_initShuffle a b) rfl m)).val j = w.val j
          have hlt_aj : a + j.val < a + b + 1 := by omega
          have hterm : ∀ m : Fin (a + b + 1),
              (stdBackMap a b rfl w).val m * (sdStdVertex (vertPos S0 (card_initShuffle a b) rfl m)).val j =
              if m = ⟨a + j.val, hlt_aj⟩ then w.val j else 0 := by
            intro m
            by_cases hma : a ≤ m.val
            · have hS0_sub : S0.filter (fun x => x.val < m.val) = S0 := by
                ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
                intro hx; have := (Finset.mem_filter.mp hx).2; omega
              have hvpos : (vertPos S0 (card_initShuffle a b) rfl m).val = m.val - a := by
                change m.val - (S0.filter fun x => x.val < m.val).card = m.val - a
                rw [hS0_sub]; exact congrArg (m.val - ·) (card_initShuffle a b)
              simp only [stdBackMap, ContinuousMap.coe_mk, dif_pos hma, sdStdVertex]
              by_cases hmj : m = ⟨a + j.val, hlt_aj⟩
              · have hmval : m.val = a + j.val := congrArg Fin.val hmj
                have hjv : j = vertPos S0 (card_initShuffle a b) rfl m :=
                  Fin.ext (by rw [hvpos, hmval]; omega)
                have hsub : (⟨m.val - a, by omega⟩ : Fin (b + 1)) = j := Fin.ext (by dsimp only; omega)
                rw [if_pos hjv, if_pos hmj, mul_one]
                exact congrArg w.val hsub
              · have hjne : j ≠ vertPos S0 (card_initShuffle a b) rfl m := fun h => by
                  have h1 := congrArg Fin.val h; rw [hvpos] at h1
                  exact hmj (Fin.ext (by show m.val = a + j.val; omega))
                rw [if_neg hjne, if_neg hmj, mul_zero]
            · have hmj : m ≠ ⟨a + j.val, hlt_aj⟩ := fun h => by
                have := congrArg Fin.val h; dsimp only at this; omega
              simp [stdBackMap, dif_neg hma, hmj]
          simp_rw [hterm]
          simp
        rw [hstd, ContinuousMap.comp_id]
      change uBar (barFront a (by omega) (ezSimplex S0 (card_initShuffle a b) rfl t s).1) *
          vSing ((ezSimplex S0 (card_initShuffle a b) rfl t s).2.comp (stdBackMap a b rfl)) = uBar t * vSing s
      rw [hbar, hsing]
    · rintro ⟨S, hSm⟩ _ hne
      have hS : S.card = a := (Finset.mem_powersetCard.mp hSm).2
      have hSne : S ≠ S0 := fun h => hne (Subtype.ext h)
      have hex : ∃ m : Fin (a + b), m.val < a ∧ m ∉ S := by
        by_contra hall
        push_neg at hall
        have hsub : S0 ⊆ S := fun m hm => hall m (Finset.mem_filter.mp hm).2
        exact hSne (Finset.eq_of_subset_of_card_le hsub (by rw [hS, card_initShuffle])).symm
      obtain ⟨m, hma, hmS⟩ := hex
      rw [map_smul, dEval_single, dCup, hu]
      have hdeg : uBar (barFront a (by omega) (ezSimplex S hS rfl t s).1) = 0 := by
        apply hu_degen
        refine ⟨⟨m.val, hma⟩, ?_⟩
        simp only [barFront, ezSimplex]
        congr 1; ext; simp only [horizPos]
        have hfeq : S.filter (fun x => x.val < m.val) = S.filter (fun x => x.val < m.val + 1) := by
          ext x; simp only [Finset.mem_filter]; constructor
          · rintro ⟨hx, hlt⟩; exact ⟨hx, by omega⟩
          · rintro ⟨hx, hlt⟩
            refine ⟨hx, ?_⟩
            have hxne : x ≠ m := fun h => hmS (h ▸ hx)
            have hvne : x.val ≠ m.val := fun h => hxne (Fin.ext h)
            omega
        exact congrArg Finset.card hfeq
      change ((-1 : ZMod p) ^ shufInv S) •
        (uBar (barFront a (by omega) (ezSimplex S hS rfl t s).1) *
          v (dBack a b rfl (ezSimplex S hS rfl t s))) = 0
      rw [hdeg, zero_mul, smul_zero]
    · intro h; exact absurd (Finset.mem_attach _ _) h
  have hL :
      (∑ t ∈ zG.support, dEval (dCup (rfl : a + b = a + b) u v)
        (∑ s ∈ cX.support, (zG t * cX s) • ezBasis p G X rfl t s)) =
      ∑ t ∈ zG.support, ∑ s ∈ cX.support, (zG t * uBar t) * (cX s * vSing s) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, hsingle, smul_eq_mul]; ring
  rw [hL, ← Finset.sum_mul_sum]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]

end BlagojevicTverberg
end
