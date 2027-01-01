import Mathlib
import Conjectures.EdgePublic.TothBridgeContactMeasures.PermMenshov
import Conjectures.EdgePublic.TothBridgeContactMeasures.ArcCutGeometry

/-!
  Step 2 for `TothWeightedMultipleArcs`:
  Fixed-grid multi-arc rewiring estimate on `S_k` (`unifK k`).

  For any fixed grid parameter `G ≥ 1` (independent of `k` and `l`), every `π`-arc in `Fin k`
  (with `π = foataInv w`) is sandwiched from below by a union of at most two grid intervals
  (giving at most `(G + 1)^4` grid shapes) with boundary remainder covered by at most `4`
  single grid blocks (each of size `≤ k / G + 1`).

  For any `m`-block partition and nonnegative hollow `m`-tensor `M : (Fin m → Fin k) → ℝ`,
  the uniform variance over `w : Equiv.Perm (Fin k)` on a fixed box `Q : Fin m → Finset (Fin k)`
  is bounded by `C(m) * ((∑ M)^2 / k + ∑_b ∑_x (marginal_b M x)^2)`, with ZERO `log k` loss!
-/

namespace TothWeightedMultipleArcs.GridArcRewire

open Finset
open Conjectures.EdgePublic.TothBridgeContactMeasures.PermMenshov
open Conjectures.EdgePublic.TothBridgeContactMeasures.ArcCutGeometry
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics
open scoped BigOperators Classical

/-- The `q`-th grid block in `Fin k` for `G` equal-ish blocks. -/
def gridBlock (k G : ℕ) (q : Fin G) : Finset (Fin k) :=
  Finset.univ.filter (fun p : Fin k => q.val * k ≤ G * p.val ∧ G * p.val < (q.val + 1) * k)

lemma gridBlock_pairwise_disjoint (k G : ℕ) :
    Pairwise (fun q₁ q₂ : Fin G => Disjoint (gridBlock k G q₁) (gridBlock k G q₂)) := by
  intro q₁ q₂ hne
  rw [Finset.disjoint_left]
  intro p h₁ h₂
  simp only [gridBlock, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have : (q₁.val + 1) * k ≤ q₂.val * k := Nat.mul_le_mul_right k hlt
    omega
  · have : (q₂.val + 1) * k ≤ q₁.val * k := Nat.mul_le_mul_right k hgt
    omega

lemma mem_gridBlock_iff {k G : ℕ} (hk : 0 < k) (hG : 0 < G) (p : Fin k) :
    ∃! q : Fin G, p ∈ gridBlock k G q := by
  have hlt : G * p.val / k < G := by
    rw [Nat.div_lt_iff_lt_mul hk]
    exact Nat.mul_lt_mul_of_pos_left p.isLt hG
  refine ⟨⟨G * p.val / k, hlt⟩, ?_, ?_⟩
  · simp only [gridBlock, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨Nat.div_mul_le_self (G * p.val) k, ?_⟩
    have h1 := Nat.lt_mul_div_succ (G * p.val) hk
    linarith [Nat.mul_comm k (G * p.val / k + 1)]
  · intro q hq
    simp only [gridBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    apply Fin.ext
    have h1 : q.val ≤ G * p.val / k := (Nat.le_div_iff_mul_le hk).mpr hq.1
    have h2 : G * p.val / k < q.val + 1 := (Nat.div_lt_iff_lt_mul hk).mpr hq.2
    dsimp only; omega

lemma card_gridBlock_le {k G : ℕ} (hG : 0 < G) (q : Fin G) :
    ((gridBlock k G q).card : ℝ) ≤ (k : ℝ) / (G : ℝ) + 1 := by
  have hnat : (gridBlock k G q).card ≤ k / G + 1 := by
    by_cases hne : (gridBlock k G q).Nonempty
    · let pmin := (gridBlock k G q).min' hne
      have hpmin : pmin ∈ gridBlock k G q := Finset.min'_mem _ hne
      have hpmin_b := (Finset.mem_filter.mp hpmin).2
      have hsub : (gridBlock k G q).image (fun p : Fin k => p.val - pmin.val) ⊆
          Finset.range (k / G + 1) := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨p, hp, rfl⟩
        have hple : pmin ≤ p := Finset.min'_le _ p hp
        have hp_b := (Finset.mem_filter.mp hp).2
        rw [Finset.mem_range]
        have hdiff : G * (p.val - pmin.val) < k := by
          have : G * pmin.val + G * (p.val - pmin.val) = G * p.val := by
            rw [← Nat.mul_add, Nat.add_sub_of_le hple]
          have : (q.val + 1) * k = q.val * k + k := by ring
          omega
        have hklt : k < (k / G + 1) * G := by
          have := Nat.lt_mul_div_succ k hG
          linarith [Nat.mul_comm G (k / G + 1)]
        have hmul : (p.val - pmin.val) * G < (k / G + 1) * G := by
          linarith [Nat.mul_comm G (p.val - pmin.val)]
        exact (Nat.mul_lt_mul_right hG).mp hmul
      have hinj : Set.InjOn (fun p : Fin k => p.val - pmin.val) (gridBlock k G q) := by
        intro p₁ hp₁ p₂ hp₂ heq
        have h1 : pmin.val ≤ p₁.val := Finset.min'_le _ p₁ hp₁
        have h2 : pmin.val ≤ p₂.val := Finset.min'_le _ p₂ hp₂
        dsimp only at heq
        exact Fin.ext (by omega)
      calc (gridBlock k G q).card
          = ((gridBlock k G q).image (fun p : Fin k => p.val - pmin.val)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (k / G + 1)).card := Finset.card_le_card hsub
        _ = k / G + 1 := Finset.card_range _
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  have hcast : ((gridBlock k G q).card : ℝ) ≤ (k / G : ℕ) + 1 := by exact_mod_cast hnat
  have hdiv : ((k / G : ℕ) : ℝ) ≤ (k : ℝ) / (G : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hG)]
    exact_mod_cast Nat.div_mul_le_self k G
  linarith

/-- A single grid interval `[c, d)` of blocks (`c ≤ d ≤ G`). -/
def gridInterval (k G c d : ℕ) : Finset (Fin k) :=
  (Finset.univ.filter (fun q : Fin G => c ≤ q.val ∧ q.val < d)).biUnion (gridBlock k G)

/-- A union of two grid intervals, parameterized by `Fin (G + 1)^4`. -/
def gridTwoInt (k G : ℕ) (p : Fin (G + 1) × Fin (G + 1) × Fin (G + 1) × Fin (G + 1)) : Finset (Fin k) :=
  gridInterval k G p.1.val p.2.1.val ∪ gridInterval k G p.2.2.1.val p.2.2.2.val

/-- Every index interval `{p : Fin k | a ≤ p.val ∧ p.val < b}` is sandwiched from below by
a grid interval `gridInterval k G c d` with remainder covered by at most 2 grid blocks. -/
lemma interval_grid_sandwich {k G : ℕ} (hk : 0 < k) (hG : 0 < G) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ k) :
    ∃ (c d : Fin (G + 1)) (q₁ q₂ : Fin G),
      let I : Finset (Fin k) := Finset.univ.filter (fun p : Fin k => a ≤ p.val ∧ p.val < b)
      gridInterval k G c.val d.val ⊆ I ∧
      I \ gridInterval k G c.val d.val ⊆ gridBlock k G q₁ ∪ gridBlock k G q₂ := by
  let I : Finset (Fin k) := Finset.univ.filter (fun p : Fin k => a ≤ p.val ∧ p.val < b)
  let q_lo : Fin G := ⟨min (G - 1) (G * a / k), by omega⟩
  let q_hi : Fin G := ⟨min (G - 1) (G * (b - 1) / k), by omega⟩
  -- Blocks strictly inside `I`: those `q` with `q.val * k ≥ G * a` and `(q.val + 1) * k ≤ G * b`?
  -- Even simpler: let `c = q_lo.val + 1`, `d = q_hi.val` if `q_lo.val + 1 ≤ q_hi.val`, else `c = 0, d = 0`.
  by_cases hnon : a < b
  · have hqa : G * a / k < G := by
      rw [Nat.div_lt_iff_lt_mul hk]
      exact Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hnon hb) hG
    have hqb : G * (b - 1) / k < G := by
      rw [Nat.div_lt_iff_lt_mul hk]
      exact Nat.mul_lt_mul_of_pos_left (by omega) hG
    have hq_lo_eq : q_lo.val = G * a / k := by dsimp [q_lo]; omega
    have hq_hi_eq : q_hi.val = G * (b - 1) / k := by dsimp [q_hi]; omega
    refine ⟨⟨q_lo.val + 1, by omega⟩, ⟨q_hi.val, by omega⟩, q_lo, q_hi, ?_, ?_⟩
    · intro p hp
      simp only [gridInterval, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        gridBlock] at hp
      rcases hp with ⟨q, ⟨hqc, hqd⟩, hqp1, hqp2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have ha_lt : G * a < (q_lo.val + 1) * k := by
        rw [hq_lo_eq]
        have h1 := Nat.lt_mul_div_succ (G * a) hk
        linarith [Nat.mul_comm k (G * a / k + 1)]
      have h1 : G * a < G * p.val := lt_of_lt_of_le ha_lt
        (le_trans (Nat.mul_le_mul_right k hqc) hqp1)
      have hb_ge : q_hi.val * k ≤ G * (b - 1) := by
        rw [hq_hi_eq]; exact Nat.div_mul_le_self (G * (b - 1)) k
      have h2 : G * p.val < G * b := by
        have h3 : (q.val + 1) * k ≤ q_hi.val * k := Nat.mul_le_mul_right k hqd
        have h4 : G * (b - 1) < G * b := Nat.mul_lt_mul_of_pos_left (by omega) hG
        omega
      exact ⟨(Nat.mul_lt_mul_left hG).mp h1 |>.le, (Nat.mul_lt_mul_left hG).mp h2⟩
    · intro p hp
      rw [Finset.mem_sdiff] at hp
      rcases hp with ⟨hpI, hpnot⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpI
      obtain ⟨q, hqp, _⟩ := mem_gridBlock_iff hk hG p
      have hq_b := (Finset.mem_filter.mp hqp).2
      have hq_ge : q_lo.val ≤ q.val := by
        rw [hq_lo_eq]
        have h1 : G * a ≤ G * p.val := Nat.mul_le_mul_left G hpI.1
        have h2 : G * a < (q.val + 1) * k := lt_of_le_of_lt h1 hq_b.2
        have h3 : G * a / k < q.val + 1 := (Nat.div_lt_iff_lt_mul hk).mpr h2
        omega
      have hq_le : q.val ≤ q_hi.val := by
        rw [hq_hi_eq]
        have hp_le : p.val ≤ b - 1 := by omega
        have : G * p.val ≤ G * (b - 1) := Nat.mul_le_mul_left G hp_le
        exact (Nat.le_div_iff_mul_le hk).mpr (le_trans hq_b.1 this)
      rw [Finset.mem_union]
      by_cases h1 : q.val = q_lo.val
      · left; rwa [show q = q_lo from Fin.ext h1] at hqp
      · by_cases h2 : q.val = q_hi.val
        · right; rwa [show q = q_hi from Fin.ext h2] at hqp
        · exfalso
          apply hpnot
          simp only [gridInterval, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨q, ⟨by omega, by omega⟩, hqp⟩
  · -- `a = b`, so `I = ∅`
    refine ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, hG⟩, ⟨0, hG⟩, ?_, ?_⟩
    · intro p hp
      simp only [gridInterval, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨q, ⟨_, hlt⟩, _⟩; omega
    · intro p hp
      rw [Finset.mem_sdiff] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      omega

/-- Every `π`-arc in `Fin k` (where `π = foataInv w`) is sandwiched from below by
`(gridTwoInt k G p).image w` with remainder covered by `≤ 4` mapped grid blocks. -/
lemma foata_arc_grid_sandwich {k G : ℕ} (hk : 0 < k) (hG : 0 < G)
    (w : Equiv.Perm (Fin k)) (x : Fin k) (m : ℕ) (hm : m ≤ lenK k (foataInv w) x) :
    let S : Finset (Fin k) := (Finset.range m).image (fun r => ((foataInv w) ^ r) x)
    ∃ (p : Fin (G + 1) × Fin (G + 1) × Fin (G + 1) × Fin (G + 1)) (qs : Fin 4 → Fin G),
      (gridTwoInt k G p).image w ⊆ S ∧
      S \ (gridTwoInt k G p).image w ⊆ Finset.univ.biUnion (fun t : Fin 4 => (gridBlock k G (qs t)).image w) := by
  intro S
  have hm_blk : m ≤ blockEnd w (w.symm x) - (blockStart w (w.symm x)).val := by
    rwa [← foata_lenK_eq w x]
  obtain ⟨a₁, b₁, a₂, b₂, hab₁, hb₁, hab₂, hb₂, hsum⟩ := foata_arc_sum_eq_two_intervals w x m hm_blk
  let I₁ : Finset (Fin k) := Finset.univ.filter (fun p : Fin k => a₁ ≤ p.val ∧ p.val < b₁)
  let I₂ : Finset (Fin k) := Finset.univ.filter (fun p : Fin k => a₂ ≤ p.val ∧ p.val < b₂)
  -- First show `S = (I₁ ∪ I₂).image w` by testing with indicator functions `f = fun y => if y = z then 1 else 0`!
  have hS_eq : S = (I₁ ∪ I₂).image w := by
    have hinj_r : Set.InjOn (fun r => ((foataInv w) ^ r) x) (Finset.range m) :=
      injOn_pow_range_of_le_lenK (foataInv w) x m hm
    ext z
    have htest := hsum (fun y => if y = z then (1 : ℝ) else 0)
    have hlhs : (∑ r ∈ Finset.range m, if ((foataInv w) ^ r) x = z then (1 : ℝ) else 0) =
        if z ∈ S then 1 else 0 := by
      rw [← Finset.sum_image (f := fun y => if y = z then (1 : ℝ) else 0)
        (fun a ha b hb h => hinj_r ha hb h)]
      simp only [S, Finset.sum_ite_eq']
    have hrhs1 : intervalSum w (fun y => if y = z then (1 : ℝ) else 0) a₁ b₁ =
        if z ∈ I₁.image w then 1 else 0 := by
      unfold intervalSum
      have : (∑ i : Fin k, if a₁ ≤ i.val ∧ i.val < b₁ then (if w i = z then (1 : ℝ) else 0) else 0) =
          ∑ i ∈ I₁, if w i = z then (1 : ℝ) else 0 := by
        rw [Finset.sum_filter]
      rw [this, ← Finset.sum_image (f := fun y => if y = z then (1 : ℝ) else 0)
        (fun a _ b _ h => w.injective h)]
      simp
    have hrhs2 : intervalSum w (fun y => if y = z then (1 : ℝ) else 0) a₂ b₂ =
        if z ∈ I₂.image w then 1 else 0 := by
      unfold intervalSum
      have : (∑ i : Fin k, if a₂ ≤ i.val ∧ i.val < b₂ then (if w i = z then (1 : ℝ) else 0) else 0) =
          ∑ i ∈ I₂, if w i = z then (1 : ℝ) else 0 := by
        rw [Finset.sum_filter]
      rw [this, ← Finset.sum_image (f := fun y => if y = z then (1 : ℝ) else 0)
        (fun a _ b _ h => w.injective h)]
      simp
    rw [hlhs, hrhs1, hrhs2] at htest
    rw [Finset.image_union, Finset.mem_union]
    by_cases hzS : z ∈ S <;> by_cases hz1 : z ∈ I₁.image w <;> by_cases hz2 : z ∈ I₂.image w <;>
      (simp [hzS, hz1, hz2] at htest ⊢; try norm_num at htest)
  obtain ⟨c₁, d₁, q₁, q₂, hsub₁, hrem₁⟩ := interval_grid_sandwich hk hG a₁ b₁ hab₁ hb₁
  obtain ⟨c₂, d₂, q₃, q₄, hsub₂, hrem₂⟩ := interval_grid_sandwich hk hG a₂ b₂ hab₂ hb₂
  refine ⟨(c₁, d₁, c₂, d₂), ![q₁, q₂, q₃, q₄], ?_, ?_⟩
  · rw [hS_eq]
    exact Finset.image_subset_image (Finset.union_subset_union hsub₁ hsub₂)
  · rw [hS_eq]
    intro y hy
    rw [Finset.mem_sdiff] at hy
    rcases hy with ⟨hyU, hyNot⟩
    rcases Finset.mem_image.mp hyU with ⟨i, hi, rfl⟩
    have hi_not : i ∉ gridTwoInt k G (c₁, d₁, c₂, d₂) := fun h =>
      hyNot (Finset.mem_image_of_mem w h)
    simp only [gridTwoInt, Finset.mem_union, not_or] at hi_not
    rw [Finset.mem_biUnion]
    rcases Finset.mem_union.mp hi with hi1 | hi2
    · have hm1 := hrem₁ (Finset.mem_sdiff.mpr ⟨hi1, hi_not.1⟩)
      rcases Finset.mem_union.mp hm1 with hq | hq
      · exact ⟨0, Finset.mem_univ _, Finset.mem_image_of_mem w hq⟩
      · exact ⟨1, Finset.mem_univ _, Finset.mem_image_of_mem w hq⟩
    · have hm2 := hrem₂ (Finset.mem_sdiff.mpr ⟨hi2, hi_not.2⟩)
      rcases Finset.mem_union.mp hm2 with hq | hq
      · exact ⟨2, Finset.mem_univ _, Finset.mem_image_of_mem w hq⟩
      · exact ⟨3, Finset.mem_univ _, Finset.mem_image_of_mem w hq⟩

/-- Number of non-injective maps `f : Fin m → Fin k` with `∀ b, f b ∈ Q b` is bounded by
`m^2 * k^(m - 1)`. -/
lemma card_noninj_in_box_le (k m : ℕ) (Q : Fin m → Finset (Fin k)) :
    (((Finset.univ : Finset (Fin m → Fin k)).filter
      (fun f => ¬ Function.Injective f ∧ ∀ b, f b ∈ Q b)).card : ℝ) ≤
      (m : ℝ) ^ 2 * (k : ℝ) ^ (m - 1) := by
  by_cases hm : m ≤ 1
  · have hemp : (Finset.univ : Finset (Fin m → Fin k)).filter
        (fun f => ¬ Function.Injective f ∧ ∀ b, f b ∈ Q b) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro f _ ⟨hni, _⟩
      apply hni
      intro a b _
      exact Fin.ext (by omega)
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity
  · push Not at hm
    have hm1 : 1 ≤ m := by omega
    have hnat : ((Finset.univ : Finset (Fin m → Fin k)).filter
        (fun f => ¬ Function.Injective f ∧ ∀ b, f b ∈ Q b)).card ≤ m ^ 2 * k ^ (m - 1) := by
      have hsub : (Finset.univ : Finset (Fin m → Fin k)).filter
          (fun f => ¬ Function.Injective f ∧ ∀ b, f b ∈ Q b) ⊆
          (Finset.univ : Finset (Fin m × Fin m)).biUnion (fun ab =>
            if ab.1 = ab.2 then ∅ else
              (Finset.univ : Finset (Fin m → Fin k)).filter (fun f => f ab.1 = f ab.2)) := by
        intro f hf
        have hni := (Finset.mem_filter.mp hf).2.1
        unfold Function.Injective at hni
        push Not at hni
        rcases hni with ⟨a, b, hab, hne⟩
        exact Finset.mem_biUnion.mpr ⟨(a, b), Finset.mem_univ _, by
          rw [ite_eq_right hne]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
      refine (Finset.card_le_card hsub).trans ?_
      refine (Finset.card_biUnion_le).trans ?_
      have heach : ∀ ab : Fin m × Fin m,
          (if ab.1 = ab.2 then (∅ : Finset (Fin m → Fin k)) else
            Finset.univ.filter (fun f : Fin m → Fin k => f ab.1 = f ab.2)).card ≤ k ^ (m - 1) := by
        intro ⟨a, b⟩
        split_ifs with hab
        · simp
        · let g : (Fin m → Fin k) → ({i : Fin m // i ≠ b} → Fin k) := fun f i => f i.val
          have hinj : Set.InjOn g (Finset.univ.filter (fun f : Fin m → Fin k => f a = f b)) := by
            intro f₁ hf₁ f₂ hf₂ heq
            have h1 := (Finset.mem_filter.mp hf₁).2
            have h2 := (Finset.mem_filter.mp hf₂).2
            funext i
            by_cases hib : i = b
            · subst hib
              rw [← h1, ← h2]
              exact congrFun heq ⟨a, hab⟩
            · exact congrFun heq ⟨i, hib⟩
          calc (Finset.univ.filter (fun f : Fin m → Fin k => f a = f b)).card
              = ((Finset.univ.filter (fun f : Fin m → Fin k => f a = f b)).image g).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.univ : Finset ({i : Fin m // i ≠ b} → Fin k)).card := Finset.card_le_univ _
            _ = k ^ (Fintype.card {i : Fin m // i ≠ b}) := by
                rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
            _ = k ^ (m - 1) := by
                congr 1
                rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
      calc ∑ ab : Fin m × Fin m,
              (if ab.1 = ab.2 then (∅ : Finset (Fin m → Fin k)) else
                Finset.univ.filter (fun f : Fin m → Fin k => f ab.1 = f ab.2)).card
          ≤ ∑ _ab : Fin m × Fin m, k ^ (m - 1) := Finset.sum_le_sum fun ab _ => heach ab
        _ = m ^ 2 * k ^ (m - 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              smul_eq_mul, sq]
    exact_mod_cast hnat

/-- Falling factorial ratio bound: `1 - m^2 / k ≤ descFactorial k m / k^m ≤ 1` for `2 * m ≤ k`. -/
lemma descFactorial_div_pow_bounds {k m : ℕ} (hk : 0 < k) (hmk : m ≤ k) :
    1 - (m : ℝ) ^ 2 / (k : ℝ) ≤ (k.descFactorial m : ℝ) / (k : ℝ) ^ m ∧
      (k.descFactorial m : ℝ) / (k : ℝ) ^ m ≤ 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  constructor
  · have hmul : ∀ t : ℕ, t ≤ k → (1 - (t : ℝ) ^ 2 / (k : ℝ)) * (k : ℝ) ^ t ≤ (k.descFactorial t : ℝ) := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
        have iht := ih (by omega)
        have hstep : (1 - ((t + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ)) * (k : ℝ) ≤
            (1 - (t : ℝ) ^ 2 / (k : ℝ)) * ((k - t : ℕ) : ℝ) := by
          have hkt : ((k - t : ℕ) : ℝ) = (k : ℝ) - (t : ℝ) := by
            rw [Nat.cast_sub (by omega)]
          rw [hkt, Nat.cast_add, Nat.cast_one]
          have ht_le_k : (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show t ≤ k by omega)
          have h1 : (1 - ((t : ℝ) + 1) ^ 2 / (k : ℝ)) * (k : ℝ) = (k : ℝ) - ((t : ℝ) + 1) ^ 2 := by
            field_simp [hk_pos.ne']
          have h2 : (1 - (t : ℝ) ^ 2 / (k : ℝ)) * ((k : ℝ) - (t : ℝ)) =
              (k : ℝ) - (t : ℝ) - (t : ℝ) ^ 2 + (t : ℝ) ^ 3 / (k : ℝ) := by
            field_simp [hk_pos.ne']; ring
          rw [h1, h2]
          have h3 : 0 ≤ (t : ℝ) ^ 3 / (k : ℝ) := by positivity
          nlinarith
        have hkt_nn : (0 : ℝ) ≤ ((k - t : ℕ) : ℝ) := Nat.cast_nonneg _
        have hkt_mul := mul_le_mul_of_nonneg_left iht hkt_nn
        have hkp_nn : (0 : ℝ) ≤ (k : ℝ) ^ t := by positivity
        calc (1 - ((t + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ)) * ((k : ℝ) ^ t * (k : ℝ))
            = (k : ℝ) ^ t * ((1 - ((t + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ)) * (k : ℝ)) := by ring
          _ ≤ (k : ℝ) ^ t * ((1 - (t : ℝ) ^ 2 / (k : ℝ)) * ((k - t : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hstep hkp_nn
          _ = ((k - t : ℕ) : ℝ) * ((1 - (t : ℝ) ^ 2 / (k : ℝ)) * (k : ℝ) ^ t) := by ring
          _ ≤ ((k - t : ℕ) : ℝ) * (k.descFactorial t : ℝ) := hkt_mul
    rw [le_div_iff₀ (pow_pos hk_pos m)]
    exact hmul m hmk
  · rw [div_le_one (pow_pos hk_pos m)]
    exact_mod_cast Nat.descFactorial_le_pow k m

private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

/-- Probability that a uniform random injection `Fin m ↪ Fin k` lands in `∏ b, Q b`,
compared to `∏ b, |Q b| / k`. -/
lemma inj_box_prob_close {k m : ℕ} (hk : 2 * m ^ 2 ≤ k) (hk0 : 0 < k) (Q : Fin m → Finset (Fin k)) :
    let pQ : ℝ := ((k.descFactorial m : ℝ))⁻¹ *
      (((Finset.univ : Finset (Fin m → Fin k)).filter
        (fun f => Function.Injective f ∧ ∀ b, f b ∈ Q b)).card : ℝ)
    let prodQ : ℝ := ∏ b : Fin m, ((Q b).card : ℝ) / (k : ℝ)
    |pQ - prodQ| ≤ 4 * (m : ℝ) ^ 2 / (k : ℝ) := by
  intro pQ prodQ
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hmk : m ≤ k := by nlinarith
  have hdf_pos : 0 < (k.descFactorial m : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hmk
  have hbox_card : (((Finset.univ : Finset (Fin m → Fin k)).filter (fun f => ∀ b, f b ∈ Q b)).card : ℝ) =
      ∏ b : Fin m, ((Q b).card : ℝ) := by
    have heq : (Finset.univ : Finset (Fin m → Fin k)).filter (fun f => ∀ b, f b ∈ Q b) =
        Fintype.piFinset Q := by
      ext f; simp
    rw [heq, Fintype.card_piFinset, Nat.cast_prod]
  have hsplit : (((Finset.univ : Finset (Fin m → Fin k)).filter (fun f => ∀ b, f b ∈ Q b)).card : ℝ) =
      (((Finset.univ : Finset (Fin m → Fin k)).filter
        (fun f => Function.Injective f ∧ ∀ b, f b ∈ Q b)).card : ℝ) +
      (((Finset.univ : Finset (Fin m → Fin k)).filter
        (fun f => ¬ Function.Injective f ∧ ∀ b, f b ∈ Q b)).card : ℝ) := by
    rw [← Nat.cast_add]
    congr 1
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext f; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    · rw [Finset.disjoint_left]; intro f h1 h2
      exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  set N_all := (((Finset.univ : Finset (Fin m → Fin k)).filter (fun f => ∀ b, f b ∈ Q b)).card : ℝ)
  set N_inj := (((Finset.univ : Finset (Fin m → Fin k)).filter
    (fun f => Function.Injective f ∧ ∀ b, f b ∈ Q b)).card : ℝ)
  set N_non := (((Finset.univ : Finset (Fin m → Fin k)).filter
    (fun f => ¬ Function.Injective f ∧ ∀ b, f b ∈ Q b)).card : ℝ)
  have hprod_eq : prodQ = N_all / (k : ℝ) ^ m := by
    rw [hbox_card]
    dsimp only [prodQ]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hN_all_le : N_all ≤ (k : ℝ) ^ m := by
    rw [hbox_card]
    calc ∏ b : Fin m, ((Q b).card : ℝ)
        ≤ ∏ _b : Fin m, (k : ℝ) := prod_le_prod_real Finset.univ _ _ (fun _ _ => Nat.cast_nonneg _)
            (fun b _ => by exact_mod_cast (Q b).card_le_univ.trans_eq (by simp))
      _ = (k : ℝ) ^ m := by simp
  have hN_non_le : N_non ≤ (m : ℝ) ^ 2 * (k : ℝ) ^ (m - 1) := card_noninj_in_box_le k m Q
  have hdf_lo := (descFactorial_div_pow_bounds hk0 hmk).1
  have hdf_hi := (descFactorial_div_pow_bounds hk0 hmk).2
  have hhalf : (1 / 2 : ℝ) ≤ (k.descFactorial m : ℝ) / (k : ℝ) ^ m := by
    have h2 : (m : ℝ) ^ 2 / (k : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 2)]
      have : (2 * m ^ 2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    linarith
  have hN_inj_le : N_inj ≤ N_all := by
    have : 0 ≤ N_non := Nat.cast_nonneg _
    linarith
  have hpQ_eq : pQ = N_inj / (k.descFactorial m : ℝ) := by
    dsimp only [pQ, N_inj]; rw [div_eq_inv_mul]
  have hdiff : pQ - prodQ =
      (-N_non) / (k.descFactorial m : ℝ) +
      (N_all / (k : ℝ) ^ m) * ((k : ℝ) ^ m / (k.descFactorial m : ℝ) - 1) := by
    rw [hpQ_eq, hprod_eq]
    have h1 : N_inj = N_all - N_non := by linarith
    rw [h1]
    field_simp [hdf_pos.ne', (pow_pos hk_pos m).ne']
    ring
  rw [hdiff]
  have hterm1 : |(-N_non) / (k.descFactorial m : ℝ)| ≤ 2 * (m : ℝ) ^ 2 / (k : ℝ) := by
    rw [abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hdf_pos]
    by_cases hm0 : m = 0
    · subst hm0
      have : N_non = 0 := by
        dsimp only [N_non]
        have hemp : (Finset.univ : Finset (Fin 0 → Fin k)).filter
            (fun f => ¬ Function.Injective f ∧ ∀ b, f b ∈ Q b) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro f _ ⟨hni, _⟩; exact hni (fun a => Fin.elim0 a)
        rw [hemp]; simp
      rw [this]; simp
    · have hkp : (k : ℝ) ^ m = (k : ℝ) ^ (m - 1) * (k : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have hdesc_ge : (1 / 2 : ℝ) * (k : ℝ) ^ m ≤ (k.descFactorial m : ℝ) := by
        rwa [le_div_iff₀ (pow_pos hk_pos m)] at hhalf
      rw [div_le_div_iff₀ hdf_pos hk_pos]
      calc N_non * (k : ℝ)
          ≤ ((m : ℝ) ^ 2 * (k : ℝ) ^ (m - 1)) * (k : ℝ) :=
            mul_le_mul_of_nonneg_right hN_non_le hk_pos.le
        _ = (m : ℝ) ^ 2 * (k : ℝ) ^ m := by rw [mul_assoc, ← hkp]
        _ = (2 * (m : ℝ) ^ 2) * ((1 / 2 : ℝ) * (k : ℝ) ^ m) := by ring
        _ ≤ (2 * (m : ℝ) ^ 2) * (k.descFactorial m : ℝ) :=
            mul_le_mul_of_nonneg_left hdesc_ge (by positivity)
  have hterm2 : |(N_all / (k : ℝ) ^ m) * ((k : ℝ) ^ m / (k.descFactorial m : ℝ) - 1)| ≤
      2 * (m : ℝ) ^ 2 / (k : ℝ) := by
    have h1 : 0 ≤ N_all / (k : ℝ) ^ m := by positivity
    have h2 : N_all / (k : ℝ) ^ m ≤ 1 := (div_le_one (pow_pos hk_pos m)).mpr hN_all_le
    have h3 : 0 ≤ (k : ℝ) ^ m / (k.descFactorial m : ℝ) - 1 := by
      have : (k.descFactorial m : ℝ) ≤ (k : ℝ) ^ m := by
        rwa [div_le_one (pow_pos hk_pos m)] at hdf_hi
      rw [sub_nonneg, le_div_iff₀ hdf_pos, one_mul]; exact this
    rw [abs_mul, abs_of_nonneg h1, abs_of_nonneg h3]
    refine (mul_le_of_le_one_left h3 h2).trans ?_
    have hdesc_ge : (1 / 2 : ℝ) * (k : ℝ) ^ m ≤ (k.descFactorial m : ℝ) := by
      rwa [le_div_iff₀ (pow_pos hk_pos m)] at hhalf
    have hgap : (k : ℝ) ^ m - (k.descFactorial m : ℝ) ≤ (m : ℝ) ^ 2 / (k : ℝ) * (k : ℝ) ^ m := by
      have := (le_div_iff₀ (pow_pos hk_pos m)).mp hdf_lo
      linarith
    have heq2 : (k : ℝ) ^ m / (k.descFactorial m : ℝ) - 1 =
        ((k : ℝ) ^ m - (k.descFactorial m : ℝ)) / (k.descFactorial m : ℝ) := by
      field_simp [hdf_pos.ne']
    rw [heq2, div_le_iff₀ hdf_pos]
    calc (k : ℝ) ^ m - (k.descFactorial m : ℝ)
        ≤ (m : ℝ) ^ 2 / (k : ℝ) * (k : ℝ) ^ m := hgap
      _ = (2 * (m : ℝ) ^ 2 / (k : ℝ)) * ((1 / 2 : ℝ) * (k : ℝ) ^ m) := by ring
      _ ≤ (2 * (m : ℝ) ^ 2 / (k : ℝ)) * (k.descFactorial m : ℝ) :=
          mul_le_mul_of_nonneg_left hdesc_ge (by positivity)
  calc |(-N_non) / (k.descFactorial m : ℝ) +
          (N_all / (k : ℝ) ^ m) * ((k : ℝ) ^ m / (k.descFactorial m : ℝ) - 1)|
      ≤ |(-N_non) / (k.descFactorial m : ℝ)| +
        |(N_all / (k : ℝ) ^ m) * ((k : ℝ) ^ m / (k.descFactorial m : ℝ) - 1)| := abs_add_le _ _
    _ ≤ 2 * (m : ℝ) ^ 2 / (k : ℝ) + 2 * (m : ℝ) ^ 2 / (k : ℝ) := add_le_add hterm1 hterm2
    _ = 4 * (m : ℝ) ^ 2 / (k : ℝ) := by ring

/-- Core fixed-box variance bound for a nonnegative hollow `m`-tensor under `unifK k`.
For `M : (Fin m → Fin k) → ℝ` with `M ≥ 0` and `M s = 0` when `¬ Function.Injective s`,
letting `S(w) := ∑ s, if ∀ b, w (s b) ∈ Q b then M s else 0` and `M_tot := ∑ s, M s`,
`unifK k (fun w => (S w - M_tot * ∏ b, (Q b).card / k)^2)` is bounded by
`C(m) * (M_tot^2 / k + ∑ b, ∑ x, (∑ s with s b = x, M s)^2)`! -/
theorem unifK_tensor_box_sq_le {k m : ℕ} (hk0 : 0 < k) (hk : 8 * m ^ 2 ≤ k)
    (Q : Fin m → Finset (Fin k))
    (M : (Fin m → Fin k) → ℝ)
    (hM_nn : ∀ s, 0 ≤ M s)
    (hM_hol : ∀ s, ¬ Function.Injective s → M s = 0) :
    let M_tot : ℝ := ∑ s : Fin m → Fin k, M s
    let prodQ : ℝ := ∏ b : Fin m, ((Q b).card : ℝ) / (k : ℝ)
    let marg : Fin m → Fin k → ℝ := fun b x =>
      ∑ s : Fin m → Fin k, if s b = x then M s else 0
    unifK k (fun w =>
      ((∑ s : Fin m → Fin k, if ∀ b, w (s b) ∈ Q b then M s else 0) - M_tot * prodQ) ^ 2) ≤
      (48 * (m : ℝ) ^ 2 + 16 * (m : ℝ) ^ 4) / (k : ℝ) * M_tot ^ 2 +
      2 * (m : ℝ) ^ 3 * ∑ b : Fin m, ∑ x : Fin k, (marg b x) ^ 2 := by
  intro M_tot prodQ marg
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have h2m : 2 * (2 * m) ^ 2 ≤ k := by nlinarith
  have hm2 : 2 * m ^ 2 ≤ k := by nlinarith
  let pQ : ℝ := ((k.descFactorial m : ℝ))⁻¹ *
    (((Finset.univ : Finset (Fin m → Fin k)).filter
      (fun f => Function.Injective f ∧ ∀ b, f b ∈ Q b)).card : ℝ)
  let Q2 : Fin (2 * m) → Finset (Fin k) := fun idx =>
    if h : idx.val < m then Q ⟨idx.val, h⟩ else Q ⟨idx.val - m, by omega⟩
  let pQ2 : ℝ := ((k.descFactorial (2 * m) : ℝ))⁻¹ *
    (((Finset.univ : Finset (Fin (2 * m) → Fin k)).filter
      (fun f => Function.Injective f ∧ ∀ b, f b ∈ Q2 b)).card : ℝ)
  have hprodQ2 : (∏ b : Fin (2 * m), ((Q2 b).card : ℝ) / (k : ℝ)) = prodQ ^ 2 := by
    have hsplit : (∏ b : Fin (2 * m), ((Q2 b).card : ℝ) / (k : ℝ)) =
        (∏ b : Fin m, ((Q2 ⟨b.val, by omega⟩).card : ℝ) / (k : ℝ)) *
        (∏ b : Fin m, ((Q2 ⟨m + b.val, by omega⟩).card : ℝ) / (k : ℝ)) := by
      let he : Fin (m + m) ≃ Fin (2 * m) := finCongr (by ring)
      rw [← Fintype.prod_equiv he (fun i => ((Q2 (he i)).card : ℝ) / (k : ℝ))
        (fun b => ((Q2 b).card : ℝ) / (k : ℝ)) (fun _ => rfl)]
      rw [Fin.prod_univ_add]
      refine congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun b _ => by congr 2)
        (Finset.prod_congr rfl fun b _ => by congr 2)
    rw [hsplit, sq]
    congr 1
    · refine Finset.prod_congr rfl fun b _ => ?_
      simp [Q2, b.isLt]
    · refine Finset.prod_congr rfl fun b _ => ?_
      have hnot : ¬ (m + b.val < m) := by omega
      simp [Q2, hnot]
  have hpQ_close : |pQ - prodQ| ≤ 4 * (m : ℝ) ^ 2 / (k : ℝ) := inj_box_prob_close hm2 hk0 Q
  have hpQ2_close : |pQ2 - prodQ ^ 2| ≤ 16 * (m : ℝ) ^ 2 / (k : ℝ) := by
    have h := inj_box_prob_close h2m hk0 Q2
    rw [hprodQ2] at h
    convert h using 2
    push_cast; ring
  have hpQ_le1 : pQ ≤ 1 := by
    have h1 : (((Finset.univ : Finset (Fin m → Fin k)).filter
        (fun f => Function.Injective f ∧ ∀ b, f b ∈ Q b)).card : ℝ) ≤ (k.descFactorial m : ℝ) := by
      have hsub : (Finset.univ : Finset (Fin m → Fin k)).filter
          (fun f => Function.Injective f ∧ ∀ b, f b ∈ Q b) ⊆
          (Finset.univ : Finset (Fin m → Fin k)).filter Function.Injective := fun f hf => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
        exact hf.1
      have hcard_inj : ((Finset.univ : Finset (Fin m → Fin k)).filter Function.Injective).card =
          k.descFactorial m := by
        rw [← Fintype.card_subtype]
        have heq : Fintype.card {f : Fin m → Fin k // Function.Injective f} = Fintype.card (Fin m ↪ Fin k) :=
          Fintype.card_congr
            { toFun := fun f => ⟨f.1, f.2⟩
              invFun := fun e => ⟨e.toFun, e.injective⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [heq, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
      exact_mod_cast (Finset.card_le_card hsub).trans_eq hcard_inj
    have hdf_pos : 0 < (k.descFactorial m : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr (by nlinarith)
    dsimp only [pQ]
    rw [inv_mul_le_iff₀ hdf_pos, mul_one]
    exact h1
  have hprodQ_nn : 0 ≤ prodQ := Finset.prod_nonneg fun _ _ => by positivity
  have hprodQ_le1 : prodQ ≤ 1 := by
    have h1 := prod_le_prod_real (Finset.univ : Finset (Fin m))
      (fun b => ((Q b).card : ℝ) / (k : ℝ)) (fun _ => (1 : ℝ))
      (fun _ _ => by positivity)
      (fun b _ => by
        rw [div_le_one hk_pos]
        exact_mod_cast (Q b).card_le_univ.trans_eq (by simp))
    dsimp only [prodQ]
    simpa only [Finset.prod_const_one] using h1
  have hM_tot_nn : 0 ≤ M_tot := Finset.sum_nonneg fun _ _ => hM_nn _
  have hsplit_sq : ∀ w : Equiv.Perm (Fin k),
      ((∑ s : Fin m → Fin k, if ∀ b, w (s b) ∈ Q b then M s else 0) - M_tot * prodQ) ^ 2 ≤
        2 * ((∑ s : Fin m → Fin k, if ∀ b, w (s b) ∈ Q b then M s else 0) - M_tot * pQ) ^ 2 +
        2 * (M_tot * (pQ - prodQ)) ^ 2 := by
    intro w
    set A := (∑ s : Fin m → Fin k, if ∀ b, w (s b) ∈ Q b then M s else 0) - M_tot * pQ
    set B := M_tot * (pQ - prodQ)
    have hAB : (∑ s : Fin m → Fin k, if ∀ b, w (s b) ∈ Q b then M s else 0) - M_tot * prodQ = A + B := by
      dsimp only [A, B]; ring
    rw [hAB]
    nlinarith [sq_nonneg (A - B)]
  have hunif_const : ∀ c : ℝ, unifK k (fun _ => c) = c := by
    intro c
    unfold unifK
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    have hfact : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hfact]
  have hunif_add : ∀ f g : Equiv.Perm (Fin k) → ℝ,
      unifK k (fun w => f w + g w) = unifK k f + unifK k g := by
    intro f g; unfold unifK; rw [Finset.sum_add_distrib, mul_add]
  have hunif_sub : ∀ f g : Equiv.Perm (Fin k) → ℝ,
      unifK k (fun w => f w - g w) = unifK k f - unifK k g := by
    intro f g; unfold unifK; rw [Finset.sum_sub_distrib, mul_sub]
  have hunif_mul : ∀ (c : ℝ) (f : Equiv.Perm (Fin k) → ℝ),
      unifK k (fun w => c * f w) = c * unifK k f := by
    intro c f; unfold unifK; rw [← Finset.mul_sum]; ring
  have hunif_mono : ∀ f g : Equiv.Perm (Fin k) → ℝ, (∀ w, f w ≤ g w) → unifK k f ≤ unifK k g := by
    intro f g hfg; unfold unifK
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hfg w) (by positivity)
  have hunif_sum : ∀ {ι : Type} (I : Finset ι) (f : ι → Equiv.Perm (Fin k) → ℝ),
      unifK k (fun w => ∑ i ∈ I, f i w) = ∑ i ∈ I, unifK k (f i) := by
    intro ι I f; unfold unifK; rw [Finset.sum_comm, Finset.mul_sum]
  have hmean : unifK k (fun w => ∑ s : Fin m → Fin k, if ∀ b, w (s b) ∈ Q b then M s else 0) =
      M_tot * pQ := by
    rw [hunif_sum]
    have heach : ∀ s : Fin m → Fin k,
        unifK k (fun w => if ∀ b, w (s b) ∈ Q b then M s else 0) = M s * pQ := by
      intro s
      by_cases hs : Function.Injective s
      · have h1 := unifK_inj_tuple s hs (fun q => if ∀ b, q b ∈ Q b then M s else 0)
        simp only at h1
        rw [h1]
        have h2 : (∑ q ∈ (Finset.univ : Finset (Fin m → Fin k)).filter Function.Injective,
            if ∀ b, q b ∈ Q b then M s else 0) =
            (((Finset.univ : Finset (Fin m → Fin k)).filter
              (fun f => Function.Injective f ∧ ∀ b, f b ∈ Q b)).card : ℝ) * M s := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]
        rw [h2]; dsimp only [pQ]; ring
      · rw [hM_hol s hs]
        simp [unifK]
    simp_rw [heach, ← Finset.sum_mul]
    rfl
  have hvar_eq : unifK k (fun w =>
      ((∑ s : Fin m → Fin k, if ∀ b, w (s b) ∈ Q b then M s else 0) - M_tot * pQ) ^ 2) =
      ∑ s₁ : Fin m → Fin k, ∑ s₂ : Fin m → Fin k, M s₁ * M s₂ *
        (unifK k (fun w => if (∀ b, w (s₁ b) ∈ Q b) ∧ (∀ b, w (s₂ b) ∈ Q b) then (1 : ℝ) else 0) -
          pQ ^ 2) := by
    have h1 : unifK k (fun w =>
        ((∑ s : Fin m → Fin k, if ∀ b, w (s b) ∈ Q b then M s else 0) - M_tot * pQ) ^ 2) =
        unifK k (fun w => (∑ s : Fin m → Fin k, if ∀ b, w (s b) ∈ Q b then M s else 0) ^ 2) -
        (M_tot * pQ) ^ 2 := by
      have hexp : ∀ w : Equiv.Perm (Fin k),
          ((∑ s : Fin m → Fin k, if ∀ b, w (s b) ∈ Q b then M s else 0) - M_tot * pQ) ^ 2 =
          (∑ s : Fin m → Fin k, if ∀ b, w (s b) ∈ Q b then M s else 0) ^ 2 -
          2 * (M_tot * pQ) * (∑ s : Fin m → Fin k, if ∀ b, w (s b) ∈ Q b then M s else 0) +
          (M_tot * pQ) ^ 2 := fun w => by ring
      simp_rw [hexp]
      rw [hunif_add, hunif_sub, hunif_mul, hmean, hunif_const]
      ring
    rw [h1]
    have hsq : ∀ w : Equiv.Perm (Fin k),
        (∑ s : Fin m → Fin k, if ∀ b, w (s b) ∈ Q b then M s else 0) ^ 2 =
        ∑ s₁ : Fin m → Fin k, ∑ s₂ : Fin m → Fin k, M s₁ * M s₂ *
          (if (∀ b, w (s₁ b) ∈ Q b) ∧ (∀ b, w (s₂ b) ∈ Q b) then (1 : ℝ) else 0) := by
      intro w
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₂ _ => ?_
      by_cases h1 : ∀ b, w (s₁ b) ∈ Q b <;> by_cases h2 : ∀ b, w (s₂ b) ∈ Q b <;> simp [h1, h2]
    simp_rw [hsq]
    rw [hunif_sum Finset.univ]
    simp_rw [hunif_sum Finset.univ, hunif_mul]
    have hsub_term : (M_tot * pQ) ^ 2 = ∑ s₁ : Fin m → Fin k, ∑ s₂ : Fin m → Fin k, M s₁ * M s₂ * pQ ^ 2 := by
      dsimp only [M_tot]
      rw [mul_pow, sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [hsub_term, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s₂ _ => ?_
    ring
  have hpair_le : ∀ s₁ s₂ : Fin m → Fin k,
      M s₁ * M s₂ *
        (unifK k (fun w => if (∀ b, w (s₁ b) ∈ Q b) ∧ (∀ b, w (s₂ b) ∈ Q b) then (1 : ℝ) else 0) -
          pQ ^ 2) ≤
      M s₁ * M s₂ * (24 * (m : ℝ) ^ 2 / (k : ℝ)) +
      (if ∃ a b : Fin m, s₁ a = s₂ b then M s₁ * M s₂ else 0) := by
    intro s₁ s₂
    by_cases hs1 : Function.Injective s₁
    · by_cases hs2 : Function.Injective s₂
      · by_cases hov : ∃ a b : Fin m, s₁ a = s₂ b
        · rw [ite_eq_left hov]
          have hprob_le1 : unifK k (fun w => if (∀ b, w (s₁ b) ∈ Q b) ∧ (∀ b, w (s₂ b) ∈ Q b) then (1 : ℝ) else 0) ≤ 1 := by
            calc _ ≤ unifK k (fun _ => (1 : ℝ)) := hunif_mono _ _ (fun w => by split_ifs <;> norm_num)
              _ = 1 := hunif_const 1
          have h1 : unifK k (fun w => if (∀ b, w (s₁ b) ∈ Q b) ∧ (∀ b, w (s₂ b) ∈ Q b) then (1 : ℝ) else 0) - pQ ^ 2 ≤ 1 := by
            nlinarith [sq_nonneg pQ]
          have hMnn : 0 ≤ M s₁ * M s₂ := mul_nonneg (hM_nn s₁) (hM_nn s₂)
          have hpos2 : 0 ≤ M s₁ * M s₂ * (24 * (m : ℝ) ^ 2 / (k : ℝ)) := by positivity
          nlinarith
        · rw [ite_eq_right hov, add_zero]
          let s12 : Fin (2 * m) → Fin k := fun idx =>
            if h : idx.val < m then s₁ ⟨idx.val, h⟩ else s₂ ⟨idx.val - m, by omega⟩
          have hs12_inj : Function.Injective s12 := by
            intro i₁ i₂ heq
            dsimp only [s12] at heq
            split_ifs at heq with h1 h2 h2
            · have hv := congrArg Fin.val (hs1 heq); dsimp only at hv; exact Fin.ext hv
            · exfalso; exact hov ⟨⟨i₁.val, h1⟩, ⟨i₂.val - m, by omega⟩, heq⟩
            · exfalso; exact hov ⟨⟨i₂.val, h2⟩, ⟨i₁.val - m, by omega⟩, heq.symm⟩
            · have hv := congrArg Fin.val (hs2 heq); dsimp only at hv; exact Fin.ext (by omega)
          have hprob_eq : unifK k (fun w => if (∀ b, w (s₁ b) ∈ Q b) ∧ (∀ b, w (s₂ b) ∈ Q b) then (1 : ℝ) else 0) = pQ2 := by
            have hiff : ∀ w : Equiv.Perm (Fin k),
                ((∀ b, w (s₁ b) ∈ Q b) ∧ (∀ b, w (s₂ b) ∈ Q b)) ↔ (∀ idx : Fin (2 * m), w (s12 idx) ∈ Q2 idx) := by
              intro w
              constructor
              · intro ⟨h1, h2⟩ idx
                dsimp only [s12, Q2]
                split_ifs with hlt
                · exact h1 ⟨idx.val, hlt⟩
                · exact h2 ⟨idx.val - m, by omega⟩
              · intro hall
                refine ⟨fun b => ?_, fun b => ?_⟩
                · have := hall ⟨b.val, by omega⟩; simp [s12, Q2, b.isLt] at this; exact this
                · have := hall ⟨m + b.val, by omega⟩
                  have hnot : ¬ (m + b.val < m) := by omega
                  simp [s12, Q2, hnot] at this; exact this
            simp_rw [hiff]
            have h1 := unifK_inj_tuple s12 hs12_inj (fun q => if ∀ idx, q idx ∈ Q2 idx then (1 : ℝ) else 0)
            simp only at h1
            rw [h1]
            dsimp only [pQ2]
            congr 1
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_filter]
          rw [hprob_eq]
          have hdiff_le : pQ2 - pQ ^ 2 ≤ 24 * (m : ℝ) ^ 2 / (k : ℝ) := by
            have h1 : |pQ2 - prodQ ^ 2| ≤ 16 * (m : ℝ) ^ 2 / (k : ℝ) := hpQ2_close
            have h2 : |pQ ^ 2 - prodQ ^ 2| ≤ 8 * (m : ℝ) ^ 2 / (k : ℝ) := by
              have hfac : pQ ^ 2 - prodQ ^ 2 = (pQ + prodQ) * (pQ - prodQ) := by ring
              rw [hfac, abs_mul]
              have hsum_le : |pQ + prodQ| ≤ 2 := by
                have hpQ_nn : 0 ≤ pQ := by dsimp only [pQ]; positivity
                rw [abs_of_nonneg (by linarith)]; linarith
              calc |pQ + prodQ| * |pQ - prodQ|
                  ≤ 2 * (4 * (m : ℝ) ^ 2 / (k : ℝ)) :=
                    mul_le_mul hsum_le hpQ_close (abs_nonneg _) (by norm_num)
                _ = 8 * (m : ℝ) ^ 2 / (k : ℝ) := by ring
            have h1r := (abs_le.mp h1).2
            have h2l := (abs_le.mp h2).1
            have hsum_c : 16 * (m : ℝ) ^ 2 / (k : ℝ) + 8 * (m : ℝ) ^ 2 / (k : ℝ) =
                24 * (m : ℝ) ^ 2 / (k : ℝ) := by ring
            linarith
          exact mul_le_mul_of_nonneg_left hdiff_le (mul_nonneg (hM_nn s₁) (hM_nn s₂))
      · rw [hM_hol s₂ hs2]; simp
    · rw [hM_hol s₁ hs1]; simp
  have hov_sum : (∑ s₁ : Fin m → Fin k, ∑ s₂ : Fin m → Fin k,
      if ∃ a b : Fin m, s₁ a = s₂ b then M s₁ * M s₂ else 0) ≤
      (m : ℝ) ^ 3 * ∑ b : Fin m, ∑ x : Fin k, (marg b x) ^ 2 := by
    have hpt : ∀ s₁ s₂ : Fin m → Fin k,
        (if ∃ a b : Fin m, s₁ a = s₂ b then M s₁ * M s₂ else 0) ≤
        ∑ a : Fin m, ∑ b : Fin m, ∑ x : Fin k,
          (if s₁ a = x then M s₁ else 0) * (if s₂ b = x then M s₂ else 0) := by
      intro s₁ s₂
      by_cases h : ∃ a b : Fin m, s₁ a = s₂ b
      · rw [ite_eq_left h]
        rcases h with ⟨a₀, b₀, hab⟩
        have hnn : ∀ a : Fin m, 0 ≤ ∑ b : Fin m, ∑ x : Fin k,
            (if s₁ a = x then M s₁ else 0) * (if s₂ b = x then M s₂ else 0) := fun a =>
          Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun x _ =>
            mul_nonneg (by split_ifs; exact hM_nn _; exact le_rfl)
              (by split_ifs; exact hM_nn _; exact le_rfl)
        refine le_trans ?_ (Finset.single_le_sum (fun a _ => hnn a) (Finset.mem_univ a₀))
        refine le_trans ?_ (Finset.single_le_sum (fun b _ => Finset.sum_nonneg fun x _ =>
            mul_nonneg (by split_ifs; exact hM_nn _; exact le_rfl)
              (by split_ifs; exact hM_nn _; exact le_rfl)) (Finset.mem_univ b₀))
        refine le_trans ?_ (Finset.single_le_sum (fun x _ =>
            mul_nonneg (by split_ifs; exact hM_nn _; exact le_rfl)
              (by split_ifs; exact hM_nn _; exact le_rfl)) (Finset.mem_univ (s₁ a₀)))
        simp [hab]
      · rw [ite_eq_right h]
        exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun x _ =>
          mul_nonneg (by split_ifs; exact hM_nn _; exact le_rfl)
            (by split_ifs; exact hM_nn _; exact le_rfl)
    calc (∑ s₁ : Fin m → Fin k, ∑ s₂ : Fin m → Fin k,
            if ∃ a b : Fin m, s₁ a = s₂ b then M s₁ * M s₂ else 0)
        ≤ ∑ s₁ : Fin m → Fin k, ∑ s₂ : Fin m → Fin k,
            ∑ a : Fin m, ∑ b : Fin m, ∑ x : Fin k,
              (if s₁ a = x then M s₁ else 0) * (if s₂ b = x then M s₂ else 0) :=
          Finset.sum_le_sum fun s₁ _ => Finset.sum_le_sum fun s₂ _ => hpt s₁ s₂
      _ = ∑ a : Fin m, ∑ b : Fin m, ∑ x : Fin k, marg a x * marg b x := by
          have hswap : ∀ (a b : Fin m) (x : Fin k),
              marg a x * marg b x =
              ∑ s₁ : Fin m → Fin k, ∑ s₂ : Fin m → Fin k,
                (if s₁ a = x then M s₁ else 0) * (if s₂ b = x then M s₂ else 0) := by
            intro a b x
            dsimp only [marg]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun s₁ _ => Finset.mul_sum _ _ _
          simp_rw [hswap]
          trans (∑ s₁ : Fin m → Fin k, ∑ a : Fin m, ∑ b : Fin m, ∑ x : Fin k, ∑ s₂ : Fin m → Fin k,
              (if s₁ a = x then M s₁ else 0) * (if s₂ b = x then M s₂ else 0))
          · refine Finset.sum_congr rfl fun s₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
      _ ≤ (m : ℝ) ^ 3 * ∑ b : Fin m, ∑ x : Fin k, (marg b x) ^ 2 := by
          have hcs : ∀ a b : Fin m, ∀ x : Fin k,
              marg a x * marg b x ≤ ((marg a x) ^ 2 + (marg b x) ^ 2) / 2 := fun a b x => by
            nlinarith [sq_nonneg (marg a x - marg b x)]
          have hstep1 : ∑ a : Fin m, ∑ b : Fin m, ∑ x : Fin k, marg a x * marg b x ≤
              ∑ a : Fin m, ∑ b : Fin m, ∑ x : Fin k, ((marg a x) ^ 2 + (marg b x) ^ 2) / 2 :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun x _ => hcs a b x
          have hstep2 : (∑ a : Fin m, ∑ b : Fin m, ∑ x : Fin k, ((marg a x) ^ 2 + (marg b x) ^ 2) / 2) =
              (m : ℝ) * ∑ b : Fin m, ∑ x : Fin k, (marg b x) ^ 2 := by
            have h1 : ∀ a b : Fin m,
                (∑ x : Fin k, ((marg a x) ^ 2 + (marg b x) ^ 2) / 2) =
                (∑ x : Fin k, (marg a x) ^ 2) / 2 + (∑ x : Fin k, (marg b x) ^ 2) / 2 := by
              intro a b; simp_rw [add_div, Finset.sum_add_distrib, Finset.sum_div]
            simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum]
            rw [← Finset.sum_div]; ring
          have hle_m3 : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
            by_cases hm0 : m = 0
            · subst hm0; norm_num
            · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
              nlinarith
          have hsum_nn : 0 ≤ ∑ b : Fin m, ∑ x : Fin k, (marg b x) ^ 2 :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          exact hstep1.trans (hstep2.le.trans (mul_le_mul_of_nonneg_right hle_m3 hsum_nn))
  have hvar_le : unifK k (fun w =>
      ((∑ s : Fin m → Fin k, if ∀ b, w (s b) ∈ Q b then M s else 0) - M_tot * pQ) ^ 2) ≤
      (24 * (m : ℝ) ^ 2 / (k : ℝ)) * M_tot ^ 2 +
      (m : ℝ) ^ 3 * ∑ b : Fin m, ∑ x : Fin k, (marg b x) ^ 2 := by
    rw [hvar_eq]
    have hMtot_sq : (∑ s₁ : Fin m → Fin k, ∑ s₂ : Fin m → Fin k,
        M s₁ * M s₂ * (24 * (m : ℝ) ^ 2 / (k : ℝ))) =
        (24 * (m : ℝ) ^ 2 / (k : ℝ)) * M_tot ^ 2 := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [← Finset.sum_mul]
      dsimp only [M_tot]; ring
    have h1 : (∑ s₁ : Fin m → Fin k, ∑ s₂ : Fin m → Fin k,
          M s₁ * M s₂ *
            (unifK k (fun w => if (∀ b, w (s₁ b) ∈ Q b) ∧ (∀ b, w (s₂ b) ∈ Q b) then (1 : ℝ) else 0) - pQ ^ 2)) ≤
        ∑ s₁ : Fin m → Fin k, ∑ s₂ : Fin m → Fin k,
          (M s₁ * M s₂ * (24 * (m : ℝ) ^ 2 / (k : ℝ)) +
            (if ∃ a b : Fin m, s₁ a = s₂ b then M s₁ * M s₂ else 0)) :=
      Finset.sum_le_sum fun s₁ _ => Finset.sum_le_sum fun s₂ _ => hpair_le s₁ s₂
    simp_rw [Finset.sum_add_distrib] at h1
    rw [hMtot_sq] at h1
    linarith [h1, hov_sum]
  have hbias_le : 2 * (M_tot * (pQ - prodQ)) ^ 2 ≤ 16 * (m : ℝ) ^ 4 / (k : ℝ) * M_tot ^ 2 := by
    have hsq_p : (pQ - prodQ) ^ 2 ≤ 8 * (m : ℝ) ^ 4 / (k : ℝ) := by
      have habs := hpQ_close
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
      calc (pQ - prodQ) ^ 2 = |pQ - prodQ| ^ 2 := (sq_abs _).symm
        _ ≤ (4 * (m : ℝ) ^ 2 / (k : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = 16 * (m : ℝ) ^ 4 / ((k : ℝ) * (k : ℝ)) := by ring
        _ ≤ 8 * (m : ℝ) ^ 4 / (k : ℝ) := by
            by_cases hm0 : m = 0
            · subst hm0; simp
            · have hm1 : 1 ≤ m := by omega
              have hmsq : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm1
              have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by nlinarith)
              rw [div_le_div_iff₀ (by positivity) hk_pos]
              have hmk_nn : 0 ≤ (m : ℝ) ^ 4 * (k : ℝ) := by positivity
              nlinarith
    calc 2 * (M_tot * (pQ - prodQ)) ^ 2
        = 2 * M_tot ^ 2 * (pQ - prodQ) ^ 2 := by ring
      _ ≤ 2 * M_tot ^ 2 * (8 * (m : ℝ) ^ 4 / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hsq_p (by positivity)
      _ = 16 * (m : ℝ) ^ 4 / (k : ℝ) * M_tot ^ 2 := by ring
  calc unifK k (fun w =>
          ((∑ s : Fin m → Fin k, if ∀ b, w (s b) ∈ Q b then M s else 0) - M_tot * prodQ) ^ 2)
      ≤ unifK k (fun w =>
          2 * ((∑ s : Fin m → Fin k, if ∀ b, w (s b) ∈ Q b then M s else 0) - M_tot * pQ) ^ 2 +
          2 * (M_tot * (pQ - prodQ)) ^ 2) := hunif_mono _ _ hsplit_sq
    _ = 2 * unifK k (fun w =>
          ((∑ s : Fin m → Fin k, if ∀ b, w (s b) ∈ Q b then M s else 0) - M_tot * pQ) ^ 2) +
        2 * (M_tot * (pQ - prodQ)) ^ 2 := by
        rw [hunif_add, hunif_mul, hunif_const]
    _ ≤ 2 * ((24 * (m : ℝ) ^ 2 / (k : ℝ)) * M_tot ^ 2 +
          (m : ℝ) ^ 3 * ∑ b : Fin m, ∑ x : Fin k, (marg b x) ^ 2) +
        16 * (m : ℝ) ^ 4 / (k : ℝ) * M_tot ^ 2 := by
        exact add_le_add (mul_le_mul_of_nonneg_left hvar_le (by norm_num)) hbias_le
    _ = (48 * (m : ℝ) ^ 2 + 16 * (m : ℝ) ^ 4) / (k : ℝ) * M_tot ^ 2 +
        2 * (m : ℝ) ^ 3 * ∑ b : Fin m, ∑ x : Fin k, (marg b x) ^ 2 := by ring

end TothWeightedMultipleArcs.GridArcRewire
