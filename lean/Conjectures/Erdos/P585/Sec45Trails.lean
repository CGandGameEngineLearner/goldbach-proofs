import Mathlib

/-!
# Section 5 Lemma 5.4 Deterministic Trail Decomposition and Block-Preserving Pairing

This module formalizes the deterministic pairing, Hall chunk-breaking, trail/even-cycle
decomposition, and block-preserving signing engine from Section 5 (Lemma 5.4, pp. 8-9)
of Wang and Yu (2026), A Solution to Erdős's Problem on Edge-Disjoint Cycles
(hexagon:2612.05410v1).
-/

open scoped BigOperators
open Finset SimpleGraph

namespace Conjectures.Erdos.P585

/-!
## Part 4: Section 5 Lemma 5.4 Deterministic Trail Decomposition and Block-Preserving Pairing
-/

/-- Canonical directed left-to-right edges of a bipartite graph `G` on `(L, R)`. -/
abbrev BipEdge {V : Type*} (G : SimpleGraph V) (L R : Finset V) :=
  {p : V × V // p.1 ∈ L ∧ p.2 ∈ R ∧ G.Adj p.1 p.2}

/-- The number of left-to-right edges incident to a left vertex `x ∈ L` equals `G.degree x`. -/
theorem card_bipEdge_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (L R : Finset V) (hdisj : Disjoint L R)
    (hbip : ∀ u v, G.Adj u v → (u ∈ L ∧ v ∈ R) ∨ (u ∈ R ∧ v ∈ L))
    {x : V} (hx : x ∈ L) :
    (Finset.univ.filter (fun e : BipEdge G L R => e.val.1 = x)).card = G.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hbij :
      (Finset.univ.filter (fun e : BipEdge G L R => e.val.1 = x)).image (fun e => e.val.2) =
        G.neighborFinset x := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨e, rfl, rfl⟩
      exact e.property.2.2
    · intro hxy
      have hyR : y ∈ R := by
        rcases hbip x y hxy with ⟨_, hy⟩ | ⟨hxR, _⟩
        · exact hy
        · exact absurd hxR (Finset.disjoint_left.mp hdisj hx)
      exact ⟨⟨(x, y), hx, hyR, hxy⟩, rfl, rfl⟩
  rw [← hbij, Finset.card_image_of_injOn]
  intro e1 he1 e2 he2 h2
  have h1 : e1.val.1 = e2.val.1 := by
    rw [(Finset.mem_filter.mp he1).2, (Finset.mem_filter.mp he2).2]
  exact Subtype.ext (Prod.ext h1 h2)

/-- Every finite set `s` admits an involution supported on `s` leaving at most 1 fixed point. -/
theorem exists_involution_at_most_one_fixed {α : Type*} [DecidableEq α] (s : Finset α) :
    ∃ f : α → α,
      (∀ a, f (f a) = a) ∧
      (∀ a ∈ s, f a ∈ s) ∧
      (∀ a ∉ s, f a = a) ∧
      (s.filter (fun a => f a = a)).card ≤ 1 := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    by_cases hle1 : n ≤ 1
    · refine ⟨id, fun _ => rfl, fun _ ha => ha, fun _ _ => rfl, ?_⟩
      simpa [hn] using hle1
    · have hgt1 : 1 < s.card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt1
      let s' := (s.erase a).erase b
      have hb' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
      have hcard' : s'.card = n - 2 := by
        have h1 : (s.erase a).card = n - 1 := by rw [Finset.card_erase_of_mem ha, hn]
        rw [Finset.card_erase_of_mem hb', h1]
        omega
      obtain ⟨f', hf'_inv, hf'_mem, hf'_out, hf'_fix⟩ := ih (n - 2) (by omega) s' hcard'
      let f : α → α := fun x => if x = a then b else if x = b then a else f' x
      have hf'_ne_a : ∀ x, x ≠ a → x ≠ b → f' x ≠ a := by
        intro x hxa hxb hfa
        by_cases hxs : x ∈ s'
        · have := hf'_mem x hxs
          rw [hfa] at this
          exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase this)).1 rfl
        · rw [hf'_out x hxs] at hfa
          exact hxa hfa
      have hf'_ne_b : ∀ x, x ≠ a → x ≠ b → f' x ≠ b := by
        intro x hxa hxb hfb
        by_cases hxs : x ∈ s'
        · have := hf'_mem x hxs
          rw [hfb] at this
          exact (Finset.mem_erase.mp this).1 rfl
        · rw [hf'_out x hxs] at hfb
          exact hxb hfb
      refine ⟨f, ?_, ?_, ?_, ?_⟩
      · intro x
        by_cases hxa : x = a
        · subst hxa; simp [f, hab.symm]
        · by_cases hxb : x = b
          · subst hxb; simp [f]
          · simp only [f, hxa, hxb, ↓reduceIte, hf'_ne_a x hxa hxb, hf'_ne_b x hxa hxb, hf'_inv]
      · intro x hx
        by_cases hxa : x = a
        · subst hxa; simp [f, hb]
        · by_cases hxb : x = b
          · subst hxb; simp [f, ha, hab.symm]
          · simp only [f, hxa, hxb, ↓reduceIte]
            have hxs' : x ∈ s' := Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
            exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hf'_mem x hxs'))
      · intro x hx
        have hxa : x ≠ a := fun h => hx (h ▸ ha)
        have hxb : x ≠ b := fun h => hx (h ▸ hb)
        have hxs' : x ∉ s' := fun h => hx (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
        simp [f, hxa, hxb, hf'_out x hxs']
      · have hfilt : s.filter (fun x => f x = x) = s'.filter (fun x => f' x = x) := by
          ext x
          simp only [Finset.mem_filter, s', Finset.mem_erase]
          constructor
          · rintro ⟨hxs, hfx⟩
            have hxa : x ≠ a := by
              intro h; subst h; simp [f] at hfx; exact hab hfx.symm
            have hxb : x ≠ b := by
              intro h; subst h; simp [f, hab.symm] at hfx; exact hab hfx
            simp only [f, hxa, hxb, ↓reduceIte] at hfx
            exact ⟨⟨hxb, hxa, hxs⟩, hfx⟩
          · rintro ⟨⟨hxb, hxa, hxs⟩, hfx⟩
            exact ⟨hxs, by simp [f, hxa, hxb, hfx]⟩
        rw [hfilt]
        exact hf'_fix

/-- Construct the initial Lemma 5.4 pairings `(mateL, mateR)`:
- `mateL` pairs edges at each left vertex arbitrarily (leaving at most 1 unpaired per left vertex);
- `mateR` pairs edges within each right-vertex block first, then pairs leftover incidences at each
  right vertex (leaving at most 1 edge not paired within its block per block, and at most 1
  unpaired edge overall per right vertex). -/
theorem exists_block_respecting_pairings {V β : Type*} [Fintype V] [DecidableEq V] [DecidableEq β]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (L R : Finset V) (block : V → V → β) :
    let E := BipEdge G L R
    ∃ (mateL mateR : E → E),
      (∀ e, mateL (mateL e) = e) ∧
      (∀ e, (mateL e).val.1 = e.val.1) ∧
      (∀ x : V, (Finset.univ.filter (fun e : E => e.val.1 = x ∧ mateL e = e)).card ≤ 1) ∧
      (∀ e, mateR (mateR e) = e) ∧
      (∀ e, (mateR e).val.2 = e.val.2) ∧
      (∀ y : V, ∀ b : β,
        (Finset.univ.filter (fun e : E =>
          e.val.2 = y ∧ block y e.val.1 = b ∧
            (mateR e = e ∨ block y (mateR e).val.1 ≠ b))).card ≤ 1) ∧
      (∀ y : V, (Finset.univ.filter (fun e : E => e.val.2 = y ∧ mateR e = e)).card ≤ 1) ∧
      (∀ e, mateL e = mateR e → mateL e = e) := by
  intro E
  let incL : V → Finset E := fun x => Finset.univ.filter (fun e : E => e.val.1 = x)
  let fL : V → E → E := fun x => Classical.choose (exists_involution_at_most_one_fixed (incL x))
  have hfL : ∀ x,
      (∀ e, fL x (fL x e) = e) ∧
      (∀ e ∈ incL x, fL x e ∈ incL x) ∧
      (∀ e ∉ incL x, fL x e = e) ∧
      ((incL x).filter (fun e => fL x e = e)).card ≤ 1 :=
    fun x => Classical.choose_spec (exists_involution_at_most_one_fixed (incL x))
  let mateL : E → E := fun e => fL e.val.1 e
  have hmateL_1 : ∀ e, (mateL e).val.1 = e.val.1 := by
    intro e
    have hmem : e ∈ incL e.val.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    exact (Finset.mem_filter.mp ((hfL e.val.1).2.1 e hmem)).2
  have hmateL_inv : ∀ e, mateL (mateL e) = e := by
    intro e
    dsimp [mateL]
    rw [hmateL_1 e]
    exact (hfL e.val.1).1 e
  have hmateL_fix : ∀ x : V,
      (Finset.univ.filter (fun e : E => e.val.1 = x ∧ mateL e = e)).card ≤ 1 := by
    intro x
    have hsub :
        Finset.univ.filter (fun e : E => e.val.1 = x ∧ mateL e = e) ⊆
          (incL x).filter (fun e => fL x e = e) := by
      intro e he
      have ⟨hx, hf⟩ := (Finset.mem_filter.mp he).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, ?_⟩
      simpa [mateL, hx] using hf
    exact le_trans (Finset.card_le_card hsub) (hfL x).2.2.2
  let blk : V → β → Finset E := fun y b =>
    Finset.univ.filter (fun e : E => e.val.2 = y ∧ block y e.val.1 = b)
  let fBlk : V → β → E → E := fun y b =>
    Classical.choose (exists_involution_at_most_one_fixed (blk y b))
  have hfBlk : ∀ y b,
      (∀ e, fBlk y b (fBlk y b e) = e) ∧
      (∀ e ∈ blk y b, fBlk y b e ∈ blk y b) ∧
      (∀ e ∉ blk y b, fBlk y b e = e) ∧
      ((blk y b).filter (fun e => fBlk y b e = e)).card ≤ 1 :=
    fun y b => Classical.choose_spec (exists_involution_at_most_one_fixed (blk y b))
  let rem : V → Finset E := fun y =>
    Finset.univ.filter (fun e : E => e.val.2 = y ∧ fBlk y (block y e.val.1) e = e)
  let fRem : V → E → E := fun y =>
    Classical.choose (exists_involution_at_most_one_fixed (rem y))
  have hfRem : ∀ y,
      (∀ e, fRem y (fRem y e) = e) ∧
      (∀ e ∈ rem y, fRem y e ∈ rem y) ∧
      (∀ e ∉ rem y, fRem y e = e) ∧
      ((rem y).filter (fun e => fRem y e = e)).card ≤ 1 :=
    fun y => Classical.choose_spec (exists_involution_at_most_one_fixed (rem y))
  let mateR : E → E := fun e =>
    if fBlk e.val.2 (block e.val.2 e.val.1) e = e then
      fRem e.val.2 e
    else
      fBlk e.val.2 (block e.val.2 e.val.1) e
  have hmateR_2 : ∀ e, (mateR e).val.2 = e.val.2 := by
    intro e
    dsimp [mateR]
    split_ifs with h
    · have hmem : e ∈ rem e.val.2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, h⟩
      exact (Finset.mem_filter.mp ((hfRem e.val.2).2.1 e hmem)).2.1
    · have hmem : e ∈ blk e.val.2 (block e.val.2 e.val.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩
      exact (Finset.mem_filter.mp ((hfBlk e.val.2 (block e.val.2 e.val.1)).2.1 e hmem)).2.1
  have hmateR_inv : ∀ e, mateR (mateR e) = e := by
    intro e
    by_cases h : fBlk e.val.2 (block e.val.2 e.val.1) e = e
    · have hm : mateR e = fRem e.val.2 e := by simp [mateR, h]
      have hmem : e ∈ rem e.val.2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, h⟩
      have hmem' : fRem e.val.2 e ∈ rem e.val.2 := (hfRem e.val.2).2.1 e hmem
      have hspec := (Finset.mem_filter.mp hmem').2
      rw [hm]
      simp only [mateR, hspec.1, hspec.2, ↓reduceIte]
      exact (hfRem e.val.2).1 e
    · have hm : mateR e = fBlk e.val.2 (block e.val.2 e.val.1) e := by simp [mateR, h]
      have hmem : e ∈ blk e.val.2 (block e.val.2 e.val.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩
      have hmem' : fBlk e.val.2 (block e.val.2 e.val.1) e ∈ blk e.val.2 (block e.val.2 e.val.1) :=
        (hfBlk e.val.2 (block e.val.2 e.val.1)).2.1 e hmem
      have hspec := (Finset.mem_filter.mp hmem').2
      have hback : fBlk e.val.2 (block e.val.2 e.val.1) (fBlk e.val.2 (block e.val.2 e.val.1) e) = e :=
        (hfBlk e.val.2 (block e.val.2 e.val.1)).1 e
      have hne' : fBlk (mateR e).val.2 (block (mateR e).val.2 (mateR e).val.1) (mateR e) ≠ mateR e := by
        rw [hm, hspec.1, hspec.2, hback]
        exact Ne.symm h
      have hm2 : mateR (mateR e) =
          fBlk (mateR e).val.2 (block (mateR e).val.2 (mateR e).val.1) (mateR e) := by
        simp [mateR, hne']
      rw [hm2, hm, hspec.1, hspec.2, hback]
  have hmateR_blk : ∀ y : V, ∀ b : β,
      (Finset.univ.filter (fun e : E =>
        e.val.2 = y ∧ block y e.val.1 = b ∧
          (mateR e = e ∨ block y (mateR e).val.1 ≠ b))).card ≤ 1 := by
    intro y b
    have hsub :
        Finset.univ.filter (fun e : E =>
          e.val.2 = y ∧ block y e.val.1 = b ∧
            (mateR e = e ∨ block y (mateR e).val.1 ≠ b)) ⊆
          (blk y b).filter (fun e => fBlk y b e = e) := by
      intro e he
      obtain ⟨hy, hb, hbad⟩ := (Finset.mem_filter.mp he).2
      have hmem : e ∈ blk y b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, hb⟩
      refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
      by_contra hne
      have hm : mateR e = fBlk y b e := by
        simp [mateR, hy, hb, hne]
      have hmem' : fBlk y b e ∈ blk y b := (hfBlk y b).2.1 e hmem
      have hblk' : block y (fBlk y b e).val.1 = b := (Finset.mem_filter.mp hmem').2.2
      rcases hbad with hfix | hdiff
      · exact hne (hm ▸ hfix)
      · exact hdiff (hm ▸ hblk')
    exact le_trans (Finset.card_le_card hsub) (hfBlk y b).2.2.2
  have hmateR_fix : ∀ y : V,
      (Finset.univ.filter (fun e : E => e.val.2 = y ∧ mateR e = e)).card ≤ 1 := by
    intro y
    have hsub :
        Finset.univ.filter (fun e : E => e.val.2 = y ∧ mateR e = e) ⊆
          (rem y).filter (fun e => fRem y e = e) := by
      intro e he
      obtain ⟨hy, hfix⟩ := (Finset.mem_filter.mp he).2
      have hfblk : fBlk y (block y e.val.1) e = e := by
        by_contra hne
        have hm : mateR e = fBlk y (block y e.val.1) e := by simp [mateR, hy, hne]
        exact hne (hm ▸ hfix)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, hfblk⟩, ?_⟩
      have hm : mateR e = fRem y e := by simp [mateR, hy, hfblk]
      exact hm ▸ hfix
    exact le_trans (Finset.card_le_card hsub) (hfRem y).2.2.2
  have hdisj_mates : ∀ e, mateL e = mateR e → mateL e = e := by
    intro e heq
    apply Subtype.ext
    apply Prod.ext
    · exact hmateL_1 e
    · rw [heq]; exact hmateR_2 e
  exact ⟨mateL, mateR, hmateL_inv, hmateL_1, hmateL_fix,
    hmateR_inv, hmateR_2, hmateR_blk, hmateR_fix, hdisj_mates⟩

/-- Sum cancellation under an involution: if `σ` takes values in `{-1, 1}` on `s` and negates
across every non-trivial orbit of an involution `h` preserving `s`, then `|∑ a ∈ s, σ a|`
is at most the number of fixed points of `h` in `s`. -/
theorem abs_sum_le_fixed_of_involution {α : Type*} [DecidableEq α]
    (s : Finset α) (h : α → α) (σ : α → ℤ)
    (hinv : ∀ a, h (h a) = a)
    (hmem : ∀ a ∈ s, h a ∈ s)
    (hunit : ∀ a ∈ s, σ a = 1 ∨ σ a = -1)
    (hneg : ∀ a ∈ s, h a ≠ a → σ (h a) = -σ a) :
    |∑ a ∈ s, σ a| ≤ ((s.filter (fun a => h a = a)).card : ℤ) := by
  let s_fix := s.filter (fun a => h a = a)
  let s_mov := s.filter (fun a => h a ≠ a)
  have hsplit : ∑ a ∈ s, σ a = ∑ a ∈ s_fix, σ a + ∑ a ∈ s_mov, σ a := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun a => h a = a) σ]
  have hmov_zero : ∑ a ∈ s_mov, σ a = 0 := by
    have hbij : ∑ a ∈ s_mov, σ (h a) = ∑ a ∈ s_mov, σ a := by
      refine Finset.sum_nbij h ?_ ?_ ?_ (fun _ _ => rfl)
      · intro a ha
        have ⟨has, hne⟩ := Finset.mem_filter.mp ha
        refine Finset.mem_filter.mpr ⟨hmem a has, ?_⟩
        intro heq
        rw [hinv a] at heq
        exact hne heq.symm
      · intro a1 _ a2 _ heq
        have := congrArg h heq
        simpa [hinv] using this
      · intro a ha
        have ⟨has, hne⟩ := Finset.mem_filter.mp ha
        refine ⟨h a, Finset.mem_filter.mpr ⟨hmem a has, ?_⟩, hinv a⟩
        intro heq
        rw [hinv a] at heq
        exact hne heq.symm
    have hneg_sum : ∑ a ∈ s_mov, σ (h a) = -∑ a ∈ s_mov, σ a := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun a ha => ?_)
      have ⟨has, hne⟩ := Finset.mem_filter.mp ha
      exact hneg a has hne
    linarith
  rw [hsplit, hmov_zero, add_zero]
  calc
    |∑ a ∈ s_fix, σ a| ≤ ∑ a ∈ s_fix, |σ a| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _a ∈ s_fix, (1 : ℤ) := by
      refine Finset.sum_congr rfl (fun a ha => ?_)
      have has : a ∈ s := (Finset.mem_filter.mp ha).1
      rcases hunit a has with h1 | h1 <;> simp [h1]
    _ = (s_fix.card : ℤ) := by simp

/-- Alternating involution step function (`false` = `f`, `true` = `g`). -/
def altStep {E : Type*} (f g : E → E) : Bool → E → E
  | false => f
  | true => g

/-- Step type at index `i` starting from boolean `b`. -/
def stepAt (b : Bool) (i : ℕ) : Bool :=
  if i % 2 = 0 then b else !b

/-- Alternating walk generated by two involutions `(f, g)` starting at `e` with initial step `b`. -/
def altIter {E : Type*} (f g : E → E) (b : Bool) (e : E) : ℕ → E
  | 0 => e
  | n + 1 => altStep f g (stepAt b n) (altIter f g b e n)

private lemma altStep_inv {E : Type*} {f g : E → E}
    (hf : ∀ x, f (f x) = x) (hg : ∀ x, g (g x) = x) (b : Bool) (x : E) :
    altStep f g b (altStep f g b x) = x := by
  cases b <;> simp [altStep, hf, hg]

private lemma altStep_disj {E : Type*} {f g : E → E}
    (hdisj : ∀ x, f x = g x → f x = x) (b : Bool) (x : E)
    (h : altStep f g b x = altStep f g (!b) x) : altStep f g b x = x := by
  cases b
  · exact hdisj x h
  · have h' := hdisj x h.symm
    exact h.trans h'

private lemma stepAt_succ (b : Bool) (i : ℕ) : stepAt b (i + 1) = !stepAt b i := by
  unfold stepAt
  cases b <;> split_ifs <;> simp_all <;> omega

private lemma stepAt_zero (b : Bool) : stepAt b 0 = b := by
  simp [stepAt]

/-- Key no-backtracking / parity lemma for alternating walks of two disjoint involutions:
if `altIter` hits no fixed point in its first `N` steps and is injective on `{0, ..., N - 1}`,
then any repeat `altIter N = altIter i` (`i < N`) must occur at `i = 0` with `N` even, `N ≥ 2`,
and `altStep (!b) e ≠ e`. -/
private lemma altIter_first_repeat {E : Type*} {f g : E → E}
    (hf : ∀ x, f (f x) = x) (hg : ∀ x, g (g x) = x)
    (b : Bool) (e : E) (N : ℕ)
    (hnofix : ∀ k < N, altIter f g b e (k + 1) ≠ altIter f g b e k)
    (hinj : ∀ a < N, ∀ c < N, altIter f g b e a = altIter f g b e c → a = c)
    {i : ℕ} (hi : i < N) (hrep : altIter f g b e N = altIter f g b e i) :
    i = 0 ∧ Even N ∧ 2 ≤ N ∧ altStep f g (!b) e ≠ e := by
  have hN1 : 1 ≤ N := by omega
  have hi_lt : i + 1 < N := by
    by_contra hge
    have heq : i = N - 1 := by omega
    have hstep : altIter f g b e ((N - 1) + 1) = altIter f g b e (N - 1) := by
      have h1 : (N - 1) + 1 = N := by omega
      rw [h1, ← heq]
      exact hrep
    exact hnofix (N - 1) (by omega) hstep
  have hback : altIter f g b e (N - 1) = altStep f g (stepAt b (N - 1)) (altIter f g b e i) := by
    have hNeq : (N - 1) + 1 = N := by omega
    have h1 : altIter f g b e N = altStep f g (stepAt b (N - 1)) (altIter f g b e (N - 1)) := by
      conv_lhs => rw [← hNeq]
      rfl
    rw [← hrep, h1, altStep_inv hf hg]
  by_cases hi0 : i = 0
  · subst hi0
    have hstep_ne_b : stepAt b (N - 1) ≠ b := by
      intro hsb
      rw [hsb] at hback
      have h1 : altIter f g b e (N - 1) = altIter f g b e 1 := by
        simpa [altIter, stepAt_zero] using hback
      have hN2 : N - 1 = 1 := hinj (N - 1) (by omega) 1 (by omega) h1
      have : N = 2 := by omega
      subst this
      simp [stepAt] at hsb
    have hsb_not : stepAt b (N - 1) = !b := by
      cases h : stepAt b (N - 1) <;> cases b <;> simp_all
    have hN_even : Even N := by
      have hmod : (N - 1) % 2 ≠ 0 := by
        intro h0
        have : stepAt b (N - 1) = b := by simp [stepAt, h0]
        exact hstep_ne_b this
      exact ⟨N / 2, by omega⟩
    have hnot_open : altStep f g (!b) e ≠ e := by
      intro hopen
      rw [hsb_not] at hback
      have h0 : altIter f g b e (N - 1) = altIter f g b e 0 := by
        simpa [altIter, hopen] using hback
      have := hinj (N - 1) (by omega) 0 (by omega) h0
      omega
    exact ⟨rfl, hN_even, by omega, hnot_open⟩
  · exfalso
    have hprev : stepAt b (i - 1) = !stepAt b i := by
      have h := stepAt_succ b (i - 1)
      have hi1 : i - 1 + 1 = i := by omega
      rw [hi1] at h
      cases h' : stepAt b (i - 1) <;> simp_all
    by_cases hcase : stepAt b (N - 1) = stepAt b i
    · rw [hcase] at hback
      have h1 : altIter f g b e (N - 1) = altIter f g b e (i + 1) := hback
      have heq : N - 1 = i + 1 := hinj (N - 1) (by omega) (i + 1) hi_lt h1
      rw [heq, stepAt_succ] at hcase
      cases h' : stepAt b i <;> simp_all
    · have hcase' : stepAt b (N - 1) = stepAt b (i - 1) := by
        cases h1 : stepAt b (N - 1) <;> cases h2 : stepAt b i <;> simp_all
      rw [hcase'] at hback
      have hback_i : altStep f g (stepAt b (i - 1)) (altIter f g b e i) =
          altIter f g b e (i - 1) := by
        have hi1 : (i - 1) + 1 = i := by omega
        have hstep : altIter f g b e i =
            altStep f g (stepAt b (i - 1)) (altIter f g b e (i - 1)) := by
          conv_lhs => rw [← hi1]
          rfl
        rw [hstep, altStep_inv hf hg]
      rw [hback_i] at hback
      have heq : N - 1 = i - 1 := hinj (N - 1) (by omega) (i - 1) (by omega) hback
      omega

/-- An alternating trail or even cycle component of two disjoint involutions `(f, g)`. -/
structure AltComp {E : Type*} (f g : E → E) where
  elems : List E
  nodup : elems.Nodup
  nonempty : elems ≠ []
  startB : Bool
  isClosed : Bool
  step_next : ∀ i (hi : i + 1 < elems.length),
    elems[i + 1] = altStep f g (stepAt startB i) elems[i]
  boundary :
    if isClosed then
      startB = false ∧ Even elems.length ∧ 2 ≤ elems.length ∧
      altStep f g (stepAt startB (elems.length - 1)) (elems[elems.length - 1]'(by
        have := List.length_pos_of_ne_nil nonempty; omega)) =
        elems[0]'(List.length_pos_of_ne_nil nonempty)
    else
      altStep f g (!startB) (elems[0]'(List.length_pos_of_ne_nil nonempty)) =
        elems[0]'(List.length_pos_of_ne_nil nonempty) ∧
      altStep f g (stepAt startB (elems.length - 1)) (elems[elems.length - 1]'(by
        have := List.length_pos_of_ne_nil nonempty; omega)) =
        elems[elems.length - 1]'(by have := List.length_pos_of_ne_nil nonempty; omega)

/-- Every `AltComp f g` is closed under both involutions `f` and `g`. -/
lemma AltComp.closed_under_altStep {E : Type*} {f g : E → E}
    (hf : ∀ x, f (f x) = x) (hg : ∀ x, g (g x) = x)
    (C : AltComp f g) (c : Bool) {e : E} (he : e ∈ C.elems) :
    altStep f g c e ∈ C.elems := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  have hpos : 0 < C.elems.length := List.length_pos_of_ne_nil C.nonempty
  by_cases hc : c = stepAt C.startB i
  · subst hc
    by_cases hilt : i + 1 < C.elems.length
    · rw [← C.step_next i hilt]
      exact List.getElem_mem hilt
    · have hi_last : i = C.elems.length - 1 := by omega
      subst hi_last
      have hb := C.boundary
      cases hcl : C.isClosed
      · simp only [hcl, Bool.false_eq_true, ↓reduceIte] at hb
        rw [hb.2]
        exact List.getElem_mem hi
      · simp only [hcl, ↓reduceIte] at hb
        rw [hb.2.2.2]
        exact List.getElem_mem hpos
  · have hc' : c = !stepAt C.startB i := by
      cases c <;> cases h : stepAt C.startB i <;> simp_all
    subst hc'
    by_cases hi0 : i = 0
    · subst hi0
      rw [stepAt_zero]
      have hb := C.boundary
      cases hcl : C.isClosed
      · simp only [hcl, Bool.false_eq_true, ↓reduceIte] at hb
        rw [hb.1]
        exact List.getElem_mem hpos
      · simp only [hcl, ↓reduceIte] at hb
        have hstep_last : stepAt C.startB (C.elems.length - 1) = !C.startB := by
          obtain ⟨k, hk⟩ := hb.2.1
          have hmod : (C.elems.length - 1) % 2 = 1 := by omega
          simp [stepAt, hmod]
        rw [← hstep_last, ← hb.2.2.2, altStep_inv hf hg]
        exact List.getElem_mem (by omega : C.elems.length - 1 < C.elems.length)
    · have hstep_prev : stepAt C.startB (i - 1) = !stepAt C.startB i := by
        have h := stepAt_succ C.startB (i - 1)
        have : i - 1 + 1 = i := by omega
        rw [this] at h
        cases h' : stepAt C.startB (i - 1) <;> simp_all
      rw [← hstep_prev]
      have hnext := C.step_next (i - 1) (by omega)
      have hidx : i - 1 + 1 = i := by omega
      have hnext' : C.elems[i] = altStep f g (stepAt C.startB (i - 1)) C.elems[i - 1] := by
        simpa [hidx] using hnext
      rw [hnext', altStep_inv hf hg]
      exact List.getElem_mem (by omega)

/-- Decomposition of any `(f, g)`-closed finite set `U` into pairwise disjoint alternating trails
and even cycles. -/
theorem decompose_two_involutions {E : Type*} [Fintype E] [DecidableEq E]
    (f g : E → E)
    (hf : ∀ x, f (f x) = x) (hg : ∀ x, g (g x) = x)
    (_hdisj : ∀ x, f x = g x → f x = x) :
    ∀ (U : Finset E), (∀ x ∈ U, f x ∈ U) → (∀ x ∈ U, g x ∈ U) →
      ∃ comps : List (AltComp f g),
        (∀ x : E, x ∈ U ↔ ∃ C ∈ comps, x ∈ C.elems) ∧
        (∀ i j (hi : i < comps.length) (hj : j < comps.length), i ≠ j →
          ∀ x, x ∈ comps[i].elems → x ∉ comps[j].elems) := by
  intro U
  induction hn : U.card using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    intro hfU hgU
    by_cases hemp : U = ∅
    · subst hemp
      exact ⟨[], by simp, by simp⟩
    · have hUne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      have haltU : ∀ b x, x ∈ U → altStep f g b x ∈ U := by
        intro b x hx; cases b <;> [exact hfU x hx; exact hgU x hx]
      have hiterU : ∀ b e k, e ∈ U → altIter f g b e k ∈ U := by
        intro b e k he
        induction k with
        | zero => exact he
        | succ k ihk => exact haltU _ _ ihk
      have hbuild : ∃ C : AltComp f g, ∀ x ∈ C.elems, x ∈ U := by
        by_cases hhas_end : ∃ e ∈ U, f e = e ∨ g e = e
        · obtain ⟨e₀, he₀U, hend⟩ := hhas_end
          let b₀ : Bool := if f e₀ = e₀ then true else false
          have hopen0 : altStep f g (!b₀) e₀ = e₀ := by
            by_cases hfe : f e₀ = e₀
            · simp [b₀, hfe, altStep]
            · rcases hend with h1 | h2
              · exact absurd h1 hfe
              · simp [b₀, hfe, altStep, h2]
          have hex_stop : ∃ k : ℕ, altIter f g b₀ e₀ (k + 1) = altIter f g b₀ e₀ k := by
            by_contra hno
            push Not at hno
            have hinj_all : ∀ N : ℕ, ∀ a < N, ∀ c < N,
                altIter f g b₀ e₀ a = altIter f g b₀ e₀ c → a = c := by
              intro N
              induction N with
              | zero => intro a ha; omega
              | succ N ihN =>
                intro a ha c hc heq
                by_cases haN : a < N <;> by_cases hcN : c < N
                · exact ihN a haN c hcN heq
                · have hc_eq : c = N := by omega
                  rw [hc_eq] at heq
                  have hbad := altIter_first_repeat hf hg b₀ e₀ N
                    (fun k _ => hno k) ihN haN heq.symm
                  exact absurd hopen0 hbad.2.2.2
                · have ha_eq : a = N := by omega
                  rw [ha_eq] at heq
                  have hbad := altIter_first_repeat hf hg b₀ e₀ N
                    (fun k _ => hno k) ihN hcN heq
                  exact absurd hopen0 hbad.2.2.2
                · omega
            have hfin_inj : Function.Injective
                (fun i : Fin (Fintype.card E + 1) => altIter f g b₀ e₀ i.val) := by
              intro i j hij
              exact Fin.ext (hinj_all (Fintype.card E + 1) i.val i.isLt j.val j.isLt hij)
            have hle := Fintype.card_le_of_injective _ hfin_inj
            simp at hle
          classical
          let K := Nat.find hex_stop
          have hK_stop : altIter f g b₀ e₀ (K + 1) = altIter f g b₀ e₀ K := Nat.find_spec hex_stop
          have hK_min : ∀ k < K, altIter f g b₀ e₀ (k + 1) ≠ altIter f g b₀ e₀ k :=
            fun k hk => Nat.find_min hex_stop hk
          have hK_inj : ∀ N ≤ K + 1, ∀ a < N, ∀ c < N,
              altIter f g b₀ e₀ a = altIter f g b₀ e₀ c → a = c := by
            intro N
            induction N with
            | zero => intro _ a ha; omega
            | succ N ihN =>
              intro hNle a ha c hc heq
              have ih' := ihN (by omega)
              by_cases haN : a < N <;> by_cases hcN : c < N
              · exact ih' a haN c hcN heq
              · have hc_eq : c = N := by omega
                rw [hc_eq] at heq
                have hbad := altIter_first_repeat hf hg b₀ e₀ N
                  (fun k hk => hK_min k (by omega)) ih' haN heq.symm
                exact absurd hopen0 hbad.2.2.2
              · have ha_eq : a = N := by omega
                rw [ha_eq] at heq
                have hbad := altIter_first_repeat hf hg b₀ e₀ N
                  (fun k hk => hK_min k (by omega)) ih' hcN heq
                exact absurd hopen0 hbad.2.2.2
              · omega
          let elems := (List.range (K + 1)).map (altIter f g b₀ e₀)
          have hnodup : elems.Nodup := by
            rw [List.nodup_map_iff_inj_on List.nodup_range]
            intro a ha c hc heq
            exact hK_inj (K + 1) le_rfl a (List.mem_range.mp ha) c (List.mem_range.mp hc) heq
          have hne : elems ≠ [] := by simp [elems]
          have hlen : elems.length = K + 1 := by simp [elems]
          refine ⟨{
            elems := elems
            nodup := hnodup
            nonempty := hne
            startB := b₀
            isClosed := false
            step_next := fun i hi => by
              simp only [elems, List.getElem_map, List.getElem_range]
              rfl
            boundary := by
              simp only [Bool.false_eq_true, ↓reduceIte, elems, List.getElem_map,
                List.getElem_range, List.length_map, List.length_range, Nat.add_sub_cancel]
              exact ⟨hopen0, hK_stop⟩
          }, fun x hx => ?_⟩
          obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
          exact hiterU b₀ e₀ k he₀U
        · push Not at hhas_end
          obtain ⟨e₀, he₀U⟩ := hUne
          have hnofix : ∀ k, altIter f g false e₀ (k + 1) ≠ altIter f g false e₀ k := by
            intro k
            have hxU : altIter f g false e₀ k ∈ U := hiterU false e₀ k he₀U
            have hne := hhas_end _ hxU
            change altStep f g (stepAt false k) (altIter f g false e₀ k) ≠ altIter f g false e₀ k
            cases stepAt false k <;> [exact hne.1; exact hne.2]
          have hex_rep : ∃ N : ℕ, 1 ≤ N ∧ ∃ i < N, altIter f g false e₀ N = altIter f g false e₀ i := by
            by_contra hno
            push Not at hno
            have hfin_inj : Function.Injective
                (fun i : Fin (Fintype.card E + 1) => altIter f g false e₀ i.val) := by
              intro a b hab
              by_contra hne
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
              · exact hno b.val (by omega) a.val hlt hab.symm
              · exact hno a.val (by omega) b.val hgt hab
            have hle := Fintype.card_le_of_injective _ hfin_inj
            simp at hle
          classical
          let N := Nat.find hex_rep
          have hN_spec := Nat.find_spec hex_rep
          have hN_min : ∀ M < N, ∀ a < M, altIter f g false e₀ M ≠ altIter f g false e₀ a := by
            intro M hM a ha hrep
            exact Nat.find_min hex_rep hM ⟨by omega, a, ha, hrep⟩
          have hN_inj : ∀ a < N, ∀ c < N,
              altIter f g false e₀ a = altIter f g false e₀ c → a = c := by
            intro a ha c hc heq
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact hN_min c hc a hlt heq.symm
            · exact hN_min a ha c hgt heq
          obtain ⟨hN_pos, i, hi, hrep⟩ := hN_spec
          have hfirst := altIter_first_repeat hf hg false e₀ N (fun k _ => hnofix k) hN_inj hi hrep
          obtain ⟨rfl, hN_even, hN_ge2, _⟩ := hfirst
          let elems := (List.range N).map (altIter f g false e₀)
          have hnodup : elems.Nodup := by
            rw [List.nodup_map_iff_inj_on List.nodup_range]
            intro a ha c hc heq
            exact hN_inj a (List.mem_range.mp ha) c (List.mem_range.mp hc) heq
          have hne : elems ≠ [] := by
            simp only [elems, ne_eq, List.map_eq_nil_iff, List.range_eq_nil]
            omega
          refine ⟨{
            elems := elems
            nodup := hnodup
            nonempty := hne
            startB := false
            isClosed := true
            step_next := fun i hi => by
              simp only [elems, List.getElem_map, List.getElem_range]
              rfl
            boundary := by
              simp only [↓reduceIte, elems, List.getElem_map, List.getElem_range,
                List.length_map, List.length_range]
              refine ⟨trivial, hN_even, hN_ge2, ?_⟩
              have hNeq : (N - 1) + 1 = N := by omega
              change altIter f g false e₀ ((N - 1) + 1) = e₀
              rw [hNeq]
              exact hrep
          }, fun x hx => ?_⟩
          obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
          exact hiterU false e₀ k he₀U
      obtain ⟨C, hCU⟩ := hbuild
      set U' := U \ C.elems.toFinset
      have hC_pos : 0 < C.elems.toFinset.card := by
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil C.elems C.nonempty
        exact Finset.card_pos.mpr ⟨x, List.mem_toFinset.mpr hx⟩
      have hC_sub : C.elems.toFinset ⊆ U := fun x hx => hCU x (List.mem_toFinset.mp hx)
      have hU'_card : U'.card < n := by
        have h := Finset.card_sdiff_add_card_eq_card hC_sub
        change U'.card + C.elems.toFinset.card = U.card at h
        omega
      have hfU' : ∀ x ∈ U', f x ∈ U' := by
        intro x hx
        have ⟨hxU, hxC⟩ := Finset.mem_sdiff.mp hx
        refine Finset.mem_sdiff.mpr ⟨hfU x hxU, fun hfxC => hxC ?_⟩
        have h1 : f (f x) ∈ C.elems :=
          C.closed_under_altStep hf hg false (List.mem_toFinset.mp hfxC)
        rw [hf x] at h1
        exact List.mem_toFinset.mpr h1
      have hgU' : ∀ x ∈ U', g x ∈ U' := by
        intro x hx
        have ⟨hxU, hxC⟩ := Finset.mem_sdiff.mp hx
        refine Finset.mem_sdiff.mpr ⟨hgU x hxU, fun hgxC => hxC ?_⟩
        have h1 : g (g x) ∈ C.elems :=
          C.closed_under_altStep hf hg true (List.mem_toFinset.mp hgxC)
        rw [hg x] at h1
        exact List.mem_toFinset.mpr h1
      obtain ⟨rest, hcover, hdisj_rest⟩ := ih U'.card hU'_card U' rfl hfU' hgU'
      refine ⟨C :: rest, ?_, ?_⟩
      · intro x
        constructor
        · intro hxU
          by_cases hxC : x ∈ C.elems
          · exact ⟨C, List.mem_cons_self, hxC⟩
          · have hxU' : x ∈ U' := Finset.mem_sdiff.mpr ⟨hxU, by simpa using hxC⟩
            obtain ⟨C', hC'rest, hxC'⟩ := (hcover x).mp hxU'
            exact ⟨C', List.mem_cons_of_mem C hC'rest, hxC'⟩
        · rintro ⟨C', hC'mem, hxC'⟩
          rcases List.mem_cons.mp hC'mem with rfl | hC'rest
          · exact hCU x hxC'
          · exact (Finset.mem_sdiff.mp ((hcover x).mpr ⟨C', hC'rest, hxC'⟩)).1
      · intro i j hi hj hne x hxi hxj
        cases i with
        | zero =>
          cases j with
          | zero => exact hne rfl
          | succ j' =>
            have hxU' : x ∈ U' := (hcover x).mpr ⟨rest[j']'(by simpa using hj),
              List.getElem_mem (by simpa using hj), by simpa using hxj⟩
            exact (Finset.mem_sdiff.mp hxU').2 (List.mem_toFinset.mpr (by simpa using hxi))
        | succ i' =>
          cases j with
          | zero =>
            have hxU' : x ∈ U' := (hcover x).mpr ⟨rest[i']'(by simpa using hi),
              List.getElem_mem (by simpa using hi), by simpa using hxi⟩
            exact (Finset.mem_sdiff.mp hxU').2 (List.mem_toFinset.mpr (by simpa using hxj))
          | succ j' =>
            exact hdisj_rest i' j' (by simpa using hi) (by simpa using hj)
              (fun h => hne (congrArg Nat.succ h)) x (by simpa using hxi) (by simpa using hxj)

/-- Every component decomposition admits an alternating `±1` signing for ANY choice of
starting sign `±1` on each component, negating across every non-trivial `f`-pair and `g`-pair. -/
theorem alternating_signing_of_decomp {E : Type*} [DecidableEq E]
    {f g : E → E} (hf : ∀ x, f (f x) = x) (hg : ∀ x, g (g x) = x)
    (comps : List (AltComp f g))
    (hcover : ∀ x : E, ∃ C ∈ comps, x ∈ C.elems)
    (hdisj : ∀ i j (hi : i < comps.length) (hj : j < comps.length), i ≠ j →
      ∀ x, x ∈ comps[i].elems → x ∉ comps[j].elems)
    (startSign : Fin comps.length → ℤ)
    (hstart : ∀ idx, startSign idx = 1 ∨ startSign idx = -1) :
    ∃ σ : E → ℤ,
      (∀ e, σ e = 1 ∨ σ e = -1) ∧
      (∀ e, f e ≠ e → σ (f e) = -σ e) ∧
      (∀ e, g e ≠ e → σ (g e) = -σ e) ∧
      (∀ (idx : Fin comps.length) (i : ℕ) (hi : i < comps[idx].elems.length),
        σ (comps[idx].elems[i]) = if i % 2 = 0 then startSign idx else -startSign idx) := by
  have hex_pos : ∀ e : E, ∃ idx : Fin comps.length, ∃ i : ℕ, ∃ hi : i < comps[idx].elems.length,
      comps[idx].elems[i] = e := by
    intro e
    obtain ⟨C, hC, heC⟩ := hcover e
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hC
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp heC
    exact ⟨⟨idx, hidx⟩, i, hi, he⟩
  let σ : E → ℤ := fun e =>
    let idx := Classical.choose (hex_pos e)
    let i := Classical.choose (Classical.choose_spec (hex_pos e))
    if i % 2 = 0 then startSign idx else -startSign idx
  have hσ_eq : ∀ (idx : Fin comps.length) (i : ℕ) (hi : i < comps[idx].elems.length),
      σ (comps[idx].elems[i]) = if i % 2 = 0 then startSign idx else -startSign idx := by
    intro idx i hi
    let e := comps[idx].elems[i]
    let idx' := Classical.choose (hex_pos e)
    let i' := Classical.choose (Classical.choose_spec (hex_pos e))
    obtain ⟨hi', he'⟩ := Classical.choose_spec (Classical.choose_spec (hex_pos e))
    have hidx_eq : idx' = idx := by
      by_contra hne
      have h1 : e ∈ comps[idx'].elems := by
        convert List.getElem_mem hi' using 1
        exact he'.symm
      have h2 : e ∈ comps[idx].elems := List.getElem_mem hi
      exact hdisj idx'.val idx.val idx'.isLt idx.isLt (Fin.val_ne_of_ne hne) e h1 h2
    have hi_eq : i' = i := by
      have hstep : ∀ (j : Fin comps.length) (hj : i' < comps[j].elems.length),
          j = idx → comps[j].elems[i']'hj = comps[idx].elems[i] → i' = i := by
        rintro j hj rfl heq
        exact (List.Nodup.getElem_inj_iff comps[j].nodup).mp heq
      exact hstep idx' hi' hidx_eq he'
    change (if i' % 2 = 0 then startSign idx' else -startSign idx') =
      if i % 2 = 0 then startSign idx else -startSign idx
    rw [hidx_eq, hi_eq]
  have hσ_alt : ∀ c : Bool, ∀ e : E, altStep f g c e ≠ e → σ (altStep f g c e) = -σ e := by
    intro c e hne
    obtain ⟨idx, i, hi, rfl⟩ := hex_pos e
    set C := comps[idx]
    have hpos : 0 < C.elems.length := List.length_pos_of_ne_nil C.nonempty
    by_cases hc : c = stepAt C.startB i
    · subst hc
      by_cases hilt : i + 1 < C.elems.length
      · have hnext : altStep f g (stepAt C.startB i) C.elems[i] = C.elems[i + 1] :=
          (C.step_next i hilt).symm
        rw [hnext, hσ_eq idx (i + 1) hilt, hσ_eq idx i hi]
        split_ifs <;> omega
      · have hi_last : i = C.elems.length - 1 := by omega
        have hb := C.boundary
        cases hcl : C.isClosed
        · simp only [hcl, Bool.false_eq_true, ↓reduceIte] at hb
          have hfix : altStep f g (stepAt C.startB i) C.elems[i] = C.elems[i] := by
            simpa [hi_last] using hb.2
          exact absurd hfix hne
        · simp only [hcl, ↓reduceIte] at hb
          have hwrap : altStep f g (stepAt C.startB i) C.elems[i] = C.elems[0] := by
            simpa [hi_last] using hb.2.2.2
          rw [hwrap, hσ_eq idx 0 hpos, hσ_eq idx i hi]
          obtain ⟨k, hk⟩ := hb.2.1
          have hmod : i % 2 = 1 := by omega
          simp [hmod]
    · have hc' : c = !stepAt C.startB i := by
        cases c <;> cases h : stepAt C.startB i <;> simp_all
      subst hc'
      by_cases hi0 : i = 0
      · subst hi0
        rw [stepAt_zero] at hne ⊢
        have hb := C.boundary
        cases hcl : C.isClosed
        · simp only [hcl, Bool.false_eq_true, ↓reduceIte] at hb
          exact absurd hb.1 hne
        · simp only [hcl, ↓reduceIte] at hb
          have hstep_last : stepAt C.startB (C.elems.length - 1) = !C.startB := by
            obtain ⟨k, hk⟩ := hb.2.1
            have hmod : (C.elems.length - 1) % 2 = 1 := by omega
            simp [stepAt, hmod]
          have hback : altStep f g (!C.startB) C.elems[0] = C.elems[C.elems.length - 1] := by
            rw [← hstep_last, ← hb.2.2.2, altStep_inv hf hg]
          have hlast_lt : C.elems.length - 1 < comps[idx].elems.length := by
            change C.elems.length - 1 < C.elems.length; omega
          rw [hback, hσ_eq idx (C.elems.length - 1) hlast_lt, hσ_eq idx 0 hpos]
          obtain ⟨k, hk⟩ := hb.2.1
          have hmod : (C.elems.length - 1) % 2 = 1 := by omega
          simp [hmod]
      · have hstep_prev : stepAt C.startB (i - 1) = !stepAt C.startB i := by
          have h := stepAt_succ C.startB (i - 1)
          have : i - 1 + 1 = i := by omega
          rw [this] at h
          cases h' : stepAt C.startB (i - 1) <;> simp_all
        have hnext := C.step_next (i - 1) (by omega)
        have hidx_eq : i - 1 + 1 = i := by omega
        have hnext' : C.elems[i] = altStep f g (stepAt C.startB (i - 1)) C.elems[i - 1] := by
          simpa [hidx_eq] using hnext
        have hback : altStep f g (!stepAt C.startB i) C.elems[i] = C.elems[i - 1] := by
          rw [← hstep_prev, hnext', altStep_inv hf hg]
        rw [hback, hσ_eq idx (i - 1) (by omega), hσ_eq idx i hi]
        split_ifs <;> omega
  refine ⟨σ, ?_, fun e h => hσ_alt false e h, fun e h => hσ_alt true e h, hσ_eq⟩
  intro e
  obtain ⟨idx, i, hi, rfl⟩ := hex_pos e
  rw [hσ_eq idx i hi]
  rcases hstart idx with h1 | h1 <;> split_ifs <;> simp [h1]

/-- Number of `f`-pairs inside an `AltComp f g`. -/
def numLPairs {E : Type*} {f g : E → E} (C : AltComp f g) : ℕ :=
  if C.startB then (C.elems.length - 1) / 2 else C.elems.length / 2

/-- Index in `C.elems` of the first element of the `j`-th `f`-pair in `C`. -/
def lPairIdx {E : Type*} {f g : E → E} (C : AltComp f g) (j : ℕ) : ℕ :=
  if C.startB then 2 * j + 1 else 2 * j

private lemma lPairIdx_add_one_lt {E : Type*} {f g : E → E} (C : AltComp f g)
    {j : ℕ} (hj : j < numLPairs C) : lPairIdx C j + 1 < C.elems.length := by
  unfold numLPairs lPairIdx at *
  cases h : C.startB <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hj ⊢ <;> omega

private lemma stepAt_lPairIdx {E : Type*} {f g : E → E} (C : AltComp f g) (j : ℕ) :
    stepAt C.startB (lPairIdx C j) = false := by
  unfold stepAt lPairIdx
  cases C.startB <;> simp

private lemma chunk_end_spec (k L c : ℕ) (hL : 1 ≤ L) (hc : c < k / L) :
    let s := c * L
    let e := if c + 1 < k / L then (c + 1) * L else k
    s + L ≤ e ∧ e ≤ k ∧ e - s ≤ 2 * L - 1 := by
  dsimp only
  have hstep : (c + 1) * L = c * L + L := by ring
  split_ifs with h
  · have hmul : (c + 1) * L ≤ (k / L) * L := Nat.mul_le_mul_right L (by omega)
    have hdiv : (k / L) * L ≤ k := Nat.div_mul_le_self k L
    omega
  · have hq : c + 1 = k / L := by omega
    have hdiv_ge : (k / L) * L ≤ k := Nat.div_mul_le_self k L
    have hdiv_lt : k < (k / L) * L + L := Nat.lt_div_mul_add (a := k) (by omega : 0 < L)
    have hql : (k / L) * L = c * L + L := by rw [← hq]; ring
    omega

/-- Linear chunk-hitting lemma: if `{0, ..., k - 1}` (`k ≥ L ≥ 1`) is partitioned into `q = k / L`
chunks `[c * L, chunkEnd c)` each containing a marked element `b c`, then any contiguous block
`[a, a + m) ⊆ [0, k)` avoiding every `b c` satisfies `m < 4 * L`. -/
private lemma linear_chunk_hit (k L : ℕ) (hL : 1 ≤ L) (hk : L ≤ k)
    (b : Fin (k / L) → ℕ)
    (hb : ∀ c : Fin (k / L),
      c.val * L ≤ b c ∧ b c < (if c.val + 1 < k / L then (c.val + 1) * L else k))
    (a m : ℕ) (ham : a + m ≤ k)
    (havoid : ∀ c : Fin (k / L), ¬ (a ≤ b c ∧ b c < a + m)) :
    m < 4 * L := by
  have hq_pos : 1 ≤ k / L := Nat.div_pos hk hL
  set c0 : ℕ := min (a / L) (k / L - 1)
  have hc0_lt : c0 < k / L := by omega
  have ha_ge : c0 * L ≤ a := by
    calc
      c0 * L ≤ (a / L) * L := Nat.mul_le_mul_right L (min_le_left _ _)
      _ ≤ a := Nat.div_mul_le_self a L
  set e0 := if c0 + 1 < k / L then (c0 + 1) * L else k
  have hspec0 : c0 * L + L ≤ e0 ∧ e0 ≤ k ∧ e0 - c0 * L ≤ 2 * L - 1 :=
    chunk_end_spec k L c0 hL hc0_lt
  by_cases h1 : a + m ≤ e0
  · omega
  · have hc0_succ : c0 + 1 < k / L := by
      by_contra hnot
      have he0_eq : e0 = k := by simp [e0, hnot]
      omega
    have he0_eq : e0 = (c0 + 1) * L := by simp [e0, hc0_succ]
    have ha_lt_e0 : a < (c0 + 1) * L := by
      have hc0_eq : c0 = a / L := by omega
      have hlt := Nat.lt_div_mul_add (a := a) (by omega : 0 < L)
      have hr : (c0 + 1) * L = (a / L) * L + L := by rw [hc0_eq]; ring
      omega
    set e1 := if c0 + 1 + 1 < k / L then (c0 + 1 + 1) * L else k
    have hspec1 : (c0 + 1) * L + L ≤ e1 ∧ e1 ≤ k ∧ e1 - (c0 + 1) * L ≤ 2 * L - 1 :=
      chunk_end_spec k L (c0 + 1) hL hc0_succ
    have hnot_cover : a + m ≤ e1 := by
      by_contra hgt
      have hbc := hb ⟨c0 + 1, hc0_succ⟩
      have hbc_lo : (c0 + 1) * L ≤ b ⟨c0 + 1, hc0_succ⟩ := hbc.1
      have hbc_hi : b ⟨c0 + 1, hc0_succ⟩ < e1 := hbc.2
      exact havoid ⟨c0 + 1, hc0_succ⟩ ⟨by omega, by omega⟩
    omega

/-- Cyclic chunk-hitting lemma: in `{0, ..., k - 1}` (`k ≥ L ≥ 1`) partitioned into `q = k / L`
chunks each containing a marked element `b c`, any cyclic interval `(a + t) % k` (`0 ≤ t < m`,
`m ≤ k`) avoiding every `b c` satisfies `m < 4 * L`. -/
private lemma cyclic_chunk_hit (k L : ℕ) (hL : 1 ≤ L) (hk : L ≤ k)
    (b : Fin (k / L) → ℕ)
    (hb : ∀ c : Fin (k / L),
      c.val * L ≤ b c ∧ b c < (if c.val + 1 < k / L then (c.val + 1) * L else k))
    (a m : ℕ) (ha : a < k) (hm : m ≤ k)
    (havoid : ∀ t < m, ∀ c : Fin (k / L), (a + t) % k ≠ b c) :
    m < 4 * L := by
  have hq_pos : 1 ≤ k / L := Nat.div_pos hk hL
  by_cases hq1 : k / L = 1
  · have hlt := Nat.lt_div_mul_add (a := k) (by omega : 0 < L)
    have hql : (k / L) * L = L := by rw [hq1, one_mul]
    omega
  · set c0 : ℕ := min (a / L) (k / L - 1)
    have hc0_lt : c0 < k / L := by omega
    have ha_ge : c0 * L ≤ a := by
      calc
        c0 * L ≤ (a / L) * L := Nat.mul_le_mul_right L (min_le_left _ _)
        _ ≤ a := Nat.div_mul_le_self a L
    set e0 := if c0 + 1 < k / L then (c0 + 1) * L else k
    have hspec0 : c0 * L + L ≤ e0 ∧ e0 ≤ k ∧ e0 - c0 * L ≤ 2 * L - 1 :=
      chunk_end_spec k L c0 hL hc0_lt
    by_cases hnext : c0 + 1 < k / L
    · have he0_eq : e0 = (c0 + 1) * L := by simp [e0, hnext]
      set e1 := if c0 + 1 + 1 < k / L then (c0 + 1 + 1) * L else k
      have hspec1 : (c0 + 1) * L + L ≤ e1 ∧ e1 ≤ k ∧ e1 - (c0 + 1) * L ≤ 2 * L - 1 :=
        chunk_end_spec k L (c0 + 1) hL hnext
      have ha_lt_next : a < (c0 + 1) * L := by
        have hc0_eq : c0 = a / L := by omega
        have hlt := Nat.lt_div_mul_add (a := a) (by omega : 0 < L)
        have hr : (c0 + 1) * L = (a / L) * L + L := by rw [hc0_eq]; ring
        omega
      have hb1 := hb ⟨c0 + 1, hnext⟩
      have hb1_ge : (c0 + 1) * L ≤ b ⟨c0 + 1, hnext⟩ := hb1.1
      have hb1_lt_e1 : b ⟨c0 + 1, hnext⟩ < e1 := hb1.2
      have hb1_lt_k : b ⟨c0 + 1, hnext⟩ < k := by omega
      have hmt : m ≤ b ⟨c0 + 1, hnext⟩ - a := by
        by_contra hgt
        have ht : b ⟨c0 + 1, hnext⟩ - a < m := by omega
        have hmod : (a + (b ⟨c0 + 1, hnext⟩ - a)) % k = b ⟨c0 + 1, hnext⟩ := by
          rw [Nat.add_sub_cancel' (by omega : a ≤ b ⟨c0 + 1, hnext⟩)]
          exact Nat.mod_eq_of_lt hb1_lt_k
        exact havoid (b ⟨c0 + 1, hnext⟩ - a) ht ⟨c0 + 1, hnext⟩ hmod
      omega
    · have he0_eq : e0 = k := by simp [e0, hnext]
      have h0_lt : 0 < k / L := by omega
      have hb0 := hb ⟨0, h0_lt⟩
      set efirst := if 0 + 1 < k / L then (0 + 1) * L else k
      have hspec_first : 0 * L + L ≤ efirst ∧ efirst ≤ k ∧ efirst - 0 * L ≤ 2 * L - 1 :=
        chunk_end_spec k L 0 hL h0_lt
      have hb0_lt_ef : b ⟨0, h0_lt⟩ < efirst := hb0.2
      have hb0_lt_k : b ⟨0, h0_lt⟩ < k := by omega
      have hmt : m ≤ (k - a) + b ⟨0, h0_lt⟩ := by
        by_contra hgt
        have ht : (k - a) + b ⟨0, h0_lt⟩ < m := by omega
        have hmod : (a + ((k - a) + b ⟨0, h0_lt⟩)) % k = b ⟨0, h0_lt⟩ := by
          have hsum : a + ((k - a) + b ⟨0, h0_lt⟩) = k + b ⟨0, h0_lt⟩ := by omega
          rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hb0_lt_k]
        exact havoid ((k - a) + b ⟨0, h0_lt⟩) ht ⟨0, h0_lt⟩ hmod
      have h0L : 0 * L = 0 := zero_mul L
      omega

private def lPairEdge {E : Type*} {f g : E → E} (C : AltComp f g) (j : Fin (numLPairs C)) : E :=
  C.elems[lPairIdx C j.val]'(by have := lPairIdx_add_one_lt C j.isLt; omega)

private lemma lPairEdge_injective {E : Type*} {f g : E → E} (C : AltComp f g) :
    Function.Injective (lPairEdge C) := by
  intro j1 j2 heq
  have hidx := (List.Nodup.getElem_inj_iff C.nodup).mp heq
  apply Fin.ext
  unfold lPairIdx at hidx
  cases h : C.startB <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hidx <;> omega

private lemma lPairEdge_mem {E : Type*} {f g : E → E} (C : AltComp f g) (j : Fin (numLPairs C)) :
    lPairEdge C j ∈ C.elems :=
  List.getElem_mem _

private lemma f_lPairEdge {E : Type*} {f g : E → E} (C : AltComp f g) (j : Fin (numLPairs C)) :
    f (lPairEdge C j) = C.elems[lPairIdx C j.val + 1]'(lPairIdx_add_one_lt C j.isLt) := by
  have hst := C.step_next (lPairIdx C j.val) (lPairIdx_add_one_lt C j.isLt)
  rw [stepAt_lPairIdx C j.val] at hst
  exact hst.symm

private def chunkFirstEdges {E : Type*} [DecidableEq E] {f g : E → E}
    (C : AltComp f g) (L c : ℕ) : Finset E :=
  (Finset.univ.filter (fun j : Fin (numLPairs C) =>
    c * L ≤ j.val ∧ j.val < (if c + 1 < numLPairs C / L then (c + 1) * L else numLPairs C))).image
    (lPairEdge C)

private lemma card_chunkFirstEdges {E : Type*} [DecidableEq E] {f g : E → E}
    (C : AltComp f g) {L c : ℕ} (hL : 1 ≤ L) (hc : c < numLPairs C / L) :
    L ≤ (chunkFirstEdges C L c).card := by
  unfold chunkFirstEdges
  rw [Finset.card_image_of_injective _ (lPairEdge_injective C)]
  set k := numLPairs C
  set e := if c + 1 < k / L then (c + 1) * L else k
  have hspec : c * L + L ≤ e ∧ e ≤ k ∧ e - c * L ≤ 2 * L - 1 := chunk_end_spec k L c hL hc
  have hbij :
      (Finset.Ico (c * L) e).card ≤
        (Finset.univ.filter (fun j : Fin k => c * L ≤ j.val ∧ j.val < e)).card := by
    let emb : Finset.Ico (c * L) e → Fin k := fun j =>
      ⟨j.val, lt_of_lt_of_le (Finset.mem_Ico.mp j.property).2 hspec.2.1⟩
    have hinj : Function.Injective emb := fun a b h => Subtype.ext (congrArg Fin.val h)
    have hsub : (Finset.Ico (c * L) e).attach.image emb ⊆
        Finset.univ.filter (fun j : Fin k => c * L ≤ j.val ∧ j.val < e) := by
      intro j hj
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp a.property⟩
    calc
      (Finset.Ico (c * L) e).card = (Finset.Ico (c * L) e).attach.card := Finset.card_attach.symm
      _ = ((Finset.Ico (c * L) e).attach.image emb).card :=
            (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (Finset.univ.filter (fun j : Fin k => c * L ≤ j.val ∧ j.val < e)).card :=
            Finset.card_le_card hsub
  rw [Nat.card_Ico] at hbij
  omega

/-- Neighbor-index characterization inside any `AltComp f g`. -/
private lemma AltComp.neighbor_index {E : Type*} {f g : E → E}
    (hf : ∀ x, f (f x) = x) (hg : ∀ x, g (g x) = x)
    (C : AltComp f g) {p q : ℕ} (hp : p < C.elems.length) (hq : q < C.elems.length)
    (c : Bool) (heq : C.elems[q] = altStep f g c C.elems[p]) (hne : q ≠ p) :
    if C.isClosed then
      q = (p + 1) % C.elems.length ∨ p = (q + 1) % C.elems.length
    else
      q = p + 1 ∨ p = q + 1 := by
  have hpos : 0 < C.elems.length := List.length_pos_of_ne_nil C.nonempty
  by_cases hc : c = stepAt C.startB p
  · subst hc
    by_cases hplt : p + 1 < C.elems.length
    · have hnext : C.elems[p + 1] = C.elems[q] := (C.step_next p hplt).trans heq.symm
      have hidx : p + 1 = q := (List.Nodup.getElem_inj_iff C.nodup).mp hnext
      split_ifs
      · left; rw [← hidx, Nat.mod_eq_of_lt hplt]
      · left; exact hidx.symm
    · have hp_last : p = C.elems.length - 1 := by omega
      have hb := C.boundary
      cases hcl : C.isClosed
      · simp only [hcl, Bool.false_eq_true, ↓reduceIte] at hb ⊢
        have hfix : altStep f g (stepAt C.startB p) C.elems[p] = C.elems[p] := by
          simpa [hp_last] using hb.2
        rw [hfix] at heq
        exact absurd ((List.Nodup.getElem_inj_iff C.nodup).mp heq) hne
      · simp only [hcl, ↓reduceIte] at hb ⊢
        have hwrap : altStep f g (stepAt C.startB p) C.elems[p] = C.elems[0] := by
          simpa [hp_last] using hb.2.2.2
        rw [hwrap] at heq
        have hq0 : q = 0 := (List.Nodup.getElem_inj_iff C.nodup).mp heq
        left
        have hp1 : p + 1 = C.elems.length := by omega
        rw [hq0, hp1, Nat.mod_self]
  · have hc' : c = !stepAt C.startB p := by
      cases c <;> cases h : stepAt C.startB p <;> simp_all
    subst hc'
    by_cases hp0 : p = 0
    · have hb := C.boundary
      cases hcl : C.isClosed
      · simp only [hcl, Bool.false_eq_true, ↓reduceIte] at hb ⊢
        have hfix : altStep f g (!stepAt C.startB p) C.elems[p] = C.elems[p] := by
          simpa [hp0, stepAt_zero] using hb.1
        rw [hfix] at heq
        exact absurd ((List.Nodup.getElem_inj_iff C.nodup).mp heq) hne
      · simp only [hcl, ↓reduceIte] at hb ⊢
        have hstep_last : stepAt C.startB (C.elems.length - 1) = !C.startB := by
          obtain ⟨k, hk⟩ := hb.2.1
          have hmod : (C.elems.length - 1) % 2 = 1 := by omega
          simp [stepAt, hmod]
        have hback : altStep f g (!stepAt C.startB p) C.elems[p] =
            C.elems[C.elems.length - 1] := by
          have h0 : (!stepAt C.startB p) = !C.startB := by rw [hp0, stepAt_zero]
          rw [h0, ← hstep_last]
          have h1 : C.elems[p] = C.elems[0] := by congr 1
          rw [h1, ← hb.2.2.2, altStep_inv hf hg]
        rw [hback] at heq
        have hqlast : q = C.elems.length - 1 := (List.Nodup.getElem_inj_iff C.nodup).mp heq
        right
        have hq1 : q + 1 = C.elems.length := by omega
        rw [hp0, hq1, Nat.mod_self]
    · have hstep_prev : stepAt C.startB (p - 1) = !stepAt C.startB p := by
        have h := stepAt_succ C.startB (p - 1)
        have : p - 1 + 1 = p := by omega
        rw [this] at h
        cases h' : stepAt C.startB (p - 1) <;> simp_all
      have hnext := C.step_next (p - 1) (by omega)
      have hp_eq : p - 1 + 1 = p := by omega
      have hnext' : C.elems[p] = altStep f g (stepAt C.startB (p - 1)) C.elems[p - 1] := by
        simpa [hp_eq] using hnext
      have hback : altStep f g (!stepAt C.startB p) C.elems[p] = C.elems[p - 1] := by
        rw [← hstep_prev, hnext', altStep_inv hf hg]
      rw [hback] at heq
      have hqprev : q = p - 1 := (List.Nodup.getElem_inj_iff C.nodup).mp heq
      split_ifs
      · right; rw [show q + 1 = p by omega, Nat.mod_eq_of_lt hp]
      · right; omega

/-- Trail length bound after breaking one `f`-pair per chunk of size in `[L, 2L)`:
every resulting component `C'` of `(mateL', mateR)` has length at most `10 * L`. -/
private lemma broken_trail_length_le {E : Type*} [DecidableEq E]
    {mateL mateR : E → E}
    (hL_inv : ∀ e, mateL (mateL e) = e)
    (hR_inv : ∀ e, mateR (mateR e) = e)
    (hLR_disj : ∀ e, mateL e = mateR e → mateL e = e)
    (L_param : ℕ) (hL : 1 ≤ L_param)
    (brokenEdges : Finset E)
    (hbroken_closed : ∀ e, e ∈ brokenEdges ↔ mateL e ∈ brokenEdges)
    (C : AltComp mateL mateR)
    (hchunk_broken : ∀ c : Fin (numLPairs C / L_param), ∃ j : Fin (numLPairs C),
      c.val * L_param ≤ j.val ∧
      j.val < (if c.val + 1 < numLPairs C / L_param then (c.val + 1) * L_param else numLPairs C) ∧
      lPairEdge C j ∈ brokenEdges)
    (C' : AltComp (fun e => if e ∈ brokenEdges then e else mateL e) mateR)
    (he0C : C'.elems[0]'(List.length_pos_of_ne_nil C'.nonempty) ∈ C.elems) :
    C'.elems.length ≤ 10 * L_param := by
  let mateL' : E → E := fun e => if e ∈ brokenEdges then e else mateL e
  by_contra hgt
  push Not at hgt
  set m' := C'.elems.length
  set m := C.elems.length
  have hm'_gt : 10 * L_param < m' := hgt
  have hpos' : 0 < m' := by omega
  have hC'_sub : ∀ t (ht : t < m'), C'.elems[t] ∈ C.elems := by
    intro t
    induction t with
    | zero => intro _; exact he0C
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      have hstep := C'.step_next t ht
      rw [hstep]
      cases stepAt C'.startB t
      · dsimp [altStep]
        split_ifs
        · exact hprev
        · exact C.closed_under_altStep hL_inv hR_inv false hprev
      · exact C.closed_under_altStep hL_inv hR_inv true hprev
  have hm'_le_m : m' ≤ m := by
    have hsub_fin : C'.elems.toFinset ⊆ C.elems.toFinset := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
      exact List.mem_toFinset.mpr (hC'_sub t ht)
    have h1 : C'.elems.toFinset.card = m' := List.toFinset_card_of_nodup C'.nodup
    have h2 : C.elems.toFinset.card = m := List.toFinset_card_of_nodup C.nodup
    have h3 := Finset.card_le_card hsub_fin
    omega
  have hk_ge : 4 * L_param ≤ numLPairs C := by
    unfold numLPairs
    cases C.startB <;> simp <;> omega
  have hpos_ex : ∀ t : Fin m', ∃ p : ℕ, ∃ hp : p < m, C.elems[p] = C'.elems[t.val] :=
    fun t => List.mem_iff_getElem.mp (hC'_sub t.val t.isLt)
  let pos : Fin m' → ℕ := fun t => Classical.choose (hpos_ex t)
  have hpos_lt : ∀ t : Fin m', pos t < m := fun t => (Classical.choose_spec (hpos_ex t)).1
  have hpos_eq : ∀ t : Fin m', C.elems[pos t]'(hpos_lt t) = C'.elems[t.val] :=
    fun t => (Classical.choose_spec (hpos_ex t)).2
  have hpos_inj : Function.Injective pos := by
    intro t1 t2 heq
    have h1 : C'.elems[t1.val] = C'.elems[t2.val] := by
      rw [← hpos_eq t1, ← hpos_eq t2]
      congr 1
    exact Fin.ext ((List.Nodup.getElem_inj_iff C'.nodup).mp h1)
  have hno_broken_step : ∀ (t : ℕ) (ht : t + 1 < m'),
      ∀ (j : Fin (numLPairs C)),
        (pos ⟨t, by omega⟩ = lPairIdx C j.val ∧ pos ⟨t + 1, ht⟩ = lPairIdx C j.val + 1) ∨
        (pos ⟨t, by omega⟩ = lPairIdx C j.val + 1 ∧ pos ⟨t + 1, ht⟩ = lPairIdx C j.val) →
        lPairEdge C j ∉ brokenEdges := by
    intro t ht j hpair hbr
    have hltj : lPairIdx C j.val + 1 < m := lPairIdx_add_one_lt C j.isLt
    let ej := lPairEdge C j
    let ej1 := C.elems[lPairIdx C j.val + 1]'hltj
    have hmej : mateL ej = ej1 := f_lPairEdge C j
    have hne_ej : ej1 ≠ ej := by
      intro heq
      have := (List.Nodup.getElem_inj_iff C.nodup).mp heq
      omega
    have hmej_ne : mateL ej ≠ ej := hmej ▸ hne_ej
    have hR_ne : mateR ej ≠ ej1 := by
      intro heq
      have : mateL ej = mateR ej := hmej.trans heq.symm
      exact hmej_ne (hLR_disj ej this)
    have hL'_fix_ej : mateL' ej = ej := by simp only [mateL', ej, hbr, ↓reduceIte]
    have hbr1 : ej1 ∈ brokenEdges := by rw [← hmej]; exact (hbroken_closed ej).mp hbr
    have hL'_fix_ej1 : mateL' ej1 = ej1 := by simp only [mateL', ej1, hbr1, ↓reduceIte]
    have hstep := C'.step_next t ht
    rcases hpair with ⟨hp0, hp1⟩ | ⟨hp0, hp1⟩
    · have he0' : C'.elems[t] = ej := by
        rw [← hpos_eq ⟨t, by omega⟩]; simp only [ej, lPairEdge, hp0]
      have he1' : C'.elems[t + 1] = ej1 := by
        rw [← hpos_eq ⟨t + 1, ht⟩]; simp only [ej1, hp1]
      rw [he0', he1'] at hstep
      cases hsb : stepAt C'.startB t
      · rw [hsb] at hstep
        change ej1 = mateL' ej at hstep
        rw [hL'_fix_ej] at hstep
        exact hne_ej hstep
      · rw [hsb] at hstep
        exact hR_ne hstep.symm
    · have he0' : C'.elems[t] = ej1 := by
        rw [← hpos_eq ⟨t, by omega⟩]; simp only [ej1, hp0]
      have he1' : C'.elems[t + 1] = ej := by
        rw [← hpos_eq ⟨t + 1, ht⟩]; simp only [ej, lPairEdge, hp1]
      rw [he0', he1'] at hstep
      cases hsb : stepAt C'.startB t
      · rw [hsb] at hstep
        change ej = mateL' ej1 at hstep
        rw [hL'_fix_ej1] at hstep
        exact hne_ej hstep.symm
      · rw [hsb] at hstep
        change ej = mateR ej1 at hstep
        have : mateR ej = ej1 := by rw [hstep, hR_inv]
        exact hR_ne this
  have hstep_pos : ∀ (t : ℕ) (ht : t + 1 < m'),
      if C.isClosed then
        pos ⟨t + 1, ht⟩ = (pos ⟨t, by omega⟩ + 1) % m ∨
        pos ⟨t, by omega⟩ = (pos ⟨t + 1, ht⟩ + 1) % m
      else
        pos ⟨t + 1, ht⟩ = pos ⟨t, by omega⟩ + 1 ∨
        pos ⟨t, by omega⟩ = pos ⟨t + 1, ht⟩ + 1 := by
    intro t ht
    have hstep := C'.step_next t ht
    have hne_pos : pos ⟨t + 1, ht⟩ ≠ pos ⟨t, by omega⟩ := fun h => by
      have := hpos_inj h; simp at this
    have hne_elem : C'.elems[t + 1] ≠ C'.elems[t] := fun h => by
      have := (List.Nodup.getElem_inj_iff C'.nodup).mp h; omega
    have hstep_orig : ∃ c : Bool,
        C.elems[pos ⟨t + 1, ht⟩]'(hpos_lt _) =
          altStep mateL mateR c (C.elems[pos ⟨t, by omega⟩]'(hpos_lt _)) := by
      rw [hpos_eq ⟨t + 1, ht⟩, hpos_eq ⟨t, by omega⟩]
      cases hsb : stepAt C'.startB t
      · rw [hsb] at hstep
        dsimp [altStep] at hstep
        split_ifs at hstep with hbr
        · exact absurd hstep hne_elem
        · exact ⟨false, hstep⟩
      · rw [hsb] at hstep
        exact ⟨true, hstep⟩
    obtain ⟨c, hc⟩ := hstep_orig
    exact C.neighbor_index hL_inv hR_inv (hpos_lt _) (hpos_lt _) c hc hne_pos
  set q := numLPairs C / L_param
  let bFin : Fin q → Fin (numLPairs C) := fun c => Classical.choose (hchunk_broken c)
  have hbFin : ∀ c : Fin q,
      c.val * L_param ≤ (bFin c).val ∧
      (bFin c).val < (if c.val + 1 < q then (c.val + 1) * L_param else numLPairs C) ∧
      lPairEdge C (bFin c) ∈ brokenEdges :=
    fun c => Classical.choose_spec (hchunk_broken c)
  let bChunk : Fin q → ℕ := fun c => (bFin c).val
  cases hcl : C.isClosed
  · have hstep_open : ∀ (t : ℕ) (ht : t + 1 < m'),
        pos ⟨t + 1, ht⟩ = pos ⟨t, by omega⟩ + 1 ∨
        pos ⟨t, by omega⟩ = pos ⟨t + 1, ht⟩ + 1 := by
      intro t ht; simpa [hcl] using hstep_pos t ht
    have hmono : (∀ (t : ℕ) (ht : t < m'), pos ⟨t, ht⟩ = pos ⟨0, hpos'⟩ + t) ∨
        (∀ (t : ℕ) (ht : t < m'), pos ⟨t, ht⟩ + t = pos ⟨0, hpos'⟩) := by
      rcases hstep_open 0 (by omega) with hinc | hdec
      · left
        intro t
        induction t using Nat.strong_induction_on with
        | ind t ih =>
          intro ht
          match t with
          | 0 => simp
          | 1 => exact hinc
          | t' + 2 =>
            have hprev := ih (t' + 1) (by omega) (by omega)
            have hprev2 := ih t' (by omega) (by omega)
            have hst : pos ⟨t' + 2, ht⟩ = pos ⟨t' + 1, by omega⟩ + 1 ∨
                pos ⟨t' + 1, by omega⟩ = pos ⟨t' + 2, ht⟩ + 1 := hstep_open (t' + 1) ht
            rcases hst with h1 | h2
            · omega
            · have hdup : pos ⟨t' + 2, ht⟩ = pos ⟨t', by omega⟩ := by omega
              have := hpos_inj hdup; simp at this
      · right
        intro t
        induction t using Nat.strong_induction_on with
        | ind t ih =>
          intro ht
          match t with
          | 0 => simp
          | 1 =>
            have hdec' : pos ⟨0, hpos'⟩ = pos ⟨1, ht⟩ + 1 := hdec
            omega
          | t' + 2 =>
            have hprev := ih (t' + 1) (by omega) (by omega)
            have hprev2 := ih t' (by omega) (by omega)
            have hst : pos ⟨t' + 2, ht⟩ = pos ⟨t' + 1, by omega⟩ + 1 ∨
                pos ⟨t' + 1, by omega⟩ = pos ⟨t' + 2, ht⟩ + 1 := hstep_open (t' + 1) ht
            rcases hst with h1 | h2
            · have hdup : pos ⟨t' + 2, ht⟩ = pos ⟨t', by omega⟩ := by omega
              have := hpos_inj hdup; simp at this
            · omega
    have hex_win : ∃ a : ℕ, a + m' ≤ m ∧
        ∀ (u : ℕ) (hu : u + 1 < m'), ∃ (t : ℕ) (ht : t + 1 < m'),
          (pos ⟨t, by omega⟩ = a + u ∧ pos ⟨t + 1, ht⟩ = a + u + 1) ∨
          (pos ⟨t, by omega⟩ = a + u + 1 ∧ pos ⟨t + 1, ht⟩ = a + u) := by
      rcases hmono with hinc | hdec
      · refine ⟨pos ⟨0, hpos'⟩, ?_, fun u hu => ⟨u, hu, Or.inl ⟨hinc u (by omega), hinc (u + 1) hu⟩⟩⟩
        have hlast := hpos_lt ⟨m' - 1, by omega⟩
        have heq := hinc (m' - 1) (by omega)
        omega
      · refine ⟨pos ⟨m' - 1, by omega⟩, ?_, fun u hu => ?_⟩
        · have h0 := hpos_lt ⟨0, hpos'⟩
          have hlast := hdec (m' - 1) (by omega)
          omega
        · let t := m' - 2 - u
          have ht : t + 1 < m' := by omega
          refine ⟨t, ht, Or.inr ⟨?_, ?_⟩⟩
          · have h1 := hdec t (by omega)
            have hlast := hdec (m' - 1) (by omega)
            omega
          · have h1 := hdec (t + 1) ht
            have hlast := hdec (m' - 1) (by omega)
            omega
    obtain ⟨a, ham, hwin⟩ := hex_win
    let j0 := if C.startB then (if a ≤ 1 then 0 else a / 2) else (a + 1) / 2
    have hj0_ge : a ≤ lPairIdx C j0 := by
      unfold lPairIdx; dsimp only [j0]
      cases C.startB
      · simp; omega
      · simp; split_ifs <;> omega
    have hj0_le : lPairIdx C j0 ≤ a + 1 := by
      unfold lPairIdx; dsimp only [j0]
      cases C.startB
      · simp; omega
      · simp; split_ifs <;> omega
    have hj0_bound : j0 + 4 * L_param ≤ numLPairs C := by
      unfold numLPairs; unfold lPairIdx at hj0_le
      cases h : C.startB
      · simp [h] at hj0_le ⊢; omega
      · simp [h] at hj0_le ⊢; omega
    have havoid : ∀ c : Fin q, ¬ (j0 ≤ bChunk c ∧ bChunk c < j0 + 4 * L_param) := by
      intro c ⟨hge, hlt⟩
      have hbc := hbFin c
      have hge' : j0 ≤ (bFin c).val := hge
      have hlt' : (bFin c).val < j0 + 4 * L_param := hlt
      have hl_ge : a ≤ lPairIdx C (bFin c).val := by
        unfold lPairIdx at hj0_ge ⊢
        cases h : C.startB <;> simp [h] at hj0_ge ⊢ <;> omega
      let u := lPairIdx C (bFin c).val - a
      have hu_lt : u + 1 < m' := by
        dsimp only [u]
        unfold lPairIdx at hj0_le ⊢
        cases h : C.startB <;> simp [h] at hj0_le ⊢ <;> omega
      obtain ⟨t, ht, hpair⟩ := hwin u hu_lt
      have hau : a + u = lPairIdx C (bFin c).val := by omega
      rw [hau] at hpair
      exact hno_broken_step t ht (bFin c) hpair hbc.2.2
    have hcontra := linear_chunk_hit (numLPairs C) L_param hL (by omega) bChunk
      (fun c => ⟨(hbFin c).1, (hbFin c).2.1⟩) j0 (4 * L_param) hj0_bound havoid
    omega
  · have hstep_cl : ∀ (t : ℕ) (ht : t + 1 < m'),
        pos ⟨t + 1, ht⟩ = (pos ⟨t, by omega⟩ + 1) % m ∨
        pos ⟨t, by omega⟩ = (pos ⟨t + 1, ht⟩ + 1) % m := by
      intro t ht; simpa [hcl] using hstep_pos t ht
    have hmod_inj : ∀ x y : ℕ, x < m → y < m → (x + 1) % m = (y + 1) % m → x = y := by
      intro x y hx hy hxy
      by_cases hx1 : x + 1 < m <;> by_cases hy1 : y + 1 < m
      · rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1] at hxy; omega
      · have hy' : y + 1 = m := by omega
        rw [Nat.mod_eq_of_lt hx1, hy', Nat.mod_self] at hxy; omega
      · have hx' : x + 1 = m := by omega
        rw [hx', Nat.mod_self, Nat.mod_eq_of_lt hy1] at hxy; omega
      · omega
    have hsub_mod : ∀ d a b, a < m → b < m → (a + d) % m = (b + d) % m → a = b := by
      intro d
      induction d with
      | zero => intro a b ha hb h; simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using h
      | succ d ihd =>
        intro a b ha hb h
        apply ihd a b ha hb
        have h1' : ((a + d) % m + 1) % m = ((b + d) % m + 1) % m := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          simpa [Nat.add_assoc] using h
        exact hmod_inj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h1'
    have hmono_cl :
        (∀ (t : ℕ) (ht : t < m'), pos ⟨t, ht⟩ = (pos ⟨0, hpos'⟩ + t) % m) ∨
        (∀ (t : ℕ) (ht : t < m'), (pos ⟨t, ht⟩ + t) % m = pos ⟨0, hpos'⟩) := by
      rcases hstep_cl 0 (by omega) with hinc | hdec
      · left
        intro t
        induction t using Nat.strong_induction_on with
        | ind t ih =>
          intro ht
          match t with
          | 0 => simp [Nat.mod_eq_of_lt (hpos_lt ⟨0, hpos'⟩)]
          | 1 => exact hinc
          | t' + 2 =>
            have hprev := ih (t' + 1) (by omega) (by omega)
            have hprev2 := ih t' (by omega) (by omega)
            rcases hstep_cl (t' + 1) ht with h1 | h2
            · rw [h1, hprev, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1
            · have heq_mod : (pos ⟨t' + 2, ht⟩ + 1) % m = (pos ⟨t', by omega⟩ + 1) % m := by
                calc
                  (pos ⟨t' + 2, ht⟩ + 1) % m = pos ⟨t' + 1, by omega⟩ := h2.symm
                  _ = (pos ⟨0, hpos'⟩ + (t' + 1)) % m := hprev
                  _ = ((pos ⟨0, hpos'⟩ + t') % m + 1) % m := by
                        conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                        rw [Nat.add_assoc]
                  _ = (pos ⟨t', by omega⟩ + 1) % m := by rw [← hprev2]
              have hdup := hmod_inj _ _ (hpos_lt _) (hpos_lt _) heq_mod
              have := hpos_inj hdup; simp at this
      · right
        intro t
        induction t using Nat.strong_induction_on with
        | ind t ih =>
          intro ht
          match t with
          | 0 => simp [Nat.mod_eq_of_lt (hpos_lt ⟨0, hpos'⟩)]
          | 1 => exact hdec.symm
          | t' + 2 =>
            have hprev := ih (t' + 1) (by omega) (by omega)
            have hprev2 := ih t' (by omega) (by omega)
            rcases hstep_cl (t' + 1) ht with h1 | h2
            · have heq_mod : (pos ⟨t' + 2, ht⟩ + t') % m = (pos ⟨t', by omega⟩ + t') % m := by
                calc
                  (pos ⟨t' + 2, ht⟩ + t') % m = ((pos ⟨t' + 1, by omega⟩ + 1) % m + t') % m := by
                        rw [h1]
                  _ = (pos ⟨t' + 1, by omega⟩ + (t' + 1)) % m := by
                        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
                  _ = pos ⟨0, hpos'⟩ := hprev
                  _ = (pos ⟨t', by omega⟩ + t') % m := hprev2.symm
              have hdup := hsub_mod t' _ _ (hpos_lt ⟨t' + 2, ht⟩) (hpos_lt ⟨t', by omega⟩) heq_mod
              have := hpos_inj hdup; simp at this
            · calc
                (pos ⟨t' + 2, ht⟩ + (t' + 2)) % m
                    = ((pos ⟨t' + 2, ht⟩ + 1) % m + (t' + 1)) % m := by
                      conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                      congr 1; omega
                _ = (pos ⟨t' + 1, by omega⟩ + (t' + 1)) % m := by rw [← h2]
                _ = pos ⟨0, hpos'⟩ := hprev
    have hex_win_cl : ∃ a : ℕ, a < m ∧
        ∀ (u : ℕ) (hu : u + 1 < m'), ∃ (t : ℕ) (ht : t + 1 < m'),
          (pos ⟨t, by omega⟩ = (a + u) % m ∧ pos ⟨t + 1, ht⟩ = (a + u + 1) % m) ∨
          (pos ⟨t, by omega⟩ = (a + u + 1) % m ∧ pos ⟨t + 1, ht⟩ = (a + u) % m) := by
      rcases hmono_cl with hinc | hdec
      · refine ⟨pos ⟨0, hpos'⟩, hpos_lt _, fun u hu => ⟨u, hu, Or.inl ⟨hinc u (by omega), ?_⟩⟩⟩
        simpa [Nat.add_assoc] using hinc (u + 1) hu
      · refine ⟨pos ⟨m' - 1, by omega⟩, hpos_lt _, fun u hu => ?_⟩
        let t := m' - 2 - u
        have ht : t + 1 < m' := by omega
        have hconv : ∀ s (hs : s < m'),
            pos ⟨s, hs⟩ = (pos ⟨m' - 1, by omega⟩ + (m' - 1 - s)) % m := by
          intro s hs
          have h1 := hdec s hs
          have h2 := hdec (m' - 1) (by omega)
          have hmod_eq : (pos ⟨s, hs⟩ + s) % m =
              ((pos ⟨m' - 1, by omega⟩ + (m' - 1 - s)) % m + s) % m := by
            rw [h1, ← h2]
            conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            congr 1; omega
          exact hsub_mod s _ _ (hpos_lt _) (Nat.mod_lt _ (by omega)) hmod_eq
        refine ⟨t, ht, Or.inr ⟨?_, ?_⟩⟩
        · have : m' - 1 - t = u + 1 := by omega
          simpa [this, Nat.add_assoc] using hconv t (by omega)
        · have : m' - 1 - (t + 1) = u := by omega
          simpa [this] using hconv (t + 1) ht
    obtain ⟨a, ha_lt, hwin_cl⟩ := hex_win_cl
    have hb_cl := C.boundary
    simp only [hcl, ↓reduceIte] at hb_cl
    have hstart_false : C.startB = false := hb_cl.1
    have hm_even : Even m := hb_cl.2.1
    let k := numLPairs C
    have hm_eq_2k : m = 2 * k := by
      obtain ⟨r, hr⟩ := hm_even
      dsimp only [k, numLPairs]
      rw [hstart_false]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    let δ := a % 2
    let j0 := ((a + δ) % m) / 2
    have had_even : ((a + δ) % m) % 2 = 0 := by
      rw [hm_eq_2k, Nat.mod_mul_right_mod]
      dsimp only [δ]
      omega
    have hj0_lt : j0 < k := by
      have hlt : (a + δ) % m < 2 * k := by
        rw [← hm_eq_2k]
        exact Nat.mod_lt (a + δ) (by omega)
      dsimp only [j0]
      omega
    have h2j0 : 2 * j0 = (a + δ) % m := by dsimp only [j0]; omega
    have havoid_cl : ∀ s < 4 * L_param, ∀ c : Fin q, (j0 + s) % k ≠ bChunk c := by
      intro s hs c hhit
      let u := δ + 2 * s
      have hu_lt : u + 1 < m' := by dsimp [u, δ]; omega
      obtain ⟨t, ht, hpair⟩ := hwin_cl u hu_lt
      have hpos1 : (a + u) % m = 2 * ((j0 + s) % k) := by
        have h1 : (a + u) % m = ((a + δ) % m + 2 * s) % m := by
          conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1; dsimp [u]; omega
        rw [h1, ← h2j0, hm_eq_2k]
        have h2 : 2 * j0 + 2 * s = 2 * (j0 + s) := by ring
        rw [h2, Nat.mul_mod_mul_left]
      have hpos2 : (a + u + 1) % m = 2 * ((j0 + s) % k) + 1 := by
        have hlt2 : 2 * ((j0 + s) % k) + 1 < m := by
          have := Nat.mod_lt (j0 + s) (by omega : 0 < k)
          omega
        rw [Nat.add_mod (a + u) 1 m, hpos1, Nat.mod_eq_of_lt (by omega : 1 < m),
            Nat.mod_eq_of_lt hlt2]
      have hhit' : (j0 + s) % k = (bFin c).val := hhit
      rw [hpos1, hpos2, hhit'] at hpair
      have hlidx : lPairIdx C (bFin c).val = 2 * (bFin c).val := by
        unfold lPairIdx; simp [hstart_false]
      rw [← hlidx] at hpair
      exact hno_broken_step t ht (bFin c) hpair (hbFin c).2.2
    have hcontra := cyclic_chunk_hit (numLPairs C) L_param hL (by omega) bChunk
      (fun c => ⟨(hbFin c).1, (hbFin c).2.1⟩) j0 (4 * L_param) hj0_lt hk_ge havoid_cl
    omega

/-- Helper: signing balance bounds for any alternating signing of `(mateL', mateR)`. -/
private lemma signing_balances_of_pairings {V β : Type*} [Fintype V] [DecidableEq V] [DecidableEq β]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (L R : Finset V) (block : V → V → β) (L_param : ℕ)
    (mateL' mateR : BipEdge G L R → BipEdge G L R)
    (hL'_inv : ∀ e, mateL' (mateL' e) = e)
    (hL'_1 : ∀ e, (mateL' e).val.1 = e.val.1)
    (hR_inv : ∀ e, mateR (mateR e) = e)
    (hR_2 : ∀ e, (mateR e).val.2 = e.val.2)
    (hL'_fix : ∀ x ∈ L,
      (Finset.univ.filter (fun e : BipEdge G L R => e.val.1 = x ∧ mateL' e = e)).card ≤
        1 + 2 * ((G.degree x + 2 * L_param - 1) / (2 * L_param)))
    (hR_blk : ∀ y : V, ∀ b : β,
      (Finset.univ.filter (fun e : BipEdge G L R =>
        e.val.2 = y ∧ block y e.val.1 = b ∧
          (mateR e = e ∨ block y (mateR e).val.1 ≠ b))).card ≤ 1)
    (hR_fix : ∀ y : V,
      (Finset.univ.filter (fun e : BipEdge G L R => e.val.2 = y ∧ mateR e = e)).card ≤ 1)
    (σ : BipEdge G L R → ℤ)
    (hσ_unit : ∀ e, σ e = 1 ∨ σ e = -1)
    (hσ_L' : ∀ e, mateL' e ≠ e → σ (mateL' e) = -σ e)
    (hσ_R : ∀ e, mateR e ≠ e → σ (mateR e) = -σ e) :
    let E := BipEdge G L R
    (∀ y : V, ∀ b : β,
      |∑ e ∈ Finset.univ.filter (fun e : E => e.val.2 = y ∧ block y e.val.1 = b), σ e| ≤ 1) ∧
    (∀ y : V,
      |∑ e ∈ Finset.univ.filter (fun e : E => e.val.2 = y), σ e| ≤ 1) ∧
    (∀ x ∈ L,
      |∑ e ∈ Finset.univ.filter (fun e : E => e.val.1 = x), σ e| ≤
        ((1 + 2 * ((G.degree x + 2 * L_param - 1) / (2 * L_param)) : ℕ) : ℤ)) := by
  intro E
  refine ⟨?_, ?_, ?_⟩
  · intro y b
    let s := Finset.univ.filter (fun e : E => e.val.2 = y ∧ block y e.val.1 = b)
    let h : E → E := fun e =>
      if e.val.2 = y ∧ block y e.val.1 = b ∧ mateR e ≠ e ∧ block y (mateR e).val.1 = b then
        mateR e
      else e
    have hh_inv : ∀ e, h (h e) = e := by
      intro e
      by_cases hc : e.val.2 = y ∧ block y e.val.1 = b ∧ mateR e ≠ e ∧ block y (mateR e).val.1 = b
      · have h1 : h e = mateR e := by simp [h, hc]
        have hcond' : (mateR e).val.2 = y ∧ block y (mateR e).val.1 = b ∧
            mateR (mateR e) ≠ mateR e ∧ block y (mateR (mateR e)).val.1 = b := by
          refine ⟨(hR_2 e).trans hc.1, hc.2.2.2, ?_, ?_⟩
          · rw [hR_inv]; exact Ne.symm hc.2.2.1
          · rw [hR_inv]; exact hc.2.1
        rw [h1]
        have h2 : h (mateR e) = mateR (mateR e) := by simp [h, hcond']
        rw [h2, hR_inv]
      · have h1 : h e = e := by simp [h, hc]
        rw [h1, h1]
    have hh_mem : ∀ e ∈ s, h e ∈ s := by
      intro e he
      dsimp [h]
      split_ifs with hc
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hR_2 e).trans hc.1, hc.2.2.2⟩
      · exact he
    have hh_neg : ∀ e ∈ s, h e ≠ e → σ (h e) = -σ e := by
      intro e _ hne
      dsimp [h] at hne ⊢
      split_ifs at hne ⊢ with hc
      · exact hσ_R e hc.2.2.1
      · exact absurd rfl hne
    have hbound := abs_sum_le_fixed_of_involution s h σ hh_inv hh_mem (fun e _ => hσ_unit e) hh_neg
    have hsub : s.filter (fun e => h e = e) ⊆
        Finset.univ.filter (fun e : E =>
          e.val.2 = y ∧ block y e.val.1 = b ∧
            (mateR e = e ∨ block y (mateR e).val.1 ≠ b)) := by
      intro e he
      have ⟨hes, hfix⟩ := Finset.mem_filter.mp he
      have ⟨hy, hb⟩ := (Finset.mem_filter.mp hes).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, hb, ?_⟩
      by_contra hnot
      push Not at hnot
      have hc : e.val.2 = y ∧ block y e.val.1 = b ∧ mateR e ≠ e ∧ block y (mateR e).val.1 = b :=
        ⟨hy, hb, hnot.1, hnot.2⟩
      have hhe : h e = mateR e := by simp [h, hc]
      exact hnot.1 (hhe ▸ hfix)
    have hcard : (s.filter (fun e => h e = e)).card ≤ 1 :=
      le_trans (Finset.card_le_card hsub) (hR_blk y b)
    have hcard_z : ((s.filter (fun e => h e = e)).card : ℤ) ≤ 1 := by exact_mod_cast hcard
    exact le_trans hbound hcard_z
  · intro y
    let s := Finset.univ.filter (fun e : E => e.val.2 = y)
    have hbound := abs_sum_le_fixed_of_involution s mateR σ hR_inv
      (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hR_2 e).trans (Finset.mem_filter.mp he).2⟩)
      (fun e _ => hσ_unit e)
      (fun e _ hne => hσ_R e hne)
    have hcard : (s.filter (fun e => mateR e = e)).card ≤ 1 := by
      have hfilt : s.filter (fun e => mateR e = e) =
          Finset.univ.filter (fun e : E => e.val.2 = y ∧ mateR e = e) := by
        ext e; simp [s]
      rw [hfilt]
      exact hR_fix y
    have hcard_z : ((s.filter (fun e => mateR e = e)).card : ℤ) ≤ 1 := by exact_mod_cast hcard
    exact le_trans hbound hcard_z
  · intro x hxL
    let s := Finset.univ.filter (fun e : E => e.val.1 = x)
    have hbound := abs_sum_le_fixed_of_involution s mateL' σ hL'_inv
      (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hL'_1 e).trans (Finset.mem_filter.mp he).2⟩)
      (fun e _ => hσ_unit e)
      (fun e _ hne => hσ_L' e hne)
    have hcard : (s.filter (fun e => mateL' e = e)).card ≤
        1 + 2 * ((G.degree x + 2 * L_param - 1) / (2 * L_param)) := by
      have hfilt : s.filter (fun e => mateL' e = e) =
          Finset.univ.filter (fun e : E => e.val.1 = x ∧ mateL' e = e) := by
        ext e; simp [s]
      rw [hfilt]
      exact hL'_fix x hxL
    have hcard_z : ((s.filter (fun e => mateL' e = e)).card : ℤ) ≤
        ((1 + 2 * ((G.degree x + 2 * L_param - 1) / (2 * L_param)) : ℕ) : ℤ) := by
      exact_mod_cast hcard
    exact le_trans hbound hcard_z

set_option maxHeartbeats 800000 in
/-- Helper: Hall's Marriage Theorem selection of one broken `mateL`-pair per chunk of size
`[L_param, 2 * L_param)` with at most `ceil(d_x / (2 * L_param))` broken pairs per left vertex `x`. -/
private lemma exists_hall_breaking {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (L R : Finset V) (hdisj : Disjoint L R)
    (hbip : ∀ u v, G.Adj u v → (u ∈ L ∧ v ∈ R) ∨ (u ∈ R ∧ v ∈ L))
    (L_param : ℕ) (hL : 1 ≤ L_param)
    (mateL mateR : BipEdge G L R → BipEdge G L R)
    (hL_inv : ∀ e, mateL (mateL e) = e)
    (hL_1 : ∀ e, (mateL e).val.1 = e.val.1)
    (hL_fix : ∀ x : V,
      (Finset.univ.filter (fun e : BipEdge G L R => e.val.1 = x ∧ mateL e = e)).card ≤ 1)
    (comps : List (AltComp mateL mateR))
    (hdisj_c : ∀ i j (hi : i < comps.length) (hj : j < comps.length), i ≠ j →
      ∀ e, e ∈ comps[i].elems → e ∉ comps[j].elems) :
    let E := BipEdge G L R
    ∃ brokenEdges : Finset E,
      (∀ e, e ∈ brokenEdges ↔ mateL e ∈ brokenEdges) ∧
      (∀ (idx : Fin comps.length) (c : Fin (numLPairs comps[idx] / L_param)),
        ∃ j : Fin (numLPairs comps[idx]),
          c.val * L_param ≤ j.val ∧
          j.val < (if c.val + 1 < numLPairs comps[idx] / L_param
            then (c.val + 1) * L_param else numLPairs comps[idx]) ∧
          lPairEdge comps[idx] j ∈ brokenEdges) ∧
      (∀ x ∈ L,
        (Finset.univ.filter (fun e : E =>
          e.val.1 = x ∧ (if e ∈ brokenEdges then e else mateL e) = e)).card ≤
          1 + 2 * ((G.degree x + 2 * L_param - 1) / (2 * L_param))) := by
  intro E
  let GroupIdx := Σ idx : Fin comps.length, Fin (numLPairs comps[idx] / L_param)
  let cap : V → ℕ := fun x => (G.degree x + 2 * L_param - 1) / (2 * L_param)
  let Slot := Σ x : V, Fin (cap x)
  let groupFirstEdges : GroupIdx → Finset E := fun g =>
    chunkFirstEdges comps[g.1] L_param g.2.val
  have hgroup_card : ∀ g : GroupIdx, L_param ≤ (groupFirstEdges g).card := fun g =>
    card_chunkFirstEdges comps[g.1] hL g.2.isLt
  have hgroup_disj : ∀ g1 g2 : GroupIdx, g1 ≠ g2 →
      Disjoint (groupFirstEdges g1) (groupFirstEdges g2) := by
    intro g1 g2 hne
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨j1, hj1, rfl⟩ := Finset.mem_image.mp he1
    obtain ⟨j2, hj2, heq⟩ := Finset.mem_image.mp he2
    by_cases h1 : g1.1 = g2.1
    · rcases g1 with ⟨idx1, c1⟩
      rcases g2 with ⟨idx2, c2⟩
      dsimp only at h1
      subst h1
      have hc_ne : c1 ≠ c2 := fun h => hne (by rw [h])
      have hj_eq : j1 = j2 := lPairEdge_injective comps[idx1] heq.symm
      subst hj_eq
      have h1_mem := (Finset.mem_filter.mp hj1).2
      have h2_mem := (Finset.mem_filter.mp hj2).2
      dsimp only at h1_mem h2_mem
      have hval_ne : c1.val ≠ c2.val := Fin.val_ne_of_ne hc_ne
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · have h1_lt : c1.val + 1 < numLPairs comps[idx1] / L_param := by omega
        have h1_hi : j1.val < (c1.val + 1) * L_param := by
          have h' := h1_mem.2
          split_ifs at h' with hlt'
          · exact h'
          · exact absurd h1_lt hlt'
        have h1_lo : c2.val * L_param ≤ j1.val := h2_mem.1
        have : (c1.val + 1) * L_param ≤ c2.val * L_param := Nat.mul_le_mul_right L_param (by omega)
        omega
      · have h2_lt : c2.val + 1 < numLPairs comps[idx1] / L_param := by omega
        have h2_hi : j1.val < (c2.val + 1) * L_param := by
          have h' := h2_mem.2
          split_ifs at h' with hlt'
          · exact h'
          · exact absurd h2_lt hlt'
        have h2_lo : c1.val * L_param ≤ j1.val := h1_mem.1
        have : (c2.val + 1) * L_param ≤ c1.val * L_param := Nat.mul_le_mul_right L_param (by omega)
        omega
    · exact hdisj_c g1.1.val g2.1.val g1.1.isLt g2.1.isLt (Fin.val_ne_of_ne h1) _
        (lPairEdge_mem comps[g1.1] j1) (heq ▸ lPairEdge_mem comps[g2.1] j2)
  have hfirst_disj_mateL : ∀ g1 g2 : GroupIdx, ∀ e1 ∈ groupFirstEdges g1, ∀ e2 ∈ groupFirstEdges g2,
      mateL e1 ≠ e2 := by
    intro g1 g2 e1 he1 e2 he2 hmeq
    obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp he1
    obtain ⟨j2, _, rfl⟩ := Finset.mem_image.mp he2
    have hm1 := f_lPairEdge comps[g1.1] j1
    have hmem1 : mateL (lPairEdge comps[g1.1] j1) ∈ comps[g1.1].elems := by
      rw [hm1]; exact List.getElem_mem _
    have hg_eq : g1.1 = g2.1 := by
      by_contra hne
      exact hdisj_c g1.1.val g2.1.val g1.1.isLt g2.1.isLt (Fin.val_ne_of_ne hne) _
        hmem1 (hmeq ▸ lPairEdge_mem comps[g2.1] j2)
    rcases g1 with ⟨idx1, c1⟩
    rcases g2 with ⟨idx2, c2⟩
    dsimp only at hg_eq
    subst hg_eq
    have heq' : comps[idx1].elems[lPairIdx comps[idx1] j1.val + 1]'(lPairIdx_add_one_lt _ j1.isLt) =
        lPairEdge comps[idx1] j2 := hm1.symm.trans hmeq
    have hidx := (List.Nodup.getElem_inj_iff comps[idx1].nodup).mp heq'
    unfold lPairIdx at hidx
    cases h : comps[idx1].startB <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hidx <;> omega
  let t : GroupIdx → Finset Slot := fun g =>
    Finset.univ.filter (fun s : Slot => ∃ e ∈ groupFirstEdges g, e.val.1 = s.1)
  have hHall : ∀ S : Finset GroupIdx, S.card ≤ (S.biUnion t).card := by
    intro S
    let U : Finset V := (S.biUnion groupFirstEdges).image (fun e => e.val.1)
    have hslot_card : (S.biUnion t).card = ∑ x ∈ U, cap x := by
      have hset : S.biUnion t = U.biUnion (fun x =>
          (Finset.univ : Finset (Fin (cap x))).image (fun i => (⟨x, i⟩ : Slot))) := by
        ext ⟨x, i⟩
        simp only [Finset.mem_biUnion, t, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image, U]
        constructor
        · rintro ⟨g, hgS, e, heg, rfl⟩
          exact ⟨e.val.1, ⟨e, ⟨g, hgS, heg⟩, rfl⟩, i, rfl⟩
        · rintro ⟨x', ⟨e, ⟨g, hgS, heg⟩, rfl⟩, i', hmk⟩
          have hx' : e.val.1 = x := congrArg Sigma.fst hmk
          exact ⟨g, hgS, e, heg, hx'⟩
      rw [hset, Finset.card_biUnion]
      · refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.card_image_of_injective _ (fun a b h => eq_of_heq (Sigma.mk.inj_iff.mp h).2)]
        simp
      · intro x1 _ x2 _ hne
        exact Finset.disjoint_left.mpr fun s hs1 hs2 => by
          obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp hs1
          obtain ⟨i2, _, heq⟩ := Finset.mem_image.mp hs2
          exact hne (congrArg Sigma.fst heq).symm
    have hpair_le_deg : ∀ x ∈ U,
        2 * ((S.biUnion groupFirstEdges).filter (fun e => e.val.1 = x)).card ≤ G.degree x := by
      intro x hxU
      obtain ⟨e0, _, rfl⟩ := Finset.mem_image.mp hxU
      let A := (S.biUnion groupFirstEdges).filter (fun e => e.val.1 = e0.val.1)
      let B := A.image mateL
      have hdisjAB : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro e heA heB
        obtain ⟨e', he'A, rfl⟩ := Finset.mem_image.mp heB
        obtain ⟨g1, _, he'g1⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he'A).1
        obtain ⟨g2, _, heg2⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp heA).1
        exact hfirst_disj_mateL g1 g2 e' he'g1 (mateL e') heg2 rfl
      have hB_card : B.card = A.card := Finset.card_image_of_injective A (fun a b h => by
        have := congrArg mateL h; simpa [hL_inv] using this)
      have hsub : A ∪ B ⊆ Finset.univ.filter (fun e : E => e.val.1 = e0.val.1) := by
        intro e he
        rcases Finset.mem_union.mp he with hA | hB
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hA).2⟩
        · obtain ⟨e', he'A, rfl⟩ := Finset.mem_image.mp hB
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hL_1 e').trans (Finset.mem_filter.mp he'A).2⟩
      have hcard_all := card_bipEdge_left G L R hdisj hbip e0.property.1
      calc
        2 * A.card = A.card + B.card := by omega
        _ = (A ∪ B).card := (Finset.card_union_of_disjoint hdisjAB).symm
        _ ≤ (Finset.univ.filter (fun e : E => e.val.1 = e0.val.1)).card := Finset.card_le_card hsub
        _ = G.degree e0.val.1 := hcard_all
    have hL_mul_cap : ∀ x ∈ U,
        ((S.biUnion groupFirstEdges).filter (fun e => e.val.1 = x)).card ≤ L_param * cap x := by
      intro x hxU
      have h2 := hpair_le_deg x hxU
      have hceil : G.degree x ≤ 2 * (L_param * cap x) := by
        dsimp [cap]
        have hpos : 0 < 2 * L_param := by omega
        have hlt := Nat.lt_div_mul_add (a := G.degree x + 2 * L_param - 1) hpos
        have hcomm : (G.degree x + 2 * L_param - 1) / (2 * L_param) * (2 * L_param) =
            2 * (L_param * ((G.degree x + 2 * L_param - 1) / (2 * L_param))) := by ring
        omega
      omega
    have htotal : L_param * S.card ≤ L_param * (S.biUnion t).card := by
      calc
        L_param * S.card = S.card * L_param := Nat.mul_comm _ _
        _ = ∑ _g ∈ S, L_param := by simp
        _ ≤ ∑ g ∈ S, (groupFirstEdges g).card := Finset.sum_le_sum (fun g _ => hgroup_card g)
        _ = (S.biUnion groupFirstEdges).card :=
          (Finset.card_biUnion (fun g1 _ g2 _ hne => hgroup_disj g1 g2 hne)).symm
        _ = ∑ x ∈ U, ((S.biUnion groupFirstEdges).filter (fun e => e.val.1 = x)).card := by
          rw [Finset.card_eq_sum_card_fiberwise (f := fun e : E => e.val.1)]
          intro e he
          exact Finset.mem_image.mpr ⟨e, he, rfl⟩
        _ ≤ ∑ x ∈ U, L_param * cap x := Finset.sum_le_sum hL_mul_cap
        _ = L_param * ∑ x ∈ U, cap x := (Finset.mul_sum _ _ _).symm
        _ = L_param * (S.biUnion t).card := by rw [hslot_card]
    exact Nat.le_of_mul_le_mul_left htotal hL
  obtain ⟨φ, hφ_inj, hφ_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  have hpick_ex : ∀ g : GroupIdx, ∃ e ∈ groupFirstEdges g, e.val.1 = (φ g).1 :=
    fun g => (Finset.mem_filter.mp (hφ_mem g)).2
  let chosenEdge : GroupIdx → E := fun g => Classical.choose (hpick_ex g)
  have hchosen_mem : ∀ g, chosenEdge g ∈ groupFirstEdges g := fun g => (Classical.choose_spec (hpick_ex g)).1
  have hchosen_left : ∀ g, (chosenEdge g).val.1 = (φ g).1 := fun g => (Classical.choose_spec (hpick_ex g)).2
  let brokenFirst : Finset E := Finset.univ.image chosenEdge
  let brokenEdges : Finset E := brokenFirst ∪ brokenFirst.image mateL
  refine ⟨brokenEdges, ?_, ?_, ?_⟩
  · intro e
    simp only [brokenEdges, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (h | ⟨e', he', rfl⟩)
      · exact Or.inr ⟨e, h, rfl⟩
      · rw [hL_inv e']; exact Or.inl he'
    · rintro (h | ⟨e', he', heq⟩)
      · exact Or.inr ⟨mateL e, h, hL_inv e⟩
      · have : e' = e := by
          have := congrArg mateL heq; simpa [hL_inv] using this
        subst this
        exact Or.inl he'
  · intro idx c
    let g : GroupIdx := ⟨idx, c⟩
    obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp (hchosen_mem g)
    have hj' := (Finset.mem_filter.mp hj).2
    have hbr : lPairEdge comps[idx] j ∈ brokenEdges := by
      have hjeq' : lPairEdge comps[idx] j = chosenEdge g := hjeq
      rw [hjeq']
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩)
    exact ⟨j, hj'.1, hj'.2, hbr⟩
  · intro x _
    let Gx : Finset GroupIdx := Finset.univ.filter (fun g : GroupIdx => (φ g).1 = x)
    have hGx_le : Gx.card ≤ cap x := by
      have hsub_slot : Gx.image φ ⊆
          (Finset.univ : Finset (Fin (cap x))).image (fun i => (⟨x, i⟩ : Slot)) := by
        intro s hs
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hs
        have hx : (φ g).1 = x := (Finset.mem_filter.mp hg).2
        cases hfg : φ g with
        | mk x' i' =>
          rw [hfg] at hx; dsimp only at hx; subst hx
          exact Finset.mem_image.mpr ⟨i', Finset.mem_univ _, rfl⟩
      calc
        Gx.card = (Gx.image φ).card := (Finset.card_image_of_injective Gx hφ_inj).symm
        _ ≤ ((Finset.univ : Finset (Fin (cap x))).image (fun i => (⟨x, i⟩ : Slot))).card :=
              Finset.card_le_card hsub_slot
        _ ≤ (Finset.univ : Finset (Fin (cap x))).card := Finset.card_image_le
        _ = cap x := by simp
    have hsub_fix :
        Finset.univ.filter (fun e : E =>
          e.val.1 = x ∧ (if e ∈ brokenEdges then e else mateL e) = e) ⊆
          (Finset.univ.filter (fun e : E => e.val.1 = x ∧ mateL e = e)) ∪
            (Gx.image chosenEdge ∪ Gx.image (fun g => mateL (chosenEdge g))) := by
      intro e he
      have ⟨hex, hfix'⟩ := (Finset.mem_filter.mp he).2
      by_cases hbr : e ∈ brokenEdges
      · simp only [Finset.mem_union]; right
        simp only [brokenEdges, brokenFirst, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
          true_and] at hbr
        rcases hbr with ⟨g, rfl⟩ | ⟨e', ⟨g, rfl⟩, rfl⟩
        · left
          refine Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          rw [← hchosen_left g, hex]
        · right
          refine Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          rw [← hchosen_left g, ← hL_1 (chosenEdge g), hex]
      · simp only [Finset.mem_union]; left
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex, ?_⟩
        simpa [hbr] using hfix'
    calc
      (Finset.univ.filter (fun e : E =>
          e.val.1 = x ∧ (if e ∈ brokenEdges then e else mateL e) = e)).card
          ≤ ((Finset.univ.filter (fun e : E => e.val.1 = x ∧ mateL e = e)) ∪
              (Gx.image chosenEdge ∪ Gx.image (fun g => mateL (chosenEdge g)))).card :=
            Finset.card_le_card hsub_fix
      _ ≤ (Finset.univ.filter (fun e : E => e.val.1 = x ∧ mateL e = e)).card +
            (Gx.image chosenEdge ∪ Gx.image (fun g => mateL (chosenEdge g))).card :=
            Finset.card_union_le _ _
      _ ≤ (Finset.univ.filter (fun e : E => e.val.1 = x ∧ mateL e = e)).card +
            ((Gx.image chosenEdge).card + (Gx.image (fun g => mateL (chosenEdge g))).card) :=
            Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ 1 + (Gx.card + Gx.card) := by
            have h1 : (Finset.univ.filter (fun e : E => e.val.1 = x ∧ mateL e = e)).card ≤ 1 := hL_fix x
            have h2 : (Gx.image chosenEdge).card ≤ Gx.card := Finset.card_image_le
            have h3 : (Gx.image (fun g => mateL (chosenEdge g))).card ≤ Gx.card := Finset.card_image_le
            exact Nat.add_le_add h1 (Nat.add_le_add h2 h3)
      _ ≤ 1 + 2 * cap x := by omega

/-- Section 5 Lemma 5.4 Deterministic Trail Decomposition and Block-Preserving Pairing
(pp. 8-9 of 2612.05410v1):
Given a finite bipartite graph `G` on `(L, R)`, a block partition `block` at right vertices,
and parameter `L_param ≥ 1` (in Lemma 5.4, `L_param = ceil(10 / beta)`):
There exist modified pairings `(mateL', mateR)` and a decomposition of all edges into
pairwise-disjoint alternating trails and even cycles `comps'` such that:
1. No right-block pairing is broken: `mateR` preserves block-internal pairings (at most 1 edge
   per right block is not paired inside its block, and at most 1 edge per right vertex is unpaired).
2. Every trail/cycle in `comps'` has length at most `10 * L_param`.
3. At every left vertex `x ∈ L`, at most `1 + 2 * ((G.degree x + 2 * L_param - 1) / (2 * L_param))`
   incidences are left-unpaired.
4. For ANY choice of starting sign `±1` per trail/cycle in `comps'`, alternating signs along
   each trail/cycle gives a signing `σ : BipEdge G L R → ℤ` in `{-1, 1}` achieving:
   - Exact block balance: `|∑_{e ∈ block(y, b)} σ e| ≤ 1` for EVERY right vertex `y` and block `b`;
   - Exact right-vertex balance: `|∑_{e ∋ y} σ e| ≤ 1` for EVERY right vertex `y`;
   - Left-vertex balance: `|∑_{e ∋ x} σ e| ≤ 1 + 2 * ((G.degree x + 2 * L_param - 1) / (2 * L_param))`
     for EVERY left vertex `x ∈ L`. -/
theorem block_preserving_trail_decomposition {V β : Type*} [Fintype V] [DecidableEq V] [DecidableEq β]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (L R : Finset V) (hdisj : Disjoint L R)
    (hbip : ∀ u v, G.Adj u v → (u ∈ L ∧ v ∈ R) ∨ (u ∈ R ∧ v ∈ L))
    (block : V → V → β) (L_param : ℕ) (hL : 1 ≤ L_param) :
    let E := BipEdge G L R
    ∃ (mateL' mateR : E → E) (comps' : List (AltComp mateL' mateR)),
      (∀ e, mateL' (mateL' e) = e) ∧
      (∀ e, (mateL' e).val.1 = e.val.1) ∧
      (∀ e, mateR (mateR e) = e) ∧
      (∀ e, (mateR e).val.2 = e.val.2) ∧
      (∀ e : E, ∃ C ∈ comps', e ∈ C.elems) ∧
      (∀ i j (hi : i < comps'.length) (hj : j < comps'.length), i ≠ j →
        ∀ e, e ∈ comps'[i].elems → e ∉ comps'[j].elems) ∧
      (∀ C ∈ comps', C.elems.length ≤ 10 * L_param) ∧
      (∀ x ∈ L, (Finset.univ.filter (fun e : E => e.val.1 = x ∧ mateL' e = e)).card ≤
        1 + 2 * ((G.degree x + 2 * L_param - 1) / (2 * L_param))) ∧
      (∀ y : V, ∀ b : β,
        (Finset.univ.filter (fun e : E =>
          e.val.2 = y ∧ block y e.val.1 = b ∧
            (mateR e = e ∨ block y (mateR e).val.1 ≠ b))).card ≤ 1) ∧
      (∀ (startSign : Fin comps'.length → ℤ),
        (∀ idx, startSign idx = 1 ∨ startSign idx = -1) →
        ∃ σ : E → ℤ,
          (∀ e, σ e = 1 ∨ σ e = -1) ∧
          (∀ (idx : Fin comps'.length) (i : ℕ) (hi : i < comps'[idx].elems.length),
            σ (comps'[idx].elems[i]) = if i % 2 = 0 then startSign idx else -startSign idx) ∧
          (∀ y : V, ∀ b : β,
            |∑ e ∈ Finset.univ.filter (fun e : E => e.val.2 = y ∧ block y e.val.1 = b), σ e| ≤ 1) ∧
          (∀ y : V,
            |∑ e ∈ Finset.univ.filter (fun e : E => e.val.2 = y), σ e| ≤ 1) ∧
          (∀ x ∈ L,
            |∑ e ∈ Finset.univ.filter (fun e : E => e.val.1 = x), σ e| ≤
              ((1 + 2 * ((G.degree x + 2 * L_param - 1) / (2 * L_param)) : ℕ) : ℤ))) := by
  intro E
  obtain ⟨mateL, mateR, hL_inv, hL_1, hL_fix, hR_inv, hR_2, hR_blk, hR_fix, hLR_disj⟩ :=
    exists_block_respecting_pairings G L R block
  obtain ⟨comps, hcover, hdisj_c⟩ :=
    decompose_two_involutions mateL mateR hL_inv hR_inv hLR_disj Finset.univ
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
  obtain ⟨brokenEdges, hbroken_closed, hchunk_hit, hL'_fix⟩ :=
    exists_hall_breaking G L R hdisj hbip L_param hL mateL mateR hL_inv hL_1 hL_fix comps hdisj_c
  let mateL' : E → E := fun e => if e ∈ brokenEdges then e else mateL e
  have hL'_1 : ∀ e, (mateL' e).val.1 = e.val.1 := by
    intro e; by_cases h : e ∈ brokenEdges <;> simp [mateL', h, hL_1]
  have hL'_inv : ∀ e, mateL' (mateL' e) = e := by
    intro e; dsimp [mateL']
    by_cases h : e ∈ brokenEdges
    · simp [h]
    · have hm : mateL e ∉ brokenEdges := fun h' => h ((hbroken_closed e).mpr h')
      simp [h, hm, hL_inv]
  have hL'R_disj : ∀ e, mateL' e = mateR e → mateL' e = e := by
    intro e heq
    apply Subtype.ext; apply Prod.ext
    · exact hL'_1 e
    · rw [heq]; exact hR_2 e
  obtain ⟨comps', hcover', hdisj'⟩ :=
    decompose_two_involutions mateL' mateR hL'_inv hR_inv hL'R_disj Finset.univ
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
  have hlen_bound : ∀ C' ∈ comps', C'.elems.length ≤ 10 * L_param := by
    intro C' _
    let e0 := C'.elems[0]'(List.length_pos_of_ne_nil C'.nonempty)
    obtain ⟨C, hC_in, he0C⟩ := (hcover e0).mp (Finset.mem_univ e0)
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hC_in
    exact broken_trail_length_le hL_inv hR_inv hLR_disj L_param hL brokenEdges hbroken_closed
      comps[idx] (hchunk_hit ⟨idx, hidx⟩) C' he0C
  refine ⟨mateL', mateR, comps', hL'_inv, hL'_1, hR_inv, hR_2,
    fun e => (hcover' e).mp (Finset.mem_univ e), hdisj', hlen_bound, hL'_fix, hR_blk, ?_⟩
  intro startSign hstart
  obtain ⟨σ, hσ_unit, hσ_L', hσ_R, hσ_alt⟩ :=
    alternating_signing_of_decomp hL'_inv hR_inv comps'
      (fun e => (hcover' e).mp (Finset.mem_univ e)) hdisj' startSign hstart
  obtain ⟨hbal_blk, hbal_R, hbal_L⟩ :=
    signing_balances_of_pairings G L R block L_param mateL' mateR
      hL'_inv hL'_1 hR_inv hR_2 hL'_fix hR_blk hR_fix σ hσ_unit hσ_L' hσ_R
  exact ⟨σ, hσ_unit, hσ_alt, hbal_blk, hbal_R, hbal_L⟩

/-- Real-valued Lemma 5.4 left-degree error bound: for `beta > 0`, `L_param ≥ 10 / beta`,
and `4 ≤ beta * d_x`, the deterministic unpaired incidence bound `1 + 2 * ceil(d_x / (2 * L_param))`
is at most `beta * d_x`. -/
theorem block_preserving_signing_beta_bound {beta : ℝ} (hbeta : 0 < beta)
    {L_param d : ℕ} (hL : 1 ≤ L_param) (hL_ge : 10 / beta ≤ (L_param : ℝ))
    (hd : 4 ≤ beta * (d : ℝ)) :
    ((1 + 2 * ((d + 2 * L_param - 1) / (2 * L_param)) : ℕ) : ℝ) ≤ beta * (d : ℝ) := by
  have hL_pos : (0 : ℝ) < (L_param : ℝ) := Nat.cast_pos.mpr hL
  have hdiv_le : (((d + 2 * L_param - 1) / (2 * L_param) : ℕ) : ℝ) ≤
      (d : ℝ) / (2 * (L_param : ℝ)) + 1 := by
    have hmul : ((d + 2 * L_param - 1) / (2 * L_param)) * (2 * L_param) ≤ d + 2 * L_param := by
      have := Nat.div_mul_le_self (d + 2 * L_param - 1) (2 * L_param)
      omega
    have hmul_r : (((d + 2 * L_param - 1) / (2 * L_param) : ℕ) : ℝ) * (2 * (L_param : ℝ)) ≤
        (d : ℝ) + 2 * (L_param : ℝ) := by exact_mod_cast hmul
    have h2L : (0 : ℝ) < 2 * (L_param : ℝ) := by linarith
    have hdiv : (((d + 2 * L_param - 1) / (2 * L_param) : ℕ) : ℝ) ≤
        ((d : ℝ) + 2 * (L_param : ℝ)) / (2 * (L_param : ℝ)) :=
      (le_div_iff₀ h2L).mpr hmul_r
    have hsplit : ((d : ℝ) + 2 * (L_param : ℝ)) / (2 * (L_param : ℝ)) =
        (d : ℝ) / (2 * (L_param : ℝ)) + 1 := by field_simp [ne_of_gt hL_pos]
    linarith
  have hd_over_L : (d : ℝ) / (L_param : ℝ) ≤ beta * (d : ℝ) / 10 := by
    rw [div_le_iff₀ hL_pos]
    have h1 : 10 ≤ beta * (L_param : ℝ) := by
      have := (div_le_iff₀ hbeta).mp hL_ge
      linarith
    have h2 : (d : ℝ) * 10 ≤ (d : ℝ) * (beta * (L_param : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d)
    linarith
  have hcast : ((1 + 2 * ((d + 2 * L_param - 1) / (2 * L_param)) : ℕ) : ℝ) =
      1 + 2 * (((d + 2 * L_param - 1) / (2 * L_param) : ℕ) : ℝ) := by
    push_cast; ring
  rw [hcast]
  have htwo : 2 * ((d : ℝ) / (2 * (L_param : ℝ)) + 1) = (d : ℝ) / (L_param : ℝ) + 2 := by
    field_simp [ne_of_gt hL_pos]
  linarith

end Conjectures.Erdos.P585

