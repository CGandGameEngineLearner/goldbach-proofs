import Mathlib

/-!
Walks in a finite multigraph given by an edge map `E : A → Bool → S`,
cycle removal (shortening), connectivity, and the shortest short-walk
distance with a penalty `y` per zero-cost edge.
-/

namespace Conjectures.Bsd.UpperSsFlatsStampV3

open scoped Classical

noncomputable section

section Walks

variable {S A : Type} (E : A → Bool → S)

def wsrc (e : A × Bool) : S := E e.1 e.2

def wtgt (e : A × Bool) : S := E e.1 (!e.2)

def wend : S → List (A × Bool) → S
  | u, [] => u
  | _, e :: l => wend (wtgt E e) l

def WOk : S → List (A × Bool) → Prop
  | _, [] => True
  | u, e :: l => wsrc E e = u ∧ WOk (wtgt E e) l

theorem wend_nil (u : S) : wend E u [] = u := rfl

theorem wend_cons (u : S) (e : A × Bool) (l : List (A × Bool)) :
    wend E u (e :: l) = wend E (wtgt E e) l := rfl

theorem wok_nil (u : S) : WOk E u [] := trivial

theorem wok_cons (u : S) (e : A × Bool) (l : List (A × Bool)) :
    WOk E u (e :: l) ↔ wsrc E e = u ∧ WOk E (wtgt E e) l := Iff.rfl

theorem wend_append (u : S) (l₁ l₂ : List (A × Bool)) :
    wend E u (l₁ ++ l₂) = wend E (wend E u l₁) l₂ := by
  induction l₁ generalizing u with
  | nil => rfl
  | cons e l ih => exact ih _

theorem wok_append (u : S) (l₁ l₂ : List (A × Bool)) :
    WOk E u (l₁ ++ l₂) ↔ WOk E u l₁ ∧ WOk E (wend E u l₁) l₂ := by
  induction l₁ generalizing u with
  | nil => simp [wok_nil, wend_nil]
  | cons e l ih =>
    rw [List.cons_append, wok_cons, wok_cons, ih, wend_cons, and_assoc]

theorem wok_single (u : S) (e : A × Bool) : WOk E u [e] ↔ wsrc E e = u := by
  rw [wok_cons]; simp [wok_nil]

theorem wend_single (u : S) (e : A × Bool) : wend E u [e] = wtgt E e := rfl

def wflip (e : A × Bool) : A × Bool := (e.1, !e.2)

def wrev (l : List (A × Bool)) : List (A × Bool) := (l.map wflip).reverse

theorem wrev_cons (e : A × Bool) (l : List (A × Bool)) :
    wrev (e :: l) = wrev l ++ [wflip e] := by
  simp [wrev]

theorem wok_wrev (u : S) (l : List (A × Bool)) (h : WOk E u l) :
    WOk E (wend E u l) (wrev l) ∧ wend E (wend E u l) (wrev l) = u := by
  induction l generalizing u with
  | nil => exact ⟨trivial, rfl⟩
  | cons e l ih =>
    obtain ⟨h1, h2⟩ := h
    obtain ⟨ih1, ih2⟩ := ih _ h2
    rw [wend_cons, wrev_cons, wok_append, wend_append, ih2, wok_single, wend_single]
    refine ⟨⟨ih1, ?_⟩, ?_⟩
    · simp [wsrc, wtgt, wflip]
    · rw [← h1]; simp [wsrc, wtgt, wflip]

section Weights

variable {R : Type} [AddCommMonoid R]

def wsum (g : A → R) (l : List (A × Bool)) : R :=
  (l.map (fun e => g e.1)).sum

theorem wsum_nil (g : A → R) : wsum g ([] : List (A × Bool)) = 0 := by simp [wsum]

theorem wsum_append (g : A → R) (l₁ l₂ : List (A × Bool)) :
    wsum g (l₁ ++ l₂) = wsum g l₁ + wsum g l₂ := by
  simp [wsum]

theorem wsum_single (g : A → R) (e : A × Bool) : wsum g [e] = g e.1 := by
  simp [wsum]

theorem wsum_wrev (g : A → R) (l : List (A × Bool)) : wsum g (wrev l) = wsum g l := by
  simp [wsum, wrev, wflip, Function.comp_def]

end Weights

theorem wsum_le_sublist {R : Type} [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
    (g : A → R) (hg : ∀ a, 0 ≤ g a) {l₁ l₂ : List (A × Bool)} (h : l₁.Sublist l₂) :
    wsum g l₁ ≤ wsum g l₂ := by
  unfold wsum
  apply List.Sublist.sum_le_sum (h.map _)
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨e, -, rfl⟩ := hx
  exact hg _

theorem wsum_le_length (g : A → ℝ) (C : ℝ) (hg : ∀ a, g a ≤ C) (l : List (A × Bool)) :
    wsum g l ≤ l.length * C := by
  induction l with
  | nil => simp [wsum]
  | cons e l ih =>
    have : wsum g (e :: l) = g e.1 + wsum g l := by simp [wsum]
    rw [this]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    have := hg e.1
    nlinarith

theorem wsum_le_length_nat (g : A → ℕ) (C : ℕ) (hg : ∀ a, g a ≤ C) (l : List (A × Bool)) :
    wsum g l ≤ l.length * C := by
  induction l with
  | nil => simp [wsum]
  | cons e l ih =>
    have : wsum g (e :: l) = g e.1 + wsum g l := by simp [wsum]
    rw [this]
    simp only [List.length_cons]
    have := hg e.1
    nlinarith

/-- Cutting out a closed sub-walk. -/
theorem wcut (u : S) (l : List (A × Bool)) (hl : WOk E u l) (i j : ℕ) (hij : i < j)
    (hj : j ≤ l.length) (he : wend E u (l.take i) = wend E u (l.take j)) :
    (l.take i ++ l.drop j).Sublist l ∧ WOk E u (l.take i ++ l.drop j) ∧
      wend E u (l.take i ++ l.drop j) = wend E u l ∧
      (l.take i ++ l.drop j).length < l.length := by
  have htj : (l.take j).take i = l.take i := by
    rw [List.take_take]; congr 1; omega
  have hl' : WOk E u (l.take j ++ l.drop j) := by rw [List.take_append_drop]; exact hl
  rw [wok_append] at hl'
  have hti : WOk E u (l.take i) := by
    have h0 := hl'.1
    rw [← List.take_append_drop i (l.take j), wok_append, htj] at h0
    exact h0.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hs : (l.take i ++ l.drop j).Sublist (l.take j ++ l.drop j) :=
      (List.take_sublist_take_left hij.le).append (List.Sublist.refl _)
    rwa [List.take_append_drop] at hs
  · rw [wok_append, he]; exact ⟨hti, hl'.2⟩
  · rw [wend_append, he, ← wend_append, List.take_append_drop]
  · simp only [List.length_append, List.length_take, List.length_drop]
    omega

theorem wshort [Fintype S] (u : S) (l : List (A × Bool)) (hl : WOk E u l) :
    ∃ l' : List (A × Bool), l'.Sublist l ∧ WOk E u l' ∧ wend E u l' = wend E u l ∧
      l'.length < Fintype.card S := by
  suffices H : ∀ n, ∀ l : List (A × Bool), l.length = n → WOk E u l →
      ∃ l' : List (A × Bool), l'.Sublist l ∧ WOk E u l' ∧ wend E u l' = wend E u l ∧
        l'.length < Fintype.card S from H _ l rfl hl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hn hl
    by_cases hlt : l.length < Fintype.card S
    · exact ⟨l, List.Sublist.refl l, hl, rfl, hlt⟩
    · have hc : Fintype.card S < Fintype.card (Fin (l.length + 1)) := by
        simp only [Fintype.card_fin]; omega
      obtain ⟨i, j, hij, hfe⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun i : Fin (l.length + 1) => wend E u (l.take i.val)) hc
      have key : ∃ l₁ : List (A × Bool), l₁.Sublist l ∧ WOk E u l₁ ∧
          wend E u l₁ = wend E u l ∧ l₁.length < l.length := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
        · exact ⟨_, wcut E u l hl i j h (by omega) hfe⟩
        · exact ⟨_, wcut E u l hl j i h (by omega) hfe.symm⟩
      obtain ⟨l₁, hs₁, hok₁, he₁, hlen₁⟩ := key
      obtain ⟨l₂, hs₂, hok₂, he₂, hlen₂⟩ := ih l₁.length (by omega) l₁ rfl hok₁
      exact ⟨l₂, hs₂.trans hs₁, hok₂, he₂.trans he₁, hlen₂⟩

/-- Connectivity through positive-cost edges gives positive walks. -/
theorem wconn (c : A → ℝ)
    (hconn : ∀ P : S → Prop, (∀ a : A, 0 < c a → (P (E a false) ↔ P (E a true))) →
      ∀ x y : S, P x → P y) (u v : S) :
    ∃ l : List (A × Bool), WOk E u l ∧ wend E u l = v ∧ ∀ e ∈ l, 0 < c e.1 := by
  refine hconn (fun x => ∃ l : List (A × Bool), WOk E u l ∧ wend E u l = x ∧
    ∀ e ∈ l, 0 < c e.1) ?_ u v ⟨[], trivial, rfl, by simp⟩
  intro a ha
  constructor
  · rintro ⟨l, h1, h2, h3⟩
    refine ⟨l ++ [(a, false)], ?_, ?_, ?_⟩
    · rw [wok_append, h2, wok_single]; exact ⟨h1, rfl⟩
    · rw [wend_append, h2]; rfl
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact h3 e he
      · rw [List.mem_singleton] at he; subst he; exact ha
  · rintro ⟨l, h1, h2, h3⟩
    refine ⟨l ++ [(a, true)], ?_, ?_, ?_⟩
    · rw [wok_append, h2, wok_single]; exact ⟨h1, rfl⟩
    · rw [wend_append, h2]; rfl
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact h3 e he
      · rw [List.mem_singleton] at he; subst he; exact ha

end Walks

section Dist

variable {S A : Type} [Fintype S] [Fintype A] (E : A → Bool → S) (c : A → ℝ)

/-- Positive cost of a walk. -/
def wpos (l : List (A × Bool)) : ℝ := wsum c l

/-- Number of zero-cost steps of a walk. -/
def wzer (l : List (A × Bool)) : ℕ := wsum (fun a => if c a = 0 then 1 else 0) l

/-- Short walks from `u` to `v`. -/
def wopts (u v : S) : Finset (List (A × Bool)) :=
  (List.finite_length_lt (A × Bool) (Fintype.card S)).toFinset.filter
    (fun l => WOk E u l ∧ wend E u l = v)

theorem mem_wopts (u v : S) (l : List (A × Bool)) :
    l ∈ wopts E u v ↔ l.length < Fintype.card S ∧ WOk E u l ∧ wend E u l = v := by
  simp [wopts]

/-- Penalised value of a walk. -/
def wval (y : ℝ) (l : List (A × Bool)) : ℝ := wpos c l + y * (wzer c l : ℝ)

/-- Shortest short-walk distance. -/
def wdist (y : ℝ) (u v : S) : ℝ :=
  if h : (wopts E u v).Nonempty then (wopts E u v).inf' h (wval c y) else 0

theorem wpos_append (l₁ l₂ : List (A × Bool)) : wpos c (l₁ ++ l₂) = wpos c l₁ + wpos c l₂ :=
  wsum_append _ _ _

theorem wzer_append (l₁ l₂ : List (A × Bool)) : wzer c (l₁ ++ l₂) = wzer c l₁ + wzer c l₂ :=
  wsum_append _ _ _

theorem wval_append (y : ℝ) (l₁ l₂ : List (A × Bool)) :
    wval c y (l₁ ++ l₂) = wval c y l₁ + wval c y l₂ := by
  simp only [wval, wpos_append, wzer_append, Nat.cast_add]; ring

theorem wval_wrev (y : ℝ) (l : List (A × Bool)) : wval c y (wrev l) = wval c y l := by
  simp only [wval, wpos, wzer, wsum_wrev]

theorem wval_nonneg (hc : ∀ a, 0 ≤ c a) (y : ℝ) (hy : 0 ≤ y) (l : List (A × Bool)) :
    0 ≤ wval c y l := by
  unfold wval wpos
  have h1 : 0 ≤ wsum c l := by
    have := wsum_le_sublist c hc (List.nil_sublist l)
    simpa [wsum_nil] using this
  positivity

theorem wval_le_sublist (hc : ∀ a, 0 ≤ c a) (y : ℝ) (hy : 0 ≤ y) {l₁ l₂ : List (A × Bool)}
    (h : l₁.Sublist l₂) : wval c y l₁ ≤ wval c y l₂ := by
  unfold wval wpos wzer
  have h1 := wsum_le_sublist c hc h
  have h2 := wsum_le_sublist (fun a => if c a = 0 then 1 else 0) (fun a => Nat.zero_le _) h
  have h2' : ((wsum (fun a => if c a = 0 then 1 else 0) l₁ : ℕ) : ℝ) ≤
      ((wsum (fun a => if c a = 0 then 1 else 0) l₂ : ℕ) : ℝ) := by exact_mod_cast h2
  nlinarith

variable (hconn : ∀ P : S → Prop, (∀ a : A, 0 < c a → (P (E a false) ↔ P (E a true))) →
      ∀ x y : S, P x → P y)
include hconn

theorem wopts_pos (u v : S) :
    ∃ l ∈ wopts E u v, wzer c l = 0 := by
  obtain ⟨l, h1, h2, h3⟩ := wconn E c hconn u v
  obtain ⟨l', hs, hok, he, hlen⟩ := wshort E u l h1
  refine ⟨l', (mem_wopts E u v l').2 ⟨hlen, hok, he.trans h2⟩, ?_⟩
  have h3' : ∀ e ∈ l', 0 < c e.1 := fun e he => h3 e (hs.subset he)
  unfold wzer wsum
  apply List.sum_eq_zero
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨e, he, rfl⟩ := hx
  have := h3' e he
  simp [this.ne']

theorem wopts_ne (u v : S) : (wopts E u v).Nonempty := by
  obtain ⟨l, hl, -⟩ := wopts_pos E c hconn u v
  exact ⟨l, hl⟩

theorem wdist_eq (y : ℝ) (u v : S) :
    wdist E c y u v = (wopts E u v).inf' (wopts_ne E c hconn u v) (wval c y) := by
  unfold wdist; rw [dif_pos (wopts_ne E c hconn u v)]

theorem wdist_le (y : ℝ) (u v : S) (l : List (A × Bool)) (hl : l ∈ wopts E u v) :
    wdist E c y u v ≤ wval c y l := by
  rw [wdist_eq E c hconn]; exact Finset.inf'_le (wval c y) hl

theorem wdist_exists (y : ℝ) (u v : S) :
    ∃ l ∈ wopts E u v, wdist E c y u v = wval c y l := by
  rw [wdist_eq E c hconn]; exact Finset.exists_mem_eq_inf' (wopts_ne E c hconn u v) (wval c y)

theorem wdist_le_walk (hc : ∀ a, 0 ≤ c a) (y : ℝ) (hy : 0 ≤ y) (u : S)
    (l : List (A × Bool)) (hl : WOk E u l) :
    wdist E c y u (wend E u l) ≤ wval c y l := by
  obtain ⟨l', hs, hok, he, hlen⟩ := wshort E u l hl
  exact (wdist_le E c hconn y u _ l' ((mem_wopts E _ _ _).2 ⟨hlen, hok, he⟩)).trans
    (wval_le_sublist c hc y hy hs)

theorem wdist_nonneg (hc : ∀ a, 0 ≤ c a) (y : ℝ) (hy : 0 ≤ y) (u v : S) :
    0 ≤ wdist E c y u v := by
  obtain ⟨l, -, hl⟩ := wdist_exists E c hconn y u v
  rw [hl]; exact wval_nonneg c hc y hy l

theorem wdist_self (hc : ∀ a, 0 ≤ c a) (y : ℝ) (hy : 0 ≤ y) (u : S) :
    wdist E c y u u = 0 := by
  apply le_antisymm _ (wdist_nonneg E c hconn hc y hy u u)
  have := wdist_le_walk E c hconn hc y hy u [] trivial
  simpa [wval, wpos, wzer, wsum_nil, wend_nil] using this

theorem wdist_symm_le (hc : ∀ a, 0 ≤ c a) (y : ℝ) (hy : 0 ≤ y) (u v : S) :
    wdist E c y u v ≤ wdist E c y v u := by
  obtain ⟨l, hl, hd⟩ := wdist_exists E c hconn y v u
  rw [mem_wopts] at hl
  obtain ⟨-, hok, he⟩ := hl
  obtain ⟨h1, h2⟩ := wok_wrev E v l hok
  rw [he] at h1 h2
  have := wdist_le_walk E c hconn hc y hy u (wrev l) h1
  rw [h2, wval_wrev] at this
  rw [hd]; exact this

theorem wdist_triangle (hc : ∀ a, 0 ≤ c a) (y : ℝ) (hy : 0 ≤ y) (u v x : S) :
    wdist E c y u x ≤ wdist E c y u v + wdist E c y v x := by
  obtain ⟨l₁, hl₁, hd₁⟩ := wdist_exists E c hconn y u v
  obtain ⟨l₂, hl₂, hd₂⟩ := wdist_exists E c hconn y v x
  rw [mem_wopts] at hl₁ hl₂
  have hok : WOk E u (l₁ ++ l₂) := by
    rw [wok_append, hl₁.2.2]; exact ⟨hl₁.2.1, hl₂.2.1⟩
  have hend : wend E u (l₁ ++ l₂) = x := by
    rw [wend_append, hl₁.2.2, hl₂.2.2]
  have := wdist_le_walk E c hconn hc y hy u (l₁ ++ l₂) hok
  rw [hend, wval_append] at this
  rw [hd₁, hd₂]; exact this

theorem wdist_edge (hc : ∀ a, 0 ≤ c a) (y : ℝ) (hy : 0 ≤ y) (a : A) :
    wdist E c y (E a false) (E a true) ≤ if c a = 0 then y else c a := by
  have := wdist_le_walk E c hconn hc y hy (E a false) [(a, false)] ((wok_single E _ _).2 rfl)
  rw [wend_single] at this
  have hv : wval c y [(a, false)] = c a + y * (if c a = 0 then 1 else 0 : ℕ) := by
    simp [wval, wpos, wzer, wsum_single]
  rw [hv] at this
  change wdist E c y (E a false) (E a true) ≤ _ at this
  split_ifs with h
  · simpa [h] using this
  · simpa [h] using this

end Dist

end

end Conjectures.Bsd.UpperSsFlatsStampV3
