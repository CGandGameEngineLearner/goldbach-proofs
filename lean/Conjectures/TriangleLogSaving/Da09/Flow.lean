import Mathlib

open Finset
open scoped Classical

namespace Lad

-- Adapted from our DB03 flow proof for directed unit capacities.

variable {α V : Type}

private inductive Reach (E : Finset α) (l r : α → V) (s : V) (f : α → ℝ) : V → Prop
  | start : Reach E l r s f s
  | fw (e : α) (he : e ∈ E) (hf : f e ≠ 1) (prev : Reach E l r s f (l e)) :
      Reach E l r s f (r e)
  | bw (e : α) (he : e ∈ E) (hf : f e ≠ 0) (prev : Reach E l r s f (r e)) :
      Reach E l r s f (l e)

private def Good (E : Finset α) (l r : α → V) (s t : V) (f : α → ℝ) (k : ℕ)
    (U : Set V) (v : V) : Prop :=
  ∃ g : α → ℝ, (∀ e ∈ E, g e ∈ ({0,1} : Set ℝ)) ∧
    (∀ h : V → ℝ, ∑ e ∈ E, g e * (h (l e) - h (r e)) =
      k * (h s - h t) + (h s - h v)) ∧
    ∀ e ∈ E, g e ≠ f e → l e ∈ U ∧ r e ∈ U

private theorem extendFlow {E : Finset α} {l r : α → V} {s t : V} {f : α → ℝ} {k : ℕ}
    (e : α) (he : e ∈ E) (x y : V) (a : ℝ)
    (ha : f e + a ∈ ({0,1} : Set ℝ))
    (hd : ∀ h : V → ℝ, a * (h (l e) - h (r e)) = h x - h y)
    (hr : (l e = x ∧ r e = y) ∨ (r e = x ∧ l e = y))
    (ih : ∃ U : Set V, x ∈ U ∧ ∀ v ∈ U, Good E l r s t f k U v) :
    ∃ U : Set V, y ∈ U ∧ ∀ v ∈ U, Good E l r s t f k U v := by
  obtain ⟨U,hx,hU⟩ := ih
  by_cases hy : y ∈ U
  · exact ⟨U,hy,hU⟩
  refine ⟨insert y U, Set.mem_insert _ _, ?_⟩
  intro v hv
  rcases Set.mem_insert_iff.mp hv with rfl | hv
  · obtain ⟨g,hg,hg',hc⟩ := hU x hx
    have eq : g e = f e := by
      by_contra hn
      obtain ⟨hl,hr'⟩ := hc e he hn
      rcases hr with ⟨_,rfl⟩ | ⟨_,rfl⟩
      · exact hy hr'
      · exact hy hl
    refine ⟨fun i => g i + if i = e then a else 0, ?_, ?_, ?_⟩
    · intro i h
      by_cases h' : i = e
      · subst i
        simpa [eq] using ha
      · simpa [h'] using hg i h
    · intro h
      simp only [add_mul, sum_add_distrib, hg', ite_mul, zero_mul, sum_ite_eq', he,
        ite_true, hd]
      ring
    · intro i h ne
      by_cases h' : i = e
      · subst i
        rcases hr with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> simp [h1,h2,hx]
      · obtain ⟨h1,h2⟩ := hc i h (by simpa [h'] using ne)
        exact ⟨Set.mem_insert_of_mem _ h1, Set.mem_insert_of_mem _ h2⟩
  · obtain ⟨g,hg,hg',hc⟩ := hU v hv
    refine ⟨g,hg,hg',fun i h ne => ?_⟩
    obtain ⟨h1,h2⟩ := hc i h ne
    exact ⟨Set.mem_insert_of_mem _ h1, Set.mem_insert_of_mem _ h2⟩

private theorem flow {α V : Type} (E : Finset α) (l r : α → V) (s t : V) (hst : s ≠ t)
    (k : ℕ) (hc : ∀ U : Set V, s ∈ U → t ∉ U →
      k ≤ (E.filter fun e => l e ∈ U ∧ r e ∉ U).card) :
    ∃ f : α → ℝ, (∀ e ∈ E, f e ∈ ({0,1} : Set ℝ)) ∧
      ∀ h : V → ℝ, ∑ e ∈ E, f e * (h (l e) - h (r e)) = k * (h s - h t) := by
  have _ := hst
  induction k with
  | zero => exact ⟨fun _ => 0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨f,hf,hi⟩ := ih fun U hs ht => Nat.le_of_succ_le (hc U hs ht)
    let R : Set V := {v | Reach E l r s f v}
    have hs : s ∈ R := Reach.start
    have ht : t ∈ R := by
      by_contra hn
      let h : V → ℝ := fun x => if x ∈ R then 1 else 0
      have eq : ∑ e ∈ E, f e * (h (l e) - h (r e)) =
          ∑ e ∈ E.filter (fun e => l e ∈ R ∧ r e ∉ R), (1 : ℝ) := by
        rw [sum_filter]
        refine sum_congr rfl fun e he => ?_
        by_cases hl : l e ∈ R <;> by_cases hr : r e ∈ R
        · simp [h,hl,hr]
        · have h1 : f e = 1 := by
            by_contra ne
            exact hr (Reach.fw e he ne hl)
          simp [h,hl,hr,h1]
        · have h1 : f e = 0 := by
            by_contra ne
            exact hl (Reach.bw e he ne hr)
          simp [h,hl,hr,h1]
        · simp [h,hl,hr]
      rw [hi] at eq
      have eq' : k = (E.filter fun e => l e ∈ R ∧ r e ∉ R).card := by
        simpa [h, hs, hn] using eq
      exact Nat.not_succ_le_self k (eq'.symm ▸ hc R hs hn)
    have reach (v : V) (hv : Reach E l r s f v) :
        ∃ U : Set V, v ∈ U ∧ ∀ w ∈ U, Good E l r s t f k U w := by
      induction hv with
      | start =>
        refine ⟨{s}, rfl, ?_⟩
        intro w hw
        obtain rfl : w = s := hw
        exact ⟨f,hf,fun h => by simp [hi],fun _ _ ne => (ne rfl).elim⟩
      | fw e he h1 _ prev =>
        refine extendFlow e he (l e) (r e) 1 ?_ (by simp) (.inl ⟨rfl,rfl⟩) prev
        rcases hf e he with ha | ha
        · norm_num [ha]
        · exact (h1 ha).elim
      | bw e he h1 _ prev =>
        refine extendFlow e he (r e) (l e) (-1) ?_ (fun h => by ring) (.inr ⟨rfl,rfl⟩) prev
        rcases hf e he with ha | ha
        · exact (h1 ha).elim
        · change f e = 1 at ha
          norm_num [ha]
    obtain ⟨U,hU,hu⟩ := reach t ht
    obtain ⟨g,hg,hg',_⟩ := hu t hU
    refine ⟨g,hg,fun h => ?_⟩
    rw [hg', Nat.cast_succ, add_mul, one_mul]


private def vertex (r i p : ℕ) : ℕ × ℕ :=
  (i, if i = 0 ∨ i = r+1 then 0 else p)

private theorem directed (r : ℕ) (E : ℕ → Finset (ℕ × ℕ)) (k : ℕ)
    (hc : ∀ U : ℕ → Set ℕ, U 0 = Set.univ → U (r+1) = ∅ →
      k ≤ ∑ i ∈ Finset.range (r+1), ((E i).filter fun e => e.1 ∈ U i ∧ e.2 ∉ U (i+1)).card) :
    ∃ R : ℕ → Finset (ℕ × ℕ), (∀ i, R i ⊆ E i) ∧
      ∀ h : ℕ × ℕ → ℝ, (∑ i ∈ range (r+1), ∑ e ∈ R i,
        (h (vertex r i e.1) - h (vertex r (i+1) e.2))) =
        k * (h (0,0) - h (r+1,0)) := by
  let A := (range (r+1)).sigma E
  let l := fun a : Σ _ : ℕ, ℕ × ℕ => vertex r a.1 a.2.1
  let b := fun a : Σ _ : ℕ, ℕ × ℕ => vertex r (a.1+1) a.2.2
  have cut (S : Set (ℕ × ℕ)) (hs : (0,0) ∈ S) (ht : (r+1,0) ∉ S) :
      k ≤ (A.filter fun a => l a ∈ S ∧ b a ∉ S).card := by
    let U := fun i => {p | vertex r i p ∈ S}
    refine (hc U (by ext; simp [U,vertex,hs]) (by ext; simp [U,vertex,ht])).trans ?_
    have cnt {β : Type} (s : Finset β) (P : β → Prop) [DecidablePred P] :
        (s.filter P).card = ∑ x ∈ s, if P x then 1 else 0 := by simp
    simp only [cnt, A, sum_sigma, l, b, U, Set.mem_ofPred_eq]
    exact le_rfl
  obtain ⟨f,hf,hg⟩ := flow A l b (0,0) (r+1,0) (by simp) k cut
  refine ⟨fun i => (E i).filter fun e => f ⟨i,e⟩ = 1, fun i => filter_subset _ _, fun h => ?_⟩
  rw [← hg, show A = (range (r+1)).sigma E from rfl, sum_sigma]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_filter]
  refine sum_congr rfl fun e he => ?_
  rcases hf ⟨i,e⟩ (mem_sigma.mpr ⟨hi,he⟩) with hz | ho
  · simp [hz]
  · change f ⟨i,e⟩ = 1 at ho
    simp [ho,l,b]

theorem layers (r : ℕ) (E : ℕ → Finset (ℕ × ℕ)) (k : ℕ)
    (hc : ∀ U : ℕ → Set ℕ, U 0 = Set.univ → U (r+1) = ∅ →
      k ≤ ∑ i ∈ Finset.range (r+1), ((E i).filter fun e => e.1 ∈ U i ∧ e.2 ∉ U (i+1)).card) :
    ∃ R : ℕ → Finset (ℕ × ℕ), (∀ i ≤ r, R i ⊆ E i ∧ (R i).card = k) ∧
      ∀ i < r, ∀ p : ℕ, ((R i).filter fun e => e.2 = p).card =
        ((R (i+1)).filter fun e => e.1 = p).card := by
  obtain ⟨R,hr,hh⟩ := directed r E k hc
  refine ⟨R,fun i hi => ⟨hr i,?_⟩,?_⟩
  · let h := fun x : ℕ × ℕ => if x.1 ≤ i then (1 : ℝ) else 0
    have step (j a b : ℕ) : h (vertex r j a) - h (vertex r (j+1) b) =
        if j = i then 1 else 0 := by
      simp only [h,vertex]
      split_ifs <;> first | omega | norm_num
    have H := hh h
    simp only [step] at H
    simp [h, show ¬r+1 ≤ i by omega, mem_range, hi] at H
    exact H
  · intro i hi p
    let h := fun x : ℕ × ℕ => if x.1 = i+1 ∧ x.2 = p then (1 : ℝ) else 0
    have step (j a : ℕ) : h (vertex r j a) =
        if j = i+1 then (if a = p then 1 else 0) else 0 := by
      by_cases he : j = i+1
      · subst j
        simp [h,vertex,show i ≠ r by omega]
      · simp [h,vertex,he]
    have H := hh h
    simp only [sum_sub_distrib, step, Nat.succ.injEq] at H
    symm
    simpa [h, show r ≠ i by omega, mem_range, hi, hi.le, sub_eq_zero] using H

end Lad
