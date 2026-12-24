import Mathlib

/-!
# Task L-center-manuscripts-local-effective-depth

Source of the statement: Taoyu Zhu, Hilbert tenth problem in two variables: number fields and
finitely generated subrings, Section 2. The proof below uses only Mathlib.

Steps of the proof. The function `d` searches with `Nat.rfind` for the least depth `n` such
that the test accepts all words of length `n` with letters below `q`. The list of these words
is primitive recursive in `n`, and the test of all entries of the list is a recursion on the
index, so the search is a `Partrec` function. If the search has a result, then each branch has
an accepted initial segment of that length. For the converse we use the lemma of Koenig for a
tree with a finite number of children at each node. A node is good if all words of some fixed
length below it are accepted. If all children of a node are good, then the node is good,
because the test is monotone. If the root is not good, then we choose a child that is not
good at each step. This gives a branch with no accepted initial segment, which contradicts
the hypothesis. Thus the root is good, and the search stops.
-/

namespace LocalEffectiveDepthAux

/-- All words of length `n` with letters below `q`. -/
def words (q : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (words q n).flatMap (fun w => (List.range q).map (fun j => j :: w))

theorem mem_words (q : ℕ) : ∀ (n : ℕ) (w : List ℕ),
    w ∈ words q n ↔ w.length = n ∧ ∀ j ∈ w, j < q
  | 0, w => by
    simp only [words, List.mem_singleton]
    constructor
    · rintro rfl
      simp
    · rintro ⟨h, _⟩
      exact List.length_eq_zero_iff.mp h
  | n + 1, w => by
    simp only [words, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨v, hv, j, hj, rfl⟩
      obtain ⟨h1, h2⟩ := (mem_words q n v).mp hv
      refine ⟨by simp [h1], ?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hj
      · exact h2 k hk
    · rintro ⟨h1, h2⟩
      cases w with
      | nil => simp at h1
      | cons j v =>
        exact ⟨v, (mem_words q n v).mpr ⟨by simpa using h1,
          fun k hk => h2 k (List.mem_cons_of_mem _ hk)⟩, j, h2 j List.mem_cons_self, rfl⟩

theorem words_primrec (q : ℕ) : Primrec (words q) := by
  have hstep : Primrec₂ (fun (_ : ℕ) (L : List (List ℕ)) =>
      L.flatMap (fun w => (List.range q).map (fun j => j :: w))) := by
    refine Primrec.list_flatMap Primrec.snd ?_
    refine Primrec.list_map (Primrec.const (List.range q)) ?_
    exact Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)
  refine (Primrec.nat_rec₁ [[]] hstep).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    show (Nat.rec (motive := fun _ => List (List ℕ)) [[]] (fun (_ : ℕ) (L : List (List ℕ)) =>
      L.flatMap (fun w => (List.range q).map (fun j => j :: w))) k).flatMap _ = _
    rw [ih]
    rfl

/-- The test of all entries of a list, written as a recursion on the index. -/
theorem rec_all (P : List ℕ → Bool) (L : List (List ℕ)) : ∀ m : ℕ,
    (Nat.rec (motive := fun _ => Bool) true (fun k acc => acc && P ((L[k]?).getD [])) m = true) ↔
      ∀ k < m, P ((L[k]?).getD []) = true
  | 0 => by simp
  | m + 1 => by
    show ((Nat.rec (motive := fun _ => Bool) true
      (fun k acc => acc && P ((L[k]?).getD [])) m) && P ((L[m]?).getD [])) = true ↔ _
    rw [Bool.and_eq_true, rec_all P L m]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
      · exact h1 k h
      · exact h2
    · intro h
      exact ⟨fun k hk => h k (Nat.lt_succ_of_lt hk), h m (Nat.lt_succ_self m)⟩

/-- The test: all words of length `n` are accepted. -/
def chk {ι : Type} (q : ℕ) (P : ι → List ℕ → Bool) (i : ι) (n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun k acc => acc && P i (((words q n)[k]?).getD [])) (words q n).length

theorem chk_iff {ι : Type} (q : ℕ) (P : ι → List ℕ → Bool) (i : ι) (n : ℕ) :
    chk q P i n = true ↔ ∀ w : List ℕ, w.length = n → (∀ j ∈ w, j < q) → P i w = true := by
  unfold chk
  rw [rec_all (P i) (words q n)]
  constructor
  · intro h w hlen hlt
    have hmem : w ∈ words q n := (mem_words q n w).mpr ⟨hlen, hlt⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hmem
    have h3 := h k hk
    rw [List.getElem?_eq_getElem hk] at h3
    exact h3
  · intro h k hk
    have hmem : (words q n)[k] ∈ words q n := List.getElem_mem hk
    obtain ⟨h1, h2⟩ := (mem_words q n _).mp hmem
    rw [List.getElem?_eq_getElem hk]
    exact h _ h1 h2

theorem chk_computable {ι : Type} [Primcodable ι] (q : ℕ) (P : ι → List ℕ → Bool)
    (hP : Computable₂ P) : Computable₂ (chk q P) := by
  have hw : Computable (fun p : ι × ℕ => words q p.2) :=
    (words_primrec q).to_comp.comp Computable.snd
  have h1 : Computable (fun x : (ι × ℕ) × (ℕ × Bool) => ((words q x.1.2)[x.2.1]?).getD []) :=
    Computable.option_getD
      (Computable.list_getElem?.comp (hw.comp Computable.fst)
        (Computable.fst.comp Computable.snd))
      (Computable.const [])
  have h2 : Computable (fun x : (ι × ℕ) × (ℕ × Bool) =>
      P x.1.1 (((words q x.1.2)[x.2.1]?).getD [])) :=
    hP.comp (Computable.fst.comp Computable.fst) h1
  have hh : Computable₂ (fun (p : ι × ℕ) (ka : ℕ × Bool) =>
      ka.2 && P p.1 (((words q p.2)[ka.1]?).getD [])) :=
    Primrec.and.to_comp.comp (Computable.snd.comp Computable.snd) h2
  exact Computable.nat_rec (Computable.list_length.comp hw) (Computable.const true) hh

/-- A node is good if a uniform depth below it is accepted. -/
def Good (q : ℕ) (P : List ℕ → Bool) (u : List ℕ) : Prop :=
  ∃ n, ∀ w : List ℕ, w.length = n → (∀ j ∈ w, j < q) → P (u ++ w) = true

theorem good_step (q : ℕ) (P : List ℕ → Bool)
    (hmono : ∀ u v, P u = true → P (u ++ v) = true) (u : List ℕ)
    (h : ∀ j, j < q → Good q P (u ++ [j])) : Good q P u := by
  classical
  choose N hN using h
  refine ⟨(Finset.range q).sup (fun j => if hj : j < q then N j hj else 0) + 1, ?_⟩
  intro w hlen hlt
  cases w with
  | nil => simp at hlen
  | cons j v =>
    have hj : j < q := hlt j List.mem_cons_self
    have hNle : N j hj ≤ (Finset.range q).sup (fun j => if hj : j < q then N j hj else 0) := by
      have h0 := Finset.le_sup (f := fun j => if hj : j < q then N j hj else 0)
        (Finset.mem_range.mpr hj)
      simpa [hj] using h0
    have hvlen : v.length = (Finset.range q).sup (fun j => if hj : j < q then N j hj else 0) := by
      simpa using hlen
    have h1 : P (u ++ [j] ++ v.take (N j hj)) = true := by
      apply hN j hj
      · rw [List.length_take, hvlen]
        exact min_eq_left hNle
      · intro k hk
        exact hlt k (List.mem_cons_of_mem _ (List.mem_of_mem_take hk))
    have h2 := hmono _ (v.drop (N j hj)) h1
    rw [List.append_assoc (u ++ [j]), List.take_append_drop] at h2
    rw [List.append_cons]
    exact h2

/-- The nodes of the chosen branch. -/
def node (nxt : List ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => node nxt n ++ [nxt (node nxt n)]

/-- The lemma of Koenig for words over a finite alphabet, with a monotone acceptance test. -/
theorem compact (q : ℕ) (P : List ℕ → Bool) (hmono : ∀ u v, P u = true → P (u ++ v) = true)
    (hbr : ∀ x : ℕ → ℕ, (∀ j, x j < q) → ∃ n, P ((List.range n).map x) = true) :
    ∃ n, ∀ w : List ℕ, w.length = n → (∀ j ∈ w, j < q) → P w = true := by
  classical
  by_contra hno
  have hng : ¬ Good q P [] := by
    rintro ⟨n, hn⟩
    exact hno ⟨n, fun w hw hlt => by simpa using hn w hw hlt⟩
  have hex : ∀ u : List ℕ, ∃ j, ¬ Good q P u → (j < q ∧ ¬ Good q P (u ++ [j])) := by
    intro u
    by_cases hu : Good q P u
    · exact ⟨0, fun h => absurd hu h⟩
    · have : ∃ j, j < q ∧ ¬ Good q P (u ++ [j]) := by
        by_contra h
        push Not at h
        exact hu (good_step q P hmono u h)
      obtain ⟨j, hj⟩ := this
      exact ⟨j, fun _ => hj⟩
  choose nxt hnxt using hex
  have hnode : ∀ n, ¬ Good q P (node nxt n) := by
    intro n
    induction n with
    | zero => exact hng
    | succ k ih => exact (hnxt _ ih).2
  have hx : ∀ j, nxt (node nxt j) < q := fun j => (hnxt _ (hnode j)).1
  have hpre : ∀ n, (List.range n).map (fun k => nxt (node nxt k)) = node nxt n := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.map_append, ih]
      rfl
  obtain ⟨n, hn⟩ := hbr (fun k => nxt (node nxt k)) hx
  rw [hpre n] at hn
  refine hnode n ⟨0, fun w hw _ => ?_⟩
  have hw0 : w = [] := List.length_eq_zero_iff.mp hw
  rw [hw0, List.append_nil]
  exact hn

end LocalEffectiveDepthAux

theorem Conjectures.CenterManuscripts.LocalEffectiveDepth : (by
  classical
  exact let pre := fun (x : ℕ → ℕ) (n : ℕ) => (List.range n).map x; let branch := fun (q : ℕ) (x : ℕ → ℕ) => ∀ j, x j < q; ∀ (q : ℕ) (r : ℕ × List ℕ → Bool), 0 < q → Computable r → (∀ i u v, r (i,u) = true → r (i,u ++ v) = true) → ∃ d : ℕ →. ℕ, Partrec d ∧ ∀ i, ((d i).Dom ↔ (∀ x, branch q x → ∃ n, r (i,pre x n) = true)) ∧ ∀ n ∈ d i, ∀ w : List ℕ, w.length = n → (∀ j ∈ w, j < q) → r (i,w) = true) := by
  classical
  intro pre branch q r _ hr hmono
  have hP : Computable₂ (fun (i : ℕ) (w : List ℕ) => r (i, w)) :=
    hr.comp (Computable.fst.pair Computable.snd)
  have hchk := LocalEffectiveDepthAux.chk_computable q (fun (i : ℕ) (w : List ℕ) => r (i, w)) hP
  refine ⟨fun i => Nat.rfind (fun n => Part.some
    (LocalEffectiveDepthAux.chk q (fun (i : ℕ) (w : List ℕ) => r (i, w)) i n)), ?_, ?_⟩
  · exact Partrec.rfind hchk.partrec₂
  · intro i
    constructor
    · constructor
      · intro hd x hx
        obtain ⟨n, hn, _⟩ := Nat.rfind_dom.mp hd
        have hn' : LocalEffectiveDepthAux.chk q (fun (i : ℕ) (w : List ℕ) => r (i, w)) i n
            = true := (Part.mem_some_iff.mp hn).symm
        refine ⟨n, (LocalEffectiveDepthAux.chk_iff q _ i n).mp hn' (pre x n) (by simp [pre]) ?_⟩
        intro j hj
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hj
        exact hx k
      · intro h
        obtain ⟨n, hn⟩ := LocalEffectiveDepthAux.compact q (fun w => r (i, w))
          (fun u v => hmono i u v) h
        refine Nat.rfind_dom.mpr ⟨n, Part.mem_some_iff.mpr ?_, fun _ => trivial⟩
        exact ((LocalEffectiveDepthAux.chk_iff q (fun (i : ℕ) (w : List ℕ) => r (i, w)) i n).mpr
          hn).symm
    · intro n hn w hlen hlt
      have h1 := Nat.rfind_spec hn
      exact (LocalEffectiveDepthAux.chk_iff q (fun (i : ℕ) (w : List ℕ) => r (i, w)) i n).mp
        (Part.mem_some_iff.mp h1).symm w hlen hlt
