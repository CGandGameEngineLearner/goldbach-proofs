import Mathlib
import Conjectures.SampleCompression.RankTwoIntervalPriority.Domains
import Conjectures.SampleCompression.RankTwoIntervalPriority.Priorities

namespace PairBasis

open Finset
open scoped Classical

variable {X : Type*} [DecidableEq X]


variable {A : Finset (Finset X)} {R e b : Finset X} {k : Finset X → Finset X}

/-- Restore the faces containing b, extending the interval with bottom e. -/
def restore (b e : Finset X) (k : Finset X → Finset X) (S : Finset X) : Finset X :=
  if b ⊆ S then e else k S

theorem Cone.restore (c : Cone A b R) (ha : Hereditary A) (low : e ⊆ b) (size : e.card ≤ 2)
    (h : Intervals (avoid A b) k)
    (agree : ∀ S ∈ avoid A b, k S = e ↔ e ⊆ S ∧ S ⊆ R) :
    Intervals A (PairBasis.restore b e k) := by
  have spec : ∀ S ∈ A, PairBasis.restore b e k S = e ↔ e ⊆ S ∧ S ⊆ R := by
    intro S hs
    by_cases hb : b ⊆ S
    · rw [PairBasis.restore, ite_eq_left hb]
      exact iff_of_true rfl ⟨low.trans hb, c.greatest S hs hb⟩
    · rw [PairBasis.restore, ite_eq_right hb]
      exact agree S (mem_avoid.mpr ⟨hs, hb⟩)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro S hs
    by_cases hb : b ⊆ S
    · rw [PairBasis.restore, ite_eq_left hb]
      exact low.trans hb
    · rw [PairBasis.restore, ite_eq_right hb]
      exact h.sub S (mem_avoid.mpr ⟨hs, hb⟩)
  · intro S hs T ht ts
    by_cases hb : b ⊆ S
    · rw [PairBasis.restore, ite_eq_left hb] at ht
      rw [PairBasis.restore, PairBasis.restore, ite_eq_left hb]
      split
      · rfl
      · next miss =>
        have tr := ts.trans (c.greatest S hs hb)
        have t : T ∈ avoid A b := mem_avoid.mpr ⟨ha S hs T ts, miss⟩
        exact (agree T t).mpr ⟨ht, tr⟩
    · have miss : ¬ b ⊆ T := fun sub => hb (sub.trans ts)
      rw [PairBasis.restore, ite_eq_right hb] at ht
      rw [PairBasis.restore, PairBasis.restore, ite_eq_right hb, ite_eq_right miss]
      exact h.keep S (mem_avoid.mpr ⟨hs, hb⟩) T ht ts
  · intro S hs
    rw [PairBasis.restore]
    split
    · exact size
    · next hb => exact h.size S (mem_avoid.mpr ⟨hs, hb⟩)
  · intro S hs
    by_cases win : PairBasis.restore b e k S = e
    · refine ⟨R, c.mem, ?_, ?_⟩
      · rw [win, PairBasis.restore, ite_eq_left c.sub]
      · intro U hu eq
        exact ((spec U hu).mp (eq.trans win)).2
    · have no : ∀ U, PairBasis.restore b e k U ≠ e → ¬ b ⊆ U :=
        fun U ne hb => ne (ite_eq_left hb)
      have hb := no S win
      obtain ⟨T, ht, eq, mx⟩ := h.top S (mem_avoid.mpr ⟨hs, hb⟩)
      obtain ⟨ht, miss⟩ := mem_avoid.mp ht
      refine ⟨T, ht, ?_, ?_⟩
      · rwa [PairBasis.restore, PairBasis.restore, ite_eq_right miss, ite_eq_right hb]
      · intro U hu same
        have n := no U (fun w => win (same.symm.trans w))
        rw [PairBasis.restore, PairBasis.restore, ite_eq_right n, ite_eq_right hb] at same
        exact mx U (mem_avoid.mpr ⟨hu, n⟩) same

theorem Cone.newCell (c : Cone A e R) (ha : Hereditary A)
    (size : e.card ≤ 2) (h : Intervals (avoid A e) k) :
    Intervals A (PairBasis.restore e e k) := by
  refine c.restore ha (Subset.refl _) size h ?_
  intro S hs
  have miss := (mem_avoid.mp hs).2
  exact iff_of_false (fun eq => miss (eq ▸ h.sub S hs)) (fun t => miss t.1)

def Single (A : Finset (Finset X)) (k : Finset X → Finset X) : Prop :=
  Intervals A k ∧ ∀ S ∈ A, (k S).card ≤ 1

theorem Single.extend (h : Single (avoid A b) k)
    (hi : Intervals A (restore b e k)) (sz : e.card ≤ 1) :
    Single A (restore b e k) := by
  refine ⟨hi, ?_⟩
  intro S hs
  rw [restore]
  split
  · exact sz
  · next miss => exact h.2 _ (mem_avoid.mpr ⟨hs, miss⟩)

end PairBasis

namespace PairBasis

open Finset
open scoped Classical

variable {X : Type*} [DecidableEq X]


variable {A : Finset (Finset X)} {R : Finset X} {k : Finset X → Finset X}

omit [DecidableEq X] in
theorem Single.simplex (R : Finset X) : Single R.powerset (fun _ => ∅) := by
  refine ⟨⟨⟨fun S _ => empty_subset _, fun _ _ _ _ _ => rfl⟩, by simp, ?_⟩, by simp⟩
  exact fun _ _ => ⟨R, mem_powerset.mpr (Subset.refl _), rfl, fun U hu _ => mem_powerset.mp hu⟩

theorem Glued.closed (j : Glued A) : Hereditary A := fun _ hs _ sub => j.down hs sub

/-- Prescribe an arbitrary one-site partition of a terminal simplex. All extra
faces receive new winners, so the original fibers are unchanged. -/
theorem Glued.rooted (j : Glued A) (hr : R ∈ A) (base : Single R.powerset k) :
    ∃ f, Single A f ∧ ∀ S ∈ A, ∀ e ⊆ R, f S = e ↔ S ⊆ R ∧ k S = e := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases j.outside hr with sub | ⟨x, out, T, c⟩
    · have eq : A = R.powerset := by
        ext S
        rw [mem_powerset]
        exact ⟨sub S, j.down hr⟩
      exact ⟨k, eq.symm ▸ base, fun S hs _ _ => (and_iff_right (sub S hs)).symm⟩
    · have small : ({x} : Finset X).card ≤ 2 := by simp
      have keep : R ∈ avoid A {x} := mem_avoid.mpr ⟨hr, mt singleton_subset_iff.mp out⟩
      obtain ⟨f, ok, prev⟩ := ih _ c.smaller (j.cut small c.mem c.greatest) keep
      refine ⟨_, ok.extend (c.newCell j.closed small ok.1) (by simp), ?_⟩
      intro S hs e er
      rw [restore]
      split
      · next hx =>
        exact iff_of_false
          (fun eq => out (singleton_subset_iff.mp (eq.symm ▸ er)))
          (fun sub => out (singleton_subset_iff.mp (hx.trans sub.1)))
      · next hx => exact prev S (mem_avoid.mpr ⟨hs, hx⟩) e er

theorem Glued.single (j : Glued A) : ∃ k, Single A k := by
  by_cases ne : A.Nonempty
  · obtain ⟨S, hs⟩ := ne
    obtain ⟨f, ok, _⟩ := j.rooted (j.down hs (empty_subset _)) (Single.simplex _)
    exact ⟨f, ok⟩
  · rw [not_nonempty_iff_eq_empty.mp ne]
    exact ⟨id, ⟨⟨by simp, by simp⟩, by simp, by simp⟩, by simp⟩

/-- A singleton can be given exactly the interval ending at any prescribed face. -/
theorem Glued.rootAt (j : Glued A) (hr : R ∈ A) {y : X} (hy : y ∈ R) :
    ∃ f, Single A f ∧ ∀ S ∈ A, f S = {y} ↔ {y} ⊆ S ∧ S ⊆ R := by
  have c : Cone R.powerset {y} R :=
    ⟨mem_powerset.mpr (Subset.refl _), singleton_subset_iff.mpr hy,
      fun S hs _ => mem_powerset.mp hs⟩
  have base : Single (avoid R.powerset {y}) (fun _ => ∅) := by
    have eq : avoid R.powerset {y} = (R.erase y).powerset := by
      ext S
      simp only [mem_powerset, mem_avoid, singleton_subset_iff, subset_erase]
    rw [eq]
    exact .simplex _
  have ok := base.extend (c.newCell (Glued.simplex _).closed (by simp) base.1) (by simp)
  obtain ⟨f, good, fix⟩ := j.rooted hr ok
  refine ⟨f, good, ?_⟩
  intro S hs
  rw [fix S hs _ c.sub, restore]
  by_cases mem : {y} ⊆ S <;> simp [mem]

end PairBasis

namespace PairBasis

open Finset
open scoped Classical

variable {X : Type*} [DecidableEq X]


variable {A : Finset (Finset X)} {R e : Finset X}

/-- When adding a free edge xy back, extend just the y-interval. This gives a
one-site partition even if no simplicial vertex survives. -/
theorem Cone.edge {x y : X} (c : Cone A {x, y} R) (ne : x ≠ y)
    (h : Hereditary A) (g : Glued (avoid A {x, y})) : ∃ k, Single A k := by
  have sub : {y} ⊆ ({x, y} : Finset X) := subset_insert _ _
  have hy := singleton_subset_iff.mp (sub.trans c.sub)
  have T : R.erase x ∈ avoid A {x, y} :=
    mem_avoid.mpr ⟨h R c.mem _ (erase_subset _ _), fun s => notMem_erase _ _ (s (mem_insert_self _ _))⟩
  obtain ⟨f, ok, spec⟩ := g.rootAt T (mem_erase.mpr ⟨ne.symm, hy⟩)
  refine ⟨_, ok.extend (c.restore h sub (by simp) ok.1 ?_) (by simp)⟩
  intro S hs
  rw [spec _ hs]
  constructor
  · exact fun t => ⟨t.1, t.2.trans (erase_subset _ _)⟩
  · intro t
    have miss : x ∉ S := fun hx => (mem_avoid.mp hs).2 (insert_subset_iff.mpr ⟨hx, t.1⟩)
    exact ⟨t.1, subset_erase.mpr ⟨t.2, miss⟩⟩

theorem Cone.attachSmall (c : Cone A e R) (h : Hereditary A)
    (g : Glued (avoid A e)) (sm : e.card ≤ 1) : Glued A := by
  rcases (show e.card = 0 ∨ e.card = 1 by omega) with z | one
  · have eq : A = R.powerset := by
      ext S
      rw [mem_powerset]
      exact ⟨fun hs => c.greatest S hs (by rw [card_eq_zero.mp z]; exact empty_subset _),
        h R c.mem S⟩
    rw [eq]
    exact .simplex _
  · obtain ⟨x, rfl⟩ := card_eq_one.mp one
    exact c.attach h g

end PairBasis

namespace PairBasis

open Finset
open scoped Classical

variable {X : Type*} [DecidableEq X]


variable {A : Finset (Finset X)} {R e : Finset X}
  {k : Finset X → Finset X} {r : Finset X → ℕ}

/-- A priority order forces the first face to be free. -/
theorem Ranks.free (rank : Ranks A k r) (h : Hereditary A)
    (ok : Intervals A k) (ne : A.Nonempty) :
    ∃ e R, First A k e ∧ Cone A e R := by
  obtain ⟨e, he, mx⟩ := exists_min_image A r ne
  have first : First A k e := by
    refine ⟨he, ?_⟩
    intro S hs sub
    by_contra diff
    exact (mx _ (h S hs (k S) (ok.sub _ hs))).not_gt (rank S hs e sub diff)
  obtain ⟨R, hr, _, top⟩ := ok.top e he
  have eq := first.wins _ he (Subset.refl _)
  exact ⟨e, R, first, hr, top _ he rfl,
    fun S hs es => top S hs ((first.wins S hs es).trans eq.symm)⟩

omit [DecidableEq X] in
theorem Ranks.restrict (rank : Ranks A k r) {B : Finset (Finset X)}
    (sub : B ⊆ A) : Ranks B k r := fun S hs => rank S (sub hs)

omit [DecidableEq X] in
theorem First.size {d : ℕ} (first : First A k e)
    (bound : ∀ S ∈ A, (k S).card ≤ d) : e.card ≤ d := by
  have sz := bound e first.mem
  rwa [first.wins e first.mem (Subset.refl _)] at sz

/-- An ordered one-site partition gives a simplicial elimination. -/
theorem Single.glued (ok : Single A k) (h : Hereditary A)
    (rank : Ranks A k r) : Glued A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases ne : A.Nonempty
    · obtain ⟨e, R, first, c⟩ := rank.free h ok.1 ne
      have rest : Single (avoid A e) k :=
        ⟨ok.1.cut first, fun S hs => ok.2 S (mem_avoid.mp hs).1⟩
      have g := ih _ c.smaller rest (h.without e) (rank.restrict c.smaller.1)
      exact c.attachSmall h g (first.size ok.2)
    · rw [not_nonempty_iff_eq_empty.mp ne]
      exact .empty

def Universal (A : Finset (Finset X)) : Prop :=
  ∀ k, Intervals A k → ∃ r, Ranks A k r

theorem Universal.without (u : Universal A) (h : Hereditary A)
    (c : Cone A e R) (sm : e.card ≤ 2) : Universal (avoid A e) := by
  intro k ok
  obtain ⟨r, rank⟩ := u _ (c.newCell h sm ok)
  refine ⟨r, ?_⟩
  intro S hs
  have win := rank S (mem_avoid.mp hs).1
  rwa [restore, ite_eq_right (mem_avoid.mp hs).2] at win

theorem Universal.glued (u : Universal A) (h : Hereditary A)
    (ex : ∃ k, Intervals A k) : Glued A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases ne : A.Nonempty
    · obtain ⟨k, ok⟩ := ex
      obtain ⟨_, rank⟩ := u k ok
      obtain ⟨e, R, first, c⟩ := rank.free h ok ne
      have sz := first.size ok.size
      have g := ih _ c.smaller (u.without h c sz) (h.without e) ⟨k, ok.cut first⟩
      by_cases small : e.card ≤ 1
      · exact c.attachSmall h g small
      · obtain ⟨x, y, xy, rfl⟩ := card_eq_two.mp (show e.card = 2 by omega)
        obtain ⟨f, hf⟩ := c.edge xy h g
        obtain ⟨_, rf⟩ := u f hf.1
        exact hf.glued h rf
    · rw [not_nonempty_iff_eq_empty.mp ne]
      exact .empty

end PairBasis
