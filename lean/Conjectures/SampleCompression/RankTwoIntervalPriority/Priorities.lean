import Mathlib
import Conjectures.SampleCompression.RankTwoIntervalPriority.Domains

namespace PairBasis

open Finset
open scoped Classical

variable {X : Type*} [DecidableEq X]

variable {A : Finset (Finset X)} {e R : Finset X}

theorem avoid_two (R : Finset X) (a b : X) :
    avoid R.powerset {a, b} = (R.erase a).powerset ∪ (R.erase b).powerset := by
  ext T
  simp only [mem_avoid, mem_powerset, mem_union, insert_subset_iff, singleton_subset_iff,
    subset_erase]
  tauto

theorem joined_small (R : Finset X) (h : e.card ≤ 2) : Glued (avoid R.powerset e) := by
  have h' : e.card = 0 ∨ e.card = 1 ∨ e.card = 2 := by omega
  rcases h' with h0 | h1 | h2
  · have empty : avoid R.powerset e = ∅ := by
      rw [card_eq_zero.mp h0]
      ext
      simp [mem_avoid]
    rw [empty]
    exact .empty
  · obtain ⟨x, rfl⟩ := card_eq_one.mp h1
    rw [show ({x} : Finset X) = {x, x} by simp, avoid_two, union_idempotent]
    exact .simplex _
  · obtain ⟨a, b, _, rfl⟩ := card_eq_two.mp h2
    rw [avoid_two]
    refine .glue (.simplex _) (.simplex _)
      (R := R.erase a ∩ R.erase b) (mem_powerset.mpr inter_subset_left)
      (mem_powerset.mpr inter_subset_right) ?_
    intro U hU V hV x hu hv
    exact mem_inter.mpr ⟨mem_powerset.mp hU hu, mem_powerset.mp hV hv⟩

/-- Deleting a lower endpoint of size at most two in just one maximal face
leaves a new union glued along simplices. -/
theorem Glued.cut (h : Glued A) (he : e.card ≤ 2) (hR : R ∈ A)
    (hmax : ∀ S ∈ A, e ⊆ S → S ⊆ R) : Glued (avoid A e) := by
  have hI : Interface (avoid R.powerset e) A R e := by
    refine ⟨hR, hmax, ?_, fun T hT hne => mem_avoid.mpr ⟨mem_powerset.mpr hT, hne⟩⟩
    exact fun U hU _ _ _ hx _ => mem_powerset.mp (mem_avoid.mp hU).1 hx
  have ha := h.reattach (joined_small R he) hI
  have sub : avoid R.powerset e ⊆ avoid A e := by
    intro T hT
    obtain ⟨hT, hne⟩ := mem_avoid.mp hT
    exact mem_avoid.mpr ⟨h.down hR (mem_powerset.mp hT), hne⟩
  rwa [union_eq_right.mpr sub] at ha

end PairBasis

namespace PairBasis

open Finset
open scoped Classical

variable {X : Type*} [DecidableEq X]

variable {A B : Finset (Finset X)} {k : Finset X → Finset X}
  {R e : Finset X}

/-- Retaining the selected sites and deleting other sites preserves the choice. -/
structure Stable (A : Finset (Finset X)) (k : Finset X → Finset X) : Prop where
  sub : ∀ S ∈ A, k S ⊆ S
  keep : ∀ S ∈ A, ∀ T, k S ⊆ T → T ⊆ S → k T = k S

omit [DecidableEq X] in
theorem Stable.restrict (h : Stable A k) (s : B ⊆ A) : Stable B k :=
  ⟨fun S hS => h.sub S (s hS), fun S hS => h.keep S (s hS)⟩

/-- A choice that wins everywhere it is still available. -/
structure First (A : Finset (Finset X)) (k : Finset X → Finset X) (e : Finset X) :
    Prop where
  mem : e ∈ A
  wins : ∀ S ∈ A, e ⊆ S → k S = e

theorem First.extend (h : First A k e) (sep : Separated A B R)
    (outside : ¬ e ⊆ R) : First (A ∪ B) k e := by
  refine ⟨mem_union_left _ h.mem, ?_⟩
  intro S hS hs
  rcases mem_union.mp hS with hS | hS
  · exact h.wins S hS hs
  · exact (outside (fun x hx => sep e h.mem S hS x hx (hs hx))).elim

theorem First.combine (h : First A k e) (g : First B k e) : First (A ∪ B) k e :=
  ⟨mem_union_left _ h.mem, fun S hS =>
    (mem_union.mp hS).elim (h.wins S) (g.wins S)⟩

end PairBasis

namespace PairBasis

open Finset
open scoped Classical

variable {X : Type*} [DecidableEq X]

variable {A : Finset (Finset X)} {k : Finset X → Finset X} {e : Finset X}

/-- Each choice has a single top face. Together with stability this says that
the nonempty fibers are intervals in the inclusion order. -/
structure Intervals (A : Finset (Finset X)) (k : Finset X → Finset X)
    : Prop extends Stable A k where
  size : ∀ S ∈ A, (k S).card ≤ 2
  top : ∀ S ∈ A, ∃ T ∈ A, k T = k S ∧ ∀ U ∈ A, k U = k S → U ⊆ T

def Ranks (A : Finset (Finset X)) (k : Finset X → Finset X)
    (r : Finset X → ℕ) : Prop :=
  ∀ S ∈ A, ∀ T ⊆ S, k S ≠ T → r (k S) < r T

theorem Intervals.cut (h : Intervals A k) (first : First A k e) :
    Intervals (avoid A e) k := by
  refine ⟨h.toStable.restrict (fun _ ht => (mem_avoid.mp ht).1),
    fun S hs => h.size S (mem_avoid.mp hs).1, ?_⟩
  intro S hs
  obtain ⟨hs, ne⟩ := mem_avoid.mp hs
  obtain ⟨T, ht, teq, maximal⟩ := h.top S hs
  have avoidT : ¬ e ⊆ T := by
    intro he
    have eq := teq.symm.trans (first.wins T ht he)
    exact ne (eq ▸ h.sub S hs)
  exact ⟨T, mem_avoid.mpr ⟨ht, avoidT⟩, teq,
    fun U hu => maximal U (mem_avoid.mp hu).1⟩

theorem ranks_step (h : Stable A k) (first : First A k e) {r : Finset X → ℕ}
    (hr : Ranks (avoid A e) k r) :
    Ranks A k (fun T => if T = e then 0 else r T + 1) := by
  intro S hs T ht ne
  by_cases he : e ⊆ S
  · have win := first.wins S hs he
    rw [win] at ne ⊢
    simp [ne.symm]
  · have ns : k S ≠ e := fun eq => he (eq ▸ h.sub S hs)
    have nt : T ≠ e := fun eq => he (eq ▸ ht)
    simp only [ite_eq_right ns, ite_eq_right nt]
    exact Nat.succ_lt_succ (hr S (mem_avoid.mpr ⟨hs, he⟩) T ht ne)

end PairBasis

namespace PairBasis

open Finset
open scoped Classical

variable {X : Type*} [DecidableEq X]

variable {A : Finset (Finset X)} {k : Finset X → Finset X}

/-- Turn union stability of each nonempty fiber into its unique maximal face. -/
theorem Stable.intervals (h : Stable A k) (size : ∀ S ∈ A, (k S).card ≤ 2)
    (combine : ∀ S ∈ A, ∀ T ∈ A, k S = k T → S ∪ T ∈ A ∧ k (S ∪ T) = k S) :
    Intervals A k := by
  refine ⟨h, size, ?_⟩
  intro S hs
  let F := A.filter (fun T => k T = k S)
  have ne : F.Nonempty := ⟨S, mem_filter.mpr ⟨hs, rfl⟩⟩
  obtain ⟨T, hT, top⟩ := exists_max_image F card ne
  obtain ⟨ht, eq⟩ := mem_filter.mp hT
  refine ⟨T, ht, eq, ?_⟩
  intro U hu hu'
  obtain ⟨mem, same⟩ := combine T ht U hu (eq.trans hu'.symm)
  have le := top (T ∪ U) (mem_filter.mpr ⟨mem, same.trans eq⟩)
  exact subset_union_right.trans (eq_of_subset_of_card_le subset_union_left le).ge

end PairBasis

namespace PairBasis

open Finset
open scoped Classical

variable {X : Type*} [DecidableEq X]


variable {A B : Finset (Finset X)} {k : Finset X → Finset X}

/-- Only those faces containing a query in B need to be queried. -/
def Upper (A B : Finset (Finset X)) : Prop :=
  ∀ S ∈ B, ∀ T ∈ A, S ⊆ T → T ∈ B

/-- Search the decomposition for an active winner, skipping subtrees with no queries. -/
theorem Glued.findActive (j : Glued A) (up : Upper A B) (st : Stable B k)
    (live : ∀ S ∈ B, k S ∈ B) :
    (∃ e ∈ B, First A k e) ∨ (∀ S ∈ A, S ∉ B) := by
  induction j with
  | empty => right; simp
  | simplex K =>
    have hK : K ∈ K.powerset := mem_powerset.mpr (Subset.refl _)
    by_cases act : K ∈ B
    · exact .inl ⟨k K, live _ act, mem_powerset.mpr (st.sub K act),
        fun S hS he => st.keep K act S he (mem_powerset.mp hS)⟩
    · exact .inr fun S hS h => act (up S h K hK (mem_powerset.mp hS))
  | @glue A C R _ _ ha hc sep ih ig =>
    specialize ih (fun S hs T ht => up S hs T (mem_union_left C ht))
    specialize ig (fun S hs T ht => up S hs T (mem_union_right A ht))
    rcases ih with ⟨e, he, a⟩ | left
    · by_cases x : e ⊆ R
      · have hit := up e he R (mem_union_left _ ha) x
        rcases ig with ⟨f, hf, c⟩ | miss
        · by_cases y : f ⊆ R
          · have eq := (a.wins R ha x).symm.trans (c.wins R hc y)
            subst f
            exact .inl ⟨e, he, a.combine c⟩
          · rw [union_comm]
            exact .inl ⟨f, hf, c.extend sep.symm y⟩
        · exact (miss R hc hit).elim
      · exact .inl ⟨e, he, a.extend sep x⟩
    · rcases ig with ⟨f, hf, c⟩ | right
      · rw [union_comm]
        exact .inl ⟨f, hf, c.extend sep.symm
          (fun y => left R ha (up f hf R (mem_union_left _ ha) y))⟩
      · exact .inr fun S hS => (mem_union.mp hS).elim (left S) (right S)

/-- The priority theorem allows any upward closed query family. -/
theorem Intervals.priority (h : Intervals B k) (live : ∀ S ∈ B, k S ∈ B)
    (j : Glued A) (inside : B ⊆ A) (up : Upper A B) : ∃ r, Ranks B k r := by
  induction B using Finset.strongInductionOn generalizing A with
  | _ B ih =>
    rcases j.findActive up h.toStable live with ⟨e, he, a⟩ | miss
    · have first : First B k e := ⟨he, fun S hs => a.wins S (inside hs)⟩
      have hf := first.wins e he (Subset.refl _)
      obtain ⟨T, ht, _, mx⟩ := h.top e he
      have bound := h.size e he
      rw [hf] at bound
      have gj := j.cut bound (inside ht) (fun S hs es =>
        mx S (up e he S hs es) ((a.wins S hs es).trans hf.symm))
      have lt : avoid B e ⊂ B := by
        refine ⟨fun _ ht => (mem_avoid.mp ht).1, fun sub => ?_⟩
        exact (mem_avoid.mp (sub he)).2 (Subset.refl e)
      have keep : ∀ S ∈ avoid B e, k S ∈ avoid B e := by
        intro S hs
        obtain ⟨hs, ne⟩ := mem_avoid.mp hs
        exact mem_avoid.mpr ⟨live _ hs, fun t => ne (t.trans (h.sub _ hs))⟩
      have inc : avoid B e ⊆ avoid A e := by
        intro S hs
        obtain ⟨hs, ne⟩ := mem_avoid.mp hs
        exact mem_avoid.mpr ⟨inside hs, ne⟩
      have up' : Upper (avoid A e) (avoid B e) := by
        intro S hs U hu sub
        obtain ⟨hu, ne⟩ := mem_avoid.mp hu
        exact mem_avoid.mpr ⟨up S (mem_avoid.mp hs).1 U hu sub, ne⟩
      obtain ⟨r, hr⟩ := ih _ lt (h.cut first) keep gj inc up'
      exact ⟨_, ranks_step h.toStable first hr⟩
    · exact ⟨fun _ => 0, fun S hs => (miss S (inside hs) hs).elim⟩

end PairBasis
