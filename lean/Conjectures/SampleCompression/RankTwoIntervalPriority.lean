import Mathlib
import Conjectures.SampleCompression.RankTwoIntervalPriority.Obstruction
import Conjectures.SampleCompression.RankTwoIntervalPriority.Domains

namespace PairBasis

open Finset
open scoped Classical

variable {X : Type*} [DecidableEq X]


variable {A B : Finset (Finset X)} {k : Finset X → Finset X}

def Rule (B : Finset (Finset X)) (k : Finset X → Finset X) : Prop :=
  ∀ S ∈ B, k S ∈ B ∧ k S ⊆ S ∧ (k S).card ≤ 2 ∧
    (∀ T, k S ⊆ T → T ⊆ S → k T = k S) ∧
    (∀ T ∈ B, k S = k T → S ∪ T ∈ B ∧ k (S ∪ T) = k S)

theorem Rule.intervals (h : Rule B k) : Intervals B k :=
  Stable.intervals
    ⟨fun S hs => (h S hs).2.1, fun S hs => (h S hs).2.2.2.1⟩
    (fun S hs => (h S hs).2.2.1) (fun S hs => (h S hs).2.2.2.2)

theorem Intervals.rule (h : Intervals A k) (a : Hereditary A) : Rule A k := by
  intro S hs
  refine ⟨a S hs _ (h.sub _ hs), h.sub S hs, h.size S hs, h.keep S hs, ?_⟩
  intro T ht eq
  obtain ⟨U, hu, top, mx⟩ := h.top S hs
  have sub := union_subset (mx S hs rfl) (mx T ht eq.symm)
  have lo : k U ⊆ S ∪ T := top.symm ▸ (h.sub S hs).trans subset_union_left
  exact ⟨a U hu _ sub, (h.keep U hu _ lo sub).trans top⟩

def Full (A : Finset (Finset X)) : Prop :=
  (∃ k, Rule A k) ∧ ∀ k, Rule A k → ∃ r, Ranks A k r

def Relative (A : Finset (Finset X)) : Prop :=
  (∃ k, Rule A k) ∧ ∀ B ⊆ A, Upper A B → ∀ k, Rule B k → ∃ r, Ranks B k r

theorem Glued.relative (j : Glued A) : Relative A := by
  obtain ⟨k, s⟩ := j.single
  refine ⟨⟨k, s.1.rule j.closed⟩, ?_⟩
  intro B inside up f valid
  exact valid.intervals.priority (fun S hs => (valid S hs).1) j inside up

theorem Relative.full (h : Relative A) : Full A :=
  ⟨h.1, h.2 A (Subset.refl _) (fun _ _ _ ht _ => ht)⟩

theorem Full.peels (h : Full A) (a : Hereditary A) : SectionPeels A := by
  have u : Universal A := fun k hk => h.2 k (hk.rule a)
  obtain ⟨f, hf⟩ := h.1
  exact (u.glued a ⟨f, hf.intervals⟩).peels

/-- Both characterizations include existence on the whole domain. -/
theorem classification (h : Hereditary A) :
    (SectionPeels A ↔ Full A) ∧ (SectionPeels A ↔ Relative A) := by
  have forward : SectionPeels A → Relative A := fun p => (p.glue h).relative
  exact ⟨⟨fun p => (forward p).full, fun f => f.peels h⟩,
    ⟨forward, fun r => r.full.peels h⟩⟩

end PairBasis

theorem Conjectures.SampleCompression.RankTwoIntervalPriority : (by
  classical
  let Rule {X : Type} (B : Finset (Finset X)) (k : Finset X → Finset X) :=
    ∀ S ∈ B, k S ∈ B ∧ k S ⊆ S ∧ (k S).card ≤ 2 ∧
      (∀ T, k S ⊆ T → T ⊆ S → k T = k S) ∧
      (∀ T ∈ B, k S = k T → S ∪ T ∈ B ∧ k (S ∪ T) = k S)
  let Ordered {X : Type} (B : Finset (Finset X)) :=
    ∀ k, Rule B k → ∃ p : Finset X → ℕ,
      ∀ S ∈ B, ∀ T ⊆ S, k S ≠ T → p (k S) < p T
  let Peels {X : Type} (A : Finset (Finset X)) :=
    ∀ W : Finset X, (∃ S ∈ A ∩ W.powerset, S.Nonempty) →
      ∃ x : X, ∃ R ∈ A ∩ W.powerset, x ∈ R ∧
        ∀ S ∈ A ∩ W.powerset, x ∈ S → S ⊆ R
  exact ∀ (X : Type) (A : Finset (Finset X)),
    (∀ S ∈ A, ∀ T ⊆ S, T ∈ A) →
    (Peels A ↔ (∃ k, Rule A k) ∧ Ordered A) ∧
    (Peels A ↔ (∃ k, Rule A k) ∧
      (∀ B ⊆ A, (∀ S ∈ B, ∀ T ∈ A, S ⊆ T → T ∈ B) → Ordered B))) := by
  classical
  intro Rule Ordered Peels X A h
  have cast : PairBasis.SectionPeels A ↔
      ∀ W : Finset X, (∃ S ∈ A ∩ W.powerset, S.Nonempty) →
        ∃ x : X, ∃ R ∈ A ∩ W.powerset, x ∈ R ∧
          ∀ S ∈ A ∩ W.powerset, x ∈ S → S ⊆ R := by
    constructor
    · intro p W ne
      obtain ⟨x, R, c⟩ := p W ne
      exact ⟨x, R, c.mem, Finset.singleton_subset_iff.mp c.sub,
        fun S hs hx => c.greatest S hs (Finset.singleton_subset_iff.mpr hx)⟩
    · intro p W ne
      obtain ⟨x, R, hr, hx, mx⟩ := p W ne
      exact ⟨x, R, hr, Finset.singleton_subset_iff.mpr hx,
        fun S hs e => mx S hs (Finset.singleton_subset_iff.mp e)⟩
  have solution := PairBasis.classification (A := A) h
  exact ⟨cast.symm.trans solution.1, cast.symm.trans solution.2⟩
