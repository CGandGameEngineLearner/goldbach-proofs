import Mathlib

namespace PairBasis

open Finset
open scoped Classical

variable {X : Type*} [DecidableEq X]

variable {A B C : Finset (Finset X)} {R S e : Finset X}

/-- Every intersection across the cut lies inside one face. -/
def Separated (A B : Finset (Finset X)) (R : Finset X) : Prop :=
  ∀ U ∈ A, ∀ V ∈ B, ∀ x ∈ U, x ∈ V → x ∈ R

omit [DecidableEq X] in
theorem Separated.symm (h : Separated A B R) : Separated B A R :=
  fun U hU V hV x hx hy => h V hV U hU x hy hx

/-- A union of simplices built by gluing along simplices. -/
inductive Glued : Finset (Finset X) → Prop
  | empty : Glued ∅
  | simplex (K : Finset X) : Glued K.powerset
  | glue {A B : Finset (Finset X)} {R : Finset X} : Glued A → Glued B → R ∈ A → R ∈ B →
      Separated A B R → Glued (A ∪ B)

theorem Glued.down (h : Glued A) (hT : S ∈ A) (hR : R ⊆ S) : R ∈ A := by
  induction h with
  | empty => simp at hT
  | simplex K => exact mem_powerset.mpr (hR.trans (mem_powerset.mp hT))
  | glue h g _ _ _ ih ig =>
    rcases mem_union.mp hT with hT | hT
    · exact mem_union_left _ (ih hT)
    · exact mem_union_right _ (ig hT)

/-- Keep the faces not containing the basis e. -/
def avoid (A : Finset (Finset X)) (e : Finset X) : Finset (Finset X) :=
  A.filter (fun S => ¬ e ⊆ S)

theorem mem_avoid :
    R ∈ avoid A e ↔ R ∈ A ∧ ¬ e ⊆ R := mem_filter

theorem avoid_union :
    avoid (B ∪ C) e = avoid B e ∪ avoid C e := by
  ext
  simp only [mem_avoid, mem_union]
  tauto

/-- R is the interface on the B side. The surviving part of R is already in A. -/
structure Interface (A B : Finset (Finset X)) (R e : Finset X) : Prop where
  face : R ∈ B
  bound : ∀ S ∈ B, e ⊆ S → S ⊆ R
  sep : Separated A B R
  kept : ∀ S ⊆ R, ¬ e ⊆ S → S ∈ A

theorem Interface.step (h : Interface A (B ∪ C) R e)
    (hR : R ∈ B) (hB : Glued B) (hS : S ∈ B) (gS : S ∈ C)
    (cross : Separated B C S) :
    Interface A B R e ∧ Interface (A ∪ avoid B e) C S e := by
  have small : ∀ T ∈ C, ∀ x ∈ R, x ∈ T → x ∈ S := cross R hR
  refine ⟨⟨hR, fun T hT => h.bound T (mem_union_left _ hT),
    fun U hU V hV => h.sep U hU V (mem_union_left _ hV), h.kept⟩, gS, ?_, ?_, ?_⟩
  · intro T hT he x hx
    exact small T hT x (h.bound T (mem_union_right _ hT) he hx) hx
  · intro U hU V hV x hx hy
    rcases mem_union.mp hU with hl | hr
    · exact small V hV x (h.sep U hl V (mem_union_right _ hV) x hx hy) hy
    · exact cross U (mem_avoid.mp hr).1 V hV x hx hy
  · intro T hT he
    exact mem_union_right _ (mem_avoid.mpr ⟨hB.down hS hT, he⟩)

/-- Reattach all branches of B after changing its attachment face R. -/
theorem Glued.reattach (hB : Glued B) (hA : Glued A)
    (h : Interface A B R e) : Glued (A ∪ avoid B e) := by
  induction hB generalizing A R with
  | empty => exact False.elim (notMem_empty R h.face)
  | simplex K =>
    have top : K ∈ K.powerset := mem_powerset.mpr (Subset.refl _)
    by_cases he : e ⊆ K
    · have keep : avoid K.powerset e ⊆ A := by
        intro T hT
        obtain ⟨hT, hne⟩ := mem_avoid.mp hT
        exact h.kept _ ((mem_powerset.mp hT).trans (h.bound _ top he)) hne
      rwa [union_eq_left.mpr keep]
    · have heR : ¬ e ⊆ R := fun h' => he (h'.trans (mem_powerset.mp h.face))
      have eq : avoid K.powerset e = K.powerset := by
        ext T
        rw [mem_avoid, and_iff_left_iff_imp]
        exact fun hT hs => he (hs.trans (mem_powerset.mp hT))
      rw [eq]
      exact .glue hA (.simplex K) (h.kept R (Subset.refl _) heR) h.face h.sep
  | @glue B C S gB gC hS gS cross ih ig =>
    rw [avoid_union]
    rcases mem_union.mp h.face with hR | hR
    · obtain ⟨u, v⟩ := h.step hR gB hS gS cross
      rw [← union_assoc]
      exact ig (ih hA u) v
    · rw [union_comm B C] at h
      obtain ⟨u, v⟩ := h.step hR gC gS hS cross.symm
      rw [union_comm (avoid B e), ← union_assoc]
      exact ih (ig hA u) v

end PairBasis

namespace PairBasis

open Finset
open scoped Classical

variable {X : Type*} [DecidableEq X]


variable {A B : Finset (Finset X)} {R e : Finset X}

def Hereditary (A : Finset (Finset X)) : Prop :=
  ∀ S ∈ A, ∀ T ⊆ S, T ∈ A

/-- The faces containing e have a greatest element. -/
structure Cone (A : Finset (Finset X)) (e R : Finset X) : Prop where
  mem : R ∈ A
  sub : e ⊆ R
  greatest : ∀ S ∈ A, e ⊆ S → S ⊆ R

theorem Cone.extend (h : Cone A e R) {S : Finset X} (sep : Separated A B S)
    (outside : ¬ e ⊆ S) : Cone (A ∪ B) e R := by
  refine ⟨mem_union_left _ h.mem, h.sub, ?_⟩
  intro U hu eu
  rcases mem_union.mp hu with hu | hu
  · exact h.greatest U hu eu
  · exact (outside fun x hx => sep R h.mem U hu x (h.sub hx) (eu hx)).elim

theorem Glued.outside (j : Glued A) (hr : R ∈ A) :
    (∀ S ∈ A, S ⊆ R) ∨ ∃ x ∉ R, ∃ T, Cone A {x} T := by
  induction j generalizing R with
  | empty => simp at hr
  | simplex K =>
    by_cases h : K ⊆ R
    · exact .inl fun S hs => (mem_powerset.mp hs).trans h
    · obtain ⟨x, hx, out⟩ := not_subset.mp h
      exact .inr ⟨x, out, K, mem_powerset.mpr (Subset.refl _),
        singleton_subset_iff.mpr hx, fun S hs _ => mem_powerset.mp hs⟩
  | @glue A B S a b hs ht sep ih ig =>
    rcases mem_union.mp hr with hr | hr
    · rcases ig ht with sub | ⟨x, out, T, cone⟩
      · have sm : B ⊆ A := fun U hu => a.down hs (sub U hu)
        rw [union_eq_left.mpr sm]
        exact ih hr
      · have hx := singleton_subset_iff.mp cone.sub
        rw [union_comm]
        exact .inr ⟨x, fun h => out (sep R hr T cone.mem x h hx), T,
          cone.extend sep.symm (mt singleton_subset_iff.mp out)⟩
    · rcases ih hs with sub | ⟨x, out, T, cone⟩
      · have sm : A ⊆ B := fun U hu => b.down ht (sub U hu)
        rw [union_eq_right.mpr sm]
        exact ig hr
      · have hx := singleton_subset_iff.mp cone.sub
        exact .inr ⟨x, fun h => out (sep T cone.mem R hr x hx h), T,
          cone.extend sep (mt singleton_subset_iff.mp out)⟩

theorem Hereditary.without (h : Hereditary A) (e : Finset X) :
    Hereditary (avoid A e) := by
  intro S hs T sub
  obtain ⟨hs, miss⟩ := mem_avoid.mp hs
  exact mem_avoid.mpr ⟨h S hs T sub, fun he => miss (he.trans sub)⟩

theorem Cone.smaller (h : Cone A e R) : avoid A e ⊂ A :=
  ⟨fun _ hs => (mem_avoid.mp hs).1, fun sub => (mem_avoid.mp (sub h.mem)).2 h.sub⟩

theorem Cone.attach {x : X} (c : Cone A {x} R)
    (h : Hereditary A) (g : Glued (avoid A {x})) : Glued A := by
  have eq : avoid A {x} ∪ R.powerset = A := by
    ext S
    rw [mem_union, mem_avoid, mem_powerset]
    exact ⟨fun t => t.elim And.left (h R c.mem S),
      fun hs => (em ({x} ⊆ S)).elim (fun e => .inr (c.greatest S hs e))
        (fun e => .inl ⟨hs, e⟩)⟩
  rw [← eq]
  refine .glue g (.simplex R) (R := R.erase x)
    (mem_avoid.mpr ⟨h R c.mem _ (erase_subset _ _), by simp⟩)
    (mem_powerset.mpr (erase_subset _ _)) ?_
  intro U hu V hv z hU hV
  refine mem_erase.mpr ⟨?_, mem_powerset.mp hv hV⟩
  rintro rfl
  exact (mem_avoid.mp hu).2 (singleton_subset_iff.mpr hU)

end PairBasis

namespace PairBasis

open Finset
open scoped Classical

variable {X : Type*} [DecidableEq X]


variable {A : Finset (Finset X)}

def SectionPeels (A : Finset (Finset X)) : Prop :=
  ∀ W : Finset X, (∃ S ∈ A ∩ W.powerset, S.Nonempty) →
    ∃ x : X, ∃ R, Cone (A ∩ W.powerset) {x} R

theorem Glued.slice (h : Glued A) (W : Finset X) : Glued (A ∩ W.powerset) := by
  induction h with
  | empty => simpa using (Glued.empty (X := X))
  | simplex K =>
    have eq : K.powerset ∩ W.powerset = (K ∩ W).powerset := by
      ext
      simp
    rw [eq]
    exact .simplex _
  | @glue A B S a b hs ht sep ih ig =>
    rw [union_inter_distrib_right]
    refine .glue ih ig (R := S ∩ W)
      (mem_inter.mpr ⟨a.down hs inter_subset_left, mem_powerset.mpr inter_subset_right⟩)
      (mem_inter.mpr ⟨b.down ht inter_subset_left, mem_powerset.mpr inter_subset_right⟩) ?_
    intro U hu V hv x ux vx
    exact mem_inter.mpr ⟨sep U (mem_inter.mp hu).1 V (mem_inter.mp hv).1 x ux vx,
      mem_powerset.mp (mem_inter.mp hu).2 ux⟩

theorem Glued.peels (h : Glued A) : SectionPeels A := by
  rintro W ⟨S, hs, x, hx⟩
  have g := h.slice W
  rcases g.outside (g.down hs (empty_subset _)) with sub | ⟨y, _, T, ht⟩
  · exact (notMem_empty x (sub S hs hx)).elim
  · exact ⟨y, T, ht⟩

theorem SectionPeels.glue (p : SectionPeels A) (h : Hereditary A) : Glued A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    let W := A.biUnion id
    have eq : A ∩ W.powerset = A :=
      inter_eq_left.mpr fun S hs => mem_powerset.mpr fun x hx =>
        mem_biUnion.mpr ⟨S, hs, hx⟩
    by_cases ne : ∃ S ∈ A, S.Nonempty
    · have peel := p W
      rw [eq] at peel
      obtain ⟨x, R, c⟩ := peel ne
      refine c.attach h (ih _ c.smaller ?_ (h.without {x}))
      intro V
      have eq' : avoid A {x} ∩ V.powerset = A ∩ (V.erase x).powerset := by
        ext S
        simp only [mem_inter, mem_avoid, mem_powerset, singleton_subset_iff, subset_erase]
        tauto
      rw [eq']
      exact p _
    · by_cases ha : A.Nonempty
      · obtain ⟨S, hs⟩ := ha
        have top := h S hs ∅ (empty_subset _)
        have ha0 : A = (∅ : Finset X).powerset := by
          ext T
          rw [mem_powerset]
          exact ⟨fun ht x hx => (ne ⟨T, ht, x, hx⟩).elim, h ∅ top T⟩
        rw [ha0]
        exact .simplex _
      · rw [not_nonempty_iff_eq_empty.mp ha]
        exact .empty

end PairBasis
