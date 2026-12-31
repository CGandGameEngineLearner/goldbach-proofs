import Mathlib

namespace PairHoles

open Finset
open scoped Classical

/-!
Two disjoint blocks indexed by Bool. A row is positive throughout one
active block except at a bounded set of holes. -/

abbrev Site (X : Type) := Bool × X
abbrev Sample (X : Type) := Finset (Site X × Bool)

variable {X : Type}

noncomputable def row (b : Bool) (A : Finset X) (p : Site X) : Bool :=
  if p.1 = b ∧ p.2 ∉ A then true else false

def side (r : ℕ) (b : Bool) : Set (Site X → Bool) :=
  {h | ∃ A : Finset X, A.card ≤ r ∧ h = row b A}

def family (r : ℕ) : Set (Site X → Bool) :=
  {h | ∃ b, h ∈ side r b}

def Fits (h : Site X → Bool) (S : Sample X) : Prop :=
  ∀ x a, (x,a) ∈ S → h x = a

def Realizes (H : Set (Site X → Bool)) (S : Sample X) : Prop :=
  ∃ h ∈ H, Fits h S

def Exact (H : Set (Site X → Bool)) (k : ℕ) (proper : Bool) : Prop :=
  ∃ g : Sample X → Site X → Bool, ∀ S, Realizes H S → k ≤ S.card →
    ∃ T ∈ S.powersetCard k, Fits (g T) S ∧ (proper = true → g T ∈ H)

def Short (H : Set (Site X → Bool)) (k : ℕ) (proper : Bool) : Prop :=
  ∃ g : Sample X → Site X → Bool, ∀ S, Realizes H S →
    ∃ T ⊆ S, T.card ≤ k ∧ Fits (g T) S ∧ (proper = true → g T ∈ H)

def VC (H : Set (Site X → Bool)) (d : ℕ) : Prop :=
  ∀ D : Finset (Site X), (∀ f : Site X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) →
    D.card ≤ d

end PairHoles

namespace PairHoles

open Finset
open scoped Classical

variable {X : Type} {H C : Set (Site X → Bool)} {k l : ℕ} {p : Bool}

theorem Exact.relax (ok : Exact H k true) (p : Bool) : Exact H k p := by
  obtain ⟨g,hg⟩ := ok
  refine ⟨g,fun S real large => ?_⟩
  obtain ⟨T,t,fit,pure⟩ := hg S real large
  exact ⟨T,t,fit,fun _ => pure rfl⟩

/-- Use a consistent completion when a sample is too small. For a
proper scheme only keys actually used need to return class members. -/
theorem Exact.short (ok : Exact H k p) : Short H k p := by
  classical
  obtain ⟨g,hg⟩ := ok
  let f (S : Sample X) : Site X → Bool :=
    if hr : Realizes H S then Classical.choose hr else fun _ => false
  refine ⟨fun T => if k ≤ T.card then g T else f T, ?_⟩
  intro S real
  by_cases h : k ≤ S.card
  · obtain ⟨T,t,fit,pure⟩ := hg S real h
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp t
    refine ⟨T,sub,sz.le,?_⟩
    dsimp only
    rw [ite_eq_left sz.ge]
    exact ⟨fit,pure⟩
  · refine ⟨S,Subset.refl _,Nat.le_of_not_ge h,?_⟩
    dsimp only [f]
    rw [ite_eq_right h,dite_eq_left real]
    exact ⟨(Classical.choose_spec real).2,fun _ => (Classical.choose_spec real).1⟩

theorem Short.weaken (ok : Short H k p) (h : k ≤ l) : Short H l p := by
  obtain ⟨g,hg⟩ := ok
  refine ⟨g,fun S real => ?_⟩
  obtain ⟨T,t,size,fit,pure⟩ := hg S real
  exact ⟨T,t,size.trans h,fit,pure⟩

theorem Short.restrict (ok : Short H k p) (sub : C ⊆ H) : Short C k false := by
  obtain ⟨g,hg⟩ := ok
  refine ⟨g,?_⟩
  rintro S ⟨w,hw,agree⟩
  obtain ⟨T,t,size,fit,_⟩ := hg S ⟨w,sub hw,agree⟩
  exact ⟨T,t,size,fit,by simp⟩

end PairHoles

namespace PairHoles

open Finset
open scoped Classical

variable {X : Type} {r : ℕ}

/-- Adjoin a center and all its single-site flips, including on the inactive block. -/
def augmented (H : Set (Site X → Bool)) (c : Site X → Bool) : Set (Site X → Bool) :=
  H ∪ {c} ∪ {g | ∃ p, g = fun q => if q = p then !(c q) else c q}

private theorem radius_vc {H : Set (Site X → Bool)} (c : Site X → Bool)
    (bound : ∀ g ∈ H, ∃ E : Finset (Site X), E.card ≤ r ∧ ∀ p, g p ≠ c p → p ∈ E) :
    VC H r := by
  intro D sh
  obtain ⟨g, hg, hD⟩ := sh (fun p => !(c p))
  obtain ⟨E, hE, cover⟩ := bound g hg
  suffices D ⊆ E from (card_le_card this).trans hE
  intro p hp
  apply cover p
  rw [hD p hp]
  cases c p <;> decide

private theorem side_cover (b : Bool) (g : Site X → Bool) (hg : g ∈ side r b) :
    ∃ E : Finset (Site X), E.card ≤ r ∧ ∀ p, g p ≠ row b ∅ p → p ∈ E := by
  obtain ⟨A, hA, rfl⟩ := hg
  refine ⟨A.image (Prod.mk b), card_image_le.trans hA, ?_⟩
  rintro ⟨c, x⟩ h
  by_cases hc : c = b
  · subst c
    by_cases hx : x ∈ A
    · exact mem_image.mpr ⟨x, hx, rfl⟩
    · simp [row, hx] at h
  · simp [row, hc] at h

theorem side_vc (b : Bool) : VC (side r b (X := X)) r :=
  radius_vc (row b ∅) (side_cover b)

theorem side_augmented_vc (b : Bool) (hr : 1 ≤ r) :
    VC (augmented (side r b (X := X)) (row b ∅)) r := by
  apply radius_vc (row b ∅)
  intro g hg
  rcases hg with (hg | hg) | ⟨p, rfl⟩
  · exact side_cover b g hg
  · change g = row b ∅ at hg
    subst g
    exact ⟨∅, by simp, by simp⟩
  · refine ⟨{p}, by simpa using hr, ?_⟩
    intro q h
    by_contra hn
    have hq : q ≠ p := fun he => hn (mem_singleton.mpr he)
    simp [hq] at h

theorem side_good (b : Bool) (hr : 1 ≤ r) :
    ∃ c : Site X → Bool, VC (augmented (side r b) c) (r + 1) := by
  refine ⟨row b ∅, ?_⟩
  intro D sh
  exact (side_augmented_vc b hr D sh).trans (Nat.le_succ r)

theorem side_one_good (b : Bool) :
    ∃ c : Site X → Bool, VC (augmented (side 1 b) c) 2 :=
  side_good b le_rfl

/-- All positives force one block. A single positive then forces the same block
and makes every other sampled site a hole. -/
theorem family_vc : VC (family r (X := X)) (r + 1) := by
  intro D sh
  obtain ⟨_, ⟨b, A, _, rfl⟩, allpos⟩ := sh (fun _ => true)
  have block : ∀ p ∈ D, p.1 = b := by
    intro p hp
    by_contra h
    have he := allpos p hp
    simp [row, h] at he
  rcases D.eq_empty_or_nonempty with hD | ⟨p, hp⟩
  · simp [hD]
  obtain ⟨_, ⟨c, B, hB, rfl⟩, lone⟩ := sh (fun q => decide (q = p))
  have hcb : c = b := by
    by_contra h
    have he := lone p hp
    simp [row, block p hp, Ne.symm h] at he
  subst c
  obtain ⟨E, hE, cover⟩ := side_cover (r := r) b (row b B) ⟨B, hB, rfl⟩
  have sub : D ⊆ insert p E := by
    intro q hq
    apply mem_insert.mpr
    by_cases he : q = p
    · exact Or.inl he
    · right
      apply cover q
      rw [lone q hq]
      simp [row, block q hq, he]
  exact (card_le_card sub).trans ((card_insert_le p E).trans (Nat.succ_le_succ hE))

/-- On one block of size r + 1, all labels except the all-negative pattern
can be realized by deleting holes. The other block supplies that last pattern. -/
theorem not_vc [Fintype X] (h : r < Fintype.card X) :
    ¬ VC (family r (X := X)) r := by
  have hpos : 0 < ((univ : Finset X).powersetCard (r + 1)).card := by
    rw [card_powersetCard, card_univ]
    exact Nat.choose_pos h
  obtain ⟨U, hmem⟩ := card_pos.mp hpos
  have hU := (mem_powersetCard.mp hmem).2
  let D := U.image (Prod.mk true)
  have hD : D.card = r + 1 :=
    (card_image_of_injective U (show Function.Injective (Prod.mk true : X → Site X)
      from fun _ _ e => congrArg Prod.snd e)).trans hU
  intro hv
  refine Nat.not_succ_le_self r (hD.ge.trans (hv D ?_))
  intro f
  by_cases hz : ∀ x ∈ U, f (true, x) = false
  · refine ⟨row false ∅, ⟨false, ∅, by simp, rfl⟩, ?_⟩
    intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    simp [row, hz x hx]
  · let A := U.filter (fun x => f (true, x) = false)
    have sub : A ⊂ U := ⟨filter_subset _ _, fun e => hz fun x hx => (mem_filter.mp (e hx)).2⟩
    have hA : A.card ≤ r := Nat.le_of_lt_succ ((card_lt_card sub).trans_eq hU)
    refine ⟨row true A, ⟨true, A, hA, rfl⟩, ?_⟩
    intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    cases e : f (true, x) <;> simp [row, A, hx, e]

end PairHoles

namespace PairHoles

open Finset
open scoped Classical

variable {X : Type} {U V : Finset X} {r : ℕ}

def left (x : X) : Site X × Bool := ((false,x),false)
def right (x : X) : Site X × Bool := ((true,x),false)

/-- Only negative labels are needed for the lower bound. -/
noncomputable def zeros (P Q : Finset X) : Sample X := P.image left ∪ Q.image right

theorem zeros_card (P Q : Finset X) : (zeros P Q).card = P.card + Q.card := by
  have hl : Function.Injective (left (X := X)) := by intro x y; simp [left]
  have hr : Function.Injective (right (X := X)) := by intro x y; simp [right]
  have sep : Disjoint (P.image left) (Q.image right) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    simp [left,right] at hq
  rw [zeros, card_union_of_disjoint sep, card_image_of_injective _ hl,
    card_image_of_injective _ hr]

theorem split_zeros (T : Sample X) (h : T ⊆ zeros U V) :
    ∃ P ⊆ U, ∃ Q ⊆ V, T = zeros P Q := by
  refine ⟨U.filter (fun x => left x ∈ T),filter_subset _ _,
    V.filter (fun x => right x ∈ T),filter_subset _ _,?_⟩
  ext p
  constructor
  · intro hp
    rcases mem_union.mp (h hp) with hu | hv
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hx,hp⟩))
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hx,hp⟩))
  · intro hp
    rcases mem_union.mp hp with hu | hv
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      exact (mem_filter.mp hx).2
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      exact (mem_filter.mp hx).2

variable [Fintype X]

def blank (h : Site X → Bool) (b : Bool) : Finset X := univ.filter fun x => h (b,x) = false

theorem fits_zeros (h : Site X → Bool) :
    Fits h (zeros U V) ↔ U ⊆ blank h false ∧ V ⊆ blank h true := by
  constructor
  · intro hc
    exact ⟨fun x hx => mem_filter.mpr ⟨mem_univ _,hc (false,x) false
        (mem_union_left _ (mem_image_of_mem left hx))⟩,
       fun x hx => mem_filter.mpr ⟨mem_univ _,hc (true,x) false
        (mem_union_right _ (mem_image_of_mem right hx))⟩⟩
  · rintro ⟨ha,hb⟩ p y hpy
    rcases mem_union.mp hpy with hu | hv
    · obtain ⟨x,hx,he⟩ := mem_image.mp hu
      unfold left at he
      cases he
      exact (mem_filter.mp (ha hx)).2
    · obtain ⟨x,hx,he⟩ := mem_image.mp hv
      unfold right at he
      cases he
      exact (mem_filter.mp (hb hx)).2

theorem real_zeros (small : U.card ≤ r ∨ V.card ≤ r) : Realizes (family r) (zeros U V) := by
  rcases small with h | h
  · refine ⟨row false U,⟨false,U,h,rfl⟩,(fits_zeros _).mpr ⟨?_,?_⟩⟩ <;>
      intro x hx <;> simp [blank,row,hx]
  · refine ⟨row true V,⟨true,V,h,rfl⟩,(fits_zeros _).mpr ⟨?_,?_⟩⟩ <;>
      intro x hx <;> simp [blank,row,hx]

theorem few_blanks {h : Site X → Bool} (hh : h ∈ family r) :
    ∃ b, (blank h b).card ≤ r := by
  obtain ⟨b,A,ha,rfl⟩ := hh
  refine ⟨b,le_trans (card_le_card ?_) ha⟩
  intro x hx
  simpa [blank,row] using hx

end PairHoles
