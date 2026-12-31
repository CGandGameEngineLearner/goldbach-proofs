import Mathlib
import Conjectures.SampleCompression.RadiusThreePairs.Support

/-!
Relative to a baseline, the deviations form a finite set. The agreements
may be infinite. Local consistency is used only on finite signed subsamples.
-/

namespace PairBall

open scoped Classical

def vc (X : Type) (H : Set (X → Bool)) (d : ℕ) : Prop :=
  ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d

def Fits {X : Type} (f : X → Bool) (S : Finset (X × Bool)) : Prop :=
  ∀ x b, (x, b) ∈ S → f x = b

open Finset

variable {X : Type}

/-- At most three sampled points deviate from the baseline. -/
def Small (X : Type) (b : X → Bool) (S : Set (X × Bool)) : Prop :=
  ∀ D : Finset X, (∀ x ∈ D, (x, !b x) ∈ S) → D.card ≤ 3

/-- Realizability on each subsample of at most three labeled points. -/
def Consistent (C : Set (X → Bool)) (S : Set (X × Bool)) : Prop :=
  ∀ T : Finset (X × Bool), (↑T : Set (X × Bool)) ⊆ S → T.card ≤ 3 →
    ∃ h ∈ C, PairBall.Fits h T

/-- The finite disagreement supports of the class. -/
def supportFamily (C : Set (X → Bool)) (b : X → Bool) : Set (Finset X) :=
  {R | ∃ h ∈ C, ∀ x, x ∈ R ↔ h x ≠ b x}

private theorem finite_part (U : Set X)
    (bound : ∀ D : Finset X, (∀ x ∈ D, x ∈ U) → D.card ≤ 3) :
    ∃ P : Finset X, ∀ x, x ∈ P ↔ x ∈ U := by
  have hfin : U.Finite := by
    by_contra h
    obtain ⟨D, hD, sz⟩ := Set.Infinite.exists_subset_card_eq h 4
    have := bound D fun _ hx => hD hx
    omega
  exact ⟨hfin.toFinset, fun _ => hfin.mem_toFinset⟩

private def tag (a : X → Bool) : X ↪ X × Bool :=
  ⟨fun x => (x, a x), fun _ _ h => congrArg Prod.fst h⟩

private theorem mem_tag {a : X → Bool} {P : Finset X} {x : X} {c : Bool} :
    (x, c) ∈ P.map (tag a) ↔ x ∈ P ∧ a x = c := by
  constructor
  · intro h
    obtain ⟨y, hy, e⟩ := mem_map.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (y, a y) = (x, c) from e)
    exact ⟨hy, rfl⟩
  · rintro ⟨hx, rfl⟩
    exact mem_map.mpr ⟨x, hx, rfl⟩

variable [DecidableEq X]

private def pack (b : X → Bool) (P N : Finset X) : Finset (X × Bool) :=
  P.map (tag fun x => !b x) ∪ N.map (tag b)

private theorem pack_card (b : X → Bool) (P N : Finset X) :
    (pack b P N).card = P.card + N.card := by
  unfold pack
  rw [card_union_of_disjoint, card_map, card_map]
  apply disjoint_left.mpr
  rintro ⟨x, c⟩ hp hn
  exact Bool.eq_not_iff.mp ((mem_tag.mp hn).2.trans (mem_tag.mp hp).2.symm) rfl

private theorem pack_subset {b : X → Bool} {p n : Finset X} {S : Set (X × Bool)}
    (hp : ∀ x ∈ p, (x, !b x) ∈ S) (hn : ∀ x ∈ n, (x, b x) ∈ S) :
    (↑(pack b p n) : Set (X × Bool)) ⊆ S := by
  intro a ha
  rcases mem_union.mp ha with h | h
  · obtain ⟨x, hx, rfl⟩ := mem_map.mp h
    exact hp x hx
  · obtain ⟨x, hx, rfl⟩ := mem_map.mp h
    exact hn x hx

private def side (a : X → Bool) (S : Finset (X × Bool)) : Finset X :=
  (S.image Prod.fst).filter fun x => (x, a x) ∈ S

private theorem mem_side {a : X → Bool} {S : Finset (X × Bool)} {x : X} :
    x ∈ side a S ↔ (x, a x) ∈ S := by
  exact mem_filter.trans ⟨And.right, fun h => ⟨mem_image.mpr ⟨(x, a x), h, rfl⟩, h⟩⟩

private theorem pack_sides (b : X → Bool) (S : Finset (X × Bool)) :
    pack b (side (fun x => !b x) S) (side b S) = S := by
  ext ⟨x, c⟩
  simp only [pack, mem_union, mem_tag, mem_side]
  cases b x <;> cases c <;> simp

private theorem sides_pack (b : X → Bool) (P N : Finset X) :
    side (fun x => !b x) (pack b P N) = P ∧ side b (pack b P N) = N := by
  constructor <;> ext x <;> simp only [mem_side, pack, mem_union, mem_tag] <;>
    cases b x <;> simp

/-- Shattering a triple of supports would shatter it in the original class. -/
theorem miss_of_vc (C : Set (X → Bool)) (b : X → Bool) (vc : PairBall.vc X C 2) :
    Miss (supportFamily C b) := by
  intro T hT
  by_contra! hit
  suffices T.card ≤ 2 by omega
  apply vc
  intro f
  obtain ⟨R, hR, trace⟩ := hit (T.filter fun x => f x ≠ b x) (filter_subset _ _)
  obtain ⟨h, hh, spec⟩ := hR
  refine ⟨h, hh, ?_⟩
  intro x hx
  have same : h x ≠ b x ↔ f x ≠ b x := by
    simpa [hx, spec x] using (Finset.ext_iff.mp trace x)
  have recover : ∀ u v a : Bool, (u ≠ a ↔ v ≠ a) → u = v := by decide
  exact recover _ _ _ same

private theorem support_key {b : X → Bool} {S : Set (X × Bool)} {P : Finset X}
    (hs : S.Nontrivial) (pos : ∀ x, x ∈ P ↔ (x, !b x) ∈ S) :
    ∃ p n, Key P {x | (x, b x) ∈ S} p n := by
  obtain ⟨a, ha, d, hd, ne⟩ := hs
  let T : Finset (X × Bool) := {a, d}
  have sub : (↑T : Set (X × Bool)) ⊆ S := by
    intro t ht
    have h : t = a ∨ t = d := by simpa [T] using ht
    rcases h with rfl | rfl <;> assumption
  refine ⟨side (fun x => !b x) T, side b T, ?_, ?_, ?_⟩
  · exact fun x hx => (pos x).mpr (sub (mem_side.mp hx))
  · exact fun _ hx => sub (mem_side.mp hx)
  · rw [← pack_card b, pack_sides]
    exact card_pair ne

private theorem support_local {C : Set (X → Bool)} {b : X → Bool}
    {S : Set (X × Bool)} {P : Finset X}
    (rad : ∀ h ∈ C, ∀ D : Finset X, (∀ x ∈ D, h x ≠ b x) → D.card ≤ 3)
    (hc : Consistent C S) (pos : ∀ x, x ∈ P ↔ (x, !b x) ∈ S) :
    Local (supportFamily C b) P {x | (x, b x) ∈ S} := by
  intro p n hp hn sz
  have sub : (↑(pack b p n) : Set (X × Bool)) ⊆ S :=
    pack_subset (fun x hx => (pos x).mp (hp hx)) (fun _ hx => hn hx)
  obtain ⟨h, hh, fits⟩ := hc (pack b p n) sub (by rwa [pack_card])
  obtain ⟨R, hR⟩ := finite_part {x | h x ≠ b x} (rad h hh)
  change ∀ x, x ∈ R ↔ h x ≠ b x at hR
  refine ⟨R, ⟨h, hh, hR⟩, ?_, ?_⟩
  · intro x hx
    apply (hR x).mpr
    apply Bool.eq_not_iff.mp
    exact fits _ _ (mem_union.mpr (Or.inl (mem_tag.mpr ⟨hx, rfl⟩)))
  · apply disjoint_left.mpr
    intro x hx hr
    exact (hR x).mp hr (fits _ _ (mem_union.mpr (Or.inr (mem_tag.mpr ⟨hx, rfl⟩))))

/-- A single decoder works for possibly infinite samples from local consistency. -/
theorem lift_local (solve : ∀ H : Set (Finset X), Thin H → Miss H → Covers H)
    (C : Set (X → Bool)) (b : X → Bool) (vc : PairBall.vc X C 2)
    (rad : ∀ h ∈ C, ∀ D : Finset X, (∀ x ∈ D, h x ≠ b x) → D.card ≤ 3) :
    ∃ g : Finset (X × Bool) → X → Bool, ∀ S : Set (X × Bool),
      S.Nontrivial → Small X b S → Consistent C S →
      ∃ T : Finset (X × Bool), (↑T : Set (X × Bool)) ⊆ S ∧ T.card = 2 ∧
        ∀ x c, (x,c) ∈ S → g T x = c := by
  have thin : Thin (supportFamily C b) := by
    rintro R ⟨h, hh, hR⟩
    exact rad h hh R fun x hx => (hR x).mp hx
  obtain ⟨g, works⟩ := solve _ thin (miss_of_vc C b vc)
  refine ⟨fun T x => if x ∈ g (side (fun y => !b y) T) (side b T) then !b x else b x, ?_⟩
  intro S hs small hc
  obtain ⟨P, pos⟩ := finite_part {x | (x, !b x) ∈ S} small
  change ∀ x, x ∈ P ↔ (x, !b x) ∈ S at pos
  have sz := small P fun x hx => (pos x).mp hx
  obtain ⟨p, n, ⟨hp, hn, count⟩, yes, no⟩ :=
    works P _ sz (support_local rad hc pos) (support_key hs pos)
  refine ⟨pack b p n, pack_subset (fun x hx => (pos x).mp (hp hx)) (fun _ hx => hn hx),
    (pack_card b p n).trans count, ?_⟩
  intro x c hx
  obtain ⟨ep, en⟩ := sides_pack b p n
  simp only [ep, en]
  by_cases e : c = b x
  · subst c
    exact ite_eq_right (Set.disjoint_left.mp no hx)
  · rw [Bool.eq_not_iff.mpr e] at hx ⊢
    exact ite_eq_left (yes ((pos x).mpr hx))

end PairBall
