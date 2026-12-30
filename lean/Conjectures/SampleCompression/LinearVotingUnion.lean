import Mathlib
import Conjectures.SampleCompression.LinearVotingUnion.GVCombine

/- W6-G9i. Merge two proper k-point schemes with a shared vote on at most
4178k anchors. Separated changes supply the encoding in High. In the other
case Grid places representatives by a fixed point of an activation map. -/

theorem Conjectures.SampleCompression.LinearVotingUnion : (by
  classical
  let fits {X : Type} (f : X → Bool) (S : Finset (X × Bool)) : Prop :=
    ∀ p ∈ S, f p.1 = p.2
  let real {X : Type} (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ f ∈ H, fits f S
  let proper {X : Type} (H : Set (X → Bool)) (D : Finset (X × Bool) → X → Bool) : Prop :=
    ∀ S, real H S → D S ∈ H ∧ fits (D S) S
  let scheme {X : Type} (H : Set (X → Bool)) (D : Finset (X × Bool) → X → Bool)
      (k : ℕ) : Prop :=
    proper H D ∧ ∀ S, real H S → ∃ T ⊆ S, T.card ≤ k ∧ fits (D T) S
  let has {X : Type} (H : Set (X → Bool)) (k : ℕ) : Prop :=
    ∃ D : Finset (X × Bool) → X → Bool, scheme H D k
  exact ∃ C : ℕ, ∀ (X : Type) [Finite X] (A B : Set (X → Bool)) (k : ℕ),
    1 ≤ k → has A k → has B k →
    ∃ L : Finset (X × Bool) → X → Bool, proper (A ∪ B) L ∧
      ∀ S, real (A ∪ B) S → ∃ K ⊆ S, K.card ≤ C*k ∧ ∃ w : Finset (X × Bool) → ℝ,
        (∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1 ∧
        ∀ p ∈ S, (3:ℝ)/4 ≤ ∑ U ∈ K.powerset, if L U p.1 = p.2 then w U else 0) := by
  classical
  refine ⟨4178,?_⟩
  intro X _ A B k hk hA hB
  obtain ⟨D₀,hp₀,hc₀⟩ := hA
  obtain ⟨D₁,hp₁,hc₁⟩ := hB
  let : Fintype (X × Bool) := Fintype.ofFinite _
  let e := Fintype.equivFin (X × Bool)
  let : LinearOrder (X × Bool) := LinearOrder.lift' e e.injective
  let H (i : Bool) := if i then B else A
  let D (i : Bool) := if i then D₁ else D₀
  let ok (i : Bool) (T : Finset (X × Bool)) := D i T ∈ H i
  let test (i : Bool) (T : Finset (X × Bool)) (p : X × Bool) :=
    decide (D i T p.1 = p.2)
  have available (U : Finset (X × Bool)) (f : X → Bool) (hf : f ∈ A ∪ B)
      (hU : ∀ p ∈ U, f p.1 = p.2) : ∃ x, GV.Good test ok k U x := by
    rcases hf with hf | hf
    · obtain ⟨T,ht,hc,hh⟩ := hc₀ U ⟨f,hf,hU⟩
      have hz := (hp₀ T ⟨f,hf,fun p hp => hU p (ht hp)⟩).1
      exact ⟨(false,T),ht,hc,hz,fun p hp => decide_eq_true (hh p hp)⟩
    · obtain ⟨T,ht,hc,hh⟩ := hc₁ U ⟨f,hf,hU⟩
      have hz := (hp₁ T ⟨f,hf,fun p hp => hU p (ht hp)⟩).1
      exact ⟨(true,T),ht,hc,hz,fun p hp => decide_eq_true (hh p hp)⟩
  obtain ⟨s,hs,hv⟩ := GV.combine hk test ok
  let L := fun U => D (s U).1 (s U).2
  refine ⟨L,?_,?_⟩
  · rintro U ⟨f,hf,hU⟩
    have hu := hs U (available U f hf hU)
    constructor
    · have hm : L U ∈ H (s U).1 := hu.2.2.1
      apply (show H (s U).1 ⊆ A ∪ B by
        unfold H
        split
        · exact Set.subset_union_right
        · exact Set.subset_union_left)
      exact hm
    · exact fun p hp => of_decide_eq_true (hu.2.2.2 p hp)
  · rintro S ⟨f,hf,hS⟩
    obtain ⟨K,hK,hc,w,hw,ht,h⟩ := hv S
      (fun U hU => available U f hf (fun p hp => hS p (hU hp)))
    refine ⟨K,hK,hc,w,hw,ht,?_⟩
    intro p hp
    simpa only [test, L, decide_eq_true_eq] using h p hp
