import Mathlib
import Conjectures.SampleCompression.LinearVotingUnion.GVHighSelect
import Conjectures.SampleCompression.LinearVotingUnion.GVPairsRank
import Conjectures.SampleCompression.LinearVotingUnion.GVCubeTransport
import Conjectures.SampleCompression.LinearVotingUnion.GVGridLow

namespace GV

open Finset

variable {P : Type}

def Good (D : Bool → Finset P → P → Bool) (ok : Bool → Finset P → Prop) (k : ℕ)
    (U : Finset P) (x : Bool × Finset P) : Prop :=
  x.2 ⊆ U ∧ x.2.card ≤ k ∧ ok x.1 x.2 ∧ ∀ p ∈ U, D x.1 x.2 p = true

def Votes (L : Finset P → P → Bool) (S : Finset P) (m : ℕ) : Prop :=
  ∃ K ⊆ S, K.card ≤ m ∧ ∃ w : Finset P → ℝ,
    (∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1 ∧
    ∀ p ∈ S, (3:ℝ)/4 ≤ ∑ U ∈ K.powerset, if L U p = true then w U else 0

lemma point_mass {L : Finset P → P → Bool} {S U : Finset P} {m : ℕ}
    (hs : U ⊆ S) (hm : U.card ≤ m) (h : ∀ p ∈ S, L U p = true) :
    Votes L S m := by
  classical
  refine ⟨U, hs, hm, (fun V => if V = U then 1 else 0), ?_, ?_, ?_⟩
  · intro V _
    by_cases hv : V = U <;> simp [hv]
  · simp
  · intro p hp
    rw [sum_eq_single U]
    · rw [h p hp]
      norm_num
    · intro V _ hv
      simp [hv]
    · simp

/-- Use the color when it is legal. Otherwise choose a legal entry
for this message. No knowledge of the sample enters this choice. -/
theorem combine [LinearOrder P] {k : ℕ} (hk : 1 ≤ k)
    (D : Bool → Finset P → P → Bool) (ok : Bool → Finset P → Prop) :
    ∃ s : Finset P → Bool × Finset P,
      (∀ U, (∃ x, Good D ok k U x) → Good D ok k U (s U)) ∧
      ∀ S, (∀ U ⊆ S, ∃ x, Good D ok k U x) →
        Votes (fun U => D (s U).1 (s U).2) S (4178*k) := by
  classical
  obtain ⟨t,ht⟩ := High.select hk D
  let G := Good D ok k
  have hf (U : Finset P) : ∃ x, ((∃ y, G U y) → G U x) ∧ (G U (t U) → x = t U) := by
    by_cases h : G U (t U)
    · exact ⟨t U, fun _ => h, fun _ => rfl⟩
    by_cases hy : ∃ y, G U y
    · exact ⟨hy.choose, fun _ => hy.choose_spec, fun he => (h he).elim⟩
    exact ⟨t U, fun he => (hy he).elim, fun _ => rfl⟩
  choose s hs hkeep using hf
  refine ⟨s,hs,?_⟩
  intro S hS
  let L : Finset P → P → Bool := fun U => D (s U).1 (s U).2
  have hu (U : Finset P) (hU : U ⊆ S) : Good D ok k U (s U) := hs _ (hS U hU)
  have hL : ∀ U ⊆ S, ∀ p ∈ U, L U p = true := fun U hU => (hu U hU).2.2.2
  by_cases hsize : High.big k ≤ S.card
  · obtain ⟨⟨i,T⟩,hT,htc,ho,hall⟩ := hS S (Subset.refl _)
    by_cases hm : ∃ j R, R ⊆ S ∧ R.card ≤ k ∧ Pairs.Many S (D j R) (High.len k)
    · obtain ⟨j,R,hR,hr,hm'⟩ := hm
      obtain ⟨U,hU,hc,htU,he⟩ := ht S T R i j hsize hT hR htc hr hm'
      have hg : G U (t U) := by
        rw [he]
        exact ⟨htU,htc,ho,fun p hp => hall p (hU hp)⟩
      apply point_mass hU (by unfold High.len at hc; omega)
      rw [hkeep U hg,he]
      exact hall
    · have hr (U : Finset P) (hU : U ⊆ S) : ¬ Pairs.Many S (L U) (High.len k) := by
        intro h
        exact hm ⟨(s U).1,(s U).2,(hu U hU).1.trans hU,(hu U hU).2.1,h⟩
      obtain ⟨K,hK,hc,w,hw⟩ := Grid.low S L (2*High.len k) hL
        (fun U hU => Pairs.rank (hr U hU)) cube
      exact ⟨K,hK,by unfold High.len at hc; omega,w,hw⟩
  · exact point_mass (Subset.refl S) (by unfold High.big High.len at hsize; omega)
      (hL S (Subset.refl _))

end GV
