import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.InsBase

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel BallDecouplingQ31 WindowCouplingQ31
open MeasureTheory Filter Topology Finset Equiv
open scoped Classical
noncomputable section


variable {d l : ℕ} {W : Type} {β : ℝ}

abbrev Bells (d l : ℕ) := List (E d l × ℝ)

def valid (β : ℝ) (L : Bells d l) :=
  (∀ p ∈ L, p.2 ∈ Set.Ioc 0 β) ∧ L.Pairwise (fun p q => p.2 < q.2)

def cnt (L : Bells d l) (z : E d l) (A : Set ℝ) :=
  (L.filter (fun p => decide (p.1 = z ∧ p.2 ∈ A))).length

def term (L : Bells d l) := (L.map (fun p => step d l p.1)).reverse.prod

def word (N : W → ℕ) (e : W → ℕ → E d l) (t : W → ℕ → ℝ) (w : W) :=
  (List.range (N w)).map (fun j => (e w j, t w j))

lemma word_term (N : W → ℕ) (e : W → ℕ → E d l) (t : W → ℕ → ℝ) (w : W) :
    term (word N e t w) = endp N e w := by
  simp [term,word,endp,Function.comp_def]

lemma word_cnt (N : W → ℕ) (e : W → ℕ → E d l) (t : W → ℕ → ℝ) (w : W)
    (z : E d l) (A : Set ℝ) :
    cnt (word N e t w) z A = num N e t w z A := by
  let f := fun j => decide (e w j = z ∧ t w j ∈ A)
  have hn := (List.nodup_range (n := N w)).filter f
  unfold word cnt num
  rw [List.filter_map, List.length_map]
  change ((List.range (N w)).filter f).length = _
  rw [← List.toFinset_card_of_nodup hn]
  apply congrArg Finset.card
  ext j
  simp [f]

lemma word_valid {N : W → ℕ} (e : W → ℕ → E d l) {t : W → ℕ → ℝ}
    (ht : Sorted β N t) (w : W) : valid β (word N e t w) := by
  constructor
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have h := ht w i (List.mem_range.mp hi)
    exact ⟨h.1,h.2.1⟩
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hJ : j < N w := by simpa [word] using hj
    simpa [word] using (ht w j hJ).2.2 i hij

lemma as_word (hd : 0 < d) {L : Bells d l} (hL : valid β L) :
    ∃ (N : Unit → ℕ) (e : Unit → ℕ → E d l) (t : Unit → ℕ → ℝ),
      Sorted β N t ∧ word N e t () = L := by
  let p : E d l × ℝ := ((fun _ => 0,⟨0,hd⟩),0)
  let x (i : ℕ) := if hi : i < L.length then L[i] else p
  refine ⟨fun _ => L.length, fun _ i => (x i).1, fun _ i => (x i).2,?_,?_⟩
  · intro _ i hi
    have h := hL.1 L[i] (List.getElem_mem _)
    simp only [x, dite_eq_left hi]
    refine ⟨h.1,h.2,?_⟩
    intro j hji
    have hj := hji.trans hi
    simp only [dite_eq_left hj]
    exact List.pairwise_iff_getElem.mp hL.2 j i hj hi hji
  · apply List.ext_getElem
    · simp [word]
    intro i hi hj
    simp [word,x,hj]

lemma cnt_decode (hd : 0 < d) (hβ : 0 < β) {L : Bells d l} (hL : valid β L) :
    ∀ᶠ K : ℕ in atTop, Usha409.decode hd K
      (fun u i => cnt L u (Usha409.slot β K i)) = term L := by
  obtain ⟨N,e,t,ht,rfl⟩ := as_word hd hL
  simp only [word_cnt,word_term]
  exact Usha409.eventual_decode hd hβ (N ()) (e ()) (t ()) (ht ())

lemma cnt_sampled (hd : 0 < d) {L : W → Bells d l} (hL : ∀ w, valid β (L w)) :
    Usha409.sampled β (fun w => cnt (L w)) := by
  intro w
  obtain ⟨N,e,t,ht,hw⟩ := as_word hd (hL w)
  simp only [← hw,word_cnt]
  exact sampled e ht ()

end
end Hide801
