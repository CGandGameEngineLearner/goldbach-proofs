import Mathlib
import Conjectures.Erdos.DissociatedSevenOdds.Choose
import Conjectures.Erdos.DissociatedSevenOdds.CoreTransport

/-! Avoiding two prescribed triple sums in a balanced-free four. -/

namespace SevenOdd
open Finset
namespace Choose

variable {U E : ZS} {p : ℤ}

/-- At one extreme there is at most one forbidden partner.
If both targets occur at both extremes, both equal the sum of the extremes. -/
private lemma base_point (hn : U.Nonempty) (r s : ℤ) :
    ∃ a ∈ U, ∃ z : ℤ, ∀ b ∈ U, b ≠ z → a+b ≠ r ∧ a+b ≠ s := by
  have key : ∃ a ∈ U, r = s ∨ r-a ∉ U ∨ s-a ∉ U := by
    by_contra! bad
    obtain ⟨ne,hr,hs⟩ := bad (U.min' hn) (U.min'_mem hn)
    obtain ⟨_,hr',hs'⟩ := bad (U.max' hn) (U.max'_mem hn)
    have h₁ := U.le_max' _ hr
    have h₂ := U.le_max' _ hs
    have h₃ := U.min'_le _ hr'
    have h₄ := U.min'_le _ hs'
    omega
  obtain ⟨a,ha,he⟩ := key
  refine ⟨a,ha,?_⟩
  rcases he with he | he | he
  · exact ⟨r-a, fun _ _ _ => by omega⟩
  · refine ⟨s-a, fun b hb hne => ⟨?_,by omega⟩⟩
    intro eq
    exact he ((show b = r-a by omega) ▸ hb)
  · refine ⟨r-a, fun b hb hne => ⟨by omega,?_⟩⟩
    intro eq
    exact he ((show b = s-a by omega) ▸ hb)

private lemma good_pair (hn : 3 ≤ U.card) (r s : ℤ) :
    ∃ b ∈ U, ∃ c ∈ U, b < c ∧ b+c ≠ r ∧ b+c ≠ s := by
  obtain ⟨b,hb,c,hc,d,hd,bc,cd⟩ := three hn
  by_contra! bad
  have h₁ := bad b hb c hc bc
  have h₂ := bad b hb d hd (bc.trans cd)
  have h₃ := bad c hc d hd cd
  omega

private lemma two_normal (hp : residue U p 2) (hq : residue E (p+1) 2)
    (hn : 5 ≤ U.card) (he : E.Nonempty) (t u : ℤ) :
    ∃ Q ⊆ U ∪ E, Q.card = 4 ∧ BF Q ∧ t ∉ sums 3 Q ∧ u ∉ sums 3 Q := by
  obtain ⟨x,hx⟩ := he
  obtain ⟨a,ha,z,avoid⟩ := base_point (card_pos.mp (show 0 < U.card by omega)) (t-x) (u-x)
  have size : 3 ≤ ((U.erase a).erase z).card := by
    apply le_trans _ pred_card_le_card_erase
    rw [card_erase_of_mem ha]
    omega
  let forbid (v : ℤ) := v - (if 2 ∣ v-p then a else x)
  obtain ⟨b,hb,c,hc,bc,bt,bu⟩ := good_pair size (forbid t) (forbid u)
  simp only [mem_erase] at hb hc
  have ab := hb.2.1.symm
  have ac := hc.2.1.symm
  have fb := avoid _ hb.2.2 hb.1
  have fc := avoid _ hc.2.2 hc.1
  let R : ZS := {a,b,c}
  have hR : R ⊆ U := insert_subset ha (insert_subset hb.2.2 (singleton_subset_iff.mpr hc.2.2))
  have nR : R.card = 3 := card_eq_three.mpr ⟨a,b,c,ab,ac,bc.ne,rfl⟩
  have xp := hq _ hx
  have xn := (hp.mono hR).notMem (show ¬ 2 ∣ x-p by omega)
  have nq : (insert x R).card = 4 := by rw [card_insert_of_notMem xn,nR]
  have hbf := BF_insert (bf_of_card_le_three nR.le) (hp.mono hR) xp
  have hs : (insert x R).sum id = x+a+b+c := by
    rw [sum_insert xn, id_eq]
    unfold R
    rw [sum_insert (by simp [ab,ac]),sum_pair bc.ne]
    simp only [id_eq]
    omega
  have safe (v : ℤ) (B : a+b ≠ v-x) (C : a+c ≠ v-x) (D : b+c ≠ forbid v) :
      v ∉ sums 3 (insert x R) := by
    intro hv
    have hm := miss_triple nq hv
    rw [hs] at hm
    simp only [R,mem_insert,mem_singleton] at hm
    have pa := hp _ ha
    have pb := hp _ hb.2.2
    have pc := hp _ hc.2.2
    unfold forbid at D
    split at D <;> omega
  exact ⟨insert x R,insert_subset (mem_union_right _ hx) (hR.trans subset_union_left),
    nq,hbf,safe t fb.1 fc.1 bt,safe u fb.2 fc.2 bu⟩

end Choose

/-- Simultaneous avoidance of two triple sums. -/
theorem selectTwoTriples (S : ZS) (hn : 9 ≤ S.card) (t u : ℤ) :
    ∃ Q ⊆ S, Q.card = 4 ∧ BF Q ∧ t ∉ sums 3 Q ∧ u ∉ sums 3 Q := by
  obtain ⟨s,_⟩ := split_exists S (by omega)
  have ns := s.card
  have hl := s.large
  obtain ⟨Q,hQ,hc,hb,ht,hu⟩ := Choose.two_normal s.left s.right (by omega) s.E_nonempty
    ((t-(3 : ℕ)*s.a)/s.m) ((u-(3 : ℕ)*s.a)/s.m)
  refine ⟨affine s.a s.m Q, (affine_mono hQ).trans s.eq.symm.subset,
    (card_affine s.pos.ne').trans hc, (affine_BF s.pos.ne').mpr hb, ?_, ?_⟩
  · rw [affine_sums s.pos.ne']
    exact fun hm => ht (div_mem_of_mem_affine s.pos.ne' hm)
  · rw [affine_sums s.pos.ne']
    exact fun hm => hu (div_mem_of_mem_affine s.pos.ne' hm)

end SevenOdd
