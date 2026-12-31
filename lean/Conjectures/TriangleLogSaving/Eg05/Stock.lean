import Conjectures.TriangleLogSaving.Eg05.Recover

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05.Finish
open EG05.Fourier EG05.Uniform

abbrev Candidate := Σ _ : Slot, Walk

variable {C B : ℕ} {s : Site C B} {c : ℝ}

def number (s : Site C B) (p : Candidate) := (frameOf s p.1 p.2).n
def draw (s : Site C B) (p : Candidate) := (frameOf s p.1 p.2).cycle p.2.2

structure Stock (s : Site C B) (c : ℝ) (U : Finset Candidate) : Prop where
  many : (s.h:ℝ)^2 * (yieldAt B c * (s.T:ℝ)^32) ≤ height s.M^4*U.card
  target : ∀ p ∈ U, Target s.T (number s p)
  valid : ∀ p ∈ U, good (number s p) (draw s p)
  distinct : ∀ p ∈ U, ∀ q ∈ U, number s p = number s q →
    ∀ i j, draw s p i = draw s q j → p = q

lemma stock (s : Site C B) (tr : Transfers C) (ha : AmpBudget c) :
    ∃ U, Stock s c U := by
  let R : Slot → Finset Walk :=
    fun u => if hu : u ∈ s.slots then (s.panel_sample tr ha hu).choose else ∅
  have hr (u : Slot) (hu : u ∈ s.slots) :
      (∀ w ∈ R u, s.Selected u w) ∧ tagsApart (R u) ∧
      yieldAt B c * (s.T:ℝ)^32 ≤ height s.M^4*(R u).card := by
    unfold R
    rw [dite_eq_left hu]
    exact (s.panel_sample tr ha hu).choose_spec
  let U := s.slots.sigma R
  have hh (p : Candidate) (hp : p ∈ U) : Built s p.1 p.2 (frameOf s p.1 p.2) :=
    ((hr p.1 (mem_sigma.mp hp).1).1 _ (mem_sigma.mp hp).2).frame
  refine ⟨U,⟨?_,fun p hp => (hh p hp).num,fun p hp => (hh p hp).good_frame,?_⟩⟩
  · have he := sum_le_sum (fun u hu => (hr u hu).2.2)
    rw [sum_const,nsmul_eq_mul,s.slots_size,Nat.cast_pow,←mul_sum] at he
    rw [show U = s.slots.sigma R from rfl,card_sigma,Nat.cast_sum]
    exact he
  · rintro ⟨u,w⟩ hw ⟨v,y⟩ hy hn i j he
    obtain ⟨eq,ht⟩ := (hh _ hw).recover (hh _ hy) hn he
    change u = v at eq
    subst v
    have ht' := (hr u (mem_sigma.mp hw).1).2.1 w (mem_sigma.mp hw).2 y (mem_sigma.mp hy).2
    have e : w = y := by_contra fun hn => ht' hn i ht
    rw [e]

variable {U : Finset Candidate} {n : ℕ}
def layer (s : Site C B) (U : Finset Candidate) (n : ℕ) := U.filter (fun p => number s p = n)

namespace Stock
variable (h : Stock s c U)
include h

lemma inhabited : U.Nonempty := by
  have hp := yieldAt_pos B c
  have hh := s.hp
  have ht := s.tp
  have hl : 0 < height s.M^4*U.card := lt_of_lt_of_le (by positivity) h.many
  exact card_pos.mp (Nat.cast_pos.mp (pos_of_mul_pos_right hl (by positivity)))

lemma maximal :
    ∃ n, Target s.T n ∧ U.card ≤ s.T^16 * (layer s U n).card := by
  let V := U.image (number s)
  have hv : V.Nonempty := h.inhabited.image _
  have hx (n : ℕ) (hn : n ∈ V) : Target s.T n := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    exact h.target p hp
  have he : V ⊆ Icc 1 (s.T^16) := by
    intro n hn
    exact mem_Icc.mpr ⟨s.sp.trans_le ((hx _ hn).big s.regime),(hx _ hn).high⟩
  have hl : V.card ≤ s.T^16 := by
    simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card he
  obtain ⟨n,hn,hm⟩ := V.exists_max_image (fun n => (layer s U n).card) hv
  refine ⟨n,hx _ hn,?_⟩
  apply le_trans _ (Nat.mul_le_mul_right (layer s U n).card hl)
  have ht := sum_le_sum hm
  rw [sum_const,smul_eq_mul] at ht
  exact (card_eq_sum_card_image (number s) U).le.trans ht

end Stock
end EG05.Finish
end
