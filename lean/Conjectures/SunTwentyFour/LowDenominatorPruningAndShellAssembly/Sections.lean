import Mathlib
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.Pairing

noncomputable section
open Finset
open scoped Classical
namespace SunLow

variable {α I : Type} [DecidableEq α] (U : OrbitData α)

lemma split_divisor {D E : Multiset α} {d l : ℕ} (hD : D ∈ U.divisors d)
    (hE : E ∈ U.divisors (d+l)) (h : D ≤ E) : E-D ∈ U.divisors l := by
  obtain ⟨hc,hs⟩ := (U.memD _ _).mp hD
  obtain ⟨he,ht⟩ := (U.memD _ _).mp hE
  rw [U.memD]
  refine ⟨by rw [Multiset.card_sub h,he,hc];omega,?_⟩
  intro x y hy
  rw [Multiset.count_sub,Multiset.count_sub,hs _ _ hy,ht _ _ hy]

def incidence (s : Finset I) (Z : I → Multiset α) (D E : Multiset α) : ℕ :=
  (s.filter (fun i => Z i = D+E)).card

lemma row_total {s : Finset I} {Z : I → Multiset α} {d l : ℕ}
    (hz : ∀ i ∈ s, Z i ∈ U.divisors (d+l))
    (D : Multiset α) (hd : D ∈ U.divisors d) :
    ∑ E ∈ U.divisors l, incidence s Z D E =
      (s.filter (fun i => D ≤ Z i)).card := by
  let T := s.filter (fun i => D ≤ Z i)
  have he (E : Multiset α) : s.filter (fun i => Z i = D+E) =
      T.filter (fun i => Z i-D = E) := by
    ext i
    simp only [mem_filter,T]
    constructor
    · rintro ⟨h,he⟩
      rw [he,add_tsub_cancel_left]
      exact ⟨⟨h,le_self_add⟩,rfl⟩
    · rintro ⟨⟨h,hD⟩,rfl⟩
      exact ⟨h,(add_tsub_cancel_of_le hD).symm⟩
  unfold incidence
  simp_rw [he]
  rw [sum_card_fiberwise_eq_card_filter]
  apply congrArg Finset.card
  refine filter_true_of_mem fun i hi => ?_
  obtain ⟨h1,h2⟩ := mem_filter.mp hi
  exact split_divisor U hd (hz i h1) h2

lemma incidence_pair {s : Finset I} {Z : I → Multiset α} {d l m n : ℕ}
    (hz : ∀ i ∈ s, Z i ∈ U.divisors (d+l))
    (hd : ∀ D ∈ U.divisors d, (s.filter (fun i => D ≤ Z i)).card = m)
    (hl : ∀ E ∈ U.divisors l, (s.filter (fun i => E ≤ Z i)).card = n)
    {V : Type} [AddCommMonoid V] (v : α → V) (t : V)
    (ht : ∀ i ∈ s, ((Z i).map v).sum = t) :
    ∃ f : Multiset α → Multiset α → ℕ,
      (∀ D ∈ U.divisors d, ∑ E ∈ U.divisors l, f D E = m) ∧
      (∀ E ∈ U.divisors l, ∑ D ∈ U.divisors d, f D E = n) ∧
      ∀ D ∈ U.divisors d, ∀ E ∈ U.divisors l, f D E ≠ 0 →
        ((D+E).map v).sum = t := by
  refine ⟨incidence s Z,fun D hD => (row_total U hz D hD).trans (hd D hD),?_,?_⟩
  · intro E hE
    have hw : ∀ i ∈ s, Z i ∈ U.divisors (l+d) := by rw [add_comm l];exact hz
    refine Eq.trans ?_ ((row_total U hw E hE).trans (hl E hE))
    refine sum_congr rfl fun D _ => ?_
    unfold incidence
    rw [add_comm D]
  · intro D _ E _ he
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero he)
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    rw [← hi']
    exact ht i hi

end SunLow
