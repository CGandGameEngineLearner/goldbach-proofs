import Mathlib
import Conjectures.ArxivProblems.PaleyCliqueGap.Quartic

namespace PaleyNeighbors

/-- Projective agreement bounds, including the point at infinity. -/
structure Cap (q m : ℕ) : Prop where
  first : 4*m ≤ q+2*Nat.sqrt q+1
  many : 243 ≤ q → m ≤ 2*Nat.sqrt q+10
  at343 : q = 343 → m ≤ 41
  at125 : q = 125 → m ≤ 20
  at81 : q = 81 → m ≤ 20

lemma Cap.mono {q m n : ℕ} (h : Cap q n) (hm : m ≤ n) : Cap q m := by
  rcases h with ⟨a,b,c,d,e⟩
  constructor <;> intros <;> omega

lemma Cap.small {q m : ℕ} (hq : 25 ≤ q) (hm : m ≤ 3) : Cap q m := by
  constructor <;> intros <;> omega

lemma finish {q r j : ℕ} (hn : q+1 ≤ 2*(r+j)) (h0 : 4*r+3 ≤ q+2*Nat.sqrt q)
    (h1 : (r:ℤ)*j ≤ j*(2*(Nat.sqrt q:ℤ)-1) + 2*((q:ℤ)-(2*(Nat.sqrt q:ℤ)-1)))
    (h2 : q % 4 = 1 → (r:ℤ)*36*j ≤
      25*(j*(2*(Nat.sqrt q:ℤ)-1) + ((q:ℤ)-(2*(Nat.sqrt q:ℤ)-1))) + ((q:ℤ)-10)*j) :
    Cap q (r+1) := by
  have s0 := Nat.sqrt_le q
  refine ⟨by omega,?_,?_,?_,?_⟩
  · intro hq
    have hs : 10*Nat.sqrt q ≤ q := by
      by_cases he : 10 ≤ Nat.sqrt q
      · exact (Nat.mul_le_mul_right _ he).trans s0
      · omega
    have hj : (q:ℤ)+1 ≤ 5*j := by omega
    by_contra! hgt
    have hr : 2*(Nat.sqrt q:ℤ)+10 ≤ r := by omega
    linarith only [mul_le_mul_of_nonneg_right hr (Int.natCast_nonneg j),h1,hj,
      Int.natCast_nonneg (Nat.sqrt q),Int.natCast_nonneg j]
  · rintro rfl
    rw [show Nat.sqrt 343 = 18 by norm_num] at h0 h1
    norm_num at h1
    by_contra! he
    have hj : (78:ℤ) ≤ j := by omega
    have hr : (41:ℤ) ≤ r := by omega
    have h₃ : (r:ℤ) ≤ 43 := by
      by_contra! he'
      have hu : (44:ℤ) ≤ r := by omega
      linarith only [h1,hj,mul_le_mul_of_nonneg_right hu (Int.natCast_nonneg j)]
    have h₄ : (129:ℤ) ≤ j := by omega
    linarith only [h1,h₄,mul_le_mul_of_nonneg_right hr (Int.natCast_nonneg j)]
  · rintro rfl
    specialize h2 (by decide)
    rw [show Nat.sqrt 125 = 11 by norm_num] at h0 h2
    norm_num at h2
    by_contra! he
    have hj : (27:ℤ) ≤ j := by omega
    have hr : (20:ℤ) ≤ r := by omega
    have h₃ : (r:ℤ) ≤ 21 := by
      by_contra! he'
      have hu : (22:ℤ) ≤ r := by omega
      linarith only [h2,hj,mul_le_mul_of_nonneg_right hu (Int.natCast_nonneg j)]
    have h₄ : (42:ℤ) ≤ j := by omega
    linarith only [h2,h₄,mul_le_mul_of_nonneg_right hr (Int.natCast_nonneg j)]
  · rintro rfl
    specialize h2 (by decide)
    rw [show Nat.sqrt 81 = 9 by norm_num] at h0 h2
    norm_num at h2
    by_contra! he
    have hj : (17:ℤ) ≤ j := by omega
    have hr : (20:ℤ) ≤ r := by omega
    linarith only [h2,hj,mul_le_mul_of_nonneg_right hr (Int.natCast_nonneg j)]


open Finset Polynomial
variable {K : Type*} [Field K] {T A V : Finset K} {q h : ℕ}

/-- Data on a rational line and its exterior. -/
structure Neighbors (T A V : Finset K) (q h : ℕ) : Prop extends Base T q h where
  two : (2 : K) ≠ 0
  big : 25 ≤ q
  shifted : ∀ z : K, (X-C z)^q = X^q-C (z^q)
  card : q + q % 4 + 2 ≤ 2 * (A.card + V.card) ∨
    q + q % 4 ≤ 2 * (A.card + V.card) ∧ q % 4 + 1 < 2 * V.card
  line : A ⊆ T
  nonempty : V.Nonempty
  exterior : ∀ v ∈ V, v ≠ v^q
  conjugate : ∀ v ∈ V, (v^q)^q = v
  meet : ∀ v ∈ V, ∀ t ∈ A, positive q h v t
  edge : ∀ v ∈ V, ∀ w ∈ V, (v-w)^(h+1) = (v^q-w^q)^(h+1)

namespace Neighbors

variable (B : Neighbors T A V q h) {v w : K}

include B
lemma no_pair (hq : q % 4 = 1) (hv : v ∈ V) (hw : w ∈ V) : v ≠ w^q := by
  rintro rfl
  have he := B.edge _ hv _ hw
  rw [B.conjugate _ hw,← neg_sub w (w^q)] at he
  have ho : Odd (h+1) := Nat.odd_iff.mpr (by have := B.half; omega)
  rw [ho.neg_pow] at he
  have hz : 2*(w-w^q)^(h+1) = 0 := by
    rw [two_mul]
    exact neg_eq_iff_add_eq_zero.mp he
  exact mul_ne_zero B.two (pow_ne_zero _ (sub_ne_zero.mpr (B.exterior w hw))) hz

lemma exceptions (hv : v ∈ V) :
    ∃ U : Finset K, U.card ≤ 2 ∧ (q % 4 = 1 → U.card ≤ 1) ∧
      ∀ w ∈ V, w ∉ U → v ≠ w ∧ v ≠ w^q := by
  classical
  by_cases hr : q % 4 = 1
  · refine ⟨{v},by simp,fun _ => by simp,?_⟩
    intro w hw h
    exact ⟨Ne.symm (mt mem_singleton.mpr h), B.no_pair hr hv hw⟩
  refine ⟨{v,v^q},card_le_two,fun eq => (hr eq).elim,?_⟩
  intro w hw hu
  constructor
  · intro he; exact hu (mem_insert.mpr (Or.inl he.symm))
  · intro he
    have he' : w = v^q := by rw [he,B.conjugate _ hw]
    exact hu (mem_insert.mpr (Or.inr (mem_singleton.mpr he')))


lemma coarse : 4*A.card + 3 ≤ q + 2*Nat.sqrt q := by
  classical
  obtain ⟨v,hv⟩ := B.nonempty
  obtain ⟨U,hU,hU',hex⟩ := B.exceptions hv
  have hA := few_positive B.toBase (B.exterior _ hv) A B.line (B.meet _ hv)
  have hlarge : U.card < V.card := by
    have := B.card
    have := B.half
    by_cases hq : q % 4 = 1
    · specialize hU' hq; omega
    · omega
  have hsub : ¬ V ⊆ U := fun he => hlarge.not_ge (card_le_card he)
  obtain ⟨w,hw,hwu⟩ := not_subset.mp hsub
  obtain ⟨hvw,hvw'⟩ := hex w hw hwu
  exact two_neighbors B.toBase B.two (lt_of_lt_of_le (by decide : 1<25) B.big) B.shifted
    (B.exterior _ hv) (B.conjugate _ hv) (B.exterior _ hw) (B.conjugate _ hw)
    hvw hvw' B.line (fun t ht => ⟨B.meet _ hv t ht,B.meet _ hw t ht⟩)

lemma moment (c b : ℤ) (a : ℕ) (ha : 2 ≤ a ∨ q % 4 = 1 ∧ 1 ≤ a)
    (hc : 0 ≤ c) (hb : 0 ≤ b) :
    (A.card:ℤ)*(c+b)^2*V.card ≤ c^2*(V.card*(2*(Nat.sqrt q:ℤ)-1) +
      a*((q:ℤ)-(2*(Nat.sqrt q:ℤ)-1))) + (b^2*q-2*c*b)*V.card := by
  let H : ℤ := 2*(Nat.sqrt q:ℤ)-1
  have hH : H ≤ q := by
    have hh := Nat.sqrt_le q
    unfold H
    have hl : 2*Nat.sqrt q ≤ q+1 := by nlinarith
    omega
  have hu (v : K) (hv : v ∈ V) :
      ∑ w ∈ V, ∑ t ∈ T, sign q h v t * sign q h w t ≤ V.card*H + a*((q:ℤ)-H) := by
    obtain ⟨U,hU,hU',hex⟩ := B.exceptions hv
    have hUa : U.card ≤ a := ha.elim hU.trans (fun he => (hU' he.1).trans he.2)
    apply PaleyMoment.row hUa hH
    · intro w _
      calc
        _ ≤ ∑ _t ∈ T, (1:ℤ) := by
          apply sum_le_sum
          intro t _
          rcases sign_cases q h v t with he|he <;>
            rcases sign_cases q h w t with hf|hf <;> norm_num [he,hf]
        _ = _ := by simp [B.size]
    intro w hw hu
    exact correlation B.toBase B.two (lt_of_lt_of_le (by decide : 1<25) B.big) B.shifted
      (B.exterior _ hv) (B.conjugate _ hv) (B.exterior _ hw) (B.conjugate _ hw)
      (hex w hw hu).1 (hex w hw hu).2
  have he := PaleyMoment.estimate (g := sign q h) B.nonempty B.line
    (fun v hv t ht => sign_one (B.meet _ hv _ ht))
    (fun v hv => sign_sum B.toBase (B.exterior _ hv)) hu c b hc hb
  rwa [B.size] at he

theorem cap : Cap q (A.card+1) := by
  apply finish (j := V.card) _ B.coarse
  · simpa using B.moment 1 0 2 (Or.inl le_rfl) (by decide) (by decide)
  · intro hq
    simpa using B.moment 5 1 1 (Or.inr ⟨hq,le_rfl⟩) (by decide) (by decide)
  · have := B.card
    have := B.half
    omega

end Neighbors
end PaleyNeighbors
