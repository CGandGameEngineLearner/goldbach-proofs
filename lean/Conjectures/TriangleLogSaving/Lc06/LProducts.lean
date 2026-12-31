import Conjectures.TriangleLogSaving.Lc06.LData
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Algebra.GCDMonoid.Nat

namespace LC06
open Finset

private lemma row_large {x : ℕ} (b : N ≤ 4*x ∧ 2*x < N) : D < x := by
  unfold D
  unfold N at b
  omega

theorem prime_row {x : ℕ} (b : N ≤ 4*x ∧ 2*x < N) (hc : (N-x).Prime) (hx : x.Prime) :
    admissible x ∧ (∀ d ∈ Finset.Icc 2 D, ¬d ∣ x) := by
  have hbig := row_large b
  refine ⟨⟨b.1,b.2,hc,?_,?_⟩,?_⟩
  · rw [hx.minFac_eq]
    exact lt_of_lt_of_le (show N < D^3 by decide) (Nat.pow_le_pow_left hbig.le 3)
  · intro he
    have hne : x.sqrt ≠ 1 := by
      intro h
      rw [h,one_pow] at he
      exact hx.ne_one he.symm
    rw [pow_two] at he
    exact Nat.not_prime_mul hne hne (he.symm ▸ hx)
  · intro d hd
    obtain ⟨h0,h1⟩ := mem_Icc.mp hd
    exact (Nat.prime_def_lt'.mp hx).2 d h0 (h1.trans_lt hbig)

theorem composite_row {x p q : ℕ} (b : N ≤ 4*x ∧ 2*x < N) (hc : (N-x).Prime)
    (hp : p.Prime) (hq : q.Prime) (h : x = p*q ∧ p < q ∧ N < p^3) :
    admissible x ∧ ¬x.Prime ∧ x.minFac = p ∧ (∀ d ∈ Finset.Icc 2 D, d ∣ x ↔ d = p ∨ d = q) := by
  have hbig := row_large b
  obtain ⟨rfl,hlt,hh⟩ := h
  have hpos : 1 < p*q := by unfold D at hbig; omega
  have hmin : (p*q).minFac = p := by
    have hm := Nat.minFac_prime hpos.ne'
    have he := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
    rcases hm.dvd_mul.mp (Nat.minFac_dvd (p*q)) with h₁|h₁
    · exact ((Nat.dvd_prime hp).mp h₁).resolve_left hm.ne_one
    · have h₂ := ((Nat.dvd_prime hq).mp h₁).resolve_left hm.ne_one
      omega
  refine ⟨⟨b.1,b.2,hc,by rwa [hmin],?_⟩, Nat.not_prime_mul hp.ne_one hq.ne_one, hmin, ?_⟩
  · intro he
    have hq' : q ∣ (p*q).sqrt := hq.dvd_of_dvd_pow (show q ∣ (p*q).sqrt^2 by
      rw [he]; exact dvd_mul_left q p)
    have hsq := Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.sqrt_pos.mpr (by omega)) hq') 2
    rw [he,pow_two] at hsq
    exact (Nat.not_le.mpr (Nat.mul_lt_mul_of_pos_right hlt hq.pos)) hsq
  · intro d hd
    obtain ⟨h0,h1⟩ := mem_Icc.mp hd
    constructor
    · intro hdiv
      obtain ⟨a,b,ha,hb,rfl⟩ := dvd_mul.mp hdiv
      rcases (Nat.dvd_prime hp).mp ha with rfl|rfl <;>
        rcases (Nat.dvd_prime hq).mp hb with rfl|rfl
      · omega
      · exact Or.inr (one_mul _)
      · exact Or.inl (mul_one _)
      · omega
    · rintro (rfl|rfl)
      · exact dvd_mul_right _ _
      · exact dvd_mul_left _ _

def RowCert (x Q g h : ℕ) : Prop :=
  admissible x ∧ (if x.Prime then 1 else 0) = g ∧
    (if x.minFac^5 ≤ N^2 then 1 else 0) = h ∧
    (∀ d ∈ Finset.Icc 2 D, (if d ∣ x then 1 else 0) = Q.factorization d) ∧ Q ≠ 0

def ColCert (j Q g h : ℕ) : Prop :=
  j ∈ A ∧ ((col j).filter Nat.Prime).card = g ∧
    ((col j).filter fun x => x.minFac^5 ≤ N^2).card = h ∧
    (∀ d ∈ Finset.Icc 2 D, ((col j).filter fun x => d ∣ x).card = Q.factorization d) ∧ Q ≠ 0

theorem rowP (x : ℕ) (hc : Nat.Prime (N-x)) (hx : Nat.Prime x)
    (hb : N ≤ 4*x ∧ 2*x < N) : RowCert x 1 1 0 := by
  obtain ⟨ha,hd⟩ := prime_row hb hc hx
  have hbig : N^2 < x.minFac^5 := by
    rw [hx.minFac_eq]
    exact lt_of_lt_of_le (show N^2 < D^5 by decide) (Nat.pow_le_pow_left (row_large hb).le 5)
  refine ⟨ha,ite_eq_left hx,ite_eq_right (not_le.mpr hbig),?_,one_ne_zero⟩
  intro d h
  rw [ite_eq_right (hd d h), Nat.factorization_one, Finsupp.zero_apply]

theorem rowC (x p q : ℕ) (hc : Nat.Prime (N-x)) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hb : N ≤ 4*x ∧ 2*x < N ∧ x = p*q ∧ p < q ∧ N < p^3) :
    RowCert x (if q ≤ D then p*q else p) 0 (if p^5 ≤ N^2 then 1 else 0) := by
  obtain ⟨ha,hn,hmin,hd⟩ := composite_row ⟨hb.1,hb.2.1⟩ hc hp hq hb.2.2
  refine ⟨ha,ite_eq_right hn,by rw [hmin],?_,?_⟩
  · intro d h
    have hdD := (mem_Icc.mp h).2
    have hpq := hb.2.2.2.1
    by_cases hqD : q ≤ D
    · rw [ite_eq_left hqD, Nat.factorization_mul hp.ne_zero hq.ne_zero,
        hp.factorization, hq.factorization, Finsupp.add_apply, Finsupp.single_apply,
        Finsupp.single_apply]
      simp only [hd d h]
      split_ifs <;> omega
    · rw [ite_eq_right hqD, hp.factorization, Finsupp.single_apply]
      simp only [hd d h]
      split_ifs <;> omega
  · split
    · exact mul_ne_zero hp.ne_zero hq.ne_zero
    · exact hp.ne_zero

private theorem tally_col (j : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((col j).filter P).card = (if P (entry j 0) then 1 else 0) +
      (if P (entry j 1) then 1 else 0) + (if P (entry j 2) then 1 else 0) := by
  have hi : Set.InjOn (entry j) (↑(range 3) : Set ℕ) := by
    intro x _ y _ h
    unfold entry at h
    exact Nat.mul_left_cancel (show 0 < k by decide) (show k*x = k*y by omega)
  rw [card_filter,col,sum_image hi]
  simp only [sum_range_succ, sum_range_zero, zero_add]

theorem column (j : ℕ) {l m n : ℕ} {a b c r s t : ℕ} (hj : j < k)
    (h₀ : RowCert (entry j 0) l a r) (h₁ : RowCert (entry j 1) m b s)
    (h₂ : RowCert (entry j 2) n c t) :
    ColCert j (l*m*n) (a+b+c) (r+s+t) := by
  refine ⟨mem_filter.mpr ⟨mem_range.mpr hj,?_⟩, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hi' := mem_range.mp hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · exact h₀.1
    · exact h₁.1
    · exact h₂.1
  · rw [tally_col,h₀.2.1,h₁.2.1,h₂.2.1]
  · rw [tally_col,h₀.2.2.1,h₁.2.2.1,h₂.2.2.1]
  · intro d hd
    rw [tally_col, h₀.2.2.2.1 d hd, h₁.2.2.2.1 d hd, h₂.2.2.2.1 d hd,
      Nat.factorization_mul (mul_ne_zero h₀.2.2.2.2 h₁.2.2.2.2) h₂.2.2.2.2,
      Nat.factorization_mul h₀.2.2.2.2 h₁.2.2.2.2, Finsupp.add_apply, Finsupp.add_apply]
  · exact mul_ne_zero (mul_ne_zero h₀.2.2.2.2 h₁.2.2.2.2) h₂.2.2.2.2

end LC06
