import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.Data.Finsupp.WellFounded
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Nilpotent.Defs

/-!
# The Artin–Schreier step of the H.1 estimates (node A3)

Source: `h1-full-proof-audit.md`, §3, from "Their exact reduced relation is" (equation (3)) to
"…either all to be units or all to vanish in the residue field" (equation (4) and the paragraph
after it). There `Z_{s,0} = Y_{s,0} + n_s Y_{prev(s),0}^{p^{g_s}}` and `Z_{s,i} = Y_{s,i}` for
`i > 0`, with `n_s` a unit (3), and over the residue field `ψ̄ − ψ̄^p = ∑ b̂_{s,i} Z̄_{s,i}` (4).
The source concludes: "A polynomial solution of this equation with zero constant term is unique
[…]. Along each chain of p-powers the coefficients must telescope to zero. Equation (3) then
forces `b̂_(s,i)` into the maximal ideal for `i > 0` and forces the constant row coefficients
`b̂_(s,0)` either all to be units or all to vanish in the residue field."

This file proves these statements for polynomials `ψ : MvPolynomial σ k` over a commutative ring
`k` of prime characteristic `p` (reduced, or a domain, where stated).

* `coeff_single_one_eq`, `coeff_single_pow_succ_sub`,
  `coeff_single_pow_eq_zero_of_totalDegree_le`: the recursion for the pure-power coefficients
  `c v j = ψ.coeff (single v (p ^ j))` of a solution of `ψ - ψ ^ p = Λ`, and their vanishing
  for large `j`.
* `coeff_single_one_eq_zero`: a variable of which no `p ^ j`-th power (`j ≥ 1`) occurs in `Λ`
  has coefficient zero in `Λ`.
* `coeff_single_pow_eq_neg_pow`: if exactly one exponent `p ^ g` (`g ≥ 1`) is allowed, the
  coefficient of `X v ^ p ^ g` in `Λ` is `-(coeff of X v) ^ p ^ g`.
* `rhs`, `rhs_row_relation`, `rhs_coeff_eq_zero_and_all_or_none`: the right-hand side of (4)
  rewritten by (3), and the conclusion of the source for it.
* `eq_of_sub_pow_eq`, `eq_of_sub_pow_eq_of_coeff_zero`: uniqueness of the solution.
-/

namespace Raynaud.ArtinSchreierStep

open MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime] {k : Type*} [CommRing k] [CharP k p] {σ : Type*}

/-- In characteristic `p` the coefficient of `ψ ^ p` at the monomial `p • m` is the `p`-th power
of the coefficient of `ψ` at `m` (the fact behind "along each chain of p-powers", audit §3). -/
theorem coeff_smul_pow_char (ψ : MvPolynomial σ k) (m : σ →₀ ℕ) :
    (ψ ^ p).coeff (p • m) = (ψ.coeff m) ^ p := by
  have : ExpChar k p := ExpChar.prime hp.out
  rw [← map_frobenius_expand p, coeff_map, coeff_expand_smul p hp.out.ne_zero, frobenius_def]

/-- In characteristic `p` the coefficient of `ψ ^ p` at a monomial with an exponent not
divisible by `p` is zero (audit §3, equation (4)). -/
theorem coeff_pow_char_of_not_dvd (ψ : MvPolynomial σ k) {m : σ →₀ ℕ} {i : σ}
    (h : ¬ p ∣ m i) : (ψ ^ p).coeff m = 0 := by
  have : ExpChar k p := ExpChar.prime hp.out
  rw [← map_frobenius_expand p, coeff_map, coeff_expand_of_not_dvd _ h, map_zero]

/-- The coefficient of `X v ^ p ^ (j + 1)` in `ψ ^ p` is the `p`-th power of the coefficient of
`X v ^ p ^ j` in `ψ` (audit §3, the chains of `p`-powers). -/
theorem coeff_single_pow_succ_pow_char (ψ : MvPolynomial σ k) (v : σ) (j : ℕ) :
    (ψ ^ p).coeff (Finsupp.single v (p ^ (j + 1))) =
      (ψ.coeff (Finsupp.single v (p ^ j))) ^ p := by
  rw [← coeff_smul_pow_char, Finsupp.smul_single, smul_eq_mul, pow_succ']

/-- The coefficient of `X v` in `ψ ^ p` is zero (audit §3, equation (4)). -/
theorem coeff_single_one_pow_char (ψ : MvPolynomial σ k) (v : σ) :
    (ψ ^ p).coeff (Finsupp.single v 1) = 0 := by
  apply coeff_pow_char_of_not_dvd ψ (i := v)
  rw [Finsupp.single_eq_same]
  exact hp.out.not_dvd_one

/-- (S1, start) If `ψ - ψ ^ p = Λ`, the coefficients of `X v` in `ψ` and in `Λ` agree
(audit §3, equation (4)). -/
theorem coeff_single_one_eq {ψ Λ : MvPolynomial σ k} (h : ψ - ψ ^ p = Λ) (v : σ) :
    ψ.coeff (Finsupp.single v 1) = Λ.coeff (Finsupp.single v 1) := by
  rw [← h]
  change _ = ψ.coeff _ - (ψ ^ p).coeff _
  rw [coeff_single_one_pow_char, sub_zero]

/-- (S1, recursion) If `ψ - ψ ^ p = Λ`, the pure-power coefficients
`c j = ψ.coeff (single v (p ^ j))` satisfy
`c (j + 1) - c j ^ p = Λ.coeff (single v (p ^ (j + 1)))`
(audit §3: "along each chain of p-powers the coefficients must telescope"). -/
theorem coeff_single_pow_succ_sub {ψ Λ : MvPolynomial σ k} (h : ψ - ψ ^ p = Λ) (v : σ) (j : ℕ) :
    ψ.coeff (Finsupp.single v (p ^ (j + 1))) - (ψ.coeff (Finsupp.single v (p ^ j))) ^ p =
      Λ.coeff (Finsupp.single v (p ^ (j + 1))) := by
  rw [← h]
  change _ = ψ.coeff _ - (ψ ^ p).coeff _
  rw [coeff_single_pow_succ_pow_char]

omit [CharP k p] in
/-- (S1, finiteness) The coefficient of `X v ^ p ^ j` in a polynomial `ψ` is zero as soon as
`j` is at least the total degree of `ψ` (audit §3: the solution is a polynomial). -/
theorem coeff_single_pow_eq_zero_of_totalDegree_le (ψ : MvPolynomial σ k) (v : σ) {j : ℕ}
    (hj : ψ.totalDegree ≤ j) : ψ.coeff (Finsupp.single v (p ^ j)) = 0 := by
  apply coeff_eq_zero_of_totalDegree_lt
  rw [Finsupp.support_single _ (pow_ne_zero _ hp.out.ne_zero), Finset.sum_singleton,
    Finsupp.single_eq_same]
  exact lt_of_le_of_lt hj (Nat.lt_pow_self hp.out.one_lt)

omit [CharP k p] in
/-- A chain `c (j + 1) = c j ^ p` (`j ≥ g`) of pure-power coefficients of a polynomial over a
reduced ring starts with `c g = 0`: otherwise it never stops (audit §3: "along each chain of
p-powers the coefficients must telescope to zero"). -/
theorem coeff_single_pow_eq_zero_of_chain [IsReduced k] (ψ : MvPolynomial σ k) (v : σ) (g : ℕ)
    (hc : ∀ j, g ≤ j → ψ.coeff (Finsupp.single v (p ^ (j + 1))) =
      (ψ.coeff (Finsupp.single v (p ^ j))) ^ p) :
    ψ.coeff (Finsupp.single v (p ^ g)) = 0 := by
  have key : ∀ i, ψ.coeff (Finsupp.single v (p ^ (g + i))) =
      (ψ.coeff (Finsupp.single v (p ^ g))) ^ p ^ i := by
    intro i
    induction i with
    | zero => rw [add_zero, pow_zero, pow_one]
    | succ i ih => rw [← add_assoc, hc _ (Nat.le_add_right g i), ih, ← pow_mul, ← pow_succ]
  have h0 := key ψ.totalDegree
  rw [coeff_single_pow_eq_zero_of_totalDegree_le ψ v (Nat.le_add_left _ g)] at h0
  exact eq_zero_of_pow_eq_zero h0.symm

/-- (S2) If `ψ - ψ ^ p = Λ` over a reduced ring of characteristic `p` and no power
`X v ^ p ^ j` with `j ≥ 1` occurs in `Λ`, then `X v` does not occur in `Λ` either. This is
"forces `b̂_(s,i)` into the maximal ideal for `i > 0`" (audit §3, after equation (4)). -/
theorem coeff_single_one_eq_zero [IsReduced k] {ψ Λ : MvPolynomial σ k} (h : ψ - ψ ^ p = Λ)
    (v : σ) (hΛ : ∀ j, 1 ≤ j → Λ.coeff (Finsupp.single v (p ^ j)) = 0) :
    Λ.coeff (Finsupp.single v 1) = 0 := by
  rw [← coeff_single_one_eq h]
  have h0 := coeff_single_pow_eq_zero_of_chain ψ v 0 (fun j _ => by
    have h1 := coeff_single_pow_succ_sub h v j
    rw [hΛ (j + 1) (Nat.le_add_left 1 j), sub_eq_zero] at h1
    exact h1)
  rwa [pow_zero] at h0

/-- (S3) If `ψ - ψ ^ p = Λ` over a reduced ring of characteristic `p` and the only power
`X v ^ p ^ j` with `j ≥ 1` allowed to occur in `Λ` is `X v ^ p ^ g` (`g ≥ 1`), then its
coefficient is `-(coeff of X v in Λ) ^ p ^ g` (audit §3: the chain of `p`-powers of the variable
`v` telescopes to zero). -/
theorem coeff_single_pow_eq_neg_pow [IsReduced k] {ψ Λ : MvPolynomial σ k} (h : ψ - ψ ^ p = Λ)
    (v : σ) {g : ℕ} (hg : 1 ≤ g)
    (hΛ : ∀ j, 1 ≤ j → j ≠ g → Λ.coeff (Finsupp.single v (p ^ j)) = 0) :
    Λ.coeff (Finsupp.single v (p ^ g)) = -(Λ.coeff (Finsupp.single v 1)) ^ p ^ g := by
  have low : ∀ j, j < g → ψ.coeff (Finsupp.single v (p ^ j)) =
      (Λ.coeff (Finsupp.single v 1)) ^ p ^ j := by
    intro j
    induction j with
    | zero => intro _; rw [pow_zero, pow_one, coeff_single_one_eq h]
    | succ j ih =>
      intro hj
      have h1 := coeff_single_pow_succ_sub h v j
      rw [hΛ (j + 1) (by omega) (by omega), sub_eq_zero] at h1
      rw [h1, ih (by omega), ← pow_mul, ← pow_succ]
  have hz : ψ.coeff (Finsupp.single v (p ^ g)) = 0 :=
    coeff_single_pow_eq_zero_of_chain ψ v g (fun j hj => by
      have h1 := coeff_single_pow_succ_sub h v j
      rw [hΛ (j + 1) (by omega) (by omega), sub_eq_zero] at h1
      exact h1)
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  have h1 := coeff_single_pow_succ_sub h v g'
  rw [hz, low g' (by omega), ← pow_mul, ← pow_succ, zero_sub] at h1
  exact h1.symm

section Cyclic

variable {S ι : Type*} [Fintype S] [Fintype ι]

/-- The right-hand side of equation (4) of audit §3 rewritten by equation (3): with variables
`Y_{s,0} = X (inl s)` and `Y_{s,i} = X (inr i)` (`i > 0`), it is
`∑ s, b s * (Y_{s,0} + n s * Y_{prev s,0} ^ p ^ g s) + ∑ i, b' i * X (inr i)`. -/
noncomputable def rhs (p : ℕ) (prev : Equiv.Perm S) (g : S → ℕ) (n b : S → k) (b' : ι → k) :
    MvPolynomial (S ⊕ ι) k :=
  ∑ s, C (b s) * (X (Sum.inl s) + C (n s) * X (Sum.inl (prev s)) ^ p ^ g s) +
    ∑ i, C (b' i) * X (Sum.inr i)

open scoped Classical in
omit hp [CharP k p] in
/-- The coefficients of `rhs` (audit §3, equations (3) and (4)), as sums of indicator terms. -/
theorem coeff_rhs (prev : Equiv.Perm S) (g : S → ℕ) (n b : S → k) (b' : ι → k)
    (m : S ⊕ ι →₀ ℕ) :
    (rhs p prev g n b b').coeff m =
      ∑ s, b s * ((if Finsupp.single (Sum.inl s) 1 = m then 1 else 0) +
        n s * (if Finsupp.single (Sum.inl (prev s)) (p ^ g s) = m then 1 else 0)) +
      ∑ i, b' i * (if Finsupp.single (Sum.inr i) 1 = m then 1 else 0) := by
  classical
  simp only [rhs, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sum, coeff_C_mul,
    coeff_X, coeff_X_pow]

omit [CharP k p] in
/-- The coefficient of `X (inr i)` in `rhs` is `b' i` (audit §3, equation (3): `Z_{s,i} =
Y_{s,i}` for `i > 0`). -/
theorem coeff_inr_one_rhs (prev : Equiv.Perm S) {g : S → ℕ} (n b : S → k) (b' : ι → k) (i : ι) :
    (rhs p prev g n b b').coeff (Finsupp.single (Sum.inr i) 1) = b' i := by
  classical
  have hp0 : p ≠ 0 := hp.out.ne_zero
  rw [coeff_rhs]
  simp [Finsupp.single_eq_single_iff, hp0]

omit [CharP k p] in
/-- No power `X (inr i) ^ p ^ j` with `j ≥ 1` occurs in `rhs` (audit §3, equation (3)). -/
theorem coeff_inr_pow_rhs (prev : Equiv.Perm S) {g : S → ℕ} (n b : S → k) (b' : ι → k) (i : ι)
    {j : ℕ} (hj : 1 ≤ j) :
    (rhs p prev g n b b').coeff (Finsupp.single (Sum.inr i) (p ^ j)) = 0 := by
  classical
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have h1 : (1 : ℕ) ≠ p ^ j := (Nat.one_lt_pow (by omega) hp.out.one_lt).ne
  rw [coeff_rhs]
  simp [Finsupp.single_eq_single_iff, hp0, h1]

omit [CharP k p] in
/-- The coefficient of `X (inl t)` in `rhs` is `b t`, the exponents `g s` being at least `1`
(audit §3, equation (3)). -/
theorem coeff_inl_one_rhs (prev : Equiv.Perm S) {g : S → ℕ} (hg : ∀ s, 1 ≤ g s) (n b : S → k)
    (b' : ι → k) (t : S) :
    (rhs p prev g n b b').coeff (Finsupp.single (Sum.inl t) 1) = b t := by
  classical
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hp1 : p ≠ 1 := hp.out.ne_one
  have hg0 : ∀ s, g s ≠ 0 := fun s => Nat.one_le_iff_ne_zero.mp (hg s)
  rw [coeff_rhs]
  simp [Finsupp.single_eq_single_iff, hp0, hp1, hg0]

omit [CharP k p] in
/-- The coefficient of `X (inl t) ^ p ^ j` (`j ≥ 1`) in `rhs` comes from the row `s` with
`prev s = t`: it is `b s * n s` if `g s = j` and zero otherwise (audit §3, equation (3)). A row
with `prev s = s` is allowed. -/
theorem coeff_inl_pow_rhs (prev : Equiv.Perm S) (g : S → ℕ) (n b : S → k) (b' : ι → k) (t : S)
    {j : ℕ} (hj : 1 ≤ j) :
    (rhs p prev g n b b').coeff (Finsupp.single (Sum.inl t) (p ^ j)) =
      if g (prev.symm t) = j then b (prev.symm t) * n (prev.symm t) else 0 := by
  classical
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have h1 : (1 : ℕ) ≠ p ^ j := (Nat.one_lt_pow (by omega) hp.out.one_lt).ne
  have h2 : ∀ s, Finsupp.single (Sum.inl (prev s) : S ⊕ ι) (p ^ g s) =
      Finsupp.single (Sum.inl t) (p ^ j) ↔ s = prev.symm t ∧ g s = j := by
    intro s
    rw [Finsupp.single_eq_single_iff]
    constructor
    · rintro (⟨h, h'⟩ | ⟨h, -⟩)
      · exact ⟨by rw [Equiv.eq_symm_apply]; exact Sum.inl.inj h,
          Nat.pow_right_injective hp.out.two_le h'⟩
      · exact absurd h (pow_ne_zero _ hp0)
    · rintro ⟨rfl, rfl⟩
      left
      simp
  rw [coeff_rhs]
  simp only [h2]
  simp [Finsupp.single_eq_single_iff, hp0, h1, ite_and]

/-- The row relation: if `ψ - ψ ^ p = rhs` over a reduced ring of characteristic `p`, then
`b s * n s = -(b (prev s)) ^ p ^ g s` for every row `s` (audit §3: the chain of `p`-powers of the
variable `Y_{prev s,0}` telescopes to zero). -/
theorem rhs_row_relation [IsReduced k] {prev : Equiv.Perm S} {g : S → ℕ} (hg : ∀ s, 1 ≤ g s)
    {n b : S → k} {b' : ι → k} {ψ : MvPolynomial (S ⊕ ι) k}
    (h : ψ - ψ ^ p = rhs p prev g n b b') (s : S) :
    b s * n s = -(b (prev s)) ^ p ^ g s := by
  have h1 := coeff_single_pow_eq_neg_pow h (Sum.inl (prev s)) (hg s) (fun j hj hne => by
    rw [coeff_inl_pow_rhs prev g n b b' (prev s) hj, Equiv.symm_apply_apply]
    exact ite_eq_right_iff.mpr (fun h' => absurd h'.symm hne))
  rw [coeff_inl_pow_rhs prev g n b b' (prev s) (hg s), Equiv.symm_apply_apply,
    coeff_inl_one_rhs prev hg] at h1
  simp only [↓reduceIte] at h1
  exact h1

/-- (S4) The conclusion of audit §3 after equation (4). Let the rows `S` form one cycle under
`prev`, let `g s ≥ 1` and `n s ≠ 0`. If `ψ - ψ ^ p = rhs` has a polynomial solution `ψ` over a
domain of characteristic `p`, then all `b' i` vanish ("forces `b̂_(s,i)` into the maximal ideal
for `i > 0`") and the `b s` are all zero or all non-zero ("forces the constant row coefficients
`b̂_(s,0)` either all to be units or all to vanish in the residue field"). -/
theorem rhs_coeff_eq_zero_and_all_or_none [IsDomain k] {prev : Equiv.Perm S}
    (hcyc : ∀ s t : S, ∃ m : ℕ, prev^[m] s = t) {g : S → ℕ} (hg : ∀ s, 1 ≤ g s)
    {n b : S → k} (hn : ∀ s, n s ≠ 0) {b' : ι → k} {ψ : MvPolynomial (S ⊕ ι) k}
    (h : ψ - ψ ^ p = rhs p prev g n b b') :
    (∀ i, b' i = 0) ∧ ((∀ s, b s = 0) ∨ ∀ s, b s ≠ 0) := by
  refine ⟨fun i => ?_, ?_⟩
  · rw [← coeff_inr_one_rhs (p := p) prev (g := g) n b b' i]
    exact coeff_single_one_eq_zero h _ (fun j hj => coeff_inr_pow_rhs prev n b b' i hj)
  have step : ∀ s, b (prev s) = 0 ↔ b s = 0 := by
    intro s
    have hrow := rhs_row_relation hg h s
    have hpg : p ^ g s ≠ 0 := pow_ne_zero _ hp.out.ne_zero
    constructor
    · intro h0
      rw [h0, zero_pow hpg, neg_zero] at hrow
      exact (mul_eq_zero.mp hrow).resolve_right (hn s)
    · intro h0
      rw [h0, zero_mul, zero_eq_neg] at hrow
      exact eq_zero_of_pow_eq_zero hrow
  have iter : ∀ (m : ℕ) (s : S), b (prev^[m] s) = 0 ↔ b s = 0 := by
    intro m s
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', step, ih]
  by_cases hall : ∀ s, b s = 0
  · exact Or.inl hall
  · right
    push Not at hall
    obtain ⟨s₀, hs₀⟩ := hall
    intro t
    obtain ⟨m, rfl⟩ := hcyc s₀ t
    rwa [Ne, iter]

end Cyclic

/-- A polynomial `d` in characteristic `p` with `d = d ^ p` and zero constant term is zero
(audit §3: "A polynomial solution of this equation with zero constant term is unique"). -/
theorem eq_zero_of_eq_pow_char {d : MvPolynomial σ k} (hd : d = d ^ p) (h0 : d.coeff 0 = 0) :
    d = 0 := by
  ext m
  change d.coeff m = 0
  induction m using WellFoundedLT.induction with
  | ind m ih =>
    by_cases hm : m = 0
    · rw [hm]; exact h0
    by_cases hdvd : ∀ i, p ∣ m i
    · obtain ⟨m', rfl⟩ : ∃ m', m = p • m' := by
        refine ⟨m.mapRange (· / p) (Nat.zero_div p), ?_⟩
        ext i
        simp [Nat.mul_div_cancel' (hdvd i)]
      have hm' : m' ≠ 0 := fun h' => hm (by rw [h', smul_zero])
      obtain ⟨i, hi⟩ : ∃ i, m' i ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hm' (Finsupp.ext hcon)
      have hlt : m' < p • m' := by
        refine lt_of_le_of_ne (fun j => ?_) (fun heq => ?_)
        · simpa using Nat.le_mul_of_pos_left (m' j) hp.out.pos
        · have h1 := DFunLike.congr_fun heq i
          simp only [Finsupp.smul_apply, smul_eq_mul] at h1
          have h2 := hp.out.two_le
          have h3 : 2 * m' i ≤ p * m' i := Nat.mul_le_mul_right _ h2
          omega
      rw [hd, coeff_smul_pow_char, ih m' hlt, zero_pow hp.out.ne_zero]
    · push Not at hdvd
      obtain ⟨i, hi⟩ := hdvd
      rw [hd]
      exact coeff_pow_char_of_not_dvd _ hi

/-- (S5) Uniqueness: two polynomials in characteristic `p` with the same constant term and the
same value of `ψ - ψ ^ p` are equal (audit §3, after equation (4)). -/
theorem eq_of_sub_pow_eq {ψ₁ ψ₂ : MvPolynomial σ k} (h : ψ₁ - ψ₁ ^ p = ψ₂ - ψ₂ ^ p)
    (h0 : ψ₁.coeff 0 = ψ₂.coeff 0) : ψ₁ = ψ₂ := by
  have : ExpChar k p := ExpChar.prime hp.out
  rw [← sub_eq_zero]
  apply eq_zero_of_eq_pow_char (p := p)
  · have hpow : (ψ₁ - ψ₂) ^ p = ψ₁ ^ p - ψ₂ ^ p := by
      simp only [← map_frobenius_expand p, map_sub]
    rw [hpow]
    linear_combination h
  · change ψ₁.coeff 0 - ψ₂.coeff 0 = 0
    rw [h0, sub_self]

/-- (S5, the source's form) "A polynomial solution of this equation with zero constant term is
unique" (audit §3, after equation (4)). -/
theorem eq_of_sub_pow_eq_of_coeff_zero {ψ₁ ψ₂ : MvPolynomial σ k}
    (h : ψ₁ - ψ₁ ^ p = ψ₂ - ψ₂ ^ p) (h₁ : ψ₁.coeff 0 = 0) (h₂ : ψ₂.coeff 0 = 0) : ψ₁ = ψ₂ :=
  eq_of_sub_pow_eq h (h₁.trans h₂.symm)

end Raynaud.ArtinSchreierStep
