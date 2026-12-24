import Mathlib

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-! # Numerical data for the Häggkvist--Janssen certificate

The data follow page 301 of the original article. Natural subtraction is used
with explicit bounds in the supporting lemmas. The combinatorial certificate
is developed separately from the polynomial and graph-colouring interfaces.
-/


namespace LeanPool.ListEdgeColoringComplete

/-- Target total outdegree at an actual edge of the complete graph. -/
def targetDegree (n i j : ℕ) : ℕ :=
  if n - 1 ≤ i + j then n - 1 else n - 2

/-- Rank excluded from the extended star at vertex `i`. -/
def blockedRank (n i : ℕ) : ℕ :=
  if i < n / 2 then n - 2 - i else n - 1 - i + n / 2

theorem targetDegree_lt (n i j : ℕ) (hn : 2 ≤ n) :
    targetDegree n i j < n := by
  unfold targetDegree
  split <;> omega

theorem blockedRank_lt (n i : ℕ) (hn : 2 ≤ n) (hi : i < n) :
    blockedRank n i < n := by
  unfold blockedRank
  split <;> omega

end LeanPool.ListEdgeColoringComplete

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-! # The Häggkvist--Janssen local rank certificate

For the complete graph on the labels `0, …, n-1`, the edge `{u, v}` lies in the two
extended star cliques `C_u` and `C_v`. A *certificate* assigns to every ordered pair
`(u, v)` with `u ≠ v` a local rank (out-degree inside `C_u`), such that

* in every star `C_u` the ranks of the `n - 1` actual edges, together with the blocked
  value `blockedRank n u` (rank of the artificial vertex), are exactly `0, …, n-1`;
* the two local ranks of an edge add up to `targetDegree n u v`.

This file gives the closed-form certificate `localRank` and proves that it is the
*unique* certificate (`certificate_unique`). It supplies the combinatorial step
in our alternative presentation of the proof, rather than implementing the
article's Algorithm 3.2 as a separate procedure.

## Correspondence with the source

For distinct labels below `n`, write `d = (u + v) mod (n - 1)`
(`diagIndex`, the diagonal of the remark after
Algorithm 3.2). The canonical ranks of the edge are `⌊d/2⌋` (at its *low end*) and
`targetDegree - ⌊d/2⌋` (at the other end). The low end is the larger endpoint when `d` is
even and the smaller endpoint when `d` is odd (`IsLowEnd`).

The printed closed form of `α` on page 306 is incorrect in the case `i + j ≥ n - 1`: for
`n = 6` and the edge `(2,5)` it gives `(6,1)`, whose entries do not add up to
`ρ(2,5) = 5` (and `6` is not even a rank). The formula used here gives `(4,1)`, which is
what Algorithm 3.2 produces.

Algorithm 3.2 assigns the edges in the order: first by the low rank `⌊d/2⌋` (the loop
variable `i`), then by decreasing low end (`b = n - 1 - t`); the four stages of one
iteration are exactly four consecutive ranges of low ends. This is the order `Precedes`.
The uniqueness proof uses induction on this order and the arithmetic lemma `forcing`.
The article is the source of the theorem and certificate construction; the direct
rank-and-polynomial proof here is not a line-by-line formalization of its proof.
-/


namespace LeanPool.ListEdgeColoringComplete

/-- The diagonal `(u + v) mod (n - 1)` of the edge `{u, v}`, for `u, v < n`, `u ≠ v`. -/
def diagIndex (n u v : ℕ) : ℕ :=
  if n - 1 ≤ u + v then u + v - (n - 1) else u + v

/-- `u` is the low end of the edge `{u, v}` (the endpoint receiving the small rank). -/
def IsLowEnd (n u v : ℕ) : Prop :=
  (diagIndex n u v % 2 = 0 ↔ v < u)

instance (n u v : ℕ) : Decidable (IsLowEnd n u v) :=
  inferInstanceAs (Decidable (_ ↔ _))

/-- The canonical local rank of the edge `{u, v}` inside the star clique `C_u`. -/
def localRank (n u v : ℕ) : ℕ :=
  if IsLowEnd n u v then diagIndex n u v / 2 else targetDegree n u v - diagIndex n u v / 2

/-- The canonical rank row of the extended star `C_u`: the diagonal entry is the rank of
the artificial vertex, i.e. the blocked value. -/
def fullRank (n u v : ℕ) : ℕ :=
  if u = v then blockedRank n u else localRank n u v

/-- The low end of the edge `{u, v}`. -/
def lowEnd (n u v : ℕ) : ℕ :=
  if IsLowEnd n u v then u else v

/-- The edge `{u, v}` is processed strictly before `{u', v'}` by Algorithm 3.2. -/
def Precedes (n u v u' v' : ℕ) : Prop :=
  diagIndex n u v / 2 < diagIndex n u' v' / 2 ∨
    (diagIndex n u v / 2 = diagIndex n u' v' / 2 ∧ lowEnd n u' v' < lowEnd n u v)

/-- A numerical key whose order refines `Precedes`. -/
def edgeKey (n u v : ℕ) : ℕ :=
  diagIndex n u v / 2 * n + (n - 1 - lowEnd n u v)

section Arithmetic

variable {n u v w : ℕ}

theorem targetDegree_comm (n u v : ℕ) : targetDegree n u v = targetDegree n v u := by
  unfold targetDegree
  rw [Nat.add_comm]

theorem diagIndex_comm (n u v : ℕ) : diagIndex n u v = diagIndex n v u := by
  unfold diagIndex
  rw [Nat.add_comm]

theorem isLowEnd_iff_not (hv : v < n) (huv : u ≠ v) :
    IsLowEnd n u v ↔ ¬ IsLowEnd n v u := by
  unfold IsLowEnd diagIndex
  split_ifs <;> omega

theorem lowEnd_comm (n u v : ℕ) :
    lowEnd n u v = lowEnd n v u := by
  unfold lowEnd IsLowEnd diagIndex
  split_ifs <;> omega

theorem lowEnd_lt (hu : u < n) (hv : v < n) : lowEnd n u v < n := by
  unfold lowEnd
  split_ifs <;> omega

theorem edgeKey_comm (n u v : ℕ) :
    edgeKey n u v = edgeKey n v u := by
  unfold edgeKey
  rw [diagIndex_comm n u v, lowEnd_comm n u v]

theorem edgeKey_lt_of_precedes {u' v' : ℕ} (hu : u < n) (hv : v < n) (hu' : u' < n)
    (hv' : v' < n) (h : Precedes n u v u' v') : edgeKey n u v < edgeKey n u' v' := by
  have h1 := lowEnd_lt (n := n) hu hv
  have h2 := lowEnd_lt (n := n) hu' hv'
  unfold edgeKey
  rcases h with h | ⟨h, h'⟩
  · have : diagIndex n u v / 2 * n + n ≤ diagIndex n u' v' / 2 * n := by
      have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h)
      simpa [Nat.succ_mul] using this
    omega
  · rw [h]
    omega

/-- The two local ranks of an edge add up to the target degree `ρ`. -/
theorem localRank_add (hu : u < n) (hv : v < n) (huv : u ≠ v) :
    localRank n u v + localRank n v u = targetDegree n u v := by
  unfold localRank IsLowEnd targetDegree diagIndex
  split_ifs <;> omega

theorem localRank_lt (hu : u < n) (hv : v < n) : localRank n u v < n := by
  unfold localRank IsLowEnd targetDegree diagIndex
  split_ifs <;> omega

/-- No actual edge of `C_u` receives the blocked rank. -/
theorem localRank_ne_blockedRank (hu : u < n) (hv : v < n) (huv : u ≠ v) :
    localRank n u v ≠ blockedRank n u := by
  unfold localRank IsLowEnd targetDegree diagIndex blockedRank
  split_ifs <;> omega

/-- Distinct edges of `C_u` receive distinct ranks. -/
theorem localRank_injective (hu : u < n) (hv : v < n) (hw : w < n) (huv : u ≠ v)
    (huw : u ≠ w) (h : localRank n u v = localRank n u w) : v = w := by
  revert h
  unfold localRank IsLowEnd targetDegree diagIndex
  split_ifs <;> omega

theorem fullRank_lt (hu : u < n) (hv : v < n) : fullRank n u v < n := by
  unfold fullRank
  split_ifs with h
  · unfold blockedRank
    split_ifs <;> omega
  · exact localRank_lt hu hv

theorem fullRank_injective (hu : u < n) (hv : v < n) (hw : w < n)
    (h : fullRank n u v = fullRank n u w) : v = w := by
  unfold fullRank at h
  split_ifs at h with h1 h2 h2
  · omega
  · exact absurd h.symm (localRank_ne_blockedRank hu hw h2)
  · exact absurd h (localRank_ne_blockedRank hu hv h1)
  · exact localRank_injective hu hv hw h1 h2 h

/-- **Forced choice.** This is the arithmetic heart of the uniqueness argument of
pages 305--306. Let `{a, b}` be an edge with low end `b`. Suppose that some other edge
`{a, l}`, not processed before `{a, b}`, received the rank of `{a, b}` in `C_a`; then
the complementary rank at `l` is already used in `C_l` by an edge `{l, x}` that *was*
processed before `{a, b}`. -/
theorem forcing {a b l x : ℕ} (ha : a < n) (hb : b < n) (hl : l < n) (hx : x < n)
    (hab : ¬ IsLowEnd n a b) (hlb : l ≠ b) (hxl : x ≠ l) (hxa : x ≠ a)
    (hk : ¬ Precedes n a l a b)
    (hsum : localRank n l x + localRank n a b = targetDegree n a l) :
    Precedes n l x a b := by
  unfold Precedes lowEnd localRank at *
  unfold IsLowEnd targetDegree diagIndex at *
  split_ifs at * <;> omega

end Arithmetic

/-! ## Existence and uniqueness of the certificate on `Fin n` -/

section FinCertificate

variable {n : ℕ}

/-- The canonical rank row of the extended star `C_i`, as a map `Fin n → Fin n`. -/
def canonicalRow (i : Fin n) (j : Fin n) : Fin n :=
  ⟨fullRank n i j, fullRank_lt i.isLt j.isLt⟩

theorem canonicalRow_injective (i : Fin n) : Function.Injective (canonicalRow i) := by
  intro j k h
  exact Fin.ext (fullRank_injective i.isLt j.isLt k.isLt (congrArg Fin.val h))

/-- **Existence**: the canonical rows form a certificate. -/
theorem canonicalRow_spec :
    (∀ i : Fin n, Function.Injective (canonicalRow i)) ∧
    (∀ i : Fin n, (canonicalRow i i : ℕ) = blockedRank n i) ∧
    (∀ i j : Fin n, i ≠ j →
      (canonicalRow i j : ℕ) + canonicalRow j i = targetDegree n i j) := by
  refine ⟨canonicalRow_injective, fun i => by simp [canonicalRow, fullRank], ?_⟩
  intro i j hij
  have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  simp only [canonicalRow, fullRank, hij', (Ne.symm hij'), ite_false]
  exact localRank_add i.isLt j.isLt hij'

/-- **Uniqueness of the certificate.** Any family of rank rows (one bijection
`Fin n → Fin n` per extended star clique) that gives the artificial vertex of `C_i` its
blocked value and whose two local ranks at each edge add up to `ρ` is the canonical one. -/
theorem certificate_unique (r : Fin n → Fin n → Fin n)
    (hinj : ∀ i, Function.Injective (r i))
    (hdiag : ∀ i, (r i i : ℕ) = blockedRank n i)
    (hsum : ∀ i j, i ≠ j → (r i j : ℕ) + r j i = targetDegree n i j) :
    r = canonicalRow := by
  -- claim for an unordered edge
  let C : Fin n → Fin n → Prop := fun u v =>
    (r u v : ℕ) = localRank n u v ∧ (r v u : ℕ) = localRank n v u
  have hsurj : ∀ i, Function.Surjective (r i) := fun i =>
    Finite.injective_iff_surjective.mp (hinj i)
  have hcanSurj : ∀ i, Function.Surjective (canonicalRow (n := n) i) := fun i =>
    Finite.injective_iff_surjective.mp (canonicalRow_injective i)
  have key : ∀ k, ∀ u v : Fin n, u ≠ v → edgeKey n u v = k → C u v := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k IH =>
    intro u v huv hk
    have IH' : ∀ u' v' : Fin n, u' ≠ v' → ∀ a b : Fin n, a ≠ b →
        edgeKey n a b = k → Precedes n u' v' a b → C u' v' := by
      intro u' v' huv' a b _ hab hp
      exact IH _ (hab ▸ edgeKey_lt_of_precedes u'.isLt v'.isLt a.isLt b.isLt hp) u' v'
        huv' rfl
    -- the main step, for an orientation `(a, b)` with low end `b`
    have step : ∀ a b : Fin n, a ≠ b → edgeKey n a b = k → ¬ IsLowEnd n a b →
        (r a b : ℕ) = localRank n a b := by
      intro a b hab hk' hlow
      have habv : (a : ℕ) ≠ b := fun h => hab (Fin.ext h)
      obtain ⟨l, hl⟩ := hsurj a ⟨localRank n a b, localRank_lt a.isLt b.isLt⟩
      have hl' : (r a l : ℕ) = localRank n a b := congrArg Fin.val hl
      by_cases hlb : l = b
      · subst hlb; exact hl'
      exfalso
      have hlbv : (l : ℕ) ≠ b := fun h => hlb (Fin.ext h)
      have hla : l ≠ a := by
        intro h
        rw [h] at hl'
        exact localRank_ne_blockedRank a.isLt b.isLt habv (hl' ▸ hdiag a)
      have halv : (a : ℕ) ≠ l := fun h => hla (Fin.ext h).symm
      by_cases hp : Precedes n a l a b
      · have := (IH' a l (Ne.symm hla) a b hab hk' hp).1
        exact hlbv (localRank_injective a.isLt l.isLt b.isLt halv habv (this ▸ hl'))
      · have hs := hsum a l (Ne.symm hla)
        obtain ⟨x, hx⟩ := hcanSurj l (r l a)
        have hxv : (canonicalRow l x : ℕ) = r l a := congrArg Fin.val hx
        have hxl : x ≠ l := by
          intro h
          rw [h] at hxv
          have : r l l = r l a := by
            apply Fin.ext; rw [hdiag, ← hxv]; simp [canonicalRow, fullRank]
          exact hla (hinj l this)
        have hxlv : (x : ℕ) ≠ l := fun h => hxl (Fin.ext h)
        have hxr : localRank n l x = r l a := by
          rw [← hxv]; simp [canonicalRow, fullRank, Ne.symm hxlv]
        have hxa : x ≠ a := by
          intro h
          rw [h] at hxr
          have h1 := localRank_add a.isLt l.isLt halv
          have : localRank n a l = localRank n a b := by omega
          exact hlbv (localRank_injective a.isLt l.isLt b.isLt halv habv this)
        have hxav : (x : ℕ) ≠ a := fun h => hxa (Fin.ext h)
        have hf := forcing a.isLt b.isLt l.isLt x.isLt hlow hlbv hxlv hxav hp (by omega)
        have := (IH' l x (Ne.symm hxl) a b hab hk' hf).1
        exact hxa (hinj l (Fin.ext (by rw [this, hxr])))
    have huvv : (u : ℕ) ≠ v := fun h => huv (Fin.ext h)
    have hkey := edgeKey_comm n u v
    by_cases hlow : IsLowEnd n u v
    · have hvu := (isLowEnd_iff_not v.isLt huvv).mp hlow
      have h2 := step v u (Ne.symm huv) (hkey ▸ hk) hvu
      have hs := hsum u v huv
      have ha := localRank_add u.isLt v.isLt huvv
      exact ⟨by omega, h2⟩
    · have h1 := step u v huv hk hlow
      have hs := hsum u v huv
      have ha := localRank_add u.isLt v.isLt huvv
      exact ⟨h1, by omega⟩
  funext i j
  apply Fin.ext
  by_cases hij : i = j
  · subst hij
    rw [hdiag]
    simp [canonicalRow, fullRank]
  · have hijv : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    rw [(key _ i j hij rfl).1]
    simp [canonicalRow, fullRank, hijv]

end FinCertificate

end LeanPool.ListEdgeColoringComplete

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-! # The extended-star polynomial of the line graph of `K_V`

Fix a labelling `f : V ≃ Fin n`. The variables are the actual edges of the complete graph
on `V` together with one artificial vertex `inr u` for every `u : V`. The extended star
clique at `u` has the `n` members `starMember f u k` (`k : Fin n`): the edge `s(u, f⁻¹ k)`
when `f⁻¹ k ≠ u`, and the artificial vertex `inr u` when `f⁻¹ k = u`.

`starPoly f u` is the (transposed) Vandermonde determinant of the star at `u`, expanded as
a sum over permutations, and `graphPoly f` is the product of all of them. A nonzero value
of `graphPoly f` forces distinct values on every star (`starPoly_eval_ne_zero`), and the
coefficient of the certificate monomial is `±1` (`coeff_graphPoly_certificate`), by the
uniqueness of the certificate (`certificate_unique`).
-/


namespace LeanPool.ListEdgeColoringComplete

open MvPolynomial Finset

variable {V : Type*} [DecidableEq V] {n : ℕ}

/-- Variables: actual edges of the complete graph, and one artificial vertex per star. -/
abbrev StarVar (V : Type*) := (⊤ : SimpleGraph V).edgeSet ⊕ V

/-- The `k`-th member of the extended star clique at `u`. -/
def starMember (f : V ≃ Fin n) (u : V) (k : Fin n) : StarVar V :=
  if h : f.symm k = u then Sum.inr u
  else Sum.inl ⟨s(u, f.symm k), by simpa [eq_comm] using h⟩

theorem starMember_self (f : V ≃ Fin n) (u : V) : starMember f u (f u) = Sum.inr u := by
  simp [starMember]

theorem starMember_of_ne (f : V ≃ Fin n) {u w : V} (h : w ≠ u) :
    starMember f u (f w) = Sum.inl ⟨s(u, w), by simpa [eq_comm] using h⟩ := by
  simp [starMember, h]

theorem starMember_injective (f : V ≃ Fin n) (u : V) :
    Function.Injective (starMember f u) := by
  intro k k' h
  unfold starMember at h
  split_ifs at h with h1 h2 h2
  · exact f.symm.injective (h1.trans h2.symm)
  · simp only [Sum.inl.injEq, Subtype.mk.injEq, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
      Prod.swap_prod_mk] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · exact f.symm.injective h
    · exact absurd h h1

/-- The members of the star at `u` equal to a given artificial vertex. -/
theorem starMember_eq_inr (f : V ≃ Fin n) (u w : V) (k : Fin n) :
    starMember f u k = Sum.inr w ↔ u = w ∧ k = f u := by
  unfold starMember
  split_ifs with h
  · simp only [Sum.inr.injEq]
    constructor
    · rintro rfl; exact ⟨rfl, by rw [← h]; simp⟩
    · rintro ⟨rfl, -⟩; rfl
  · simp only [false_iff, not_and]
    rintro rfl rfl
    simp at h

/-- The members of the star at `u` equal to a given actual edge `s(a, b)`. -/
theorem starMember_eq_inl (f : V ≃ Fin n) (u a b : V) (k : Fin n)
    (hab : s(a, b) ∈ (⊤ : SimpleGraph V).edgeSet) :
    starMember f u k = Sum.inl ⟨s(a, b), hab⟩ ↔
      (u = a ∧ k = f b) ∨ (u = b ∧ k = f a) := by
  have hne : a ≠ b := by simpa using hab
  unfold starMember
  split_ifs with h
  · simp only [false_iff, not_or, not_and]
    constructor
    · rintro rfl rfl; exact hne (by simpa using h.symm)
    · rintro rfl rfl; exact hne (by simpa using h)
  · simp only [Sum.inl.injEq, Subtype.mk.injEq, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
      Prod.swap_prod_mk]
    constructor
    · rintro (⟨rfl, h2⟩ | ⟨rfl, h2⟩)
      · exact Or.inl ⟨rfl, by rw [← h2]; simp⟩
      · exact Or.inr ⟨rfl, by rw [← h2]; simp⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl ⟨rfl, by simp⟩
      · exact Or.inr ⟨rfl, by simp⟩

/-- The transposed Vandermonde determinant of the extended star at `u`, written out as a
sum over permutations: the member `k` gets exponent `π k`. -/
noncomputable def starPoly (f : V ≃ Fin n) (u : V) : MvPolynomial (StarVar V) ℚ :=
  ∑ π : Equiv.Perm (Fin n),
    C ((Equiv.Perm.sign π : ℤ) : ℚ) * ∏ k, X (starMember f u k) ^ (π k : ℕ)

/-- The product of the extended-star polynomials over all vertices. -/
noncomputable def graphPoly [Fintype V] (f : V ≃ Fin n) : MvPolynomial (StarVar V) ℚ :=
  ∏ u, starPoly f u

/-- The exponent vector of the term indexed by a family of permutations. -/
noncomputable def expo [Fintype V] (f : V ≃ Fin n) (P : V → Equiv.Perm (Fin n)) : StarVar V →₀ ℕ :=
  ∑ u, ∑ k, Finsupp.single (starMember f u k) (P u k : ℕ)

/-- The sign of the term indexed by a family of permutations. -/
noncomputable def termSign [Fintype V] (P : V → Equiv.Perm (Fin n)) : ℚ :=
  ∏ u, ((Equiv.Perm.sign (P u) : ℤ) : ℚ)

theorem eval_starPoly (f : V ≃ Fin n) (u : V) (x : StarVar V → ℚ) :
    eval x (starPoly f u) =
      (Matrix.vandermonde (fun k => x (starMember f u k))).det := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  simp only [starPoly, map_sum, map_mul, eval_C, map_prod, map_pow, eval_X]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  simp [Matrix.vandermonde]

/-- A nonzero value of a star polynomial forces distinct values on the star. -/
theorem starPoly_eval_ne_zero (f : V ≃ Fin n) (u : V) (x : StarVar V → ℚ)
    (h : eval x (starPoly f u) ≠ 0) :
    Function.Injective (fun k => x (starMember f u k)) := by
  rw [eval_starPoly] at h
  intro k k' hk
  by_contra hne
  exact h (Matrix.det_vandermonde_eq_zero_iff.mpr ⟨k, k', hk, hne⟩)

theorem graphPoly_eq [Fintype V] (f : V ≃ Fin n) :
    graphPoly f = ∑ P : V → Equiv.Perm (Fin n), monomial (expo f P) (termSign P) := by
  unfold graphPoly starPoly
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finset.prod_mul_distrib, ← map_prod]
  simp only [X_pow_eq_monomial]
  rw [Finset.prod_congr rfl fun u _ => (monomial_sum_one _ _).symm, ← monomial_sum_one,
    C_mul_monomial, mul_one]
  rfl

theorem expo_inr [Fintype V] (f : V ≃ Fin n) (P : V → Equiv.Perm (Fin n)) (u : V) :
    expo f P (Sum.inr u) = P u (f u) := by
  simp only [expo, Finsupp.finsetSum_apply, Finsupp.single_apply, starMember_eq_inr]
  rw [Fintype.sum_eq_single u, Fintype.sum_eq_single (f u)]
  · simp
  · intro k hk
    simp [hk]
  · intro w hw
    exact Finset.sum_eq_zero fun k _ => by simp [hw]

theorem expo_inl [Fintype V] (f : V ≃ Fin n) (P : V → Equiv.Perm (Fin n)) (a b : V)
    (hab : s(a, b) ∈ (⊤ : SimpleGraph V).edgeSet) :
    expo f P (Sum.inl ⟨s(a, b), hab⟩) = P a (f b) + P b (f a) := by
  have hne : a ≠ b := by simpa using hab
  simp only [expo, Finsupp.finsetSum_apply, Finsupp.single_apply, starMember_eq_inl]
  rw [Fintype.sum_eq_add a b hne, Fintype.sum_eq_single (f b), Fintype.sum_eq_single (f a)]
  · simp [hne, Ne.symm hne]
  · intro k hk
    simp [hk, Ne.symm hne]
  · intro k hk
    simp [hk, hne]
  · rintro w ⟨hwa, hwb⟩
    exact Finset.sum_eq_zero fun k _ => by simp [hwa, hwb]

theorem degree_expo [Fintype V] (f : V ≃ Fin n) (P : V → Equiv.Perm (Fin n)) :
    (expo f P).degree = Fintype.card V * ∑ k : Fin n, (k : ℕ) := by
  simp only [expo, map_sum, Finsupp.degree_single]
  rw [Finset.sum_congr rfl fun u _ => Equiv.sum_comp (P u) (fun k : Fin n => (k : ℕ))]
  simp

/-- The canonical family of permutations: the rank rows of the certificate. -/
noncomputable def canonicalPerm (f : V ≃ Fin n) (u : V) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (canonicalRow (f u))
    (Finite.injective_iff_bijective.mp (canonicalRow_injective _))

omit [DecidableEq V] in
theorem canonicalPerm_apply (f : V ≃ Fin n) (u : V) (k : Fin n) :
    canonicalPerm f u k = canonicalRow (f u) k := rfl

/-- Only the canonical family of permutations produces the certificate monomial. This is
where the uniqueness of the certificate enters. -/
theorem eq_canonicalPerm_of_expo_eq [Fintype V] (f : V ≃ Fin n) (P : V → Equiv.Perm (Fin n))
    (h : expo f P = expo f (canonicalPerm f)) : P = canonicalPerm f := by
  have hr := certificate_unique (n := n) (fun i j => P (f.symm i) j)
    (fun i => (P (f.symm i)).injective)
    (fun i => by
      have := congrArg (fun m => m (Sum.inr (f.symm i))) h
      simp only [expo_inr, canonicalPerm_apply, Equiv.apply_symm_apply] at this
      rw [this]
      exact canonicalRow_spec.2.1 i)
    (fun i j hij => by
      have hne : f.symm i ≠ f.symm j := fun h' => hij (f.symm.injective h')
      have hab : s(f.symm i, f.symm j) ∈ (⊤ : SimpleGraph V).edgeSet := by simpa using hne
      have := congrArg (fun m => m (Sum.inl ⟨_, hab⟩)) h
      simp only [expo_inl, canonicalPerm_apply, Equiv.apply_symm_apply] at this
      rw [this]
      exact canonicalRow_spec.2.2 i j hij)
  funext u
  ext k
  have := congrFun (congrFun hr (f u)) k
  simpa [canonicalPerm_apply] using congrArg Fin.val this

omit [DecidableEq V] in
theorem termSign_ne_zero [Fintype V] (P : V → Equiv.Perm (Fin n)) : termSign P ≠ 0 := by
  unfold termSign
  rw [Finset.prod_ne_zero_iff]
  intro u _
  rcases Int.units_eq_one_or (Equiv.Perm.sign (P u)) with h | h <;> simp [h]

/-- **The certificate coefficient is `±1`.** -/
theorem coeff_graphPoly_certificate [Fintype V] (f : V ≃ Fin n) :
    (graphPoly f).coeff (expo f (canonicalPerm f)) = termSign (canonicalPerm f) := by
  rw [graphPoly_eq, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single (canonicalPerm f)]
  · simp
  · intro P _ hP
    exact ite_eq_right_iff.mpr fun h => absurd (eq_canonicalPerm_of_expo_eq f P h) hP
  · simp

theorem coeff_graphPoly_certificate_ne_zero [Fintype V] (f : V ≃ Fin n) :
    (graphPoly f).coeff (expo f (canonicalPerm f)) ≠ 0 := by
  rw [coeff_graphPoly_certificate]
  exact termSign_ne_zero _

/-- The total degree of the polynomial equals the degree of the certificate monomial. -/
theorem totalDegree_graphPoly [Fintype V] (f : V ≃ Fin n) :
    (graphPoly f).totalDegree = (expo f (canonicalPerm f)).degree := by
  apply le_antisymm
  · rw [graphPoly_eq]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun P _ => ?_)
    refine (totalDegree_monomial_le _ _).trans (le_of_eq ?_)
    change (expo f P).degree = _
    rw [degree_expo, degree_expo]
  · have hm : expo f (canonicalPerm f) ∈ (graphPoly f).support :=
      mem_support_iff.mpr (coeff_graphPoly_certificate_ne_zero f)
    exact le_totalDegree hm

end LeanPool.ListEdgeColoringComplete

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-! # Häggkvist--Janssen: the list chromatic index of `K_n` is at most `n`

Theorem 1.1 / Theorem 3.1 of Häggkvist--Janssen (CPC 6 (1997) 295--313): if every edge
of the complete graph on `n` vertices carries a list of at least `n` colours, there is a
proper edge colouring (a colouring of the line graph) choosing every colour from its list.

This is an alternative presentation of the proof, not a literal formalization
of the article's argument. It applies Mathlib's combinatorial Nullstellensatz
to the product of the
extended-star Vandermonde polynomials (`graphPoly`), whose certificate coefficient is
`±1` (`coeff_graphPoly_certificate`). The colours are encoded injectively into `ℚ`; the
artificial star vertices receive the artificial lists `{0, …, n-1}`, and only the values
at actual edges are transported back. Graphs with at most one vertex have no edges and
are handled separately.
-/


namespace LeanPool.ListEdgeColoringComplete

open MvPolynomial Finset

variable {V : Type*} [DecidableEq V] {n : ℕ}

omit [DecidableEq V] in
/-- With at most one vertex the complete graph has no edges. -/
theorem isEmpty_edgeSet_top_of_card_le_one [Fintype V] (h : Fintype.card V ≤ 1) :
    IsEmpty (⊤ : SimpleGraph V).edgeSet := by
  constructor
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | h a b =>
    have hab : a ≠ b := by simpa using he
    exact hab (Fintype.card_le_one_iff.mp h a b)

/-- Every actual edge at `v` is a member of the extended star at `v`. -/
theorem exists_starMember_eq_inl (f : V ≃ Fin n) {v : V} (e : (⊤ : SimpleGraph V).edgeSet)
    (hv : v ∈ (e : Sym2 V)) : ∃ k, starMember f v k = Sum.inl e := by
  obtain ⟨e, he⟩ := e
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
  have hvw : w ≠ v := fun h => by simp [h] at he
  exact ⟨f w, by rw [starMember_of_ne f hvw]⟩

/-- The certificate exponent of an actual edge is its target degree, at most `n - 1`. -/
theorem expo_canonicalPerm_inl_lt [Fintype V] (f : V ≃ Fin n)
    (e : (⊤ : SimpleGraph V).edgeSet) : expo f (canonicalPerm f) (Sum.inl e) < n := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h a b =>
    have hab : a ≠ b := by simpa using he
    have hfab : f a ≠ f b := fun h => hab (f.injective h)
    rw [expo_inl, canonicalPerm_apply, canonicalPerm_apply]
    have hs := canonicalRow_spec.2.2 (f a) (f b) hfab
    have h2 : 2 ≤ n := by
      have := (f a).isLt; have := (f b).isLt
      have : (f a : ℕ) ≠ f b := fun h => hfab (Fin.ext h)
      omega
    have := targetDegree_lt n (f a) (f b) h2
    omega

/-- The certificate exponent of an artificial vertex is its blocked value, below `n`. -/
theorem expo_canonicalPerm_inr_lt [Fintype V] (f : V ≃ Fin n) (u : V) :
    expo f (canonicalPerm f) (Sum.inr u) < n := by
  rw [expo_inr]
  exact (canonicalPerm f u (f u)).isLt

/-- **Häggkvist--Janssen.** The list chromatic index of the complete graph on `V` is at
most `|V|`: for arbitrary lists of at least `|V|` colours on the edges (from an arbitrary
colour type) there is a proper colouring of the line graph choosing from the lists. -/
theorem exists_listEdgeColoring_complete
    {V Color : Type*} [Fintype V]
    (lists : (⊤ : SimpleGraph V).edgeSet → Finset Color)
    (hLists : ∀ e, Fintype.card V ≤ (lists e).card) :
    ∃ coloring : (⊤ : SimpleGraph V).lineGraph.Coloring Color,
      ∀ e, coloring e ∈ lists e := by
  classical
  by_cases hn : Fintype.card V ≤ 1
  · -- no edges at all
    have := isEmpty_edgeSet_top_of_card_le_one hn
    exact ⟨SimpleGraph.Coloring.mk (fun e => isEmptyElim e) (fun {e} => isEmptyElim e),
      fun e => isEmptyElim e⟩
  -- labels `0, …, n-1`
  set n := Fintype.card V with hn_def
  let f : V ≃ Fin n := Fintype.equivFin V
  -- injective encoding of the colours occurring in some list into `ℚ`
  let U : Finset Color := univ.biUnion lists
  let enc : Color → ℚ := fun c => if h : c ∈ U then ((U.equivFin ⟨c, h⟩ : ℕ) : ℚ) else 0
  have hU : ∀ e, ∀ c ∈ lists e, c ∈ U := fun e c hc => mem_biUnion.mpr ⟨e, mem_univ _, hc⟩
  have henc : ∀ e, Set.InjOn enc (lists e) := by
    intro e c hc d hd hcd
    simp only [enc, hU e c hc, hU e d hd, ↓reduceDIte, Nat.cast_inj] at hcd
    exact congrArg Subtype.val (U.equivFin.injective (Fin.ext hcd))
  -- the lists for the Nullstellensatz: encoded colours, and `{0, …, n-1}` for stars
  let S : StarVar V → Finset ℚ := fun v => match v with
    | Sum.inl e => (lists e).image enc
    | Sum.inr _ => (range n).image (fun k : ℕ => (k : ℚ))
  have hS : ∀ v, expo f (canonicalPerm f) v < #(S v) := by
    rintro (e | u)
    · change _ < #((lists e).image enc)
      rw [card_image_of_injOn (henc e)]
      exact (expo_canonicalPerm_inl_lt f e).trans_le (hLists e)
    · change _ < #((range n).image (fun k : ℕ => (k : ℚ)))
      rw [card_image_of_injective _ Nat.cast_injective, card_range]
      exact expo_canonicalPerm_inr_lt f u
  obtain ⟨x, hxS, hx⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero (graphPoly f)
    (expo f (canonicalPerm f)) (coeff_graphPoly_certificate_ne_zero f)
    (totalDegree_graphPoly f) S hS
  -- every star receives distinct values
  have hstar : ∀ v, Function.Injective (fun k => x (starMember f v k)) := by
    intro v
    apply starPoly_eval_ne_zero
    have : ∏ u, eval x (starPoly f u) ≠ 0 := by
      simpa [graphPoly, map_prod] using hx
    exact (prod_ne_zero_iff.mp this) v (mem_univ v)
  -- decode the chosen values back into colours
  have hchoice : ∀ e, ∃ c ∈ lists e, enc c = x (Sum.inl e) := fun e => by
    simpa [S] using hxS (Sum.inl e)
  choose col hcol henc_col using hchoice
  refine ⟨SimpleGraph.Coloring.mk col ?_, hcol⟩
  intro e e' hadj hsame
  obtain ⟨hne, v, hv, hv'⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
  obtain ⟨k, hk⟩ := exists_starMember_eq_inl f e hv
  obtain ⟨k', hk'⟩ := exists_starMember_eq_inl f e' hv'
  have hxx : x (starMember f v k) = x (starMember f v k') := by
    rw [hk, hk', ← henc_col, ← henc_col, hsame]
  have hkk := hstar v hxx
  rw [hkk, hk'] at hk
  exact hne (Sum.inl_injective hk).symm

end LeanPool.ListEdgeColoringComplete

/- Adapted from Juan Pablo Traverso Gianini, LeanPool/lean-pool commit 8288221d, ListEdgeColoringComplete, Apache-2.0. See LICENSE and https://github.com/LeanPool/lean-pool/tree/8288221d/LeanPool/ListEdgeColoringComplete. Original theorem Häggkvist and Janssen, DOI 10.1017/s0963548397002927. Combined modules and added finite-active-vertex bridge. -/
theorem Conjectures.ListEdgeColouring.HaggkvistJanssenCompleteGraphs : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Loop : Prop := ∀ e, ¬ (ends e).IsDiag
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Par : SetE → E → SetE := fun S e => S.filter (fun f => ends f = ends e)
    let Simple : SetE → Prop := fun S => ∀ e ∈ S, (Par S e).card = 1
    let ActV : SetE → Finset V := fun S => S.biUnion (fun e => (ends e).toFinset)
    (Loop → ∀ (S : SetE) (n : ℕ) (L : Lists),
      Simple S → (ActV S).card ≤ n → Exact S n L → Sol S L)) := by
  classical
  intro V E instE ends
  dsimp only
  intro hLoop S n L hSimple hAct hExact
  let A : Finset V := S.biUnion (fun e => (ends e).toFinset)
  let U : Type := {v : V // v ∈ A}
  let B : Type := {e : E // e ∈ S}
  have hmem (e : B) (v : V) (hv : v ∈ ends e.1) : v ∈ A := by
    exact Finset.mem_biUnion.mpr ⟨e.1, e.2, Sym2.mem_toFinset.mpr hv⟩
  let P (e : B) : Sym2 U := (ends e.1).attachWith (hmem e)
  have hmap (e : B) : (P e).map Subtype.val = ends e.1 := Sym2.attachWith_map_subtypeVal _
  let emb (e : B) : (⊤ : SimpleGraph U).edgeSet := ⟨P e, by
    have hn : ¬ (P e).IsDiag := by
      intro hd
      exact hLoop e.1 (by rw [← hmap e]; exact hd.map)
    simpa [SimpleGraph.edgeSet_top, Sym2.mem_diagSet] using hn⟩
  have hInject : Function.Injective emb := by
    intro e f hef
    have hP : P e = P f := congrArg Subtype.val hef
    have he : ends e.1 = ends f.1 := by
      rw [← hmap e, ← hmap f, hP]
    have hcard : (S.filter (fun a => ends a = ends e.1)).card ≤ 1 := by
      have h := hSimple e.1 e.2
      exact le_of_eq h
    apply Subtype.ext
    exact Finset.card_le_one_iff.mp hcard (Finset.mem_filter.mpr ⟨e.2,rfl⟩) (Finset.mem_filter.mpr ⟨f.2,he.symm⟩)
  have hU : Fintype.card U ≤ n := by
    simpa [U,A] using hAct
  let full (x : (⊤ : SimpleGraph U).edgeSet) : Finset ℕ :=
    if h : ∃ e : B, emb e = x then L (Classical.choose h).1 else Finset.range n
  have hfull (x : (⊤ : SimpleGraph U).edgeSet) : Fintype.card U ≤ (full x).card := by
    unfold full
    split_ifs with h
    · rw [hExact _ (Classical.choose h).2]
      exact hU
    · simpa using hU
  obtain ⟨c,hc⟩ := LeanPool.ListEdgeColoringComplete.exists_listEdgeColoring_complete full hfull
  have hfullEmb (e : B) : full (emb e) = L e.1 := by
    unfold full
    split_ifs with h
    · have h' : Classical.choose h = e := hInject (Classical.choose_spec h)
      rw [h']
    · exact (h ⟨e,rfl⟩).elim
  have hPmem (e : B) (v : U) (hv : v.1 ∈ ends e.1) : v ∈ P e := by
    have hm : v.1 ∈ (P e).map Subtype.val := by rwa [hmap e]
    obtain ⟨a,ha,ha'⟩ := Sym2.mem_map.mp hm
    exact (Subtype.ext ha' : a = v) ▸ ha
  let col (e : E) : ℕ := if h : e ∈ S then c (emb ⟨e,h⟩) else 0
  refine ⟨col, ?_, ?_⟩
  · intro e he f hf hAdj
    obtain ⟨hne,v,hve,hvf⟩ := hAdj
    have hne' : emb ⟨e,he⟩ ≠ emb ⟨f,hf⟩ := fun h => hne (congrArg Subtype.val (hInject h))
    let vv : U := ⟨v,hmem ⟨e,he⟩ _ hve⟩
    have ha : (⊤ : SimpleGraph U).lineGraph.Adj (emb ⟨e,he⟩) (emb ⟨f,hf⟩) :=
      SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hne',vv,hPmem ⟨e,he⟩ vv hve,hPmem ⟨f,hf⟩ vv hvf⟩
    simpa [col,he,hf] using c.valid ha
  · intro e he
    simpa [col,he,hfullEmb] using hc (emb ⟨e,he⟩)
