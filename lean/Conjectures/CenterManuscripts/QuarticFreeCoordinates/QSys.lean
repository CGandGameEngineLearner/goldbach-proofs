import Mathlib

/-!
The quadratic system for quartic-free-coordinates. From a quadratic system `Qs`
in two natural inputs `(i, e)` and integer unknowns, build a quadratic system on
`Fin (m + 17 + 1)` whose first coordinate `N` is solvable exactly when
`N = 5 ((i + ((e + w)^2 + e))^2 + i) + 3` for naturals `i e w` with `(i, e)`
accepted by `Qs`. Naturality is enforced with four squares.
Variables: 0 is N, 1 2 3 are i e w, 4 to 15 are the squares, 16 and 17 are the
two pairing values.
-/

noncomputable section

namespace QFC

open MvPolynomial

abbrev Var (m : ℕ) := Fin 18 ⊕ Fin m

def xv {m : ℕ} (k : Fin 18) : MvPolynomial (Var m) ℤ := X (Sum.inl k)

def sqP {m : ℕ} (x a b c d : Fin 18) : MvPolynomial (Var m) ℤ :=
  xv x - (xv a ^ 2 + xv b ^ 2 + xv c ^ 2 + xv d ^ 2)

def extraL (m : ℕ) : List (MvPolynomial (Var m) ℤ) :=
  [sqP 1 4 5 6 7, sqP 2 8 9 10 11, sqP 3 12 13 14 15,
    xv 16 - ((xv 2 + xv 3) ^ 2 + xv 2),
    xv 17 - ((xv 1 + xv 16) ^ 2 + xv 1),
    xv 0 - (C 5 * xv 17 + C 3)]

def gIn (m : ℕ) : Fin 2 ⊕ Fin m → Var m :=
  Sum.elim (fun k => Sum.inl ⟨k.val + 1, by omega⟩) Sum.inr

def sysL {m : ℕ} (Qs : List (MvPolynomial (Fin 2 ⊕ Fin m) ℤ)) :
    List (MvPolynomial (Var m) ℤ) :=
  Qs.map (rename (gIn m)) ++ extraL m

def eqv (m : ℕ) : Var m ≃ Fin (m + 17 + 1) :=
  finSumFinEquiv.trans (finCongr (by omega))

def sysH {m : ℕ} (Qs : List (MvPolynomial (Fin 2 ⊕ Fin m) ℤ)) :
    Finset (MvPolynomial (Fin (m + 17 + 1)) ℤ) :=
  ((sysL Qs).map (rename (eqv m))).toFinset

theorem eqv_zero (m : ℕ) : eqv m (Sum.inl 0) = 0 := by
  apply Fin.ext
  simp [eqv]

/-! Degree bounds. -/

section Deg

variable {σ : Type*}

theorem dg_add {p q : MvPolynomial σ ℤ} {n : ℕ} (hp : p.totalDegree ≤ n)
    (hq : q.totalDegree ≤ n) : (p + q).totalDegree ≤ n :=
  (totalDegree_add p q).trans (max_le hp hq)

theorem dg_sub {p q : MvPolynomial σ ℤ} {n : ℕ} (hp : p.totalDegree ≤ n)
    (hq : q.totalDegree ≤ n) : (p - q).totalDegree ≤ n :=
  (totalDegree_sub p q).trans (max_le hp hq)

theorem dg_X (s : σ) {n : ℕ} (hn : 1 ≤ n) : (X s : MvPolynomial σ ℤ).totalDegree ≤ n := by
  rw [totalDegree_X]; exact hn

theorem dg_C (c : ℤ) (n : ℕ) : (C c : MvPolynomial σ ℤ).totalDegree ≤ n := by
  rw [totalDegree_C]; exact Nat.zero_le n

theorem dg_sq {p : MvPolynomial σ ℤ} (hp : p.totalDegree ≤ 1) : (p ^ 2).totalDegree ≤ 2 :=
  (totalDegree_pow p 2).trans (by omega)

theorem dg_mulC (c : ℤ) {p : MvPolynomial σ ℤ} {n : ℕ} (hp : p.totalDegree ≤ n) :
    (C c * p).totalDegree ≤ n :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_C]; omega)

end Deg

theorem extraL_deg (m : ℕ) : ∀ g ∈ extraL m, g.totalDegree ≤ 2 := by
  have hx : ∀ k : Fin 18, (xv k : MvPolynomial (Var m) ℤ).totalDegree ≤ 2 :=
    fun k => dg_X _ (by norm_num)
  have hx1 : ∀ k : Fin 18, (xv k : MvPolynomial (Var m) ℤ).totalDegree ≤ 1 :=
    fun k => dg_X _ le_rfl
  have hs : ∀ x a b c d : Fin 18, (sqP x a b c d : MvPolynomial (Var m) ℤ).totalDegree ≤ 2 := by
    intro x a b c d
    exact dg_sub (hx x) (dg_add (dg_add (dg_add (dg_sq (hx1 a)) (dg_sq (hx1 b)))
      (dg_sq (hx1 c))) (dg_sq (hx1 d)))
  intro g hg
  simp only [extraL, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hs _ _ _ _ _
  · exact hs _ _ _ _ _
  · exact hs _ _ _ _ _
  · exact dg_sub (hx _) (dg_add (dg_sq (dg_add (hx1 _) (hx1 _))) (hx _))
  · exact dg_sub (hx _) (dg_add (dg_sq (dg_add (hx1 _) (hx1 _))) (hx _))
  · exact dg_sub (hx _) (dg_add (dg_mulC _ (hx _)) (dg_C _ _))

theorem sysH_deg {m : ℕ} {Qs : List (MvPolynomial (Fin 2 ⊕ Fin m) ℤ)}
    (hdeg : ∀ q ∈ Qs, q.totalDegree ≤ 2) : ∀ g ∈ sysH Qs, g.totalDegree ≤ 2 := by
  intro g hg
  simp only [sysH, List.mem_toFinset, List.mem_map] at hg
  obtain ⟨g0, hg0, rfl⟩ := hg
  refine (totalDegree_rename_le _ _).trans ?_
  simp only [sysL, List.mem_append, List.mem_map] at hg0
  rcases hg0 with ⟨q, hq, rfl⟩ | hg0
  · exact (totalDegree_rename_le _ _).trans (hdeg q hq)
  · exact extraL_deg m g0 hg0

/-! Solutions. -/

theorem sysH_iff_sysL {m : ℕ} (Qs : List (MvPolynomial (Fin 2 ⊕ Fin m) ℤ)) (N : ℤ) :
    (∃ n : Fin (m + 17 + 1) → ℤ, n 0 = N ∧ ∀ g ∈ sysH Qs, eval n g = 0) ↔
      ∃ s : Var m → ℤ, s (Sum.inl 0) = N ∧ ∀ g ∈ sysL Qs, eval s g = 0 := by
  simp only [sysH, List.mem_toFinset, List.forall_mem_map, eval_rename]
  constructor
  · rintro ⟨n, hn0, hn⟩
    refine ⟨n ∘ eqv m, ?_, hn⟩
    simp [eqv_zero, hn0]
  · rintro ⟨s, hs0, hs⟩
    refine ⟨s ∘ (eqv m).symm, ?_, ?_⟩
    · rw [Function.comp_apply, ← eqv_zero m, Equiv.symm_apply_apply, hs0]
    · intro g hg
      have : (s ∘ (eqv m).symm) ∘ eqv m = s := by
        funext x; simp
      rw [this]
      exact hs g hg

theorem extra_eval {m : ℕ} (s : Var m → ℤ) :
    (∀ g ∈ extraL m, eval s g = 0) ↔
      (s (Sum.inl 1) = s (Sum.inl 4) ^ 2 + s (Sum.inl 5) ^ 2 + s (Sum.inl 6) ^ 2 + s (Sum.inl 7) ^ 2 ∧
       s (Sum.inl 2) = s (Sum.inl 8) ^ 2 + s (Sum.inl 9) ^ 2 + s (Sum.inl 10) ^ 2 + s (Sum.inl 11) ^ 2 ∧
       s (Sum.inl 3) = s (Sum.inl 12) ^ 2 + s (Sum.inl 13) ^ 2 + s (Sum.inl 14) ^ 2 +
         s (Sum.inl 15) ^ 2 ∧
       s (Sum.inl 16) = (s (Sum.inl 2) + s (Sum.inl 3)) ^ 2 + s (Sum.inl 2) ∧
       s (Sum.inl 17) = (s (Sum.inl 1) + s (Sum.inl 16)) ^ 2 + s (Sum.inl 1) ∧
       s (Sum.inl 0) = 5 * s (Sum.inl 17) + 3) := by
  simp only [extraL, sqP, xv, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, map_sub, map_add, map_pow, map_mul, eval_X, eval_C, sub_eq_zero]

theorem gIn_comp {m : ℕ} (s : Var m → ℤ) (i e : ℕ) (hi : s (Sum.inl 1) = i)
    (he : s (Sum.inl 2) = e) :
    s ∘ gIn m = Sum.elim (fun k => ((![i, e] k : ℕ) : ℤ)) (fun j => s (Sum.inr j)) := by
  funext x
  rcases x with k | j
  · fin_cases k
    · simpa [gIn] using hi
    · simpa [gIn] using he
  · rfl

theorem sysL_iff {m : ℕ} {Qs : List (MvPolynomial (Fin 2 ⊕ Fin m) ℤ)} {R : ℕ → ℕ → Prop}
    (hQ : ∀ v : Fin 2 → ℕ, R (v 0) (v 1) ↔ ∃ t : Fin m → ℤ,
      ∀ q ∈ Qs, eval (Sum.elim (fun i => (v i : ℤ)) t) q = 0) (N : ℤ) :
    (∃ s : Var m → ℤ, s (Sum.inl 0) = N ∧ ∀ g ∈ sysL Qs, eval s g = 0) ↔
      ∃ i e w : ℕ, R i e ∧
        N = 5 * (((i : ℤ) + (((e : ℤ) + w) ^ 2 + e)) ^ 2 + i) + 3 := by
  constructor
  · rintro ⟨s, hs0, hs⟩
    simp only [sysL, List.forall_mem_append, List.forall_mem_map, eval_rename] at hs
    obtain ⟨hq, hx⟩ := hs
    obtain ⟨h1, h2, h3, h16, h17, h0⟩ := (extra_eval s).1 hx
    have p1 : 0 ≤ s (Sum.inl 1) := by rw [h1]; positivity
    have p2 : 0 ≤ s (Sum.inl 2) := by rw [h2]; positivity
    have p3 : 0 ≤ s (Sum.inl 3) := by rw [h3]; positivity
    refine ⟨(s (Sum.inl 1)).toNat, (s (Sum.inl 2)).toNat, (s (Sum.inl 3)).toNat, ?_, ?_⟩
    · have hv := (hQ ![(s (Sum.inl 1)).toNat, (s (Sum.inl 2)).toNat]).2
        ⟨fun j => s (Sum.inr j), fun q hq0 => by
          rw [← gIn_comp s _ _ (Int.toNat_of_nonneg p1).symm (Int.toNat_of_nonneg p2).symm]
          exact hq q hq0⟩
      simpa using hv
    · rw [Int.toNat_of_nonneg p1, Int.toNat_of_nonneg p2, Int.toNat_of_nonneg p3, ← hs0, h0,
        h17, h16]
  · rintro ⟨i, e, w, hR, hN⟩
    obtain ⟨t, ht⟩ := (hQ ![i, e]).1 (by simpa using hR)
    obtain ⟨a1, b1, c1, d1, hi⟩ := Nat.sum_four_squares i
    obtain ⟨a2, b2, c2, d2, he⟩ := Nat.sum_four_squares e
    obtain ⟨a3, b3, c3, d3, hw⟩ := Nat.sum_four_squares w
    let u1 : ℤ := ((e : ℤ) + w) ^ 2 + e
    let u2 : ℤ := ((i : ℤ) + u1) ^ 2 + i
    let v : Fin 18 → ℤ := ![N, i, e, w, a1, b1, c1, d1, a2, b2, c2, d2, a3, b3, c3, d3, u1, u2]
    let s : Var m → ℤ := Sum.elim v t
    refine ⟨s, rfl, ?_⟩
    simp only [sysL, List.forall_mem_append, List.forall_mem_map, eval_rename]
    refine ⟨?_, (extra_eval s).2 ?_⟩
    · intro q hq
      rw [gIn_comp s i e rfl rfl]
      exact ht q hq
    · refine ⟨?_, ?_, ?_, rfl, rfl, ?_⟩
      · show (i : ℤ) = (a1 : ℤ) ^ 2 + (b1 : ℤ) ^ 2 + (c1 : ℤ) ^ 2 + (d1 : ℤ) ^ 2
        rw [← hi]; push_cast; ring
      · show (e : ℤ) = (a2 : ℤ) ^ 2 + (b2 : ℤ) ^ 2 + (c2 : ℤ) ^ 2 + (d2 : ℤ) ^ 2
        rw [← he]; push_cast; ring
      · show (w : ℤ) = (a3 : ℤ) ^ 2 + (b3 : ℤ) ^ 2 + (c3 : ℤ) ^ 2 + (d3 : ℤ) ^ 2
        rw [← hw]; push_cast; ring
      · show N = 5 * u2 + 3
        rw [hN]

end QFC

end
