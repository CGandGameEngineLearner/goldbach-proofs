import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.Basic

/-!
Manuscript Lemma descent24 (abstract form).

Over a field `L`, let `k a b c` satisfy the degree gaps of (choice24) relative to a seed
`s0 = (α, β, γ)` with nonzero coordinates. Let `Q` be any property of triples preserved by
the Vieta involutions, holding at no triple with a zero coordinate. Then every triple with
`Q` on the cubic `cub = cub s0` is a reduced word applied to the seed.
-/

namespace SurfaceCore

open Polynomial

section Field

variable {L : Type*} [Field L]

/-- One Vieta step lowers the degree of a largest coordinate (the argument of the
merged module SurfaceDegreeDescent, copied here). -/
theorem descent_step (k a b c u v w d : Polynomial L) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (ha : a.natDegree < k.natDegree) (hb : b.natDegree < k.natDegree)
    (hc : c.natDegree < k.natDegree) (hvu : v.natDegree ≤ u.natDegree)
    (hwu : w.natDegree ≤ u.natDegree)
    (hd : d.natDegree < k.natDegree + u.natDegree + v.natDegree + w.natDegree)
    (heq : u ^ 2 + v ^ 2 + w ^ 2 - k * u * v * w - a * u - b * v - c * w = d) :
    (k * v * w + a - u).natDegree < u.natDegree := by
  have hk : k ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at ha
    omega
  have hsum : (k * v * w + a).natDegree = k.natDegree + v.natDegree + w.natDegree := by
    have hmul : (k * v * w).natDegree = k.natDegree + v.natDegree + w.natDegree := by
      rw [natDegree_mul (mul_ne_zero hk hv) hw, natDegree_mul hk hv]
    exact (natDegree_add_eq_left_of_natDegree_lt (show a.natDegree < (k * v * w).natDegree by
      omega)).trans hmul
  have hprod : u * (k * v * w + a - u) = v ^ 2 + w ^ 2 - b * v - c * w - d := by
    rw [← heq]; ring
  have hbound : (u * (k * v * w + a - u)).natDegree < u.natDegree + (k * v * w + a).natDegree := by
    rw [hprod, hsum]
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ (by omega))
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (natDegree_add_le _ _) ?_
        rw [natDegree_pow, natDegree_pow]
        omega
      · exact lt_of_le_of_lt natDegree_mul_le (by omega)
    · exact lt_of_le_of_lt natDegree_mul_le (by omega)
  have hsmall : (k * v * w + a - u).natDegree < (k * v * w + a).natDegree := by
    by_cases hz : k * v * w + a - u = 0
    · rw [hz, natDegree_zero]
      omega
    · rw [natDegree_mul hu hz] at hbound
      omega
  have hequal : u.natDegree = (k * v * w + a).natDegree := by
    rcases lt_trichotomy u.natDegree (k * v * w + a).natDegree with h | h | h
    · rw [natDegree_sub_eq_left_of_natDegree_lt h] at hsmall
      omega
    · exact h
    · rw [natDegree_sub_eq_right_of_natDegree_lt h] at hsmall
      omega
  exact hsmall.trans_eq hequal.symm

/-- If `c * x = r` with `deg r < deg c` then `x = 0`. -/
theorem eq_zero_of_mul_eq {c x r : Polynomial L} (hc : c ≠ 0) (h : c * x = r)
    (hr : r.natDegree < c.natDegree) : x = 0 := by
  by_contra hx
  have := natDegree_mul hc hx
  rw [h] at this
  omega

/-- Degree gap hypotheses of (choice24). -/
structure Gaps (k a b c α β γ : Polynomial L) : Prop where
  hα : α ≠ 0
  hβ : β ≠ 0
  hγ : γ ≠ 0
  ga : 2 * (α.natDegree + β.natDegree + γ.natDegree) < a.natDegree
  gb : α.natDegree + β.natDegree + γ.natDegree + a.natDegree < b.natDegree
  gc : α.natDegree + β.natDegree + γ.natDegree + b.natDegree < c.natDegree
  gk : α.natDegree + β.natDegree + γ.natDegree + c.natDegree < k.natDegree

variable {k a b c α β γ : Polynomial L}

theorem Gaps.ne_k (h : Gaps k a b c α β γ) : k ≠ 0 := by
  intro hk; have := h.gk; rw [hk, natDegree_zero] at this; omega

theorem Gaps.ne_a (h : Gaps k a b c α β γ) : a ≠ 0 := by
  intro hk; have := h.ga; rw [hk, natDegree_zero] at this; omega

theorem Gaps.ne_b (h : Gaps k a b c α β γ) : b ≠ 0 := by
  intro hk; have := h.gb; rw [hk, natDegree_zero] at this; omega

theorem Gaps.ne_c (h : Gaps k a b c α β γ) : c ≠ 0 := by
  intro hk; have := h.gc; rw [hk, natDegree_zero] at this; omega

/-- Small helper for degree bounds. -/
theorem nd_sub_le {p q : Polynomial L} {n : ℕ} (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) :
    (p - q).natDegree ≤ n :=
  (natDegree_sub_le _ _).trans (max_le hp hq)

theorem nd_add_le {p q : Polynomial L} {n : ℕ} (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) :
    (p + q).natDegree ≤ n :=
  (natDegree_add_le _ _).trans (max_le hp hq)

theorem nd_mul_le {p q : Polynomial L} {m n : ℕ} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    (p * q).natDegree ≤ m + n :=
  natDegree_mul_le.trans (Nat.add_le_add hp hq)

theorem nd_sq_le {p : Polynomial L} {m : ℕ} (hp : p.natDegree ≤ m) :
    (p ^ 2).natDegree ≤ 2 * m := by
  have := nd_mul_le hp hp
  rw [pow_two]; omega

/-- Low total degree forces the seed. -/
theorem eq_seed_of_small (h : Gaps k a b c α β γ) (p : Fin 3 → Polynomial L)
    (hcub : cub k a b c p = cub k a b c ![α, β, γ])
    (hs : (p 0).natDegree + (p 1).natDegree + (p 2).natDegree ≤
      α.natDegree + β.natDegree + γ.natDegree) :
    p = ![α, β, γ] := by
  set s := α.natDegree + β.natDegree + γ.natDegree with hsdef
  have ga := h.ga; have gb := h.gb; have gc := h.gc; have gk := h.gk
  have h0 : (p 0).natDegree ≤ s := by omega
  have h1 : (p 1).natDegree ≤ s := by omega
  have h2 : (p 2).natDegree ≤ s := by omega
  have hα : α.natDegree ≤ s := by omega
  have hβ : β.natDegree ≤ s := by omega
  have hγ : γ.natDegree ≤ s := by omega
  -- the squares
  set Q := p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - (α ^ 2 + β ^ 2 + γ ^ 2) with hQ
  have hQd : Q.natDegree ≤ 2 * s :=
    nd_sub_le (nd_add_le (nd_add_le (nd_sq_le h0) (nd_sq_le h1)) (nd_sq_le h2))
      (nd_add_le (nd_add_le (nd_sq_le hα) (nd_sq_le hβ)) (nd_sq_le hγ))
  have hd0 : (p 0 - α).natDegree ≤ s := nd_sub_le h0 hα
  have hd1 : (p 1 - β).natDegree ≤ s := nd_sub_le h1 hβ
  have hd2 : (p 2 - γ).natDegree ≤ s := nd_sub_le h2 hγ
  have hE : k * (p 0 * p 1 * p 2 - α * β * γ) =
      Q - a * (p 0 - α) - b * (p 1 - β) - c * (p 2 - γ) := by
    have := hcub
    simp only [cub, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at this
    rw [hQ]; linear_combination (-1 : Polynomial L) * this
  have bQc : Q.natDegree ≤ c.natDegree + s := hQd.trans (by omega)
  have bQb : Q.natDegree ≤ b.natDegree + s := hQd.trans (by omega)
  have ba0c : (a * (p 0 - α)).natDegree ≤ c.natDegree + s :=
    (nd_mul_le le_rfl hd0).trans (by omega)
  have ba0b : (a * (p 0 - α)).natDegree ≤ b.natDegree + s :=
    (nd_mul_le le_rfl hd0).trans (by omega)
  have bb1c : (b * (p 1 - β)).natDegree ≤ c.natDegree + s :=
    (nd_mul_le le_rfl hd1).trans (by omega)
  have bc2 : (c * (p 2 - γ)).natDegree ≤ c.natDegree + s := nd_mul_le le_rfl hd2
  have hprod : p 0 * p 1 * p 2 - α * β * γ = 0 := by
    refine eq_zero_of_mul_eq h.ne_k hE ?_
    exact lt_of_le_of_lt (nd_sub_le (nd_sub_le (nd_sub_le bQc ba0c) bb1c) bc2) (by omega)
  have hE2 : c * (p 2 - γ) = Q - a * (p 0 - α) - b * (p 1 - β) := by
    linear_combination hE - k * hprod
  have h2eq : p 2 - γ = 0 := by
    refine eq_zero_of_mul_eq h.ne_c hE2 ?_
    have bb1 : (b * (p 1 - β)).natDegree ≤ b.natDegree + s := nd_mul_le le_rfl hd1
    exact lt_of_le_of_lt (nd_sub_le (nd_sub_le bQb ba0b) bb1) (by omega)
  have hE1 : b * (p 1 - β) = Q - a * (p 0 - α) := by
    linear_combination hE2 - c * h2eq
  have h1eq : p 1 - β = 0 := by
    refine eq_zero_of_mul_eq h.ne_b hE1 ?_
    have bQa : Q.natDegree ≤ a.natDegree + s := hQd.trans (by omega)
    exact lt_of_le_of_lt (nd_sub_le bQa (nd_mul_le le_rfl hd0)) (by omega)
  have hE0 : a * (p 0 - α) = Q := by
    linear_combination hE1 - b * h1eq
  have h0eq : p 0 - α = 0 := by
    refine eq_zero_of_mul_eq h.ne_a hE0 ?_
    exact lt_of_le_of_lt hQd (by omega)
  funext i
  fin_cases i
  · simpa [sub_eq_zero] using h0eq
  · simpa [sub_eq_zero] using h1eq
  · simpa [sub_eq_zero] using h2eq

omit [Field L] in
/-- Prepending a letter to a reduced word, up to cancellation. -/
theorem exists_reduced_vieta {R : Type*} [CommRing R] (k a b c : R) (i : Fin 3)
    (σ : List (Fin 3)) (hσ : Reduced σ) (s0 : Fin 3 → R) :
    ∃ τ, Reduced τ ∧ act k a b c τ s0 = vieta k a b c i (act k a b c σ s0) := by
  rcases σ with _ | ⟨j, τ⟩
  · exact ⟨[i], reduced_singleton i, rfl⟩
  · by_cases hij : i = j
    · subst hij
      refine ⟨τ, reduced_tail hσ, ?_⟩
      rw [act_cons, vieta_vieta]
    · refine ⟨i :: j :: τ, reduced_cons hσ (fun _ => hij), rfl⟩

/-- The value of the cubic at the seed has degree at most `deg k + s`. -/
theorem cub_seed_deg (h : Gaps k a b c α β γ) :
    (cub k a b c ![α, β, γ]).natDegree ≤
      k.natDegree + (α.natDegree + β.natDegree + γ.natDegree) := by
  set s := α.natDegree + β.natDegree + γ.natDegree
  have ga := h.ga; have gb := h.gb; have gc := h.gc; have gk := h.gk
  have hα : α.natDegree ≤ s := by omega
  have hβ : β.natDegree ≤ s := by omega
  have hγ : γ.natDegree ≤ s := by omega
  simp only [cub, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have t1 : (α ^ 2 + β ^ 2 + γ ^ 2).natDegree ≤ k.natDegree + s :=
    (nd_add_le (nd_add_le (nd_sq_le hα) (nd_sq_le hβ)) (nd_sq_le hγ)).trans (by omega)
  have t2 : (k * α * β * γ).natDegree ≤ k.natDegree + s :=
    (nd_mul_le (nd_mul_le (nd_mul_le (le_refl k.natDegree) (le_refl α.natDegree))
      (le_refl β.natDegree)) (le_refl γ.natDegree)).trans (by omega)
  have t3 : (a * α).natDegree ≤ k.natDegree + s := (nd_mul_le le_rfl hα).trans (by omega)
  have t4 : (b * β).natDegree ≤ k.natDegree + s := (nd_mul_le le_rfl hβ).trans (by omega)
  have t5 : (c * γ).natDegree ≤ k.natDegree + s := (nd_mul_le le_rfl hγ).trans (by omega)
  exact nd_sub_le (nd_sub_le (nd_sub_le (nd_sub_le t1 t2) t3) t4) t5

/-- Abstract descent24: every triple with `Q` on the cubic is a reduced word on the seed. -/
theorem descent (h : Gaps k a b c α β γ) (Q : (Fin 3 → Polynomial L) → Prop)
    (hQ0 : ∀ p, Q p → ∀ i, p i ≠ 0) (hQv : ∀ p i, Q p → Q (vieta k a b c i p))
    (p : Fin 3 → Polynomial L) (hp : Q p)
    (hcub : cub k a b c p = cub k a b c ![α, β, γ]) :
    ∃ σ, Reduced σ ∧ p = act k a b c σ ![α, β, γ] := by
  suffices H : ∀ n, ∀ p : Fin 3 → Polynomial L,
      (p 0).natDegree + (p 1).natDegree + (p 2).natDegree = n → Q p →
      cub k a b c p = cub k a b c ![α, β, γ] →
      ∃ σ, Reduced σ ∧ p = act k a b c σ ![α, β, γ] from H _ p rfl hp hcub
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p hn hp hcub
  set s := α.natDegree + β.natDegree + γ.natDegree with hs
  by_cases hsmall : n ≤ s
  · exact ⟨[], reduced_nil, eq_seed_of_small h p hcub (by omega)⟩
  have hκ := cub_seed_deg h
  have hk1 := h.gk
  have hak : a.natDegree < k.natDegree := by have := h.gc; have := h.gb; omega
  have hbk : b.natDegree < k.natDegree := by have := h.gc; omega
  have hck : c.natDegree < k.natDegree := by omega
  have h0 := hQ0 p hp 0
  have h1 := hQ0 p hp 1
  have h2 := hQ0 p hp 2
  -- reduce by one letter, then use the induction hypothesis
  have key : ∀ i : Fin 3,
      (vieta k a b c i p 0).natDegree + (vieta k a b c i p 1).natDegree
        + (vieta k a b c i p 2).natDegree < n →
      ∃ σ, Reduced σ ∧ p = act k a b c σ ![α, β, γ] := by
    intro i hi
    obtain ⟨σ, hσ, hσe⟩ := ih _ hi (vieta k a b c i p) rfl (hQv p i hp)
      ((cub_vieta k a b c i p).trans hcub)
    obtain ⟨τ, hτ, hτe⟩ := exists_reduced_vieta k a b c i σ hσ ![α, β, γ]
    refine ⟨τ, hτ, ?_⟩
    rw [hτe, ← hσe, vieta_vieta]
  rcases le_total (p 1).natDegree (p 0).natDegree with h10 | h01
  · rcases le_total (p 2).natDegree (p 0).natDegree with h20 | h02
    · -- coordinate 0 is largest
      have st := descent_step k a b c (p 0) (p 1) (p 2) (cub k a b c ![α, β, γ]) h0 h1 h2 hak hbk hck h10 h20
        (by omega) (by rw [← hcub]; simp only [cub] <;> ring)
      exact key 0 (by simp only [vieta_zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; omega)
    · -- coordinate 2 is largest
      have st := descent_step k c a b (p 2) (p 0) (p 1) (cub k a b c ![α, β, γ]) h2 h0 h1 hck hak hbk
        (by omega) (by omega) (by omega)
        (by rw [← hcub]; simp only [cub] <;> ring)
      exact key 2 (by simp only [vieta_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; omega)
  · rcases le_total (p 2).natDegree (p 1).natDegree with h21 | h12
    · -- coordinate 1 is largest
      have st := descent_step k b a c (p 1) (p 0) (p 2) (cub k a b c ![α, β, γ]) h1 h0 h2 hbk hak hck h01 h21
        (by omega) (by rw [← hcub]; simp only [cub] <;> ring)
      exact key 1 (by simp only [vieta_one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; omega)
    · have st := descent_step k c a b (p 2) (p 0) (p 1) (cub k a b c ![α, β, γ]) h2 h0 h1 hck hak hbk
        (by omega) (by omega) (by omega)
        (by rw [← hcub]; simp only [cub] <;> ring)
      exact key 2 (by simp only [vieta_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; omega)

end Field

end SurfaceCore
