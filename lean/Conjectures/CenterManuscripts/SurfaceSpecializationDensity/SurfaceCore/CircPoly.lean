import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.Circ

/-!
Quadratic polynomials as sums of one-variable quadratic terms.

For `q` of total degree at most two in variables `V`, with pair wires `σ_ab = y_a + y_b`,
`4 q(y)` is a sum of terms `f(x_w)` over base wires and pair wires (`terms`).
-/

namespace SurfaceCore

open MvPolynomial

variable {V : Type} [DecidableEq V]

/-- Shapes of exponents of degree at most two. -/
inductive Shape (V : Type)
  | zero : Shape V
  | one : V → Shape V
  | two : V → Shape V
  | pair : V → V → Shape V

theorem degree_le_two_cases (s : V →₀ ℕ) (h : s.degree ≤ 2) :
    s = 0 ∨ (∃ a, s = Finsupp.single a 1) ∨ (∃ a, s = Finsupp.single a 2) ∨
      (∃ a b, a ≠ b ∧ s = Finsupp.single a 1 + Finsupp.single b 1) := by
  induction s using Finsupp.induction with
  | zero => exact Or.inl rfl
  | single_add a n s ha hn ih =>
    have hdeg : (Finsupp.single a n + s).degree = n + s.degree := by
      rw [map_add, Finsupp.degree_single]
    rw [hdeg] at h
    have ih' := ih (by omega)
    have hsa : s a = 0 := Finsupp.notMem_support_iff.mp ha
    rcases ih' with rfl | ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, c, hbc, rfl⟩
    · simp only [add_zero, map_zero] at h ⊢
      have : n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl
      · exact Or.inr (Or.inl ⟨a, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))
    · rw [Finsupp.degree_single] at h
      have hn1 : n = 1 := by omega
      subst hn1
      have hab : a ≠ b := by
        intro e; subst e; simp at hsa
      exact Or.inr (Or.inr (Or.inr ⟨a, b, hab, rfl⟩))
    · rw [Finsupp.degree_single] at h; omega
    · rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at h; omega

open Classical in
/-- A chosen shape (meaningful for degree at most two). -/
noncomputable def shapeOf (s : V →₀ ℕ) : Shape V :=
  if h1 : ∃ a, s = Finsupp.single a 1 then Shape.one h1.choose
  else if h2 : ∃ a, s = Finsupp.single a 2 then Shape.two h2.choose
  else if h3 : ∃ a b, a ≠ b ∧ s = Finsupp.single a 1 + Finsupp.single b 1 then
    Shape.pair h3.choose h3.choose_spec.choose
  else Shape.zero

/-- Terms of one monomial `c * y^s`, multiplied by four.  `base a` and `pr a b` are the wires. -/
def monoTerms {β : Type} (base : V → β) (pr : V → V → β) (a0 : V) (c : ℤ) :
    Shape V → List (β × Quad)
  | Shape.zero => [(base a0, ⟨0, 0, 4 * c⟩)]
  | Shape.one a => [(base a, ⟨0, 4 * c, 0⟩)]
  | Shape.two a => [(base a, ⟨4 * c, 0, 0⟩)]
  | Shape.pair a b => [(pr a b, ⟨2 * c, 0, 0⟩), (base a, ⟨-2 * c, 0, 0⟩), (base b, ⟨-2 * c, 0, 0⟩)]

theorem monoTerms_eval {β : Type} (base : V → β) (pr : V → V → β) (a0 : V) (x : β → ℚ)
    (hpr : ∀ a b, a ≠ b → x (pr a b) = x (base a) + x (base b))
    (s : V →₀ ℕ) (hs : s.degree ≤ 2) (c : ℤ) :
    tsum' (monoTerms base pr a0 c (shapeOf s)) x =
      4 * c * s.prod (fun i k => (x (base i)) ^ k) := by
  rcases degree_le_two_cases s hs with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, hab, rfl⟩
  · have : shapeOf (0 : V →₀ ℕ) = Shape.zero := by
      unfold shapeOf
      rw [dif_neg, dif_neg, dif_neg]
      · rintro ⟨a, b, _, h⟩
        have := congrArg (fun f => f a) h; simp at this <;> omega
      · rintro ⟨a, h⟩; have := congrArg (fun f => f a) h; simp at this
      · rintro ⟨a, h⟩; have := congrArg (fun f => f a) h; simp at this
    rw [this]; simp [monoTerms, Quad.ev]
  · have h1 : ∃ a', Finsupp.single a 1 = Finsupp.single a' 1 := ⟨a, rfl⟩
    have : shapeOf (Finsupp.single a 1) = Shape.one a := by
      unfold shapeOf
      rw [dif_pos h1]
      congr 1
      have := h1.choose_spec
      exact (Finsupp.single_left_injective (by norm_num) this).symm
    rw [this]; simp [monoTerms, Quad.ev, Finsupp.prod_single_index]
  · have h0 : ¬ ∃ a', Finsupp.single a 2 = Finsupp.single a' 1 := by
      rintro ⟨a', h⟩
      have := congrArg (fun f => f a) h
      by_cases e : a = a' <;> simp [e, Finsupp.single_apply] at this
    have h2 : ∃ a', Finsupp.single a 2 = Finsupp.single a' 2 := ⟨a, rfl⟩
    have : shapeOf (Finsupp.single a 2) = Shape.two a := by
      unfold shapeOf
      rw [dif_neg h0, dif_pos h2]
      congr 1
      exact (Finsupp.single_left_injective (by norm_num) h2.choose_spec).symm
    rw [this]; simp [monoTerms, Quad.ev, Finsupp.prod_single_index]
  · set s := Finsupp.single a 1 + Finsupp.single b 1 with hsdef
    have h0 : ¬ ∃ a', s = Finsupp.single a' 1 := by
      rintro ⟨a', h⟩
      have h1 := congrArg (fun f => f a) h
      have h2 := congrArg (fun f => f b) h
      simp [hsdef, Finsupp.single_apply, hab, Ne.symm hab] at h1 h2
      by_cases e : a' = a
      · subst e; simp [hab] at h2
      · simp [e] at h1
    have h0' : ¬ ∃ a', s = Finsupp.single a' 2 := by
      rintro ⟨a', h⟩
      have h1 := congrArg (fun f => f a) h
      simp [hsdef, Finsupp.single_apply, hab, Ne.symm hab] at h1
      by_cases e : a' = a
      · subst e; simp at h1
      · simp [e] at h1
    have h3 : ∃ a' b', a' ≠ b' ∧ s = Finsupp.single a' 1 + Finsupp.single b' 1 :=
      ⟨a, b, hab, rfl⟩
    have hsh : shapeOf s = Shape.pair h3.choose h3.choose_spec.choose := by
      unfold shapeOf
      rw [dif_neg h0, dif_neg h0', dif_pos h3]
    rw [hsh]
    obtain ⟨hne, hseq⟩ := h3.choose_spec.choose_spec
    set a' := h3.choose
    set b' := h3.choose_spec.choose
    conv_rhs => rw [hseq]
    simp only [monoTerms, tsum'_cons, tsum'_nil, Quad.ev]
    rw [hpr a' b' hne, Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
    push_cast
    ring

/-- Number of terms of a shape. -/
def shapeLen : Shape V → ℕ
  | Shape.zero => 1
  | Shape.one _ => 1
  | Shape.two _ => 1
  | Shape.pair _ _ => 3

theorem monoTerms_length {β : Type} (base : V → β) (pr : V → V → β) (a0 : V) (c : ℤ)
    (sh : Shape V) : (monoTerms base pr a0 c sh).length = shapeLen sh := by
  cases sh <;> rfl

theorem tsum'_append {β : Type} (l₁ l₂ : List (β × Quad)) (x : β → ℚ) :
    tsum' (l₁ ++ l₂) x = tsum' l₁ x + tsum' l₂ x := by
  simp [tsum', List.map_append, List.sum_append]

theorem tsum'_flatMap {β ι : Type} (l : List ι) (f : ι → List (β × Quad)) (x : β → ℚ) :
    tsum' (l.flatMap f) x = (l.map (fun i => tsum' (f i) x)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, tsum'_append, ih]

/-- Terms of `4 q`. -/
noncomputable def polyTerms {β : Type} (base : V → β) (pr : V → V → β) (a0 : V)
    (q : MvPolynomial V ℤ) : List (β × Quad) :=
  q.support.toList.flatMap (fun s => monoTerms base pr a0 (q.coeff s) (shapeOf s))

theorem polyTerms_eval {β : Type} (base : V → β) (pr : V → V → β) (a0 : V) (x : β → ℚ)
    (hpr : ∀ a b, a ≠ b → x (pr a b) = x (base a) + x (base b))
    (q : MvPolynomial V ℤ) (hq : q.totalDegree ≤ 2) :
    tsum' (polyTerms base pr a0 q) x =
      4 * q.eval₂ (Int.castRingHom ℚ) (fun i => x (base i)) := by
  rw [polyTerms, tsum'_flatMap, Finset.sum_map_toList, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s hs => ?_)
  have hsd : s.degree ≤ 2 := by
    have h1 := le_totalDegree hs
    have h2 : s.degree = s.sum (fun _ e => e) := by rw [Finsupp.degree_apply]; rfl
    omega
  rw [monoTerms_eval base pr a0 x hpr s hsd, Finsupp.prod]
  simp only [eq_intCast]
  ring

theorem polyTerms_wire {β : Type} (base : V → β) (pr : V → V → β) (a0 : V)
    (q : MvPolynomial V ℤ) (p : β × Quad) (hp : p ∈ polyTerms base pr a0 q) :
    (∃ a, p.1 = base a) ∨ ∃ a b, p.1 = pr a b := by
  rw [polyTerms, List.mem_flatMap] at hp
  obtain ⟨s, -, hs⟩ := hp
  cases h : shapeOf s with
  | zero => rw [h] at hs; simp [monoTerms] at hs; subst hs; exact Or.inl ⟨_, rfl⟩
  | one a => rw [h] at hs; simp [monoTerms] at hs; subst hs; exact Or.inl ⟨_, rfl⟩
  | two a => rw [h] at hs; simp [monoTerms] at hs; subst hs; exact Or.inl ⟨_, rfl⟩
  | pair a b =>
    rw [h] at hs
    simp only [monoTerms, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact Or.inr ⟨_, _, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩

/-- Integer value of a list of terms. -/
def tsumZ {β : Type} (l : List (β × Quad)) (x : β → ℤ) : ℤ :=
  (l.map (fun p => p.2.a * x p.1 ^ 2 + p.2.b * x p.1 + p.2.c)).sum

theorem tsumZ_cast {β : Type} (l : List (β × Quad)) (x : β → ℤ) :
    ((tsumZ l x : ℤ) : ℚ) = tsum' l (fun w => (x w : ℚ)) := by
  induction l with
  | nil => simp [tsumZ, tsum']
  | cons p l ih =>
    simp only [tsumZ, List.map_cons, List.sum_cons] at ih ⊢
    rw [tsum'_cons, ← ih]
    push_cast
    simp [Quad.ev]

theorem tsum'_congr {β : Type} (l : List (β × Quad)) (x y : β → ℚ)
    (h : ∀ p ∈ l, x p.1 = y p.1) : tsum' l x = tsum' l y := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [tsum'_cons, tsum'_cons, h p (by simp), ih (fun q hq => h q (by simp [hq]))]

end SurfaceCore
