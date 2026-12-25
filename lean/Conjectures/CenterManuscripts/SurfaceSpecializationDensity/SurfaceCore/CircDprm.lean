import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.CircPoly
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.DprmCore.BrFinal
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.DprmCore.BrHalt

/-!
The circuit of Lemma lines24 for an r.e. predicate.

Wires: base variables `V = Fin 1 ⊕ Fin m` (input `e` and the DPRM unknowns), pair wires
`σ_ab = y_a + y_b`, squaring chains of length `s` on every unknown, accumulators, two spares.
`circ_sound` : a rational solution whose wires all have denominators dividing `M < 2^(2^s)`
gives `W e`.  `circ_complete` : `W e` gives an integral solution.
-/

namespace SurfaceCore

open MvPolynomial

/-- Wires. -/
abbrev CW (m s E L : ℕ) : Type :=
  (Fin 1 ⊕ Fin m) ⊕ (((Fin 1 ⊕ Fin m) × (Fin 1 ⊕ Fin m)) ⊕ ((Fin m × Fin s) ⊕ ((Fin E × Fin L) ⊕ Fin 2)))

section Wires

variable {m s E L : ℕ}

/-- Base wire. -/
def cBase (a : Fin 1 ⊕ Fin m) : CW m s E L := Sum.inl a
/-- Pair wire. -/
def cPr (a b : Fin 1 ⊕ Fin m) : CW m s E L := Sum.inr (Sum.inl (a, b))
/-- Chain wire `y_j^(2^(l+1))`. -/
def cCh (j : Fin m) (l : Fin s) : CW m s E L := Sum.inr (Sum.inr (Sum.inl (j, l)))
/-- Accumulator. -/
def cAc (k : Fin E) (t : Fin L) : CW m s E L := Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, t))))
/-- Spare wire. -/
def cDm (i : Fin 2) : CW m s E L := Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))

end Wires

/-- The data of a circuit for given DPRM data and chain length. -/
structure CircData where
  m : ℕ
  Qs : List (MvPolynomial (Fin 1 ⊕ Fin m) ℤ)
  hdeg : ∀ q ∈ Qs, q.totalDegree ≤ 2

namespace CircData

noncomputable section

variable (C : CircData)

/-- Terms of equation `k`. -/
noncomputable def T (s L : ℕ) (k : Fin C.Qs.length) : List (CW C.m s C.Qs.length L × Quad) :=
  polyTerms cBase cPr (Sum.inl 0) (C.Qs.get k)

/-- Number of accumulator slots per equation (independent of `s`). -/
noncomputable def L : ℕ :=
  (List.ofFn (fun k : Fin C.Qs.length => (C.T 0 0 k).length)).sum + 1

theorem T_length (s L' : ℕ) (k : Fin C.Qs.length) : (C.T s L' k).length = (C.T 0 0 k).length := by
  simp [T, polyTerms, List.length_flatMap, monoTerms_length]

theorem T_length_lt (s : ℕ) (k : Fin C.Qs.length) : (C.T s C.L k).length < C.L := by
  rw [T_length, L]
  have : (C.T 0 0 k).length ≤ (List.ofFn (fun k : Fin C.Qs.length => (C.T 0 0 k).length)).sum :=
    List.le_sum_of_mem (by simp)
  omega

/-- Accumulator function for equation `k`. -/
def acc (s : ℕ) (k : Fin C.Qs.length) (t : ℕ) : CW C.m s C.Qs.length C.L :=
  if h : t < C.L then cAc k ⟨t, h⟩ else cDm 0

/-- The previous wire in a squaring chain. -/
def prev {s : ℕ} (j : Fin C.m) (l : Fin s) : CW C.m s C.Qs.length C.L :=
  if h : l.val = 0 then cBase (Sum.inr j) else cCh j ⟨l.val - 1, by omega⟩

/-- All gates. -/
noncomputable def gates (s : ℕ) : List (Gate (CW C.m s C.Qs.length C.L)) :=
  ((Finset.univ.filter (fun p : (Fin 1 ⊕ Fin C.m) × (Fin 1 ⊕ Fin C.m) => p.1 ≠ p.2)).toList.map
      (fun p => ⟨cBase p.1, cBase p.2, cPr p.1 p.2, qId, qId, qNeg⟩)) ++
  ((Finset.univ : Finset (Fin C.m × Fin s)).toList.map
      (fun p => ⟨C.prev p.1 p.2, cCh p.1 p.2, cDm 0, qSq, qNeg, qZero⟩)) ++
  (List.finRange C.Qs.length).flatMap (fun k => sumGates (C.T s C.L k) (C.acc s k) (cDm 0) (cDm 1))

/-- Satisfaction at input `e`. -/
def Sat (s : ℕ) (e : ℕ) (x : CW C.m s C.Qs.length C.L → ℚ) : Prop :=
  (∀ g ∈ C.gates s, g.holds x) ∧ x (cBase (Sum.inl 0)) = e

theorem pair_of_sat {s e : ℕ} {x : CW C.m s C.Qs.length C.L → ℚ} (h : C.Sat s e x)
    (a b : Fin 1 ⊕ Fin C.m) (hab : a ≠ b) : x (cPr a b) = x (cBase a) + x (cBase b) := by
  have := h.1 ⟨cBase a, cBase b, cPr a b, qId, qId, qNeg⟩ (by
    simp only [gates, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact Or.inl (Or.inl ⟨(a, b), hab, rfl⟩))
  simp only [Gate.holds, qId_ev, qNeg_ev] at this
  linarith

theorem chain_of_sat {s e : ℕ} {x : CW C.m s C.Qs.length C.L → ℚ} (h : C.Sat s e x)
    (j : Fin C.m) : ∀ (l : ℕ) (hl : l < s), x (cCh j ⟨l, hl⟩) = x (cBase (Sum.inr j)) ^ 2 ^ (l + 1) := by
  intro l
  induction l with
  | zero =>
    intro hl
    have := h.1 ⟨C.prev j ⟨0, hl⟩, cCh j ⟨0, hl⟩, cDm 0, qSq, qNeg, qZero⟩ (by
      simp only [gates, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
      exact Or.inl (Or.inr ⟨(j, ⟨0, hl⟩), rfl⟩))
    simp only [Gate.holds, qSq_ev, qNeg_ev, qZero_ev, prev, dif_pos] at this
    simp only [zero_add, pow_one]
    linarith
  | succ l ih =>
    intro hl
    have := h.1 ⟨C.prev j ⟨l + 1, hl⟩, cCh j ⟨l + 1, hl⟩, cDm 0, qSq, qNeg, qZero⟩ (by
      simp only [gates, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
      exact Or.inl (Or.inr ⟨(j, ⟨l + 1, hl⟩), rfl⟩))
    simp only [Gate.holds, qSq_ev, qNeg_ev, qZero_ev, prev] at this
    rw [dif_neg (by omega)] at this
    simp only [Nat.add_sub_cancel] at this
    rw [ih (by omega)] at this
    rw [pow_succ 2 (l + 1), pow_mul]
    linarith

theorem eq_of_sat {s e : ℕ} {x : CW C.m s C.Qs.length C.L → ℚ} (h : C.Sat s e x)
    (k : Fin C.Qs.length) :
    (C.Qs.get k).eval₂ (Int.castRingHom ℚ) (fun i => x (cBase i)) = 0 := by
  have hs := sumGates_imp (C.T s C.L k) (C.acc s k) (cDm 0) (cDm 1) x (fun g hg => h.1 g (by
    simp only [gates, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
    exact Or.inr ⟨k, hg⟩))
  rw [T, polyTerms_eval cBase cPr (Sum.inl 0) x (fun a b hab => C.pair_of_sat h a b hab) _
    (C.hdeg _ (List.get_mem _ _))] at hs
  linarith

/-- Bounded denominators and a long squaring chain force integrality. -/
theorem int_of_pow (y : ℚ) (n M : ℕ) (hM : 0 < M) (hMn : M < 2 ^ n) (z : ℤ)
    (hz : (M : ℚ) * y ^ n = z) : ∃ t : ℤ, y = t := by
  have hden : (y ^ n).den ∣ M := by
    have hy : y ^ n = (z : ℚ) / (M : ℚ) := by
      field_simp; linarith
    rw [hy]
    have := Rat.den_dvd z (M : ℤ)
    rw [Rat.divInt_eq_div] at this
    push_cast at this
    exact Int.natCast_dvd_natCast.mp (by exact_mod_cast this)
  rw [Rat.den_pow] at hden
  have hle : y.den ^ n ≤ M := Nat.le_of_dvd hM hden
  have h1 : y.den = 1 := by
    by_contra hne
    have h2 : 2 ≤ y.den := by have := y.den_pos; omega
    have : 2 ^ n ≤ y.den ^ n := Nat.pow_le_pow_left h2 n
    omega
  exact ⟨y.num, by rw [← Rat.num_div_den y, h1]; simp⟩

theorem sound {s e : ℕ} {x : CW C.m s C.Qs.length C.L → ℚ} (h : C.Sat s e x)
    (M : ℕ) (hM : 0 < M) (hMs : M < 2 ^ 2 ^ s)
    (hint : ∀ w, ∃ z : ℤ, (M : ℚ) * x w = z) :
    ∃ t : Fin C.m → ℤ, ∀ q ∈ C.Qs, MvPolynomial.eval (Sum.elim (fun _ => (e : ℤ)) t) q = 0 := by
  have hy : ∀ j : Fin C.m, ∃ t : ℤ, x (cBase (Sum.inr j)) = t := by
    intro j
    rcases Nat.eq_zero_or_pos s with hs0 | hs0
    · obtain ⟨z, hz⟩ := hint (cBase (Sum.inr j))
      refine int_of_pow _ (2 ^ s) M hM hMs z ?_
      subst hs0; simpa using hz
    · obtain ⟨z, hz⟩ := hint (cCh j ⟨s - 1, by omega⟩)
      rw [C.chain_of_sat h j (s - 1) (by omega), show s - 1 + 1 = s by omega] at hz
      exact int_of_pow _ (2 ^ s) M hM hMs z hz
  choose t ht using hy
  refine ⟨t, fun q hq => ?_⟩
  obtain ⟨k, rfl⟩ := List.get_of_mem hq
  have h0 := C.eq_of_sat h k
  have hx : (fun i => x (cBase i)) = fun i => ((Sum.elim (fun _ => (e : ℤ)) t i : ℤ) : ℚ) := by
    funext i
    rcases i with i | j
    · rw [Fin.fin_one_eq_zero i, h.2]; simp
    · rw [ht j]; simp
  rw [hx] at h0
  have := MvPolynomial.hom_eval₂ (C.Qs.get k) (RingHom.id ℤ) (Int.castRingHom ℚ)
    (Sum.elim (fun _ => (e : ℤ)) t)
  rw [RingHom.comp_id] at this
  simp only [eq_intCast] at this
  have h1 : ((MvPolynomial.eval (Sum.elim (fun _ => (e : ℤ)) t) (C.Qs.get k) : ℤ) : ℚ) = 0 := by
    rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, this]
    convert h0 using 2
  exact_mod_cast h1

/-- Base values of a solution. -/
def yv (e : ℕ) (t : Fin C.m → ℤ) : Fin 1 ⊕ Fin C.m → ℤ := Sum.elim (fun _ => (e : ℤ)) t

/-- Integral wire values without accumulators. -/
def x0 (s e : ℕ) (t : Fin C.m → ℤ) : CW C.m s C.Qs.length C.L → ℤ
  | Sum.inl a => C.yv e t a
  | Sum.inr (Sum.inl (a, b)) => C.yv e t a + C.yv e t b
  | Sum.inr (Sum.inr (Sum.inl (j, l))) => t j ^ 2 ^ (l.val + 1)
  | Sum.inr (Sum.inr (Sum.inr _)) => 0

/-- Integral wire values. -/
def xZ (s e : ℕ) (t : Fin C.m → ℤ) : CW C.m s C.Qs.length C.L → ℤ
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, u)))) => tsumZ ((C.T s C.L k).take (u.val + 1)) (C.x0 s e t)
  | w => C.x0 s e t w

theorem xZ_of_T {s e : ℕ} (t : Fin C.m → ℤ) (k : Fin C.Qs.length) (p) (hp : p ∈ C.T s C.L k) :
    C.xZ s e t p.1 = C.x0 s e t p.1 := by
  rcases polyTerms_wire _ _ _ _ p hp with ⟨a, ha⟩ | ⟨a, b, ha⟩ <;> rw [ha] <;> rfl

theorem complete {s e : ℕ} (t : Fin C.m → ℤ)
    (ht : ∀ q ∈ C.Qs, MvPolynomial.eval (C.yv e t) q = 0) :
    C.Sat s e (fun w => (C.xZ s e t w : ℚ)) := by
  refine ⟨?_, by simp [xZ, x0, yv, cBase]⟩
  intro g hg
  simp only [gates, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and, List.mem_flatMap, List.mem_finRange] at hg
  rcases hg with (⟨⟨a, b⟩, -, rfl⟩ | ⟨⟨j, l⟩, -, rfl⟩) | ⟨k, hk⟩
  · simp [Gate.holds, xZ, x0, cBase, cPr]
  · simp only [Gate.holds, qSq_ev, qNeg_ev, qZero_ev, prev]
    split_ifs with hl
    · simp [xZ, x0, cBase, cCh, yv, hl]
    · simp only [xZ, x0, cCh, cDm]
      push_cast
      rw [show l.val - 1 + 1 = l.val by omega, ← pow_mul, ← pow_succ]
      ring
  · refine sumGates_of _ _ _ _ _ ?_ ?_ g hk
    · rw [T, polyTerms_eval cBase cPr (Sum.inl 0) _ (fun a b _ => by simp [xZ, x0, cBase, cPr])
        _ (C.hdeg _ (List.get_mem _ _))]
      have := MvPolynomial.hom_eval₂ (C.Qs.get k) (RingHom.id ℤ) (Int.castRingHom ℚ) (C.yv e t)
      rw [RingHom.comp_id] at this
      have h0 := ht (C.Qs.get k) (List.get_mem _ _)
      have hfun : (fun i => ((C.xZ s e t (cBase i) : ℤ) : ℚ)) = fun i => ((C.yv e t i : ℤ) : ℚ) := by
        funext i; rfl
      rw [hfun]
      simp only [eq_intCast] at this
      rw [← this]
      simp only [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom] at h0
      rw [h0]; simp
    · intro u hu
      have hL := C.T_length_lt s k
      simp only [acc, dif_pos (show u < C.L by omega), cAc, xZ]
      rw [tsumZ_cast]
      refine tsum'_congr _ _ _ (fun p hp => ?_)
      have := C.xZ_of_T (e := e) t k p (List.mem_of_mem_take hp)
      beta_reduce
      first | exact_mod_cast this.symm | exact_mod_cast this

end

end CircData

end SurfaceCore
