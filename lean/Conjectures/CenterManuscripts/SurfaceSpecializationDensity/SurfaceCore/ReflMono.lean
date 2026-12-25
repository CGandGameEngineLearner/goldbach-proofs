import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.ReflMat

/-!
Monomial words (proof of Lemma reflection24, middle paragraph).

Labels: `A, B, C` get the nonzero elements `(1,0), (0,1), (1,1)` of `F_2^2`.
For every mixed exponent `e` (two letters at least) of degree `n` whose label sum is the label
of `i`, some word has leading term `+-2^n A^e0 B^e1 C^e2 J_i` in degree `n` and is the identity
on the `A`-axis.
-/

namespace SurfaceCore

open MvPolynomial Matrix

noncomputable section

/-- `A^e0 B^e1 C^e2`. -/
def mono (e : Fin 3 → ℕ) : P3 := X 0 ^ e 0 * X 1 ^ e 1 * X 2 ^ e 2

/-- Total degree of an exponent. -/
def edeg (e : Fin 3 → ℕ) : ℕ := e 0 + e 1 + e 2

/-- The label sum of `e` is the label of `i`. -/
def labIs (e : Fin 3 → ℕ) (i : Fin 3) : Prop :=
  (e 0 + e 2) % 2 = (if i = 1 then 0 else 1) ∧ (e 1 + e 2) % 2 = (if i = 0 then 0 else 1)

/-- At least two letters occur. -/
def Mixed (e : Fin 3 → ℕ) : Prop :=
  (0 < e 0 ∧ 0 < e 1) ∨ (0 < e 0 ∧ 0 < e 2) ∨ (0 < e 1 ∧ 0 < e 2)

/-- Remove one copy of letter `j`. -/
def dec (e : Fin 3 → ℕ) (j : Fin 3) : Fin 3 → ℕ := fun k => if k = j then e k - 1 else e k

/-- The remaining index. -/
def third (i j : Fin 3) : Fin 3 :=
  if i ≠ 0 ∧ j ≠ 0 then 0 else if i ≠ 1 ∧ j ≠ 1 then 1 else 2

theorem mono_dec (e : Fin 3 → ℕ) (j : Fin 3) (h : 0 < e j) : mono e = X j * mono (dec e j) := by
  fin_cases j
  · obtain ⟨t, ht⟩ : ∃ t, e 0 = t + 1 := ⟨e 0 - 1, by simp at h; omega⟩
    simp [mono, dec, ht, pow_succ]; ring
  · obtain ⟨t, ht⟩ : ∃ t, e 1 = t + 1 := ⟨e 1 - 1, by simp at h; omega⟩
    simp [mono, dec, ht, pow_succ]; ring
  · obtain ⟨t, ht⟩ : ∃ t, e 2 = t + 1 := ⟨e 2 - 1, by simp at h; omega⟩
    simp [mono, dec, ht, pow_succ]; ring

theorem jm_bracket (i j : Fin 3) (h : i ≠ j) : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
    Jm i * Jm j - Jm j * Jm i = (ε : P3) • Jm (third i j) := by
  fin_cases i <;> fin_cases j <;> simp at h
  all_goals first
    | (refine ⟨1, Or.inl rfl, ?_⟩
       refine Matrix.ext (fun a b => ?_)
       fin_cases a <;> fin_cases b <;>
         simp [Jm, third, Matrix.mul_apply, Fin.sum_univ_three] <;> done)
    | (refine ⟨-1, Or.inr rfl, ?_⟩
       refine Matrix.ext (fun a b => ?_)
       fin_cases a <;> fin_cases b <;>
         simp [Jm, third, Matrix.mul_apply, Fin.sum_univ_three] <;> done)

/-- Evaluation on the `A`-axis: `B = C = 0`. -/
def evA : P3 →+* P3 := (MvPolynomial.aeval (![X 0, 0, 0] : Fin 3 → P3)).toRingHom

/-- A matrix that is the identity on the `A`-axis. -/
def axisA (M : M3) : Prop := evA.mapMatrix M = 1

theorem axisA_cword_right (u v : List (Fin 3)) (hv : axisA (wmat v)) :
    axisA (wmat (cword u v)) := by
  unfold axisA at *
  have h1 := congrArg evA.mapMatrix (wmat_mul_reverse u)
  have h2 := congrArg evA.mapMatrix (wmat_mul_reverse v)
  rw [map_mul, map_one] at h1 h2
  rw [hv, one_mul] at h2
  rw [wmat_cword, map_mul, map_mul, map_mul, hv, h2, mul_one, mul_one, h1]

theorem axisA_cword_left (u v : List (Fin 3)) (hu : axisA (wmat u)) :
    axisA (wmat (cword u v)) := by
  unfold axisA at *
  have h1 := congrArg evA.mapMatrix (wmat_mul_reverse u)
  have h2 := congrArg evA.mapMatrix (wmat_mul_reverse v)
  rw [map_mul, map_one] at h1 h2
  rw [hu, one_mul] at h1
  rw [wmat_cword, map_mul, map_mul, map_mul, hu, h1, one_mul, mul_one, h2]

theorem axisA_gen (j : Fin 3) (hj : j ≠ 0) : axisA (wmat (gen j)) := by
  unfold axisA
  fin_cases j
  · simp at hj
  all_goals
    refine Matrix.ext (fun a b => ?_)
    fin_cases a <;> fin_cases b <;>
      simp [gen, wmat, Smat, evA, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

/-- Leading term of the commutator word. -/
theorem lead_cword {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) {u v : List (Fin 3)} {U V : M3}
    (hu : Lead i (wmat u) U) (hv : Lead j (wmat v) V) :
    Lead (i + j) (wmat (cword u v)) (U * V - V * U) := by
  rw [wmat_cword]
  exact lead_comm hi hj hu hv (wmat_mul_reverse u) (wmat_mul_reverse v)

theorem smul_bracket (a b : P3) (J J' : M3) :
    (a • J) * (b • J') - (b • J') * (a • J) = (a * b) • (J * J' - J' * J) := by
  rw [smul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_smul, mul_comm b a]

/-- The bracket step: a generator letter `j` against a word with leading term on `J_i'`. -/
theorem lead_step {n : ℕ} (hn : 1 ≤ n) (j i' : Fin 3) (hji : j ≠ i') (w : List (Fin 3))
    (c : P3) (hw : Lead n (wmat w) (c • Jm i')) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      Lead (1 + n) (wmat (cword (gen j) w)) (((2 : P3) * (ε : P3) * X j * c) • Jm (third j i')) := by
  obtain ⟨ε, hε, hb⟩ := jm_bracket j i' hji
  refine ⟨ε, hε, ?_⟩
  have := lead_cword (le_refl 1) hn (lead_gen j) hw
  rw [smul_bracket, hb, smul_smul] at this
  convert this using 2
  ring

theorem peel_exists (e : Fin 3 → ℕ) (i : Fin 3) (hd : 3 ≤ edeg e) (hm : Mixed e)
    (hl : labIs e i) : ∃ j : Fin 3, j ≠ i ∧ 0 < e j ∧ Mixed (dec e j) := by
  by_contra hc
  push_neg at hc
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  fin_cases i <;> simp [Mixed, dec, labIs, edeg] at * <;> omega

theorem peel_label (e : Fin 3 → ℕ) (i j : Fin 3) (hl : labIs e i) (hj : 0 < e j) (hji : j ≠ i) :
    labIs (dec e j) (third j i) ∧ j ≠ third j i ∧ third j (third j i) = i := by
  fin_cases i <;> fin_cases j <;> simp [labIs, dec, third] at * <;> omega

theorem base_exists (e : Fin 3 → ℕ) (i : Fin 3) (hd : edeg e = 2) (hm : Mixed e)
    (hl : labIs e i) : ∃ j j' : Fin 3, j ≠ j' ∧ third j j' = i ∧ (j ≠ 0 ∨ j' ≠ 0) ∧
      mono e = X j * X j' := by
  simp only [Mixed, edeg, labIs] at hm hd hl
  rcases hm with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have e0 : e 0 = 1 := by omega
    have e1 : e 1 = 1 := by omega
    have e2 : e 2 = 0 := by omega
    refine ⟨0, 1, by decide, ?_, Or.inr (by decide), by simp [mono, e0, e1, e2]⟩
    fin_cases i <;> simp_all [third] <;> omega
  · have e0 : e 0 = 1 := by omega
    have e1 : e 1 = 0 := by omega
    have e2 : e 2 = 1 := by omega
    refine ⟨0, 2, by decide, ?_, Or.inr (by decide), by simp [mono, e0, e1, e2]⟩
    fin_cases i <;> simp_all [third] <;> omega
  · have e0 : e 0 = 0 := by omega
    have e1 : e 1 = 1 := by omega
    have e2 : e 2 = 1 := by omega
    refine ⟨1, 2, by decide, ?_, Or.inl (by decide), by simp [mono, e0, e1, e2]⟩
    fin_cases i <;> simp_all [third] <;> omega

theorem edeg_dec (e : Fin 3 → ℕ) (j : Fin 3) (h : 0 < e j) : edeg (dec e j) + 1 = edeg e := by
  fin_cases j <;> simp [edeg, dec] at * <;> omega

/-- Monomial words: the inductive construction of Lemma reflection24. -/
theorem mono_word : ∀ n : ℕ, ∀ e : Fin 3 → ℕ, edeg e = n → Mixed e → ∀ i : Fin 3, labIs e i →
    ∃ (w : List (Fin 3)) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
      Lead n (wmat w) (((ε : P3) * 2 ^ n * mono e) • Jm i) ∧ axisA (wmat w) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro e hn hm i hl
  have hn2 : 2 ≤ n := by
    subst hn; simp only [Mixed, edeg] at hm ⊢; omega
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · -- degree two
    obtain ⟨j, j', hjj, ht, hax, hmono⟩ := base_exists e i (by omega) hm hl
    obtain ⟨ε, hε, hL⟩ := lead_step (le_refl 1) j j' hjj (gen j') _ (lead_gen j')
    refine ⟨cword (gen j) (gen j'), ε, hε, ?_, ?_⟩
    · have hn' : n = 1 + 1 := by omega
      rw [ht] at hL
      rw [hn', hmono]
      convert hL using 2
      ring
    · rcases hax with h | h
      · exact axisA_cword_left _ _ (axisA_gen j h)
      · exact axisA_cword_right _ _ (axisA_gen j' h)
  · obtain ⟨j, hji, hj, hmj⟩ := peel_exists e i (by omega) hm hl
    obtain ⟨hl', hji', hti⟩ := peel_label e i j hl hj hji
    have hdeg := edeg_dec e j hj
    obtain ⟨w, ε, hε, hL, hax⟩ := ih (n - 1) (by omega) (dec e j) (by omega) hmj _ hl'
    obtain ⟨ε', hε', hL'⟩ := lead_step (by omega) j _ hji' w _ hL
    refine ⟨cword (gen j) w, ε' * ε, ?_, ?_, axisA_cword_right _ _ hax⟩
    · rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> simp
    · have hn' : n = 1 + (n - 1) := by omega
      rw [hti] at hL'
      rw [hn', mono_dec e j hj]
      convert hL' using 2
      push_cast
      rw [show 1 + (n - 1) = (n - 1) + 1 by omega, pow_succ]
      ring

end

end SurfaceCore
