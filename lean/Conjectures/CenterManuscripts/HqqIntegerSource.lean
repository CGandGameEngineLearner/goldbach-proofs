import Mathlib
import Conjectures.CenterManuscripts.CuspDegreeBoundary.DprmCore.BrFinal

namespace HqqIntegerSourceAux

open MvPolynomial

/-- The polynomial denoted by a signed code, as in the task statement. -/
noncomputable def polyOf (n : ℕ) (p : List (ℤ × List ℕ)) : MvPolynomial (Fin n) ℤ :=
  (p.map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then
    (MvPolynomial.X (⟨i,h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum

theorem polyOf_append (n : ℕ) (a b : List (ℤ × List ℕ)) :
    polyOf n (a ++ b) = polyOf n a + polyOf n b := by
  simp only [polyOf, List.map_append, List.sum_append]

theorem polyOf_rep (n : ℕ) (t : ℤ × List ℕ) (k : ℕ) :
    polyOf n ((List.range k).map fun _ => t) = (k : MvPolynomial (Fin n) ℤ) * polyOf n [t] := by
  induction k with
  | zero => simp [polyOf]
  | succ k ih =>
    rw [List.range_succ, List.map_append, polyOf_append, ih]
    simp only [List.map_cons, List.map_nil]
    push_cast
    ring

theorem polyOf_surj (n : ℕ) (R : MvPolynomial (Fin n) ℤ) : ∃ c, polyOf n c = R := by
  induction R using MvPolynomial.induction_on with
  | C a => exact ⟨[(a, [])], by simp [polyOf]⟩
  | add p q hp hq =>
    obtain ⟨cp, hcp⟩ := hp
    obtain ⟨cq, hcq⟩ := hq
    exact ⟨cp ++ cq, by rw [polyOf_append, hcp, hcq]⟩
  | mul_X p i hp =>
    obtain ⟨cp, hcp⟩ := hp
    refine ⟨cp.map (fun t => (t.1, t.2 ++ [i.val])), ?_⟩
    rw [← hcp]
    unfold polyOf
    rw [List.map_map, ← List.sum_map_mul_right]
    congr 1
    apply List.map_congr_left
    intro t _
    simp [List.map_append, List.prod_append, mul_assoc, i.isLt]

theorem sum_sq_eq_zero (l : List ℤ) : (l.map fun a => a ^ 2).sum = 0 ↔ ∀ a ∈ l, a = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h0 : 0 ≤ (l.map fun a => a ^ 2).sum :=
      List.sum_nonneg (fun b hb => by
        obtain ⟨c, _, rfl⟩ := List.mem_map.1 hb
        exact sq_nonneg c)
    simp only [List.map_cons, List.sum_cons, List.mem_cons, forall_eq_or_imp]
    rw [← ih]
    constructor
    · intro h
      have ha : a ^ 2 = 0 := by nlinarith [sq_nonneg a]
      refine ⟨pow_eq_zero_iff (n := 2) (by norm_num) |>.1 ha, ?_⟩
      nlinarith [sq_nonneg a]
    · rintro ⟨rfl, h⟩
      rw [h]
      ring

theorem main_red (V : ℕ → Prop) (hV : REPred V) :
    ManyOneReducible V (fun d : ℕ × List (ℤ × List ℕ) =>
      ∃ x : Fin d.1 → ℤ, MvPolynomial.eval x (polyOf d.1 d.2) = 0) := by
  obtain ⟨n, Qs, -, hK⟩ := DprmCore.dprm_complete_quad
  have hred := hK.2 V hV
  refine hred.trans ?_
  let R : MvPolynomial (Fin (n + 1)) ℤ := (Qs.map fun q => q ^ 2).sum + X 0 ^ 2
  obtain ⟨cR, hcR⟩ := polyOf_surj (n + 1) R
  let f : ℕ → ℕ × List (ℤ × List ℕ) := fun e =>
    (n + 1, cR ++ (List.range e).map (fun _ => ((-2 : ℤ), [0])) ++
      (List.range (e * e)).map (fun _ => ((1 : ℤ), ([] : List ℕ))))
  have hf : Primrec f := by
    refine Primrec.pair (Primrec.const _) ?_
    refine Primrec.list_append.comp (Primrec.list_append.comp (Primrec.const _) ?_) ?_
    · exact Primrec.list_map Primrec.list_range (Primrec₂.const _)
    · exact Primrec.list_map (Primrec.list_range.comp (Primrec.nat_mul.comp Primrec.id Primrec.id))
        (Primrec₂.const _)
  refine ⟨f, hf.to_comp, fun e => ?_⟩
  have hev : ∀ x : Fin (n + 1) → ℤ, MvPolynomial.eval x (polyOf (n + 1) (f e).2) =
      (Qs.map fun q => (MvPolynomial.eval x q) ^ 2).sum + (x 0 - (e : ℤ)) ^ 2 := by
    intro x
    show MvPolynomial.eval x (polyOf (n + 1) (cR ++ (List.range e).map (fun _ => ((-2 : ℤ), [0])) ++
      (List.range (e * e)).map (fun _ => ((1 : ℤ), ([] : List ℕ))))) = _
    rw [polyOf_append, polyOf_append, polyOf_rep, polyOf_rep, hcR]
    simp only [R, polyOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
      List.prod_nil, map_add, map_mul, map_pow, map_natCast, eval_C, eval_X, map_list_sum,
      List.map_map, Function.comp_def, map_one, mul_one, add_zero]
    simp
    ring
  show (∃ z : Fin (n + 1) → ℤ, z 0 = (e : ℤ) ∧ ∀ q ∈ Qs, MvPolynomial.eval z q = 0) ↔
    ∃ x : Fin (n + 1) → ℤ, MvPolynomial.eval x (polyOf (n + 1) (f e).2) = 0
  simp only [hev]
  have hmm : ∀ x : Fin (n + 1) → ℤ, (Qs.map fun q => (MvPolynomial.eval x q) ^ 2) =
      ((Qs.map fun q => MvPolynomial.eval x q).map fun a => a ^ 2) := by
    intro x
    rw [List.map_map]
    rfl
  constructor
  · rintro ⟨z, hz0, hzq⟩
    refine ⟨z, ?_⟩
    have : (Qs.map fun q => (MvPolynomial.eval z q) ^ 2).sum = 0 := by
      rw [hmm z]
      exact (sum_sq_eq_zero _).2 (fun a ha => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
        exact hzq q hq)
    rw [this, hz0]
    ring
  · rintro ⟨x, hx⟩
    have h0 : 0 ≤ (Qs.map fun q => (MvPolynomial.eval x q) ^ 2).sum :=
      List.sum_nonneg (fun b hb => by
        obtain ⟨c, _, rfl⟩ := List.mem_map.1 hb
        exact sq_nonneg _)
    have hs : (Qs.map fun q => (MvPolynomial.eval x q) ^ 2).sum = 0 := by
      nlinarith [sq_nonneg (x 0 - (e : ℤ))]
    have hd : (x 0 - (e : ℤ)) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x 0 - (e : ℤ))]
    refine ⟨x, ?_, ?_⟩
    · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hd
      linarith
    · intro q hq
      rw [hmm x] at hs
      exact (sum_sq_eq_zero _).1 hs _ (List.mem_map.2 ⟨q, hq, rfl⟩)

end HqqIntegerSourceAux

theorem Conjectures.CenterManuscripts.HqqIntegerSource : (by
  classical
  exact let C := List (ℤ × List ℕ); let poly := fun (n : ℕ) (p : C) => (p.map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i,h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum; let I := fun d : ℕ × C => ∃ x : Fin d.1 → ℤ, MvPolynomial.eval x (poly d.1 d.2) = 0; ∀ V : ℕ → Prop, REPred V → ManyOneReducible V I) := by
  intro C poly I V hV
  exact HqqIntegerSourceAux.main_red V hV
