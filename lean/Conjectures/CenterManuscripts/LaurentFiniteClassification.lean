import Mathlib
import Conjectures.CenterManuscripts.LaurentOrbitSearch

/- SPDX-License-Identifier: Apache-2.0 -/

namespace LaurentFiniteClassificationProof

private lemma orbit_mem_of_ok {K : Type} [Field K] (L : Subalgebra ℤ K)
    (U : List (K × K))
    (hok : ∀ t ∈ U, t.2 ∈ L ∧ t.1 * (t.2 - 1) ∈ L)
    (h0 : (U.map (fun t => t.1 * t.2 ^ 0)).sum ∈ L) :
    ∀ n : ℕ, (U.map (fun t => t.1 * t.2 ^ n)).sum ∈ L := by
  intro n
  induction n with
  | zero => exact h0
  | succ k ih =>
    have hdiff : (U.map (fun t => t.1 * t.2 ^ (k + 1))).sum -
        (U.map (fun t => t.1 * t.2 ^ k)).sum =
        (U.map (fun t => (t.1 * (t.2 - 1)) * t.2 ^ k)).sum := by
      clear hok h0 ih
      induction U with
      | nil => simp
      | cons t ts ihts =>
        simp only [List.map_cons, List.sum_cons]
        have h1 : t.1 * t.2 ^ (k + 1) - t.1 * t.2 ^ k = t.1 * (t.2 - 1) * t.2 ^ k := by ring
        rw [add_sub_add_comm, h1, ihts]
    have hmem_diff : (U.map (fun t => (t.1 * (t.2 - 1)) * t.2 ^ k)).sum ∈ L := by
      apply L.list_sum_mem
      intro x hx
      rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
      exact L.mul_mem (hok t ht).2 (L.pow_mem (hok t ht).1 k)
    have heq : (U.map (fun t => t.1 * t.2 ^ (k + 1))).sum =
        (U.map (fun t => (t.1 * (t.2 - 1)) * t.2 ^ k)).sum +
        (U.map (fun t => t.1 * t.2 ^ k)).sum := eq_add_of_sub_eq hdiff
    rw [heq]
    exact L.add_mem hmem_diff ih

private def lfcPost (r : Option (List (List ℚ)) × List ℚ × List ℚ) :
    List (List ℚ) × Option ℕ :=
  match r.1 with
  | some w => (w, none)
  | none => ([], some 0)

private lemma lfcPost_computable : Computable lfcPost := by
  apply (Computable.option_casesOn Computable.fst
    (Computable.const (([] : List (List ℚ)), (some 0 : Option ℕ)))
    ((Computable.snd.pair (Computable.const (none : Option ℕ)))).to₂).of_eq
  rintro ⟨o, y, c⟩
  cases o <;> rfl

end LaurentFiniteClassificationProof

theorem Conjectures.CenterManuscripts.LaurentFiniteClassification : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let B := List A; let T := List (ℤ × List ℕ); let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); let ev := fun {K : Type} [Field K] [NumberField K] (a : K) (u : K × K) (p : P) => (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum; ∃ f : A × B × List P × Option A →. (B × Option ℕ), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (s : B) (F : List P) (b : Option A) (σ : K ≃ₐ[ℚ] K), (∀ y : K, σ (σ y) = y) → (∀ t ∈ b, val a t = σ a ∧ σ a ≠ a) → let Y := {x | x ≠ 0 ∧ (b.isSome = true → x * σ x = 1) ∧ ∀ p ∈ F, ev a (x,x⁻¹) p ∈ O a s}; ∃ r ∈ f (l,s,F,b), (r.2 = none → ∀ x : K, (x ∈ r.1.map (val a) ↔ x ∈ Y)) ∧ (r.2 ≠ none → Y.Infinite)) := by
  classical
  intro A P pol valid val Z B T S R O ev
  obtain ⟨g, hg_rec, hg_spec⟩ := Conjectures.CenterManuscripts.LaurentOrbitSearch
  refine ⟨fun u => (g u).map LaurentFiniteClassificationProof.lfcPost,
    hg_rec.map (LaurentFiniteClassificationProof.lfcPost_computable.comp Computable.snd).to₂, ?_⟩
  intro K _ _ a l hl s F b σ hσ hb Y
  obtain ⟨r, hr_mem, hr_fin, hr_inf⟩ := hg_spec K a l hl s F b σ hσ hb
  refine ⟨LaurentFiniteClassificationProof.lfcPost r,
    Part.mem_map LaurentFiniteClassificationProof.lfcPost hr_mem, ?_, ?_⟩
  · cases hr1 : r.1 with
    | none =>
      simp [LaurentFiniteClassificationProof.lfcPost, hr1]
    | some w =>
      intro _
      have h1 : (LaurentFiniteClassificationProof.lfcPost r).1 = w := by
        simp [LaurentFiniteClassificationProof.lfcPost, hr1]
      rw [h1]
      exact hr_fin w hr1
  · cases hr1 : r.1 with
    | some w =>
      simp [LaurentFiniteClassificationProof.lfcPost, hr1]
    | none =>
      intro _
      obtain ⟨hy, hinj, hcond, horb⟩ := hr_inf hr1
      have hmem : ∀ n : ℕ, val a r.2.1 * val a r.2.2 ^ n ∈ Y := by
        intro n
        refine ⟨(hcond n).1, (hcond n).2, fun p hp => ?_⟩
        obtain ⟨U, hok, heq⟩ := horb p hp
        have h0' : ev a (val a r.2.1 * val a r.2.2 ^ 0, (val a r.2.1 * val a r.2.2 ^ 0)⁻¹) p =
            (U.map (fun t => t.1 * t.2 ^ 0)).sum := heq 0
        have h0 : (U.map (fun t => t.1 * t.2 ^ 0)).sum ∈ O a s := by
          rw [← h0', pow_zero, mul_one]
          exact hy.2.2 p hp
        have hn : ev a (val a r.2.1 * val a r.2.2 ^ n, (val a r.2.1 * val a r.2.2 ^ n)⁻¹) p =
            (U.map (fun t => t.1 * t.2 ^ n)).sum := heq n
        rw [hn]
        exact LaurentFiniteClassificationProof.orbit_mem_of_ok (O a s) U hok h0 n
      exact Set.infinite_of_injective_forall_mem hinj hmem
