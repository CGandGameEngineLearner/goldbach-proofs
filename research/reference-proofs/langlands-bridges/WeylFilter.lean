import Mathlib
namespace V1Assembly

theorem weylFilter {V Z : Type} [AddCommGroup V] [Module ℂ V]
    (T : Z → Module.End ℂ V) (b : ℕ) (nu : Fin b → Z → ℂ) (w : Fin b → V)
    (hw : ∀ i z, T z (w i) = nu i z • w i) (a : Fin b → Z) :
    (List.ofFn (fun i => (a i, nu i (a i)))).foldl
      (fun y p => T p.1 y - p.2 • y) (∑ i, w i) = 0 := by
  let step := fun (y : V) (p : Z × ℂ) => T p.1 y - p.2 • y
  have expand (l : List (Z × ℂ)) (v : Fin b → V) :
      l.foldl step (∑ i, v i) = ∑ i, l.foldl step (v i) := by
    induction l generalizing v with
    | nil => rfl
    | cons p l ih =>
      simp only [List.foldl_cons]
      have h : step (∑ i, v i) p = ∑ i, step (v i) p := by
        simp only [step, map_sum, Finset.smul_sum, Finset.sum_sub_distrib]
      rw [h]
      exact ih (fun i => step (v i) p)
  have kill (i : Fin b) (l : List (Z × ℂ)) (c : ℂ)
      (h : (a i, nu i (a i)) ∈ l) : l.foldl step (c • w i) = 0 := by
    induction l generalizing c with
    | nil => simp at h
    | cons p l ih =>
      rw [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | h'
      · have hz (s : List (Z × ℂ)) : s.foldl step 0 = 0 := by
          induction s with
          | nil => rfl
          | cons r s ih' => simpa [step] using ih'
        rw [← hz l]
        congr 1
        simp only [step, map_smul, hw, smul_comm c (nu i (a i)), sub_self]
      · have he : step (c • w i) p = (c * nu i p.1 - p.2 * c) • w i := by
          simp only [step, map_smul, hw, sub_smul, mul_smul]
        rw [he]
        exact ih _ h'
  rw [expand _ w]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have h := kill i (List.ofFn (fun j => (a j, nu j (a j)))) 1
    (List.mem_ofFn.mpr ⟨i,rfl⟩)
  simpa only [one_smul] using h

#print axioms weylFilter
end V1Assembly
