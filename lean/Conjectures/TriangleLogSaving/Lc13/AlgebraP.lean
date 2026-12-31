import Conjectures.TriangleLogSaving.Lc13.Defs

namespace LeafD
open Finset

theorem rep_one {ι : Type} : Rep (ι := ι) 0 (fun _ => 1) := by
  classical
  refine ⟨fun U => if U = ∅ then 1 else 0, ?_, ?_⟩
  · intro T h
    by_cases ht : T = ∅ <;> simp_all
  · intro T
    simp

theorem rep_add {ι : Type} {d : ℕ} {f g : Finset ι → ℝ} (hf : Rep d f) (hg : Rep d g) : Rep d (fun T => f T + g T) := by
  obtain ⟨a, ha, ea⟩ := hf
  obtain ⟨b, hb, eb⟩ := hg
  refine ⟨fun T => a T + b T, ?_, fun T => by simp only [ea, eb, sum_add_distrib]⟩
  intro T h
  by_cases ht : a T = 0
  · exact hb T (by simpa [ht] using h)
  exact ha T ht

private theorem rep_le {ι : Type} {d e : ℕ} {f : Finset ι → ℝ}
    (h : d ≤ e) (hf : Rep d f) : Rep e f := by
  obtain ⟨a, ha, ea⟩ := hf
  exact ⟨a, fun T ht => (ha T ht).trans h, ea⟩

private theorem rep_scale {ι : Type} {d : ℕ} {f : Finset ι → ℝ}
    (c : ℝ) (hf : Rep d f) : Rep d (fun T => c * f T) := by
  obtain ⟨a, ha, ea⟩ := hf
  exact ⟨fun T => c * a T, fun T ht => ha T (right_ne_zero_of_mul ht),
    fun T => by simp only [ea, mul_sum]⟩

theorem rep_flip {ι : Type} {d : ℕ} {f : Finset ι → ℝ} (hf : Rep d f) : Rep d (fun T => 1 - f T) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using
    rep_add (rep_le (Nat.zero_le d) rep_one) (rep_scale (-1) hf)

theorem rep_x {ι : Type} [DecidableEq ι] (i : ι) : Rep 1 (fun T => if i ∈ T then 1 else 0) := by
  refine ⟨fun U => if U = {i} then 1 else 0, ?_, ?_⟩
  · intro T h
    by_cases ht : T = {i} <;> simp_all
  · intro T
    simp

private theorem eval_all {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Finset ι) (a : Finset ι → ℝ) :
    ∑ U ∈ T.powerset, a U = ∑ U, if U ⊆ T then a U else 0 := by
  rw [← sum_filter]
  congr 1
  ext
  simp

private theorem rep_mul {ι : Type} [Fintype ι] {d e : ℕ} {f g : Finset ι → ℝ}
    (hf : Rep d f) (hg : Rep e g) : Rep (d+e) (fun T => f T * g T) := by
  classical
  obtain ⟨a, ha, ea⟩ := hf
  obtain ⟨b, hb, eb⟩ := hg
  refine ⟨fun W => ∑ U, ∑ V, if U ∪ V = W then a U * b V else 0, ?_, ?_⟩
  · intro W h
    by_contra hn
    apply h
    refine sum_eq_zero fun U _ => sum_eq_zero fun V _ => ?_
    split
    · next hw =>
        by_cases hu : a U = 0
        · simp [hu]
        by_cases hv : b V = 0
        · simp [hv]
        exact (hn (hw ▸ (card_union_le U V).trans (Nat.add_le_add (ha U hu) (hb V hv)))).elim
    · rfl
  · intro T
    dsimp only
    rw [ea, eb, eval_all T a, eval_all T b, sum_mul, sum_comm (s := T.powerset)]
    refine sum_congr rfl fun U _ => ?_
    rw [mul_sum, sum_comm (s := T.powerset)]
    refine sum_congr rfl fun V _ => ?_
    by_cases hu : U ⊆ T <;> by_cases hv : V ⊆ T <;>
      simp [hu, hv, union_subset_iff]

theorem rep_prod {ι κ : Type} [Fintype ι] (s : Finset κ) (d : ℕ) (f : κ → Finset ι → ℝ)
    (hf : ∀ i ∈ s, Rep d (f i)) : Rep (d * s.card) (fun T => ∏ i ∈ s, f i T) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (rep_one (ι := ι))
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, Nat.mul_succ, Nat.add_comm]
    simp only [prod_insert hi]
    exact rep_mul (hf i (mem_insert_self ..)) (ih fun j hj => hf j (mem_insert_of_mem hj))

private theorem rep_sum {ι κ : Type} {d : ℕ} (s : Finset κ) (f : κ → Finset ι → ℝ)
    (hf : ∀ i, Rep d (f i)) : Rep d (fun T => ∑ i ∈ s, f i T) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rep_scale 0 (rep_le (Nat.zero_le d) (rep_one (ι := ι)))
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact rep_add (hf i) ih

theorem rep_subst {ι : Type} [Fintype ι] {m d k : ℕ} (a : Finset (Fin m) → ℝ)
    (ha : ∀ T, a T ≠ 0 → T.card ≤ d) (f : Fin m → Finset ι → ℝ) (hf : ∀ i, Rep k (f i)) :
    Rep (k*d) (fun T => ∑ U : Finset (Fin m), a U * ∏ i ∈ U, f i T) := by
  refine rep_sum univ (fun U T => a U * ∏ i ∈ U, f i T) ?_
  intro U
  by_cases h : a U = 0
  · simpa [h] using rep_scale 0 (rep_le (Nat.zero_le (k*d)) (rep_one (ι := ι)))
  exact rep_scale _ (rep_le (Nat.mul_le_mul_left k (ha U h)) (rep_prod U k f fun i _ => hf i))

end LeafD
