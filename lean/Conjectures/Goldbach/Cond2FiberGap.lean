import Mathlib

open Finset

private theorem fiber_step {a b p : ℝ} (hb : 0 ≤ b) (ha : b ≤ a)
    (hp : 0 < p) (hp' : p < 1) :
    (a+b)^p ≤ a^p + ((2:ℝ)^p-1)*b^p := by
  rcases (hb.trans ha).eq_or_lt with h|h
  · have : b = 0 := by linarith
    simp [← h,this,Real.zero_rpow hp.ne']
  have f := Real.concaveOn_rpow hp.le hp'.le
  have u : 0 ≤ (a-b)/a := div_nonneg (sub_nonneg.mpr ha) h.le
  have v : 0 ≤ b/a := div_nonneg hb h.le
  have e : (a-b)/a+b/a=1 := by field_simp; ring
  have g := f.2 (Set.mem_Ici.mpr hb) (Set.mem_Ici.mpr (add_nonneg h.le hb)) u v e
  have g' := f.2 (Set.mem_Ici.mpr hb) (Set.mem_Ici.mpr (add_nonneg h.le hb)) v u
    ((add_comm _ _).trans e)
  simp only [smul_eq_mul] at g g'
  rw [show (a-b)/a*b+b/a*(a+b)=2*b by field_simp; ring,Real.mul_rpow (by norm_num) hb] at g
  rw [show b/a*b+(a-b)/a*(a+b)=a by field_simp;ring] at g'
  linarith only [g,g',congrArg (fun t => t*(a+b)^p) e,congrArg (fun t => t*b^p) e]

private theorem fiber_sum {I : Type} [DecidableEq I] (c : I → ℝ) {p : ℝ}
    (hp : 0 < p) (hp' : p < 1) (s : Finset I) (a : I) (ha : a ∈ s)
    (hm : ∀ i ∈ s, |c i| ≤ |c a|) :
    (2-(2:ℝ)^p) * (∑ i ∈ s.erase a, |c i|^p) ≤
    (∑ i ∈ s, |c i|^p) - |∑ i ∈ s, c i|^p := by
  have aux (t : Finset I) (ht : t ⊆ s) :
      ((∑ i ∈ t, |c i|) + |c a|)^p ≤ |c a|^p + ((2:ℝ)^p-1)*(∑ i ∈ t, |c i|^p) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [sum_insert hi,sum_insert hi]
      have h₁ := ih ((insert_subset_iff.mp ht).2)
      have h₂ := fiber_step (abs_nonneg (c i)) ((hm i ((insert_subset_iff.mp ht).1)).trans
        (le_add_of_nonneg_left (show 0 ≤ ∑ j ∈ t, |c j| from sum_nonneg fun j _ => abs_nonneg _))) hp hp'
      rw [show |c i| + (∑ j ∈ t, |c j|) + |c a| =
        (∑ j ∈ t, |c j|) + |c a| + |c i| by ring]
      linarith only [h₁,h₂]
  have h := aux (s.erase a) (erase_subset _ _)
  rw [sum_erase_add _ _ ha] at h
  have ht := Real.rpow_le_rpow (abs_nonneg _) (abs_sum_le_sum_abs c s) hp.le
  linarith only [h,ht,sum_erase_add s (fun i => |c i|^p) ha]

theorem Conjectures.Goldbach.Cond2FiberGap : (∀ (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (q : I → J) (c : I → ℝ) (p : ℝ), 0 < p → p < 1 →
  ∃ s : Finset I, Set.InjOn q (s : Set I) ∧
    (∀ i, ∃ j ∈ s, q j = q i ∧ |c i| ≤ |c j|) ∧
    (2 - (2 : ℝ)^p) * (∑ i ∈ Finset.univ \ s, |c i|^p) ≤
      (∑ i, |c i|^p) - ∑ j, |∑ i ∈ Finset.univ.filter (fun i => q i = j), c i|^p) := by
  intro I J _ _ _ _ q c p hp hp'
  classical
  cases isEmpty_or_nonempty I with
  | inl hi =>
    exact ⟨∅,by simp,fun i => isEmptyElim i,by simp [Real.zero_rpow hp.ne']⟩
  | inr hi =>
    let T := fun j => univ.filter (fun i => q i = j)
    have hc : ∀ j, ∃ a : I, (T j).Nonempty →
        a ∈ T j ∧ ∀ i ∈ T j, |c i| ≤ |c a| := by
      intro j
      by_cases h : (T j).Nonempty
      · obtain ⟨a,ha,hm⟩ := exists_max_image (T j) (fun i => |c i|) h
        exact ⟨a,fun _ => ⟨ha,hm⟩⟩
      · exact ⟨Classical.choice hi,fun e => (h e).elim⟩
    choose f hf using hc
    let s := univ.filter (fun i => f (q i) = i)
    refine ⟨s,?_,?_,?_⟩
    · intro i hi j hj he
      have h₁ := (mem_filter.mp hi).2
      have h₂ := (mem_filter.mp hj).2
      exact h₁.symm.trans ((congrArg f he).trans h₂)
    · intro i
      have h : i ∈ T (q i) := by simp [T]
      obtain ⟨ha,hm⟩ := hf (q i) ⟨i,h⟩
      have he := (mem_filter.mp ha).2
      exact ⟨f (q i),mem_filter.mpr ⟨mem_univ _,congrArg f he⟩,he,hm _ h⟩
    · rw [← sum_fiberwise (univ \ s) q (fun i => |c i|^p),
        ← sum_fiberwise univ q (fun i => |c i|^p),mul_sum,← sum_sub_distrib]
      apply sum_le_sum
      intro j _
      have ht : (univ \ s).filter (fun i => q i = j) = (T j).erase (f j) := by
        ext i
        by_cases he : q i = j <;> simp [s,T,he,ne_comm]
      rw [ht]
      change _ ≤ (∑ i ∈ T j, |c i|^p) - |∑ i ∈ T j, c i|^p
      by_cases h : (T j).Nonempty
      · exact fiber_sum c hp hp' (T j) (f j) (hf j h).1 (hf j h).2
      · rw [not_nonempty_iff_eq_empty.mp h]
        simp [Real.zero_rpow hp.ne']
