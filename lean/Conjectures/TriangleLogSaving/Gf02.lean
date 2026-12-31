import Mathlib

theorem Conjectures.TriangleLogSaving.Gf02 : (open scoped Classical in
∀ m R : ℕ, 2 ≤ m → 100 ≤ R →
let v := fun t : Fin m => (R:ℤ)^t.val
let H := fun x : ℤ => (∑ t : Fin m, (if x = 2*v t ∨ x = -2*v t then (1:ℝ) else 0)) -
 (if x = 0 then 1 else 0)
let a := fun (f : ℤ → ℝ) (t : Fin m) (x : ℤ) => f (x-v t) + f (x+v t)
∀ f : ℤ →₀ ℝ, (∀ t : Fin m, ∀ z : ℤ, a H t z = 0 → a f t z = 0) ↔
 ∃ c : ℝ, ∀ z : ℤ, f z = c * H z) := by
  classical
  intro m R hm hR v H a f
  constructor
  · intro h
    have pos (i : Fin m) : 0 < v i := by unfold v; positivity
    have inj : Function.Injective v := by
      intro i j e
      exact Fin.ext ((pow_right_strictMono₀ (show 1 < (R : ℤ) by omega)).injective e)
    have other (x : ℤ) (hx : ∀ i, ¬(x = 2*v i ∨ x = -2*v i)) :
        H x = -(if x = 0 then 1 else 0) := by
      simp only [H, ite_eq_right (hx _), Finset.sum_const_zero, zero_sub]
    have h0 : H 0 = -1 := by
      rw [other 0 (fun i => by have := pos i; omega)]
      simp
    have special (i : Fin m) (x : ℤ) (hx : x = 2*v i ∨ x = -2*v i) : H x = 1 := by
      have pi := pos i
      unfold H
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), ite_eq_left hx,
        ite_eq_right (show x ≠ 0 by omega), sub_zero]
      intro j _ hj
      have pj := pos j
      have hij : v j ≠ v i := fun e => hj (inj e)
      exact ite_eq_right (by omega)
    let T := f.support.filter fun x => H x = 0
    have empty : ¬T.Nonempty := by
      intro hT
      obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image T abs hT
      obtain ⟨hf,hz0⟩ := Finset.mem_filter.mp hz
      have fnz := Finsupp.mem_support_iff.mp hf
      have zne : z ≠ 0 := by intro e; rw [e,h0] at hz0; norm_num at hz0
      obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ v
        ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
      have pi := pos i
      have high (y : ℤ) (hy : |z| < |y|) (hy' : 2*v i < |y|) : H y = 0 ∧ f y = 0 := by
        have ny : y ≠ 0 := by intro e; rw [e,abs_zero] at hy'; omega
        have hh : H y = 0 := by
          rw [other y,ite_eq_right ny,neg_zero]
          intro j
          have pj := pos j
          have lj := hi j (Finset.mem_univ _)
          rw [lt_abs] at hy'
          omega
        exact ⟨hh, by
          by_contra hne
          exact hy.not_ge (hmax y (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne,hh⟩))⟩
      rcases lt_or_gt_of_ne zne with l | l
      · obtain ⟨h1,h2⟩ := high (z-v i-v i)
          (by rw [abs_of_neg l,abs_of_neg (by omega)]; omega)
          (by rw [abs_of_neg (by omega)]; omega)
        have eq : z - v i + v i = z := by omega
        exact fnz (by simpa only [a,eq,h2,zero_add] using h i (z-v i) (by simp only [a,eq,h1,hz0,zero_add]))
      · obtain ⟨h1,h2⟩ := high (z+v i+v i)
          (by rw [abs_of_pos l,abs_of_pos (by omega)]; omega)
          (by rw [abs_of_pos (by omega)]; omega)
        have eq : z + v i - v i = z := by omega
        exact fnz (by simpa only [a,eq,h2,add_zero] using h i (z+v i) (by simp only [a,eq,h1,hz0,zero_add]))
    refine ⟨-f 0, ?_⟩
    intro z
    by_cases hz : z = 0
    · simp [hz,h0]
    by_cases hs : ∃ i, z = 2*v i ∨ z = -2*v i
    · obtain ⟨i,hi⟩ := hs
      have hu := special i z hi
      rw [hu,mul_one]
      rcases hi with rfl | rfl
      · have hh := h i (v i)
        simp only [a, sub_self, ← two_mul, h0, hu, neg_add_cancel, forall_true_left] at hh
        linarith
      · have e : -v i - v i = -2*v i := by ring
        have hh := h i (-v i)
        simp only [a,e,neg_add_cancel,h0,hu,add_neg_cancel,forall_true_left] at hh
        linarith
    · have hu : H z = 0 := by rw [other z (not_exists.mp hs), ite_eq_right hz,neg_zero]
      rw [hu,mul_zero]
      by_contra hf
      exact empty ⟨z,Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hf,hu⟩⟩
  · rintro ⟨c,hc⟩ i z h
    unfold a at *
    rw [hc,hc,← mul_add,h,mul_zero]
