import Conjectures.TriangleLogSaving.Nx06.Complete
import Conjectures.TriangleLogSaving.Nx06.Midpoint

namespace XFour
open Finset

namespace FreePlane

/- On the triangle 49, 81, 135 the first 48 rows of the scaled
   inverse vanish, as do three of the four annihilators. The last
   annihilator restricts to 22 times the vector (149,123,376).
   This gives a plane of directions vanishing in the first 48 coordinates. -/

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
private lemma blank : ∀ j ∈ (range 48 ∪ Ico 171 174),
    adj j 49 = 0 ∧ adj j 81 = 0 ∧ adj j 135 = 0 := by
  decide +kernel

set_option maxRecDepth 32768 in
private lemma lastRow :
    adj 174 49 = 3278 ∧ adj 174 81 = 2706 ∧ adj 174 135 = 8272 := by
  decide +kernel

noncomputable def marks (a b c : ℝ) (i : ℕ) : ℝ :=
  (if i = 49 then a else 0) + (if i = 81 then b else 0) + (if i = 135 then c else 0)

lemma profile (a b c : ℝ) (eq : 149*a + 123*b + 376*c = 0) :
    ∃ d : ℕ → ℝ, (∀ i ∈ I, sc d (r i) = marks a b c i) ∧
      ∀ x ∈ range 48, d x = 0 := by
  have dot (j : ℕ) : (∑ i ∈ I, (adj j i : ℝ) * marks a b c i) =
      (adj j 49 : ℝ) * a + (adj j 81 : ℝ) * b + (adj j 135 : ℝ) * c := by
    simp [marks,mul_add,mul_ite,sum_add_distrib,I]
  have z (j : ℕ) (hj : j ∈ range 48 ∪ Ico 171 174) :
      (∑ i ∈ I, (adj j i : ℝ) * marks a b c i) = 0 := by
    obtain ⟨u,v,w⟩ := blank j hj
    rw [dot,u,v,w]
    simp
  have ann (j : ℕ) (hj : j ∈ I) (out : j ∉ D) :
      (∑ i ∈ I, (adj j i : ℝ) * marks a b c i) = 0 := by
    by_cases h : j = 174
    · subst j
      obtain ⟨u,v,w⟩ := lastRow
      rw [dot,u,v,w]
      norm_num
      linear_combination 22 * eq
    · apply z
      have lo : ¬ j < 171 := fun h => out (mem_range.mpr h)
      have hi : j < 175 := mem_range.mp hj
      exact mem_union.mpr (Or.inr (mem_Ico.mpr (by omega)))
  obtain ⟨d,hd⟩ := realize (marks a b c) ann
  refine ⟨d,hd,?_⟩
  intro x hx
  have xd : x ∈ D := range_mono (by decide : 48 ≤ 171) hx
  have xi : x ∈ I := range_mono (by decide : 48 ≤ 175) hx
  have h := expand_sum adj ptsOK mat d x xi
  have e (i : ℕ) (hi : i ∈ I) :
      (adj x i : ℝ) * sc d (r i) = (adj x i : ℝ) * marks a b c i := by rw [hd i hi]
  rw [ite_eq_left xd,sum_congr rfl e,z x (mem_union.mpr (Or.inl hx))] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num [denominator])

lemma linear (d e : ℕ → ℝ) (a b : ℝ) (U : Finset ℕ) :
    sc (fun x => a * d x + b * e x) U = a * sc d U + b * sc e U := by
  unfold sc
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split <;> ring

lemma direction (C : Finset ℕ) :
    ∃ f : ℕ → ℝ, (∀ x ∈ range 48, f x = 0) ∧ sc f C = 0 ∧
      (∀ i ∈ I, sc f (r i) ≠ 0 → i ∈ ({49,81,135} : Finset ℕ)) ∧
      ∃ i ∈ I, sc f (r i) ≠ 0 := by
  obtain ⟨d,hd,zd⟩ := profile 123 (-149) 0 (by norm_num)
  obtain ⟨e,he,ze⟩ := profile 0 376 (-123) (by norm_num)
  let a := if sc d C = 0 then (1 : ℝ) else -sc e C
  let b := sc d C
  let f := fun x => a * d x + b * e x
  have read (U : Finset ℕ) : sc f U = a * sc d U + b * sc e U := linear d e a b U
  refine ⟨f,?_,?_,?_,?_⟩
  · intro x hx
    simp [f,zd x hx,ze x hx]
  · rw [read]
    by_cases h : sc d C = 0
    · simp [a,b,h]
    · simp only [a,b,ite_eq_right h]
      ring
  · intro i hi nz
    by_contra out
    simp only [mem_insert,mem_singleton,not_or] at out
    apply nz
    rw [read,hd i hi,he i hi]
    simp [marks,out.1,out.2.1,out.2.2]
  · by_cases h : sc d C = 0
    · have hi : 49 ∈ I := by decide
      refine ⟨49,hi,?_⟩
      rw [read,hd 49 hi,he 49 hi]
      norm_num [marks,a,b,h]
    · have hi : 135 ∈ I := by decide
      refine ⟨135,hi,?_⟩
      rw [read,hd 135 hi,he 135 hi]
      norm_num [marks,b,h]

set_option maxRecDepth 32768 in
private lemma triangle : 49 ∈ I ∧ 81 ∈ nbr 49 ∧ 135 ∈ nbr 49 ∩ nbr 81 := by
  decide +kernel

lemma center : ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧
    ∀ i ∈ ({49,81,135} : Finset ℕ), sc m (r i) = 0 := by
  obtain ⟨hi,hj,hk⟩ := triangle
  obtain ⟨m,pos,a,b,c⟩ := midpoint 49 81 135 hi hj hk
  refine ⟨m,pos,?_⟩
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · exact a
  · exact b
  · exact c

/- Scale the positive bisector before adding and subtracting the
   direction. This preserves strict positivity, even for tiny entries. -/
lemma scale {T : Finset ℕ} (d m : ℕ → ℝ) (pos : ∀ x ∈ T, 0 < m x) :
    ∃ k : ℝ, ∀ x ∈ T, |d x| < k * m x := by
  refine ⟨1 + ∑ x ∈ T, |d x| / m x, ?_⟩
  intro x hx
  apply (div_lt_iff₀ (pos x hx)).mp
  have hle : |d x| / m x ≤ ∑ y ∈ T, |d y| / m y :=
    single_le_sum (f := fun y => |d y| / m y)
      (fun y hy => div_nonneg (abs_nonneg _) (pos y hy).le) hx
  exact lt_of_le_of_lt hle (lt_add_of_pos_left _ one_pos)

end FreePlane

open FreePlane in
lemma lower (C : Finset ℕ) :
    ∃ w v : ℕ → ℝ, ((∀ x ∈ D, 0 < w x) ∧ (∀ x ∈ D, 0 < v x) ∧
      (∀ i ∈ I, sc w (r i)^2 = sc v (r i)^2) ∧ ¬ ∀ x ∈ D, w x = v x) ∧
      (∀ x ∈ range 48, w x = v x) ∧ sc w C ^ 2 = sc v C ^ 2 := by
  obtain ⟨d,front,cut,sub,i,hi,nz⟩ := direction C
  obtain ⟨m,pos,half⟩ := center
  obtain ⟨k,large⟩ := scale d m pos
  let w := fun x => k * m x + 1 * d x
  let v := fun x => k * m x + (-1) * d x
  have hw (U : Finset ℕ) : sc w U = k * sc m U + 1 * sc d U := linear m d k 1 U
  have hv (U : Finset ℕ) : sc v U = k * sc m U + (-1) * sc d U := linear m d k (-1) U
  refine ⟨w,v,⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro x hx
    dsimp [w]
    linarith only [(abs_lt.mp (large x hx)).1]
  · intro x hx
    dsimp [v]
    linarith only [(abs_lt.mp (large x hx)).2]
  · intro j hj
    rw [hw,hv]
    by_cases h : sc d (r j) = 0
    · simp [h]
    · rw [half j (sub j hj h)]
      ring
  · intro e
    have eq : sc w (r i) = sc v (r i) := by
      unfold sc
      exact sum_congr rfl fun x hx => by rw [e x hx]
    rw [hw,hv] at eq
    exact nz (by linarith only [eq])
  · intro x hx
    simp [w,v,front x hx]
  · rw [hw,hv,cut]
    simp

end XFour
