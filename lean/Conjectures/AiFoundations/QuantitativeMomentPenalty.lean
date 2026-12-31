import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

section
namespace RankMoment

theorem power_bound {n : ℕ} {t y e : ℝ} (ht : |t| ≤ 11 / 20) (he : 0 ≤ e)
    (v : ℕ → ℝ) (hz : v 0 = y)
    (hs : ∀ j < n, |v (j+1) - t * v j| ≤ 28 * e) :
    ∀ j ≤ n, |v j - t ^ j * y| ≤ 63 * e := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [hz, pow_zero, one_mul, sub_self, abs_zero]
    positivity
  | succ j ih =>
    intro hj
    have h := ih (Nat.le_of_succ_le hj)
    calc
      _ = |(v (j+1) - t * v j) + t * (v j - t ^ j * y)| := by
        rw [pow_succ]
        congr 1
        ring
      _ ≤ |v (j+1) - t * v j| + |t| * |v j - t ^ j * y| := by
        rw [← abs_mul]
        exact abs_add_le _ _
      _ ≤ 28 * e + (11 / 20) * (63 * e) :=
        by exact add_le_add (hs j hj) (mul_le_mul ht h (abs_nonneg _) (by norm_num))
      _ ≤ 63 * e := by linarith

theorem extracted_bound {t y e m w v u : ℝ}
    (he : 0 ≤ e) (ht : |t| ≤ 11 / 20) (hu : |u| ≤ 1)
    (hy : |y - m| ≤ 3 * e / 2)
    (hv : |v - u * y| ≤ 63 * e) (hw : |w - 4*t*v| ≤ 53 * e) :
    |w/4 - t*u*m| ≤ 50 * e := by
  have h₁ : |t * (v - u * y)| ≤ (11/20) * (63*e) := by
    rw [abs_mul]
    exact mul_le_mul ht hv (abs_nonneg _) (by norm_num)
  have h₂ : |t * u * (y-m)| ≤ (11/20) * (3*e/2) := by
    rw [abs_mul, abs_mul]
    have htu : |t| * |u| ≤ 11/20 := by
      simpa using mul_le_mul ht hu (abs_nonneg u) (by norm_num)
    exact mul_le_mul htu hy (abs_nonneg _) (by norm_num)
  rw [abs_le] at h₁ h₂ hw ⊢
  constructor <;> linarith

theorem support_penalty {ι : Type*} [Fintype ι] (p m v : ι → ℝ) {a d : ℝ}
    (ha : 25000 * (∑ i, |p i|) < a)
    (hm : ∀ i, |m i - v i| ≤ 6000 * d) :
    a * (1-d) + (79/20) * (∑ i, p i * m i) ≤
    a + (79/20) * (∑ i, p i * v i) - (a - 23700 * (∑ i, |p i|)) * d ∧
    0 < a - 23700 * (∑ i, |p i|) := by
  have hs : (∑ i, p i * m i) - (∑ i, p i * v i) ≤ (∑ i, |p i|) * (6000*d) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_sub]
    calc
      _ ≤ |p i * (m i - v i)| := le_abs_self _
      _ ≤ |p i| * (6000*d) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hm i) (abs_nonneg _)
  have hp : 0 ≤ ∑ i, |p i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  constructor <;> linarith

theorem transfer {α ι : Type*} [Fintype ι] (p : ι → ℝ)
    (defect : α → ℝ) (measure : α → ι → ℝ) (curve : ℝ → ι → ℝ)
    {a best : ℝ} (ha : 25000 * (∑ i, |p i|) < a)
    (control : ∀ x, 0 ≤ defect x ∧ ∃ t ∈ Set.Icc (9/20 : ℝ) (11/20),
      ∀ i, |measure x i - curve t i| ≤ 6000 * defect x)
    (maximal : ∀ t ∈ Set.Icc (9/20 : ℝ) (11/20),
      a + (79/20) * (∑ i, p i * curve t i) ≤ best)
    (hit : ∃ x, defect x = 0 ∧ a + (79/20) * (∑ i, p i * measure x i) = best) :
    IsGreatest (Set.range fun x => a * (1-defect x) + (79/20) * (∑ i, p i * measure x i)) best ∧
    ∀ x, a * (1-defect x) + (79/20) * (∑ i, p i * measure x i) = best → defect x = 0 := by
  have bound (x : α) :
      a * (1-defect x) + (79/20) * (∑ i, p i * measure x i) ≤
        best - (a - 23700 * (∑ i, |p i|)) * defect x ∧
      0 < a - 23700 * (∑ i, |p i|) := by
    obtain ⟨_,t,ht,h⟩ := control x
    obtain ⟨h₁,h₂⟩ := support_penalty p (measure x) (curve t) ha h
    exact ⟨h₁.trans (sub_le_sub (maximal t ht) (le_refl _)), h₂⟩
  constructor
  · constructor
    · obtain ⟨x,hx,h⟩ := hit
      exact ⟨x, by simpa [hx] using h⟩
    · rintro _ ⟨x,rfl⟩
      exact (bound x).1.trans (sub_le_self _ (mul_nonneg (bound x).2.le (control x).1))
  · intro x hx
    by_contra h
    have hp := mul_pos (bound x).2 ((control x).1.lt_of_ne (Ne.symm h))
    linarith [(bound x).1]

noncomputable def parameter : ℝ := (Real.sqrt 105 / 5 - 1) / 2

noncomputable def benefit (x : ℝ) : ℝ := 1 + (8*x/5-x^2) / (100000 * (1+2*x))

theorem quadratic :
    parameter ∈ Set.Icc (9/20 : ℝ) (11/20) ∧
    benefit parameter = 1 + (13 - Real.sqrt 105) / 1000000 ∧
    ∀ t ∈ Set.Icc (9/20 : ℝ) (11/20),
      benefit parameter - benefit t = (t - parameter)^2 / (100000 * (1+2*t)) := by
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 105 by norm_num)
  have hlo : (19 : ℝ)/2 < Real.sqrt 105 := by nlinarith [Real.sqrt_nonneg (105 : ℝ)]
  have hhi : Real.sqrt 105 < (21 : ℝ)/2 := by nlinarith [Real.sqrt_nonneg (105 : ℝ)]
  have hmem : parameter ∈ Set.Icc (9/20 : ℝ) (11/20) := by
    unfold parameter
    constructor <;> linarith
  have heq : 2*parameter^2 + 2*parameter = 8/5 := by
    unfold parameter
    linarith
  have hpos : 0 < 1 + 2*parameter := by linarith [hmem.1]
  have hval : benefit parameter = 1 + parameter^2 / 100000 := by
    unfold benefit
    rw [mul_comm (2 : ℝ) parameter] at hpos
    field_simp [hpos.ne']
    linarith [congrArg (fun x : ℝ => x * parameter) heq]
  refine ⟨hmem, ?_, ?_⟩
  · rw [hval]
    unfold parameter
    linarith
  · intro t ht
    rw [hval]
    unfold benefit
    have htpos : 0 < 1 + 2*t := by linarith [ht.1]
    rw [mul_comm (2 : ℝ) t] at htpos
    field_simp [htpos.ne']
    linarith [congrArg (fun x : ℝ => x * t) heq]

end RankMoment
end

theorem Conjectures.AiFoundations.QuantitativeMomentPenalty :
  (by
  classical
  exact let t0 := (Real.sqrt 105 / 5 - 1) / 2
    let U := fun t : ℝ => t/(1+2*t)
    let V := fun t : ℝ => t^2/(1+2*t)
    let M := 1 + (13 - Real.sqrt 105) / 1000000
    ∀ (X : Type) (d u v : X → ℝ),
    (∀ x, 0 ≤ d x ∧ ∃ t ∈ Set.Icc (9/20:ℝ) (11/20),
      |u x - U t| ≤ 6000*d x ∧ |v x - V t| ≤ 6000*d x) →
    (∃ x, d x = 0 ∧ u x = U t0 ∧ v x = V t0) →
    let F := fun x => 1 - d x + (8*u x/5-v x)/100000
    IsGreatest (Set.range F) M ∧ (∀ x, F x + 211/250*d x ≤ M) ∧
      ∀ x, F x = M ↔ d x = 0 ∧ u x = U t0 ∧ v x = V t0) := by
  intro t0 U V M X d u v control hit F
  obtain ⟨_,eq,gap⟩ := RankMoment.quadratic
  have eval (t : ℝ) : 1 + (8*U t/5-V t)/100000 = RankMoment.benefit t := by
    dsimp [U,V,RankMoment.benefit]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have top : 1 + (8*U t0/5-V t0)/100000 = M := (eval t0).trans eq
  have upper (x : X) (t : ℝ) (ht : t ∈ Set.Icc (9/20:ℝ) (11/20))
      (hu : |u x - U t| ≤ 6000*d x) (hv : |v x - V t| ≤ 6000*d x) :
      F x + 211/250*d x ≤ RankMoment.benefit t := by
    rw [← eval]
    dsimp [F]
    linarith [(abs_le.mp hu).2,(abs_le.mp hv).1]
  have penalty (x : X) : F x + 211/250*d x ≤ M := by
    obtain ⟨_,t,ht,hu,hv⟩ := control x
    apply (upper x t ht hu hv).trans
    have den : 0 < 100000*(1+2*t) := by linarith [ht.1]
    have nn := div_nonneg (sq_nonneg (t-RankMoment.parameter)) den.le
    exact le_trans (sub_nonneg.mp ((gap t ht).symm ▸ nn : 0 ≤ RankMoment.benefit RankMoment.parameter - RankMoment.benefit t)) eq.le
  have att (x : X) (h : d x = 0 ∧ u x = U t0 ∧ v x = V t0) : F x = M := by
    dsimp [F]
    rw [h.1,h.2.1,h.2.2,sub_zero]
    exact top
  refine ⟨⟨?_,?_⟩,penalty,fun x => ⟨?_,att x⟩⟩
  · obtain ⟨x,h⟩ := hit
    exact ⟨x,att x h⟩
  · rintro y ⟨x,rfl⟩
    have h := (control x).1
    linarith [penalty x]
  · intro h
    obtain ⟨hd,t,ht,hu,hv⟩ := control x
    have zero : d x = 0 := by linarith [penalty x]
    have hi := upper x t ht hu hv
    have den : 0 < 100000*(1+2*t) := by linarith [ht.1]
    have et : t = t0 := by
      by_contra ne
      have nz : t-RankMoment.parameter ≠ 0 := sub_ne_zero.mpr ne
      have pos := div_pos (sq_pos_of_ne_zero nz) den
      rw [← gap t ht] at pos
      change RankMoment.benefit RankMoment.parameter = M at eq
      linarith
    rw [zero,mul_zero,et] at hu hv
    exact ⟨zero,sub_eq_zero.mp (abs_nonpos_iff.mp hu),sub_eq_zero.mp (abs_nonpos_iff.mp hv)⟩
