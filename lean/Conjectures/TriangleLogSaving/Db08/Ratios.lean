import Conjectures.TriangleLogSaving.Db08.Defs

open Finset
namespace DBEnd

private def divs (N : ℕ) := (Icc 3 N).filter fun p => p.Prime ∧ p ∣ N
private noncomputable def ratio (p : ℕ) : ℝ := ((p:ℝ)-1)/((p:ℝ)-2)

private theorem rr (N p : ℕ) (h : p ∈ divs N) : 1 ≤ ratio p := by
  have hp : (3:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp h).1).1
  exact (one_le_div (by linarith : 0 < (p:ℝ)-2)).mpr (by linarith)

theorem sig (N : ℕ) : 1 ≤ sigma N :=
  prod_le_prod_one_aux N
where
  prod_le_prod_one_aux (N : ℕ) : 1 ≤ ∏ p ∈ divs N, ratio p :=
    one_le_prod₀ fun p hp => rr N p hp

private theorem extras (w N : ℕ) :
    (∏ p ∈ small w, if p ∈ divs N then ratio p else 1) ≤ sigma N := by
  rw [← prod_filter]
  let A := (small w).filter fun p => p ∈ divs N
  have ha : A ⊆ divs N := fun _ h => (mem_filter.mp h).2
  change (∏ p ∈ A, ratio p) ≤ ∏ p ∈ divs N, ratio p
  have h0 : 1 ≤ ∏ p ∈ A, ratio p := one_le_prod₀ fun p hp => rr N p (ha hp)
  have h1 : 1 ≤ ∏ p ∈ divs N \ A, ratio p :=
    one_le_prod₀ fun p hp => rr N p (mem_sdiff.mp hp).1
  conv_rhs => rw [← prod_sdiff ha]
  exact le_mul_of_one_le_left (zero_le_one.trans h0) h1

private theorem step (N p : ℕ) (hn : 0 < N) (he : Even N) (hp : p.Prime) :
    0 ≤ 1 - nu N p / (p:ℝ) ∧
    1 - nu N p / (p:ℝ) ≤ (1 - 1 / (p:ℝ))^2 *
      (if p = 2 then (2:ℝ) else 1) * (if p ∈ divs N then ratio p else 1) := by
  by_cases h2 : p = 2
  · subst p
    have h : 2 ∉ divs N := by simp [divs]
    norm_num [nu,even_iff_two_dvd.mp he,h]
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  have h : (3:ℝ) ≤ p := by exact_mod_cast h3
  have h' : 0 < (p:ℝ) := by linarith
  have e : 0 < (p:ℝ)-2 := by linarith
  rw [ite_eq_right h2,mul_one]
  by_cases hd : p ∣ N
  · have hz : p ∈ divs N := mem_filter.mpr
      ⟨mem_Icc.mpr ⟨h3,Nat.le_of_dvd hn hd⟩,hp,hd⟩
    simp only [nu,hd,ite_true,hz,ratio]
    constructor
    · rw [sub_nonneg,div_le_iff₀ h']; linarith
    · field_simp
      nlinarith
  · have hz : p ∉ divs N := fun hu => hd (mem_filter.mp hu).2.2
    simp only [nu,hd,ite_false,hz,mul_one]
    constructor
    · rw [sub_nonneg,div_le_iff₀ h']; linarith
    · field_simp
      nlinarith

theorem correction {N w : ℕ} (hn : 0 < N) (he : Even N) (hw : 2 ≤ w)
    (hm : (∏ p ∈ small w, (1 - 1 / (p:ℝ))) * Real.log w ≤ 1) :
    factor N w * (Real.log w)^2 ≤ 2*sigma N := by
  have h2 : 2 ∈ small w := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hw⟩,Nat.prime_two⟩
  have hr (p) (hp : p ∈ small w) := step N p hn he (mem_filter.mp hp).2
  have h : factor N w ≤ ∏ p ∈ small w, ((1 - 1 / (p:ℝ))^2 *
      (if p = 2 then (2:ℝ) else 1) * (if p ∈ divs N then ratio p else 1)) :=
    prod_le_prod₀ (fun p hp => (hr p hp).1) (fun p hp => (hr p hp).2)
  rw [prod_mul_distrib, prod_mul_distrib, prod_pow, prod_ite_eq', ite_eq_left h2] at h
  have hx : 0 ≤ ∏ p ∈ small w, (1 - 1 / (p:ℝ)) := prod_nonneg (by
    intro p hp
    have hp' : (1:ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.one_le
    exact sub_nonneg.mpr ((div_le_iff₀ (by linarith : (0:ℝ) < p)).mpr (by linarith)))
  have hy := pow_le_one₀ (n := 2) (mul_nonneg hx (Real.log_natCast_nonneg _)) hm
  have hz := zero_le_one.trans (sig N)
  apply (mul_le_mul_of_nonneg_right (h.trans
    (mul_le_mul_of_nonneg_left (extras w N) (by positivity))) (sq_nonneg _)).trans
  convert mul_le_mul_of_nonneg_right hy (show 0 ≤ 2*sigma N by positivity) using 1 <;> ring
end DBEnd
