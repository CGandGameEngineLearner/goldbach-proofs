import Mathlib

/- Quadratic critical parameters, paper 19, §8.2.
   https://github.com/OurGoldbachProofs/anon-manuscript/blob/66d7489e5d813a3902999a437c9fa6b7950aa173/19-full-1d-morton-silverman-and-dynamical-lang/paper/main.tex#L1198-L1207
   F k = f_c^[k+1](0). Alternate proof of simplicity before divisor inversion. -/
namespace Ms19Critical
open Polynomial

noncomputable section

def F : ℕ → ℤ[X]
  | 0 => X
  | k+1 => F k ^ 2 + X

theorem size (k : ℕ) : (F k).Monic ∧ (F k).natDegree = 2^k := by
  induction k with
  | zero => simp [F]
  | succ k ih =>
    have lt : (X : ℤ[X]).natDegree < (F k ^ 2).natDegree := by
      rw [natDegree_X, natDegree_pow, ih.2]
      have : 0 < 2^k := by positivity
      omega
    rw [F]
    refine ⟨(ih.1.pow 2).add_of_left (degree_lt_degree lt), ?_⟩
    rw [natDegree_add_eq_left_of_natDegree_lt lt, natDegree_pow, ih.2, pow_succ, mul_comm]

private lemma half : ¬ IsIntegral ℤ (1/2 : ℂ) := by
  intro h
  have hh : IsIntegral ℤ ((1/2 : ℚ) : ℂ) := by push_cast; exact h
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_ratCast_iff.mp hh)
  have e : (z : ℚ) * 2 = 1 := by
    change (z : ℚ) = _ at hz
    rw [hz]
    norm_num
  have : z * 2 = 1 := by exact_mod_cast e
  omega

private lemma form (c : ℂ) (hc : IsIntegral ℤ c) (k : ℕ) :
    ∃ a u : ℂ, IsIntegral ℤ a ∧ IsIntegral ℤ u ∧
    aeval c (F k) = a^2+c ∧
    aeval c (derivative (F k)) = 1+2*a*(1+2*u) := by
  induction k with
  | zero => exact ⟨0,0,isIntegral_zero,isIntegral_zero,by simp [F],by simp [F]⟩
  | succ k ih =>
    obtain ⟨a,u,ha,hu,hx,hy⟩ := ih
    have two : IsIntegral ℤ (2 : ℂ) := by
      simpa [one_add_one_eq_two] using (isIntegral_one (R := ℤ) (B := ℂ)).add isIntegral_one
    refine ⟨a^2+c,a*(1+2*u),(ha.pow 2).add hc,ha.mul (isIntegral_one.add (two.mul hu)),?_,?_⟩
    · simp only [F, map_add, map_pow, aeval_X, hx]
    · have htwo : aeval c (2 : ℤ[X]) = (2 : ℂ) := by
        rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
      simp [F, derivative_pow, hx, hy, htwo]
      ring

theorem simple (k n : ℕ) (hn : 0 < n) (c : ℂ)
    (h : aeval c (F (k+n) + F k) = 0) :
    aeval c (derivative (F (k+n) + F k)) ≠ 0 := by
  have lt : (F k).natDegree < (F (k+n)).natDegree := by
    rw [(size k).2, (size (k+n)).2]
    exact pow_lt_pow_right₀ (by decide) (by omega)
  have hc : IsIntegral ℤ c := ⟨_, (size (k+n)).1.add_of_left (degree_lt_degree lt), h⟩
  obtain ⟨a,u,ha,hu,ax,ay⟩ := form c hc (k+n)
  obtain ⟨b,v,hb,hv,bx,by'⟩ := form c hc k
  intro d
  rw [map_add,ax,bx] at h
  rw [map_add,map_add,ay,by'] at d
  let w := a*u+b*v
  have hw : IsIntegral ℤ w := (ha.mul hu).add (hb.mul hv)
  have eq : 1/2 = a*b-c-(w+w)-(w^2+w^2) := by
    dsimp [w]
    linear_combination h / 2 + (1+2*(a*u+b*v)-a-b) * d / 4
  apply half
  rw [eq]
  exact (((ha.mul hb).sub hc).sub (hw.add hw)).sub ((hw.pow 2).add (hw.pow 2))

theorem value (k : ℕ) (c : ℂ) :
    aeval c (F k) = (fun z : ℂ => z^2+c)^[k+1] 0 := by
  induction k with
  | zero => simp [F]
  | succ k ih =>
    rw [F, map_add, map_pow, aeval_X, ih, Function.iterate_succ_apply' _ (k+1)]

theorem degree_sum (k n : ℕ) (hn : 0 < n) :
    (F (k+n) + F k).natDegree = 2^(k+n) := by
  have lt : (F k).natDegree < (F (k+n)).natDegree := by
    rw [(size k).2, (size (k+n)).2]
    exact pow_lt_pow_right₀ (by decide) (by omega)
  rw [natDegree_add_eq_left_of_natDegree_lt lt, (size (k+n)).2]

#print axioms value
#print axioms degree_sum
#print axioms simple
end
end Ms19Critical
