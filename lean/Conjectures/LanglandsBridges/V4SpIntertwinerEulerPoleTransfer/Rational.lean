import Conjectures.LanglandsBridges.UnitAdjointEulerReconstruction
namespace IE
open UnitEuler
theorem rational {q r h b c : ℕ} {m : ℕ → ℕ}
    (L : Fin h → ℂ) (α : Fin b → ℂ) (β : Fin c → ℂ)
    (a t : ∀ d : ℕ, Fin (m d) → Fin r → ℂ)
    (hq : 1 < q) (ha : ∀ i, ‖α i‖ < q) (hb : ∀ i, ‖β i‖ < q) (he : ∀ i, ‖L i‖ = 1)
    (hu : ∀ d v i, ‖a d v i‖ = 1 ∧ ‖t d v i‖ = 1)
    (hp : ∃ D : ℕ, ∀ d > D, ∀ v, ∃ p : Equiv.Perm (Fin r), ∀ i, t d v i = a d v (p i))
    (h : ∀ n : ℕ, 0 < n →
      (∑ d ∈ Finset.Icc 1 n, if d ∣ n then
        (d : ℂ) * ∑ v : Fin (m d), ∑ i : Fin r, a d v i ^ (n/d) else 0) =
        (∑ i, α i ^ n) - (∑ i, β i ^ n) + ∑ i, ((q : ℂ) * L i) ^ n) :
    let z := (q : ℂ)⁻¹
    ∃ P Q : Polynomial ℂ, PowerSeries.constantCoeff (P : PowerSeries ℂ) = 1 ∧
      PowerSeries.constantCoeff (Q : PowerSeries ℂ) = 1 ∧
      P.eval z ≠ 0 ∧ Q.eval (z*z) ≠ 0 ∧ P.eval (z*z) ≠ 0 ∧
      Q.rootMultiplicity z = (Finset.univ.filter fun j => L j = 1).card ∧
      euler t * Q = (P : PowerSeries ℂ) := by
  intro z
  classical
  obtain ⟨D,hD⟩ := hp
  let w := fun d => if d ≤ D then a d else t d
  let E := fun i => (q : ℂ) * L i
  let P := block β * cut w D
  let Q := block α * block E * cut t D
  have ht (d : ℕ) (hd : D < d) : t d = w d := by simp [w,not_le.mpr hd]
  have hr : euler t * (Q : PowerSeries ℂ) = (P : PowerSeries ℂ) := by
    apply UnitEuler.rational t w D ht α β E
    intro n hn
    unfold E
    rw [← h n hn]
    apply Finset.sum_congr rfl
    intro d _
    split
    · congr 1
      apply Finset.sum_congr rfl
      intro v _
      by_cases hh : d ≤ D
      · simp [w,hh,trim,fun i => (hu d v i).1]
      · obtain ⟨p,hp⟩ := hD d (lt_of_not_ge hh) v
        simp only [w, if_neg hh,trim,fun i => (hu d v i).1,ite_true,hp]
        exact Equiv.sum_comp p (fun i => a d v i ^ (n/d))
    · rfl
  have hq' : q < q*q := by nlinarith
  have hq'' : 1 < q*q := by omega
  have hzz : z*z = ((↑(q*q) : ℂ))⁻¹ := by simp [z,mul_inv]
  have H : ∀ i, ‖E i‖ < ↑(q*q) := by
    intro i
    unfold E
    rw [norm_mul,Complex.norm_natCast,he,mul_one]
    exact_mod_cast hq'
  have hP : P.eval z ≠ 0 := by
    unfold P
    rw [Polynomial.eval_mul]
    exact mul_ne_zero (eval_block q hq β hb) (eval_cut q hq _ _)
  have hQ : Q.eval (z*z) ≠ 0 := by
    unfold Q
    rw [hzz,Polynomial.eval_mul,Polynomial.eval_mul]
    exact mul_ne_zero (mul_ne_zero (eval_block _ hq'' α (fun i => (ha i).trans (by exact_mod_cast hq')))
      (eval_block _ hq'' E H)) (eval_cut _ hq'' _ _)
  have hP' : P.eval (z*z) ≠ 0 := by
    unfold P
    rw [hzz,Polynomial.eval_mul]
    exact mul_ne_zero (eval_block _ hq'' β (fun i => (hb i).trans (by exact_mod_cast hq'))) (eval_cut _ hq'' _ _)
  have hα := eval_block q hq α ha
  have ht' := eval_cut q hq t D
  have hh : Q ≠ 0 := by intro e; rw [e,Polynomial.eval_zero] at hQ; contradiction
  refine ⟨P,Q,?_,?_,hP,hQ,hP',?_,hr⟩
  · unfold P
    rw [Polynomial.coe_mul,map_mul,block_one,cut_one,one_mul]
  · unfold Q
    rw [Polynomial.coe_mul,Polynomial.coe_mul,map_mul,map_mul,block_one,block_one,cut_one,one_mul,one_mul]
  · unfold Q
    rw [Polynomial.rootMultiplicity_mul hh,Polynomial.rootMultiplicity_mul (left_ne_zero_of_mul hh),
      Polynomial.rootMultiplicity_eq_zero (show ¬ (block α).IsRoot z from hα),
      Polynomial.rootMultiplicity_eq_zero (show ¬ (cut t D).IsRoot z from ht'),zero_add,add_zero]
    simpa [trim,he,E] using poles q hq L
end IE