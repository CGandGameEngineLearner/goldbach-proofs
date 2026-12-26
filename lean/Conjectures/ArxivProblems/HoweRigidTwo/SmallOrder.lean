import Conjectures.ArxivProblems.HoweRigidTwo.OddProjection

/-! Raising a low-energy obstruction to the full Eth power handles the
old quotient. Half the order of an even late character gives a forbidden
quadratic twist, with the same energy estimate. -/

open Finset
open scoped Classical BigOperators
namespace RigidTwo.NeighbourClass
open NeighbourPhysical NeighbourTrial OldProjection OldQuotient OldPowerImage OldPower

variable {d Q R E M : ℕ} [NeZero d] [NeZero Q] [NeZero R] {e : ℝ}

theorem character_order (B : Finset ℕ)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ) (r : ℕ → (ZMod R)ˣ)
    (K : Subgroup (ZMod Q)ˣ) (hE : 0 < E)
    (hm : ∀ j : ℕ, 0 < j → j ≤ M → j ∣ E)
    (hpure : pure B u v K ((E : ℝ)^2 * e))
    (hsize : (E : ℝ)^2 * e ≤ B.card) (hc : Symbols.Clean B (labels K E u v) r)
    (χ : AddChar (Additive (V d Q R)) ℂ)
    (hχ : (∑ i ∈ B, ‖1 - χ (Additive.ofMul (u i,v i,r i))‖ ^ 2) < e)
    (hker : ∃ x, dualProject K E x = 1 ∧ χ (Additive.ofMul x) ≠ 1) :
    M < orderOf (pull (rough d Q R) χ) := by
  by_contra! hsmall
  let ξ := pull (rough d Q R) χ
  have hpos := orderOf_pos ξ
  have hd : orderOf ξ ∣ E := hm _ hpos hsmall
  have hξ : pull (rough d Q R) (χ ^ E) = 1 :=
    (show pull (rough d Q R) (χ ^ E) = ξ^E from rfl).trans
      (orderOf_dvd_iff_pow_eq_one.mp hd)
  let w (i : ℕ) : V d Q R := (u i,v i,r i)
  have he := (power_error B w χ E).trans
    (mul_le_mul_of_nonneg_left hχ.le (sq_nonneg _))
  have hν (z : (ZMod Q)ˣ) (hz : z ∈ K) :
      χ (Additive.ofMul (labelIn d Q R z)) ^ E = 1 := by
    rw [← pow_apply]
    exact pure_lift B u v r K _ hpure _ hξ he (labelIn d Q R z) ⟨rfl,hz⟩
  obtain ⟨μ,hμ⟩ := separate K χ hν
  obtain ⟨j,hj⟩ := even_restriction K χ μ hμ hker hd
  change orderOf ξ = j + j at hj
  have hhalf : (ξ^j)^2 = 1 := by
    rw [← pow_mul,mul_two,← hj,pow_orderOf_eq_one]
  have hne : ξ^j ≠ 1 := by
    intro h
    have := Nat.le_of_dvd (show 0 < j by omega) (orderOf_dvd_iff_pow_eq_one.mpr h)
    omega
  have hjE : j ≤ E := by have := Nat.le_of_dvd hE hd; omega
  have he' := (power_error B w χ j).trans
    ((mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (show (j : ℝ) ≤ E by exact_mod_cast hjE) 2)
      (sum_nonneg (fun _ _ => sq_nonneg _))).trans
      ((mul_le_mul_of_nonneg_left hχ.le (sq_nonneg _)).trans hsize))
  apply not_le_of_gt (hc (μ^j) (ξ^j) hhalf hne)
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) he'
  rw [pow_apply,pow_apply,pow_apply,hμ (w i),mul_pow]
  rfl

end RigidTwo.NeighbourClass
