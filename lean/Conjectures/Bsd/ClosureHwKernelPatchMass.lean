import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests

theorem Conjectures.Bsd.ClosureHwKernelPatchMass : (∀ S : Set Nat.Primes, Set.Finite {p : Nat.Primes | p ∉ S} → ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, Finset.sum (Conjectures.Bsd.SeedTests.Window.patch S d) Conjectures.Bsd.SeedTests.Window.weight ≤ C * Real.exp (d / 2)) := by
  classical
  open Conjectures.Bsd.SeedTests.Window Real Finset in
    intro S _
    refine ⟨2 * (log 4 + 4) * exp (3/2), by positivity, ?_⟩
    intro d
    let T := patch S d
    let X := exp (d + 1)
    let g : PPIdx → ℕ × Bool := fun q => (q.1.val, q.2)
    have bd (q : PPIdx) (hq : q ∈ T) : |d - shift q| ≤ 1 :=
      (show q.1 ∈ S ∧ |d - shift q| ≤ 1 from (Set.Finite.mem_toFinset _).mp hq).2
    have sub : T.image g ⊆ (⌊X⌋₊.primesLE ×ˢ (univ : Finset Bool)) := by
      intro t ht
      obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
      refine mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor ?_,q.1.property⟩,mem_univ _⟩
      change (q.1.val : ℝ) ≤ exp (d+1)
      have h : logp q.1 ≤ d + 1 := by linarith [(abs_le.mp (bd q hq)).1,logp_le_shift q]
      exact (Real.log_le_iff_le_exp (by exact_mod_cast q.1.property.pos)).mp h
    have inj : Function.Injective g := by
      rintro ⟨p,b⟩ ⟨r,c⟩ h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun z : ℕ × Bool => z.2) h)
    have tot : (∑ q ∈ T, logp q.1) ≤ 2 * ((log 4 + 4) * X) := by
      calc
        _ = ∑ t ∈ T.image g, log (t.1 : ℝ) := (sum_image inj.injOn).symm
        _ ≤ ∑ t ∈ ⌊X⌋₊.primesLE ×ˢ (univ : Finset Bool), log (t.1 : ℝ) := by
          refine sum_le_sum_of_subset_of_nonneg sub ?_
          intro t ht _
          have hp := (Nat.mem_primesLE.mp (mem_product.mp ht).1).2
          exact log_nonneg (by exact_mod_cast hp.one_le)
        _ = 2 * Chebyshev.theta X := by
          rw [sum_product,Chebyshev.theta_eq_sum_primesLE,mul_sum]
          simp
        _ ≤ _ := mul_le_mul_of_nonneg_left ((Chebyshev.theta_le_psi X).trans
          (Chebyshev.psi_le_const_mul_self (exp_pos _).le)) (by norm_num)
    calc
      _ ≤ ∑ q ∈ T, logp q.1 * exp ((1-d)/2) := by
        refine sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
          (exp_le_exp.mpr ?_) (logp_pos _).le
        linarith [(abs_le.mp (bd q hq)).2]
      _ = (∑ q ∈ T, logp q.1) * exp ((1-d)/2) := (sum_mul _ _ _).symm
      _ ≤ 2 * ((log 4 + 4) * X) * exp ((1-d)/2) :=
        mul_le_mul_of_nonneg_right tot (exp_pos _).le
      _ = _ := by
        dsimp [X]
        rw [mul_assoc (2 * (log 4 + 4)),← exp_add,← mul_assoc 2,
            mul_assoc (2 * (log 4 + 4)),← exp_add]
        ring_nf
