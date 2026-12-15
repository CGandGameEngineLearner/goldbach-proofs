import Conjectures.OddPerfect.UpwardOrderUnconditional.QuinticPrefix
import Conjectures.OddPerfect.UpwardOrderUnconditional.QuinticChain

namespace UpwardOrder.Quintic
open Finset
noncomputable section

/-- The geometric sum with the unrounded layer multiplier. -/
def factorSum : ℕ → ℚ
  | 0 => 0
  | n+1 => 1 + (20/3)*factorSum n

theorem factorSum_spec (n : ℕ) :
    factorSum n = ∑ r ∈ range n, (20/3 : ℚ)^r := by
  induction n with
  | zero => simp [factorSum]
  | succ n ih =>
    rw [factorSum,ih,sum_range_succ',mul_sum]
    simp_rw [pow_succ',pow_zero]
    ring

/-- Later layers have smaller coefficients. The residual cost may be
negative. No positive-part relaxation is used during the sweep. -/
theorem signed_sweep (M : ℕ) (W I Z : ℕ → ℚ)
    (h : ∀ i < M, 3*W (i+1) ≤ 20*W i + Z i ∧ 3*I i ≤ 20*W i + Z i) :
    3*(∑ i ∈ range M, I i) ≤
      20*factorSum M*W 0 + ∑ i ∈ range M, factorSum (M-i)*Z i := by
  induction M generalizing W I Z with
  | zero => simp [factorSum]
  | succ n ih =>
    have ht := ih (fun i => W (i+1)) (fun i => I (i+1)) (fun i => Z (i+1))
      (fun i hi => h (i+1) (by omega))
    have hn : 0 ≤ factorSum n := by rw [factorSum_spec]; positivity
    obtain ⟨hw,hi⟩ := h 0 (by omega)
    have hx := mul_le_mul_of_nonneg_left hw hn
    rw [sum_range_succ',sum_range_succ' (fun i => factorSum (n+1-i)*Z i)]
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,zero_add,factorSum] at ht ⊢
    linarith

def Layer.discount (L : Layer) : ℕ :=
  L.ia + 2*(∑ z ∈ L.J, L.ext z) + L.H + 2*(∑ x ∈ L.A, L.extra x) +
    3*L.singles.card + 12*L.sa.card

namespace Chain
variable {M C T : ℕ} (P : Chain M C T)

def residual (i : ℕ) : ℚ :=
  28*(C : ℚ) + 2*((P.layer i).pairs.card : ℚ) - ((P.layer i).discount : ℚ)

theorem weighted_step {i : ℕ} (hi : i < M) :
    3*(P.W (i+1) : ℚ) ≤ 20*(P.W i : ℚ) + P.residual i ∧
    3*((P.layer i).incoming : ℚ) ≤ 20*(P.W i : ℚ) + P.residual i := by
  have he := Layer.enhanced_layer (P.valid i hi)
  have herr := P.errors i hi
  have hbd := P.boundary i hi
  have hst := P.step i hi
  have aux (t : ℕ) (ht : 3*t + (P.layer i).discount ≤
      20*P.W i + (28*C + 2*(P.layer i).pairs.card)) :
      3*(t : ℚ) ≤ 20*(P.W i : ℚ) + P.residual i := by
    rw [residual,← add_sub_assoc,le_sub_iff_add_le]
    exact_mod_cast ht
  constructor <;> apply aux <;> unfold Layer.discount <;> omega

theorem weighted_total :
    3*(T : ℚ) ≤ 3*(C : ℚ) + 20*factorSum M*C +
      ∑ i ∈ range M, factorSum (M-i)*P.residual i := by
  have hs := signed_sweep M (fun i => P.W i) (fun i => (P.layer i).incoming) P.residual
    (fun _ hi => P.weighted_step hi)
  have ht : (T : ℚ) ≤ C + ∑ i ∈ range M, ((P.layer i).incoming : ℚ) := by
    exact_mod_cast P.target
  have hg : 0 ≤ factorSum M := by rw [factorSum_spec]; positivity
  have h₀ : (P.W 0 : ℚ) ≤ C := by exact_mod_cast P.start
  linarith [mul_le_mul_of_nonneg_left h₀ hg]

end Chain
#print axioms factorSum_spec
#print axioms signed_sweep
#print axioms Chain.weighted_step
#print axioms Chain.weighted_total
end
end UpwardOrder.Quintic
