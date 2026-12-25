import Mathlib
import Conjectures.Bsd.ClosureLowerFinalInputsV1



theorem Conjectures.Bsd.LowerFinalEndpointIndepAt : (Conjectures.Bsd.LowerFinalInputsV1.EndpointCombineToIndependenceAt) := by
  constructor
  · intro a R C ha hR
    have hp : 0 < 8 * (a:ℝ) * R := by positivity
    obtain ⟨k,hk⟩ := exists_nat_gt (C/(8 * (a:ℝ) * R))
    filter_upwards [Filter.eventually_ge_atTop k] with N hn
    intro m hm
    have room : C < (N:ℝ)*(8 * (a:ℝ)*R) :=
      (div_lt_iff₀ hp).mp (hk.trans_le (Nat.cast_le.mpr hn))
    have bound : (∑ i, R * (m i : ℝ)) ≤ ∑ _ : Fin a, R*(2*(N:ℝ)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hm i) hR.le
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at bound
    linarith
  · intro back rectangle axis splitting descent fromEndpoint
    exact fromEndpoint.independent_from_endpoint ⟨rectangle,axis,splitting,descent⟩
