import Mathlib
import Conjectures.Bsd.ClosureUpperAssemblyCoreV1

theorem Conjectures.Bsd.UpperAsmCoreBoxofficeV1 : (Conjectures.Bsd.UpperAssemblyCoreV1.AsmCoreBoxOfficeProp) := by
  unfold Conjectures.Bsd.UpperAssemblyCoreV1.AsmCoreBoxOfficeProp
  refine And.intro ?_ ?_
  · intro I E _ _ L j overhead K qBlem hp hb ho hK hq
    have hS : ∑ i : I × Bool, qBlem i ≤
        overhead * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L := by
      unfold Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ => hq i)
    have hB : 0 ≤ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L := by
      unfold Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish
      exact Finset.sum_nonneg (fun i _ => hb i)
    have hKB : (1000 * overhead) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L ≤
        K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L :=
      mul_le_mul_of_nonneg_right hK hB
    have h1 : 1000 * ∑ i : I × Bool, qBlem i ≤
        K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L := by
      have h2 := mul_le_mul_of_nonneg_left hS (show (0 : ℝ) ≤ 1000 by norm_num)
      calc 1000 * ∑ i : I × Bool, qBlem i
          ≤ 1000 * (overhead * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L) := h2
        _ = (1000 * overhead) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L := by
          ring
        _ ≤ K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L := hKB
    have h3 := mul_le_mul_of_nonneg_left h1 hp
    calc 1000 * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.pulse L.d j * ∑ i : I × Bool, qBlem i)
        = Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.pulse L.d j *
            (1000 * ∑ i : I × Bool, qBlem i) := by ring
      _ ≤ _ := h3
  · intro I E _ _ L θ j blur hVal vVal K hE hK h
    refine le_trans h ?_
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have h4 := mul_le_mul_of_nonneg_right hK hE
    linarith
