import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.Increments
import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.FiniteMoments
import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.BlockLaws
import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.GridControl
import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.Correction
import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.Limit
import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.MainTerm
import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.ShortWindows
import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.LocalOrders
import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.Average2

namespace BH01

/-- Stratified deletion at β gives one exceptional location, right on the boundary. -/
theorem boundary_result (rh : RiemannHypothesis) : ¬ (
open scoped Classical in
let d : (ℕ → Bool) → ℕ → ℕ := fun P n =>
  if n = 0 then 0 else
   ((Finset.univ : Finset (Fin (n-1) → Fin (n+1))).filter (fun f =>
     (∏ i : Fin (n-1), (i.val+2)^(f i).val) = n ∧
     ∀ i, (f i).val ≠ 0 → P (i.val+2))).card
let A : (ℕ → Bool) → ℝ → ℝ := fun P x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (d P n : ℝ)
let J : (ℕ → Bool) → ℂ → ℝ → ℂ := fun P s x => ((A P x - x : ℝ):ℂ)*(x:ℂ)^(-s-1)
let F : (ℕ → Bool) → ℂ → ℂ := fun P s =>
  s+s*(s-1)*(∫ x in Set.Ici (1:ℝ), J P s x)
let Z : ℂ → ℂ := fun s => if s = 1 then 1 else (s-1)*riemannZeta s
let regular := fun (P : ℕ → Bool) (θ C : ℝ) =>
  0 < θ ∧ 0 < C ∧ (∀ x : ℝ, 1 ≤ x → |A P x-x| ≤ C*x^θ) ∧
    ∀ s : ℂ, θ < s.re → MeasureTheory.IntegrableOn (J P s) (Set.Ici (1:ℝ)) ∧
      AnalyticAt ℂ (F P) s ∧ AnalyticAt ℂ Z s
let eqOrd := fun P (s : ℂ) => analyticOrderAt (F P) s = analyticOrderAt Z s
∀ (P : ℕ → Bool) (θ C : ℝ), θ < 1/4 → regular P θ C →
  {s : ℂ | θ < s.re ∧ ¬ eqOrd P s}.Finite →
  ∀ s : ℂ, s.re = 2*θ → eqOrd P s) := by
  intro h
  obtain ⟨B,_⟩ := exists_blocks 2
  have hm := mother_bound rh
  have hk := kernel B hm (decay B hm)
  have hf := av_choice hk (grid_choice (inc_budget B hk))
  obtain ⟨z,hz,hlo,hhi,hcount⟩ := limit_choose B hf
  obtain ⟨K,C,hC,hK,hks,he⟩ := fix_count z ⟨hlo,hhi⟩ hcount
  obtain ⟨hr,hexc⟩ := eta rh hz hK hks hC he
  let P := edited z K
  have hfin : {s : ℂ | θ < s.re ∧ ¬ Same P s}.Finite := by
    unfold P
    rw [hexc]
    exact Set.finite_singleton _
  have hbad : (β:ℂ) ∈ {s : ℂ | θ < s.re ∧ ¬ Same P s} := by
    unfold P
    rw [hexc]
    exact Set.mem_singleton _
  have hreg : Same P (β:ℂ) :=
    h P θ C (by norm_num [θ]) hr hfin (β:ℂ) (by norm_num [β, θ])
  exact hbad.2 hreg

end BH01
