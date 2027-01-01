import Conjectures.EdgePublic.FerroFixedLengthConcentration.ClockKernelMass

noncomputable section
namespace FTOD.FixedClock
open Finset Equiv Matrix NormedSpace EndWindow.Last
open scoped Classical Matrix.Norms.L2Operator

variable {l D n : ℕ}

def aggregate (p : Fin n → W l) : W l :=
  (Clock.joined (fun i => (p i).1),univ.biUnion (fun i => (p i).2))

def massPath (s : ℝ) (p : Fin n → W l) := ∏ i, ker l s (p i)

def append (p : Fin n → W l) (w : W l) :=
  Fin.snocEquiv (fun _ : Fin (n+1) => W l) (w,p)

lemma aggregate_snoc (p : Fin n → W l) (w : W l) :
    aggregate (append p w) = combine (aggregate p) w := by
  apply Prod.ext
  · simp only [aggregate,combine,Clock.joined,append,List.finRange_succ_last,
      List.map_append,List.map_map,List.prod_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,Function.comp_def,Fin.snocEquiv_apply,
      Fin.snoc_last,Fin.snoc_castSucc]
  · ext e
    simp only [aggregate,combine,mem_biUnion,mem_univ,true_and,mem_union]
    rw [Fin.exists_fin_succ']
    simp only [append,Fin.snocEquiv_apply,Fin.snoc_last,Fin.snoc_castSucc]

lemma massPath_snoc (s : ℝ) (p : Fin n → W l) (w : W l) :
    massPath s (append p w) = massPath s p * ker l s w := by
  simp only [massPath,Fin.prod_univ_castSucc,append,Fin.snocEquiv_apply,
    Fin.snoc_castSucc,Fin.snoc_last]

theorem aggregate_law (F : W l → ℝ) (s : ℝ) (n : ℕ) :
    ∑ p : Fin n → W l, massPath s p * F (aggregate p) =
      ∑ u, ker l (n*s) u * F u := by
  induction n generalizing F with
  | zero =>
    have hz (p : Fin 0 → W l) : aggregate p = zeroW l := by
      refine Prod.ext (by simp [aggregate,Clock.joined,zeroW]) ?_
      ext e
      simp [aggregate,zeroW]
    simp only [hz,massPath,prod_of_isEmpty,one_mul,Nat.cast_zero,zero_mul]
    change _ = runKer tick univ 0 F (zeroW l)
    simp [runKer]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,ker_add]
    conv_lhs =>
      rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => W l)).sum_comp,Fintype.sum_prod_type]
    rw [sum_comm]
    rw [← ih (fun u => ∑ w, ker l s w * F (combine u w))]
    refine sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun w _ => ?_
    change massPath s (append p w) * F (aggregate (append p w)) = _
    rw [massPath_snoc,aggregate_snoc,mul_assoc]

end FTOD.FixedClock
