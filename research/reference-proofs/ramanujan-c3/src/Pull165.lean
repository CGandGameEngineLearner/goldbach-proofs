import Translate165
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology Set
open scoped Classical
noncomputable section
variable {r : ℕ} {I J W : Type} [Fintype W]


variable [Group W]
namespace WeylAction
variable (P : WeylAction r W)

omit [Fintype W] in
theorem pull_power (hm : P.MonomialAction) (w : W) (i : Fin r) (n : ℤ) :
    (fun x => (coords (P.act w x) i) ^ n) ∈ laurent r := by
  obtain ⟨c,a,e⟩ := hm w i
  have he : (fun x => (coords (P.act w x) i) ^ n) = c^n • powerFn (n • a) := by
    funext x
    have h : coords (P.act w x) i = c * powerFn a x := congrFun e x
    rw [h,mul_zpow,Pi.smul_apply,smul_eq_mul]
    simp only [powerFn,monomial,← Finset.prod_zpow,← zpow_mul,Pi.smul_apply,smul_eq_mul]
    congr 1
    exact Finset.prod_congr rfl fun j _ => by rw [mul_comm]
  rw [he]
  exact (laurent r).smul_mem _ (power_mem _)

omit [Fintype W] in
theorem pull_laurent (hm : P.MonomialAction) (w : W) {f : SatTorus r → ℂ}
    (hf : f ∈ laurent r) : (fun x => f (P.act w x)) ∈ laurent r := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨a,rfl⟩ := hg
    have h (s : Finset (Fin r)) :
        (fun x => ∏ i ∈ s, coords (P.act w x) i ^ a i) ∈ laurent r := by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.prod_empty];exact laurent_one
      | @insert i s hi ih =>
        simp only [Finset.prod_insert hi]
        exact laurent_mul (P.pull_power hm w i (a i)) ih
    exact h Finset.univ
  | zero => exact (laurent r).zero_mem
  | add _ _ _ _ h k => exact (laurent r).add_mem h k
  | smul c _ _ h => exact (laurent r).smul_mem c h
#print axioms pull_laurent
