import Laurent161
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology Set
open scoped Classical
noncomputable section
variable {r : ℕ} {I J W : Type} [Fintype W]

theorem laurent_const (c : ℂ) : (fun _ : SatTorus r => c) ∈ laurent r := by
  simpa only [Pi.smul_def,Pi.one_def,smul_eq_mul,mul_one] using (laurent r).smul_mem c laurent_one

theorem laurent_linear (f : Dual ℂ (SpaceVec r)) {v : SatTorus r → SpaceVec r}
    (h : ∀ i, (fun x => v x i) ∈ laurent r) :
    (fun x => f (v x)) ∈ laurent r := by
  let e := Pi.basisFun ℂ (Fin r)
  have he : (fun x => f (v x)) = ∑ i, f (e i) • (fun x => v x i) := by
    funext x
    have hu := congrArg f (e.sum_repr (v x))
    simp only [map_sum,map_smul,smul_eq_mul,e,Pi.basisFun_repr] at hu
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm,e] using hu.symm
  rw [he]
  exact (laurent r).sum_mem fun i _ => (laurent r).smul_mem _ (h i)

variable [Group W]
namespace WeylAction
variable (P : WeylAction r W)

def MonomialAction : Prop := ∀ w i, ∃ (c : ℂ) (a : Lattice r),
  (fun x => coords (P.act w x) i) = c • powerFn a

theorem test_laurent (h : P.MonomialAction) (y : SatTorus r) (f : Dual ℂ (SpaceVec r)) :
    P.test y f ∈ laurent r := by
  have hs (w : W) : (fun x => f (coords (P.act w x) - coords y)) ∈ laurent r := by
    apply laurent_linear
    intro i
    obtain ⟨c,a,e⟩ := h w i
    exact (laurent r).sub_mem (show (fun x => coords (P.act w x) i) ∈ laurent r by
      rw [e];exact (laurent r).smul_mem c (power_mem a)) (laurent_const (coords y i))
  have ht (t : Finset W) : (∏ w ∈ t, (fun x => f (coords (P.act w x) - coords y))) ∈ laurent r := by
    induction t using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; exact laurent_one
    | @insert w t hw ih => rw [Finset.prod_insert hw]; exact laurent_mul (hs w) ih
  unfold test
  simpa only [Finset.prod_fn] using ht Finset.univ

#print axioms test_laurent
