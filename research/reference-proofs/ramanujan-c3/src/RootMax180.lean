import Linear180
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Polynomial
noncomputable section
variable {K k : Type} [NormedField K] [Field k] [Finite k]
variable [IsUltrametricDist K]
local notation "ν" => NormedField.toAbsoluteValue K

theorem root_max (u : K) (hu : 0 < ‖u‖) (S : Multiset K)
    (h : ∀ z ∈ S, ‖u‖ ≤ ‖u-z‖) :
    let p := (S.map fun z => X - C z).prod
    ‖p.eval u‖ = gaussNorm ν ‖u‖ p := by
  dsimp only
  induction S using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero,Multiset.prod_zero,eval_one,norm_one]
    simpa using (gaussNorm_C ν ‖u‖ (1 : K)).symm
  | cons a s ih =>
    have hn : IsNonarchimedean ν := IsUltrametricDist.isNonarchimedean_norm
    rw [Multiset.map_cons,Multiset.prod_cons,eval_mul,norm_mul,gaussNorm_mul hn hu,
      linear_max u a (h a (by simp)),ih (fun z hz => h z (Multiset.mem_cons_of_mem hz))]

theorem circle_max [IsAlgClosed K] (j : AlgebraicClosure k →+* K)
    (p : K[X]) (t : K) (ht : 0 < ‖t‖) :
    ∃ u : K, ‖u‖ = ‖t‖ ∧ ‖p.eval u‖ = gaussNorm ν ‖t‖ p := by
  classical
  obtain ⟨u,hu,h⟩ := avoid j t p.roots.toFinset
  refine ⟨u,hu,?_⟩
  have hp : 0 < ‖u‖ := hu.symm ▸ ht
  have hn : IsNonarchimedean ν := IsUltrametricDist.isNonarchimedean_norm
  have hr := root_max u hp p.roots (fun z hz => hu.le.trans (h z (Multiset.mem_toFinset.mpr hz)))
  rw [← hu,(IsAlgClosed.splits p).eq_prod_roots,eval_mul,norm_mul,eval_C,
    gaussNorm_mul hn hp,gaussNorm_C,hr]
  rfl
#print axioms circle_max
