import AxisLimit120
namespace ResearchSupport.Defs.Ramanujan.C3.Reduction
noncomputable section
open GroupModel Filter Topology
variable {F : Type} [Field F] {n : ℕ} (H : GroupModel F n)
variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

variable {G : QuasiSplitModel F n} {a : InnerCocycle G.group} (P : InnerPresentation a)
  {U : GroupModel F n} (j : U.geom ≤ P.model.geom)

theorem rational_node {c : Adeles F → U.adelic} (hc : PolynomialAxis U c) (t : F) :
    ∃ r : U.points F, U.diagonal k r = c (globalDiagonal k t) := by
  by_cases hn : Nonempty (Ramanujan.Place F)
  · obtain ⟨v⟩ := hn
    obtain ⟨_,p,hp⟩ := hc
    let z := c (globalDiagonal k t)
    have e (w : Ramanujan.Place F) (i j : Fin n) :
        embedLocal w ((p (true,i,j)).eval t) = (z w).val.val i j := by
      have eq := hp (globalDiagonal k t) w (true,i,j)
      exact (Polynomial.eval₂_at_apply (p := p (true,i,j)) (embedLocal w) t).symm.trans eq.symm
    obtain ⟨x,hx⟩ := InnerForms.lift_matrix (embedLocal v) (z v).val (fun i j => ⟨_,e v i j⟩)
    have hv : x ∈ U.points F := by
      let _ : Algebra F (LocalField v) := (embedLocal v).toAlgebra
      apply (modelBaseChange U (Algebra.ofId F (LocalField v)) x).mp
      change Matrix.GeneralLinearGroup.map (embedLocal v) x ∈ U.localPoints v
      rw [hx]
      exact (z v).property
    refine ⟨⟨x,hv⟩,?_⟩
    apply RestrictedProduct.ext
    intro w
    apply Subtype.ext
    apply Units.ext
    ext i j
    have ex : x.val i j = (p (true,i,j)).eval t := by
      apply (embedLocal v).injective
      exact (congrArg (fun a => a.val i j) hx).trans (e v i j).symm
    exact (congrArg (embedLocal w) ex).trans (e w i j)
  · exact ⟨1,RestrictedProduct.ext _ _ fun v => (hn ⟨v⟩).elim⟩
#print axioms rational_node
