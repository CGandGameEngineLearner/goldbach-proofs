import New.Derivatives.Vacuum.MarkedSectionGerms

/-! # The centered marked Hessian from the two trace-one Rosati comparisons

The CM endomorphisms ω and ω̄ have sum one and product two. On the graph
(x,y) = (ω̄z,−z), the two arguments in the first Rosati comparison are z and
zero. Adding the comparison for ω̄ on the conjugate graph avoids any division
by two or by a difference of embeddings.
-/

noncomputable section
namespace New.MarkedFrame

open MvPowerSeries Finset NumberField

variable {X R : Type} [CommRing R] [Fintype X]

private def graphArgs (b : X → R) (v : Fin 2 × X) : MvPowerSeries X R :=
  (if v.1 = 0 then b v.2 else -1) • MvPowerSeries.X v.2

private theorem hasSubst_graph (b : X → R) : HasSubst (graphArgs b) :=
  hasSubst_of_constantCoeff_zero (by simp [graphArgs])

/-- Restriction of a bivariate series to the graph (bz,−z). -/
private def graph (b : X → R) : MvPowerSeries (Fin 2 × X) R →ₐ[R] MvPowerSeries X R :=
  substAlgHom (hasSubst_graph b)

private theorem graph_pull (a c b : X → R) (H : MvPowerSeries X R) :
    graph b (pull ![a,c] H) = rescale (a * b - c) H := by
  rw [graph, pull, substAlgHom_apply, substAlgHom_apply]
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (by simp)) (hasSubst_graph b), rescale_eq_subst]
  congr 1
  funext x
  rw [← coe_substAlgHom (hasSubst_graph b), map_sum, Fin.sum_univ_two]
  simp [substAlgHom_apply, subst_X (hasSubst_graph b), graphArgs, Pi.mul_apply,
    smul_smul, sub_eq_add_neg, add_smul]

variable {p : ℕ} [Fact p.Prime]

/-- Integral diagonal graphs carry smooth differential rings to smooth differential rings. -/
private def SmoothChart.graph (A : SmoothChart p (Fin 2 × X)) (b : X → ℂ_[p]) (hb : ∀ i, ‖b i‖ ≤ 1) :
    SmoothChart p X where
  ring := A.ring.map (MarkedFrame.graph b).toRingHom
  const_mem c hc := ⟨C c, A.const_mem _ hc, by simp [MarkedFrame.graph, substAlgHom_apply]⟩
  eval_integral := by
    rintro _ ⟨G,hG,rfl⟩
    have h0 := constantCoeff_subst (hasSubst_graph b) G
    have heq : constantCoeff ((MarkedFrame.graph b) G) = constantCoeff G := by
      rw [MarkedFrame.graph, substAlgHom_apply, h0, finsum_eq_single _ 0 fun d hd ↦ ?_]
      · simp
      obtain ⟨i,hi⟩ := Finsupp.ne_iff.mp hd
      have hz (v : Fin 2 × X) : constantCoeff (graphArgs b v) = 0 := by
        by_cases h : v.1 = 0 <;> simp [graphArgs, h]
      simp [Finsupp.prod_fintype, hz]
      exact Or.inr (prod_eq_zero (mem_univ i) (zero_pow hi))
    exact heq ▸ A.eval_integral G hG
  deriv_mem := by
    classical
    rintro _ ⟨G,hG,rfl⟩ i
    refine ⟨C (b i) * pderiv (0,i) G - pderiv (1,i) G,
      A.ring.sub_mem (A.ring.mul_mem (A.const_mem _ (hb i)) (A.deriv_mem _ hG _)) (A.deriv_mem _ hG _), ?_⟩
    change (MarkedFrame.graph b) _ = pderiv i ((MarkedFrame.graph b) G)
    conv_rhs => rw [MarkedFrame.graph, substAlgHom_apply]
    rw [map_sub, map_mul, pderiv_subst (hasSubst_graph b), Fintype.sum_prod_type, Fin.sum_univ_two]
    simp [MarkedFrame.graph, graphArgs, pderiv_X, Pi.single_apply, smul_eq_C_mul,
      substAlgHom_apply, mul_comm, eq_comm, sub_eq_add_neg]

private theorem rosati_graph_mem (A : SmoothChart p (Fin 2 × X))
    (f : (MvPowerSeries X ℂ_[p])ˣ) (a b : X → ℂ_[p]) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hab : a * b = 2) (hU : A.unitMem (poincare f a 1 / poincare f 1 b)) (i j : X) :
    a i • hessian f i j - b j • C (constantCoeff (hessian f i j)) ∈
      (SmoothChart.maximal p X).ring := by
  have h := A.hessian_mem hU (0,i) (1,j)
  refine ⟨A.graph b hb, _, h, ?_⟩
  change graph b (hessian _ _ _) = _
  rw [hessian_adjoint, map_sub, map_smul, map_smul, graph_pull, graph_pull, hab]
  simp [show (2 : X → ℂ_[p]) - 1 = 1 by ring, rescale_one]

/-- Two integral Rosati comparisons suffice for the entire centered Hessian
in all residue characteristics. No independent cubical unit is required. -/
theorem centeredHessian_mem_of_trace_one (A : SmoothChart p (Fin 2 × X))
    (f : (MvPowerSeries X ℂ_[p])ˣ) (a b : X → ℂ_[p])
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) (hs : a + b = 1) (hn : a * b = 2)
    (hU : A.unitMem (poincare f a 1 / poincare f 1 b))
    (hV : A.unitMem (poincare f b 1 / poincare f 1 a)) (i j : X) :
    hessian f i j - C (constantCoeff (hessian f i j)) ∈ (SmoothChart.maximal p X).ring := by
  have h := (SmoothChart.maximal p X).ring.add_mem (rosati_graph_mem A f a b hb hn hU i j)
    (rosati_graph_mem A f b a ha (mul_comm b a ▸ hn) hV i j)
  rw [sub_add_sub_comm, ← add_smul, ← add_smul, add_comm (b j), ← Pi.add_apply, ← Pi.add_apply, hs] at h
  simpa using h

end New.MarkedFrame
