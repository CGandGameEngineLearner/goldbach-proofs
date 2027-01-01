import TransferSample120
namespace ResearchSupport.Defs.Ramanujan.C3.Reduction
noncomputable section
open GroupModel Filter Topology
variable {F : Type} [Field F] {n : ℕ} (H : GroupModel F n)
variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

variable {G : QuasiSplitModel F n} {a : InnerCocycle G.group} (P : InnerPresentation a)
  {U : GroupModel F n} (j : U.geom ≤ P.model.geom)

theorem finite_nodes {c : Adeles F → U.adelic} (hc : PolynomialAxis U c)
    (b : ℕ ↪ F) :
    ∃ d : ℕ, ∀ t : Adeles F, ∀ v : Ramanujan.Place F,
      mix (c t v).val (fun i => (c (globalDiagonal k (b i)) v).val) (Finset.range (d+1))
        (fun i => weight k b (Finset.range (d+1)) t i v) := by
  obtain ⟨_,p,hp⟩ := hc
  let d := Finset.univ.sup (fun r => (p r).natDegree)
  refine ⟨d,?_⟩
  intro t v r
  have hd : (p r).natDegree < (Finset.range (d+1)).card := by
    rw [Finset.card_range]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := fun r => (p r).natDegree) (Finset.mem_univ _))
  simp_rw [hp,weight,eval_place]
  exact sample_eval (embedLocal v) (t v) b _ (p r) hd

theorem weighted_limit {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (S : Finset ℕ) (w : ℕ → R) (hw : ∑ i ∈ S, w i = 1)
    (z : ℕ → ℕ → R) (l : R) (h : ∀ i ∈ S, Tendsto (z i) atTop (𝓝 l)) :
    Tendsto (fun m => ∑ i ∈ S, w i * z i m) atTop (𝓝 l) := by
  have e : ∑ i ∈ S, w i * l = l := by rw [← Finset.sum_mul,hw,one_mul]
  conv_rhs => rw [← e]
  exact tendsto_finsetSum _ fun i hi => tendsto_const_nhds.mul (h i hi)
#print axioms finite_nodes
