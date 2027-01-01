import Eval
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Module
noncomputable section
variable {A : Type} [Group A] [TopologicalSpace A]
    (D : LeviDecomposition A)



variable [IsTopologicalGroup A]
    {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {π : A →* End ℂ V} {σ : D.L →* End ℂ W}
    {χ : D.L →* ℂˣ} {δ : D.P →* ℂˣ}


theorem whole_quotient (h : D.L = ⊤) (hc : ∀ l, (χ l : ℂ) = 1)
    (hq : QuotientOfTwistedInduction D π σ χ) :
    ∃ T : W →ₗ[ℂ] V, T ≠ 0 ∧ ∀ a : D.L, ∀ x, T (σ a x) = π a.val (T x) := by
  obtain ⟨hp,_,hs,δ,hd,q,hq,he⟩ := hq
  have := hp.1
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨f,rfl⟩ := hq v
  let E := wholeEval D σ χ δ
  have hinj : Function.Injective E := whole_eval_injective D h hd hc
  have ha : ∀ a x, x ∈ LinearMap.range E → σ a x ∈ LinearMap.range E := by
    rintro a _ ⟨g,rfl⟩
    exact ⟨_,whole_eval_action D h hd hc g a⟩
  have ht : LinearMap.range E = ⊤ := by
    rcases hs.1.1.2 _ ha with hb|ht
    · have hz : E f ∈ LinearMap.range E := ⟨f,rfl⟩
      rw [hb,Submodule.mem_bot] at hz
      exact (hv ((congrArg q (hinj (hz.trans (map_zero E).symm))).trans (map_zero q))).elim
    exact ht
  let b := LinearEquiv.ofBijective E ⟨hinj,LinearMap.range_eq_top.mp ht⟩
  let T := q.comp b.symm.toLinearMap
  have e (g) : T (E g) = q g := congrArg q (b.symm_apply_apply g)
  refine ⟨T,fun hz => hv ((e f).symm.trans (by rw [hz];rfl)),?_⟩
  intro a x
  obtain ⟨g,rfl⟩ := LinearMap.range_eq_top.mp ht x
  rw [e,← whole_eval_action D h hd hc g a,e,he]
