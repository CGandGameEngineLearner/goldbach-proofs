import TorusCentralizer
namespace ResearchSupport.Defs.Ramanujan.C3.TorusSpectrum
open Module
def NoncentralConjugacy : Prop := (by
  classical
  exact ∀ (K : Type) [Field K] [IsAlgClosed K] (n r : ℕ)
    (H : Subgroup (ResearchSupport.Defs.Ramanujan.C3.MatGroup n K)), ResearchSupport.Defs.Ramanujan.C3.GeomReductive H →
    ∀ (T : ResearchSupport.Defs.Ramanujan.C3.TorusChart r H) (x : H),
      (¬ ∀ t, x.val * T.t t = T.t t * x.val) →
      ((⨆ z : K, Module.End.eigenspace (Matrix.toLin' x.val.val) z) = ⊤ →
        ∃ (g : H) (t : ResearchSupport.Defs.Ramanujan.C3.SplitPoints r K), g * x * g⁻¹ = ⟨T.t t, T.inside ⟨t,rfl⟩⟩))

def ProperLeviMissingRoot : Prop := (by
  classical
  exact ∀ (K : Type) [Field K] [TopologicalSpace K] (n r : ℕ)
    (A : Subgroup (ResearchSupport.Defs.Ramanujan.C3.MatGroup n K)) (S : ResearchSupport.Defs.Ramanujan.C3.StandardLevi A r),
    (¬ S.G.group.geom ≤ S.L.geom) →
      ¬ (∀ t, S.torus.t t = 1) →
      ∃ a b, ResearchSupport.Defs.Ramanujan.C3.SimpleWeight S.torus S.G.borel.geom a ∧
        ResearchSupport.Defs.Ramanujan.C3.CorootOf S.torus a b ∧ ¬ ResearchSupport.Defs.Ramanujan.C3.Positive S.torus S.L.geom a)

theorem semisimple_iff : SemisimpleGoal ↔ NoncentralConjugacy := by
  constructor
  · intro h K _ _ n r H red T x _
    exact (h K n r H red T x).mp
  intro h K _ _ n r H red T x
  constructor
  · intro hx
    by_cases hc : ∀ t, x.val * T.t t = T.t t * x.val
    · exact central_conjugate T x hc
    exact h K n r H red T x hc hx
  · rintro ⟨g,t,e⟩
    exact diagonal_conjugate T x g t e

theorem full_iff : FullLeviGoal ↔ ProperLeviMissingRoot := by
  constructor
  · intro h K _ _ n r A S hp _
    have hn := mt (h K n r A S).mpr hp
    push Not at hn
    exact hn
  intro h K _ _ n r A S
  refine ⟨full_positive S,?_⟩
  intro hs
  by_contra hp
  obtain ⟨a,b,ha,hb,he⟩ := h K n r A S hp (fun e => hp (full_of_trivial_torus S e))
  exact he (hs a b ha hb)
