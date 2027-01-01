import ReflectionLift
namespace ResearchSupport.Defs.Ramanujan.C3.WeylLift
open Module
noncomputable section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def BruhatGeneration : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (n d : ℕ)
    (J B : Subgroup (GLPoints n k)), GeomReductive J → IsBorelOf B J →
    ∀ T : TorusChart d J, T.t.range ≤ B →
    J ≤ Subgroup.closure {g | g ∈ B ∨ g ∈ J ∧ ∃ a b, SimpleWeight T B a ∧ CorootOf T a b ∧
      ∀ t, g * T.t t * g⁻¹ = T.t (t * coEval b (wtEval a t)⁻¹)}

variable [TopologicalSpace K] {n r : ℕ} {A : Subgroup (MatGroup n K)}

theorem parabolic_full (rankOne : RankOne) (br : BruhatGeneration) (S : StandardLevi A r)
    (hs : ∀ a b, SimpleWeight S.torus S.G.borel.geom a → CorootOf S.torus a b →
      Positive S.torus S.L.geom a) : S.G.group.geom ≤ S.P.geom := by
  refine (br _ n r _ _ S.G.reductive S.G.definedBorel S.torus S.based).trans ?_
  rw [Subgroup.closure_le]
  rintro g (hg|⟨hg,a,b,ha,hb,e⟩)
  · exact S.standard hg
  · exact S.inParabolic (lift_reflection rankOne S.torus (S.inParabolic.trans S.inGroup)
      S.contained S.reductive a b (hs a b ha hb) hb g hg e)

theorem radical_trivial (S : StandardLevi A r) (h : S.G.group.geom ≤ S.P.geom) :
    S.U.geom = ⊥ := by
  obtain ⟨hc,hi,hn,hu,_⟩ := S.radical
  rw [le_antisymm S.inGroup h] at hn
  exact S.G.reductive.2.2 _ hc hi hn hu

theorem levi_full (S : StandardLevi A r) (h : S.G.group.geom ≤ S.P.geom) :
    S.G.group.geom ≤ S.L.geom := by
  intro x hx
  obtain ⟨l,hl,u,hu,e⟩ := S.factors x (h hx)
  rw [radical_trivial S h,Subgroup.mem_bot] at hu
  rwa [e,hu,mul_one]

theorem full_levi (rankOne : RankOne) (br : BruhatGeneration) : FullLeviGoal := by
  intro k _ _ n d A S
  exact ⟨TorusSpectrum.full_positive S,fun hs => levi_full S (parabolic_full rankOne br S hs)⟩
