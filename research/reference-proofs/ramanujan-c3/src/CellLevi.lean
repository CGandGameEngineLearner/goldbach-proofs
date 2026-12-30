import SimpleCell
namespace ResearchSupport.Defs.Ramanujan.C3.RootPair
open Matrix
noncomputable section
variable {K : Type} [Field K]

variable {n r : ℕ} {J : Subgroup (GLPoints n K)} {T : TorusChart r J} {a : Weight r}

theorem root_mono {B M : Subgroup (GLPoints n K)} (h : B ≤ M)
    (hp : Positive T B a) : Positive T M a := by
  obtain ⟨u,h₁,h₂,h₃,h₄,h₅⟩ := hp
  exact ⟨u,h₁,h₂,h₃,fun z => h (h₄ z),h₅⟩

theorem coroot_of_positive [IsAlgClosed K] (pairs : RootPairs) (hr : GeomReductive J)
    (hp : Positive T J a) : ∃ b, CorootOf T a b := by
  obtain ⟨p⟩ := pairs K n r J hr T a hp
  obtain ⟨b,hb,_⟩ := paired_coroot p
  exact ⟨b,hb⟩

theorem negative_in_levi [IsAlgClosed K] (pairs : RootPairs) {L : Subgroup (GLPoints n K)}
    (hr : GeomReductive L) (h : L ≤ J) (ht : T.t.range ≤ L) (hp : Positive T L a) :
    Positive T L (-a) := by
  obtain ⟨p⟩ := pairs K n r L hr (WeylLift.restrictChart T h ht) a hp
  exact ⟨fun x => p.ρ (low x),p.neg⟩

theorem cell_levi (pairs : RootPairs) (cell : SimpleCell) : FullLeviGoal := by
  intro k _ _ m d A S
  refine ⟨TorusSpectrum.full_positive S,fun hs => WeylLift.levi_full S ?_⟩
  refine simple_generates cell S.G.reductive _ _ S.G.definedBorel S.based S.standard ?_ S.inGroup
  intro b hb
  obtain ⟨c,hc⟩ := coroot_of_positive pairs S.G.reductive (root_mono S.G.definedBorel.1 hb.1)
  exact root_mono S.inParabolic (negative_in_levi pairs S.reductive
    (S.inParabolic.trans S.inGroup) S.contained (hs b c hb hc))
