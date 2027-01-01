import FactorLink
namespace ResearchSupport.Defs.Ramanujan.C3
open Module GroupModel
variable {F : Type} [Field F] {n : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n}
  {U V W : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {π : G.group.adelic →* End ℂ U}
  {σ : G.group.localPoints v →* End ℂ V} {τ : G.group.localPoints v →* End ℂ W}


theorem every_factor (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (transfer : TransportGoal) (hπ : SmoothIrreducible π)
    (hs : LocalFactor G π v σ) (ht : LocalFactor G π v τ)
    (h : TemperedUnitary σ) : TemperedAt G v τ := by
  classical
  obtain ⟨f,hf,ef⟩ := factor_link G.group.level v hπ hs.1.1 ht.1.1 hs.2 ht.2
  obtain ⟨hk,ho⟩ := GroupModel.level_compact_open k G.group v
  have hu := (transfer _ _ _ _ τ σ (ContinuousMulEquiv.refl _) (G.group.level v)
    hk ho ht.1 hs.1 f hf ef).mpr h
  exact hu.2
