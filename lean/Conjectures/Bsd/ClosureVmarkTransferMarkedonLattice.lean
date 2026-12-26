import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureVmarkTransferMarkedonLattice : (∀ {T : Conjectures.Bsd.SeedEcTower.Tower} {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [(Conjectures.Bsd.RadcomC06Faithful.R W P).Linear Conjectures.Bsd.SeedC03.KB] {E : Conjectures.Bsd.SeedEcTower.Curve} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E} {m : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)} {s : Finset ℕ} {G₁ G₂ : Conjectures.Bsd.SeedC03.HMat ℕ → Prop} {D₁ D₂ : Conjectures.Bsd.SeedC03.HMat ℕ → Conjectures.Bsd.SeedC03.QRow ℕ → Prop}, Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q s G₁ D₁ m → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q s G₂ D₂ m → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q s (fun H => G₁ H ∧ G₂ H) (fun A v => D₁ A v ∨ D₂ A v) m) := by
  intro T W _ P _ _ E q m s G₁ G₂ D₁ D₂ h₁ h₂
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro A H u a b e
    exact h₁.laws.on a b.1 e
  · intro A a
    exact h₁.laws.one a
  · intro A H u v a b e f
    exact h₁.laws.add a b.1 e f
  · intro A H K u v a b c e f
    exact h₁.laws.mul a b.1 c.1 e f
  · intro A H u p a b e hp
    exact h₁.laws.comm a b.1 e hp
  · intro A H u v a b e g ne
    exact h₁.cover a b.1 e g ne
  · intro A a c
    exact h₁.linear a c
  · intro A H f v a b e row dom Bx w g bb
    rcases dom with dom | dom
    · exact h₁.map_cut a b.1 e row dom Bx w g bb
    · exact h₂.map_cut a b.2 e row dom Bx w g bb
