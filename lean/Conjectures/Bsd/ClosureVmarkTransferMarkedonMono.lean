import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureVmarkTransferMarkedonMono : (∀ {T : Conjectures.Bsd.SeedEcTower.Tower} {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [(Conjectures.Bsd.RadcomC06Faithful.R W P).Linear Conjectures.Bsd.SeedC03.KB] {E : Conjectures.Bsd.SeedEcTower.Curve} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E} {m : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)} {s : Finset ℕ} {G₁ G₂ : Conjectures.Bsd.SeedC03.HMat ℕ → Prop} {D₁ D₂ : Conjectures.Bsd.SeedC03.HMat ℕ → Conjectures.Bsd.SeedC03.QRow ℕ → Prop}, (∀ H, G₂ H → G₁ H) → (∀ A v, Conjectures.Bsd.RadcomMegaC04C06.PacketRow s v → D₂ A v → D₁ A v) → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q s G₁ D₁ m → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q s G₂ D₂ m) := by
  intro T W _ P _ _ E q m s G₁ G₂ D₁ D₂ hg hd h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro A H u a b e
    exact h.laws.on a (hg H b) e
  · intro A a
    exact h.laws.one a
  · intro A H u v a b e f
    exact h.laws.add a (hg H b) e f
  · intro A H K u v a b c e f
    exact h.laws.mul a (hg H b) (hg K c) e f
  · intro A H u p a b e hp
    exact h.laws.comm a (hg H b) e hp
  · intro A H u v a b e g ne
    exact h.cover a (hg H b) e g ne
  · intro A a c
    exact h.linear a c
  · intro A H f v a b e row dom Bx w g bb
    exact h.map_cut a (hg H b) e row (hd A v row dom) Bx w g bb
