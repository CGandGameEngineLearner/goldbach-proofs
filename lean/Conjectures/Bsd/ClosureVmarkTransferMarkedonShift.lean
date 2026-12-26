import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureVmarkTransferMarkedonShift : (∀ {T : Conjectures.Bsd.SeedEcTower.Tower} {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [(Conjectures.Bsd.RadcomC06Faithful.R W P).Linear Conjectures.Bsd.SeedC03.KB] {E : Conjectures.Bsd.SeedEcTower.Curve} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E} {m : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)} {s t : Finset ℕ} {G : Conjectures.Bsd.SeedC03.HMat ℕ → Prop} {D : Conjectures.Bsd.SeedC03.HMat ℕ → Conjectures.Bsd.SeedC03.QRow ℕ → Prop} {B : Conjectures.Bsd.SeedC03.HMat ℕ}, s ⊆ t → (∀ A, (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A → (Conjectures.Bsd.SeedC04.WallDom.rat t).Valid (B + A)) → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q t G D m → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn (q.shift B) s G (fun A v => D (B + A) v) (fun H A u => m H (B + A) u)) := by
  intro T W _ P _ _ E q m s t G D B hst hB h
  have rowmono : ∀ {v : Conjectures.Bsd.SeedC03.QRow ℕ}, Conjectures.Bsd.RadcomMegaC04C06.PacketRow s v → Conjectures.Bsd.RadcomMegaC04C06.PacketRow t v := by
    intro v hv
    cases hv with
    | axis hi => exact .axis (hst hi)
    | pair hi hj hne hz => exact .pair (hst hi) (hst hj) hne hz
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro A H u a b e
    simpa only [Conjectures.Bsd.RadcomC06Faithful.PacketRF.shift, Conjectures.Bsd.SeedC04.WallRep.shift, add_assoc] using h.laws.on (hB A a) b e
  · intro A a
    exact h.laws.one (hB A a)
  · intro A H u v a b e f
    exact h.laws.add (hB A a) b e f
  · intro A H K u v a b c e f
    simpa [add_assoc] using h.laws.mul (hB A a) b c e f
  · intro A H u p a b e hp
    have step : (Conjectures.Bsd.SeedC04.WallDom.rat t).Step p :=
      ⟨⟨fun _ _ z => hst (hp.ray.1 z), hp.ray.2⟩, hp.scalar, hp.nonneg⟩
    simpa only [Conjectures.Bsd.RadcomC06Faithful.PacketRF.shift, Conjectures.Bsd.SeedC04.WallRep.shift, add_assoc] using h.laws.comm (hB A a) b e step
  · intro A H u v a b e g ne
    simpa only [Conjectures.Bsd.RadcomC06Faithful.PacketRF.shift, Conjectures.Bsd.SeedC04.WallRep.shift, add_assoc] using h.cover (hB A a) b e g ne
  · intro A a c
    exact h.linear (hB A a) c
  · intro A H f v a b e row dom Bx w g bb
    simpa only [Conjectures.Bsd.RadcomC06Faithful.PacketRF.shift, Conjectures.Bsd.SeedC04.WallRep.shift, add_assoc] using
      h.map_cut (hB A a) b e (rowmono row) dom Bx w g bb
