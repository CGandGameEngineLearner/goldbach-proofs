import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC04.WallDom
  Conjectures.Bsd.RadcomC06Faithful Conjectures.Bsd.RadcomMegaC04C06

private lemma validLarge {u v : Finset ℕ} (le : u ⊆ v) {A : Conjectures.Bsd.SeedC03.HMat ℕ}
    (h : (rat u).Valid A) : (rat v).Valid A :=
  ⟨⟨fun _ _ e => le (h.1.1 e),fun _ _ e => le (h.1.2 e)⟩,h.2⟩

theorem Conjectures.Bsd.ClosureVmarkTransferMarkedHybrid : (∀ {T : Conjectures.Bsd.SeedEcTower.Tower} {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [(Conjectures.Bsd.RadcomC06Faithful.R W P).Linear Conjectures.Bsd.SeedC03.KB] {E : Conjectures.Bsd.SeedEcTower.Curve} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E} {m : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)} {l r : Finset ℕ}, Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarked q (l ∪ r) m → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q (l ∪ r) (Conjectures.Bsd.SeedC04.WallDom.rat l).Valid (fun A v => Conjectures.Bsd.RadcomMegaC04C06.PacketRow r v ∧ ∃ X Y, (Conjectures.Bsd.SeedC04.WallDom.rat l).Valid X ∧ (Conjectures.Bsd.SeedC04.WallDom.rat r).Valid Y ∧ A = X + Y) m) := by
  intro T W _ P _ _ E q m l r h
  have inc : l ⊆ l ∪ r := Finset.subset_union_left
  refine ⟨⟨?_,h.laws.one,?_,?_,?_⟩,?_,h.linear,?_⟩
  · intro A H u a b
    exact h.laws.on a (validLarge inc b)
  · intro A H u v a b
    exact h.laws.add a (validLarge inc b)
  · intro A H K u v a b c
    exact h.laws.mul a (validLarge inc b) (validLarge inc c)
  · intro A H u p a b
    exact h.laws.comm a (validLarge inc b)
  · intro A H u v a b
    exact h.cover a (validLarge inc b)
  · intro A H u v a b e row _
    exact h.map_cut a (validLarge inc b) e row trivial
