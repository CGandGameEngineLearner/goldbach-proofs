import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open Conjectures.Bsd.SeedC03 Finset

private lemma freshBlock (c : Color) (A : Finset ℕ) (n : ℕ) :
    ∃ B : Finset ℕ, Disjoint B A ∧ B.card = n ∧ ∀ i ∈ B, color i = c := by
  let f (i : ℕ) := c.axis (A.sup id + 1 + i)
  have hinj : Function.Injective f := by
    intro i j e
    cases c <;> simp [f,Color.axis] at e <;> omega
  refine ⟨(range n).image f,disjoint_left.mpr ?_,by rw [card_image_of_injective _ hinj,card_range],?_⟩
  · intro x h h'
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    have le : f i ≤ A.sup id := le_sup (f := id) h'
    cases c <;> simp only [f,Color.axis] at le <;> omega
  · intro x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact color_axis _ _

theorem Conjectures.Bsd.ClosureVmarkTransferRoundsAssembly : ((∀ (T : Conjectures.Bsd.SeedEcTower.Tower) [T.Laws] [T.Levels] [T.Bridge] {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed] [Conjectures.Bsd.RadcomC06Faithful.Monster W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [(Conjectures.Bsd.RadcomC06Faithful.R W P).Linear Conjectures.Bsd.SeedC03.KB] [Conjectures.Bsd.RadcomMegaC04C06.Wide W.Neutral] [(Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W).Length] {E : Conjectures.Bsd.SeedEcTower.Curve} {K : ℝ} {D₀ : ℕ → ℕ} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E}, (∀ p : Nat.Primes, p ∈ P → Conjectures.Bsd.RadcomC06Faithful.CurveGood E p) → Conjectures.Bsd.SeedC04.Sep.CatSep D₀ (Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W) → (∀ s : Finset ℕ, let w := q.shift (-Conjectures.Bsd.SeedC03.HMat.diagId s); Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull w s 1 K ∧ w.toWallRep.Triangle s) → ∀ (c : Conjectures.Bsd.SeedC03.Color) (z l r : Finset ℕ), Disjoint z (l ∪ r) → Disjoint l r → z.card = l.card → l.card = r.card → 2 ≤ z.card → (∀ i ∈ z, Conjectures.Bsd.SeedC03.color i = c) → (∀ i ∈ l ∪ r, Conjectures.Bsd.SeedC03.color i = c) → ∃ (q' : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (m : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)), Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull q' (l ∪ r) 1 K ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' (l ∪ r) (Conjectures.Bsd.SeedC04.WallDom.rat l).Valid (fun A v => Conjectures.Bsd.RadcomMegaC04C06.PacketRow r v ∧ ∃ X Y, (Conjectures.Bsd.SeedC04.WallDom.rat l).Valid X ∧ (Conjectures.Bsd.SeedC04.WallDom.rat r).Valid Y ∧ A = X + Y) m) → (∀ (T : Conjectures.Bsd.SeedEcTower.Tower) [T.Laws] [T.Levels] [T.Bridge] {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed] [Conjectures.Bsd.RadcomC06Faithful.Monster W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [(Conjectures.Bsd.RadcomC06Faithful.R W P).Linear Conjectures.Bsd.SeedC03.KB] [Conjectures.Bsd.RadcomMegaC04C06.Wide W.Neutral] [(Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W).Length] {E : Conjectures.Bsd.SeedEcTower.Curve} {K : ℝ} {D₀ : ℕ → ℕ} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E}, (∀ p : Nat.Primes, p ∈ P → Conjectures.Bsd.RadcomC06Faithful.CurveGood E p) → ∀ (l r s : Finset ℕ) (q' : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (m : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)), Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull q' (l ∪ r) 1 K → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' (l ∪ r) (Conjectures.Bsd.SeedC04.WallDom.rat l).Valid (fun A v => Conjectures.Bsd.RadcomMegaC04C06.PacketRow r v ∧ ∃ X Y, (Conjectures.Bsd.SeedC04.WallDom.rat l).Valid X ∧ (Conjectures.Bsd.SeedC04.WallDom.rat r).Valid Y ∧ A = X + Y) m → s ⊆ r → ∃ (q'' : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (m' : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)), Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull q'' s 1 K ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarked q'' s m') → (∀ (T : Conjectures.Bsd.SeedEcTower.Tower) [T.Laws] [T.Levels] [T.Bridge] {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed] [Conjectures.Bsd.RadcomC06Faithful.Monster W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [(Conjectures.Bsd.RadcomC06Faithful.R W P).Linear Conjectures.Bsd.SeedC03.KB] [Conjectures.Bsd.RadcomMegaC04C06.Wide W.Neutral] [(Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W).Length] {E : Conjectures.Bsd.SeedEcTower.Curve} {K : ℝ} {D₀ : ℕ → ℕ} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E}, (∀ p : Nat.Primes, p ∈ P → Conjectures.Bsd.RadcomC06Faithful.CurveGood E p) → Conjectures.Bsd.SeedC04.Sep.CatSep D₀ (Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W) → (∀ s : Finset ℕ, let w := q.shift (-Conjectures.Bsd.SeedC03.HMat.diagId s); Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull w s 1 K ∧ w.toWallRep.Triangle s) → ∀ (c : Conjectures.Bsd.SeedC03.Color) (s : Finset ℕ), (∀ i ∈ s, Conjectures.Bsd.SeedC03.color i = c) → ∃ (q' : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (m : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)), Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull q' s 1 K ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarked q' s m)) := by
  intro first second T _ _ _ W _ _ _ _ _ _ P _ _ _ _ E K D q good sep full c s cs
  obtain ⟨a,_,ha,ca⟩ := freshBlock c s 2
  let r := s ∪ a
  have sr : s ⊆ r := subset_union_left
  obtain ⟨l,dl,hl,cl⟩ := freshBlock c r r.card
  obtain ⟨z,dz,hz,cz⟩ := freshBlock c (l ∪ r) l.card
  have size : 2 ≤ z.card := by
    rw [hz,hl,← ha]
    exact card_le_card subset_union_right
  have col : ∀ i ∈ l ∪ r, color i = c := by
    intro i hi
    rcases mem_union.mp hi with m|m
    · exact cl _ m
    exact (mem_union.mp m).elim (cs _) (ca _)
  obtain ⟨w,m,hw,mark⟩ := first T good sep full c z l r dz dl hz hl size cz col
  exact second T (D₀ := D) (q := q) good l r s w m hw mark sr
