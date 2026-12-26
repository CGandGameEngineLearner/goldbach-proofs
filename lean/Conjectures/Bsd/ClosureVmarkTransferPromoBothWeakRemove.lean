import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1
import Conjectures.Bsd.ClosureVmarkTransferMarkedonShift
import Conjectures.Bsd.ClosureVmarkTransferFullDiagidShift
import Conjectures.Bsd.ClosureVmarkTransferDiagidInputs

open Conjectures.Bsd
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC04.WallDom
  Conjectures.Bsd.RadcomC06Faithful Conjectures.Bsd.RadcomMegaC04C06

private lemma validLarge {u v : Finset ℕ} (le : u ⊆ v) {A : Conjectures.Bsd.SeedC03.HMat ℕ}
    (h : (rat u).Valid A) : (rat v).Valid A :=
  ⟨⟨fun _ _ e => le (h.1.1 e),fun _ _ e => le (h.1.2 e)⟩,h.2⟩

private lemma validSum {u : Finset ℕ} {A B : Conjectures.Bsd.SeedC03.HMat ℕ}
    (a : (rat u).Valid A) (b : (rat u).Valid B) : (rat u).Valid (A+B) := by
  have hit (i j : ℕ) (e : (A+B).mat i j ≠ 0) : A.mat i j ≠ 0 ∨ B.mat i j ≠ 0 := by
    by_contra! z
    change A.mat i j+B.mat i j ≠ 0 at e
    simp [z.1,z.2] at e
  exact ⟨⟨fun i j e => (hit i j e).elim (fun h => a.1.1 h) (fun h => b.1.1 h),
    fun i j e => (hit i j e).elim (fun h => a.1.2 h) (fun h => b.1.2 h)⟩,
    fun i j => add_mem (a.2 i j) (b.2 i j)⟩

theorem Conjectures.Bsd.ClosureVmarkTransferPromoBothWeakRemove : ((∀ (T : Conjectures.Bsd.SeedEcTower.Tower) [T.Laws] [T.Levels] [T.Bridge] {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed] [Conjectures.Bsd.RadcomC06Faithful.Monster W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [(Conjectures.Bsd.RadcomC06Faithful.R W P).Linear Conjectures.Bsd.SeedC03.KB] [Conjectures.Bsd.RadcomMegaC04C06.Wide W.Neutral] [(Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W).Length] {E : Conjectures.Bsd.SeedEcTower.Curve} {K : ℝ} {D₀ : ℕ → ℕ} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E}, (∀ p : Nat.Primes, p ∈ P → Conjectures.Bsd.RadcomC06Faithful.CurveGood E p) → Conjectures.Bsd.SeedC04.Sep.CatSep D₀ (Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W) → (∀ s : Finset ℕ, let w := q.shift (-Conjectures.Bsd.SeedC03.HMat.diagId s); Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull w s 1 K ∧ w.toWallRep.Triangle s) → ∀ (c : Conjectures.Bsd.SeedC03.Color) (z l r : Finset ℕ), Disjoint z (l ∪ r) → Disjoint l r → z.card = l.card → l.card = r.card → 2 ≤ z.card → (∀ i ∈ z, Conjectures.Bsd.SeedC03.color i = c) → (∀ i ∈ l ∪ r, Conjectures.Bsd.SeedC03.color i = c) → ∃ (qr : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (mr : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)) (ql : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (ml : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)), Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull qr r 1 K ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn qr r (Conjectures.Bsd.SeedC04.WallDom.rat l).Valid (fun _ _ => True) mr ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull ql l 1 K ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn ql l (Conjectures.Bsd.SeedC04.WallDom.rat r).Valid (fun _ _ => True) ml) → ∀ (T : Conjectures.Bsd.SeedEcTower.Tower) [T.Laws] [T.Levels] [T.Bridge] {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed] [Conjectures.Bsd.RadcomC06Faithful.Monster W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [(Conjectures.Bsd.RadcomC06Faithful.R W P).Linear Conjectures.Bsd.SeedC03.KB] [Conjectures.Bsd.RadcomMegaC04C06.Wide W.Neutral] [(Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W).Length] {E : Conjectures.Bsd.SeedEcTower.Curve} {K : ℝ} {D₀ : ℕ → ℕ} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E}, (∀ p : Nat.Primes, p ∈ P → Conjectures.Bsd.RadcomC06Faithful.CurveGood E p) → Conjectures.Bsd.SeedC04.Sep.CatSep D₀ (Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W) → (∀ s : Finset ℕ, let w := q.shift (-Conjectures.Bsd.SeedC03.HMat.diagId s); Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull w s 1 K ∧ w.toWallRep.Triangle s) → ∀ (c : Conjectures.Bsd.SeedC03.Color) (z l r : Finset ℕ), Disjoint z (l ∪ r) → Disjoint l r → z.card = l.card → l.card = r.card → 2 ≤ z.card → (∀ i ∈ z, Conjectures.Bsd.SeedC03.color i = c) → (∀ i ∈ l ∪ r, Conjectures.Bsd.SeedC03.color i = c) → ∀ (s t : Finset ℕ), s ⊆ r → t ⊆ l → ∃ (qr : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (mr : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)) (ql : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (ml : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)), Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull qr s 1 K ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn qr s (Conjectures.Bsd.SeedC04.WallDom.rat l).Valid (fun _ _ => True) mr ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull ql t 1 K ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn ql t (Conjectures.Bsd.SeedC04.WallDom.rat r).Valid (fun _ _ => True) ml) := by
  intro h T _ _ _ W _ _ _ _ _ _ P _ _ _ _ E K D₀ q good sep serve c z l r dz dr ez er ge cz clr s t sr tl
  obtain ⟨a,m,b,n,ha,ma,hb,mb⟩ := h T (D₀ := D₀) (q := q) good sep serve c z l r dz dr ez er ge cz clr
  refine ⟨_,_,_,_,ClosureVmarkTransferFullDiagidShift sr ha,
    ClosureVmarkTransferMarkedonShift sr ?_ ma,ClosureVmarkTransferFullDiagidShift tl hb,
    ClosureVmarkTransferMarkedonShift tl ?_ mb⟩ <;> intro A v
  · exact validSum (validLarge Finset.sdiff_subset ClosureVmarkTransferDiagidInputs.1) (validLarge sr v)
  · exact validSum (validLarge Finset.sdiff_subset ClosureVmarkTransferDiagidInputs.1) (validLarge tl v)
