import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1
import Conjectures.Bsd.ClosureVmarkTransferDiagidInputs
import Conjectures.Bsd.ClosureVmarkTransferFullDiagidShift
import Conjectures.Bsd.ClosureVmarkSeedPromoExitR
import Conjectures.Bsd.ClosureVmarkTransferRoundsAssembly
import Conjectures.Bsd.ClosureVmarkTransferExitRemoveDiagid

open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC04.WallDom Conjectures.Bsd.RadcomC06Faithful Conjectures.Bsd.RadcomMegaC04C06

private lemma a24ValidLarge {u v : Finset ℕ} (le : u ⊆ v)
    {A : Conjectures.Bsd.SeedC03.HMat ℕ} (h : (rat u).Valid A) : (rat v).Valid A :=
  ⟨⟨fun _ _ e => le (h.1.1 e), fun _ _ e => le (h.1.2 e)⟩, h.2⟩

private lemma a24ValidSum {u : Finset ℕ} {A B : Conjectures.Bsd.SeedC03.HMat ℕ}
    (a : (rat u).Valid A) (b : (rat u).Valid B) : (rat u).Valid (A + B) := by
  have hit (i j : ℕ) (e : (A + B).mat i j ≠ 0) :
      A.mat i j ≠ 0 ∨ B.mat i j ≠ 0 := by
    by_contra! z
    change A.mat i j + B.mat i j ≠ 0 at e
    simp [z.1, z.2] at e
  exact ⟨⟨fun i j e => (hit i j e).elim (fun h => a.1.1 h) (fun h => b.1.1 h),
    fun i j e => (hit i j e).elim (fun h => a.1.2 h) (fun h => b.1.2 h)⟩,
    fun i j => add_mem (a.2 i j) (b.2 i j)⟩

theorem Conjectures.Bsd.ClosureVmarkTransferPromoGrade : ((∀ (T : Conjectures.Bsd.SeedEcTower.Tower) [T.Laws] [T.Levels] [T.Bridge] {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed] [Conjectures.Bsd.RadcomC06Faithful.Monster W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [(Conjectures.Bsd.RadcomC06Faithful.R W P).Linear Conjectures.Bsd.SeedC03.KB] [Conjectures.Bsd.RadcomMegaC04C06.Wide W.Neutral] [(Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W).Length] {E : Conjectures.Bsd.SeedEcTower.Curve} {K : ℝ} {D₀ : ℕ → ℕ} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E}, (∀ p : Nat.Primes, p ∈ P → Conjectures.Bsd.RadcomC06Faithful.CurveGood E p) → Conjectures.Bsd.SeedC04.Sep.CatSep D₀ (Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W) → (∀ s : Finset ℕ, let w := q.shift (-Conjectures.Bsd.SeedC03.HMat.diagId s); Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull w s 1 K ∧ w.toWallRep.Triangle s) → ∀ (c : Conjectures.Bsd.SeedC03.Color) (z l r : Finset ℕ), Disjoint z (l ∪ r) → Disjoint l r → z.card = l.card → l.card = r.card → 2 ≤ z.card → (∀ i ∈ z, Conjectures.Bsd.SeedC03.color i = c) → (∀ i ∈ l ∪ r, Conjectures.Bsd.SeedC03.color i = c) → ∃ (q' : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (m : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)), Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull q' (l ∪ r) 1 K ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' (l ∪ r) (Conjectures.Bsd.SeedC04.WallDom.rat l).Valid (fun A v => Conjectures.Bsd.RadcomMegaC04C06.PacketRow r v ∧ ∃ X Y, (Conjectures.Bsd.SeedC04.WallDom.rat l).Valid X ∧ (Conjectures.Bsd.SeedC04.WallDom.rat r).Valid Y ∧ A = X + Y) m) → (∀ (T : Conjectures.Bsd.SeedEcTower.Tower) [T.Laws] [T.Levels] [T.Bridge] {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed] [Conjectures.Bsd.RadcomC06Faithful.Monster W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [(Conjectures.Bsd.RadcomC06Faithful.R W P).Linear Conjectures.Bsd.SeedC03.KB] [Conjectures.Bsd.RadcomMegaC04C06.Wide W.Neutral] [(Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W).Length] {E : Conjectures.Bsd.SeedEcTower.Curve} {K : ℝ} {D₀ : ℕ → ℕ} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E}, (∀ p : Nat.Primes, p ∈ P → Conjectures.Bsd.RadcomC06Faithful.CurveGood E p) → ∀ (l r : Finset ℕ) (q' : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (m' : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)), Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull q' r 1 K → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l).Valid (fun _ _ => True) m' → ∃ (q'' : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (m'' : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)), Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull q'' r 1 K ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarked q'' r m'') → (∀ (T : Conjectures.Bsd.SeedEcTower.Tower) [T.Laws] [T.Levels] [T.Bridge] {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed] [Conjectures.Bsd.RadcomC06Faithful.Monster W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [(Conjectures.Bsd.RadcomC06Faithful.R W P).Linear Conjectures.Bsd.SeedC03.KB] [Conjectures.Bsd.RadcomMegaC04C06.Wide W.Neutral] [(Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W).Length] {E : Conjectures.Bsd.SeedEcTower.Curve} {K : ℝ} {D₀ : ℕ → ℕ} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E}, (∀ p : Nat.Primes, p ∈ P → Conjectures.Bsd.RadcomC06Faithful.CurveGood E p) → Conjectures.Bsd.SeedC04.Sep.CatSep D₀ (Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W) → (∀ s : Finset ℕ, let w := q.shift (-Conjectures.Bsd.SeedC03.HMat.diagId s); Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull w s 1 K ∧ w.toWallRep.Triangle s) → ∀ (c : Conjectures.Bsd.SeedC03.Color) (s : Finset ℕ), (∀ i ∈ s, Conjectures.Bsd.SeedC03.color i = c) → ∃ (q' : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (m : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)), Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull q' s 1 K ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarked q' s m)) := by
  intro hpo hgrade
  refine Conjectures.Bsd.ClosureVmarkTransferRoundsAssembly hpo ?_
  intro T _ _ _ W _ _ _ _ _ _ P _ _ _ _ E K D₀ q good l r s q' m hf hhyb hsr
  obtain ⟨q1, m1, hf1, hm1⟩ : ∃ (q1 : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (m1 : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)), Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull q1 r 1 K ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q1 r (Conjectures.Bsd.SeedC04.WallDom.rat l).Valid (fun _ _ => True) m1 :=
    ⟨q'.shift (Conjectures.Bsd.SeedC03.HMat.diagId ((l ∪ r) \ r)), fun H A u => m H (Conjectures.Bsd.SeedC03.HMat.diagId ((l ∪ r) \ r) + A) u,
      Conjectures.Bsd.ClosureVmarkTransferFullDiagidShift Finset.subset_union_right hf, by
        have hsub : (l ∪ r) \ r ⊆ l := by
          intro x hx
          rw [Finset.mem_sdiff, Finset.mem_union] at hx
          exact hx.1.elim id (fun hr => absurd hr hx.2)
        have hB : (rat l).Valid (Conjectures.Bsd.SeedC03.HMat.diagId ((l ∪ r) \ r)) :=
          a24ValidLarge hsub Conjectures.Bsd.ClosureVmarkTransferDiagidInputs.1
        have shift {A : Conjectures.Bsd.SeedC03.HMat ℕ} (ha : (rat r).Valid A) :
            (rat (l ∪ r)).Valid (Conjectures.Bsd.SeedC03.HMat.diagId ((l ∪ r) \ r) + A) :=
          a24ValidSum (a24ValidLarge Finset.sdiff_subset
            Conjectures.Bsd.ClosureVmarkTransferDiagidInputs.1)
            (a24ValidLarge Finset.subset_union_right ha)
        refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
        · intro A H u a b e
          simpa only [PacketRF.shift, WallRep.shift, add_assoc] using
            hhyb.laws.on (shift a) b e
        · intro A a
          exact hhyb.laws.one (shift a)
        · intro A H u v a b e f
          exact hhyb.laws.add (shift a) b e f
        · intro A H K u v a b c e f
          simpa only [add_assoc] using hhyb.laws.mul (shift a) b c e f
        · intro A H u p a b e hp
          have step : (rat (l ∪ r)).Step p :=
            ⟨⟨fun _ _ z => Finset.subset_union_right (hp.ray.1 z), hp.ray.2⟩,
              hp.scalar, hp.nonneg⟩
          simpa only [PacketRF.shift, WallRep.shift, add_assoc] using
            hhyb.laws.comm (shift a) b e step
        · intro A H u v a b e g ne
          simpa only [PacketRF.shift, WallRep.shift, add_assoc] using
            hhyb.cover (shift a) b e g ne
        · intro A a c
          exact hhyb.linear (shift a) c
        · intro A H f v a b e row _ D w g u
          have row' : Conjectures.Bsd.RadcomMegaC04C06.PacketRow (l ∪ r) v := by
            cases row with
            | axis hi => exact .axis (Finset.subset_union_right hi)
            | pair hi hj ne z =>
              exact .pair (Finset.subset_union_right hi)
                (Finset.subset_union_right hj) ne z
          simpa only [PacketRF.shift, add_assoc] using
            hhyb.map_cut (shift a) b e row' ⟨row, _, _, hB, a, rfl⟩ D w g u⟩
  obtain ⟨q2, m2, hf2, hm2⟩ :=
    hgrade (D₀ := D₀) (q := q) T good l r q1 m1 hf1 hm1
  exact Conjectures.Bsd.ClosureVmarkTransferExitRemoveDiagid hsr hf2 hm2
