import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1
import Conjectures.Bsd.ClosureVmarkTransferPromoBothShardDomainRemove

private lemma a25ValidMono {u v : Finset ℕ} (le : u ⊆ v)
    {A : Conjectures.Bsd.SeedC03.HMat ℕ} (h : (Conjectures.Bsd.SeedC04.WallDom.rat u).Valid A) : (Conjectures.Bsd.SeedC04.WallDom.rat v).Valid A :=
  ⟨⟨fun _ _ e => le (h.1.1 e), fun _ _ e => le (h.1.2 e)⟩, h.2⟩

private lemma a25MarkedOnMono {T : Conjectures.Bsd.SeedEcTower.Tower} {W : Conjectures.Bsd.SeedC03.Coh}
    [Conjectures.Bsd.RadcomMegaC04C06.Coords W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P]
    [(Conjectures.Bsd.RadcomC06Faithful.R W P).Linear Conjectures.Bsd.SeedC03.KB] {E : Conjectures.Bsd.SeedEcTower.Curve}
    {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E} {m : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)} {s : Finset ℕ}
    {G₁ G₂ : Conjectures.Bsd.SeedC03.HMat ℕ → Prop} {D₁ D₂ : Conjectures.Bsd.SeedC03.HMat ℕ → Conjectures.Bsd.SeedC03.QRow ℕ → Prop}
    (hg : ∀ H, G₂ H → G₁ H)
    (hd : ∀ A v, Conjectures.Bsd.RadcomMegaC04C06.PacketRow s v → D₂ A v → D₁ A v)
    (h : Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q s G₁ D₁ m) :
    Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q s G₂ D₂ m := by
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

theorem Conjectures.Bsd.ClosureVmarkTransferPromoBothShardInflateRetainRemove : ((∀ (T : Conjectures.Bsd.SeedEcTower.Tower) [T.Laws] [T.Levels] [T.Bridge] {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed] [Conjectures.Bsd.RadcomC06Faithful.Monster W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [(Conjectures.Bsd.RadcomC06Faithful.R W P).Linear Conjectures.Bsd.SeedC03.KB] [Conjectures.Bsd.RadcomMegaC04C06.Wide W.Neutral] [(Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W).Length] {E : Conjectures.Bsd.SeedEcTower.Curve} {K : ℝ} {D₀ : ℕ → ℕ} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E}, (∀ p : Nat.Primes, p ∈ P → Conjectures.Bsd.RadcomC06Faithful.CurveGood E p) → Conjectures.Bsd.SeedC04.Sep.CatSep D₀ (Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W) → (∀ s : Finset ℕ, let w := q.shift (-Conjectures.Bsd.SeedC03.HMat.diagId s); Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull w s 1 K ∧ w.toWallRep.Triangle s) → ∀ (c : Conjectures.Bsd.SeedC03.Color) (z l r : Finset ℕ), Disjoint z (l ∪ r) → Disjoint l r → z.card = l.card → l.card = r.card → 2 ≤ z.card → (∀ i ∈ z, Conjectures.Bsd.SeedC03.color i = c) → (∀ i ∈ l ∪ r, Conjectures.Bsd.SeedC03.color i = c) → ∀ (l₂ r₂ : Finset ℕ), ∃ (qr : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (mr : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)) (ql : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (ml : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)), Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull qr r 1 K ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn qr r (Conjectures.Bsd.SeedC04.WallDom.rat l).Valid (fun _ _ => True) mr ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn qr r (Conjectures.Bsd.SeedC04.WallDom.rat l₂).Valid (fun _ _ => True) mr ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull ql l 1 K ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn ql l (Conjectures.Bsd.SeedC04.WallDom.rat r).Valid (fun _ _ => True) ml ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn ql l (Conjectures.Bsd.SeedC04.WallDom.rat r₂).Valid (fun _ _ => True) ml) → (∀ (T : Conjectures.Bsd.SeedEcTower.Tower) [T.Laws] [T.Levels] [T.Bridge] {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed] [Conjectures.Bsd.RadcomC06Faithful.Monster W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [(Conjectures.Bsd.RadcomC06Faithful.R W P).Linear Conjectures.Bsd.SeedC03.KB] [Conjectures.Bsd.RadcomMegaC04C06.Wide W.Neutral] [(Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W).Length] {E : Conjectures.Bsd.SeedEcTower.Curve} {K : ℝ} {D₀ : ℕ → ℕ} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E}, (∀ p : Nat.Primes, p ∈ P → Conjectures.Bsd.RadcomC06Faithful.CurveGood E p) → ∀ (l r : Finset ℕ) (q' : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (m' : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)), Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull q' r 1 K → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l).Valid (fun _ _ => True) m' → ∃ (q'' : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (m'' : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)), Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull q'' r 1 K ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q'' r (Conjectures.Bsd.SeedC04.WallDom.rat (l ∪ r)).Valid (fun _ _ => True) m'') → ∀ (T : Conjectures.Bsd.SeedEcTower.Tower) [T.Laws] [T.Levels] [T.Bridge] {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed] [Conjectures.Bsd.RadcomC06Faithful.Monster W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [(Conjectures.Bsd.RadcomC06Faithful.R W P).Linear Conjectures.Bsd.SeedC03.KB] [Conjectures.Bsd.RadcomMegaC04C06.Wide W.Neutral] [(Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W).Length] {E : Conjectures.Bsd.SeedEcTower.Curve} {K : ℝ} {D₀ : ℕ → ℕ} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E}, (∀ p : Nat.Primes, p ∈ P → Conjectures.Bsd.RadcomC06Faithful.CurveGood E p) → Conjectures.Bsd.SeedC04.Sep.CatSep D₀ (Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W) → (∀ s : Finset ℕ, let w := q.shift (-Conjectures.Bsd.SeedC03.HMat.diagId s); Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull w s 1 K ∧ w.toWallRep.Triangle s) → ∀ (c : Conjectures.Bsd.SeedC03.Color) (z l r : Finset ℕ), Disjoint z (l ∪ r) → Disjoint l r → z.card = l.card → l.card = r.card → 2 ≤ z.card → (∀ i ∈ z, Conjectures.Bsd.SeedC03.color i = c) → (∀ i ∈ l ∪ r, Conjectures.Bsd.SeedC03.color i = c) → ∀ (l₂ r₂ s t : Finset ℕ), s ⊆ r → t ⊆ l → ∃ (qr : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (mr : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)) (ql : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (ml : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)), Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull qr s 1 K ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn qr s (Conjectures.Bsd.SeedC04.WallDom.rat ((l ∩ l₂) ∪ s)).Valid (fun _ _ => True) mr ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn qr s (Conjectures.Bsd.SeedC04.WallDom.rat (l ∩ l₂)).Valid (fun _ _ => True) mr ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarked qr s mr ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull ql t 1 K ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn ql t (Conjectures.Bsd.SeedC04.WallDom.rat ((r ∩ r₂) ∪ t)).Valid (fun _ _ => True) ml ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn ql t (Conjectures.Bsd.SeedC04.WallDom.rat (r ∩ r₂)).Valid (fun _ _ => True) ml ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarked ql t ml) := by
  intro hboth hinfl
  intro T _ _ _ W _ _ _ _ _ _ P _ _ _ _ E K D₀ q good sep qok c z l r hz hlr hc1 hc2 h2 hcz hclr
  intro l₂ r₂ s t hsr htl
  obtain ⟨qr, mr, ql, ml, hfr, hmr, hfl, hml⟩ :=
    Conjectures.Bsd.ClosureVmarkTransferPromoBothShardDomainRemove hboth hinfl
      (D₀ := D₀) (q := q) T good sep qok c z l r hz hlr hc1 hc2 h2 hcz hclr l₂ r₂ s t
      (fun _ _ => True) (fun _ _ => True) hsr htl
  have hmr' : Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn qr s (Conjectures.Bsd.SeedC04.WallDom.rat ((l ∩ l₂) ∪ s)).Valid (fun _ _ => True) mr :=
    a25MarkedOnMono (fun H hH => hH) (fun A v _ _ => trivial) hmr
  have hml' : Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn ql t (Conjectures.Bsd.SeedC04.WallDom.rat ((r ∩ r₂) ∪ t)).Valid (fun _ _ => True) ml :=
    a25MarkedOnMono (fun H hH => hH) (fun A v _ _ => trivial) hml
  exact ⟨qr, mr, ql, ml, hfr, hmr',
    a25MarkedOnMono (fun H hH => a25ValidMono Finset.subset_union_left hH)
      (fun A v _ d => d) hmr',
    a25MarkedOnMono (fun H hH => a25ValidMono Finset.subset_union_right hH)
      (fun A v _ d => d) hmr',
    hfl, hml',
    a25MarkedOnMono (fun H hH => a25ValidMono Finset.subset_union_left hH)
      (fun A v _ d => d) hml',
    a25MarkedOnMono (fun H hH => a25ValidMono Finset.subset_union_right hH)
      (fun A v _ d => d) hml'⟩
