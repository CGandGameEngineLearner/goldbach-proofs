import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1
import Conjectures.Bsd.ClosureVmarkTransferMarkedonShift
import Conjectures.Bsd.ClosureVmarkTransferFullDiagidShift
import Conjectures.Bsd.ClosureVmarkTransferDiagidInputs
import Conjectures.Bsd.ClosureVmarkTransferPromoBothShardInflateRetain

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

private lemma a40ValidSum {u : Finset ℕ} {A B : Conjectures.Bsd.SeedC03.HMat ℕ}
    (a : (Conjectures.Bsd.SeedC04.WallDom.rat u).Valid A) (b : (Conjectures.Bsd.SeedC04.WallDom.rat u).Valid B) :
    (Conjectures.Bsd.SeedC04.WallDom.rat u).Valid (A + B) := by
  have hit (i j : ℕ) (e : (A + B).mat i j ≠ 0) :
      A.mat i j ≠ 0 ∨ B.mat i j ≠ 0 := by
    by_contra! z
    change A.mat i j + B.mat i j ≠ 0 at e
    simp [z.1, z.2] at e
  exact ⟨⟨fun i j e => (hit i j e).elim (fun h => a.1.1 h)
      (fun h => b.1.1 h),
    fun i j e => (hit i j e).elim (fun h => a.1.2 h)
      (fun h => b.1.2 h)⟩,
    fun i j => add_mem (a.2 i j) (b.2 i j)⟩

theorem Conjectures.Bsd.ClosureVmarkTransferPromoBothShardInflateDiagidRemove : ((∀ (T : Conjectures.Bsd.SeedEcTower.Tower) [T.Laws] [T.Levels] [T.Bridge] {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed] [Conjectures.Bsd.RadcomC06Faithful.Monster W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [(Conjectures.Bsd.RadcomC06Faithful.R W P).Linear Conjectures.Bsd.SeedC03.KB] [Conjectures.Bsd.RadcomMegaC04C06.Wide W.Neutral] [(Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W).Length] {E : Conjectures.Bsd.SeedEcTower.Curve} {K : ℝ} {D₀ : ℕ → ℕ} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E}, (∀ p : Nat.Primes, p ∈ P → Conjectures.Bsd.RadcomC06Faithful.CurveGood E p) → Conjectures.Bsd.SeedC04.Sep.CatSep D₀ (Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W) → (∀ s : Finset ℕ, let w := q.shift (-Conjectures.Bsd.SeedC03.HMat.diagId s); Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull w s 1 K ∧ w.toWallRep.Triangle s) → ∀ (c : Conjectures.Bsd.SeedC03.Color) (z l r : Finset ℕ), Disjoint z (l ∪ r) → Disjoint l r → z.card = l.card → l.card = r.card → 2 ≤ z.card → (∀ i ∈ z, Conjectures.Bsd.SeedC03.color i = c) → (∀ i ∈ l ∪ r, Conjectures.Bsd.SeedC03.color i = c) → ∀ (l₂ r₂ : Finset ℕ), ∃ (qr : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (mr : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)) (ql : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (ml : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)), Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull qr r 1 K ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn qr r (Conjectures.Bsd.SeedC04.WallDom.rat l).Valid (fun _ _ => True) mr ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn qr r (Conjectures.Bsd.SeedC04.WallDom.rat l₂).Valid (fun _ _ => True) mr ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull ql l 1 K ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn ql l (Conjectures.Bsd.SeedC04.WallDom.rat r).Valid (fun _ _ => True) ml ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn ql l (Conjectures.Bsd.SeedC04.WallDom.rat r₂).Valid (fun _ _ => True) ml) → (∀ (T : Conjectures.Bsd.SeedEcTower.Tower) [T.Laws] [T.Levels] [T.Bridge] {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed] [Conjectures.Bsd.RadcomC06Faithful.Monster W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [(Conjectures.Bsd.RadcomC06Faithful.R W P).Linear Conjectures.Bsd.SeedC03.KB] [Conjectures.Bsd.RadcomMegaC04C06.Wide W.Neutral] [(Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W).Length] {E : Conjectures.Bsd.SeedEcTower.Curve} {K : ℝ} {D₀ : ℕ → ℕ} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E}, (∀ p : Nat.Primes, p ∈ P → Conjectures.Bsd.RadcomC06Faithful.CurveGood E p) → ∀ (l r : Finset ℕ) (q' : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (m' : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)), Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull q' r 1 K → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q' r (Conjectures.Bsd.SeedC04.WallDom.rat l).Valid (fun _ _ => True) m' → ∃ (q'' : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (m'' : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)), Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull q'' r 1 K ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q'' r (Conjectures.Bsd.SeedC04.WallDom.rat (l ∪ r)).Valid (fun _ _ => True) m'') → ∀ (T : Conjectures.Bsd.SeedEcTower.Tower) [T.Laws] [T.Levels] [T.Bridge] {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed] [Conjectures.Bsd.RadcomC06Faithful.Monster W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [(Conjectures.Bsd.RadcomC06Faithful.R W P).Linear Conjectures.Bsd.SeedC03.KB] [Conjectures.Bsd.RadcomMegaC04C06.Wide W.Neutral] [(Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W).Length] {E : Conjectures.Bsd.SeedEcTower.Curve} {K : ℝ} {D₀ : ℕ → ℕ} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E}, (∀ p : Nat.Primes, p ∈ P → Conjectures.Bsd.RadcomC06Faithful.CurveGood E p) → Conjectures.Bsd.SeedC04.Sep.CatSep D₀ (Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W) → (∀ s : Finset ℕ, let w := q.shift (-Conjectures.Bsd.SeedC03.HMat.diagId s); Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull w s 1 K ∧ w.toWallRep.Triangle s) → ∀ (c : Conjectures.Bsd.SeedC03.Color) (z l r : Finset ℕ), Disjoint z (l ∪ r) → Disjoint l r → z.card = l.card → l.card = r.card → 2 ≤ z.card → (∀ i ∈ z, Conjectures.Bsd.SeedC03.color i = c) → (∀ i ∈ l ∪ r, Conjectures.Bsd.SeedC03.color i = c) → ∀ (l₂ r₂ s t : Finset ℕ) (Dr Dl : Conjectures.Bsd.SeedC03.HMat ℕ → Conjectures.Bsd.SeedC03.QRow ℕ → Prop), s ⊆ r → t ⊆ l → ∃ (qr : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (mr : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)) (ql : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (ml : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)), Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull qr s 1 K ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn qr s (Conjectures.Bsd.SeedC04.WallDom.rat ((l ∩ l₂) ∪ s)).Valid (fun A v => Dr (Conjectures.Bsd.SeedC03.HMat.diagId (r \ s) + A) v) mr ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn qr s (Conjectures.Bsd.SeedC04.WallDom.rat (l ∩ l₂)).Valid (fun A v => Dr (Conjectures.Bsd.SeedC03.HMat.diagId (r \ s) + A) v) mr ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn qr s (Conjectures.Bsd.SeedC04.WallDom.rat ((l ∩ l₂) ∪ s)).Valid (fun _ _ => True) mr ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn qr s (Conjectures.Bsd.SeedC04.WallDom.rat (l ∩ l₂)).Valid (fun _ _ => True) mr ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarked qr s mr ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull ql t 1 K ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn ql t (Conjectures.Bsd.SeedC04.WallDom.rat ((r ∩ r₂) ∪ t)).Valid (fun A v => Dl (Conjectures.Bsd.SeedC03.HMat.diagId (l \ t) + A) v) ml ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn ql t (Conjectures.Bsd.SeedC04.WallDom.rat (r ∩ r₂)).Valid (fun A v => Dl (Conjectures.Bsd.SeedC03.HMat.diagId (l \ t) + A) v) ml ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn ql t (Conjectures.Bsd.SeedC04.WallDom.rat ((r ∩ r₂) ∪ t)).Valid (fun _ _ => True) ml ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn ql t (Conjectures.Bsd.SeedC04.WallDom.rat (r ∩ r₂)).Valid (fun _ _ => True) ml ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarked ql t ml) := by
  intro hboth hinfl
  intro T _ _ _ W _ _ _ _ _ _ P _ _ _ _ E K D₀ q good sep qok c z l r hz hlr hc1 hc2 h2 hcz hclr
  intro l₂ r₂ s t Dr Dl hsr htl
  obtain ⟨q1, m1, q2, m2, hf1, hm1, _hmi1, _hmm1, hf2, hm2, _hmi2, _hmm2⟩ :=
    Conjectures.Bsd.ClosureVmarkTransferPromoBothShardInflateRetain hboth hinfl
      (D₀ := D₀) (q := q) T good sep qok c z l r hz hlr hc1 hc2 h2 hcz hclr l₂ r₂
  have hm1' : Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q1 r (Conjectures.Bsd.SeedC04.WallDom.rat ((l ∩ l₂) ∪ r)).Valid Dr m1 :=
    a25MarkedOnMono (fun H hH => hH) (fun A v _ _ => trivial) hm1
  have hm2' : Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn q2 l (Conjectures.Bsd.SeedC04.WallDom.rat ((r ∩ r₂) ∪ l)).Valid Dl m2 :=
    a25MarkedOnMono (fun H hH => hH) (fun A v _ _ => trivial) hm2
  have hr0 : Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn (q1.shift (Conjectures.Bsd.SeedC03.HMat.diagId (r \ s))) s (Conjectures.Bsd.SeedC04.WallDom.rat ((l ∩ l₂) ∪ r)).Valid (fun A v => Dr (Conjectures.Bsd.SeedC03.HMat.diagId (r \ s) + A) v) (fun H A u => m1 H (Conjectures.Bsd.SeedC03.HMat.diagId (r \ s) + A) u) :=
    Conjectures.Bsd.ClosureVmarkTransferMarkedonShift hsr
      (fun A hA => a40ValidSum
        (a25ValidMono Finset.sdiff_subset
          Conjectures.Bsd.ClosureVmarkTransferDiagidInputs.1)
        (a25ValidMono hsr hA)) hm1'
  have hl0 : Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn (q2.shift (Conjectures.Bsd.SeedC03.HMat.diagId (l \ t))) t (Conjectures.Bsd.SeedC04.WallDom.rat ((r ∩ r₂) ∪ l)).Valid (fun A v => Dl (Conjectures.Bsd.SeedC03.HMat.diagId (l \ t) + A) v) (fun H A u => m2 H (Conjectures.Bsd.SeedC03.HMat.diagId (l \ t) + A) u) :=
    Conjectures.Bsd.ClosureVmarkTransferMarkedonShift htl
      (fun A hA => a40ValidSum
        (a25ValidMono Finset.sdiff_subset
          Conjectures.Bsd.ClosureVmarkTransferDiagidInputs.1)
        (a25ValidMono htl hA)) hm2'
  have hrT0 : Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn (q1.shift (Conjectures.Bsd.SeedC03.HMat.diagId (r \ s))) s (Conjectures.Bsd.SeedC04.WallDom.rat ((l ∩ l₂) ∪ r)).Valid (fun _ _ => True) (fun H A u => m1 H (Conjectures.Bsd.SeedC03.HMat.diagId (r \ s) + A) u) :=
    a25MarkedOnMono (fun H hH => hH) (fun A v _ _ => trivial)
      (Conjectures.Bsd.ClosureVmarkTransferMarkedonShift hsr
      (fun A hA => a40ValidSum
        (a25ValidMono Finset.sdiff_subset
          Conjectures.Bsd.ClosureVmarkTransferDiagidInputs.1)
        (a25ValidMono hsr hA)) hm1)
  have hlT0 : Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn (q2.shift (Conjectures.Bsd.SeedC03.HMat.diagId (l \ t))) t (Conjectures.Bsd.SeedC04.WallDom.rat ((r ∩ r₂) ∪ l)).Valid (fun _ _ => True) (fun H A u => m2 H (Conjectures.Bsd.SeedC03.HMat.diagId (l \ t) + A) u) :=
    a25MarkedOnMono (fun H hH => hH) (fun A v _ _ => trivial)
      (Conjectures.Bsd.ClosureVmarkTransferMarkedonShift htl
      (fun A hA => a40ValidSum
        (a25ValidMono Finset.sdiff_subset
          Conjectures.Bsd.ClosureVmarkTransferDiagidInputs.1)
        (a25ValidMono htl hA)) hm2)
  have hr : Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn (q1.shift (Conjectures.Bsd.SeedC03.HMat.diagId (r \ s))) s (Conjectures.Bsd.SeedC04.WallDom.rat ((l ∩ l₂) ∪ s)).Valid (fun A v => Dr (Conjectures.Bsd.SeedC03.HMat.diagId (r \ s) + A) v) (fun H A u => m1 H (Conjectures.Bsd.SeedC03.HMat.diagId (r \ s) + A) u) :=
    a25MarkedOnMono
    (fun H hH => a25ValidMono
      (show ((l ∩ l₂) ∪ s) ⊆ ((l ∩ l₂) ∪ r) from
        by intro x hx
           rcases Finset.mem_union.mp hx with h | h
           · exact Finset.mem_union_left _ h
           · exact Finset.mem_union_right _ (hsr h)) hH)
    (fun A v _ d => d) hr0
  have hl : Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn (q2.shift (Conjectures.Bsd.SeedC03.HMat.diagId (l \ t))) t (Conjectures.Bsd.SeedC04.WallDom.rat ((r ∩ r₂) ∪ t)).Valid (fun A v => Dl (Conjectures.Bsd.SeedC03.HMat.diagId (l \ t) + A) v) (fun H A u => m2 H (Conjectures.Bsd.SeedC03.HMat.diagId (l \ t) + A) u) :=
    a25MarkedOnMono
    (fun H hH => a25ValidMono
      (show ((r ∩ r₂) ∪ t) ⊆ ((r ∩ r₂) ∪ l) from
        by intro x hx
           rcases Finset.mem_union.mp hx with h | h
           · exact Finset.mem_union_left _ h
           · exact Finset.mem_union_right _ (htl h)) hH)
    (fun A v _ d => d) hl0
  have hrT : Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn (q1.shift (Conjectures.Bsd.SeedC03.HMat.diagId (r \ s))) s (Conjectures.Bsd.SeedC04.WallDom.rat ((l ∩ l₂) ∪ s)).Valid (fun _ _ => True) (fun H A u => m1 H (Conjectures.Bsd.SeedC03.HMat.diagId (r \ s) + A) u) :=
    a25MarkedOnMono
    (fun H hH => a25ValidMono
      (show ((l ∩ l₂) ∪ s) ⊆ ((l ∩ l₂) ∪ r) from
        by intro x hx
           rcases Finset.mem_union.mp hx with h | h
           · exact Finset.mem_union_left _ h
           · exact Finset.mem_union_right _ (hsr h)) hH)
    (fun A v _ d => d) hrT0
  have hlT : Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarkedOn (q2.shift (Conjectures.Bsd.SeedC03.HMat.diagId (l \ t))) t (Conjectures.Bsd.SeedC04.WallDom.rat ((r ∩ r₂) ∪ t)).Valid (fun _ _ => True) (fun H A u => m2 H (Conjectures.Bsd.SeedC03.HMat.diagId (l \ t) + A) u) :=
    a25MarkedOnMono
    (fun H hH => a25ValidMono
      (show ((r ∩ r₂) ∪ t) ⊆ ((r ∩ r₂) ∪ l) from
        by intro x hx
           rcases Finset.mem_union.mp hx with h | h
           · exact Finset.mem_union_left _ h
           · exact Finset.mem_union_right _ (htl h)) hH)
    (fun A v _ d => d) hlT0
  exact ⟨q1.shift (Conjectures.Bsd.SeedC03.HMat.diagId (r \ s)), (fun H A u => m1 H (Conjectures.Bsd.SeedC03.HMat.diagId (r \ s) + A) u : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)),
    q2.shift (Conjectures.Bsd.SeedC03.HMat.diagId (l \ t)), (fun H A u => m2 H (Conjectures.Bsd.SeedC03.HMat.diagId (l \ t) + A) u : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)),
    Conjectures.Bsd.ClosureVmarkTransferFullDiagidShift hsr hf1, hr,
    a25MarkedOnMono (fun H hH => a25ValidMono Finset.subset_union_left hH)
      (fun A v _ d => d) hr, hrT,
    a25MarkedOnMono (fun H hH => a25ValidMono Finset.subset_union_left hH)
      (fun A v _ d => d) hrT,
    a25MarkedOnMono (fun H hH => a25ValidMono Finset.subset_union_right hH)
      (fun A v _ d => d) hrT,
    Conjectures.Bsd.ClosureVmarkTransferFullDiagidShift htl hf2, hl,
    a25MarkedOnMono (fun H hH => a25ValidMono Finset.subset_union_left hH)
      (fun A v _ d => d) hl, hlT,
    a25MarkedOnMono (fun H hH => a25ValidMono Finset.subset_union_left hH)
      (fun A v _ d => d) hlT,
    a25MarkedOnMono (fun H hH => a25ValidMono Finset.subset_union_right hH)
      (fun A v _ d => d) hlT⟩
