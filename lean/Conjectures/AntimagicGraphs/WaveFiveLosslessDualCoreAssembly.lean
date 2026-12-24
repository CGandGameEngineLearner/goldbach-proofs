import Mathlib
import Conjectures.AntimagicGraphs.WaveFourLosslessMulticoreAssembly
import Conjectures.AntimagicGraphs.LeafDominatedAndCycleSpiderGraphs
import Conjectures.AntimagicGraphs.GeneralizedThetaGraphs
import Conjectures.AntimagicGraphs.WangHsiaoLexicographicProductRegularFactor

set_option maxHeartbeats 1600000 in
theorem Conjectures.AntimagicGraphs.WaveFiveLosslessDualCoreAssembly : (by
  let SG := SimpleGraph
  let GP : Type 1 := ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SG V) [DecidableRel G.Adj], Prop
  let AllG (Q : GP) : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SG V) [DecidableRel G.Adj], Q G
  let AM : GP := fun {V} _ _ G _ =>
    ∃ f : (Sym2 V → ℕ),
      Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
      Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e)
  let flt {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] := Finset.univ.filter p
  let fC {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] := (flt p).card
  let iso {V W : Type} (G : SG V) (H : SG W) := Nonempty (G ≃g H)
  let rg {V : Type} [Fintype V] [DecidableEq V] (G : SG V) [DecidableRel G.Adj] := G.IsRegularOfDegree
  let nV (V : Type) [Fintype V] := Fintype.card V
  let fR := @SimpleGraph.fromRel
  let ExH (P : ∀ {m : ℕ} (H : SG (Fin m)) [DecidableRel H.Adj], Prop) :=
    ∃ (m : ℕ) (H : SG (Fin m)) (_ : DecidableRel H.Adj), P H
  let Ex2 (P : ∀ {a b : ℕ} (A : SG (Fin a)) (H : SG (Fin b)) [DecidableRel H.Adj], Prop) :=
    ∃ (a b : ℕ) (A : SG (Fin a)) (H : SG (Fin b)) (_ : DecidableRel H.Adj), P A H
  let sdG {V : Type} (R : V → V → Prop) (k : ℕ) :
      SG (V ⊕ ({ p : V × V // R p.1 p.2 } × Fin (k + 1))) :=
    fR fun a b => match a, b with
      | .inl u, .inr (p, i) => p.1.1 = u ∧ i.1 = 0 ∨ p.1.2 = u ∧ i.1 = k
      | .inr (p, i), .inr (q, j) => p = q ∧ i.1 + 1 = j.1
      | _, _ => False
  let isSd {V : Type} (G : SG V) {m : ℕ} (H : SG (Fin m)) (k : ℕ) :=
    iso G (sdG (fun u v : Fin m => H.Adj u v ∧ u < v) k)
  let csG (r t : ℕ) (b : Fin t → ℕ) : SG (Fin r ⊕ (Σ i : Fin t, Fin (b i))) :=
    fR fun x y => match x, y with
      | .inl u, .inl v => (u.1 + 1) % r = v.1
      | .inl u, .inr ⟨_, s⟩ => u.1 = 0 ∧ s.1 = 0
      | .inr ⟨i, s⟩, .inr ⟨j, s'⟩ => i = j ∧ s.1 + 1 = s'.1
      | _, _ => False
  let thG (k : ℕ) (a : Fin k → ℕ) : SG (Bool ⊕ (Σ i : Fin k, Fin (a i - 1))) :=
    fR fun x y => match x, y with
      | .inl false, .inl true => ∃ i : Fin k, a i = 1
      | .inl false, .inr ⟨_, s⟩ => s.1 = 0
      | .inl true, .inr ⟨i, s⟩ => s.1 + 2 = a i
      | .inr ⟨i, s⟩, .inr ⟨j, s'⟩ => i = j ∧ s.1 + 1 = s'.1
      | _, _ => False
  let lxG : ∀ {U W : Type}, SG U → SG W → SG (U × W) :=
    fun G H => fR fun a b => G.Adj a.1 b.1 ∨ (a.1 = b.1 ∧ H.Adj a.2 b.2)
  let cbG {W : Type} (q l : ℕ) (H : SG W) (v₀ : W) : SG (Fin (q - 1) ⊕ Fin l ⊕ W) :=
    fR fun x y => match x, y with
      | .inl a, .inl b => a.1 + 1 = b.1
      | .inl a, .inr (.inl p) => (a.1 = 0 ∨ a.1 + 2 = q) ∧ p.1 = 0
      | .inl a, .inr (.inr w) => l = 0 ∧ (a.1 = 0 ∨ a.1 + 2 = q) ∧ w = v₀
      | .inr (.inl p), .inr (.inl p') => p.1 + 1 = p'.1
      | .inr (.inl p), .inr (.inr w) => p.1 + 1 = l ∧ w = v₀
      | .inr (.inr u), .inr (.inr v) => H.Adj u v
      | _, _ => False
  let crG {U W : Type} (A : SG U) (H : SG W) : SG (U ⊕ (U × W)) :=
    fR fun a b => match a, b with
      | .inl u, .inl v => A.Adj u v
      | .inl u, .inr (v, _) => u = v
      | .inr (u, x), .inr (v, y) => u = v ∧ H.Adj x y
      | _, _ => False
  let nD {V : Type} [Fintype V] [DecidableEq V] (G : SG V) [DecidableRel G.Adj]
      (p : ℕ → Prop) [DecidablePred p] (v : V) := fC fun u => G.Adj v u ∧ p (G.degree u)
  let ev (d : ℕ) := d % 2 = 0
  let Cat : GP := fun G => ∀ v, 2 ≤ G.degree v → nD G (fun d => 2 ≤ d) v ≤ 2
  let Spi : GP := fun G => fC (fun v => 3 ≤ G.degree v) ≤ 1
  let EvP : GP := fun G =>
    (∀ v, ev (G.degree v) → nD G ev v ≤ 2) ∧
    2 * fC (fun v => ev (G.degree v)) ≤ (∑ v ∈ flt (fun v => ev (G.degree v)), nD G ev v) + 2
  let CartC : GP := fun G => ∃ (a b : ℕ) (A : SG (Fin a)) (B : SG (Fin b)), 2 ≤ a ∧ 2 ≤ b ∧ iso G (A.boxProd B)
  let UCub : GP := fun G => ExH fun H => ∃ k, rg H 3 ∧ 2 ≤ k ∧ isSd G H k
  let UTree : GP := fun G => ExH fun {m} T => ∃ k, T.IsTree ∧ 3 ≤ m ∧ fC (fun v => T.degree v = 2) ≤ 1 ∧ isSd G T k
  let LeafD : GP := fun {V} _ _ G _ => G.Connected ∧ 3 ≤ nV V ∧ ∀ v, 2 ≤ G.degree v → ∃ u, G.Adj v u ∧ G.degree u = 1
  let CycS : GP := fun G => ∃ (r t : ℕ) (b : Fin t → ℕ), 3 ≤ r ∧ 1 ≤ t ∧ (∀ i, 1 ≤ b i) ∧ iso G (csG r t b)
  let GenT : GP := fun G => ∃ (k : ℕ) (a : Fin k → ℕ), 3 ≤ k ∧ (∀ i, 1 ≤ a i) ∧ fC (fun i => a i = 1) ≤ 1 ∧ iso G (thG k a)
  let RegP (op : ∀ {U W : Type}, SG U → SG W → SG (U × W)) : GP := fun G =>
    Ex2 fun {a b} A H => ∃ k, 2 ≤ a ∧ 3 ≤ b ∧ 2 ≤ k ∧ rg H k ∧ iso G (op A H)
  let UReg : GP := fun G => ExH fun H => ∃ d k, 4 ≤ d ∧ 1 ≤ k ∧ rg H d ∧ isSd G H k
  let UMin : GP := fun G => ExH fun {m} H => ∃ k, 4 ≤ m ∧ 3 ≤ H.minDegree ∧ 2 ≤ k ∧ 2 * H.maxDegree ≤ k + 2 ∧ isSd G H k
  let Bic : GP := fun {V} _ _ G _ => G.Connected ∧ G.edgeFinset.card = nV V + 1 ∧ 2 ≤ G.minDegree
  let Brg : GP := fun G => ExH fun {m} H => ∃ (q l k : ℕ) (v₀ : Fin m),
    3 ≤ q ∧ 2 ≤ k ∧ H.Connected ∧ rg H k ∧ (∀ u v, ∃ φ : H ≃g H, φ u = v) ∧ iso G (cbG q l H v₀)
  let Cor : GP := fun G => Ex2 fun {n r} A H => ∃ k,
    2 ≤ n ∧ A.Connected ∧ 2 ≤ r ∧ 1 ≤ k ∧ k < r ∧ rg H k ∧ iso G (crG A H)
  let Sub3 (Q : GP) := AllG fun {V} _ _ G _ =>
    G.Connected → ¬ G.IsTree → G.maxDegree ≤ 3 → (¬ ∃ d, rg G d) →
    G.maxDegree + 3 < nV V → ¬ CartC G → ¬ UCub G → ¬ LeafD G → ¬ CycS G → ¬ GenT G → Q G
  let Mid (Q : GP) := AllG fun {V} _ _ G _ =>
    G.Connected → ¬ G.IsTree → (¬ ∃ d, rg G d) → ¬ G.IsCompleteMultipartite →
    4 ≤ G.maxDegree → G.maxDegree + 3 < nV V →
    2 * G.edgeFinset.card < 4182 * nV V → (G.IsBipartite → G.minDegree < 15) → Q G
  let Mid4 (Q : GP) := Mid fun G =>
    ¬ RegP SimpleGraph.boxProd G → ¬ UReg G → ¬ UMin G → ¬ LeafD G → ¬ CycS G → ¬ GenT G → ¬ RegP lxG G → Q G
  let B0 := AllG fun {V} _ _ G _ => G.Connected → 3 ≤ nV V → AM G
  let B2 := AllG fun G => G.Connected → ¬ G.IsTree → G.maxDegree ≤ 3 → AM G
  let W2B2 := Mid AM
  let W4B1 := Sub3 AM
  let W4B2 := Mid4 AM
  let W4Tr := AllG fun {V} _ _ G _ =>
    G.IsTree → 3 ≤ nV V → 2 ≤ fC (fun v => G.degree v = 2) →
    ¬ Cat G → ¬ Spi G → ¬ EvP G → ¬ UTree G → ¬ LeafD G → AM G
  let A1 := AllG (fun G => Brg G → AM G) ∧ AllG (fun G => Bic G → AM G)
  let A2 := AllG fun G => Cor G → AM G
  let B51 := Sub3 fun G => ¬ Bic G → AM G
  let B52 := Mid4 fun G => ¬ Bic G → ¬ Brg G → ¬ Cor G → AM G
  exact
    ((A1 ∧ B51) → (W4B1 ∧ B2)) ∧
    ((A1 ∧ A2 ∧ B52) → (W4B2 ∧ W2B2)) ∧
    ((A1 ∧ A2 ∧ B51 ∧ B52 ∧ W4Tr) → B0) ∧
    (((W4B1 → B51) ∧ (B2 → B51) ∧ (B0 → B51)) ∧
     ((W4B2 → B52) ∧ (W2B2 → B52) ∧ (B0 → B52)))) := by
  classical
  have wave := Conjectures.AntimagicGraphs.WaveFourLosslessMulticoreAssembly
  have leaves := Conjectures.AntimagicGraphs.LeafDominatedAndCycleSpiderGraphs
  have theta := Conjectures.AntimagicGraphs.GeneralizedThetaGraphs
  have lexic := Conjectures.AntimagicGraphs.WangHsiaoLexicographicProductRegularFactor
  intro SG GP AllG AM flt fC iso rg nV fR ExH Ex2 sdG isSd csG thG lxG cbG crG
    nD ev Cat Spi EvP CartC UCub UTree LeafD CycS GenT RegP UReg UMin Bic Brg Cor
    Sub3 Mid Mid4 B0 B2 W2B2 W4B1 W4B2 W4Tr A1 A2 B51 B52
  have sub (a : A1) (b : B51) : W4B1 := by
    intro V _ _ G _ hc ht hd hr hn hp hu hl hs hg
    by_cases h : Bic G
    · exact a.2 V G h
    · exact b V G hc ht hd hr hn hp hu hl hs hg h
  have mid (a : A1) (c : A2) (b : B52) : W4B2 := by
    intro V _ _ G _ hc ht hr hm hd hn he hi hp hu hv hl hs hg hx
    by_cases h : Bic G
    · exact a.2 V G h
    by_cases j : Brg G
    · exact a.1 V G j
    by_cases k : Cor G
    · exact c V G k
    exact b V G hc ht hr hm hd hn he hi hp hu hv hl hs hg hx h j k
  have res1 (b : W4B1) : B51 := by
    intro V _ _ G _ hc ht hd hr hn hp hu hl hs hg _
    exact b V G hc ht hd hr hn hp hu hl hs hg
  have res2 (b : W4B2) : B52 := by
    intro V _ _ G _ hc ht hr hm hd hn he hi hp hu hv hl hs hg hx _ _ _
    exact b V G hc ht hr hm hd hn he hi hp hu hv hl hs hg hx
  refine ⟨?_, ?_, ?_, ⟨res1, ?_, ?_⟩, res2, ?_, ?_⟩
  · rintro ⟨a,b⟩
    exact ⟨sub a b, (wave.1 ⟨leaves,theta,sub a b⟩).2⟩
  · rintro ⟨a,c,b⟩
    exact ⟨mid a c b, wave.2.1 ⟨leaves,theta,lexic,mid a c b⟩⟩
  · rintro ⟨a,c,b,d,t⟩
    exact wave.2.2.2.1 ⟨leaves,theta,lexic,sub a b,mid a c d,t⟩
  · exact fun b => res1 (wave.2.2.2.2.1.2.1 b)
  · exact fun b => res1 (wave.2.2.2.2.1.2.2 b)
  · exact fun b => res2 (wave.2.2.2.2.2.1 b)
  · exact fun b => res2 (wave.2.2.2.2.2.2 b)
