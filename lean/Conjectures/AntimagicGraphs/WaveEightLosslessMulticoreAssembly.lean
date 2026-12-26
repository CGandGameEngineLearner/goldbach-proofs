import Mathlib
import Conjectures.AntimagicGraphs.PrimeCycleFactorWeightedListAntimagic
import Conjectures.AntimagicGraphs.BarrusSplitAndCanonicallyDecomposable
import Conjectures.AntimagicGraphs.MatamalaZamoraSpanningCompleteBipartite
import Conjectures.AntimagicGraphs.SmallDiameterTreesAntimagic
import Conjectures.AntimagicGraphs.WaveSevenLosslessMulticoreAssembly

theorem Conjectures.AntimagicGraphs.WaveEightLosslessMulticoreAssembly : (by
 let SG := SimpleGraph
 let GP : Type 1 := ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SG V) [DecidableRel G.Adj], Prop
 let AG (Q : GP) : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SG V) [DecidableRel G.Adj], Q G
 let AM : GP := fun {V} _ _ G _ => ∃ f : (Sym2 V → ℕ), Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧ Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e)
 let fl {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] := Finset.univ.filter p
 let fC {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] := (fl p).card
 let is {V W : Type} (G : SG V) (H : SG W) := Nonempty (G ≃g H)
 let rg {V : Type} [Fintype V] [DecidableEq V] (G : SG V) [DecidableRel G.Adj] := G.IsRegularOfDegree
 let nv {V : Type} [Fintype V] (_ : SG V) := Fintype.card V
 let fR := @SimpleGraph.fromRel
 let EH (P : ∀ {m : ℕ} (H : SG (Fin m)) [DecidableRel H.Adj], Prop) := ∃ (m : ℕ) (H : SG (Fin m)) (_ : DecidableRel H.Adj), P H
 let E2 (P : ∀ {a b : ℕ} (A : SG (Fin a)) (H : SG (Fin b)) [DecidableRel H.Adj], Prop) := ∃ (a b : ℕ) (A : SG (Fin a)) (H : SG (Fin b)) (_ : DecidableRel H.Adj), P A H
 let sd {V : Type} (R : V → V → Prop) (k : ℕ) : SG (V ⊕ ({ p : V × V // R p.1 p.2 } × Fin (k + 1))) := fR fun a b => match a, b with
  | .inl u, .inr (p, i) => p.1.1 = u ∧ i.1 = 0 ∨ p.1.2 = u ∧ i.1 = k
  | .inr (p, i), .inr (q, j) => p = q ∧ i.1 + 1 = j.1
  | _, _ => False
 let iS {V : Type} (G : SG V) {m : ℕ} (H : SG (Fin m)) (k : ℕ) := is G (sd (fun u v : Fin m => H.Adj u v ∧ u < v) k)
 let cs (r t : ℕ) (b : Fin t → ℕ) : SG (Fin r ⊕ (Σ i : Fin t, Fin (b i))) := fR fun x y => match x, y with
  | .inl u, .inl v => (u.1 + 1) % r = v.1
  | .inl u, .inr ⟨_, s⟩ => u.1 = 0 ∧ s.1 = 0
  | .inr ⟨i, s⟩, .inr ⟨j, s'⟩ => i = j ∧ s.1 + 1 = s'.1
  | _, _ => False
 let th (k : ℕ) (a : Fin k → ℕ) : SG (Bool ⊕ (Σ i : Fin k, Fin (a i - 1))) := fR fun x y => match x, y with
  | .inl false, .inl true => ∃ i : Fin k, a i = 1
  | .inl false, .inr ⟨_, s⟩ => s.1 = 0
  | .inl true, .inr ⟨i, s⟩ => s.1 + 2 = a i
  | .inr ⟨i, s⟩, .inr ⟨j, s'⟩ => i = j ∧ s.1 + 1 = s'.1
  | _, _ => False
 let lx : ∀ {U W : Type}, SG U → SG W → SG (U × W) := fun G H => fR fun a b => G.Adj a.1 b.1 ∨ (a.1 = b.1 ∧ H.Adj a.2 b.2)
 let cb {W : Type} (q l : ℕ) (H : SG W) (v₀ : W) : SG (Fin (q - 1) ⊕ Fin l ⊕ W) := fR fun x y => match x, y with
  | .inl a, .inl b => a.1 + 1 = b.1
  | .inl a, .inr (.inl p) => (a.1 = 0 ∨ a.1 + 2 = q) ∧ p.1 = 0
  | .inl a, .inr (.inr w) => l = 0 ∧ (a.1 = 0 ∨ a.1 + 2 = q) ∧ w = v₀
  | .inr (.inl p), .inr (.inl p') => p.1 + 1 = p'.1
  | .inr (.inl p), .inr (.inr w) => p.1 + 1 = l ∧ w = v₀
  | .inr (.inr u), .inr (.inr v) => H.Adj u v
  | _, _ => False
 let cr {U W : Type} (A : SG U) (H : SG W) : SG (U ⊕ (U × W)) := fR fun a b => match a, b with
  | .inl u, .inl v => A.Adj u v
  | .inl u, .inr (v, _) => u = v
  | .inr (u, x), .inr (v, y) => u = v ∧ H.Adj x y
  | _, _ => False
 let nD {V : Type} [Fintype V] [DecidableEq V] (G : SG V) [DecidableRel G.Adj] (p : ℕ → Prop) [DecidablePred p] (v : V) := fC fun u => G.Adj v u ∧ p (G.degree u)
 let ev (d : ℕ) := d % 2 = 0
 let In {V : Type} (G : SG V) (S : Finset V) := ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v
 let Cq {V : Type} (G : SG V) (S : Finset V) := ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v
 let LD : GP := fun G => G.Connected ∧ 3 ≤ nv G ∧ ∀ v, 2 ≤ G.degree v → ∃ u, G.Adj v u ∧ G.degree u = 1
 let CS : GP := fun G => ∃ (r t : ℕ) (b : Fin t → ℕ), 3 ≤ r ∧ 1 ≤ t ∧ (∀ i, 1 ≤ b i) ∧ is G (cs r t b)
 let GT : GP := fun G => ∃ (k : ℕ) (a : Fin k → ℕ), 3 ≤ k ∧ (∀ i, 1 ≤ a i) ∧ fC (fun i => a i = 1) ≤ 1 ∧ is G (th k a)
 let RP (op : ∀ {U W : Type}, SG U → SG W → SG (U × W)) : GP := fun G => E2 fun {a b} A H => ∃ k, 2 ≤ a ∧ 3 ≤ b ∧ 2 ≤ k ∧ rg H k ∧ is G (op A H)
 let Bi : GP := fun G => G.Connected ∧ G.edgeFinset.card = nv G + 1 ∧ 2 ≤ G.minDegree
 let OP : GP := fun {V} _ _ G _ => ∃ (p d : ℕ) (hp : Nat.Prime p), p ≠ 2 ∧ 0 < d ∧ ∃ e : (Fin d × Fin p) ≃ V, ∀ (i : Fin d) (j : Fin p), G.Adj (e (i, j)) (e (i, ⟨(j.val + 1) % p, Nat.mod_lt _ hp.pos⟩))
 let Sp : GP := fun {V} _ _ G _ => ∃ B : Finset V, Cq G B ∧ ∀ u ∉ B, ∀ v ∉ B, ¬ G.Adj u v
 let CD : GP := fun {V} _ _ G _ => ∃ A B W : Finset V, Disjoint A B ∧ Disjoint A W ∧ Disjoint B W ∧ A ∪ B ∪ W = Finset.univ ∧ (A ∪ B).Nonempty ∧ W.Nonempty ∧ Cq G B ∧ In G A ∧ (∀ u ∈ B, ∀ w ∈ W, G.Adj u w) ∧ (∀ u ∈ A, ∀ w ∈ W, ¬ G.Adj u w)
 let KB : GP := fun {V} _ _ G _ => ∃ X Y : Finset V, Disjoint X Y ∧ X ∪ Y = Finset.univ ∧ 2 ≤ X.card ∧ 2 ≤ Y.card ∧ 3 ≤ max X.card Y.card ∧ ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y
 let D5 : GP := fun G => ∀ u v, G.dist u v ≤ 5
 let D7 : GP := fun G => 7 ≤ G.minDegree
 let BB : GP := fun {V} _ _ G _ => ∃ (s t : ℕ) (X Y : Finset V), 2 ≤ s ∧ s ≤ t ∧ Disjoint X Y ∧ X ∪ Y = Finset.univ ∧ (∀ x ∈ X, G.degree x = s) ∧ (∀ y ∈ Y, G.degree y = t) ∧ In G X ∧ In G Y
 let SL : GP := fun G => ∀ v, 3 ≤ G.degree v → ∃ u, G.Adj v u ∧ G.degree u = 1
 let S3 (Q : GP) := AG fun G => G.Connected → ¬ G.IsTree → G.maxDegree ≤ 3 → (¬ ∃ d, rg G d) → G.maxDegree + 3 < nv G → (¬ ∃ (a b : ℕ) (A : SG (Fin a)) (B : SG (Fin b)), 2 ≤ a ∧ 2 ≤ b ∧ is G (A.boxProd B)) → ¬ (EH fun H => ∃ k, rg H 3 ∧ 2 ≤ k ∧ iS G H k) → ¬ LD G → ¬ CS G → ¬ GT G → ¬ Bi G → ¬ OP G → Q G
 let M5 (Q : GP) := AG fun G => G.Connected → ¬ G.IsTree → (¬ ∃ d, rg G d) → ¬ G.IsCompleteMultipartite → 4 ≤ G.maxDegree → G.maxDegree + 3 < nv G → 2 * G.edgeFinset.card < 4182 * nv G → (G.IsBipartite → G.minDegree < 15) → ¬ RP SimpleGraph.boxProd G → ¬ (EH fun H => ∃ d k, 4 ≤ d ∧ 1 ≤ k ∧ rg H d ∧ iS G H k) → ¬ (EH fun {m} H => ∃ k, 4 ≤ m ∧ 3 ≤ H.minDegree ∧ 2 ≤ k ∧ 2 * H.maxDegree ≤ k + 2 ∧ iS G H k) → ¬ LD G → ¬ CS G → ¬ GT G → ¬ RP lx G → ¬ Bi G → ¬ (EH fun {m} H => ∃ (q l k : ℕ) (v₀ : Fin m), 3 ≤ q ∧ 2 ≤ k ∧ H.Connected ∧ rg H k ∧ (∀ u v, ∃ φ : H ≃g H, φ u = v) ∧ is G (cb q l H v₀)) → ¬ (E2 fun {n r} A H => ∃ k, 2 ≤ n ∧ A.Connected ∧ 2 ≤ r ∧ 1 ≤ k ∧ k < r ∧ rg H k ∧ is G (cr A H)) → ¬ OP G → ¬ Sp G → ¬ CD G → ¬ KB G → Q G
 let T6 (Q : GP) := AG fun G => G.IsTree → 10 ≤ nv G → 2 ≤ fC (fun v => G.degree v = 2) → 3 ≤ fC (fun v => 3 ≤ G.degree v) → ¬ (∀ v, 2 ≤ G.degree v → nD G (fun d => 2 ≤ d) v ≤ 2) → ¬ ((∀ v, ev (G.degree v) → nD G ev v ≤ 2) ∧ 2 * fC (fun v => ev (G.degree v)) ≤ (∑ v ∈ fl (fun v => ev (G.degree v)), nD G ev v) + 2) → ¬ (EH fun {m} T => ∃ k, T.IsTree ∧ 3 ≤ m ∧ fC (fun v => T.degree v = 2) ≤ 1 ∧ iS G T k) → ¬ LD G → ¬ D5 G → Q G
 let B0 := AG fun G => G.Connected → 3 ≤ nv G → AM G
 let B1 := AG fun G => G.IsTree → 3 ≤ nv G → AM G
 let A1 := AG fun G => D7 G → AM G
 let A2 := AG fun G => BB G → AM G
 let A3 := AG fun G => G.Connected → 3 ≤ nv G → SL G → AM G
 let P1 := S3 AM
 let P2 := M5 AM
 let P3 := T6 AM
 let Q1 := S3 fun G => ¬ BB G → ¬ SL G → AM G
 let Q2 := M5 fun G => ¬ D7 G → ¬ BB G → ¬ SL G → AM G
 let Q3 := T6 fun G => ¬ SL G → AM G
 exact ((A2 ∧ A3 ∧ Q1) → P1) ∧ ((A1 ∧ A2 ∧ A3 ∧ Q2) → P2) ∧ (((A3 ∧ Q3) → P3) ∧ ((A3 ∧ Q3) → B1)) ∧ ((A1 ∧ A2 ∧ A3 ∧ Q1 ∧ Q2 ∧ Q3) → B0) ∧ ((B0 → Q1) ∧ (B0 → Q2) ∧ (B1 → Q3) ∧ (B0 → Q3) ∧ (P1 → Q1) ∧ (P2 → Q2) ∧ (P3 → Q3))) := by
  have w7 := Conjectures.AntimagicGraphs.WaveSevenLosslessMulticoreAssembly
  have op := Conjectures.AntimagicGraphs.PrimeCycleFactorWeightedListAntimagic.2.2
  have barrus := Conjectures.AntimagicGraphs.BarrusSplitAndCanonicallyDecomposable
  have mz := Conjectures.AntimagicGraphs.MatamalaZamoraSpanningCompleteBipartite.2.2
  have sd := Conjectures.AntimagicGraphs.SmallDiameterTreesAntimagic
  intro SG GP AG AM fl fC is rg nv fR EH E2 sd_def iS cs th lx cb cr nD ev In Cq LD CS GT RP Bi OP Sp CD KB D5 D7 BB SL S3 M5 T6 B0 B1 A1 A2 A3 P1 P2 P3 Q1 Q2 Q3
  classical
  have sub (a2 : A2) (a3 : A3) (q1 : Q1) : P1 := by
    intro V ft de G da hc ht hd nr hn nc nu nl ns ng nb nop
    by_cases hbb : BB G
    · exact a2 V G hbb
    by_cases hsl : SL G
    · exact a3 V G hc (by omega) hsl
    exact q1 V G hc ht hd nr hn nc nu nl ns ng nb nop hbb hsl
  have mid (a1 : A1) (a2 : A2) (a3 : A3) (q2 : Q2) : P2 := by
    intro V ft de G da hc ht nr nm hd hn he hb n1 n2 n3 n4 n5 n6 n7 nb ng nc nop nsp ncd nkb
    by_cases hd7 : D7 G
    · exact a1 V G hd7
    by_cases hbb : BB G
    · exact a2 V G hbb
    by_cases hsl : SL G
    · exact a3 V G hc (by omega) hsl
    exact q2 V G hc ht nr nm hd hn he hb n1 n2 n3 n4 n5 n6 n7 nb ng nc nop nsp ncd nkb hd7 hbb hsl
  have tree (a3 : A3) (q3 : Q3) : P3 := by
    intro V ft de G da ht hn hd hh nc ne nu nl nd5
    by_cases hsl : SL G
    · exact a3 V G ht.connected (by omega) hsl
    exact q3 V G ht hn hd hh nc ne nu nl nd5 hsl
  have treeAll (a3 : A3) (q3 : Q3) : B1 :=
    w7.2.2.1.2 ⟨sd, tree a3 q3⟩
  have full (a1 : A1) (a2 : A2) (a3 : A3) (q1 : Q1) (q2 : Q2) (q3 : Q3) : B0 :=
    w7.2.2.2.1 ⟨op, barrus, mz, sd, sub a2 a3 q1, mid a1 a2 a3 q2, tree a3 q3⟩
  refine ⟨fun h => sub h.1 h.2.1 h.2.2,
    fun h => mid h.1 h.2.1 h.2.2.1 h.2.2.2,
    ⟨fun h => tree h.1 h.2, fun h => treeAll h.1 h.2⟩,
    fun h => full h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f V ft de G da hc ht hd nr hn nc nu nl ns ng nb nop hbb hsl
    exact f V G hc (by omega)
  · intro f V ft de G da hc ht nr nm hd hn he hb n1 n2 n3 n4 n5 n6 n7 nb ng nc nop nsp ncd nkb hd7 hbb hsl
    exact f V G hc (by omega)
  · intro f V ft de G da ht hn hd hh nc ne nu nl nd5 hsl
    exact f V G ht (by omega)
  · intro f V ft de G da ht hn hd hh nc ne nu nl nd5 hsl
    exact f V G ht.connected (by omega)
  · intro f V ft de G da hc ht hd nr hn nc nu nl ns ng nb nop hbb hsl
    exact f V G hc ht hd nr hn nc nu nl ns ng nb nop
  · intro f V ft de G da hc ht nr nm hd hn he hb n1 n2 n3 n4 n5 n6 n7 nb ng nc nop nsp ncd nkb hd7 hbb hsl
    exact f V G hc ht nr nm hd hn he hb n1 n2 n3 n4 n5 n6 n7 nb ng nc nop nsp ncd nkb
  · intro f V ft de G da ht hn hd hh nc ne nu nl nd5 hsl
    exact f V G ht hn hd hh nc ne nu nl nd5
