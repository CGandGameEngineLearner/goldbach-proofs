import Mathlib
import Conjectures.AntimagicGraphs.WaveFiveLosslessDualCoreAssembly
import Conjectures.AntimagicGraphs.WaveFourLosslessMulticoreAssembly
import Conjectures.AntimagicGraphs.LeafDominatedAndCycleSpiderGraphs
import Conjectures.AntimagicGraphs.CaterpillarsSpidersAndEvenPathTrees
import Conjectures.AntimagicGraphs.TreesAtMostOneDegTwo
import Conjectures.AntimagicGraphs.CyclePathRegularBridgesAndLeaflessBicyclic
import Conjectures.AntimagicGraphs.RegularFiberCoronaProducts

open Finset

private theorem treeOrder (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ht : G.IsTree) (hn : 3 ≤ Fintype.card V) :
    2 * (univ.filter fun v => 3 ≤ G.degree v).card +
    (univ.filter fun v => G.degree v = 2).card + 2 ≤ Fintype.card V := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have low (v : V) : 0 < G.degree v :=
    lt_of_lt_of_le ht.preconnected.minDegree_pos_of_nontrivial (G.minDegree_le_degree v)
  have s : (∑ v : V, (1 + 2 * (if 3 ≤ G.degree v then 1 else 0) +
      (if G.degree v = 2 then 1 else 0))) ≤ ∑ v : V, G.degree v := by
    apply sum_le_sum
    intro v _
    have hv := low v
    split_ifs <;> omega
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_boole,sum_boole,
      sum_const,card_univ,smul_eq_mul,mul_one,G.sum_degrees_eq_twice_card_edges] at s
  have h := ht.card_edgeFinset
  simp only [Nat.cast_id] at s
  omega

set_option maxHeartbeats 2400000 in
theorem Conjectures.AntimagicGraphs.WaveSixLosslessTreeAndParentAssembly : (by
  let SG := SimpleGraph
  let GP : Type 1 := ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SG V) [DecidableRel G.Adj], Prop
  let AllG (Q : GP) : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SG V) [DecidableRel G.Adj], Q G
  let AM : GP := fun {V} _ _ G _ =>
    ∃ f : (Sym2 V → ℕ),
      Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
      Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e)
  let SAM : GP := fun {V} _ _ G _ =>
    ∃ f : (Sym2 V → ℕ),
      Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
      Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e) ∧
      (∀ u v : V, G.degree u < G.degree v →
        (∑ e ∈ G.incidenceFinset u, f e) < (∑ e ∈ G.incidenceFinset v, f e))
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
  let CpF : GP := fun {V} _ _ G _ =>
    ∃ (p k : ℕ) (hp : Nat.Prime p), Odd p ∧ 1 ≤ k ∧ nV V = p ^ k ∧
      ∃ (e : (Fin (p ^ (k - 1)) × Fin p) ≃ V),
        ∀ (i : Fin (p ^ (k - 1))) (j : Fin p),
          G.Adj (e (i, j)) (e (i, ⟨(j.val + 1) % p, Nat.mod_lt _ hp.pos⟩))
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
  let B1 := AllG fun {V} _ _ G _ => G.IsTree → 3 ≤ nV V → AM G
  let A1 := AllG fun {V} _ _ G _ => G.IsTree → 3 ≤ nV V → fC (fun v => 3 ≤ G.degree v) ≤ 2 → SAM G
  let A2 := AllG fun G => CpF G → AM G
  let B61 := AllG fun {V} _ _ G _ =>
    G.IsTree → 10 ≤ nV V → 2 ≤ fC (fun v => G.degree v = 2) → 3 ≤ fC (fun v => 3 ≤ G.degree v) →
    ¬ Cat G → ¬ EvP G → ¬ UTree G → ¬ LeafD G → AM G
  let B51 := Sub3 fun G => ¬ Bic G → AM G
  let B52 := Mid4 fun G => ¬ Bic G → ¬ Brg G → ¬ Cor G → AM G
  let B51' := Sub3 fun G => ¬ Bic G → ¬ CpF G → AM G
  let B52' := Mid4 fun G => ¬ Bic G → ¬ Brg G → ¬ Cor G → ¬ CpF G → AM G
  exact
    (AllG fun {V} _ _ G _ => G.IsTree → 3 ≤ nV V →
      2 * fC (fun v => 3 ≤ G.degree v) + fC (fun v => G.degree v = 2) + 2 ≤ nV V) ∧
    ((A1 ∧ B61) → B1) ∧
    (((A2 ∧ B51') → B51) ∧ ((A2 ∧ B52') → B52)) ∧
    (((A1 ∧ B61 ∧ B51 ∧ B52) → B0) ∧ ((A1 ∧ A2 ∧ B61 ∧ B51' ∧ B52') → B0)) ∧
    ((B1 → B61) ∧ (B0 → B61) ∧ (B51 → B51') ∧ (B52 → B52'))) := by
  have w5 := Conjectures.AntimagicGraphs.WaveFiveLosslessDualCoreAssembly
  have w4 := Conjectures.AntimagicGraphs.WaveFourLosslessMulticoreAssembly
  have leaves := Conjectures.AntimagicGraphs.LeafDominatedAndCycleSpiderGraphs
  have cater := Conjectures.AntimagicGraphs.CaterpillarsSpidersAndEvenPathTrees
  have tiny := Conjectures.AntimagicGraphs.TreesAtMostOneDegTwo
  have cycle := Conjectures.AntimagicGraphs.CyclePathRegularBridgesAndLeaflessBicyclic
  have corona := Conjectures.AntimagicGraphs.RegularFiberCoronaProducts
  intro SG GP AllG AM SAM flt fC iso rg nV fR ExH Ex2 sdG isSd csG thG lxG cbG crG nD ev Cat EvP CartC UCub UTree LeafD CycS GenT RegP UReg UMin Bic Brg Cor CpF Sub3 Mid Mid4 B0 B1 A1 A2 B61 B51 B52 B51' B52'
  classical
  have tree (a : A1) (b : B61) : B1 := by
    have core : AllG fun {V} _ _ G _ =>
        G.IsTree → 3 ≤ nV V → 2 ≤ fC (fun v => G.degree v = 2) →
        ¬ Cat G → ¬ (fC (fun v => 3 ≤ G.degree v) ≤ 1) → ¬ EvP G → ¬ UTree G → ¬ LeafD G → AM G := by
      intro V ft de G da ht hn hd nc _ ne nu nl
      by_cases hc : fC (fun v => 3 ≤ G.degree v) ≤ 2
      · exact (a V G ht hn hc).imp fun _ h => ⟨h.1,h.2.1⟩
      have hx := treeOrder V G ht hn
      change 2 * fC (fun v => 3 ≤ G.degree v) + fC (fun v => G.degree v = 2) + 2 ≤ nV V at hx
      exact b V G ht (by omega) hd (by omega) nc ne nu nl
    have general := (w4.2.2.1 ⟨leaves,core⟩).2
    intro V ft de G da ht hn
    by_cases hd : fC (fun v => G.degree v = 2) ≤ 1
    · exact tiny V G ht hn hd
    by_cases yes : Cat G ∨ (fC (fun v => 3 ≤ G.degree v) ≤ 1) ∨ EvP G
    · exact cater V G ht hn yes
    push Not at yes
    exact general V G ht hn (show 2 ≤ fC (fun v => G.degree v = 2) by omega) yes.1 (not_le.mpr yes.2.1) yes.2.2
  have s1 (a : A2) (b : B51') : B51 := by
    intro V ft de G da hc ht hd nr hn nc nu nl ns ng nb
    by_cases cp : CpF G
    · exact a V G cp
    exact b V G hc ht hd nr hn nc nu nl ns ng nb cp
  have s2 (a : A2) (b : B52') : B52 := by
    intro V ft de G da hc ht nr nm hd hn he hb n1 n2 n3 n4 n5 n6 n7 nb ng nc
    by_cases cp : CpF G
    · exact a V G cp
    exact b V G hc ht nr nm hd hn he hb n1 n2 n3 n4 n5 n6 n7 nb ng nc cp
  have full (a : A1) (b : B61) (c : B51) (d : B52) : B0 := by
    refine w5.2.2.1 ⟨cycle,corona,c,d,?_⟩
    intro V ft de G da ht hn _ _ _ _ _ _
    exact tree a b V G ht hn
  refine ⟨treeOrder, fun h => tree h.1 h.2, ⟨fun h => s1 h.1 h.2, fun h => s2 h.1 h.2⟩,
    ⟨fun h => full h.1 h.2.1 h.2.2.1 h.2.2.2, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a,u,b,c,d⟩
    exact full a b (s1 u c) (s2 u d)
  · intro f V ft de G da ht hn _ _ _ _ _ _
    exact f V G ht (show 3 ≤ nV V by omega)
  · intro f V ft de G da ht hn _ _ _ _ _ _
    exact f V G ht.connected (show 3 ≤ nV V by omega)
  · intro f V ft de G da hc ht hd nr hn nc nu nl ns ng nb _
    exact f V G hc ht hd nr hn nc nu nl ns ng nb
  · intro f V ft de G da hc ht nr nm hd hn he hb n1 n2 n3 n4 n5 n6 n7 nb ng nc _
    exact f V G hc ht nr nm hd hn he hb n1 n2 n3 n4 n5 n6 n7 nb ng nc
