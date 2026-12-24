import Conjectures.Vizing.TargetDominationFourTwoCenterThreeHCore

/-!
The main result used here is Vz.two_center in the companion proof for the
three-h core. It applies directly even without an a priori bound on D.
We give the consequence in terms of a single edge. This also removes
the need to supply a remainder optimum. The edge-drop observation is
classical in this problem and is also used by the Vizing project's
OneEdgeDropAndPackingPairCompletion. The derivation here is self-contained.
-/
open Finset
open scoped Classical

namespace Vz

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

/-- It suffices that adding one edge across disjoint closed neighborhoods
allows a dominating set with at most three vertices. -/
theorem distant_drop {h : ℕ} {D : Finset (V × W)} {x y : V}
    (large : MinD G univ 4) (base : MinD H univ h)
    (dom : Cov (G.boxProd H) D univ)
    (sep : Disjoint (Hood G x) (Hood G y))
    (drop : ∃ S : Finset V, S.card ≤ 3 ∧ Cov (G ⊔ SimpleGraph.edge x y) S univ) :
    4*h ≤ D.card := by
  obtain ⟨S,size,cs⟩ := drop
  let R := univ \ (Hood G x ∪ Hood G y)
  have low (T : Finset V) (a : Cov G T R) : 2 ≤ T.card := by
    have b : Cov G (insert x (insert y T)) univ := by
      intro v _
      by_cases u : v ∈ Hood G x
      · exact ⟨x,mem_insert_self ..,(mem_hood.mp u).symm⟩
      by_cases w : v ∈ Hood G y
      · exact ⟨y,mem_insert_of_mem (mem_insert_self ..),(mem_hood.mp w).symm⟩
      have vr : v ∈ R := mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_union.mp h).elim u w⟩
      exact (a v vr).mono ((subset_insert ..).trans (subset_insert ..))
    have := large.le b
    have hx := card_insert_le x (insert y T)
    have hy := card_insert_le y T
    omega
  have touch : ∃ z ∈ S, z = x ∨ z = y := by
    by_contra no
    have bad : Cov G S univ := by
      intro v hv
      obtain ⟨z,hz,k⟩ := cs v hv
      refine ⟨z,hz,?_⟩
      rcases k with e|a
      · exact .inl e
      rcases (SimpleGraph.sup_adj ..).mp a with e|b
      · exact .inr e
      exact (no ⟨z,hz,((SimpleGraph.edge_adj ..).mp b).1.imp And.left And.left⟩).elim
    have := large.le bad
    omega
  obtain ⟨z,hz,member⟩ := touch
  have cr : Cov G (S.erase z) R := by
    intro v hv
    have avoid (u : V) (e : u = x ∨ u = y) : ¬ Near G u v := by
      intro a
      apply (mem_sdiff.mp hv).2
      rcases e with rfl|rfl
      · exact mem_union_left _ (mem_hood.mpr a.symm)
      · exact mem_union_right _ (mem_hood.mpr a.symm)
    obtain ⟨u,hu,k⟩ := cs v (mem_univ _)
    have a : Near G u v := by
      rcases k with e|b
      · exact .inl e
      rcases (SimpleGraph.sup_adj ..).mp b with e|d
      · exact .inr e
      exact (avoid v (((SimpleGraph.edge_adj ..).mp d).1.symm.imp And.right And.right) near_self).elim
    exact ⟨u,mem_erase.mpr ⟨fun eq => avoid z member (eq ▸ a),hu⟩,a⟩
  have ce : (S.erase z).card = 2 := by
    have := low _ cr
    have le := card_erase_of_mem hz
    omega
  exact two_center large base dom sep
    ⟨⟨_,ce,cr⟩,fun _ ⟨T,eq,a⟩ => eq ▸ low T a⟩

end Vz

theorem Conjectures.Vizing.TargetDominationFourTwoCenterCore : (by
  classical
  exact ∀ (V W : Type) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
      (G : SimpleGraph V) (H : SimpleGraph W),
    let cov : {A : Type} → SimpleGraph A → Finset A → Finset A → Prop :=
      fun {A} K S T => ∀ v ∈ T, ∃ u ∈ S, u = v ∨ K.Adj u v
    let minD : {A : Type} → SimpleGraph A → Finset A → ℕ → Prop :=
      fun {A} K T k => IsLeast {m : ℕ | ∃ S : Finset A, S.card = m ∧ cov K S T} k
    let N : {A : Type} → [Fintype A] → SimpleGraph A → A → Finset A :=
      fun {A} _ K v => Finset.univ.filter (fun u => u = v ∨ K.Adj u v)
    let pack : {A : Type} → SimpleGraph A → Finset A → Prop :=
      fun {A} K P => ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
        ¬ ∃ z : A, (u = z ∨ K.Adj u z) ∧ (v = z ∨ K.Adj v z)
    let crit : {A : Type} → [Fintype A] → SimpleGraph A → ℕ → Prop :=
      fun {A} _ K k => ∀ u v : A, u ≠ v → ¬ K.Adj u v →
        minD (K ⊔ SimpleGraph.edge u v) Finset.univ (k - 1)
    let fracLe : {A : Type} → [Fintype A] → SimpleGraph A → ℕ → Prop :=
      fun {A} _ K k => ∃ (a n : ℕ) (C : Fin n → Finset A), 0 < a ∧ n ≤ a * k ∧
        (∀ i, ∀ x ∈ C i, ∀ y ∈ C i, x ≠ y → K.Adj x y) ∧
        ∀ x : A, a ≤ (Finset.univ.filter (fun i => x ∈ C i)).card
    let hasQuot : SimpleGraph V → Prop :=
      fun K => ∃ (m : ℕ), m < Fintype.card V ∧
        ∃ (F : SimpleGraph (Fin m)) (f : V → Fin m),
          minD F Finset.univ 4 ∧ Function.Surjective f ∧
          ∀ X : Finset V, X.card < 4 → ∀ v : Fin m,
            (∀ x : V, f x = v → ∃ u ∈ X, u = x ∨ K.Adj u x) →
            ∃ u ∈ X.image f, u = v ∨ F.Adj u v
    let badRem : V → Prop := fun z =>
      let Tz : Finset V := N G z
      let Uz : Finset V := Finset.univ \ Tz
      let Wz : Finset V := Finset.univ.filter (fun w => ¬ cov G Tz {w})
      let petals : (Fin 3 → V) → Fin 3 → Finset V := fun a i =>
        Wz.filter (fun w => (w = a i ∨ G.Adj w (a i)) ∧
          ∀ j, (w = a j ∨ G.Adj w (a j)) → j = i)
      let rooted : Prop :=
        ∃ a : Fin 3 → V, (∀ i, a i ∈ Wz) ∧
          (∀ i j, i ≠ j → a i ≠ a j ∧ ¬ G.Adj (a i) (a j)) ∧
          ∀ u ∈ Uz, ∀ i j, cov G {u} (petals a i) → cov G {u} (petals a j) → i = j
      let petersen : Prop :=
        ∃ f : V → Finset (Fin 5), (∀ w ∈ Wz, (f w).card = 2) ∧
          (∀ u ∈ Wz, ∀ w ∈ Wz, f u = f w → u = w) ∧
          (∀ s : Finset (Fin 5), s.card = 2 → ∃ w ∈ Wz, f w = s) ∧
          (∀ u ∈ Wz, ∀ w ∈ Wz, (G.Adj u w ↔ Disjoint (f u) (f w)))
      (∀ S : Finset V, S ⊆ Uz → S.card ≤ 2 → ∃ w ∈ Wz, ¬ cov G S {w}) ∧
      (rooted ∨ petersen)
    ∀ (h : ℕ) (D : Finset (V × W)) (x y : V),
      minD G Finset.univ 4 → minD H Finset.univ h →
      cov (G.boxProd H) D Finset.univ →
      G.Connected → crit G 4 →
      (∀ P : Finset V, pack G P → P.card ≤ 2) →
      (∀ z : V, ¬ ((x = z ∨ G.Adj x z) ∧ (y = z ∨ G.Adj y z))) →
      let R : Finset V := Finset.univ \ (N G x ∪ N G y)
      minD G R 2 →
      (∀ r ∈ R, cov G (N G x) {r} ∨ cov G (N G y) {r}) →
      9 ≤ Fintype.card V → Fintype.card V ≠ 12 → Fintype.card V ≠ 13 →
      (∀ u : V, 4 ≤ (Finset.univ \ N G u).card) →
      ¬ fracLe G 4 → ¬ hasQuot G → (∀ z : V, ¬ badRem z) →
      H.Connected → crit H h → 4 ≤ h →
      (∀ Q : Finset W, pack H Q → Q.card + 2 ≤ h) →
      ¬ fracLe H h → 2 * h + 1 ≤ Fintype.card W →
      26 * h ≤ 9 * D.card →
      4 * h ≤ D.card) := by
  intro V W _ _ _ _ G H cov minD N pack crit fracLe hasQuot badRem
    h D x y hG hH dom _ edge _ sep
  repeat' intro
  have dis : Disjoint (Vz.Hood G x) (Vz.Hood G y) :=
    Finset.disjoint_left.mpr fun z a b =>
      sep z ⟨(Vz.mem_hood.mp a).symm,(Vz.mem_hood.mp b).symm⟩
  have ne : x ≠ y := fun e => sep y ⟨.inl e,.inl rfl⟩
  have na : ¬ G.Adj x y := fun e => sep y ⟨.inr e,.inl rfl⟩
  obtain ⟨S,size,cs⟩ := (edge x y ne na).1
  exact Vz.distant_drop hG hH dom dis ⟨S,le_of_eq size,cs⟩
