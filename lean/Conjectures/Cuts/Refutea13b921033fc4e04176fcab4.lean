import Mathlib

namespace HajosWalk

variable {V : Type*} {G : SimpleGraph V} {x y : V}

theorem first_or_interior (P : G.Walk x y) (hne : x ≠ y) :
    G.Adj x y ∨ ∃ z, G.Adj x z ∧ z ∈ P.support.tail.dropLast := by
  cases P with
  | nil => exact (hne rfl).elim
  | cons h p =>
    cases p with
    | nil => exact Or.inl h
    | cons h' q =>
      right
      exact ⟨_, h, by simp [List.dropLast_cons_of_ne_nil]⟩

theorem first_interior (P : G.Walk x y) (hne : x ≠ y) (hnot : ¬ G.Adj x y) :
    ∃ z, G.Adj x z ∧ z ∈ P.support.tail.dropLast :=
  (first_or_interior P hne).resolve_left hnot

private theorem tail_dropLast_comm {α : Type*} (xs : List α) :
    xs.dropLast.tail = xs.tail.dropLast := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    cases xs with
    | nil => rfl
    | cons y ys => simp

theorem last_interior (P : G.Walk x y) (hne : x ≠ y) (hnot : ¬ G.Adj x y) :
    ∃ z, G.Adj y z ∧ z ∈ P.support.tail.dropLast := by
  obtain ⟨z, hyz, hz⟩ := first_interior P.reverse hne.symm (fun h => hnot h.symm)
  exact ⟨z, hyz, by simpa [SimpleGraph.Walk.support_reverse, List.tail_reverse,
    List.dropLast_reverse, tail_dropLast_comm] using hz⟩

end HajosWalk

namespace HajosBranch

private lemma ordered_injective {α : Type*} : Function.Injective (fun p : α × α => Sym2.mk p) := by
  intro x y h
  rcases Sym2.eq_iff.mp (congrFun h x) with h | h
  · exact h.1
  · exact h.2

theorem adj_of_degree_le_four {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : Fin 5 → V)
    (P : ∀ a b : Fin 5, a ≠ b → G.Walk (f a) (f b)) (hf : Function.Injective f)
    (hbranch : ∀ a b h z, z ∈ (P a b h).support.tail.dropLast → z ∉ Set.range f)
    (hsep : ∀ a b h c d k, Sym2.mk (a,b) ≠ Sym2.mk (c,d) →
      ∀ z, z ∈ (P a b h).support.tail.dropLast → z ∉ (P c d k).support.tail.dropLast)
    {u v : Fin 5} (huv : u ≠ v) (hdeg : G.degree (f u) ≤ 4) : G.Adj (f u) (f v) := by
  classical
  by_contra hnot
  let arc (j : Fin 5) : Fin 5 × Fin 5 := if j = u then (v,u) else (u,j)
  have hne (j : Fin 5) : (arc j).1 ≠ (arc j).2 := by
    by_cases h : j = u
    · simpa [arc,h] using huv.symm
    · simpa [arc,h] using Ne.symm h
  let interior (t : Fin 5 × Fin 5) : List V :=
    if h : t.1 ≠ t.2 then (P t.1 t.2 h).support.tail.dropLast else []
  let I (j : Fin 5) := interior (arc j)
  have hI (j : Fin 5) : I j = (P (arc j).1 (arc j).2 (hne j)).support.tail.dropLast :=
    dite_eq_left (hne j)
  have harc : Function.Injective arc := by
    intro j k h
    by_cases hj : j=u <;> by_cases hk : k=u <;> simp_all [arc]
  have exists_neighbor (j : Fin 5) : ∃ z, G.Adj (f u) z ∧ (z = f j ∨ z ∈ I j) := by
    by_cases h : j = u
    · subst j
      have hh : ¬ G.Adj (f v) (f u) := fun a => hnot a.symm
      obtain ⟨z,hz,hmem⟩ := HajosWalk.last_interior (P v u huv.symm) (hf.ne huv.symm) hh
      have ha : arc u = (v,u) := ite_eq_left rfl
      have hl : interior (v,u) = (P v u huv.symm).support.tail.dropLast := dite_eq_left huv.symm
      refine ⟨z,hz,Or.inr ?_⟩
      change z ∈ interior (arc u)
      rw [ha,hl]
      exact hmem
    · by_cases hadj : G.Adj (f u) (f j)
      · exact ⟨_,hadj,Or.inl rfl⟩
      · obtain ⟨z,hz,hmem⟩ := HajosWalk.first_interior (P u j (Ne.symm h)) (hf.ne (Ne.symm h)) hadj
        have ha : arc j = (u,j) := ite_eq_right h
        have hl : interior (u,j) = (P u j (Ne.symm h)).support.tail.dropLast := dite_eq_left (Ne.symm h)
        refine ⟨z,hz,Or.inr ?_⟩
        change z ∈ interior (arc j)
        rw [ha,hl]
        exact hmem
  choose w hw hs using exists_neighbor
  have hi (j : Fin 5) {z : V} (hz : z ∈ I j) : z ∉ Set.range f :=
    hbranch _ _ _ _ ((hI j) ▸ hz)
  have hinj : Function.Injective w := by
    intro j k heq
    by_contra hneq
    rcases hs j with hj | hj <;> rcases hs k with hk | hk
    · exact hneq (hf (hj.symm.trans (heq.trans hk)))
    · exact hi k hk ⟨j,hj.symm.trans heq⟩
    · exact hi j hj ⟨k,hk.symm.trans heq.symm⟩
    · have hpair : Sym2.mk (arc j) ≠ Sym2.mk (arc k) := fun h => hneq (harc (ordered_injective h))
      exact hsep _ _ _ _ _ _ hpair _ ((hI j) ▸ hj) ((hI k) ▸ (heq ▸ hk))
  have hsub : Finset.univ.image w ⊆ G.neighborFinset (f u) := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    exact (G.mem_neighborFinset _ _).mpr (hw j)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
  exact (show ¬ 5 ≤ G.degree (f u) by omega) hcard

end HajosBranch

namespace KingTy.Hajos

def edge (a b : Fin 9) : Prop :=
  (a < b ∧ b ≤ 4 ∧ b ≠ 1) ∨ (a = 0 ∧ 6 ≤ b) ∨ (5 ≤ a ∧ a < b) ∨ (a = 1 ∧ b = 5)
instance : DecidableRel edge := fun i j => by unfold edge; infer_instance

def G : SimpleGraph (Fin 9) := SimpleGraph.fromRel edge
instance : DecidableRel G.Adj := by unfold G; infer_instance

private theorem four_colors : ∀ a b c d e : Fin 4,
    a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e → a = b := by
  decide +kernel

theorem chromatic : 5 ≤ G.chromaticNumber := by
  apply SimpleGraph.le_chromaticNumber_iff_colorable.mpr
  intro m hm
  by_contra! hl
  obtain ⟨C⟩ := SimpleGraph.Colorable.mono (by omega : m ≤ 4) hm
  have eqL : C 0 = C 1 := by
    apply four_colors (C 0) (C 1) (C 2) (C 3) (C 4) <;> exact C.valid (by decide)
  have eqR : C 0 = C 5 := by
    apply four_colors (C 0) (C 5) (C 6) (C 7) (C 8) <;> exact C.valid (by decide)
  exact C.valid (show G.Adj 1 5 by decide) (eqL.symm.trans eqR)

theorem degree_bound : ∀ v : Fin 9, v ≠ 0 → G.degree v ≤ 4 := by
  decide +kernel

private theorem no_five : ∀ a b : Fin 9, G.Adj a b →
    ∀ c, G.Adj a c → G.Adj b c →
    ∀ d, G.Adj a d → G.Adj b d → G.Adj c d →
    ∀ e, G.Adj a e → G.Adj b e → G.Adj c e → G.Adj d e → False := by
  decide +kernel

theorem no_clique (f : Fin 5 → Fin 9) : ¬ (∀ i j, i ≠ j → G.Adj (f i) (f j)) := by
  intro h
  apply no_five (f 0) (f 1) (h 0 1 (by decide)) (f 2) (h 0 2 (by decide)) (h 1 2 (by decide))
    (f 3) (h 0 3 (by decide)) (h 1 3 (by decide)) (h 2 3 (by decide)) (f 4)
    (h 0 4 (by decide)) (h 1 4 (by decide)) (h 2 4 (by decide)) (h 3 4 (by decide))

end KingTy.Hajos

theorem Conjectures.Cuts.Refutea13b921033fc4e04176fcab4 : ¬ (by
  classical
  exact
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ), k = 5 ∨ k = 6 → (k : ℕ∞) ≤ G.chromaticNumber →
     let H := SimpleGraph.completeGraph (Fin k)
     ∃ (f : Fin k → V) (P : ∀ u v, H.Adj u v → G.Walk (f u) (f v)),
      Function.Injective f ∧ (∀ u v h, (P u v h).IsPath) ∧
      (∀ u v h x, x ∈ (P u v h).support.tail.dropLast → x ∉ Set.range f) ∧
      ∀ a b h c d j, Sym2.mk (a,b) ≠ Sym2.mk (c,d) → ∀ x, x ∈ (P a b h).support.tail.dropLast → x ∉ (P c d j).support.tail.dropLast) := by
  classical
  intro conjecture
  obtain ⟨f, P, hf, _hpath, hbranch, hsep⟩ :=
    conjecture (Fin 9) KingTy.Hajos.G 5 (Or.inl rfl) KingTy.Hajos.chromatic
  apply KingTy.Hajos.no_clique f
  intro i j hij
  by_cases hi : f i = 0
  · have hj : f j ≠ 0 := by
      intro hj
      exact hij (hf (hi.trans hj.symm))
    exact (HajosBranch.adj_of_degree_le_four KingTy.Hajos.G f P hf hbranch hsep
      (Ne.symm hij) (KingTy.Hajos.degree_bound _ hj)).symm
  · exact HajosBranch.adj_of_degree_le_four KingTy.Hajos.G f P hf hbranch hsep
      hij (KingTy.Hajos.degree_bound _ hi)
