import Conjectures.CenterManuscripts.TreeDiameterRatio.Center
import Mathlib.SetTheory.Cardinal.NatCard

/- Mathematics from Ziyu Neroli, The parity of the diameter of unlabelled trees, Dec 2026. -/

open SimpleGraph

namespace TreeRatio
noncomputable section

structure Pointed where
  n : ℕ
  graph : SimpleGraph (Fin n)
  tree : graph.IsTree
  root : Fin n

def rootRel : Setoid Pointed where
  r p q := ∃ e : p.graph ≃g q.graph, e p.root = q.root
  iseqv := by
    constructor
    · intro p; exact ⟨Iso.refl, rfl⟩
    · rintro p q ⟨e, he⟩
      exact ⟨e.symm, by rw [← he]; exact e.symm_apply_apply _⟩
    · rintro p q r ⟨e, he⟩ ⟨f, hf⟩
      exact ⟨e.trans f, by change f (e p.root) = _; rw [he, hf]⟩

abbrev Root := Quotient rootRel

def Pointed.code (p : Pointed) : Root := Quotient.mk rootRel p

def order (r : Root) : ℕ := r.out.n

def height (r : Root) : ℕ := (r.out.graph.eccent r.out.root).toNat

variable {V W : Type} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}

def encode (ht : G.IsTree) (x : V) : Root :=
  let e := Finite.equivFin V
  Pointed.code ⟨Nat.card V, G.map e, (Iso.map e G).isTree_iff.mp ht, e x⟩

theorem encode_eq {ht : G.IsTree} {hs : H.IsTree} {x : V} {y : W} :
    encode ht x = encode hs y ↔ ∃ f : G ≃g H, f x = y := by
  let e := Iso.map (Finite.equivFin V) G
  let g := Iso.map (Finite.equivFin W) H
  constructor
  · intro h
    obtain ⟨f, hf⟩ := Quotient.exact h
    change f (e x) = g y at hf
    exact ⟨(e.trans f).trans g.symm, by
      change g.symm (f (e x)) = y
      rw [hf, g.symm_apply_apply]⟩
  · rintro ⟨f, hf⟩
    apply Quotient.sound
    refine ⟨(e.symm.trans f).trans g, ?_⟩
    change g (f (e.symm (e x))) = g y
    rw [e.symm_apply_apply, hf]

theorem encode_pointed (p : Pointed) : encode p.tree p.root = p.code := by
  apply Quotient.sound
  let f := Iso.map (Finite.equivFin (Fin p.n)) p.graph
  exact ⟨f.symm, f.symm_apply_apply _⟩

theorem encode_out (r : Root) : encode r.out.tree r.out.root = r := by
  rw [encode_pointed]
  exact Quotient.out_eq _

theorem represents {ht : G.IsTree} {x : V} {r : Root} :
    encode ht x = r ↔ ∃ e : G ≃g r.out.graph, e x = r.out.root := by
  rw [← encode_eq (hs := r.out.tree), encode_out]

theorem order_encode (ht : G.IsTree) (x : V) : order (encode ht x) = Nat.card V := by
  obtain ⟨e, _⟩ := (represents (ht := ht) (x := x)).mp rfl
  simpa [order] using (Nat.card_congr e.toEquiv).symm

theorem order_pos (r : Root) : 0 < order r := Fin.pos r.out.root

theorem height_le (r : Root) (k : ℕ) :
    height r ≤ k ↔ ∀ y, r.out.graph.dist r.out.root y ≤ k := by
  rw [← ecc_le r.out.tree.connected]
  obtain ⟨z, hz⟩ := r.out.graph.exists_edist_eq_eccent_of_finite r.out.root
  rw [← (r.out.tree.connected _ _).coe_dist_eq_edist] at hz
  unfold height
  rw [← hz, ENat.toNat_natCast, Nat.cast_le]

theorem height_encode_le (ht : G.IsTree) (x : V) (k : ℕ) :
    height (encode ht x) ≤ k ↔ ∀ y, G.dist x y ≤ k := by
  rw [height_le]
  obtain ⟨e, he⟩ := (represents (ht := ht) (x := x)).mp rfl
  rw [← he]
  constructor
  · intro h y
    rw [← e.dist_eq]
    exact h _
  · intro h y
    obtain ⟨z, rfl⟩ := e.surjective y
    rw [e.dist_eq]
    exact h z

theorem height_encode_eq (ht : G.IsTree) (x : V) {k : ℕ}
    (hu : ∀ y, G.dist x y ≤ k) (hl : ∃ y, G.dist x y = k) :
    height (encode ht x) = k := by
  obtain ⟨y, hy⟩ := hl
  exact le_antisymm ((height_encode_le ht x k).mpr hu)
    (hy ▸ (height_encode_le ht x _).mp le_rfl y)

theorem finite_order (n : ℕ) : Set.Finite {r : Root | order r = n} := by
  let D := {p : SimpleGraph (Fin n) × Fin n // p.1.IsTree}
  let f := fun p : D => encode p.property p.val.2
  refine (Set.finite_range f).subset ?_
  intro r hr
  change r.out.n = n at hr
  let e := Iso.map (finCongr hr) r.out.graph
  have h := e.isTree_iff.mp r.out.tree
  refine ⟨⟨⟨_, e r.out.root⟩, h⟩, ?_⟩
  exact represents.mpr ⟨e.symm, e.symm_apply_apply _⟩

def rooted (n : ℕ) (P : ℕ → Prop) := {r : Root | order r = n ∧ P (height r)}

theorem finite_rooted (n : ℕ) (P : ℕ → Prop) : (rooted n P).Finite :=
  (finite_order n).subset fun _ h => h.1

def rn (n : ℕ) := Nat.card {r : Root | order r = n}

def diameterClasses (n : ℕ) (P : ℕ → Prop) :=
  {s : Set (SimpleGraph (Fin n)) | ∃ G : SimpleGraph (Fin n),
    G.IsTree ∧ P G.diam ∧ s = orbit G}

theorem root_at_end (n : ℕ) (P : ℕ → Prop) :
    Nat.card (diameterClasses n P) ≤ Nat.card (rooted n P) := by
  have chooseRoot (s : diameterClasses n P) :
      ∃ r : rooted n P, ∃ (G : SimpleGraph (Fin n)) (ht : G.IsTree) (x : Fin n),
        s.val = orbit G ∧ r.val = encode ht x := by
    obtain ⟨G, ht, hp, he⟩ := s.property
    have := ht.connected.nonempty
    obtain ⟨a, b, hab⟩ := G.exists_dist_eq_diam
    have heq := height_encode_eq ht a (bound ht a) ⟨b, hab⟩
    exact ⟨⟨encode ht a, by simp [order_encode], heq.symm ▸ hp⟩, G, ht, a, he, rfl⟩
  choose f hf using chooseRoot
  have : Finite (rooted n P) := (finite_rooted n P).to_subtype
  apply Nat.card_le_card_of_injective f
  intro s t h
  obtain ⟨G, ht, a, hs, ha⟩ := hf s
  obtain ⟨H, hu, b, ht', hb⟩ := hf t
  have eq : encode ht a = encode hu b := by rw [← ha, ← hb, h]
  obtain ⟨e, _⟩ := encode_eq.mp eq
  exact Subtype.ext (hs.trans ((orbit_eq_iff.mpr ⟨e⟩).trans ht'.symm))

end
end TreeRatio
