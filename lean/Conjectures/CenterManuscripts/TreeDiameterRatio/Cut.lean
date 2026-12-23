import Conjectures.CenterManuscripts.TreeDiameterRatio.Rooted

/- Mathematics from Ziyu Neroli, The parity of the diameter of unlabelled trees, Dec 2026. -/

open SimpleGraph

namespace TreeRatio
noncomputable section

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {a b : V}

def half (G : SimpleGraph V) (a b : V) : Set V :=
  {x | G.dist b x = G.dist a x + 1}

def pole (e : G.Adj a b) : half G a b :=
  ⟨a, by change G.dist b a = G.dist a a + 1; simp [dist_eq_one_iff_adj.mpr e.symm]⟩

theorem half_step (ht : G.IsTree) (e : G.Adj a b) {x y : V}
    (hx : x ∈ half G a b) (xy : G.Adj x y) (hy : G.dist x a = G.dist y a + 1) :
    y ∈ half G a b := by
  change G.dist b x = G.dist a x + 1 at hx
  have h := ht.connected.dist_triangle (u := b) (v := y) (w := x)
  rw [dist_eq_one_iff_adj.mpr xy.symm] at h
  rw [dist_comm (u := x), dist_comm (u := y)] at hy
  exact (side ht e y).resolve_left (by omega)

theorem half_path (ht : G.IsTree) (e : G.Adj a b) (x : half G a b) :
    ∃ p : (G.induce (half G a b)).Walk x (pole e), p.length = G.dist x.val a := by
  by_cases h : x.val = a
  · have he : x = pole e := Subtype.ext h
    subst x
    exact ⟨.nil, by simp [pole]⟩
  obtain ⟨y, hy, he⟩ := step ht.connected h
  let z : half G a b := ⟨y, half_step ht e x.property hy he⟩
  obtain ⟨p, hp⟩ := half_path ht e z
  refine ⟨p.cons (show (G.induce (half G a b)).Adj x z from hy), ?_⟩
  rw [Walk.length_cons, hp, he]
termination_by G.dist x.val a
decreasing_by omega

theorem half_tree (ht : G.IsTree) (e : G.Adj a b) : (G.induce (half G a b)).IsTree := by
  refine ⟨(G.induce _).connected_iff_exists_forall_reachable.mpr ⟨pole e, fun x => ?_⟩,
    ht.isAcyclic.induce _⟩
  obtain ⟨p, _⟩ := half_path ht e x
  exact p.reachable.symm

theorem half_dist (ht : G.IsTree) (e : G.Adj a b) (x : half G a b) :
    (G.induce (half G a b)).dist (pole e) x = G.dist a x.val := by
  rw [dist_comm, dist_comm (G := G)]
  obtain ⟨p, hp⟩ := half_path ht e x
  refine le_antisymm ((dist_le p).trans hp.le) ?_
  let f : G.induce (half G a b) →g G := ⟨Subtype.val, fun h => h⟩
  exact f.dist_le ((half_tree ht e).connected x (pole e))

theorem cross_adj (ht : G.IsTree) (e : G.Adj a b) (x : half G a b) (y : half G b a) :
    G.Adj x.val y.val ↔ x.val = a ∧ y.val = b := by
  constructor
  · intro h
    have d := across ht e.symm x.property y.property
    rw [dist_eq_one_iff_adj.mpr h] at d
    exact ⟨(ht.connected.dist_eq_zero_iff.mp (show G.dist a x.val = 0 by omega)).symm,
      (ht.connected.dist_eq_zero_iff.mp (show G.dist b y.val = 0 by omega)).symm⟩
  · rintro ⟨hx, hy⟩
    rwa [hx, hy]

variable [Finite V] [Finite W]

def branch (ht : G.IsTree) (e : G.Adj a b) := encode (half_tree ht e) (pole e)

theorem branch_le (ht : G.IsTree) (e : G.Adj a b) (k : ℕ) :
    height (branch ht e) ≤ k ↔ ∀ x ∈ half G a b, G.dist a x ≤ k := by
  unfold branch
  rw [height_encode_le]
  simp only [half_dist ht e, Subtype.forall]

theorem branch_iso (ht : G.IsTree) (e : G.Adj a b) (f : G ≃g H) :
    branch ht e = branch (f.isTree_iff.mp ht) (f.map_adj_iff.mpr e) := by
  have hf : Set.BijOn f (half G a b) (half H (f a) (f b)) := by
    have h (x : V) : f x ∈ half H (f a) (f b) ↔ x ∈ half G a b := by
      change H.dist (f b) (f x) = H.dist (f a) (f x) + 1 ↔ G.dist b x = G.dist a x + 1
      rw [f.dist_eq, f.dist_eq]
    refine ⟨fun x => (h x).mpr, f.injective.injOn, ?_⟩
    intro y hy
    obtain ⟨x, rfl⟩ := f.surjective y
    exact ⟨x, (h x).mp hy, rfl⟩
  exact encode_eq.mpr ⟨f.induce hf, Subtype.ext rfl⟩

def pieces (ht : G.IsTree) (e : G.Adj a b) : (half G a b ⊕ half G b a) ≃ V :=
  Equiv.ofBijective (Sum.elim Subtype.val Subtype.val) (by
    constructor
    · rintro (x|x) (y|y) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · change x.val = y.val at h
        have hx : G.dist b x.val = G.dist a x.val + 1 := x.property
        have hy : G.dist a y.val = G.dist b y.val + 1 := y.property
        rw [h] at hx
        omega
      · change x.val = y.val at h
        have hx : G.dist a x.val = G.dist b x.val + 1 := x.property
        have hy : G.dist b y.val = G.dist a y.val + 1 := y.property
        rw [h] at hx
        omega
      · exact congrArg Sum.inr (Subtype.ext h)
    · intro x
      rcases side ht e x with h | h
      · exact ⟨Sum.inr ⟨x,h⟩, rfl⟩
      · exact ⟨Sum.inl ⟨x,h⟩, rfl⟩)

theorem branch_order (ht : G.IsTree) (e : G.Adj a b) :
    order (branch ht e) + order (branch ht e.symm) = Nat.card V := by
  unfold branch
  rw [order_encode, order_encode, ← Nat.card_sum]
  exact Nat.card_congr (pieces ht e)

omit [Finite V] in
theorem cross_pole (ht : G.IsTree) (e : G.Adj a b) (x : half G a b) (y : half G b a) :
    G.Adj x.val y.val ↔ x = pole e ∧ y = pole e.symm := by
  rw [cross_adj ht e, Subtype.ext_iff, Subtype.ext_iff]
  rfl

theorem recover_edge (ht : G.IsTree) (e : G.Adj a b) (hu : H.IsTree)
    {c d : W} (g : H.Adj c d)
    (hl : branch ht e = branch hu g) (hr : branch ht e.symm = branch hu g.symm) :
    ∃ f : G ≃g H, f a = c ∧ f b = d := by
  obtain ⟨l, el⟩ := encode_eq.mp hl
  obtain ⟨r, er⟩ := encode_eq.mp hr
  let u := pieces ht e
  let v := pieces hu g
  let h := u.symm.trans ((Equiv.sumCongr l.toEquiv r.toEquiv).trans v)
  have left (x : half G a b) : h x.val = (l x).val := by
    change h (u (.inl x)) = _
    unfold h
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  have right (x : half G b a) : h x.val = (r x).val := by
    change h (u (.inr x)) = _
    unfold h
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  have cross (x : half G a b) (y : half G b a) :
      H.Adj (h x.val) (h y.val) ↔ G.Adj x.val y.val := by
    rw [left, right, cross_pole hu g, cross_pole ht e, ← el, ← er,
      l.injective.eq_iff, r.injective.eq_iff]
  have rel : ∀ x y, H.Adj (h x) (h y) ↔ G.Adj x y := by
    intro x y
    obtain ⟨x|x, rfl⟩ := u.surjective x <;> obtain ⟨y|y, rfl⟩ := u.surjective y
    · change H.Adj (h x.val) (h y.val) ↔ G.Adj x.val y.val
      rw [left, left]
      exact l.map_adj_iff
    · exact cross x y
    · rw [adj_comm, adj_comm (G := G)]
      exact cross y x
    · change H.Adj (h x.val) (h y.val) ↔ G.Adj x.val y.val
      rw [right, right]
      exact r.map_adj_iff
  refine ⟨⟨h, fun {x y} => rel x y⟩, ?_, ?_⟩
  · exact (left (pole e)).trans (congrArg Subtype.val el)
  · exact (right (pole e.symm)).trans (congrArg Subtype.val er)

end
end TreeRatio
