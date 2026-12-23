import Conjectures.CenterManuscripts.TreeDiameterRatio.Join

/- Mathematics from Ziyu Neroli, The parity of the diameter of unlabelled trees, Dec 2026. -/

open SimpleGraph Finset

namespace TreeRatio
noncomputable section

variable {V W : Type} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W} {a b : V}

def collect {X : Type} [Finite X] (f : X → Root) : Multiset Root :=
  let _ := Fintype.ofFinite X
  univ.val.map f

theorem collect_eq {f : V → Root} {g : W → Root} (e : V ≃ W)
    (he : ∀ x, f x = g (e x)) : collect f = collect g := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  change univ.val.map f = univ.val.map g
  rw [← Multiset.map_univ_val_equiv e, Multiset.map_map]
  exact congrArg (fun k : V → Root => univ.val.map k) (funext he)

theorem collect_option (f : Option V → Root) :
    collect f = f none ::ₘ collect (fun x => f (some x)) := by
  let _ := Fintype.ofFinite V
  have h : collect f = (univ : Finset (Option V)).val.map f := by
    unfold collect
    congr
    exact Subsingleton.elim _ _
  rw [h]
  change (none ::ₘ ((univ : Finset V).val.map some)).map f = _
  rw [Multiset.map_cons, Multiset.map_map]
  rfl

def limbs (ht : G.IsTree) (a : V) : Multiset Root :=
  collect (fun x : G.neighborSet a => branch ht (Adj.symm x.property))

def children (r : Root) := limbs r.out.tree r.out.root

theorem limbs_iso (ht : G.IsTree) (f : G ≃g H) (a : V) :
    limbs ht a = limbs (f.isTree_iff.mp ht) (f a) := by
  apply collect_eq (f.mapNeighborSet a)
  intro x
  exact branch_iso ht (Adj.symm x.property) f

theorem children_encode (ht : G.IsTree) (x : V) : children (encode ht x) = limbs ht x := by
  obtain ⟨e, he⟩ := (represents (ht := ht) (x := x)).mp rfl
  rw [limbs_iso ht e x, he]
  rfl

theorem mem_limbs (ht : G.IsTree) (a : V) (p : Root) :
    p ∈ limbs ht a ↔ ∃ b, ∃ e : G.Adj a b, p = branch ht e.symm := by
  let _ := Fintype.ofFinite (G.neighborSet a)
  unfold limbs collect
  rw [Multiset.mem_map]
  constructor
  · rintro ⟨x, _, h⟩
    exact ⟨x.val, x.property, h.symm⟩
  · rintro ⟨b, e, rfl⟩
    exact ⟨⟨b,e⟩, mem_univ_val _, rfl⟩

omit [Finite V] in
theorem sibling {c : V} (ht : G.IsTree) (e : G.Adj a b) (f : G.Adj a c) (hne : b ≠ c)
    {x : V} (hx : x ∈ half G c a) : x ∈ half G a b :=
  (side ht e x).resolve_left fun h => hne (unique_step ht e f h hx)

omit [Finite V] in
theorem sibling_root {c : V} (ht : G.IsTree) (e : G.Adj a b) (f : G.Adj a c) (hne : b ≠ c) :
    c ∈ half G a b := sibling ht e f hne (pole f.symm).property

theorem sibling_code (ht : G.IsTree) (e : G.Adj a b) {c : half G a b}
    (f : (G.induce (half G a b)).Adj (pole e) c) :
    branch (half_tree ht e) f.symm = branch ht (show G.Adj a c.val from f).symm := by
  let J := G.induce (half G a b)
  have ac : G.Adj a c.val := f
  have ne : b ≠ c.val := by
    have h : G.dist b c.val = G.dist a c.val + 1 := c.property
    intro he
    rw [← he, dist_self] at h
    omega
  let g : G.induce (half G c.val a) ↪g J :=
    ⟨⟨fun x => ⟨x.val, sibling ht e ac ne x.property⟩,
      fun _ _ h => Subtype.ext (congrArg (fun y : half G a b => y.val) h)⟩, Iff.rfl⟩
  apply branch_image (half_tree ht e) f.symm (half_tree ht ac.symm)
    (pole ac.symm) g (Subtype.ext rfl)
  · intro x h
    have hx : G.dist a x.val = G.dist c.val x.val + 1 := x.property
    have eq : x.val = a := congrArg Subtype.val h
    rw [eq, dist_self] at hx
    omega
  · intro x hx
    let i : J →g G := ⟨Subtype.val, fun h => h⟩
    have h : J.dist (pole e) x = J.dist c x + 1 := hx
    rw [half_dist ht e] at h
    have hd : G.dist c.val x.val ≤ J.dist c x :=
      i.dist_le ((half_tree ht e).connected c x)
    have hcx : x.val ∈ half G c.val a := (side ht ac x.val).resolve_right (by omega)
    exact ⟨⟨x.val, hcx⟩, Subtype.ext rfl⟩

theorem peel (ht : G.IsTree) (e : G.Adj a b) :
    children (encode ht a) = branch ht e.symm ::ₘ children (branch ht e) := by
  unfold branch
  rw [children_encode, children_encode]
  let J := G.induce (half G a b)
  let S := J.neighborSet (pole e)
  let f : Option S → G.neighborSet a
    | none => ⟨b,e⟩
    | some x => ⟨x.val.val, x.property⟩
  have ne (x : S) : b ≠ x.val.val := by
    have h : G.dist b x.val.val = G.dist a x.val.val + 1 := x.val.property
    intro he
    rw [← he, dist_self] at h
    omega
  have bij : Function.Bijective f := by
    constructor
    · rintro (_|x) (_|y) h
      · rfl
      · exact (ne y (congrArg Subtype.val h)).elim
      · exact (ne x (congrArg Subtype.val h.symm)).elim
      · exact congrArg some (Subtype.ext (Subtype.ext (congrArg (fun y : G.neighborSet a => y.val) h)))
    · rintro ⟨x,hx⟩
      by_cases he : b = x
      · exact ⟨none, Subtype.ext he⟩
      exact ⟨some ⟨⟨x, sibling_root ht e hx he⟩, hx⟩, rfl⟩
  let v := fun x : G.neighborSet a => branch ht (Adj.symm x.property)
  have h : collect (v ∘ f) = collect v := collect_eq (Equiv.ofBijective f bij) (fun _ => rfl)
  change collect v = _
  rw [← h, collect_option]
  congr 1
  apply collect_eq (Equiv.refl S)
  intro x
  exact (sibling_code ht e (c := x.val) x.property).symm

def sprout (p q : Root) : Root :=
  encode (glue_tree q.out.tree p.out.tree q.out.root p.out.root) (Sum.inl q.out.root)

theorem sprout_spec (ht : G.IsTree) (e : G.Adj a b) :
    encode ht a = sprout (branch ht e.symm) (branch ht e) := by
  let p := branch ht e.symm
  let q := branch ht e
  have j := joins q.out.tree p.out.tree q.out.root p.out.root
  rw [encode_out, encode_out] at j
  obtain ⟨f,hf,_⟩ := recover_edge ht e (glue_tree q.out.tree p.out.tree q.out.root p.out.root)
    (link _ _ _ _) j.1.symm j.2.symm
  exact encode_eq.mpr ⟨f,hf⟩

theorem sprout_children (p q : Root) :
    children (sprout p q) = p ::ₘ children q := by
  have j := joins q.out.tree p.out.tree q.out.root p.out.root
  rw [encode_out, encode_out] at j
  unfold sprout
  rw [peel _ (link _ _ _ _), j.1, j.2]

theorem sprout_order (p q : Root) : order (sprout p q) = order p + order q := by
  unfold sprout
  rw [order_encode, Nat.card_sum, Nat.card_fin, Nat.card_fin, Nat.add_comm]
  rfl

theorem unroll {p r : Root} (h : p ∈ children r) :
    ∃ q, r = sprout p q := by
  obtain ⟨b, e, he⟩ := (mem_limbs r.out.tree r.out.root p).mp h
  exact ⟨branch r.out.tree e, by rw [he, ← sprout_spec, encode_out]⟩

def leaf : Root := encode (G := (⊥ : SimpleGraph Unit)) IsTree.of_subsingleton ()

theorem leaf_children : children leaf = 0 := by
  unfold leaf
  rw [children_encode, Multiset.eq_zero_iff_forall_notMem]
  intro p h
  obtain ⟨_, e, _⟩ := (mem_limbs _ _ _).mp h
  exact e

theorem childless {r : Root} (h : children r = 0) : r = leaf := by
  let G := r.out.graph
  let a := r.out.root
  have eq (x : Fin r.out.n) : a = x := by
    by_contra hn
    obtain ⟨b,e,_⟩ := step r.out.tree.connected hn
    have hm : branch r.out.tree e.symm ∈ children r :=
      (mem_limbs r.out.tree a _).mpr ⟨b,e,rfl⟩
    simp [h] at hm
  let f : Fin r.out.n ≃ Unit := ⟨fun _ => (), fun _ => a, eq, fun _ => rfl⟩
  rw [← encode_out r]
  refine encode_eq.mpr ⟨⟨f, ?_⟩, rfl⟩
  intro x y
  rw [← eq x, ← eq y]
  simp

theorem children_bijective : Function.Bijective children := by
  have ex (s : Multiset Root) : ∃! r, children r = s := by
    induction s using Multiset.induction_on with
    | empty => exact ⟨leaf, leaf_children, fun _ h => childless h⟩
    | @cons p s ih =>
      obtain ⟨q,hq,hu⟩ := ih
      refine ⟨sprout p q, by simp only [sprout_children, hq], ?_⟩
      intro r hr
      change children r = p ::ₘ s at hr
      obtain ⟨z,rfl⟩ := unroll (p := p) (r := r) (by rw [hr]; simp)
      rw [sprout_children, Multiset.cons_inj_right] at hr
      rw [hu z hr]
  exact ⟨fun x y h => (ex (children y)).unique h rfl, fun s => (ex s).exists⟩

def forestEquiv : Root ≃ Multiset Root := Equiv.ofBijective children children_bijective

end
end TreeRatio
