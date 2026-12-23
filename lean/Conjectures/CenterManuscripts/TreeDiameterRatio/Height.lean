import Conjectures.CenterManuscripts.TreeDiameterRatio.Branches

/- Mathematics from Ziyu Neroli, The parity of the diameter of unlabelled trees, Dec 2026. -/

open SimpleGraph

namespace TreeRatio
noncomputable section

variable {V : Type} [Finite V] {G : SimpleGraph V} {a b : V}

def span (r : Root) := r.out.graph.diam

theorem span_encode (ht : G.IsTree) (a : V) : span (encode ht a) = G.diam := by
  obtain ⟨f,_⟩ := (represents (ht := ht) (x := a)).mp rfl
  exact (diameter_iso ht f).symm

theorem depth (ht : G.IsTree) (e : G.Adj a b) :
    ∃ x ∈ half G a b, G.dist a x = height (branch ht e) := by
  by_cases h : height (branch ht e) = 0
  · exact ⟨a, (pole e).property, by simp [h]⟩
  have h' : ¬ height (branch ht e) ≤ height (branch ht e) - 1 := by omega
  rw [branch_le] at h'
  push Not at h'
  obtain ⟨x,hx,hx'⟩ := h'
  have := (branch_le ht e _).mp le_rfl x hx
  exact ⟨x, hx, by omega⟩

theorem height_cut (ht : G.IsTree) (e : G.Adj a b) :
    height (encode ht a) = max (height (branch ht e)) (height (branch ht e.symm)+1) := by
  apply le_antisymm
  · apply (height_encode_le _ _ _).mpr
    intro x
    rcases side ht e x with h | h
    · have := (branch_le ht e.symm _).mp le_rfl x h
      omega
    · have := (branch_le ht e _).mp le_rfl x h
      omega
  · apply max_le
    · exact (branch_le _ _ _).mpr fun x _ => (height_encode_le ht a _).mp le_rfl x
    obtain ⟨x,hx,he⟩ := depth ht e.symm
    change G.dist a x = G.dist b x + 1 at hx
    have := (height_encode_le ht a _).mp le_rfl x
    omega

theorem sprout_height (p q : Root) :
    height (sprout p q) = max (height q) (height p+1) := by
  have j := joins q.out.tree p.out.tree q.out.root p.out.root
  rw [encode_out, encode_out] at j
  unfold sprout
  rw [height_cut _ (link _ _ _ _), j.1, j.2]

theorem span_le (r : Root) : span r ≤ 2 * height r := by
  have ht := r.out.tree
  have := ht.connected.nonempty
  obtain ⟨a,b,he⟩ := r.out.graph.exists_dist_eq_diam
  have tr := ht.connected.dist_triangle (u := a) (v := r.out.root) (w := b)
  rw [dist_comm (u := a) (v := r.out.root)] at tr
  have h := (height_le r _).mp le_rfl
  have := h a
  have := h b
  unfold span
  omega

theorem span_cut (ht : G.IsTree) (e : G.Adj a b) :
    let A := height (branch ht e)
    let B := height (branch ht e.symm)
    A+B+1 ≤ G.diam ∧ G.diam ≤ max (A+B+1) (max (2*A) (2*B)) := by
  dsimp only
  constructor
  · obtain ⟨x,hx,ex⟩ := depth ht e
    obtain ⟨y,hy,ey⟩ := depth ht e.symm
    have h := bound ht x y
    rw [across ht e.symm hx hy, ex, ey] at h
    omega
  · have := ht.connected.nonempty
    obtain ⟨x,y,eq⟩ := G.exists_dist_eq_diam
    have h (c : V) : G.diam ≤ G.dist c x + G.dist c y := by
      rw [← eq, dist_comm (u := c) (v := x)]
      exact ht.connected.dist_triangle
    have h1 := h a
    have h2 := h b
    have la := (branch_le ht e _).mp le_rfl
    have lb := (branch_le ht e.symm _).mp le_rfl
    rcases side ht e x with hx | hx
    · have := lb x hx
      rcases side ht e y with hy | hy
      · have := lb y hy
        omega
      · have := la y hy
        omega
    · have := la x hx
      rcases side ht e y with hy | hy
      · have := lb y hy
        omega
      · have := la y hy
        omega

theorem sprout_span (p q : Root) :
    let A := height q
    let B := height p
    A+B+1 ≤ span (sprout p q) ∧ span (sprout p q) ≤ max (A+B+1) (max (2*A) (2*B)) := by
  have j := joins q.out.tree p.out.tree q.out.root p.out.root
  rw [encode_out, encode_out] at j
  have h := span_cut (glue_tree q.out.tree p.out.tree q.out.root p.out.root)
    (link _ _ _ _)
  dsimp only at h ⊢
  rw [j.1, j.2] at h
  unfold sprout
  rw [span_encode]
  exact h

theorem leaf_order : order leaf = 1 := by
  unfold leaf
  rw [order_encode]
  simp

theorem leaf_height : height leaf = 0 := by
  unfold leaf
  apply Nat.eq_zero_of_le_zero
  rw [height_encode_le]
  intro x
  cases x
  simp

theorem height_lt_order (r : Root) : height r < order r := by
  by_cases h : children r = 0
  · rw [childless h, leaf_height, leaf_order]
    decide
  obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero h
  obtain ⟨q, he⟩ := unroll hp
  have hq : order q < order r := by rw [he, sprout_order]; have := order_pos p; omega
  have hp' : order p < order r := by rw [he, sprout_order]; have := order_pos q; omega
  have := height_lt_order p
  have := height_lt_order q
  rw [he, sprout_height, sprout_order]
  omega
termination_by order r

theorem height_zero {r : Root} (h : height r = 0) : r = leaf := by
  apply childless
  by_contra he
  obtain ⟨p,hp⟩ := Multiset.exists_mem_of_ne_zero he
  obtain ⟨q,rfl⟩ := unroll hp
  rw [sprout_height] at h
  omega

theorem maximal_child {r : Root} {k : ℕ} (hr : height r = k+1) :
    ∃ p q, r = sprout p q ∧ height p = k ∧ height q ≤ k+1 := by
  by_cases h : children r = 0
  · rw [childless h, leaf_height] at hr
    omega
  obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero h
  obtain ⟨q, he⟩ := unroll hp
  have hq : order q < order r := by rw [he, sprout_order]; have := order_pos p; omega
  rw [he, sprout_height] at hr
  by_cases hpk : height p = k
  · exact ⟨p,q,he,hpk,by omega⟩
  obtain ⟨u,v,hv,hu,hv'⟩ := maximal_child (r := q) (k := k) (by omega)
  refine ⟨u,sprout p v,?_,hu,?_⟩
  · apply children_bijective.1
    rw [he,hv,sprout_children,sprout_children,sprout_children,sprout_children,
      Multiset.cons_swap]
  · rw [sprout_height]
    omega
termination_by order r

end
end TreeRatio
