import Conjectures.CenterManuscripts.TreeDiameterRatio.Codes

/- Mathematics from Ziyu Neroli, The parity of the diameter of unlabelled trees, Dec 2026. -/

namespace TreeRatio
noncomputable section

theorem child_height {p r : Root} (h : p ∈ children r) : height p < height r := by
  obtain ⟨q,rfl⟩ := unroll h
  rw [sprout_height]
  omega

theorem exchange (p q r : Root) : sprout p (sprout q r) = sprout q (sprout p r) := by
  apply children_bijective.1
  simp only [sprout_children]
  exact Multiset.cons_swap _ _ _

def insertRoot (s : Sym2 Root) (r : Root) : Root :=
  Sym2.lift ⟨fun p q => sprout p (sprout q r), fun p q => exchange p q r⟩ s

def level (s : Sym2 Root) : ℕ :=
  Sym2.lift ⟨fun p q => max (height p) (height q), fun p q => max_comm (height p) (height q)⟩ s

theorem insert_pair (p q r : Root) :
    insertRoot s(p,q) r = sprout p (sprout q r) := rfl

theorem level_pair (p q : Root) : level s(p,q) = max (height p) (height q) := rfl

theorem inserted {m : ℕ} (s : OddCode m) (r : Root)
    (h : height r ≤ level s.val + 1) :
    order (insertRoot s.val r) = m + order r ∧
    height (insertRoot s.val r) = level s.val + 1 ∧
    span (insertRoot s.val r) = 2*(level s.val+1) := by
  obtain ⟨p,q,hp,ho,hh⟩ := s.property
  rw [hp, level_pair] at h
  rw [hp, level_pair, insert_pair, sprout_order, sprout_order]
  have hb := sprout_span p (sprout q r)
  dsimp only at hb
  rw [sprout_height] at hb
  rw [sprout_height, sprout_height]
  exact ⟨by omega, by omega, by omega⟩

theorem decompose_even {r : Root} {h : ℕ} (hd : span r = 2*(h+1))
    (hr : height r = h+1) :
    ∃ (m : ℕ) (s : OddCode m) (t : Root), level s.val = h ∧ height t ≤ h+1 ∧
      r = insertRoot s.val t := by
  obtain ⟨p,u,rfl,hp,hu⟩ := maximal_child hr
  have hb := sprout_span p u
  dsimp only at hb
  have he : height u = h+1 := by omega
  obtain ⟨q,t,rfl,hq,ht⟩ := maximal_child he
  refine ⟨order p + order q, ⟨s(p,q), p,q,rfl,rfl,hp.trans hq.symm⟩, t, ?_, ht, rfl⟩
  exact (level_pair p q).trans (by rw [hp,hq,max_self])

private theorem peel_unique {p q a b r t : Root}
    (h : p ::ₘ q ::ₘ children r = a ::ₘ b ::ₘ children t)
    (hp : height t ≤ height p) (hq : height t ≤ height q) :
    s(p,q) = s(a,b) ∧ r = t := by
  have mem : p ∈ a ::ₘ b ::ₘ children t := h ▸ Multiset.mem_cons_self _ _
  simp only [Multiset.mem_cons] at mem
  rcases mem with rfl | rfl | hmem
  · rw [Multiset.cons_inj_right] at h
    have hv : q ∈ b ::ₘ children t := h ▸ Multiset.mem_cons_self _ _
    rcases Multiset.mem_cons.mp hv with rfl | hv
    · rw [Multiset.cons_inj_right] at h
      exact ⟨rfl, children_bijective.1 h⟩
    exact (not_lt_of_ge hq (child_height hv)).elim
  · rw [Multiset.cons_swap a, Multiset.cons_inj_right] at h
    have hv : q ∈ a ::ₘ children t := h ▸ Multiset.mem_cons_self _ _
    rcases Multiset.mem_cons.mp hv with rfl | hv
    · rw [Multiset.cons_inj_right] at h
      exact ⟨Sym2.eq_swap .., children_bijective.1 h⟩
    exact (not_lt_of_ge hq (child_height hv)).elim
  exact (not_lt_of_ge hp (child_height hmem)).elim

theorem reversible {m n : ℕ} (s : OddCode m) (u : OddCode n) {r t : Root}
    (hr : height r ≤ level s.val) (ht : height t ≤ level u.val)
    (h : insertRoot s.val r = insertRoot u.val t) : s.val = u.val ∧ r = t := by
  have h1 := (inserted s r (by omega)).2.1
  have h2 := (inserted u t (by omega)).2.1
  rw [h] at h1
  obtain ⟨p,q,hp,_,hpq⟩ := s.property
  obtain ⟨a,b,ha,_,_⟩ := u.property
  rw [hp, level_pair] at h1
  rw [hp,ha]
  have hc := congrArg children h
  rw [hp,ha,insert_pair,insert_pair] at hc
  simp only [sprout_children] at hc
  exact peel_unique hc (by omega) (by omega)

end
end TreeRatio
