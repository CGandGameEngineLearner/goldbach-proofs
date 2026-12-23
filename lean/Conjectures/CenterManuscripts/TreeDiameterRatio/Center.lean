import Conjectures.CenterManuscripts.TreeDiameterRatio.Counts

/- Mathematics from Ziyu Neroli, The parity of the diameter of unlabelled trees, Dec 2026. -/

open SimpleGraph

namespace TreeRatio

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

theorem unique_step (ht : G.IsTree) {a b c x : V} (ab : G.Adj a b) (ac : G.Adj a c)
    (hb : G.dist a x = G.dist b x + 1) (hc : G.dist a x = G.dist c x + 1) : b = c := by
  obtain ⟨p, hp⟩ := ht.connected.exists_walk_length_eq_dist b x
  obtain ⟨q, hq⟩ := ht.connected.exists_walk_length_eq_dist c x
  have e : p.cons ab = q.cons ac := (ht.existsUnique_path a x).unique
    (Walk.isPath_of_length_eq_dist _ (by rw [Walk.length_cons, hp, hb]))
    (Walk.isPath_of_length_eq_dist _ (by rw [Walk.length_cons, hq, hc]))
  simpa only [Walk.getVert_cons_succ, Walk.getVert_zero] using
    congrArg (fun w : G.Walk a x => w.getVert (0 + 1)) e

theorem side (ht : G.IsTree) {a b : V} (ab : G.Adj a b) (x : V) :
    G.dist a x = G.dist b x + 1 ∨ G.dist b x = G.dist a x + 1 := by
  rw [dist_comm (u := a), dist_comm (u := b)]
  exact ht.dist_eq_dist_add_one_of_adj x ab

theorem across (ht : G.IsTree) {a b x y : V} (ab : G.Adj a b)
    (hx : G.dist a x = G.dist b x + 1) (hy : G.dist b y = G.dist a y + 1) :
    G.dist x y = G.dist b x + 1 + G.dist a y := by
  by_cases h : b = x
  · subst b; simpa [Nat.add_comm] using hy
  obtain ⟨c, bc, ex⟩ := step ht.connected h
  have hcy : G.dist c y = G.dist b y + 1 := by
    refine (side ht bc y).resolve_left fun e => ?_
    have eq := unique_step ht ab.symm bc hy e
    subst c
    omega
  rw [across ht bc ex hcy, hy, ex]
  omega
termination_by G.dist b x
decreasing_by omega

theorem split_at (hc : G.Connected) (a b : V) (i : ℕ) (hi : i ≤ G.dist a b) :
    ∃ m, G.dist m a = i ∧ G.dist m b + i = G.dist a b := by
  induction i with
  | zero => exact ⟨a, by simp, by simp⟩
  | succ i ih =>
    obtain ⟨m, ha, hb⟩ := ih (by omega)
    have ne : m ≠ b := fun e => by subst b; simp at hb; omega
    obtain ⟨c, e, h⟩ := step hc ne
    have q := hc.dist_triangle (u := a) (v := c) (w := b)
    have r := hc.dist_triangle (u := c) (v := m) (w := a)
    rw [dist_comm (u := a) (v := c)] at q
    rw [dist_eq_one_iff_adj.mpr e.symm] at r
    exact ⟨c, by omega, by omega⟩

theorem opposite (ht : G.IsTree) {a b m : V}
    (he : G.dist m a + G.dist m b = G.dist a b) (x : V) :
    G.dist x a = G.dist m x + G.dist m a ∨
    G.dist x b = G.dist m x + G.dist m b := by
  by_cases h : m = x
  · subst x; simp
  obtain ⟨c, mc, ec⟩ := step ht.connected h
  rcases side ht mc a with ha | ha
  · right
    have q := ht.connected.dist_triangle (u := a) (v := c) (w := b)
    rw [dist_comm (u := a) (v := c)] at q
    have := side ht mc b
    rw [across ht mc ec (show G.dist c b = G.dist m b + 1 by omega), ec]
  · left
    rw [across ht mc ec ha, ec]

variable [Finite V]

theorem bound (ht : G.IsTree) (x y : V) : G.dist x y ≤ G.diam := by
  have := ht.connected.nonempty
  exact dist_le_diam (connected_iff_ediam_ne_top.mp ht.connected)

theorem diameter_iso [Finite W] (ht : G.IsTree) (f : G ≃g H) : G.diam = H.diam := by
  have hH := f.isTree_iff.mp ht
  have := ht.connected.nonempty
  have := hH.connected.nonempty
  obtain ⟨a, b, h⟩ := G.exists_dist_eq_diam
  obtain ⟨c, d, e⟩ := H.exists_dist_eq_diam
  exact le_antisymm (by rw [← h, ← f.dist_eq]; exact bound hH _ _)
    (by rw [← e, ← f.symm.dist_eq]; exact bound ht _ _)

omit [Finite V] in
theorem ecc_le (hc : G.Connected) (x : V) (k : ℕ) :
    G.eccent x ≤ k ↔ ∀ y, G.dist x y ≤ k := by
  rw [eccent_le_iff]
  exact forall_congr' fun y => by rw [← (hc x y).coe_dist_eq_edist, Nat.cast_le]

theorem middle (ht : G.IsTree) {a b m : V} {k : ℕ}
    (hab : G.dist a b = G.diam) (he : G.dist m a + G.dist m b = G.dist a b)
    (ha : G.dist m a ≤ k) (hb : G.dist m b ≤ k) (hk : 2 * k ≤ G.diam + 1) :
    m ∈ G.center ∧ ∀ x ∈ G.center, G.dist m x + min (G.dist m a) (G.dist m b) ≤ k := by
  have upper : G.eccent m ≤ k := by
    apply (ecc_le ht.connected m k).mpr
    intro x
    have := opposite ht he x
    have := bound ht x a
    have := bound ht x b
    omega
  have low : (k : ℕ∞) ≤ G.radius := by
    have := ht.connected.nonempty
    obtain ⟨x, y, h⟩ := G.exists_edist_eq_radius_of_finite
    rw [← (ht.connected x y).coe_dist_eq_edist] at h
    obtain ⟨w, hw⟩ := G.exists_eccent_eq_radius
    have hw' := (ecc_le ht.connected w (G.dist x y)).mp (by rw [hw, h])
    have h1 := hw' a
    have h2 := hw' b
    have tr := ht.connected.dist_triangle (u := a) (v := w) (w := b)
    rw [dist_comm (u := a) (v := w)] at tr
    rw [← h, Nat.cast_le]
    omega
  refine ⟨(G.mem_center_iff m).mpr (le_antisymm (upper.trans low) radius_le_eccent), ?_⟩
  intro x hx
  have u := (ecc_le ht.connected x k).mp (by
    rw [(G.mem_center_iff x).mp hx]
    exact radius_le_eccent.trans upper)
  have := u a
  have := u b
  have := opposite ht he x
  omega

theorem even_center (ht : G.IsTree) {k : ℕ} (hd : G.diam = 2 * k) :
    ∃ m, G.center = {m} := by
  have := ht.connected.nonempty
  obtain ⟨a, b, hab⟩ := G.exists_dist_eq_diam
  obtain ⟨m, ha, hb⟩ := split_at ht.connected a b k (by omega)
  obtain ⟨hm, hn⟩ := middle ht (m := m) (k := k) hab (by omega) ha.le (by omega) (by omega)
  refine ⟨m, Set.ext fun x => ⟨fun h => ?_, fun e => (show x = m from e).symm ▸ hm⟩⟩
  have := hn x h
  exact ((ht.connected.dist_eq_zero_iff).mp (show G.dist m x = 0 by omega)).symm

theorem odd_center (ht : G.IsTree) {k : ℕ} (hd : G.diam = 2 * k + 1) :
    ∃ m c, G.Adj m c ∧ G.center = {m, c} := by
  have := ht.connected.nonempty
  obtain ⟨a, b, hab⟩ := G.exists_dist_eq_diam
  obtain ⟨m, ha, hb⟩ := split_at ht.connected a b k (by omega)
  have ne : m ≠ b := fun e => by subst b; simp at hb; omega
  obtain ⟨c, mc, ec⟩ := step ht.connected ne
  have tr := ht.connected.dist_triangle (u := a) (v := c) (w := b)
  rw [dist_comm (u := a) (v := c)] at tr
  have := side ht mc a
  obtain ⟨hm, hn⟩ := middle ht (m := m) (k := k+1) hab (by omega) (by omega) (by omega) (by omega)
  obtain ⟨hc, hp⟩ := middle ht (m := c) (k := k+1) hab (by omega) (by omega) (by omega) (by omega)
  refine ⟨m, c, mc, Set.ext fun x => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    have := hn x hx
    have := hp x hx
    have := side ht mc x
    rcases (show G.dist m x = 0 ∨ G.dist c x = 0 by omega) with h | h
    · exact Or.inl (ht.connected.dist_eq_zero_iff.mp h).symm
    · exact Or.inr (ht.connected.dist_eq_zero_iff.mp h).symm
  · rintro (rfl | rfl) <;> assumption

end TreeRatio
