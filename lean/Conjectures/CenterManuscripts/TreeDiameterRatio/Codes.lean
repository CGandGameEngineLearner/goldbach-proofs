import Conjectures.CenterManuscripts.TreeDiameterRatio.Height

/- Mathematics from Ziyu Neroli, The parity of the diameter of unlabelled trees, Dec 2026. -/

open SimpleGraph

namespace TreeRatio
noncomputable section

variable {V W : Type} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}

theorem low_radius (ht : G.IsTree) (x : V) : G.diam ≤ 2 * height (encode ht x) := by
  rw [← span_encode ht x]
  exact span_le _

theorem central_iff (ht : G.IsTree) {k : ℕ}
    (h1 : G.diam ≤ 2*k) (h2 : 2*k ≤ G.diam+1) (x : V) :
    x ∈ G.center ↔ height (encode ht x) = k := by
  have := ht.connected.nonempty
  obtain ⟨a,b,hab⟩ := G.exists_dist_eq_diam
  obtain ⟨m,ha,hb⟩ := split_at ht.connected a b k (by omega)
  have hm := (middle ht (m := m) (k := k) hab (by omega) ha.le (by omega) h2).1
  have he : height (encode ht m) = k := by
    refine height_encode_eq ht m ?_ ⟨a,ha⟩
    intro y
    have := opposite ht (m := m) (a := a) (b := b) (by omega) y
    have := bound ht y a
    have := bound ht y b
    omega
  have le : G.eccent m ≤ k :=
    (ecc_le ht.connected m k).mpr ((height_encode_le ht m k).mp he.le)
  have ge : (k : ℕ∞) ≤ G.eccent m := by
    rw [← ha, (ht.connected _ _).coe_dist_eq_edist]
    exact edist_le_eccent
  have rad : G.radius = k := ((G.mem_center_iff m).mp hm).symm.trans (le_antisymm le ge)
  rw [mem_center_iff, rad]
  constructor
  · intro h
    have hu := (height_encode_le ht x k).mpr ((ecc_le ht.connected x k).mp h.le)
    have := low_radius ht x
    omega
  · intro h
    refine le_antisymm ((ecc_le ht.connected x k).mpr ((height_encode_le ht x k).mp h.le)) ?_
    rw [← rad]
    exact radius_le_eccent

theorem center_iso (ht : G.IsTree) (f : G ≃g H) (x : V) :
    f x ∈ H.center ↔ x ∈ G.center := by
  let k := (G.diam+1)/2
  have he := diameter_iso ht f
  have hu := f.isTree_iff.mp ht
  have hx : encode ht x = encode hu (f x) := encode_eq.mpr ⟨f,rfl⟩
  rw [central_iff ht (k := k) (by unfold k; omega) (by unfold k; omega),
    central_iff hu (k := k) (by unfold k; omega) (by unfold k; omega), hx]

theorem central_vertex_iso (ht : G.IsTree) (hu : H.IsTree) {a : V} {b : W}
    (ha : G.diam = 2 * height (encode ht a))
    (hb : H.diam = 2 * height (encode hu b)) (f : G ≃g H) :
    encode ht a = encode hu b := by
  have ca := (central_iff ht ha.le (by omega) a).mpr rfl
  have cb := (central_iff hu hb.le (by omega) b).mpr rfl
  have cf := (center_iso ht f a).mpr ca
  obtain ⟨x,hx⟩ := even_center hu hb
  rw [hx, Set.mem_singleton_iff] at cb cf
  exact encode_eq.mpr ⟨f, cf.trans cb.symm⟩

def underlying (r : Root) {n : ℕ} (h : order r = n) : Set (SimpleGraph (Fin n)) :=
  orbit (r.out.graph.map (finCongr h))

theorem underlying_eq {n : ℕ} {r p : Root} (hr : order r = n) (hp : order p = n) :
    underlying r hr = underlying p hp ↔ Nonempty (r.out.graph ≃g p.out.graph) := by
  unfold underlying
  rw [orbit_eq_iff]
  let e := Iso.map (finCongr hr) r.out.graph
  let f := Iso.map (finCongr hp) p.out.graph
  constructor
  · rintro ⟨g⟩
    exact ⟨(e.trans g).trans f.symm⟩
  · rintro ⟨g⟩
    exact ⟨(e.symm.trans g).trans f⟩

theorem underlying_encode {n : ℕ} {F : SimpleGraph (Fin n)} (ht : F.IsTree) (a : Fin n)
    (h : order (encode ht a) = n) : underlying (encode ht a) h = orbit F := by
  obtain ⟨e,_⟩ := (represents (ht := ht) (x := a)).mp rfl
  exact orbit_eq_iff.mpr ⟨(Iso.map (finCongr h) _).symm.trans e.symm⟩

theorem underlying_mem {n b : ℕ} (r : Root) (h : order r = n) (hd : Nat.mod (span r) 2 = b) :
    underlying r h ∈ classes n b := by
  let f := Iso.map (finCongr h) r.out.graph
  exact ⟨_, f.isTree_iff.mp r.out.tree, by rw [← diameter_iso r.out.tree f]; exact hd, rfl⟩

def EvenCode (n : ℕ) := {r : Root // order r = n ∧ span r = 2 * height r}

theorem even_equiv (n : ℕ) : Nonempty (EvenCode n ≃ classes n 0) := by
  let f : EvenCode n → classes n 0 := fun r =>
    ⟨underlying r.val r.property.1, underlying_mem _ _ (by
      rw [r.property.2]
      exact Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _))⟩
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      obtain ⟨e⟩ := (underlying_eq x.property.1 y.property.1).mp (congrArg Subtype.val h)
      have hx := x.property.2
      have hy := y.property.2
      have eq := central_vertex_iso x.val.out.tree y.val.out.tree
        (a := x.val.out.root) (b := y.val.out.root) (by rw [encode_out]; exact hx)
        (by rw [encode_out]; exact hy) e
      rw [encode_out, encode_out] at eq
      exact Subtype.ext eq
    · rintro ⟨s,F,ht,hd,rfl⟩
      have aux : Nat.mod F.diam 2 + 2*(F.diam/2) = F.diam := Nat.mod_add_div _ _
      rw [hd] at aux
      have := ht.connected.nonempty
      obtain ⟨a,ha⟩ := F.center_nonempty
      have he := (central_iff ht (k := F.diam/2) (by omega) (by omega) a).mp ha
      have ho : order (encode ht a) = n := by simp [order_encode]
      exact ⟨⟨encode ht a, ho, by rw [span_encode, he]; omega⟩,
        Subtype.ext (underlying_encode ht a ho)⟩
  exact ⟨Equiv.ofBijective f bij⟩

theorem even_card (n : ℕ) : Nat.card (EvenCode n) = count n 0 := by
  obtain ⟨e⟩ := even_equiv n
  exact Nat.card_congr e

instance (n : ℕ) : Finite (EvenCode n) := by
  obtain ⟨e⟩ := even_equiv n
  exact Finite.of_injective e e.injective

variable {a b : V} {c d : W}

theorem equal_halves (ht : G.IsTree) (e : G.Adj a b)
    (h : height (branch ht e) = height (branch ht e.symm)) :
    G.diam = 2*height (branch ht e) + 1 ∧ a ∈ G.center ∧ b ∈ G.center := by
  have hu := span_cut ht e
  dsimp only at hu
  have hd : G.diam = 2*height (branch ht e) + 1 := by omega
  have hc := central_iff ht (k := height (branch ht e)+1) (by omega) (by omega)
  rw [hc a, hc b, height_cut ht e, height_cut ht e.symm]
  exact ⟨hd, by omega, by omega⟩

theorem odd_halves (ht : G.IsTree) {k : ℕ} (hd : G.diam = 2*k + 1) :
    ∃ a b, ∃ e : G.Adj a b, height (branch ht e) = height (branch ht e.symm) := by
  obtain ⟨a,b,e,h⟩ := odd_center ht hd
  have ha : a ∈ G.center := by simp [h]
  have hb : b ∈ G.center := by simp [h]
  have hc := central_iff ht (k := k+1) (by omega) (by omega)
  rw [hc a, height_cut ht e] at ha
  rw [hc b, height_cut ht e.symm] at hb
  exact ⟨a,b,e,by omega⟩

theorem edge_unique (ht : G.IsTree) (e : G.Adj a b) (hu : H.IsTree) (g : H.Adj c d)
    (h : height (branch ht e) = height (branch ht e.symm))
    (h' : height (branch hu g) = height (branch hu g.symm)) (f : G ≃g H) :
    s(branch ht e, branch ht e.symm) = s(branch hu g, branch hu g.symm) := by
  obtain ⟨_,ha,hb⟩ := equal_halves ht e h
  obtain ⟨hd,hc,hd'⟩ := equal_halves hu g h'
  have hfa := (center_iso ht f a).mpr ha
  have hfb := (center_iso ht f b).mpr hb
  obtain ⟨x,y,_,heq⟩ := odd_center hu hd
  rw [heq] at hfa hfb hc hd'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hfa hfb hc hd'
  have hn := f.injective.ne e.ne
  have hn' := g.ne
  have hh : (c = f a ∧ d = f b) ∨ (d = f a ∧ c = f b) := by grind
  rw [branch_iso ht e f, branch_iso ht e.symm f]
  rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact Sym2.eq_swap ..

def OddCode (n : ℕ) := {s : Sym2 Root // ∃ p q, s = s(p,q) ∧
  order p + order q = n ∧ height p = height q}

theorem pair_lift {n : ℕ} (s : OddCode n) :
    ∃ (F : SimpleGraph (Fin n)) (ht : F.IsTree) (a b : Fin n) (e : F.Adj a b),
      s.val = s(branch ht e, branch ht e.symm) ∧
      height (branch ht e) = height (branch ht e.symm) := by
  obtain ⟨p,q,hp,ho,hh⟩ := s.property
  let ht := glue_tree p.out.tree q.out.tree p.out.root q.out.root
  let e := link p.out.graph q.out.graph p.out.root q.out.root
  have j := joins p.out.tree q.out.tree p.out.root q.out.root
  rw [encode_out, encode_out] at j
  have hn : Nat.card (Fin p.out.n ⊕ Fin q.out.n) = n := by
    rw [Nat.card_sum, Nat.card_fin, Nat.card_fin]
    exact ho
  let f := Iso.map (Finite.equivFinOfCardEq hn) (glue p.out.graph q.out.graph p.out.root q.out.root)
  refine ⟨_, f.isTree_iff.mp ht, _, _, f.map_adj_iff.mpr e, ?_⟩
  rw [← branch_iso ht e f, ← branch_iso ht e.symm f, j.1, j.2]
  exact ⟨hp,hh⟩

theorem odd_equiv (n : ℕ) : Nonempty (OddCode n ≃ classes n 1) := by
  choose F t a b e h using (fun z : OddCode n => pair_lift z)
  have he (z) := (h z).1
  have hh (z) := (h z).2
  let f : OddCode n → classes n 1 := fun z =>
    ⟨orbit (F z), F z, t z, by
      rw [(equal_halves (t z) (e z) (hh z)).1]
      exact Nat.add_mod (2*height (branch (t z) (e z))) 1 2 |>.trans (by simp), rfl⟩
  have bij : Function.Bijective f := by
    constructor
    · intro z w h
      obtain ⟨g⟩ := orbit_eq_iff.mp (show orbit (F z) = orbit (F w) from congrArg Subtype.val h)
      exact Subtype.ext ((he z).trans ((edge_unique (t z) (e z) (t w) (e w)
        (hh z) (hh w) g).trans (he w).symm))
    · rintro ⟨s,J,hj,hd,rfl⟩
      have aux : Nat.mod J.diam 2 + 2*(J.diam/2) = J.diam := Nat.mod_add_div _ _
      rw [hd] at aux
      have hodd : J.diam = 2*(J.diam/2)+1 := by omega
      obtain ⟨u,v,g,hg⟩ := odd_halves hj hodd
      let z : OddCode n := ⟨s(branch hj g, branch hj g.symm), _, _, rfl,
        by rw [branch_order, Nat.card_fin], hg⟩
      refine ⟨z, Subtype.ext (orbit_eq_iff.mpr ?_)⟩
      have eq : s(branch hj g, branch hj g.symm) =
          s(branch (t z) (e z), branch (t z) (e z).symm) := he z
      rcases Sym2.eq_iff.mp eq with h | h
      · obtain ⟨iso,_,_⟩ := recover_edge hj g (t z) (e z) h.1 h.2
        exact ⟨iso.symm⟩
      · obtain ⟨iso,_,_⟩ := recover_edge hj g (t z) (e z).symm h.1 h.2
        exact ⟨iso.symm⟩
  exact ⟨Equiv.ofBijective f bij⟩

theorem odd_card (n : ℕ) : Nat.card (OddCode n) = count n 1 := by
  obtain ⟨e⟩ := odd_equiv n
  exact Nat.card_congr e

instance (n : ℕ) : Finite (OddCode n) := by
  obtain ⟨e⟩ := odd_equiv n
  exact Finite.of_injective e e.injective

end
end TreeRatio
