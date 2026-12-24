import Mathlib

/- A proof by ordered edge labels and lexicographic maximization for the
   two graph classes in Barrus's theorem. -/

namespace BarrusProof
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def total (f : Sym2 V → ℕ) (v : V) : ℤ :=
  ∑ e ∈ G.incidenceFinset v, (f e : ℤ)

def sq (S : Finset V) (f : Sym2 V → ℕ) : ℤ :=
  ∑ v ∈ S, (total G f v)^2

def good (f : Sym2 V → ℕ) : Prop :=
  Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧ ∀ e ∉ G.edgeSet, f e = 0

theorem base : ∃ f, good G f := by
  let E := G.edgeFinset
  let L := Icc 1 E.card
  let b : E ≃ L := Finset.equivOfCardEq (by simp [L, Nat.card_Icc])
  let f (e : Sym2 V) := if h : e ∈ E then (b ⟨e,h⟩).val else 0
  have mem (e : Sym2 V) : e ∈ E ↔ e ∈ G.edgeSet := mem_edgeFinset
  have out (a : ℕ) : a ∈ L ↔ a ∈ Set.Icc 1 G.edgeFinset.card := mem_Icc
  refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro e he
    rw [show f e = _ from dif_pos ((mem e).mpr he)]
    exact (out _).mp (Subtype.property _)
  · intro e he d hd eq
    dsimp [f] at eq
    rw [dif_pos ((mem e).mpr he),dif_pos ((mem d).mpr hd)] at eq
    exact congrArg Subtype.val (b.injective (Subtype.ext eq))
  · intro a ha
    obtain ⟨⟨e,he⟩,hb⟩ := b.surjective ⟨a,(out _).mpr ha⟩
    refine ⟨e,(mem e).mp he,?_⟩
    simp [f,he,hb]
  · intro e he
    exact dif_neg (mt (mem e).mp he)

theorem optimize {α : Type} [LinearOrder α] (score : (Sym2 V → ℕ) → α) :
    ∃ f, good G f ∧ ∀ g, good G g → score g ≤ score f := by
  let k := G.edgeFinset.card
  let read (a : Sym2 V → Fin (k+1)) (e : Sym2 V) := (a e).val
  have enc (f : Sym2 V → ℕ) (hf : good G f) : ∃ a, read a = f := by
    have h (e : Sym2 V) : f e < k+1 := by
      by_cases he : e ∈ G.edgeSet
      · exact Nat.lt_succ_of_le (hf.1.1 he).2
      · rw [hf.2 e he]
        omega
    exact ⟨fun e => ⟨f e,h e⟩,rfl⟩
  let C := univ.filter fun a => good G (read a)
  have ne : C.Nonempty := by
    obtain ⟨f,hf⟩ := base G
    obtain ⟨a,rfl⟩ := enc f hf
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,hf⟩⟩
  obtain ⟨a,ha,hmax⟩ := C.exists_max_image (fun a => score (read a)) ne
  refine ⟨read a,(mem_filter.mp ha).2,?_⟩
  intro f hf
  obtain ⟨b,rfl⟩ := enc f hf
  exact hmax b (mem_filter.mpr ⟨mem_univ _,hf⟩)

def exchange (f : Sym2 V → ℕ) (e d : Sym2 V) := f ∘ Equiv.swap e d

variable {G} {f : Sym2 V → ℕ} {e d : Sym2 V}

theorem exchange_good (hf : good G f) (he : e ∈ G.edgeSet) (hd : d ∈ G.edgeSet) :
    good G (exchange f e d) := by
  have m : Set.MapsTo (Equiv.swap e d) G.edgeSet G.edgeSet := by
    intro a ha
    by_cases h : a = e
    · simpa [h] using hd
    by_cases k : a = d
    · simpa [k] using he
    rwa [Equiv.swap_apply_of_ne_of_ne h k]
  refine ⟨hf.1.comp ⟨m,(Equiv.swap e d).injective.injOn,?_⟩,?_⟩
  · intro a ha
    exact ⟨_,m ha,Equiv.swap_apply_self e d a⟩
  · intro a ha
    have h : a ≠ e := by rintro rfl; exact ha he
    have k : a ≠ d := by rintro rfl; exact ha hd
    simpa [exchange,Equiv.swap_apply_of_ne_of_ne h k] using hf.2 a ha

theorem ex_delta (f : Sym2 V → ℕ) {e d : Sym2 V} (hne : e ≠ d)
    (s : Finset (Sym2 V)) (w : Sym2 V → ℤ) :
    ∑ a ∈ s, ((exchange f e d a : ℤ) * w a) =
    (∑ a ∈ s, (f a : ℤ) * w a) +
    (if e ∈ s then ((f d : ℤ) - f e) * w e else 0) +
    (if d ∈ s then ((f e : ℤ) - f d) * w d else 0) := by
  rw [← sum_ite_eq s e (fun a => ((f d : ℤ) - f e) * w a),
    ← sum_ite_eq s d (fun a => ((f e : ℤ) - f d) * w a),
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  by_cases h : e = a
  · subst a
    simp [exchange,hne.symm]
    ring
  by_cases k : d = a
  · subst a
    simp [exchange,hne]
    ring
  simp [h,k,exchange,Equiv.swap_apply_of_ne_of_ne (Ne.symm h) (Ne.symm k)]

def rankEdge (r : V → ℕ) : Sym2 V → ℤ :=
  Sym2.lift ⟨fun x y => (r x : ℤ) + r y, fun _ _ => add_comm _ _⟩

def price (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → ℕ) (f : Sym2 V → ℕ) :=
  ∑ e ∈ G.edgeFinset, (f e : ℤ) * rankEdge r e

structure Best (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → ℕ)
    (S : Finset V) (f : Sym2 V → ℕ) : Prop where
  ok : good G f
  first : ∀ g, good G g → price G r g ≤ price G r f
  second : ∀ g, good G g → price G r g = price G r f → sq G S g ≤ sq G S f
  third : ∀ g, good G g → price G r g = price G r f → sq G S g = sq G S f →
    sq G (univ.filter fun z => r z ≠ 0) g ≤ sq G (univ.filter fun z => r z ≠ 0) f

theorem best (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → ℕ) (S : Finset V) :
    ∃ f, Best G r S f := by
  let score (f : Sym2 V → ℕ) := toLex (price G r f,toLex (sq G S f,sq G (univ.filter fun z => r z ≠ 0) f))
  obtain ⟨f,hf,hm⟩ := optimize G score
  refine ⟨f,hf,?_,?_,?_⟩
  · intro g hg
    by_contra! h
    apply (hm g hg).not_gt
    exact Prod.Lex.left _ _ h
  · intro g hg h₀
    by_contra! h
    apply (hm g hg).not_gt
    unfold score
    rw [h₀]
    exact Prod.Lex.right _ (Prod.Lex.left _ _ h)
  · intro g hg h₀ h₁
    by_contra! h
    apply (hm g hg).not_gt
    unfold score
    rw [h₀,h₁]
    exact Prod.Lex.right _ (Prod.Lex.right _ h)

variable {r : V → ℕ} {S : Finset V} {x y a b : V}

theorem edge_order (h : Best G r S f) (hxa : G.Adj x a) (hya : G.Adj y a)
    (hr : r x < r y) : f s(x,a) < f s(y,a) := by
  have ne : s(x,a) ≠ s(y,a) := by
    rw [Ne,Sym2.eq_iff]
    rintro (⟨rfl,_⟩|⟨rfl,rfl⟩) <;> omega
  have he := (G.mem_edgeSet).mpr hxa
  have hd := (G.mem_edgeSet).mpr hya
  have key := h.first _ (exchange_good h.ok he hd)
  dsimp [price] at key
  rw [ex_delta f ne, if_pos (mem_edgeFinset.mpr he), if_pos (mem_edgeFinset.mpr hd)] at key
  simp only [rankEdge,Sym2.lift_mk] at key
  have nz : f s(x,a) ≠ f s(y,a) := fun h' => ne (h.ok.1.injOn he hd h')
  by_contra! le
  have lt : (f s(y,a) : ℤ) < f s(x,a) := by omega
  have hw : (r x : ℤ) < r y := by omega
  nlinarith [mul_pos (sub_pos.mpr lt) (sub_pos.mpr hw)]

theorem off_score (h : Best G r S f) (hxa : G.Adj x a) (hyb : G.Adj y b)
    (hxy : x ≠ y) (hxb : x ≠ b) (hya : y ≠ a)
    (hr : r x = r y) (hab : r a = r b) (eq : total G f x = total G f y) :
    let g := exchange f s(x,a) s(y,b)
    good G g ∧ price G r g = price G r f ∧
    (total G f x)^2 + (total G f y)^2 < (total G g x)^2 + (total G g y)^2 ∧
    ∀ z, z ≠ x → z ≠ y → (z = a ↔ z = b) → total G g z = total G f z := by
  have ne : s(x,a) ≠ s(y,b) := by simp [Sym2.eq_iff,hxy,hxb]
  have he := G.mem_edgeSet.mpr hxa
  have hd := G.mem_edgeSet.mpr hyb
  intro g
  have diff (v : V) := ex_delta f ne (G.incidenceFinset v) (fun _ => (1:ℤ))
  simp only [mul_one, mem_incidenceFinset, mk'_mem_incidenceSet_iff, hxa, hyb, true_and] at diff
  refine ⟨exchange_good h.ok he hd, ?_, ?_, ?_⟩
  · dsimp [g,price]
    rw [ex_delta f ne, if_pos (mem_edgeFinset.mpr he), if_pos (mem_edgeFinset.mpr hd)]
    simp only [rankEdge,Sym2.lift_mk,hr,hab]
    ring
  · have nz : (f s(y,b) : ℤ) - f s(x,a) ≠ 0 := by
      have : f s(x,a) ≠ f s(y,b) := fun h' => ne (h.ok.1.injOn he hd h')
      omega
    unfold total at eq ⊢
    dsimp [g]
    rw [diff x,diff y]
    simp only [hxy,hxy.symm,hxb,hya,or_true,true_or,or_self,if_true,if_false]
    rw [eq]
    nlinarith [sq_pos_of_ne_zero nz]
  · intro z zx zy zv
    unfold total
    dsimp [g]
    rw [diff z]
    by_cases t : z = b
    · have u := zv.mpr t
      rw [if_pos (Or.inr u),if_pos (Or.inr t)]
      ring
    · simp [zx,zy,t,mt zv.mp t]

theorem sq_gt {g : Sym2 V → ℕ} {T : Finset V} (hxy : x ≠ y) (hx : x ∈ T) (hy : y ∈ T)
    (p : (total G f x)^2 + (total G f y)^2 < (total G g x)^2 + (total G g y)^2)
    (off : ∀ z ∈ T, z ≠ x → z ≠ y → total G g z = total G f z) :
    sq G T f < sq G T g := by
  have e : y ∈ T.erase x := mem_erase.mpr ⟨Ne.symm hxy,hy⟩
  unfold sq
  rw [← sum_erase_add _ _ hx,← sum_erase_add _ _ hx,← sum_erase_add _ _ e,
      ← sum_erase_add _ _ e]
  have eq : (∑ z ∈ (T.erase x).erase y, (total G g z)^2) =
      ∑ z ∈ (T.erase x).erase y, (total G f z)^2 := by
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨hy',hx'⟩ := mem_erase.mp hz
    rw [off z (mem_erase.mp hx').2 (mem_erase.mp hx').1 hy']
  rw [eq]
  linarith

theorem separate_in (h : Best G r S f) (hxa : G.Adj x a) (hyb : G.Adj y b)
    (hx : x ∈ S) (hy : y ∈ S) (ha : a ∉ S) (hb : b ∉ S) (hxy : x ≠ y)
    (hr : r x = r y) (hab : r a = r b) : total G f x ≠ total G f y := by
  intro eq
  have nxb : x ≠ b := fun t => hb (t ▸ hx)
  have nya : y ≠ a := fun t => ha (t ▸ hy)
  obtain ⟨hg,pr,gain,off⟩ := off_score h hxa hyb hxy nxb nya hr hab eq
  apply (h.second _ hg pr).not_gt
  apply sq_gt hxy hx hy gain
  intro z hz zx zy
  exact off z zx zy ⟨fun t => (ha (t ▸ hz)).elim, fun t => (hb (t ▸ hz)).elim⟩

theorem separate_out (h : Best G r S f) (hxa : G.Adj x a) (hyb : G.Adj y b)
    (hx : x ∉ S) (hy : y ∉ S) (hxy : x ≠ y) (hxb : x ≠ b) (hya : y ≠ a)
    (hr : r x = r y) (hab : r a = r b) (nx : r x ≠ 0) (he : a = b ∨ S = ∅ ∧ r a = 0) :
    total G f x ≠ total G f y := by
  intro eq
  obtain ⟨hg,pr,gain,off⟩ := off_score h hxa hyb hxy hxb hya hr hab eq
  have inv : sq G S (exchange f s(x,a) s(y,b)) = sq G S f := by
    refine sum_congr rfl fun z hz => ?_
    rw [off z (fun t => hx (t ▸ hz)) (fun t => hy (t ▸ hz))]
    rcases he with h|h
    · rw [h]
    · simp [h.1] at hz
  apply (h.third _ hg pr inv).not_gt
  apply sq_gt hxy (mem_filter.mpr ⟨mem_univ _,nx⟩) (mem_filter.mpr ⟨mem_univ _,hr ▸ nx⟩) gain
  intro z hz zx zy
  rcases he with h|h
  · exact off z zx zy (by rw [h])
  · have nz := (mem_filter.mp hz).2
    exact off z zx zy ⟨fun t => (nz (t.symm ▸ h.2)).elim, fun t => (nz (t.symm ▸ (hab ▸ h.2))).elim⟩

theorem total_all (hf : good G f) (v : V) : total G f v = ∑ z : V, (f s(v,z) : ℤ) := by
  have img : G.incidenceFinset v = (G.neighborFinset v).image (fun z => s(v,z)) := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_incidenceFinset,mk'_mem_incidenceSet_iff,mem_image]
      constructor
      · rintro ⟨ha,rfl|rfl⟩
        · exact ⟨y,(G.mem_neighborFinset _ _).mpr ha,rfl⟩
        · exact ⟨x,(G.mem_neighborFinset _ _).mpr ha.symm,Sym2.eq_swap⟩
      · rintro ⟨z,hz,eq⟩
        have ht := (G.mem_neighborFinset _ _).mp hz
        rcases Sym2.eq_iff.mp eq with h|h <;> obtain ⟨rfl,rfl⟩ := h
        · exact ⟨ht,Or.inl rfl⟩
        · exact ⟨ht.symm,Or.inr rfl⟩
  have inj : Set.InjOn (fun z : V => s(v,z)) (G.neighborFinset v : Set V) := by
    intro a ha b hb e
    rcases Sym2.eq_iff.mp e with h|h
    · exact h.2
    · exact h.2.trans h.1
  unfold total
  rw [img,sum_image inj]
  refine sum_subset (subset_univ _) fun i hi hz => ?_
  rw [hf.2 _ (mt (G.mem_edgeSet.mp) (mt (G.mem_neighborFinset _ _).mpr hz))]
  simp

theorem total_lt (hf : good G f) (hxy : x ≠ y)
    (hs : ∀ z, z ≠ x → z ≠ y → G.Adj x z → f s(x,z) < f s(y,z))
    (hz : ∃ z, z ≠ x ∧ z ≠ y ∧ (G.Adj x z ∨ G.Adj y z)) :
    total G f x < total G f y := by
  have hy : y ∈ (univ : Finset V).erase x := mem_erase.mpr ⟨hxy.symm,mem_univ _⟩
  rw [total_all hf x,total_all hf y,← sum_erase_add _ _ (mem_univ x),
      ← sum_erase_add _ (fun z => (f s(y,z) : ℤ)) (mem_univ x),
      ← sum_erase_add _ _ hy, ← sum_erase_add _ (fun z => (f s(y,z) : ℤ)) hy]
  have zero (z : V) : f s(z,z) = 0 :=
    hf.2 _ (fun h => (G.mem_edgeSet.mp h).ne rfl)
  have less : (∑ z ∈ (univ.erase x).erase y, (f s(x,z) : ℤ)) <
      ∑ z ∈ (univ.erase x).erase y, (f s(y,z) : ℤ) := by
    refine sum_lt_sum ?_ ?_
    · intro z h
      obtain ⟨zy,hh⟩ := mem_erase.mp h
      by_cases a : G.Adj x z
      · exact_mod_cast (hs z (mem_erase.mp hh).1 zy a).le
      rw [hf.2 _ (mt (G.mem_edgeSet.mp) a)]
      simp
    · obtain ⟨z,zx,zy,hz'⟩ := hz
      refine ⟨z,mem_erase.mpr ⟨zy,mem_erase.mpr ⟨zx,mem_univ _⟩⟩,?_⟩
      by_cases a : G.Adj x z
      · exact_mod_cast hs z zx zy a
      rw [hf.2 _ (mt G.mem_edgeSet.mp a)]
      exact_mod_cast (show 0 < f s(y,z) from
        (hf.1.1 (G.mem_edgeSet.mpr (hz'.resolve_left a))).1)
  rw [zero x,zero y,show s(y,x) = s(x,y) from Sym2.eq_swap]
  linarith

theorem away (hc : G.Connected) (hn : 3 ≤ Fintype.card V) (x y : V) :
    ∃ z, z ≠ x ∧ z ≠ y ∧ (G.Adj x z ∨ G.Adj y z) := by
  have sub : ¬ (univ : Finset V) ⊆ {x,y} := by
    intro h
    have k := card_le_card h
    rw [card_univ] at k
    by_cases e : x = y
    · simp [e] at k
      omega
    simp [e] at k
    omega
  obtain ⟨w,hw,hwn⟩ := not_subset.mp sub
  obtain ⟨walk⟩ := hc x w
  obtain ⟨d,_,hi,ho⟩ := walk.exists_boundary_dart (↑({x,y} : Finset V)) (by simp) hwn
  simp at hi ho
  refine ⟨d.toProd.2,ho.1,ho.2,?_⟩
  rcases hi with h|h
  · left
    rw [← h]
    exact d.adj
  · right
    rw [← h]
    exact d.adj

structure Levels (G : SimpleGraph V) (r : V → ℕ) : Prop where
  range : ∀ v, r v ≤ 2
  some_top : ∃ v, r v = 2
  low : ∀ x, r x = 0 → ∀ y, G.Adj x y → r y = 2
  high : ∀ x, r x = 2 → ∀ y, r y ≠ 0 → x ≠ y → G.Adj x y

theorem lvl_lt (hc : G.Connected) (hn : 3 ≤ Fintype.card V) (L : Levels G r)
    (h : Best G r S f) (hr : r x < r y) : total G f x < total G f y := by
  have n : x ≠ y := by rintro rfl; omega
  apply total_lt h.ok n _ (away hc hn _ _)
  intro z zx zy hxz
  apply edge_order h hxz _ hr
  by_cases a : r x = 0
  · exact (L.high z (L.low x a z hxz) y (by omega) zy).symm
  · have b := L.range y
    apply L.high y (by omega) z _ zy.symm
    intro t
    have := L.low z t x hxz.symm
    omega

def Branch (G : SimpleGraph V) (r : V → ℕ) :=
  ∃ u v w, r u = 0 ∧ G.Adj u v ∧ G.Adj u w ∧ v ≠ w

def marked (G : SimpleGraph V) (r : V → ℕ) : Finset V :=
  if Branch G r then univ.filter fun x => r x = 0 else ∅

theorem unmarked (G : SimpleGraph V) (hr : r x ≠ 0) : x ∉ marked G r := by
  unfold marked
  split <;> simp [hr]

theorem low_ne (hc : G.Connected) (hn : 3 ≤ Fintype.card V) (L : Levels G r)
    (h : Best G r (marked G r) f) (hx : r x = 0) (hy : r y = 0) (ne : x ≠ y) :
    total G f x ≠ total G f y := by
  letI : Nontrivial V := ⟨⟨x,y,ne⟩⟩
  obtain ⟨a,ha⟩ := hc.preconnected.exists_adj_of_nontrivial x
  obtain ⟨b,hb⟩ := hc.preconnected.exists_adj_of_nontrivial y
  have ra := L.low x hx _ ha
  have rb := L.low y hy _ hb
  by_cases t : Branch G r
  · apply separate_in h ha hb _ _ (unmarked G (by omega)) (unmarked G (by omega)) ne
      (hx.trans hy.symm) (ra.trans rb.symm)
    · simp [marked,t,hx]
    · simp [marked,t,hy]
  have leaf {u v : V} (hu : r u = 0) (hv : G.Adj u v) : total G f u = f s(u,v) := by
    rw [total_all h.ok]
    apply sum_eq_single_of_mem v (mem_univ _)
    intro z hz nz
    have no : ¬ G.Adj u z := fun ha' => t ⟨u,z,v,hu,ha',hv,nz⟩
    rw [h.ok.2 _ (mt G.mem_edgeSet.mp no)]
    simp
  rw [leaf hx ha,leaf hy hb]
  intro eq
  have he := h.ok.1.injOn (G.mem_edgeSet.mpr ha) (G.mem_edgeSet.mpr hb)
    (show f s(x,a) = f s(y,b) by exact_mod_cast eq)
  rcases Sym2.eq_iff.mp he with ⟨e,_⟩|⟨e,_⟩
  · exact ne e
  · rw [e] at hx
    omega

theorem top_disjoint (L : Levels G r) (hx : r x = 2) (hy : r y = 2)
    (no : ¬ ∃ z, G.Adj x z ∧ G.Adj y z) :
    (∀ z, z ≠ x → z ≠ y → r z = 0) ∧ marked G r = ∅ := by
  have out (z : V) (zx : z ≠ x) (zy : z ≠ y) : r z = 0 := by
    by_contra n
    exact no ⟨z,L.high x hx z n zx.symm,L.high y hy z n zy.symm⟩
  refine ⟨out, if_neg ?_⟩
  rintro ⟨u,v,w,hu,hv,hw,n⟩
  have mem (j : V) (hj : G.Adj u j) : j = x ∨ j = y := by
    by_contra! neg
    have := L.low u hu _ hj
    have := out j neg.1 neg.2
    omega
  rcases mem v hv with rfl|rfl <;> rcases mem w hw with rfl|rfl
  · exact n rfl
  · exact no ⟨u,hv.symm,hw.symm⟩
  · exact no ⟨u,hw.symm,hv.symm⟩
  · exact n rfl

theorem other (hc : G.Connected) (hn : 3 ≤ Fintype.card V) (hf : good G f)
    (n : x ≠ y) (eq : total G f x = total G f y) : ∃ a, G.Adj x a ∧ a ≠ y := by
  by_contra! no
  apply (total_lt hf n _ (away hc hn x y)).ne eq
  intro z zx zy hz
  exact (zy (no z hz)).elim

theorem solution (hc : G.Connected) (hn : 3 ≤ Fintype.card V) (L : Levels G r) :
    ∃ f : Sym2 V → ℕ, Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
      Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e) := by
  obtain ⟨f,h⟩ := best G r (marked G r)
  refine ⟨f,h.ok.1,?_⟩
  intro x y e
  have eq : total G f x = total G f y := by
    have p := congrArg (Nat.cast : ℕ → ℤ) e
    simpa [total] using p
  by_contra ne
  have hr : r x = r y := by
    rcases lt_trichotomy (r x) (r y) with k|k|k
    · exact ((lvl_lt hc hn L h k).ne eq).elim
    · exact k
    · exact ((lvl_lt hc hn L h k).ne eq.symm).elim
  by_cases hx : r x = 0
  · exact low_ne hc hn L h hx (hr.symm.trans hx) ne eq
  have hy : r y ≠ 0 := hr ▸ hx
  by_cases shared : ∃ z, G.Adj x z ∧ G.Adj y z
  · obtain ⟨z,hxz,hyz⟩ := shared
    exact separate_out h hxz hyz (unmarked G hx) (unmarked G hy) ne hxz.ne hyz.ne
      hr rfl hx (Or.inl rfl) eq
  have tx : r x = 2 := by
    obtain ⟨z,hz⟩ := L.some_top
    by_contra no
    have zx : z ≠ x := fun e => no (e ▸ hz)
    have zy : z ≠ y := fun e => no (hr.trans (e ▸ hz))
    exact shared ⟨z,(L.high z hz _ hx zx).symm,(L.high z hz _ hy zy).symm⟩
  obtain ⟨out,empty⟩ := top_disjoint L tx (hr.symm.trans tx) shared
  obtain ⟨a,ha,ay⟩ := other hc hn h.ok ne eq
  obtain ⟨b,hb,bx⟩ := other hc hn h.ok (Ne.symm ne) eq.symm
  have ra := out a ha.ne.symm ay
  have rb := out b bx hb.ne.symm
  exact separate_out h ha hb (unmarked G hx) (unmarked G hy) ne bx.symm ay.symm
    hr (ra.trans rb.symm) hx (Or.inr ⟨empty,ra⟩) eq

end
end BarrusProof

open Finset

theorem Conjectures.AntimagicGraphs.BarrusSplitAndCanonicallyDecomposable : (
by
  let IsAntimagic : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ f : (Sym2 V → ℕ),
        Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
        Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e)
  let IsCliqueSet : ∀ {V : Type} (G : SimpleGraph V) (S : Finset V), Prop :=
    fun G S => ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v
  let IsSplitGraph : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ B : Finset V,
        IsCliqueSet G B ∧
        ∀ u ∉ B, ∀ v ∉ B, ¬ G.Adj u v
  let IsCanonicallyDecomposable : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ A B W : Finset V,
        Disjoint A B ∧ Disjoint A W ∧ Disjoint B W ∧
        A ∪ B ∪ W = Finset.univ ∧
        (A ∪ B).Nonempty ∧ W.Nonempty ∧
        IsCliqueSet G B ∧
        (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) ∧
        (∀ u ∈ B, ∀ w ∈ W, G.Adj u w) ∧
        (∀ u ∈ A, ∀ w ∈ W, ¬ G.Adj u w)
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → 3 ≤ Fintype.card V →
    (IsSplitGraph G ∨ IsCanonicallyDecomposable G) →
    IsAntimagic G
) := by
  intro AM Cq splitG decG V ft de G da hc hn hs
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have adj := hc.preconnected.exists_adj_of_nontrivial
  rcases hs with ⟨B,cl,ind⟩ | ⟨A,B,W,ab,aw,bw,cov,ne,_,cl,ind,full,sep⟩
  · let r (v : V) : ℕ := if v ∈ B then 2 else 0
    apply BarrusProof.solution (r := r) hc hn
    have low (v : V) (hv : r v = 0) (w : V) (hvw : G.Adj v w) : r w = 2 := by
      have nv : v ∉ B := by simpa [r] using hv
      have mw : w ∈ B := by by_contra n; exact ind v nv w n hvw
      simp [r,mw]
    refine ⟨?_,?_,low,?_⟩
    · intro v
      unfold r
      split <;> decide
    · obtain ⟨v⟩ := hc.nonempty
      obtain ⟨w,hw⟩ := adj v
      by_cases m : v ∈ B
      · exact ⟨v,by simp [r,m]⟩
      · exact ⟨w,low v (by simp [r,m]) w hw⟩
    · intro v hv w hw vw
      exact cl v (by simpa [r] using hv) w (by simpa [r] using hw) vw
  · let r (v : V) : ℕ := if v ∈ B then 2 else if v ∈ A then 0 else 1
    have rb (v : V) : r v = 2 ↔ v ∈ B := by
      dsimp [r]
      by_cases m : v ∈ B <;> by_cases n : v ∈ A <;> simp [m,n]
    have ra (v : V) : r v = 0 ↔ v ∈ A := by
      by_cases vA : v ∈ A
      · have vB := Finset.disjoint_left.mp ab vA
        simp [r,vB,vA]
      by_cases vB : v ∈ B <;> simp [r,vA,vB]
    have casesV (v : V) : (v ∈ A ∨ v ∈ B) ∨ v ∈ W := by
      simpa only [mem_union] using (show v ∈ A ∪ B ∪ W by rw [cov]; exact mem_univ _)
    have low (v : V) (hv : r v = 0) (w : V) (hvw : G.Adj v w) : r w = 2 := by
      have va := (ra v).mp hv
      rcases casesV w with (wa|wb)|ww
      · exact (ind v va w wa hvw).elim
      · exact (rb w).mpr wb
      · exact (sep v va w ww hvw).elim
    apply BarrusProof.solution (r := r) hc hn
    refine ⟨?_,?_,low,?_⟩
    · intro v
      dsimp [r]
      split_ifs <;> decide
    · obtain ⟨v,hv⟩ := ne
      rcases mem_union.mp hv with va | vb
      · obtain ⟨w,hw⟩ := adj v
        exact ⟨w,low v ((ra v).mpr va) w hw⟩
      · exact ⟨v,(rb v).mpr vb⟩
    · intro v hv w hw vw
      have vb := (rb v).mp hv
      rcases casesV w with (wa|wb)|ww
      · exact (hw ((ra w).mpr wa)).elim
      · exact cl v vb w wb vw
      · exact full v vb w ww
