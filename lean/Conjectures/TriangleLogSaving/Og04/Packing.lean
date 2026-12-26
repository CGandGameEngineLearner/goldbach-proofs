import Conjectures.TriangleLogSaving.Og04.Sparse

/- Adapted from carl-joseph-lee's WeightedRowLoss for the smaller test family
in OG04. The independent row argument uses the strictly positive tests, and
separation of the three distinguished points uses the atom pairs. -/

open Finset BalancedCuts
open TapeRigidity hiding Sparse Indexed Live independent live_fixed charge_tip no_small
  nesting zero_part forbid_anchor isolated_sum forbid_broken no_corner sharing no_double
  alone must_sit single_parent contradiction no_collision tradeoff

namespace OGWitness

variable {H : Family} {U L : Block} {i j p t : ℕ}

private structure Live (H : Family) (L : Block) : Prop extends Geometry H where
  count : H.card = 175
  recov : Sparse pts H
  lost : L ⊆ rows
  budget : L.card ≤ 27
  kept : ∀ p ∈ par, p ∉ L
  retained : ∀ i ∈ rows, i ∉ L → row i ∈ H

private theorem independent (g : Live H L) (mem : U ∈ H) (new : Fresh L U)
    {J : Block} (jk : J ⊆ kids) (cap : ReserveOK J) :
    ∃ d : Signal, (∀ p ∈ par, ∑ x ∈ row p, d x = 0) ∧
      (∀ i ∈ J, i ∉ L → ∑ x ∈ row i, d x = 0) ∧ ∑ x ∈ U, d x ≠ 0 := by
  obtain ⟨F,sub,nf,out,dis,proper,cross⟩ := clear_triple g.budget g.retained jk cap new
  let skip := insert U (F ∪ reserve J)
  have k : skip.card < H.card := by
    have := (card_image_le (s := J) (f := row)).trans cap.1
    have := (card_image_le (s := par) (f := row)).trans npar.le
    have r : (reserve J).card ≤ 41 := by
      unfold reserve
      have := card_union_le (par.image row) (J.image row)
      omega
    have := card_union_le F (reserve J)
    have t := card_insert_le U (F ∪ reserve J)
    rw [g.count]
    unfold skip
    omega
  obtain ⟨E,e,o⟩ := outside_card k
  simp only [skip,mem_insert,mem_union,not_or] at o
  have sub' : F ⊆ H.erase E :=
    fun S hS => mem_erase.mpr ⟨fun he => o.2.1 (he ▸ hS),sub hS⟩
  have size : H.card ≤ pts.card + 4 := by rw [g.count,pcard]
  have pos : 3 ≤ pts.card := by rw [pcard];decide
  have f := ((criterion (card_pos.mp (by omega)) g.dom size).mp
    (g.recov.strict pos)).2 E e F (mem_powerset.mpr sub') nf.le proper
      (fun _ hi _ hj n => Or.inl (cross _ hi _ hj n))
  let M := H.erase E \ F
  have hu : U ∈ M := mem_sdiff.mpr ⟨mem_erase.mpr ⟨Ne.symm o.1,mem⟩,out⟩
  have short : (M.erase U).card < pts.card := by
    have t := card_sdiff_add_card_eq_card sub'
    rw [card_erase_of_mem e,g.count,nf] at t
    rw [card_erase_of_mem hu,pcard]
    change M.card + 3 = 174 at t
    omega
  obtain ⟨d,⟨i,hi,di⟩,zero⟩ := null_read short
  have forces {S} (a : S ∈ H) (b : S ∈ reserve J) (ne : S ≠ U) :
      read pts S d = 0 := by
    apply zero
    exact mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨mem_erase.mpr
      ⟨fun u => o.2.2 (u ▸ b),a⟩,disjoint_right.mp dis b⟩⟩
  have pa (p : ℕ) (hp : p ∈ par) : read pts (row p) d = 0 :=
    forces (g.parent p hp) (mem_union_left _ (mem_image_of_mem row hp))
      (new _ (par_rows hp) (g.kept p hp))
  have z := from_reads pa
  have test {S} (a : S ∈ H) : read pts S d = 0 ↔ ∑ x ∈ S, d x = 0 := by
    rw [zero_iff,inter_eq_right.mpr (mem_powerset.mp (g.dom a)),z]
    norm_num
  refine ⟨d,fun p hp => (test (g.parent _ hp)).mp (pa _ hp),?_,?_⟩
  · intro j hj jn
    have a := g.retained j (kids_rows (jk hj)) jn
    exact (test a).mp (forces a (mem_union_right _ (mem_image_of_mem row hj))
      (new _ (kids_rows (jk hj)) jn))
  · intro bad
    apply di
    apply f d _ i hi
    intro S hS
    by_cases h : S = U
    · rw [h]
      exact (test mem).mpr bad
    · exact zero S (mem_erase.mpr ⟨h,hS⟩)

section Window
variable {G : Type} [AddCommGroup G]
open scoped Classical

private lemma live_fixed (g : Live H L) {a : ℕ → G} (w : neutral H a) :
    fixed L ⊆ blank a := by
  intro t h
  exact mem_filter.mpr ⟨fixed_sub L h,fixed_zero (fun j hj e => w _ (g.retained _ hj e)) h⟩

private lemma charge_tip (g : Live H L) {a : ℕ → G} (w : neutral H a)
    (pi : i ∈ pairs) (cp : base i ∈ clean L) (li : i ∈ L)
    (reg : owner i ∉ repeated L) (br : gap (owner i) ∉ blank a) :
    a (tip i) ≠ 0 := by
  intro zero
  have rr := live_fixed g w (mem_union_left _ (mem_image_of_mem gap cp))
  have r : a (pivot i) = 0 := (mem_filter.mp rr).2
  apply br
  refine mem_filter.mpr ⟨gp (own i),cancel_gap (own i) (w _ (g.parent _ (own i))) ?_⟩
  intro j hj
  by_cases h : j ∈ L
  · have e := at_most_one reg li h (unchild hj).2
    rw [e,tip_sum _ pi,r,zero,zero_add]
  · exact w _ (g.retained _ (kids_rows (unchild hj).1) h)

/-- No new row is an old forced singleton, or the union of two such
singletons when one of them is a clean pivot. -/
private lemma no_small (g : Live H L) (mem : U ∈ H) (new : Fresh L U)
    (hp : p ∈ clean L) (sub : U ⊆ {gap p,t}) (m : t ∈ fixed L) : False := by
  obtain ⟨J,jk,n,cost,holdJ⟩ := hold m
  have pp := clean_sub hp
  have cap : (below p ∪ J).card ≤ 13 :=
    (card_union_le _ _).trans (Nat.add_le_add (sizes.2.2 _ pp) n)
  obtain ⟨d,pa,ki,bad⟩ := independent g mem new (union_subset (filter_subset _ _) jk)
    ⟨cap,(toll_union _ _).trans (Nat.add_le_add (toll_below pp) cost)⟩
  have z := cancel_gap pp (pa _ pp) fun i h =>
    ki i (mem_union_left J h) (untouched hp (unchild h).2)
  have a := holdJ d pa fun i h => ki i (mem_union_right _ h)
  apply bad
  apply sum_eq_zero
  intro x hx
  have h := sub hx
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl
  · exact z
  · exact a

end Window

/-- A new row sitting in only one parent is comparable with each old
child it touches. -/
private lemma nesting (g : Live H L) (mem : U ∈ H) (loc : Local p U)
    (hi : i ∈ below p) (live : i ∉ L) (no : ¬ U ⊆ row i)
    {y} (yi : y ∈ row i) (yu : y ∈ U) : row i ⊆ U := by
  obtain ⟨ki,ip⟩ := unchild hi
  have hp : p ∈ par := ip ▸ own i
  obtain ⟨q,hq,r,hr,qp,rp,qr,yq,yr⟩ := neighbors hp (loc.1 yu)
  obtain ⟨v,qv,pv,rv⟩ := exclusive hq hp hr qp qr
  obtain ⟨w,rw,pw,qw⟩ := exclusive hr hp hq rp qr.symm
  have vi : v ∉ row i := fun h => pv (inside hi h)
  have wi : w ∉ row i := fun h => pw (inside hi h)
  have f : Fork pts H (row i) (row q) (row r) y := by
    refine ⟨⟨g.retained _ (kids_rows ki) live,g.parent _ hq,g.parent _ hr⟩,
      ⟨yi,yq,yr⟩,separate_child ki hq hr (ip ▸ qp.symm) (ip ▸ rp.symm) yi yq yr,
      ⟨v,qv,vi,rv⟩,⟨w,rw,wi,qw⟩,?_⟩
    have := (sizes.2.1 _ ki).2
    have := (sizes.1 _ hq).2
    have := (sizes.1 _ hr).2
    omega
  rcases forkSmall f pcard (g.short _ mem) g.dom g.free mem yu
    ⟨v,qv,vi,rv,fun h => pv (loc.1 h)⟩ ⟨w,rw,wi,qw,fun h => pw (loc.1 h)⟩ with a|a|a|a
  · exact (no a).elim
  · exact a
  · exact (qp (loc.2 _ hq a)).elim
  · exact (rp (loc.2 _ hr a)).elim

private lemma zero_part {G : Type} [AddCommGroup G] (g : Live H L) (mem : U ∈ H) (loc : Local p U)
    (hi : i ∈ below p) (live : i ∉ L) (no : ¬ U ⊆ row i)
    {w : ℕ → G} (z : ∑ x ∈ row i, w x = 0) : ∑ x ∈ row i, restrictTo U w x = 0 := by
  by_cases meet : ∃ x ∈ row i, x ∈ U
  · obtain ⟨x,xi,xu⟩ := meet
    have whole := nesting g mem loc hi live no xi xu
    rw [← z]
    exact sum_congr rfl fun x hx => ite_eq_left (whole hx)
  · exact sum_eq_zero fun x hx => ite_eq_right (show x ∉ U from fun m => meet ⟨x,hx,m⟩)

private lemma forbid_anchor (g : Live H L) (mem : U ∈ H) (new : Fresh L U)
    (loc : Local p U) (cl : p ∈ clean L) (a : gap p ∈ U) : False := by
  have hp := clean_sub cl
  obtain ⟨d,pa,ki,bad⟩ := independent g mem new (show below p ⊆ kids from filter_subset _ _)
    ⟨(sizes.2.2 _ hp).trans (by decide),(toll_below hp).trans (by decide)⟩
  have z (j) (hj : j ∈ below p) := ki j hj (untouched cl (unchild hj).2)
  have y : restrictTo U d (gap p) = 0 := by
    simp [restrictTo,cancel_gap hp (pa p hp) z]
  apply bad
  rw [part_sum loc hp,y,zero_add]
  exact sum_eq_zero fun j hj =>
    zero_part g mem loc hj (untouched cl (unchild hj).2) (fun h => gap_miss hp hj (h a)) (z _ hj)

/-- Within a parent with a broken two-point row the only possible extra
terms come from the pivot and the other two distinguished points. -/
private lemma isolated_sum {G : Type} [AddCommGroup G] (g : Live H L) (mem : U ∈ H)
    (loc : Local (owner i) U) (pi : i ∈ pairs) (li : i ∈ L)
    (reg : owner i ∉ repeated L) (xu : pivot i ∈ U)
    {w : ℕ → G} (zero : ∀ j ∈ below (owner i), j ∉ L → ∑ x ∈ row j, w x = 0) :
    ∑ x ∈ U, w x = restrictTo U w (gap (owner i)) +
      (w (pivot i) + restrictTo U w (tip i)) := by
  rw [part_sum loc (own i),sum_eq_single_of_mem i (child (pair_kid pi))]
  · rw [tip_sum _ pi]
    simp [restrictTo,xu]
  · intro j hj ne
    have la : j ∉ L := fun h => ne (at_most_one reg li h (unchild hj).2)
    have no : ¬ U ⊆ row j := fun h =>
      ne (child_unique hj (child (pair_kid pi)) (h xu) (in_pair pi).1)
    exact zero_part g mem loc hj la no (zero j hj la)

private lemma forbid_broken {G : Type} [AddCommGroup G] {a : ℕ → G}
    (g : Live H L) (w : neutral H a) (mem : U ∈ H) (new : Fresh L U)
    (loc : Local (owner i) U) (pi : i ∈ pairs) (li : i ∈ L)
    (cp : base i ∈ clean L) (reg : owner i ∉ repeated L) (xu : pivot i ∈ U)
    (bright : gap (owner i) ∉ blank a)
    (lack : gap (owner i) ∉ U ∨ tip i ∉ U) : False := by
  classical
  have active : a (gap (owner i)) ≠ 0 :=
    fun e => bright (mem_filter.mpr ⟨gp (own i),e⟩)
  have tip_live := charge_tip g w pi cp li reg bright
  have z := live_fixed g w (mem_union_left _ (mem_image_of_mem gap cp))
  have x0 : a (pivot i) = 0 := (mem_filter.mp z).2
  have h := isolated_sum g mem loc pi li reg xu (w := a)
    (fun j hj n => w _ (g.retained _ (kids_rows (unchild hj).1) n))
  rw [w _ mem,x0,zero_add] at h
  have off : gap (owner i) ∉ U ∧ tip i ∉ U := by
    by_cases b : gap (owner i) ∈ U <;> by_cases t : tip i ∈ U <;>
      simp [restrictTo,b,t,Ne.symm active,Ne.symm tip_live] at lack h ⊢
  have cap : (below (base i) ∪ below (owner i)).card ≤ 13 := by
    have l := sizes.2.2 _ (baseP pi)
    have r := sizes.2.2 _ (own i)
    have := card_union_le (below (base i)) (below (owner i))
    omega
  have sub : below (base i) ∪ below (owner i) ⊆ kids :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  obtain ⟨d,pa,ki,bad⟩ := independent g mem new sub ⟨cap,by
    have := toll_union (below (base i)) (below (owner i))
    have := toll_below (baseP pi)
    have := toll_below (own i)
    omega⟩
  have dx := cancel_gap (baseP pi) (pa _ (baseP pi)) fun j hj =>
    ki _ (mem_union_left _ hj) (untouched cp (unchild hj).2)
  apply bad
  rw [isolated_sum g mem loc pi li reg xu (w := d)
    (fun j hj => ki j (mem_union_right _ hj))]
  simp [restrictTo,pivot,off.1,off.2,dx]

/-- A point shared by two children and a third parent. Their two
private witnesses are both outside the intersection of the owners. -/
private lemma no_corner {b c : ℕ} (g : Live H L) (u : U ∈ H)
    (hi : i ∈ below b) (hj : j ∈ below c) (hp : p ∈ par)
    (bc : b ≠ c) (bp : b ≠ p) (cp : c ≠ p)
    (li : i ∉ L) (lj : j ∉ L)
    (ub : U ⊆ row b) (uc : U ⊆ row c)
    (ui : ¬ U ⊆ row i) (uj : ¬ U ⊆ row j) (up : ¬ U ⊆ row p)
    (ti : t ∈ row i) (tj : t ∈ row j) (tp : t ∈ row p) (tu : t ∈ U) : False := by
  obtain ⟨ki,ib⟩ := unchild hi
  obtain ⟨kj,jc⟩ := unchild hj
  have bh : b ∈ par := ib ▸ own i
  have ch : c ∈ par := jc ▸ own j
  obtain ⟨v,vb,vc,vp⟩ := separate_child ki ch hp (ib ▸ bc) (ib ▸ bp)
    ti (inside hj tj) tp
  obtain ⟨w,wc,wb,wp⟩ := separate_child kj bh hp (jc ▸ bc.symm) (jc ▸ cp)
    tj (inside hi ti) tp
  obtain ⟨z,zp,zb,zc⟩ := exclusive hp bh ch bp.symm cp.symm
  have vi : v ∉ row j := fun m => vc (inside hj m)
  have wj : w ∉ row i := fun m => wb (inside hi m)
  have fork : Fork pts H (row p) (row i) (row j) t := by
    refine ⟨⟨g.parent _ hp,g.retained _ (kids_rows ki) li,g.retained _ (kids_rows kj) lj⟩,
      ⟨tp,ti,tj⟩,⟨z,zp,fun h => zb (inside hi h),fun h => zc (inside hj h)⟩,
      ⟨v,vb,vp,vi⟩,⟨w,wc,wp,wj⟩,?_⟩
    have := (sizes.1 _ hp).2
    have := (sizes.2.1 _ ki).2
    have := (sizes.2.1 _ kj).2
    omega
  rcases forkSmall fork pcard (g.short _ u) g.dom g.free u tu
    ⟨v,vb,vp,vi,fun m => vc (uc m)⟩ ⟨w,wc,wp,wj,fun m => wb (ub m)⟩ with e|e|e|e
  · exact up e
  · exact zb (ub (e zp))
  · exact ui e
  · exact uj e

private lemma sharing {Z : Block} (s : Selected L Z i) (g : Live H L) (u : U ∈ H)
    (xu : pivot i ∈ U) (ub : U ⊆ row (owner i)) (uc : U ⊆ row (owner (mate i)))
    {t} (tu : t ∈ U) (ne : t ≠ pivot i) :
    mate i ∉ L ∧ U ⊆ {pivot i,t} := by
  have pi := broken_pair s.brokenRow
  have mi := mateP pi
  have bc := own_ne pi
  have xb := in_owner pi
  have xc := uc xu
  have both {y} (yu : y ∈ U) (yn : y ≠ pivot i) (p : ℕ) (hp : p ∈ par) :
      y ≠ gap p := by
    intro e
    apply yn
    rw [e]
    exact noPivot i pi p hp (e ▸ ub yu) (e ▸ uc yu)
  have must {y} (yu : y ∈ U) (yn : y ≠ pivot i) :
      ∃ j ∈ below (owner (mate i)), y ∈ row j ∧ j ∈ L ∧ j ≠ mate i := by
    have yb := ub yu
    have yc := uc yu
    obtain ⟨k,hk,yk⟩ := child_at (own i) yb (both yu yn _ (own i))
    obtain ⟨j,hj,yj⟩ := child_at (own (mate i)) yc (both yu yn _ (own (mate i)))
    obtain ⟨p,hp,pb,pc,yp⟩ := last_neighbor (own i) (owner (mate i)) yb
    have xp : pivot i ∉ row p := by
      intro v
      have f := stems_mem.mpr ⟨hp,v⟩
      rw [pivotStems pi] at f
      simp only [mem_insert,mem_singleton,pb,pc,or_false] at f
      exact yn (privateEdge pi (f ▸ yp) yb)
    have xk : pivot i ∉ row k := fun h =>
      yn (transversal (unchild hk).1 (own (mate i))
        (fun e => bc ((unchild hk).2.symm.trans e)) yk yc h xc)
    have xj : pivot i ∉ row j := fun h =>
      yn (transversal (unchild hj).1 (own i)
        (fun e => bc.symm ((unchild hj).2.symm.trans e)) yj yb h xb)
    have lk : k ∉ L := by
      intro m
      have e := at_most_one s.left (broken_lost s.brokenRow) m (unchild hk).2
      exact xk (e.symm ▸ (in_pair pi).1)
    refine ⟨j,hj,yj,?_,?_⟩
    · by_contra n
      exact no_corner g u hk hj hp bc pb.symm pc.symm lk n ub uc
        (fun h => xk (h xu)) (fun h => xj (h xu)) (fun h => xp (h xu)) yk yj yp yu
    · intro e
      apply xj
      rw [e,← pivot_mate pi]
      exact (in_pair mi).1
  obtain ⟨j,hj,tj,lj,jm⟩ := must tu ne
  refine ⟨fun m => jm (at_most_one s.right m lj (unchild hj).2),?_⟩
  intro y hy
  rw [mem_insert,mem_singleton]
  by_cases h : y = pivot i
  · exact Or.inl h
  obtain ⟨v,hv,yv,lv,_⟩ := must hy h
  have e : v = j := by
    have light : owner j ∉ repeated L := (unchild hj).2.symm ▸ s.right
    exact at_most_one light lj lv ((unchild hv).2.trans (unchild hj).2.symm)
  exact Or.inr (transversal (unchild hj).1 (own i)
    (fun d => bc.symm ((unchild hj).2.symm.trans d)) (e ▸ yv) (ub hy) tj (ub tu))


private lemma no_double {G : Type} [AddCommGroup G] {a : ℕ → G} (s : Selected L (blank a) i)
    (g : Live H L) (w : neutral H a) (u : U ∈ H) (new : Fresh L U)
    (xu : pivot i ∈ U) (ub : U ⊆ row (owner i)) (uc : U ⊆ row (owner (mate i))) :
    False := by
  classical
  have cl := broken_base s.brokenRow
  have m : pivot i ∈ fixed L := mem_union_left _ (mem_image_of_mem gap cl)
  by_cases small : U ⊆ {pivot i}
  · exact no_small g u new cl (t := pivot i) (fun _ hy => mem_insert_of_mem (small hy)) m
  obtain ⟨t,ht⟩ := sdiff_nonempty.mpr small
  simp only [mem_sdiff,mem_singleton] at ht
  obtain ⟨live,sub⟩ := sharing s g u xu ub uc ht.1 ht.2
  have e : U = {pivot i,t} := Subset.antisymm sub (by simp [insert_subset_iff,xu,ht.1])
  have z : a (pivot i) = 0 := (mem_filter.mp (live_fixed g w m)).2
  have k := w _ u
  rw [e,sum_pair (Ne.symm ht.2),z,zero_add] at k
  have d := mem_powerset.mp (g.dom u) ht.1
  exact no_small g u new cl sub (s.rigid t (mem_filter.mpr ⟨d,k⟩)
    live ht.2 (ub ht.1) (uc ht.1))

private lemma alone (g : Live H L) (u : U ∈ H) (new : Fresh L U) (cp : base i ∈ clean L)
    (xu : pivot i ∈ U) (sub : U ⊆ {pivot i}) : False := by
  have m : pivot i ∈ fixed L := mem_union_left _ (mem_image_of_mem gap cp)
  have e : U = {pivot i} := Subset.antisymm sub (singleton_subset_iff.mpr xu)
  exact no_small g u new cp (t := pivot i)
    (by rw [e];exact singleton_subset_iff.mpr (mem_insert_self _ _)) m

private lemma must_sit (g : Live H L) (mem : U ∈ H) (new : Fresh L U) :
    ∃ p ∈ par, U ⊆ row p := by
  by_contra! wide
  obtain ⟨d,pa,_,bad⟩ := independent g mem new (empty_subset kids) reserveEmpty
  exact bad (wide_zero g.toGeometry mem wide pa)

private lemma single_parent {G : Type} [AddCommGroup G] {a : ℕ → G} (s : Selected L (blank a) i)
    (g : Live H L) (w : neutral H a) (u : U ∈ H) (new : Fresh L U) (xu : pivot i ∈ U) :
    Local (base i) U ∨ Local (owner i) U ∨ Local (owner (mate i)) U := by
  have pi := broken_pair s.brokenRow
  have cp := broken_base s.brokenRow
  have ys : ∃ y ∈ U, y ≠ pivot i := by
    by_contra! no
    exact alone g u new cp xu fun _ h => mem_singleton.mpr (no _ h)
  obtain ⟨y,yu,yn⟩ := ys
  have al (sub : U ⊆ row (base i)) (b : U ⊆ row (owner i)) :=
    yn (privateEdge pi (sub yu) (b yu))
  have ar (sub : U ⊆ row (base i)) (b : U ⊆ row (owner (mate i))) : False := by
    apply yn
    rw [← pivot_mate pi]
    exact privateEdge (mateP pi) (by rw [sameBase pi]; exact sub yu) (b yu)
  have bc := no_double s g w u new xu
  have pick {p} (hp : p ∈ par) (sub : U ⊆ row p) :
      p = base i ∨ p = owner i ∨ p = owner (mate i) := by
    have k := stems_mem.mpr ⟨hp,sub xu⟩
    simpa only [pivotStems pi,mem_insert,mem_singleton] using k
  obtain ⟨p,hp,sub⟩ := must_sit g u new
  rcases pick hp sub with rfl|rfl|rfl
  · left
    refine ⟨sub,?_⟩
    intro q hq h
    rcases pick hq h with e|e|e
    · exact e
    · exact (al sub (e ▸ h)).elim
    · exact (ar sub (e ▸ h)).elim
  · right; left
    refine ⟨sub,?_⟩
    intro q hq h
    rcases pick hq h with e|e|e
    · exact (al (e ▸ h) sub).elim
    · exact e
    · exact (bc sub (e ▸ h)).elim
  · right; right
    refine ⟨sub,?_⟩
    intro q hq h
    rcases pick hq h with e|e|e
    · exact (ar (e ▸ h) sub).elim
    · exact (bc (e ▸ h) sub).elim
    · exact e

/-- Erase the clean base. The one missing arm admits no valid replacement. -/
private lemma contradiction {G : Type} [AddCommGroup G] {a : ℕ → G} (s : Selected L (blank a) i)
    (g : Live H L) (w : neutral H a) : False := by
  have pi := broken_pair s.brokenRow
  have cp := broken_base s.brokenRow
  have li := broken_lost s.brokenRow
  have mi := mateP pi
  have xy : pivot i ≠ gap (owner i) :=
    fun e => base_ne pi (armUnique.1 _ (baseP pi) _ (own i) e)
  obtain ⟨U,hu,sep⟩ := g.recov.separate (g.parent _ (baseP pi))
    (gp (baseP pi)) (gp (own i)) (tip_pt mi) xy (gap_tip (baseP pi) mi) (gap_tip (own i) mi)
  obtain ⟨ne,u⟩ := mem_erase.mp hu
  have new : Fresh L U := by
    intro j hj lj e
    subst U
    rcases sep with ⟨x,y,z⟩|⟨_,y,z⟩
    · exact (old_exclusive pi hj x y z).elim (fun eq => ne (congrArg row eq))
        (fun eq => lj (eq.symm ▸ li))
    · rcases all_rows hj with h|h
      · exact no_reverse pi h Subset.rfl y z
      · exact no_reverse pi (own j) (inside (child h)) y z
  rcases sep with ⟨x,y,z⟩|⟨_,y,z⟩
  · rcases single_parent s g w u new x with loc|loc|loc
    · exact forbid_anchor g u new loc cp x
    · exact forbid_broken g w u new loc pi li cp s.left x s.bright (.inl y)
    · have xm : pivot (mate i) ∈ U := by rw [pivot_mate pi]; exact x
      by_cases m : mate i ∈ L
      · exact forbid_broken g w u new loc mi m (by rw [sameBase pi];exact cp)
          s.right xm (s.other m) (.inr z)
      have sub : U ⊆ row (mate i) := by
        by_contra no
        exact z (nesting g u loc (child (pair_kid mi)) m no (in_pair mi).1 xm (in_pair mi).2)
      apply alone g u new cp x
      intro t ht
      have b := sub ht
      rw [pair_row mi,pivot_mate pi,mem_insert,mem_singleton] at b
      exact mem_singleton.mpr (b.resolve_right (fun e => z (e ▸ ht)))
  · obtain ⟨p,hp,sub⟩ := must_sit g u new
    exact no_reverse pi hp sub y z

variable {α : Type} [DecidableEq α] {M : Finset α} {c : α → Block}

/-- Any collision in the unsigned measurements spends an extra row of rank,
even if the colliding indices are kept during the erasure. -/
lemma no_collision (count : M.card = 175) (dom : M.image c ⊆ pts.powerset)
    (recov : Indexed M c) (n : L.card ≤ 27)
    (ret : ∀ i ∈ rows, i ∉ L → row i ∈ M.image c) : Set.InjOn c (↑M : Set α) := by
  have fresh : Fresh L pts := by
    intro i hi _ e
    rcases all_rows hi with hp|hk
    · have h := (sizes.1 i hp).2
      rw [e,pcard] at h
      omega
    · have h := (sizes.2.1 i hk).2
      rw [e,pcard] at h
      omega
  obtain ⟨F,sub,nf,_,_,proper,cross⟩ := clear_triple n ret (empty_subset kids) reserveEmpty fresh
  obtain ⟨m,pos,bal⟩ := threeMass nf.le (D := pts) (by
    intro S hs
    have incl := mem_powerset.mp (dom (sub hs))
    rw [Split,inter_eq_right.mpr incl]
    exact ⟨nonempty_iff_ne_empty.mpr (proper S hs).1,
      nonempty_iff_ne_empty.mpr (fun e =>
        (proper S hs).2 (Subset.antisymm incl (sdiff_eq_empty_iff_subset.mp e)))⟩)
    (fun _ hs _ ht ne => .inl (cross _ hs _ ht ne))
  have rank (E) (e : E ∈ M) : 171 ≤ ((M.erase E).image c \ F).card := by
    by_contra! bad
    obtain ⟨d,⟨x,hx,b⟩,h⟩ := null_read (show ((M.erase E).image c \ F).card < pts.card from
      by rwa [pcard])
    have strict (w v : Signal) (p : ∀ x ∈ pts, 0 < w x ∧ 0 < v x)
        (eq : ∀ S ∈ (M.erase E).image c, read pts S w ^ 2 = read pts S v ^ 2) :
        ∀ y ∈ pts, w y = v y := by
      exact recov E e w v (.inl ⟨fun i hi => (p i hi).1,fun i hi => (p i hi).2⟩)
        (fun _ hU => eq _ (mem_image_of_mem c hU))
    exact b (perturb pos bal strict d h x hx)
  intro V hv W hw f
  obtain ⟨S,hs,hv'⟩ := outside_card (show ({c V} : Family).card < ((M.erase V).image c \ F).card
    by have := rank V hv;rw [card_singleton];omega)
  obtain ⟨es,ns⟩ := mem_sdiff.mp hs
  obtain ⟨E,he,rfl⟩ := mem_image.mp es
  have e := mem_of_mem_erase he
  have keep : F ⊆ (M.erase E).image c := by
    intro T ht
    obtain ⟨U,hu,rfl⟩ := mem_image.mp (sub ht)
    exact mem_image_of_mem c (mem_erase.mpr ⟨fun z => ns (z ▸ ht),hu⟩)
  have sz := card_sdiff_add_card_eq_card keep
  have r := rank E e
  have lim := card_image_le (s := M.erase E) (f := c)
  have k := card_erase_of_mem e
  have inj := card_image_iff.mp (show ((M.erase E).image c).card = (M.erase E).card by omega)
  have ne : c E ≠ c V := fun a => hv' (mem_singleton.mpr a)
  exact inj (mem_erase.mpr ⟨fun a => ne (congrArg c a.symm),hv⟩)
    (mem_erase.mpr ⟨fun a => ne ((congrArg c a.symm).trans f.symm),hw⟩) f

/-- Arbitrary additive conservation laws cost at least a half unit per
isolated broken arm in addition to the immediate singleton constraints. -/
theorem tradeoff {G : Type} [AddCommGroup G] (a : ℕ → G)
    (count : M.card = 175) (dom : M.image c ⊆ pts.powerset)
    (short : ∀ U ∈ M.image c, U.card ≤ 85) (recov : Indexed M c)
    (w : neutral (M.image c) a)
    (lost : L ⊆ rows) (retained : ∀ i ∈ rows, i ∉ L → row i ∈ M.image c)
    (kept : ∀ p ∈ par, p ∉ L) :
    168 ≤ 2 * (blank a).card + loss L := by
  classical
  by_contra! cap
  have sub : fixed L ⊆ blank a := fun _ ht =>
    mem_filter.mpr ⟨fixed_sub L ht,fixed_zero (fun j hj lj => w _ (retained _ hj lj)) ht⟩
  have budget := limited sub cap
  have inj := no_collision count dom recov budget retained
  have nh := (card_image_of_injOn inj).trans count
  have strict : Sparse pts (M.image c) := by
    intro S hs w v pair eq
    obtain ⟨E,e,rfl⟩ := mem_image.mp hs
    apply recov E e w v pair
    intro U hu
    obtain ⟨ne,h⟩ := mem_erase.mp hu
    exact eq _ (mem_erase.mpr ⟨fun f => ne (inj h e f),mem_image_of_mem c h⟩)
  obtain ⟨i,s⟩ := selection (filter_subset _ _) cap sub
  have len : 3 ≤ pts.card := by rw [pcard];decide
  have g : Live (M.image c) L :=
    ⟨⟨dom,short,fun p hp => retained p (par_rows hp) (kept p hp),
      fourFree (card_pos.mp (by omega)) dom (by rw [nh,pcard]) (strict.strict len)⟩,
      nh,strict,lost,budget,kept,retained⟩
  exact contradiction s g w

end OGWitness
