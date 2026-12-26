import Conjectures.TriangleLogSaving.Og04.Sparse
import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Complete

/- Specialization of JD04, RowControl (wcwishson). Only the recovery-dependent
   arguments change. The original finite certificates are imported unchanged. -/

section
noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04

structure TestState (f : ℕ → ℕ) (L : Block) (H : Family) : Prop where
  image : pts.image f = rowset
  inj : Set.InjOn f (↑pts : Set ℕ)
  dom : H ⊆ pts.powerset
  short : ∀ U ∈ H, U.card ≤ 85
  count : H.card = 175
  recov : OGWitness.Sparse pts H
  free : FourFree pts H
  laws : neutral H (label f)
  lost : L ⊆ rows
  ten : L.card ≤ 10
  flaws : JRSeven.flaws f ⊆ L
  ret : ∀ i ∈ rows, i ∉ L → row i ∈ H
  absent : ∀ i ∈ L, row i ∉ H
  parentLoss : ∃ p ∈ par, p ∈ L

end TapeRigidity.JD04
end
end
section
open Finset BalancedCuts
namespace TapeRigidity.JD04
variable {f : ℕ → ℕ} {L U : Block} {H : Family} {p q r i j x t : ℕ}

lemma direction_tests (g : TestState f L H) (cov : Covered L x)
    (hp : p ∈ par) (hq : q ∈ par) (hr : r ∈ par) (pq : p ≠ q) (pr : p ≠ r)
    (xp : x ∈ row p) (xq : x ∈ row q) (xr : x ∈ row r) :
    ∃ A ∈ H, A ⊆ row p ∧ x ∈ A ∧ A.card ≤ 22 ∧ ∃ a ∈ A, a ∉ row q ∧ a ∉ row r := by
  by_cases lost : p ∈ L
  · obtain ⟨k,hk,xk,kl⟩ := cov p hp xp lost
    obtain ⟨kc,kp⟩ := unchild hk
    exact ⟨row k,g.ret k (kids_rows kc) kl,inside hk,xk,
      (sizes.2.1 k kc).2.trans (by decide),
      separate_child kc hq hr (kp ▸ pq) (kp ▸ pr) xk xq xr⟩
  · exact ⟨row p,g.ret p (par_rows hp) lost,Subset.refl _,xp,
      (sizes.1 p hp).2,exclusive hp hq hr pq pr⟩

lemma nesting_tests (g : TestState f L H) (mem : U ∈ H) (loc : Local p U)
    (hi : i ∈ below p) (live : i ∉ L) (no : ¬ U ⊆ row i)
    {y : ℕ} (yi : y ∈ row i) (yu : y ∈ U) (cov : Covered L y) : row i ⊆ U := by
  obtain ⟨ki,ip⟩ := unchild hi
  have hp : p ∈ par := ip ▸ own i
  have yp := loc.1 yu
  obtain ⟨q,hq,r,hr,qp,rp,qr,yq,yr⟩ := neighbors hp yp
  obtain ⟨B,hB,sB,yB,cB,v,vB,vp,vr⟩ := direction_tests g cov hq hp hr qp qr yq yp yr
  obtain ⟨C,hC,sC,yC,cC,w,wC,wp,wq⟩ := direction_tests g cov hr hp hq rp qr.symm yr yp yq
  obtain ⟨a,ai,aq,ar⟩ := separate_child ki hq hr (ip ▸ qp.symm) (ip ▸ rp.symm) yi yq yr
  have vi : v ∉ row i := fun h => vp (inside hi h)
  have wi : w ∉ row i := fun h => wp (inside hi h)
  have vc : v ∉ C := fun h => vr (sC h)
  have wb : w ∉ B := fun h => wq (sB h)
  have fork : Fork pts H (row i) B C y := by
    refine ⟨⟨g.ret _ (kids_rows ki) live,hB,hC⟩,⟨yi,yB,yC⟩,
      ⟨a,ai,fun h => aq (sB h),fun h => ar (sC h)⟩,⟨v,vB,vi,vc⟩,⟨w,wC,wi,wb⟩,?_⟩
    have := (sizes.2.1 _ ki).2
    omega
  rcases forkSmall fork pcard (g.short _ mem) g.dom g.free mem yu
    ⟨v,vB,vi,vc,fun h => vp (loc.1 h)⟩ ⟨w,wC,wi,wb,fun h => wp (loc.1 h)⟩ with a|a|a|a
  · exact (no a).elim
  · exact a
  · exact (qp (loc.2 _ hq (a.trans sB))).elim
  · exact (rp (loc.2 _ hr (a.trans sC))).elim

lemma no_corner_tests {b c : ℕ} (g : TestState f L H) (u : U ∈ H)
    (hi : i ∈ below b) (hj : j ∈ below c) (hp : p ∈ par)
    (bc : b ≠ c) (bp : b ≠ p) (cp : c ≠ p)
    (li : i ∉ L) (lj : j ∉ L)
    (ub : U ⊆ row b) (uc : U ⊆ row c)
    (ui : ¬ U ⊆ row i) (uj : ¬ U ⊆ row j) (up : ¬ U ⊆ row p)
    (ti : t ∈ row i) (tj : t ∈ row j) (tp : t ∈ row p) (tu : t ∈ U)
    (cov : Covered L t) : False := by
  obtain ⟨ki,ib⟩ := unchild hi
  obtain ⟨kj,jc⟩ := unchild hj
  have bh : b ∈ par := ib ▸ own i
  have ch : c ∈ par := jc ▸ own j
  obtain ⟨v,vb,vc,vp⟩ := separate_child ki ch hp (ib ▸ bc) (ib ▸ bp) ti (uc tu) tp
  obtain ⟨w,wc,wb,wp⟩ := separate_child kj bh hp (jc ▸ bc.symm) (jc ▸ cp) tj (ub tu) tp
  obtain ⟨A,hA,sA,tA,cA,z,zA,zb,zc⟩ :=
    direction_tests g cov hp bh ch bp.symm cp.symm tp (ub tu) (uc tu)
  have vi : v ∉ row j := fun m => vc (inside hj m)
  have wj : w ∉ row i := fun m => wb (inside hi m)
  have va : v ∉ A := fun h => vp (sA h)
  have wa : w ∉ A := fun h => wp (sA h)
  have fork : Fork pts H A (row i) (row j) t := by
    refine ⟨⟨hA,g.ret _ (kids_rows ki) li,g.ret _ (kids_rows kj) lj⟩,
      ⟨tA,ti,tj⟩,⟨z,zA,fun h => zb (inside hi h),fun h => zc (inside hj h)⟩,
      ⟨v,vb,va,vi⟩,⟨w,wc,wa,wj⟩,?_⟩
    have := (sizes.2.1 _ ki).2
    have := (sizes.2.1 _ kj).2
    omega
  rcases forkSmall fork pcard (g.short _ u) g.dom g.free u tu
    ⟨v,vb,va,vi,fun m => vc (uc m)⟩ ⟨w,wc,wa,wj,fun m => wb (ub m)⟩ with e|e|e|e
  · exact up (e.trans sA)
  · exact zb (ub (e zA))
  · exact ui e
  · exact uj e

end TapeRigidity.JD04
end
section
noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04

lemma darkFixed_tests {L H f} (g : TestState f L H) {t} (h : t ∈ fixed L) : label f t = 0 :=
  fixed_zero (fun j hj e => g.laws _ (g.ret j hj e)) h

end TapeRigidity.JD04
end
end
section
noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04
variable {f : ℕ → ℕ} {L U V J : Block} {H : Family} {p i x : ℕ}

lemma labelRest_tests (g : TestState f L H) (hu : U ∈ H) (hp : p ∈ par) :
    ∑ x ∈ rest L p U, label f x = 0 :=
  (sumRest hp (fun _j hj n => g.laws _ (g.ret _ (kids_rows (unchild hj).1) n))).trans
    (g.laws _ hu)

lemma remPoint_tests (g : TestState f L H) (hu : U ∈ H) (loc : Local p U)
    (hp : p ∈ par) (nc : NoChild L p U) (hx : x ∈ rest L p U) :
    x = gap p ∨ (∃ j ∈ below p, j ∈ L ∧ x ∈ row j) ∨ ¬ Covered L x := by
  obtain ⟨u,out⟩ := mem_sdiff.mp hx
  by_cases e : x = gap p
  · exact Or.inl e
  obtain ⟨j,hj,t⟩ := child_at hp (loc.1 u) e
  by_cases a : j ∈ L
  · exact Or.inr (Or.inl ⟨j,hj,a,t⟩)
  right; right
  intro cov
  have b := nesting_tests g hu loc hj a (nc j hj a) t u cov
  exact out (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hj,a,b⟩,t⟩)

lemma cleanControl_tests (g : TestState f L H) (hu : U ∈ H) (loc : Local p U)
    (cl : p ∈ clean L) (nc : NoChild L p U)
    (bright : ∀ x ∈ U, ¬ Covered L x → label f x ≠ 0)
    (few : ∀ x ∈ U, ¬ Covered L x → ∀ y ∈ U, ¬ Covered L y → x = y) :
    Controlled L U := by
  have hp := clean_sub cl
  have classify {x} (hx : x ∈ rest L p U) : x = gap p ∨ ¬ Covered L x := by
    rcases remPoint_tests g hu loc hp nc hx with e|⟨j,hj,l,_⟩|bad
    · exact Or.inl e
    · exact (untouched cl (unchild hj).2 l).elim
    · exact Or.inr bad
  have z : label f (gap p) = 0 := darkFixed_tests g (mem_union_left _ (mem_image_of_mem gap cl))
  refine ⟨below p,filter_subset _ _,(sizes.2.2 p hp).trans (by decide),
    (toll_below hp).trans (by decide),?_⟩
  intro d gd
  rw [guardSumRest U hp gd (Subset.refl _)]
  apply oneUncharged (labelRest_tests g hu hp)
  · intro x hx e
    rcases classify hx with rfl|u
    · exact zeroAtGap cl gd (Subset.refl _)
    · exact (bright _ (restSub _ _ _ hx) u e).elim
  · intro x hx ex y hy ey
    exact few _ (restSub _ _ _ hx) ((classify hx).resolve_left (fun h => ex (h.symm ▸ z)))
      _ (restSub _ _ _ hy) ((classify hy).resolve_left (fun h => ey (h.symm ▸ z)))

end TapeRigidity.JD04
end
end
section
noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04
variable {f : ℕ → ℕ} {L U V J : Block} {H : Family} {p i : ℕ}

lemma labelBalance_tests (g : TestState f L H) (pi : i ∈ pairs) (sl : SingleLoss L i)
    (cl : base i ∈ clean L) :
    label f (gap (owner i)) + label f (tip i) = 0 :=
  pairBalance pi sl (g.laws _ (g.ret _ (par_rows (own i)) (parentIntact pi sl)))
    (fun j hj e => g.laws _ (g.ret j (kids_rows (unchild hj).1) e))
    (darkFixed_tests g (mem_union_left _ (mem_image_of_mem gap cl)))

lemma armControl_tests (g : TestState f L H) (hu : U ∈ H) (loc : Local (owner i) U)
    (pi : i ∈ pairs) (sl : SingleLoss L i) (cl : base i ∈ clean L)
    (br : label f (gap (owner i)) ≠ 0)
    (nc : NoChild L (owner i) U) (cov : ∀ x ∈ U, Covered L x) :
    Controlled L U := by
  have hp := own i
  have hb := baseP pi
  have sub : rest L (owner i) U ⊆ {gap (owner i), pivot i, tip i} := by
    intro x hx
    rcases remPoint_tests g hu loc hp nc hx with e|⟨j,hj,l,t⟩|bad
    · exact mem_insert.mpr (Or.inl e)
    · rw [sl.2 j l (unchild hj).2,pair_row pi] at t
      exact mem_insert_of_mem t
    · exact (bad (cov x (restSub _ _ _ hx))).elim
  let V := rest L (owner i) U
  have z : label f (pivot i) = 0 :=
    darkFixed_tests g (mem_union_left _ (mem_image_of_mem gap cl))
  have eq : gap (owner i) ∈ V ↔ tip i ∈ V := by
    have a := labelRest_tests g hu hp
    rw [sumTriple pi sub z] at a
    have b := labelBalance_tests g pi sl cl
    have n : label f (tip i) ≠ 0 := fun e => br (by simpa only [e,add_zero] using b)
    change restrictTo V _ _ + restrictTo V _ _ = 0 at a
    by_cases e : gap (owner i) ∈ V <;> by_cases k : tip i ∈ V <;>
      simp [restrictTo,e,k,br,n] at a ⊢
  have hl := sizes.2.2 _ hp
  have hr := sizes.2.2 _ hb
  refine ⟨below (owner i) ∪ below (base i),union_subset (filter_subset _ _) (filter_subset _ _),
    (card_union_le _ _).trans (by omega),(toll_union _ _).trans
      (by have := toll_below hp; have := toll_below hb; omega),?_⟩
  intro d gd
  have dp : d (pivot i) = 0 := zeroAtGap cl gd subset_union_right
  have bal := pairBalance pi sl (gd.parents _ hp (parentIntact pi sl))
    (fun j hj => gd.children j (mem_union_left _ hj)) dp
  rw [guardSumRest U hp gd subset_union_left,sumTriple pi sub dp]
  change restrictTo V _ _ + restrictTo V _ _ = 0
  by_cases t : tip i ∈ V
  · simpa only [restrictTo,ite_eq_left (eq.mpr t),ite_eq_left t] using bal
  · simp [restrictTo,t,mt eq.mp t]

end TapeRigidity.JD04
end
end
section
open Finset BalancedCuts
namespace TapeRigidity.JD04
namespace Witness
variable {i j : ℕ} {k : Bool} {H : Family} {L U : Block}

theorem localize_erase_tests (k : Bool) (pi : i ∈ pairs) (li : i ∈ L) (recov : OGWitness.Sparse pts H)
    (free : FourFree pts H) (short : ∀ U ∈ H, U.card ≤ 85) (dom : H ⊆ pts.powerset)
    (hb : row (base i) ∈ H) (hp : row (owner i) ∈ H) (hq : row (owner (mate i)) ∈ H)
    {e : Block} (he : e ∈ H) (em : mate i ∈ L ∨ e = row (mate i) ∨ row (mate i) ∉ H) :
    ∃ U ∈ H.erase e, Fresh L U ∧ pivot i ∈ U ∧ Yw i k ∉ U ∧ Zw i k ∉ U ∧
      (U ⊆ row (base i) ∨ U ⊆ row (owner i) ∨ U ⊆ row (owner (mate i))) := by
  obtain ⟨yb,yp,_,zb,zp,_,_,_⟩ := testData i pi k
  have x := gp (baseP pi)
  have y := rowSub (par_rows (baseP pi)) yb
  have z := rowSub (par_rows (own i)) zp
  have xy : pivot i ≠ Yw i k := fun h => yp (h ▸ in_owner pi)
  have xz : pivot i ≠ Zw i k := fun h => zb (h ▸ (memberGap (baseP pi) : pivot i ∈ row (base i)))
  have yz : Yw i k ≠ Zw i k := fun h => zb (h ▸ yb)
  obtain ⟨U,ue,s⟩ := recov.separate he x y z xy xz yz
  obtain ⟨ne,u⟩ := mem_erase.mp ue
  refine ⟨U,ue,?_,closeBy pi free short dom hb hp hq u s⟩
  intro j hj keep h
  subst U
  rcases oldSep pi hj s with rfl|rfl
  · exact keep li
  · rcases em with m|m|m
    · exact keep m
    · exact ne m.symm
    · exact m u

theorem localize_tests (k : Bool) (pi : i ∈ pairs) (li : i ∈ L) (recov : OGWitness.Sparse pts H)
    (free : FourFree pts H) (short : ∀ U ∈ H, U.card ≤ 85) (dom : H ⊆ pts.powerset)
    (hb : row (base i) ∈ H) (hp : row (owner i) ∈ H) (hq : row (owner (mate i)) ∈ H) :
    ∃ U ∈ H, Fresh L U ∧ pivot i ∈ U ∧ Yw i k ∉ U ∧ Zw i k ∉ U ∧
      (U ⊆ row (base i) ∨ U ⊆ row (owner i) ∨ U ⊆ row (owner (mate i))) := by
  have ex : ∃ e ∈ H, mate i ∈ L ∨ e = row (mate i) ∨ row (mate i) ∉ H := by
    by_cases h : row (mate i) ∈ H
    · exact ⟨_,h,.inr (.inl rfl)⟩
    · exact ⟨_,hb,.inr (.inr h)⟩
  obtain ⟨e,he,em⟩ := ex
  obtain ⟨U,ue,m⟩ := localize_erase_tests k pi li recov free short dom hb hp hq he em
  exact ⟨U,(mem_erase.mp ue).2,m⟩

end Witness
variable {T L U : Block} {H : Family} {i : ℕ}

lemma candidate_for_tests (recov : OGWitness.Sparse pts H) (free : FourFree pts H)
    (short : ∀ U ∈ H, U.card ≤ 85) (dom : H ⊆ pts.powerset)
    (ok : Eligible H L i) (k : Bool) :
    ∃ U ∈ H, Candidate L i U ∧ Yw i k ∉ U := by
  obtain ⟨pi,li,hb,hp,hq⟩ := ok
  obtain ⟨U,u,new,x,y,z,loc⟩ := Witness.localize_tests k pi li recov free short dom hb hp hq
  exact ⟨U,u,⟨new,x,loc,k,y,z⟩,y⟩

lemma pair_forces_two_tests (recov : OGWitness.Sparse pts H) (free : FourFree pts H)
    (short : ∀ U ∈ H, U.card ≤ 85) (dom : H ⊆ pts.powerset)
    (ok : Eligible H L i) (li : mate i ∈ L) (u : U ∈ H) :
    ∃ V ∈ H, V ≠ U ∧ Candidate L i V := by
  obtain ⟨pi,m,hb,hp,hq⟩ := ok
  obtain ⟨V,v,new,x,y,z,loc⟩ :=
    Witness.localize_erase_tests false pi m recov free short dom hb hp hq u (.inl li)
  exact ⟨V,(mem_erase.mp v).2,(mem_erase.mp v).1,new,x,loc,false,y,z⟩

/-- A common local replacement can supply at most two different arms.
    A lost mate forces a second replacement by erasure. The distinct pivots
    must all lie in one parent, whose own pivot rules out its two others. -/
theorem capacity_tests (recov : OGWitness.Sparse pts H) (free : FourFree pts H)
    (short : ∀ U ∈ H, U.card ≤ 85) (dom : H ⊆ pts.powerset)
    (ok : ∀ i ∈ T, Eligible H L i)
    (single : ∀ i ∈ T, ∀ j ∈ T, ∀ U ∈ H, ∀ V ∈ H,
        Candidate L i U → Candidate L j V → U = V) : T.card ≤ 2 := by
  rcases T.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · simp
  obtain ⟨U,u,cu,_⟩ := candidate_for_tests recov free short dom (ok _ hi) false
  obtain ⟨p,hp,up⟩ := cu.parent (ok _ hi)
  have distinct : Set.InjOn pivot (↑T : Set ℕ) := by
    intro j hj k hk eq
    have pj := (ok j hj).1
    have pk := (ok k hk).1
    have b := armUnique.1 _ (baseP pk) _ (baseP pj) eq.symm
    rcases armOptions pj pk b with s|s
    · exact s.symm
    have m : mate j ∈ L := s ▸ (ok k hk).2.1
    obtain ⟨V,v,ne,cv⟩ := pair_forces_two_tests recov free short dom (ok _ hj) m u
    exact (ne (single j hj i hi V v U u cv cu)).elim
  have data (j : ℕ) (hj : j ∈ T) (k : Bool) : pivot j ∈ U ∧ Yw j k ∉ U := by
    obtain ⟨V,v,cv,out⟩ := candidate_for_tests recov free short dom (ok _ hj) k
    rw [single i hi j hj U u V v cu cv]
    exact ⟨cv.2.1,out⟩
  have inU (j : ℕ) (hj : j ∈ T) := (data _ hj false).1
  have possible (j : ℕ) (hj : j ∈ T) :=
    parentPivots p hp j (ok _ hj).1 (up (inU _ hj))
  rw [← card_image_of_injOn distinct]
  by_cases center : ∃ j ∈ T, base j = p
  · obtain ⟨j,hj,hjp⟩ := center
    have n₁ : pivot (p+28) ∉ U := by simpa [Yw,hjp] using (data _ hj false).2
    have n₂ : pivot (p+56) ∉ U := by simpa [Yw,hjp] using (data _ hj true).2
    have sub : T.image pivot ⊆ {gap p} := by
      intro x hx
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
      rcases possible _ ht with h|h|h
      · exact mem_singleton.mpr (congrArg gap h)
      · exact (n₁ (h ▸ inU _ ht)).elim
      · exact (n₂ (h ▸ inU _ ht)).elim
    exact (card_le_card sub).trans (by simp)
  · have sub : T.image pivot ⊆ {pivot (p+28),pivot (p+56)} := by
      intro x hx
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
      rw [mem_insert,mem_singleton]
      exact (possible _ ht).resolve_left fun h => center ⟨t,ht,h⟩
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))

theorem twoCandidates_tests (recov : OGWitness.Sparse pts H) (free : FourFree pts H)
    (short : ∀ U ∈ H, U.card ≤ 85) (dom : H ⊆ pts.powerset)
    (ok : ∀ i ∈ T, Eligible H L i) (many : 2 < T.card) :
    ∃ i ∈ T, ∃ j ∈ T, ∃ U ∈ H, ∃ V ∈ H,
      U ≠ V ∧ Candidate L i U ∧ Candidate L j V := by
  by_contra no
  apply many.not_ge
  apply capacity_tests recov free short dom ok
  intro i hi j hj U u V v a b
  by_contra ne
  exact no ⟨i,hi,j,hj,U,u,V,v,ne,a,b⟩

end TapeRigidity.JD04
end
section
noncomputable section
open Finset BalancedCuts JDDeficit
open scoped Classical
namespace TapeRigidity.JD04
variable {f : ℕ → ℕ} {L K : Block} {H : Family} {i p : ℕ}

lemma totalLabel_tests (g : TestState f L H) : ∑ x ∈ pts, label f x = 0 := by
  have hm : JRSeven.cut ∅ = PhaseRows.rowset \ pts.image f := by
    rw [g.image,sdiff_self]
    ext x
    simp [JRSeven.cut]
  have hs := JEight.valid_silent g.inj (Subset.refl pts) (empty_subset _) (Or.inr hm)
  funext k
  rw [Finset.sum_apply]
  exact hs k

lemma parentLabels_tests (g : TestState f L H) :
    ∑ p ∈ par, ∑ x ∈ row p, label f x = 0 := by
  calc
    _ = ∑ p ∈ par, ∑ x ∈ pts, if x ∈ row p then label f x else 0 := by
      apply sum_congr rfl
      intro p hp
      rw [sum_ite_mem,inter_eq_right.mpr (rowSub (par_rows hp))]
    _ = (3 : ℕ) • ∑ x ∈ pts, label f x := by
      rw [sum_comm,smul_sum]
      apply sum_congr rfl
      intro x hx
      rw [← sum_filter,sum_const]
      exact congrArg (fun k : ℕ => k • label f x) (valency x hx)
    _ = 0 := by rw [totalLabel_tests g,smul_zero]

lemma oneLabel_tests (g : TestState f L H) (hp : p ∈ par) (_lp : p ∈ L)
    (only : ∀ q ∈ par, q ∈ L → q = p) : ∑ x ∈ row p, label f x = 0 := by
  have h := parentLabels_tests g
  rw [sum_eq_single_of_mem p hp (fun q hq ne =>
    g.laws _ (g.ret q (par_rows hq) (fun e => ne (only q hq e))))] at h
  exact h

lemma allParentsZero_tests (g : TestState f L H) (hp : p ∈ par) (lp : p ∈ L)
    (only : ∀ q ∈ par, q ∈ L → q = p) : ∀ q ∈ par, ∑ x ∈ row q, label f x = 0 := by
  intro q hq
  by_cases h : q ∈ L
  · rw [only q hq h]
    exact oneLabel_tests g hp lp only
  · exact g.laws _ (g.ret q (par_rows hq) h)

lemma manySplit_tests (g : TestState f L H) (hm : 2 ≤ (par ∩ L).card) :
    L.card = 10 ∧ Set.InjOn owner (↑L : Set ℕ) ∧ touched L = active f ∧
    (∀ q ∈ touched L, label f (gap q) ≠ 0) ∧ (L \ pairs).card ≤ 4 ∧
    6 ≤ (broken L).card := by
  have bound := activeEstimate g.image g.inj g.flaws
  have sub : active f ⊆ touched L := active_sub g.inj g.flaws g.lost
  have ac := card_le_card sub
  have high : (touched L).card ≤ L.card := card_image_le
  have low := card_le_card (bright_children (f := f) (L := L))
  have t := card_sdiff_add_card_inter L par
  rw [inter_comm L par] at t
  have c := g.ten
  have eq := (eq_of_subset_of_card_le sub (by omega)).symm
  have hsub : bright f L ⊆ broken L :=
    subset_inter (bright_links eq) bright_sub
  exact ⟨by omega,injOn_of_card_image_eq (show (touched L).card = L.card from by omega),
    eq,fun q h => (active_mem.mp (eq ▸ h)).2,nonJ g.image g.inj g.flaws g.lost g.ten,
    le_trans (by omega) (card_le_card hsub)⟩

lemma active_subset_erase_tests (g : TestState f L H) (hp : p ∈ par) (lp : p ∈ L)
    (only : ∀ q ∈ par, q ∈ L → q = p) : active f ⊆ touched (L.erase p) := by
  intro q h
  obtain ⟨hq,hv⟩ := active_mem.mp h
  by_contra hn
  refine hv (cancel_gap hq (allParentsZero_tests g hp lp only q hq) ?_)
  intro i hi
  obtain ⟨ki,iq⟩ := unchild hi
  have ne : i ≠ p := fun e => Nat.not_le_of_lt (mem_range.mp hp) (e ▸ (mem_Ico.mp ki).1)
  exact g.laws _ (g.ret _ (kids_rows ki) fun l =>
    hn (mem_image.mpr ⟨i,mem_erase.mpr ⟨ne,l⟩,iq⟩))

lemma oneSplit_tests (g : TestState f L H) (hp : p ∈ par) (lp : p ∈ L)
    (only : ∀ q ∈ par, q ∈ L → q = p) :
    L.card = 10 ∧ (L.erase p).card = 9 ∧
    Set.InjOn owner (↑(L.erase p) : Set ℕ) ∧ touched (L.erase p) = active f ∧
    ∀ i ∈ L.erase p, i ∈ pairs ∧ label f (tip i) ≠ 0 ∧
      label f (pivot i) = 0 ∧ base i ∈ clean (L.erase p) := by
  have b : bright f L ⊆ L.erase p := by
    intro i hi
    obtain ⟨hl,hn⟩ := mem_sdiff.mp (bright_children hi)
    exact mem_erase.mpr ⟨fun e => hn (e.symm ▸ hp),hl⟩
  have bound := activeEstimate g.image g.inj g.flaws
  have sub := active_subset_erase_tests g hp lp only
  have ac := card_le_card sub
  have high : (touched (L.erase p)).card ≤ (L.erase p).card := card_image_le
  have low := card_le_card b
  have size := card_erase_of_mem lp
  have c := g.ten
  have eq := (eq_of_subset_of_card_le sub (by omega)).symm
  have eb := eq_of_subset_of_card_le b (by omega)
  refine ⟨by omega,by omega,injOn_of_card_image_eq
    (show (touched (L.erase p)).card = (L.erase p).card from by omega),eq,?_⟩
  intro i hi
  have hb : i ∈ bright f L := eb.symm ▸ hi
  obtain ⟨_,pi,v,z⟩ := bright_mem.mp hb
  exact ⟨pi,v,z,(mem_filter.mp (bright_links eq hb)).2⟩

end TapeRigidity.JD04
end
end
section
noncomputable section
open Finset BalancedCuts
open scoped Classical
namespace TapeRigidity.JD04
variable {f : ℕ → ℕ} {L U : Block} {H : Family} {p i j x : ℕ}
namespace ManyLocal

lemma cleanCase_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0) (u : U ∈ H) (loc : Local p U)
    (cl : p ∈ clean L) (nc : NoChild L p U)
    (skip : (∀ x ∈ U, ¬ Covered L x → x ≠ pivot (p+28)) ∨
      (∀ x ∈ U, ¬ Covered L x → x ≠ pivot (p+56))) : Controlled L U := by
  refine cleanControl_tests g u loc cl nc (fun _ _ => lit su br) ?_
  intro x hx bx y hy by'
  have xn := twoPositions su (clean_sub cl) (intact cl) (loc.1 hx) bx
  have yn := twoPositions su (clean_sub cl) (intact cl) (loc.1 hy) by'
  rcases skip with h|h
  · exact (xn.resolve_left (h x hx bx)).trans (yn.resolve_left (h y hy by')).symm
  · exact (xn.resolve_right (h x hx bx)).trans (yn.resolve_right (h y hy by')).symm

lemma mateCase_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0) (pi : i ∈ pairs)
    (cp : base i ∈ clean L) (qk : owner i ∉ L)
    (un : ∀ j ∈ L, owner j = owner i → j ∈ pairs ∧ base j ∈ clean L)
    (cleanQ : i ∈ L → ∀ x ∈ row (owner i), Covered L x)
    (u : U ∈ H) (loc : Local (owner i) U) (xu : pivot i ∈ U) : Controlled L U := by
  by_cases nc : NoChild L (owner i) U
  · by_cases q : owner i ∈ touched L
    · obtain ⟨j,lj,ji⟩ := mem_image.mp q
      obtain ⟨pj,cj⟩ := un j lj ji
      have cov : ∀ x ∈ row (owner i), Covered L x := by
        by_cases e : i = j
        · exact cleanQ (e.symm ▸ lj)
        · exact twoClean su (own i) qk pi pj rfl ji e cp cj
      have h := br (owner j) (mem_image_of_mem owner lj)
      apply armControl_tests g u (i := j) (by rw [ji];exact loc) pj (singleOfInj su lj) cj h
      · rw [ji]
        exact nc
      · exact fun x hx => cov x (loc.1 hx)
    · refine cleanCase_tests g su br u loc (mem_sdiff.mpr ⟨own i,q⟩) nc ?_
      have pv := pivotCovered su cp
      rcases pairIndex pi rfl with e|e
      · left
        intro x _ bad eq
        rw [eq,← e] at bad
        exact bad pv
      · right
        intro x _ bad eq
        rw [eq,← e] at bad
        exact bad pv
  · unfold NoChild at nc
    push Not at nc
    obtain ⟨j,hj,nj,sub⟩ := nc
    have e := child_unique hj (child (pair_kid pi)) (sub xu) (in_pair pi).1
    subst j
    have h : pivot i ∈ fixed L := mem_union_left _ (mem_image_of_mem gap cp)
    have t : tip i ∈ fixed L := mem_union_right _
      (mem_image_of_mem tip (mem_sdiff.mpr ⟨mem_filter.mpr ⟨pi,cp⟩,nj⟩))
    rw [pair_row pi] at sub
    exact controlledFixed (sub.trans (insert_subset h (singleton_subset_iff.mpr t))) sub

lemma forcedTip_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (pi : i ∈ pairs) (li : i ∈ L)
    (un : ∀ j ∈ L, owner j = owner (mate i) → j ∈ pairs ∧ base j ∈ clean L)
    (cleanP : ∀ x ∈ row (owner i), Covered L x) (u : U ∈ H)
    (xu : pivot i ∈ U) (ub : U ⊆ row (owner i)) (uc : U ⊆ row (owner (mate i)))
    {y : ℕ} (yu : y ∈ U) (yn : y ≠ pivot i) :
    ∃ j ∈ L, owner j = owner (mate i) ∧ y = tip j := by
  have eq := own_ne pi
  have yb := ub yu
  have yc := uc yu
  have both (p : ℕ) (hp : p ∈ par) : y ≠ gap p := by
    intro e
    exact yn (e.trans (noPivot i pi p hp (e ▸ yb) (e ▸ yc)))
  obtain ⟨k,hk,yk⟩ := child_at (own i) yb (both _ (own i))
  obtain ⟨j,hj,yj⟩ := child_at (own (mate i)) yc (both _ (own (mate i)))
  obtain ⟨p,hp,pb,pc,yp⟩ := last_neighbor (own i) (owner (mate i)) yb
  have xp : pivot i ∉ row p := by
    intro v
    have h := stems_mem.mpr ⟨hp,v⟩
    rw [pivotStems pi] at h
    simp only [mem_insert,mem_singleton,pb,pc,or_false] at h
    exact yn (privateEdge pi (h ▸ yp) yb)
  have xk : pivot i ∉ row k := fun h =>
    yn (transversal (unchild hk).1 (own (mate i))
      (fun e => eq ((unchild hk).2.symm.trans e)) yk yc h (uc xu))
  have xj : pivot i ∉ row j := fun h =>
    yn (transversal (unchild hj).1 (own i)
      (fun e => eq.symm ((unchild hj).2.symm.trans e)) yj yb h (ub xu))
  have lk : k ∉ L := by
    intro m
    have e := su m li (unchild hk).2
    exact xk (e.symm ▸ (in_pair pi).1)
  have lj : j ∈ L := by
    by_contra n
    exact no_corner_tests g u hk hj hp eq pb.symm pc.symm lk n ub uc
      (fun h => xk (h xu)) (fun h => xj (h xu)) (fun h => xp (h xu)) yk yj yp yu (cleanP y yb)
  have pj := (un _ lj (unchild hj).2).1
  rw [pair_row pj,mem_insert,mem_singleton] at yj
  exact ⟨j,lj,(unchild hj).2,yj.resolve_left (both _ (baseP pj))⟩

end ManyLocal
end TapeRigidity.JD04
end
end
section
noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04
variable {f : ℕ → ℕ} {L J : Block} {H : Family} {U V : Block}

set_option maxHeartbeats 3000000 in
lemma rankModulo_tests {Z : Family} (g : TestState f L H) (hu : U ∈ H) (hv : V ∈ H)
    (nu : Fresh L U) (nv : Fresh L V) (diff : U ≠ V)
    (small : Z.card ≤ 16) (extras : ∀ W ∈ Z, W ∈ H ∧ Fresh L W)
    (uZ : U ∉ Z) (vZ : V ∉ Z)
    (jk : J ⊆ kids) (cj : J.card ≤ 120) (tj : toll J ≤ 114) :
    ∃ d, Guard L J d ∧ (∀ W ∈ Z, ∑ x ∈ W, d x = 0) ∧
      ¬ ((∑ x ∈ U, d x) = 0 ∧ (∑ x ∈ V, d x) = 0) := by
  obtain ⟨F,sub,nf,out,dis,proper,cross⟩ := guardTriple g.ten g.parentLoss g.ret jk tj
  let skip := insert U (insert V (F ∪ reserve J)) ∪ Z
  have k : skip.card < H.card := by
    have := (card_image_le (s := J) (f := row)).trans cj
    have := (card_image_le (s := par) (f := row)).trans npar.le
    have r : (reserve J).card ≤ 148 := by
      unfold reserve
      have := card_union_le (par.image row) (J.image row)
      omega
    have := card_union_le F (reserve J)
    have := card_insert_le V (F ∪ reserve J)
    have := card_insert_le U (insert V (F ∪ reserve J))
    have := card_union_le (insert U (insert V (F ∪ reserve J))) Z
    rw [g.count]
    unfold skip
    omega
  obtain ⟨E,e,o⟩ := outside_card k
  obtain ⟨o,oe⟩ := not_or.mp (mt mem_union.mpr o)
  simp only [mem_insert,mem_union,not_or] at o
  have sub' : F ⊆ H.erase E :=
    fun S hS => mem_erase.mpr ⟨fun he => o.2.2.1 (he ▸ hS),sub hS⟩
  have size : H.card ≤ pts.card + 4 := by rw [g.count,pcard]
  have pos : 3 ≤ pts.card := by rw [pcard];decide
  have full := ((criterion (card_pos.mp (by omega)) g.dom size).mp
    (g.recov.strict pos)).2 E e F (mem_powerset.mpr sub') nf.le proper
      (fun _ hi _ hj n => Or.inl (cross _ hi _ hj n))
  let M := H.erase E \ F
  have u : U ∈ M := mem_sdiff.mpr ⟨mem_erase.mpr ⟨Ne.symm o.1,hu⟩,out U nu⟩
  have v : V ∈ M.erase U :=
    mem_erase.mpr ⟨Ne.symm diff,mem_sdiff.mpr ⟨mem_erase.mpr
      ⟨Ne.symm o.2.1,hv⟩,out V nv⟩⟩
  let T : Family := insert ∅ ((M.erase U).erase V)
  have short : T.card < pts.card := by
    have t := card_sdiff_add_card_eq_card sub'
    rw [card_erase_of_mem e,g.count,nf] at t
    change M.card + 3 = 174 at t
    have q := card_insert_le (∅ : Block) ((M.erase U).erase V)
    rw [card_erase_of_mem v,card_erase_of_mem u] at q
    rw [pcard]
    unfold T
    omega
  obtain ⟨d,⟨i,hi,di⟩,zero⟩ := null_read short
  have total : ∑ x ∈ pts, d x = 0 := by
    simpa [BalancedCuts.read] using zero _ (mem_insert_self _ _)
  have van {S} (hS : S ∈ H) (b : S ∈ reserve J) (a : S ≠ U) (c : S ≠ V) :
      ∑ x ∈ S, d x = 0 := by
    apply (zeroTest total (mem_powerset.mp (g.dom hS))).mp
    apply zero
    exact mem_insert_of_mem (mem_erase.mpr ⟨c,mem_erase.mpr ⟨a,
      mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => o.2.2.2 (h ▸ b),hS⟩,
      disjoint_right.mp dis b⟩⟩⟩)
  refine ⟨d,⟨total,?_,?_⟩,?_,?_⟩
  · intro p hp lp
    exact van (g.ret p (par_rows hp) lp) (mem_union_left _ (mem_image_of_mem row hp))
      (nu _ (par_rows hp) lp) (nv _ (par_rows hp) lp)
  · intro j hj lj
    exact van (g.ret j (kids_rows (jk hj)) lj) (mem_union_right _ (mem_image_of_mem row hj))
      (nu _ (kids_rows (jk hj)) lj) (nv _ (kids_rows (jk hj)) lj)
  · intro W hW
    obtain ⟨hw,nw⟩ := extras W hW
    apply (zeroTest total (mem_powerset.mp (g.dom hw))).mp
    apply zero
    exact mem_insert_of_mem (mem_erase.mpr ⟨fun h => vZ (h ▸ hW),
      mem_erase.mpr ⟨fun h => uZ (h ▸ hW),
      mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => oe (h ▸ hW),hw⟩,out W nw⟩⟩⟩)
  · rintro ⟨a,b⟩
    apply di
    apply full d _ i hi
    intro S hS
    by_cases u' : S = U
    · rw [u']
      exact (zeroTest total (mem_powerset.mp (g.dom hu))).mpr a
    by_cases v' : S = V
    · rw [v']
      exact (zeroTest total (mem_powerset.mp (g.dom hv))).mpr b
    exact zero S (mem_insert_of_mem (mem_erase.mpr ⟨v',mem_erase.mpr ⟨u',hS⟩⟩))

lemma rankTwo_tests (g : TestState f L H) (hu : U ∈ H) (hv : V ∈ H)
    (nu : Fresh L U) (nv : Fresh L V) (diff : U ≠ V)
    (jk : J ⊆ kids) (cj : J.card ≤ 120) (tj : toll J ≤ 114) :
    ∃ d, Guard L J d ∧ ¬ ((∑ x ∈ U, d x) = 0 ∧ (∑ x ∈ V, d x) = 0) := by
  obtain ⟨d,h,_,k⟩ := rankModulo_tests (Z := ∅) g hu hv nu nv diff (by simp) (by simp)
    (by simp) (by simp) jk cj tj
  exact ⟨d,h,k⟩

lemma uniqueControlled_tests (g : TestState f L H) (hu : U ∈ H) (hv : V ∈ H)
    (nu : Fresh L U) (nv : Fresh L V) (cu : Controlled L U)
    (cv : Controlled L V) : U = V := by
  by_contra diff
  obtain ⟨I,isub,ic,it,ia⟩ := cu
  obtain ⟨K,ksub,kc,kt,ka⟩ := cv
  obtain ⟨d,h,bad⟩ := rankTwo_tests g hu hv nu nv diff (union_subset isub ksub)
    ((card_union_le _ _).trans (by omega)) ((toll_union _ _).trans (by omega))
  exact bad ⟨ia d (h.mono subset_union_left),ka d (h.mono subset_union_right)⟩

end TapeRigidity.JD04
end
end
section
noncomputable section
open Finset BalancedCuts
open scoped Classical
namespace TapeRigidity.JD04
variable {f : ℕ → ℕ} {L K J U : Block} {H : Family} {p q i j : ℕ}
namespace OneSimple

lemma baseControl_tests (g : TestState f L H) (hp : p ∈ par) (only : ∀ q ∈ par, q ∈ L → q = p)
    (cl : p ∈ clean (L.erase p)) (su : Set.InjOn owner (↑L : Set ℕ))
    (u : U ∈ H) (loc : Local q U) (cq : q ∈ clean L) (xu : gap q ∈ U) :
    Controlled L U := by
  have hq := clean_sub cq
  have nc : NoChild L q U := fun _j hj _ s => gap_miss hq hj (s xu)
  have sub : rest L q U ⊆ {gap q,gap p} := by
    intro x hx
    rcases remPoint_tests g u loc hq nc hx with e|⟨j,hj,lj,_⟩|bad
    · exact mem_insert.mpr (Or.inl e)
    · exact (untouched cq (unchild hj).2 lj).elim
    · obtain ⟨r,hr,lr,rfl⟩ := uncovered su bad
      exact mem_insert_of_mem (mem_singleton.mpr (congrArg gap (only r hr lr)))
  have a := sizes.2.2 p hp
  have b := sizes.2.2 q hq
  refine ⟨below q ∪ below p,union_subset (filter_subset _ _) (filter_subset _ _),
    (card_union_le _ _).trans (by omega),(toll_union _ _).trans
      (by have := toll_below hp; have := toll_below hq; omega),?_⟩
  intro d gd
  rw [guardSumRest U hq gd subset_union_left]
  apply sum_eq_zero
  intro x hx
  rcases mem_insert.mp (sub hx) with rfl|h
  · exact zeroAtGap cq gd subset_union_left
  · obtain rfl := mem_singleton.mp h
    exact zeroAtGap cl (restoreGuard hp only gd) subset_union_right

lemma ownerCase_tests (g : TestState f L H) (pi : i ∈ pairs) (cp : base i ∈ clean L)
    (ok : Regular f L (owner i)) (cov : ∀ x ∈ row (owner i), Covered L x)
    (u : U ∈ H) (xu : pivot i ∈ U) (loc : Local (owner i) U) : Controlled L U := by
  by_cases nc : NoChild L (owner i) U
  · by_cases h : owner i ∈ touched L
    · obtain ⟨j,lj,ji⟩ := mem_image.mp h
      obtain ⟨pj,cj,sl,tj⟩ := ok j lj ji
      have nz : label f (gap (owner j)) ≠ 0 := by
        intro z
        have e := labelBalance_tests g pj sl cj
        rw [z,zero_add] at e
        exact tj e
      apply armControl_tests g u (i := j) (by rw [ji];exact loc) pj sl cj nz
      · rw [ji]
        exact nc
      · exact fun x hx => cov x (loc.1 hx)
    · exact cleanControl_tests g u loc (mem_sdiff.mpr ⟨own i,h⟩) nc
        (fun x hx bad => (bad (cov x (loc.1 hx))).elim)
        (fun x hx bad => (bad (cov x (loc.1 hx))).elim)
  · unfold NoChild at nc
    push Not at nc
    obtain ⟨j,hj,nj,sub⟩ := nc
    have e := child_unique hj (child (pair_kid pi)) (sub xu) (in_pair pi).1
    subst j
    have h : pivot i ∈ fixed L := mem_union_left _ (mem_image_of_mem gap cp)
    have t : tip i ∈ fixed L := mem_union_right _
      (mem_image_of_mem tip (mem_sdiff.mpr ⟨mem_filter.mpr ⟨pi,cp⟩,nj⟩))
    rw [pair_row pi] at sub
    exact controlledFixed (sub.trans (insert_subset h (singleton_subset_iff.mpr t))) sub

lemma doubleSmall_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (pi : i ∈ pairs) (li : i ∈ L) (cp : base i ∈ clean L)
    (ok : Regular f L (owner (mate i))) (cov : ∀ x ∈ row (owner i), Covered L x)
    (u : U ∈ H) (xu : pivot i ∈ U) (ub : U ⊆ row (owner i))
    (uc : U ⊆ row (owner (mate i))) : U ⊆ {pivot i} := by
  have un : ∀ j ∈ L, owner j = owner (mate i) → j ∈ pairs ∧ base j ∈ clean L :=
    fun j lj e => ⟨(ok j lj e).1,(ok j lj e).2.1⟩
  have force {x} (hx : x ∈ U) (n : x ≠ pivot i) :=
    ManyLocal.forcedTip_tests g su pi li un cov u xu ub uc hx n
  intro y hy
  rw [mem_singleton]
  by_contra ne
  obtain ⟨j,lj,jq,e⟩ := force hy ne
  obtain ⟨pj,_,sl,nz⟩ := ok j lj jq
  have eq : U = {pivot i,tip j} := by
    refine Subset.antisymm ?_ (insert_subset xu (singleton_subset_iff.mpr (e ▸ hy)))
    intro x hx
    rw [mem_insert,mem_singleton]
    by_cases n : x = pivot i
    · exact Or.inl n
    obtain ⟨k,lk,kq,h⟩ := force hx n
    exact Or.inr (h.trans (congrArg tip (sl.2 k lk (kq.trans jq.symm))))
  have z : label f (pivot i) = 0 := darkFixed_tests g (mem_union_left _ (mem_image_of_mem gap cp))
  have hz := g.laws _ u
  rw [eq,sum_pair (show pivot i ≠ tip j from gap_tip (baseP pi) pj),z,zero_add] at hz
  exact nz hz

lemma eligible_tests (g : TestState f L H) (hp : p ∈ par) (only : ∀ q ∈ par, q ∈ L → q = p)
    (hi : i ∈ outside (L.erase p) p) (pi : i ∈ pairs) (cl : base i ∈ clean (L.erase p)) :
    Eligible H L i := by
  obtain ⟨hi,a,b⟩ := mem_filter.mp hi
  have held {q} (hq : q ∈ par) (n : gap p ∉ row q) : row q ∈ H :=
    g.ret q (par_rows hq) (fun l => n ((only q hq l).symm ▸ memberGap hp))
  exact ⟨pi,(mem_erase.mp hi).2,g.ret _ (par_rows (baseP pi)) (intact (safeBase hp pi cl a)),
    held (own i) a,held (own (mate i)) b⟩

end OneSimple

open OneSimple in
lemma oneSimple_tests (g : TestState f L H) (hp : p ∈ par) (lp : p ∈ L)
    (only : ∀ q ∈ par, q ∈ L → q = p) (empty : ∀ i ∈ below p, i ∉ L) : False := by
  obtain ⟨_,size,inj,_,arms⟩ := oneSplit_tests g hp lp only
  have sub : L.erase p ⊆ pairs := fun i hi => (arms i hi).1
  have cl : p ∈ clean (L.erase p) := by
    refine mem_sdiff.mpr ⟨hp,?_⟩
    intro h
    obtain ⟨i,hi,ip⟩ := mem_image.mp h
    exact empty i (mem_filter.mpr ⟨pair_kid (sub hi),ip⟩) (mem_erase.mp hi).2
  have su := injective hp cl inj
  have ok (i) (hi : i ∈ outside (L.erase p) p) : Eligible H L i :=
    eligible_tests g hp only hi (sub (mem_filter.mp hi).1) (arms i (mem_filter.mp hi).1).2.2.2
  have reg {q} (n : gap p ∉ row q) : Regular f L q := by
    intro j lj e
    have ne : j ≠ p := by
      intro a
      subst j
      exact n (((own_par hp).symm.trans e) ▸ memberGap hp)
    obtain ⟨pj,v,_,cj⟩ := arms j (mem_erase.mpr ⟨ne,lj⟩)
    exact ⟨pj,safeBase hp pj cj (by rw [e];exact n),singleOfInj su lj,v⟩
  have control {i U} (hi : i ∈ outside (L.erase p) p) (u : U ∈ H)
      (ca : Candidate L i U) : Controlled L U := by
    obtain ⟨hi,a,b⟩ := mem_filter.mp hi
    obtain ⟨pi,_,_,ci⟩ := arms i hi
    have li := (mem_erase.mp hi).2
    have cp := safeBase hp pi ci a
    have cm : base (mate i) ∈ clean L := by rw [sameBase pi];exact cp
    have xu := ca.2.1
    have xm : pivot (mate i) ∈ U := by rw [pivot_mate pi];exact xu
    refine singleCandidate pi cp ?_ (ownerCase_tests g pi cp (reg a) (OneSimple.room su only a) u xu)
      (ownerCase_tests g (mateP pi) cm (reg b) (OneSimple.room su only b) u xm)
      (doubleSmall_tests g su pi li cp (reg b) (OneSimple.room su only a) u xu) ca
    exact fun loc => baseControl_tests g hp only cl su u loc cp xu
  obtain ⟨i,hi,j,hj,U,u,V,v,ne,cu,cv⟩ :=
    twoCandidates_tests g.recov g.free g.short g.dom ok (outsideCount hp cl size inj sub)
  exact ne (uniqueControlled_tests g u v cu.1 cv.1 (control hi u cu) (control hj v cv))

end TapeRigidity.JD04
end
end
section
open Finset BalancedCuts
namespace TapeRigidity.JD04
variable {f : ℕ → ℕ} {L A B C U V W : Block} {H : Family} {i j x y z : ℕ}

lemma freshAcross_tests (g : TestState f L H) (li : i ∈ L)
    (hj : j ∈ rows) (kj : j ∉ L) (xd : x ∈ pts) (yd : y ∈ pts) (zd : z ∈ pts)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (word : cutWord x y z = 2^i ||| 2^j) :
    ∃ U ∈ H, Fresh L U ∧ Across x y z U := by
  obtain ⟨U,ue,v⟩ := g.recov.separate (g.ret j hj kj) xd yd zd xy xz yz
  obtain ⟨ne,u⟩ := mem_erase.mp ue
  refine ⟨U,u,?_,v⟩
  intro k hk keep eq
  subst U
  rcases cutWord_exact xd yd zd hk v word with rfl|rfl
  · exact keep li
  · exact ne rfl

/-- Two private points on the opposite side leave no exceptional roof.
    If the new cut is outside all three rows, the remaining row sits in
    its entirety on the side of the common point. -/
theorem fork_turn_tests (g : TestState f L H) (t : Fork pts H A B C x) (u : U ∈ H)
    (v : Across x y z U) (yb : y ∈ B) (ya : y ∉ A) (yc : y ∉ C)
    (zc : z ∈ C) (_za : z ∉ A) (zb : z ∉ B) :
    (x ∈ U ∧ (U ⊆ A ∨ U ⊆ B ∨ U ⊆ C)) ∨ Carries x A y z U := by
  by_cases narrow : U ⊆ A ∨ U ⊆ B ∨ U ⊆ C
  · left
    refine ⟨?_,narrow⟩
    rcases v with h|⟨_,b,c⟩
    · exact h.1
    rcases narrow with s|s|s
    · exact (ya (s b)).elim
    · exact (zb (s c)).elim
    · exact (yc (s b)).elim
  push Not at narrow
  right
  obtain ⟨ny,nz⟩ := v.out
  refine ⟨?_,ny,nz⟩
  by_contra avoid
  have da := mem_powerset.mp (g.dom t.rows.1)
  have split : (A ∩ U).Nonempty ∧ ¬ A ⊆ U := by
    obtain ⟨a,ha,na⟩ := not_subset.mp avoid
    by_cases h : x ∈ U
    · rw [face,ite_eq_left h] at na
      exact ⟨⟨x,mem_inter.mpr ⟨t.top.1,h⟩⟩,fun e => na (e ha)⟩
    · rw [face,ite_eq_right h] at na
      have au : a ∈ U := Classical.byContradiction fun e => na (mem_sdiff.mpr ⟨da ha,e⟩)
      exact ⟨⟨a,mem_inter.mpr ⟨ha,au⟩⟩,fun e => h (e t.top.1)⟩
  have rest : (B ∩ U).Nonempty ∧ ¬ B ⊆ U ∧ (C ∩ U).Nonempty ∧ ¬ C ⊆ U := by
    rcases v with ⟨a,b,c⟩|⟨a,b,c⟩
    · exact ⟨⟨x,mem_inter.mpr ⟨t.top.2.1,a⟩⟩,fun e => b (e yb),
        ⟨x,mem_inter.mpr ⟨t.top.2.2,a⟩⟩,fun e => c (e zc)⟩
    · exact ⟨⟨y,mem_inter.mpr ⟨yb,b⟩⟩,fun e => a (e t.top.2.1),
        ⟨z,mem_inter.mpr ⟨zc,c⟩⟩,fun e => a (e t.top.2.2)⟩
  rcases forkRoof t pcard (g.short _ u) g.dom g.free u split.1 rest.1 rest.2.2.1
    narrow.1 narrow.2.1 narrow.2.2 split.2 rest.2.1 rest.2.2.2 with r|r|r
  · exact ny (r.2.2.2 (mem_sdiff.mpr ⟨yb,yc⟩))
  · exact ny (r.2.2.1 (mem_sdiff.mpr ⟨yb,ya⟩))
  · exact nz (r.2.2.1 (mem_sdiff.mpr ⟨zc,zb⟩))

private lemma rotate_tests {D : Block} (t : Fork D H A B C x) : Fork D H B C A x := by
  obtain ⟨a,ha,ab,ac⟩ := t.left
  obtain ⟨b,hb,ba,bc⟩ := t.mid
  obtain ⟨c,hc,ca,cb⟩ := t.right
  refine ⟨⟨t.rows.2.1,t.rows.2.2,t.rows.1⟩,⟨t.top.2.1,t.top.2.2,t.top.1⟩,
    ⟨b,hb,bc,ba⟩,⟨c,hc,cb,ca⟩,⟨a,ha,ab,ac⟩,?_⟩
  have := t.thin
  omega

private lemma short_attack_tests (pi : i ∈ pairs) (keep : mate i ∉ L) (new : Fresh L U)
    (x : pivot i ∈ U) (s : U ⊆ row (mate i)) : AttackLocal i U := by
  have m := mateP pi
  have e := pair_row m
  rw [pivot_mate pi] at e
  have no : tip (mate i) ∉ U := by
    intro a
    exact new _ (kids_rows (pair_kid m)) keep
      (Subset.antisymm (by rw [e];exact insert_subset x (singleton_subset_iff.mpr a)) s)
  refine ⟨x,.inl fun t ht => ?_⟩
  have d := s ht
  rw [e,mem_insert,mem_singleton] at d
  rw [d.resolve_right (fun h => no (h ▸ ht))]
  exact memberGap (baseP pi)

theorem attack_test_tests {a b : ℕ} (g : TestState f L H) (h : AttackTest i a b) (li : i ∈ L)
    (kb : base i ∉ L) (kp : owner i ∉ L) (km : mate i ∉ L) :
    (∃ U ∈ H, Fresh L U ∧ AttackLocal i U) ∨
      ∃ U ∈ H, ∃ V ∈ H, ∃ W ∈ H, Fresh L U ∧ Fresh L V ∧ Fresh L W ∧
        AttackTriple i a b U V W := by
  obtain ⟨pi,ab,ap,am,bp,bb,bm,cm,cb,cp,w1,w2,w3⟩ := h
  have ib := par_rows (baseP pi)
  have ip := par_rows (own i)
  have im := kids_rows (pair_kid (mateP pi))
  have xb : pivot i ∈ row (base i) := memberGap (baseP pi)
  have xp := in_owner pi
  have xm : pivot i ∈ row (mate i) := by
    rw [← pivot_mate pi]
    exact (in_pair (mateP pi)).1
  have fork : Fork pts H (row (base i)) (row (owner i)) (row (mate i)) (pivot i) := by
    refine ⟨⟨g.ret _ ib kb,g.ret _ ip kp,g.ret _ im km⟩,⟨xb,xp,xm⟩,
      ⟨a,ab,ap,am⟩,⟨b,bp,bb,bm⟩,⟨_,cm,cb,cp⟩,?_⟩
    have := (sizes.1 _ (baseP pi)).2
    have := (sizes.1 _ (own i)).2
    have := (sizes.2.1 _ (pair_kid (mateP pi))).2
    omega
  have xd := rowSub ib xb
  have ad := rowSub ib ab
  have bd := rowSub ip bp
  have cd := rowSub im cm
  have xa : pivot i ≠ a := fun h => ap (h ▸ xp)
  have xb' : pivot i ≠ b := fun h => bb (h ▸ xb)
  have xc : pivot i ≠ tip (mate i) := fun h => cb (h ▸ xb)
  have ane : a ≠ b := fun h => bb (h ▸ ab)
  have bne : b ≠ tip (mate i) := fun h => cp (h ▸ bp)
  have cne : tip (mate i) ≠ a := fun h => am (h ▸ cm)
  obtain ⟨U,u,nu,du⟩ := freshAcross_tests g li ib kb xd bd cd xb' xc bne w1
  obtain ⟨V,v,nv,dv⟩ := freshAcross_tests g li ip kp xd cd ad xc xa cne w2
  obtain ⟨W,w,nw,dw⟩ := freshAcross_tests g li im km xd ad bd xa xb' ane w3
  rcases fork_turn_tests g fork u du bp bb bm cm cb cp with ⟨xu,ub|up|um⟩|ru
  · exact .inl ⟨U,u,nu,xu,.inl ub⟩
  · exact .inl ⟨U,u,nu,xu,.inr up⟩
  · exact .inl ⟨U,u,nu,short_attack_tests pi km nu xu um⟩
  rcases fork_turn_tests g (rotate_tests fork) v dv cm cp cb ab ap am with ⟨xv,vp|vm|vb⟩|rv
  · exact .inl ⟨V,v,nv,xv,.inr vp⟩
  · exact .inl ⟨V,v,nv,short_attack_tests pi km nv xv vm⟩
  · exact .inl ⟨V,v,nv,xv,.inl vb⟩
  rcases fork_turn_tests g (rotate_tests (rotate_tests fork)) w dw ab am ap bp bm bb with ⟨xw,wm|wb|wp⟩|rw'
  · exact .inl ⟨W,w,nw,short_attack_tests pi km nw xw wm⟩
  · exact .inl ⟨W,w,nw,xw,.inl wb⟩
  · exact .inl ⟨W,w,nw,xw,.inr wp⟩
  right
  refine ⟨U,u,V,v,W,w,nu,nv,nw,?_,?_,?_,ru,rv,rw'⟩
  · intro e
    exact rv.2.2 (e ▸ ru.1 ab)
  · intro e
    exact rw'.2.1 (e ▸ ru.1 ab)
  · intro e
    exact rw'.2.2 (e ▸ rv.1 bp)

theorem attack_three_tests (g : TestState f L H) (pi : i ∈ pairs) (li : i ∈ L)
    (kb : base i ∉ L) (kp : owner i ∉ L) (km : mate i ∉ L) :
    (∃ U ∈ H, Fresh L U ∧ AttackLocal i U) ∨
      ∃ U ∈ H, ∃ V ∈ H, ∃ W ∈ H, Fresh L U ∧ Fresh L V ∧ Fresh L W ∧
        AttackTriple i (attackA i) (attackB i) U V W :=
  attack_test_tests g (attackTestAll i pi) li kb kp km

end TapeRigidity.JD04
end
