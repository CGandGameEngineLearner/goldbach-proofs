import Conjectures.Cuts.Refute91aa5156dba2b1bae239b570
import Conjectures.TriangleLogSaving.WeightedRowLoss
import Mathlib

/- Bridge -/
section

/- Use the arithmetic stripe test of JG08 and the weighted packing
   of WeightedRowLoss for the same incidence table. We do not require
   that all of the parent rows remain in the family. -/

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04

def label (f : ℕ → ℕ) (x k : ℕ) : JG11.K := JEight.tint f k x

lemma isBlank {f : ℕ → ℕ} {x : ℕ} :
    label f x = 0 ↔ JEight.invisible f x := by
  constructor
  · intro h k hk
    have := congrFun h k
    simp [label,JEight.tint,hk] at this
  · intro h
    funext k
    simp [label,JEight.tint,h k]

lemma smallBlank {f : ℕ → ℕ} (hQ : pts.image f = rowset) (hf : Set.InjOn f (↑pts : Set ℕ)) :
    (blank (label f)).card ≤ 48 :=
  JEight.sparse_bound hQ hf (filter_subset _ _) (fun _ h => isBlank.mp (mem_filter.mp h).2)

lemma convertRow (i : ℕ) (hi : i ∈ rows) : row i = JEight.R i := by
  rw [original hi,← JEight.rowEq i hi]
  rfl

lemma indexed {f : ℕ → ℕ} {M : Family} (hQ : pts.image f = rowset)
    (hf : Set.InjOn f (↑pts : Set ℕ)) (hr : JEight.actual rowset M)
    : Indexed M (JEight.stand f) := by
  have rob := JEight.canonicalRobust hQ hf hr
  have e (s : Block) (hs : s ∈ M) (w : Signal) :
      JEight.lin pts (JEight.stand f s) w = read pts (JEight.stand f s) w := by
    have sub : JEight.stand f s ⊆ pts := (JEight.canonicalNorm f M s hs).1
    rw [read_eq,sum_ite_mem,inter_eq_right.mpr sub]
    rfl
  intro s hs w v w0 wp v0 vp eq
  apply rob s hs w v ⟨w0,wp⟩ ⟨v0,vp⟩
  intro t ht
  have tm := (mem_erase.mp ht).2
  change JEight.lin pts _ w ^ 2 = JEight.lin pts _ v ^ 2
  rw [e t tm,e t tm]
  exact eq _ ht

structure State (f : ℕ → ℕ) (L : Block) (H : Family) : Prop where
  image : pts.image f = rowset
  inj : Set.InjOn f (↑pts : Set ℕ)
  dom : H ⊆ pts.powerset
  short : ∀ U ∈ H, U.card ≤ 85
  count : H.card = 175
  recov : Sparse pts H
  free : FourFree pts H
  laws : neutral H (label f)
  lost : L ⊆ rows
  ten : L.card ≤ 10
  flaws : JRSeven.flaws f ⊆ L
  ret : ∀ i ∈ rows, i ∉ L → row i ∈ H
  absent : ∀ i ∈ L, row i ∉ H
  parentLoss : ∃ p ∈ par, p ∈ L

open JEight JRSeven in
lemma match_of_eq {f : ℕ → ℕ} (hQ : D.image f = rowset) (hf : Set.InjOn f (↑D : Set ℕ))
    {i : ℕ} {s : PtSet} (hi : i ∈ I) (er : stand f s = R i) : matchesAt f i s := by
  obtain ⟨hu,_,h⟩ := norm_spec (show pull f s ⊆ D from filter_subset _ _)
  unfold matchesAt
  rw [JEight.rowEq i hi,← er,stand,← pull_img hQ s]
  rcases h with h|h
  · exact Or.inl (congrArg (fun a : PtSet => a.image f) h.symm)
  · exact Or.inr ((congrArg (fun a : PtSet => a.image f) h).trans
      ((image_subtract hf hu).trans (by rw [hQ])))

end TapeRigidity.JD04
end

end

/- Local -/
section

/- In a triple of intersecting parent rows a missing parent may be
   replaced by a retained child through the same point. Transversality
   supplies a private witness for the smaller row. -/

open Finset BalancedCuts
namespace TapeRigidity.JD04

variable {f : ℕ → ℕ} {L U : Block} {H : Family} {p q r i j x t : ℕ}

def Covered (L : Block) (x : ℕ) : Prop :=
  ∀ q ∈ par, x ∈ row q → q ∈ L → ∃ j ∈ below q, x ∈ row j ∧ j ∉ L

lemma uncovered (uniq : Set.InjOn owner (↑L : Set ℕ)) (no : ¬ Covered L x) :
    ∃ q ∈ par, q ∈ L ∧ x = gap q := by
  by_contra hn
  apply no
  intro q hq xq ql
  obtain ⟨j,hj,xj⟩ := child_at hq xq (fun e => hn ⟨q,hq,ql,e⟩)
  refine ⟨j,hj,xj,?_⟩
  intro jl
  have eq := uniq jl ql ((unchild hj).2.trans (own_par hq).symm)
  have low : 28 ≤ j := (mem_Ico.mp (unchild hj).1).1
  exact (Nat.not_le_of_lt (mem_range.mp hq)) (eq ▸ low)

lemma uncovered_iff (uniq : Set.InjOn owner (↑L : Set ℕ)) :
    ¬ Covered L x ↔ ∃ q ∈ par, q ∈ L ∧ x = gap q := by
  refine ⟨uncovered uniq,?_⟩
  rintro ⟨q,hq,ql,rfl⟩ cov
  obtain ⟨j,hj,h,_⟩ := cov q hq (memberGap hq) ql
  exact gap_miss hq hj h

lemma covered_row (uniq : Set.InjOn owner (↑L : Set ℕ))
    (avoid : ∀ q ∈ par, q ∈ L → gap q ∉ row p) : ∀ x ∈ row p, Covered L x := by
  intro x hx
  by_contra hn
  obtain ⟨q,hq,lq,rfl⟩ := uncovered uniq hn
  exact avoid q hq lq hx

lemma direction (g : State f L H) (cov : Covered L x)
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

lemma nesting (g : State f L H) (mem : U ∈ H) (loc : Local p U)
    (hi : i ∈ below p) (live : i ∉ L) (no : ¬ U ⊆ row i)
    {y : ℕ} (yi : y ∈ row i) (yu : y ∈ U) (cov : Covered L y) : row i ⊆ U := by
  obtain ⟨ki,ip⟩ := unchild hi
  have hp : p ∈ par := ip ▸ own i
  have yp := loc.1 yu
  obtain ⟨q,hq,r,hr,qp,rp,qr,yq,yr⟩ := neighbors hp yp
  obtain ⟨B,hB,sB,yB,cB,v,vB,vp,vr⟩ := direction g cov hq hp hr qp qr yq yp yr
  obtain ⟨C,hC,sC,yC,cC,w,wC,wp,wq⟩ := direction g cov hr hp hq rp qr.symm yr yp yq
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

lemma no_corner {b c : ℕ} (g : State f L H) (u : U ∈ H)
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
    direction g cov hp bh ch bp.symm cp.symm tp (ub tu) (uc tu)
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

/- Guard -/
section

/- Adapt the integer packing and clear triple from WeightedRowLoss.
   We can keep up to 114 units of child reservations when at most ten
   rows are absent. Total mass is an extra equation, so the argument
   excludes two dependent rows even when some parents are lost. -/

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04

variable {f : ℕ → ℕ} {L J : Block} {H : Family} {U V : Block}

structure Guard (L J : Block) (d : Signal) : Prop where
  total : ∑ x ∈ pts, d x = 0
  parents : ∀ p ∈ par, p ∉ L → ∑ x ∈ row p, d x = 0
  children : ∀ i ∈ J, i ∉ L → ∑ x ∈ row i, d x = 0

def Controlled (L U : Block) : Prop :=
  ∃ J : Block, J ⊆ kids ∧ J.card ≤ 60 ∧ toll J ≤ 57 ∧
    ∀ d : Signal, Guard L J d → ∑ x ∈ U, d x = 0

lemma Guard.mono {K : Block} {d : Signal} (gd : Guard L J d) (s : K ⊆ J) :
    Guard L K d :=
  ⟨gd.total,gd.parents,fun i hi => gd.children i (s hi)⟩

lemma guardPoint (budget : L.card ≤ 10) (parent : ∃ p ∈ par, p ∈ L) {J : Block} (cap : toll J ≤ 114) :
    ∃ x ∈ pts, (∀ p ∈ par, x ≠ gap p) ∧ ∀ i ∈ kids, x ∈ row i → i ∉ L ∪ J := by
  let B := kids ∩ L
  obtain ⟨p,hp,lp⟩ := parent
  have n : B.card ≤ 9 := by
    have n' : B.card < L.card := by
      refine card_lt_card ((Finset.ssubset_iff_of_subset inter_subset_right).mpr ⟨p,lp,?_⟩)
      intro h
      exact (mem_range.mp hp).not_ge (mem_Ico.mp (mem_inter.mp h).1).1
    omega
  have spent : toll B ≤ 36 := by
    have t := sum_le_card_nsmul B (fun i => mass (row i)) 4 fun i hi =>
      toll_child (mem_inter.mp hi).1
    exact t.trans (by rw [smul_eq_mul];omega)
  have free : mass (par.image gap) = 0 := by
    apply sum_eq_zero
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact packing.2.1 p hp
  have sub : ¬ pts ⊆ par.image gap ∪ ((B ∪ J).biUnion row) := by
    intro h
    have bound := (sum_le_sum_of_subset (f := weight) h).trans (union_price _ _ _)
    change mass pts ≤ mass (par.image gap) + mass ((B ∪ J).biUnion row) at bound
    rw [packing.1,free,zero_add] at bound
    have := bound.trans ((mass_bound _).trans (toll_union B J))
    omega
  obtain ⟨x,hx⟩ := sdiff_nonempty.mpr sub
  obtain ⟨xd,out⟩ := mem_sdiff.mp hx
  refine ⟨x,xd,fun p hp e => out (mem_union_left _ (mem_image.mpr ⟨p,hp,e.symm⟩)),?_⟩
  intro i hi xi h
  have b : i ∈ B ∪ J := mem_union.mpr ((mem_union.mp h).imp_left fun m => mem_inter.mpr ⟨hi,m⟩)
  exact out (mem_union_right _ (mem_biUnion.mpr ⟨i,b,xi⟩))
lemma guardTriple (budget : L.card ≤ 10) (parent : ∃ p ∈ par, p ∈ L)
    (retained : ∀ i ∈ rows, i ∉ L → row i ∈ H) {J : Block} (jk : J ⊆ kids) (cap : toll J ≤ 114)
    :
    ∃ F : Family, F ⊆ H ∧ F.card = 3 ∧ (∀ U, Fresh L U → U ∉ F) ∧ Disjoint F (reserve J) ∧
      (∀ T ∈ F, T ≠ ∅ ∧ T ≠ pts) ∧ ∀ S ∈ F, ∀ T ∈ F, S ≠ T → Cross pts S T := by
  obtain ⟨x,xd,ex,ok⟩ := guardPoint budget parent cap
  obtain ⟨hp,hq,hr,pq,pr,qr,a,b,c⟩ := indices x xd
  obtain ⟨i,hi,xi⟩ := child_at hp a (ex _ hp)
  obtain ⟨j,hj,xj⟩ := child_at hq b (ex _ hq)
  obtain ⟨k,hk,xk⟩ := child_at hr c (ex _ hr)
  obtain ⟨ic,io⟩ := unchild hi
  obtain ⟨jc,jo⟩ := unchild hj
  obtain ⟨kc,ko⟩ := unchild hk
  have ab := cross_child ic jc (fun e => pq (io.symm.trans (e.trans jo))) xi xj
  have ac := cross_child ic kc (fun e => pr (io.symm.trans (e.trans ko))) xi xk
  have bc := cross_child jc kc (fun e => qr (jo.symm.trans (e.trans ko))) xj xk
  let F : Family := {row i,row j,row k}
  have exrow : ∀ S ∈ F, ∃ v ∈ kids, x ∈ row v ∧ S = row v := by
    intro S hs
    simp only [F,mem_insert,mem_singleton] at hs
    rcases hs with rfl|rfl|rfl
    · exact ⟨i,ic,xi,rfl⟩
    · exact ⟨j,jc,xj,rfl⟩
    · exact ⟨k,kc,xk,rfl⟩
  refine ⟨F,?_,?_,?_,?_,?_,?_⟩
  · intro S hs
    obtain ⟨v,hv,xv,rfl⟩ := exrow S hs
    exact retained _ (kids_rows hv) (fun h => ok _ hv xv (mem_union_left _ h))
  · simp [F,cross_ne ab,cross_ne ac,cross_ne bc]
  · intro U new t
    obtain ⟨v,hv,xv,e⟩ := exrow U t
    exact new _ (kids_rows hv) (fun h => ok _ hv xv (mem_union_left _ h)) e.symm
  · apply disjoint_left.mpr
    intro S hs sub
    obtain ⟨v,hv,xv,rfl⟩ := exrow S hs
    rcases mem_union.mp sub with pp|jj
    · obtain ⟨p,hp',e⟩ := mem_image.mp pp
      have l := (sizes.1 p hp').1
      rw [e] at l
      have := (sizes.2.1 v hv).2
      omega
    · obtain ⟨t,ht,e⟩ := mem_image.mp jj
      exact ok _ (jk ht) (e.symm ▸ xv) (mem_union_right _ ht)
  · intro S hs
    obtain ⟨v,hv,xv,rfl⟩ := exrow S hs
    refine ⟨nonempty_iff_ne_empty.mp ⟨x,xv⟩,fun e => ?_⟩
    have := (sizes.2.1 v hv).2
    rw [e,pcard] at this
    omega
  · simp [F,ab,ac,bc,reverse_cross ab,reverse_cross ac,reverse_cross bc]

end TapeRigidity.JD04
end

end

/- Fixed -/
section

/- The fixed coordinates from WeightedRowLoss use their intact
   anchor and at most one more child, even if other parents are lost. -/

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04


lemma intact {p : ℕ} {L : Block} (h : p ∈ clean L) : p ∉ L :=
  untouched h (own_par (clean_sub h))

lemma keepFixed {L : Block} {t : ℕ} (h : t ∈ fixed L) :
    ∃ J : Block, J ⊆ kids ∧ J.card ≤ 7 ∧ toll J ≤ 23 ∧
      ∀ d : Signal, Guard L J d → d t = 0 := by
  rcases mem_union.mp h with l|r
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp l
    have m := clean_sub hp
    exact ⟨below p,filter_subset _ _,(sizes.2.2 p m).trans (by decide),(toll_below m).trans (by decide),
      fun d gd => cancel_gap m (gd.parents p m (intact hp)) fun j hj =>
        gd.children j hj (untouched hp (unchild hj).2)⟩
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp r
    obtain ⟨o,n⟩ := mem_sdiff.mp hi
    obtain ⟨pi,cl⟩ := mem_filter.mp o
    have hp := baseP pi
    refine ⟨insert i (below (base i)),insert_subset (pair_kid pi) (filter_subset _ _),
      (card_insert_le _ _).trans (Nat.succ_le_succ (sizes.2.2 _ hp)),toll_arm (pair_kid pi) hp,?_⟩
    intro d gd
    have h := gd.children i (mem_insert_self _ _) n
    have k : d (gap (base i)) = 0 :=
      cancel_gap hp (gd.parents _ hp (intact cl)) fun j hj =>
        gd.children j (mem_insert_of_mem hj) (untouched cl (unchild hj).2)
    rwa [tip_sum _ pi,pivot,k,zero_add] at h

lemma darkFixed {L H f} (g : State f L H) {t} (h : t ∈ fixed L) : label f t = 0 :=
  fixed_zero (fun j hj e => g.laws _ (g.ret j hj e)) h

lemma controlledFixed {L U : Block} {a b : ℕ} (s : U ⊆ fixed L)
    (ab : U ⊆ {a,b}) : Controlled L U := by
  have keep (x : ℕ) : ∃ J : Block, J ⊆ kids ∧ J.card ≤ 7 ∧ toll J ≤ 23 ∧
      ∀ d : Signal, Guard L J d → x ∈ U → d x = 0 := by
    by_cases m : x ∈ U
    · obtain ⟨J,hj,cj,tj,z⟩ := keepFixed (s m)
      exact ⟨J,hj,cj,tj,fun d gd _ => z d gd⟩
    · exact ⟨∅,empty_subset _,by simp,by simp [toll],fun _ _ q => (m q).elim⟩
  obtain ⟨I,hi,ci,ti,zi⟩ := keep a
  obtain ⟨J,hj,cj,tj,zj⟩ := keep b
  refine ⟨I ∪ J,union_subset hi hj,(card_union_le _ _).trans (by omega),
    (toll_union _ _).trans (by omega),?_⟩
  intro d gd
  apply sum_eq_zero
  intro x hx
  rcases mem_insert.mp (ab hx) with rfl|q
  · exact zi d (gd.mono subset_union_left) hx
  · obtain rfl := mem_singleton.mp q
    exact zj d (gd.mono subset_union_right) hx

end TapeRigidity.JD04
end

end

/- Remainder -/
section

/- Remove whole surviving children from a local measurement. A point
   left over is a gap, belongs to a lost child, or is uncovered. -/

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04

variable {f : ℕ → ℕ} {L U V J : Block} {H : Family} {p i x : ℕ}

def NoChild (L : Block) (p : ℕ) (U : Block) :=
  ∀ j ∈ below p, j ∉ L → ¬ U ⊆ row j

def whole (L : Block) (p : ℕ) (U : Block) :=
  (below p).filter fun j => j ∉ L ∧ row j ⊆ U

def rest (L : Block) (p : ℕ) (U : Block) := U \ ((whole L p U).biUnion row)

lemma restSub (L : Block) (p : ℕ) (U : Block) : rest L p U ⊆ U :=
  sdiff_subset

lemma sumRest {G : Type} [AddCommGroup G] (hp : p ∈ par)
    {w : ℕ → G} (z : ∀ j ∈ below p, j ∉ L → ∑ x ∈ row j, w x = 0) :
    ∑ x ∈ rest L p U, w x = ∑ x ∈ U, w x := by
  have sub : (whole L p U).biUnion row ⊆ U := by
    intro x h
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp h
    exact (mem_filter.mp hj).2.2 hx
  have ds : (↑(whole L p U) : Set ℕ).PairwiseDisjoint row :=
    fun i hi j hj ne => (partition_rows p hp).2.2 i (mem_filter.mp hi).1 j
      (mem_filter.mp hj).1 ne
  have h := sum_sdiff (f := w) sub
  rw [sum_biUnion ds,sum_eq_zero (s := whole L p U)
    (fun i hi => z i (mem_filter.mp hi).1 (mem_filter.mp hi).2.1),add_zero] at h
  exact h

lemma labelRest (g : State f L H) (hu : U ∈ H) (hp : p ∈ par) :
    ∑ x ∈ rest L p U, label f x = 0 :=
  (sumRest hp (fun _j hj n => g.laws _ (g.ret _ (kids_rows (unchild hj).1) n))).trans
    (g.laws _ hu)

lemma remPoint (g : State f L H) (hu : U ∈ H) (loc : Local p U)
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
  have b := nesting g hu loc hj a (nc j hj a) t u cov
  exact out (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hj,a,b⟩,t⟩)

lemma guardSumRest (U : Block) (hp : p ∈ par) {d : Signal} (gd : Guard L J d)
    (sub : below p ⊆ J) :
    ∑ x ∈ U, d x = ∑ x ∈ rest L p U, d x :=
  (sumRest hp (fun j hj => gd.children j (sub hj))).symm

lemma zeroAtGap (cl : p ∈ clean L) {d : Signal} (gd : Guard L J d) (sub : below p ⊆ J) :
    d (gap p) = 0 :=
  cancel_gap (clean_sub cl) (gd.parents p (clean_sub cl) (intact cl))
    (fun j hj => gd.children j (sub hj) (untouched cl (unchild hj).2))

lemma oneUncharged {G : Type} [AddCommGroup G] {a : ℕ → G} {d : Signal}
    (z : ∑ x ∈ V, a x = 0)
    (h : ∀ x ∈ V, a x = 0 → d x = 0)
    (few : ∀ x ∈ V, a x ≠ 0 → ∀ y ∈ V, a y ≠ 0 → x = y) :
    ∑ x ∈ V, d x = 0 := by
  apply sum_eq_zero
  intro x hx
  apply h _ hx
  by_contra ne
  apply ne
  rw [sum_eq_single_of_mem x hx] at z
  · exact z
  · exact fun y hy n => by_contra fun o => n (few y hy o x hx ne)

lemma cleanControl (g : State f L H) (hu : U ∈ H) (loc : Local p U)
    (cl : p ∈ clean L) (nc : NoChild L p U)
    (bright : ∀ x ∈ U, ¬ Covered L x → label f x ≠ 0)
    (few : ∀ x ∈ U, ¬ Covered L x → ∀ y ∈ U, ¬ Covered L y → x = y) :
    Controlled L U := by
  have hp := clean_sub cl
  have classify {x} (hx : x ∈ rest L p U) : x = gap p ∨ ¬ Covered L x := by
    rcases remPoint g hu loc hp nc hx with e|⟨j,hj,l,_⟩|bad
    · exact Or.inl e
    · exact (untouched cl (unchild hj).2 l).elim
    · exact Or.inr bad
  have z : label f (gap p) = 0 := darkFixed g (mem_union_left _ (mem_image_of_mem gap cl))
  refine ⟨below p,filter_subset _ _,(sizes.2.2 p hp).trans (by decide),
    (toll_below hp).trans (by decide),?_⟩
  intro d gd
  rw [guardSumRest U hp gd (Subset.refl _)]
  apply oneUncharged (labelRest g hu hp)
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

/- Arm -/
section

/- A clean broken pair leaves three possible terms after removal of
   whole children. Its pivot is fixed. The other two are either both
   included or both excluded, since one has a nonzero label. -/

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04

variable {f : ℕ → ℕ} {L U V J : Block} {H : Family} {p i : ℕ}

def SingleLoss (L : Block) (i : ℕ) :=
  i ∈ L ∧ ∀ j ∈ L, owner j = owner i → j = i

lemma singleOfInj (h : Set.InjOn owner (↑L : Set ℕ)) (e : i ∈ L) : SingleLoss L i :=
  ⟨e, fun _ a b => h a e b⟩

lemma parentIntact (pi : i ∈ pairs) (sl : SingleLoss L i) : owner i ∉ L := by
  intro q
  have e := sl.2 _ q (own_par (own i))
  have a : 28 ≤ i := (mem_Ico.mp pi).1
  have b : owner i < 28 := mem_range.mp (own i)
  omega

lemma pairBalance {G : Type} [AddCommGroup G] {w : ℕ → G} (pi : i ∈ pairs)
    (sl : SingleLoss L i) (r : ∑ x ∈ row (owner i), w x = 0)
    (c : ∀ j ∈ below (owner i), j ∉ L → ∑ x ∈ row j, w x = 0)
    (z : w (pivot i) = 0) : w (gap (owner i)) + w (tip i) = 0 := by
  rw [kids_total _ (own i),sum_eq_single_of_mem i (child (pair_kid pi))
    (fun j hj n => c j hj (fun h => n (sl.2 j h (unchild hj).2))),
    tip_sum _ pi,z,zero_add] at r
  exact r

lemma labelBalance (g : State f L H) (pi : i ∈ pairs) (sl : SingleLoss L i)
    (cl : base i ∈ clean L) :
    label f (gap (owner i)) + label f (tip i) = 0 :=
  pairBalance pi sl (g.laws _ (g.ret _ (par_rows (own i)) (parentIntact pi sl)))
    (fun j hj e => g.laws _ (g.ret j (kids_rows (unchild hj).1) e))
    (darkFixed g (mem_union_left _ (mem_image_of_mem gap cl)))

lemma sumTriple {G : Type} [AddCommGroup G] {w : ℕ → G} (pi : i ∈ pairs)
    (sub : V ⊆ {gap (owner i), pivot i, tip i}) (z : w (pivot i) = 0) :
    ∑ x ∈ V, w x =
      restrictTo V w (gap (owner i)) + restrictTo V w (tip i) := by
  have ne : gap (owner i) ≠ pivot i :=
    fun e => base_ne pi (armUnique.1 _ (baseP pi) _ (own i) e.symm)
  have n : gap (owner i) ∉ ({pivot i,tip i} : Block) := by
    simp [ne,gap_tip (own i) pi]
  have m : pivot i ≠ tip i := gap_tip (baseP pi) pi
  have e : ∑ x ∈ ({gap (owner i),pivot i,tip i} : Block), restrictTo V w x =
      ∑ x ∈ V, w x := by
    unfold restrictTo
    rw [sum_ite_mem,inter_eq_right.mpr sub]
  rw [← e,sum_insert n,sum_pair m,show restrictTo V w (pivot i) = 0 by
    simp [restrictTo,z],zero_add]

lemma armControl (g : State f L H) (hu : U ∈ H) (loc : Local (owner i) U)
    (pi : i ∈ pairs) (sl : SingleLoss L i) (cl : base i ∈ clean L)
    (br : label f (gap (owner i)) ≠ 0)
    (nc : NoChild L (owner i) U) (cov : ∀ x ∈ U, Covered L x) :
    Controlled L U := by
  have hp := own i
  have hb := baseP pi
  have sub : rest L (owner i) U ⊆ {gap (owner i), pivot i, tip i} := by
    intro x hx
    rcases remPoint g hu loc hp nc hx with e|⟨j,hj,l,t⟩|bad
    · exact mem_insert.mpr (Or.inl e)
    · rw [sl.2 j l (unchild hj).2,pair_row pi] at t
      exact mem_insert_of_mem t
    · exact (bad (cov x (restSub _ _ _ hx))).elim
  let V := rest L (owner i) U
  have z : label f (pivot i) = 0 :=
    darkFixed g (mem_union_left _ (mem_image_of_mem gap cl))
  have eq : gap (owner i) ∈ V ↔ tip i ∈ V := by
    have a := labelRest g hu hp
    rw [sumTriple pi sub z] at a
    have b := labelBalance g pi sl cl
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

/- Capacity -/
section

open Finset BalancedCuts

namespace TapeRigidity.JD04

/- For each broken arm the pivot's base contains two further pivots.
   Either of those can be prescribed as the private witness on the base. -/
def Yw (i : ℕ) (k : Bool) := pivot (base i + if k then 56 else 28)
def Zw (i : ℕ) (_k : Bool) := read8 0x595753524f4e5d1b1a181614131d3e4a108e8d87423c05787745403f423e4a108e8d87676f6e6d6c69683f3c49787745405a6562605f5c5b (i-28)

def Candidate (L : Block) (i : ℕ) (U : Block) :=
  Fresh L U ∧ pivot i ∈ U ∧
    (U ⊆ row (base i) ∨ U ⊆ row (owner i) ∨ U ⊆ row (owner (mate i))) ∧
    ∃ k : Bool, Yw i k ∉ U ∧ Zw i k ∉ U

def Eligible (H : Family) (L : Block) (i : ℕ) :=
  i ∈ pairs ∧ i ∈ L ∧ row (base i) ∈ H ∧
    row (owner i) ∈ H ∧ row (owner (mate i)) ∈ H

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
lemma avoidShared : ∀ i ∈ pairs, ∀ j ∈ pairs, owner j = owner (mate i) →
    tip j ∈ row (owner i) → ∀ k, Zw i k = tip j := by decide +kernel

namespace Witness

def word (i : ℕ) (k : Bool) :=
  (column (pivot i) ^^^ column (Yw i k)) &&& (column (pivot i) ^^^ column (Zw i k))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8500000 in
lemma testData : ∀ i ∈ pairs, ∀ k : Bool,
    Yw i k ∈ row (base i) ∧ Yw i k ∉ row (owner i) ∧ Yw i k ∉ row (owner (mate i)) ∧
    Zw i k ∉ row (base i) ∧ Zw i k ∈ row (owner i) ∧ Zw i k ∈ row (owner (mate i)) ∧
    (∀ p ∈ par, Yw i k ∉ row p ∨ Zw i k ∉ row p) ∧
    word i k = 2^i ||| 2^(mate i) := by decide +kernel

variable {i j : ℕ} {k : Bool} {H : Family} {L U : Block}

lemma column_iff {x : ℕ} (h : x ∈ pts) (hj : j ∈ rows) :
    (column x).testBit j = true ↔ x ∈ row j := by
  rw [col_mem,original hj,mem_filter,and_iff_right h]

def Sep (i : ℕ) (k : Bool) (U : Block) :=
  (pivot i ∈ U ∧ Yw i k ∉ U ∧ Zw i k ∉ U) ∨ (pivot i ∉ U ∧ Yw i k ∈ U ∧ Zw i k ∈ U)

lemma oldSep (pi : i ∈ pairs) (hj : j ∈ rows) (h : Sep i k (row j)) :
    j = i ∨ j = mate i := by
  obtain ⟨y,_,_,_,z,_,_,w⟩ := testData i pi k
  have bit : (word i k).testBit j = true := by
    rw [word,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_xor]
    unfold Sep at h
    rw [← column_iff (x := pivot i) (gp (baseP pi)) hj,
      ← column_iff (rowSub (par_rows (baseP pi)) y) hj,
      ← column_iff (rowSub (par_rows (own i)) z) hj] at h
    rcases h with ⟨a,b,c⟩ | ⟨a,b,c⟩
    · simp [a,Bool.eq_false_iff.mpr b,Bool.eq_false_iff.mpr c]
    · simp [Bool.eq_false_iff.mpr a,b,c]
  rw [w,Nat.testBit_or,Bool.or_eq_true] at bit
  simpa [Nat.testBit_two_pow,eq_comm] using bit

lemma pivotFork (pi : i ∈ pairs)
    (hb : row (base i) ∈ H) (hp : row (owner i) ∈ H) (hq : row (owner (mate i)) ∈ H) :
    Fork pts H (row (base i)) (row (owner i)) (row (owner (mate i))) (pivot i) := by
  have b := baseP pi
  have p := own i
  have q := own (mate i)
  have bp := base_ne pi
  have bq : base i ≠ owner (mate i) := by
    simpa only [sameBase pi] using base_ne (mateP pi)
  have pq := own_ne pi
  have xq : pivot i ∈ row (owner (mate i)) := by
    rw [← pivot_mate pi]
    exact in_owner (mateP pi)
  refine ⟨⟨hb,hp,hq⟩,⟨memberGap b,in_owner pi,xq⟩,exclusive b p q bp bq,
    exclusive p b q bp.symm pq,exclusive q b p bq.symm pq.symm,?_⟩
  have := (sizes.1 _ b).2
  have := (sizes.1 _ p).2
  have := (sizes.1 _ q).2
  omega

lemma split_row {A : Block} {x y : ℕ} (ax : x ∈ A) (ay : y ∈ A)
    (s : (x ∈ U ∧ y ∉ U) ∨ (x ∉ U ∧ y ∈ U)) :
    (A ∩ U).Nonempty ∧ ¬ A ⊆ U := by
  rcases s with ⟨a,b⟩ | ⟨a,b⟩
  · exact ⟨⟨x,mem_inter.mpr ⟨ax,a⟩⟩,fun h => b (h ay)⟩
  · exact ⟨⟨y,mem_inter.mpr ⟨ay,b⟩⟩,fun h => a (h ax)⟩

lemma closeBy (pi : i ∈ pairs) (free : FourFree pts H)
    (short : ∀ U ∈ H, U.card ≤ 85) (dom : H ⊆ pts.powerset)
    (hb : row (base i) ∈ H) (hp : row (owner i) ∈ H) (hq : row (owner (mate i)) ∈ H)
    (u : U ∈ H) (s : Sep i k U) :
    pivot i ∈ U ∧ Yw i k ∉ U ∧ Zw i k ∉ U ∧
      (U ⊆ row (base i) ∨ U ⊆ row (owner i) ∨ U ⊆ row (owner (mate i))) := by
  obtain ⟨yb,yp,yq,zb,zp,zq,_,_⟩ := testData i pi k
  have f := pivotFork pi hb hp hq
  have sy : (pivot i ∈ U ∧ Yw i k ∉ U) ∨ (pivot i ∉ U ∧ Yw i k ∈ U) :=
    s.imp (fun h => ⟨h.1,h.2.1⟩) (fun h => ⟨h.1,h.2.1⟩)
  have sz : (pivot i ∈ U ∧ Zw i k ∉ U) ∨ (pivot i ∉ U ∧ Zw i k ∈ U) :=
    s.imp (fun h => ⟨h.1,h.2.2⟩) (fun h => ⟨h.1,h.2.2⟩)
  have loc : U ⊆ row (base i) ∨ U ⊆ row (owner i) ∨ U ⊆ row (owner (mate i)) := by
    by_contra! n
    obtain ⟨a,a'⟩ := split_row f.top.1 yb sy
    obtain ⟨b,b'⟩ := split_row f.top.2.1 zp sz
    obtain ⟨c,c'⟩ := split_row f.top.2.2 zq sz
    have ny : Yw i k ∉ face pts U (pivot i) := by
      rcases sy with ⟨x,y⟩ | ⟨x,y⟩
      · simpa only [face,ite_eq_left x] using y
      · rw [face,ite_eq_right x]
        exact fun h => (mem_sdiff.mp h).2 y
    rcases forkRoof f pcard (short _ u) dom free u a b c n.1 n.2.1 n.2.2 a' b' c' with r|r|r
    · exact ny (r.2.2.1 (mem_sdiff.mpr ⟨yb,yq⟩))
    · exact zb (r.1 (mem_inter.mpr ⟨zp,zq⟩))
    · exact ny (r.2.2.2 (mem_sdiff.mpr ⟨yb,yp⟩))
  rcases s with ⟨x,y,z⟩ | ⟨_,y,z⟩
  · exact ⟨x,y,z,loc⟩
  · rcases loc with l|l|l
    · exact (zb (l z)).elim
    · exact (yp (l y)).elim
    · exact (yq (l y)).elim

theorem localize_erase (k : Bool) (pi : i ∈ pairs) (li : i ∈ L) (recov : Sparse pts H)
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

theorem localize (k : Bool) (pi : i ∈ pairs) (li : i ∈ L) (recov : Sparse pts H)
    (free : FourFree pts H) (short : ∀ U ∈ H, U.card ≤ 85) (dom : H ⊆ pts.powerset)
    (hb : row (base i) ∈ H) (hp : row (owner i) ∈ H) (hq : row (owner (mate i)) ∈ H) :
    ∃ U ∈ H, Fresh L U ∧ pivot i ∈ U ∧ Yw i k ∉ U ∧ Zw i k ∉ U ∧
      (U ⊆ row (base i) ∨ U ⊆ row (owner i) ∨ U ⊆ row (owner (mate i))) := by
  have ex : ∃ e ∈ H, mate i ∈ L ∨ e = row (mate i) ∨ row (mate i) ∉ H := by
    by_cases h : row (mate i) ∈ H
    · exact ⟨_,h,.inr (.inl rfl)⟩
    · exact ⟨_,hb,.inr (.inr h)⟩
  obtain ⟨e,he,em⟩ := ex
  obtain ⟨U,ue,m⟩ := localize_erase k pi li recov free short dom hb hp hq he em
  exact ⟨U,(mem_erase.mp ue).2,m⟩

end Witness

variable {T L U : Block} {H : Family} {i : ℕ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma parentPivots : ∀ p ∈ par, ∀ i ∈ pairs, pivot i ∈ row p →
    base i = p ∨ pivot i = pivot (p + 28) ∨ pivot i = pivot (p + 56) := by
  decide +kernel

lemma candidate_for (recov : Sparse pts H) (free : FourFree pts H)
    (short : ∀ U ∈ H, U.card ≤ 85) (dom : H ⊆ pts.powerset)
    (ok : Eligible H L i) (k : Bool) :
    ∃ U ∈ H, Candidate L i U ∧ Yw i k ∉ U := by
  obtain ⟨pi,li,hb,hp,hq⟩ := ok
  obtain ⟨U,u,new,x,y,z,loc⟩ := Witness.localize k pi li recov free short dom hb hp hq
  exact ⟨U,u,⟨new,x,loc,k,y,z⟩,y⟩

lemma pair_forces_two (recov : Sparse pts H) (free : FourFree pts H)
    (short : ∀ U ∈ H, U.card ≤ 85) (dom : H ⊆ pts.powerset)
    (ok : Eligible H L i) (li : mate i ∈ L) (u : U ∈ H) :
    ∃ V ∈ H, V ≠ U ∧ Candidate L i V := by
  obtain ⟨pi,m,hb,hp,hq⟩ := ok
  obtain ⟨V,v,new,x,y,z,loc⟩ :=
    Witness.localize_erase false pi m recov free short dom hb hp hq u (.inl li)
  exact ⟨V,(mem_erase.mp v).2,(mem_erase.mp v).1,new,x,loc,false,y,z⟩

lemma Candidate.parent (ok : Eligible H L i) (h : Candidate L i U) :
    ∃ p ∈ par, U ⊆ row p := by
  rcases h.2.2.1 with a|a|a
  · exact ⟨_,baseP ok.1,a⟩
  · exact ⟨_,own i,a⟩
  · exact ⟨_,own (mate i),a⟩

/-- A common local replacement can supply at most two different arms.
    A lost mate forces a second replacement by erasure. The distinct pivots
    must all lie in one parent, whose own pivot rules out its two others. -/
theorem capacity (recov : Sparse pts H) (free : FourFree pts H)
    (short : ∀ U ∈ H, U.card ≤ 85) (dom : H ⊆ pts.powerset)
    (ok : ∀ i ∈ T, Eligible H L i)
    (single : ∀ i ∈ T, ∀ j ∈ T, ∀ U ∈ H, ∀ V ∈ H,
        Candidate L i U → Candidate L j V → U = V) : T.card ≤ 2 := by
  rcases T.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · simp
  obtain ⟨U,u,cu,_⟩ := candidate_for recov free short dom (ok _ hi) false
  obtain ⟨p,hp,up⟩ := cu.parent (ok _ hi)
  have distinct : Set.InjOn pivot (↑T : Set ℕ) := by
    intro j hj k hk eq
    have pj := (ok j hj).1
    have pk := (ok k hk).1
    have b := armUnique.1 _ (baseP pk) _ (baseP pj) eq.symm
    rcases armOptions pj pk b with s|s
    · exact s.symm
    have m : mate j ∈ L := s ▸ (ok k hk).2.1
    obtain ⟨V,v,ne,cv⟩ := pair_forces_two recov free short dom (ok _ hj) m u
    exact (ne (single j hj i hi V v U u cv cu)).elim
  have data (j : ℕ) (hj : j ∈ T) (k : Bool) : pivot j ∈ U ∧ Yw j k ∉ U := by
    obtain ⟨V,v,cv,out⟩ := candidate_for recov free short dom (ok _ hj) k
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

theorem twoCandidates (recov : Sparse pts H) (free : FourFree pts H)
    (short : ∀ U ∈ H, U.card ≤ 85) (dom : H ⊆ pts.powerset)
    (ok : ∀ i ∈ T, Eligible H L i) (many : 2 < T.card) :
    ∃ i ∈ T, ∃ j ∈ T, ∃ U ∈ H, ∃ V ∈ H,
      U ≠ V ∧ Candidate L i U ∧ Candidate L j V := by
  by_contra no
  apply many.not_ge
  apply capacity recov free short dom ok
  intro i hi j hj U u V v a b
  by_contra ne
  exact no ⟨i,hi,j,hj,U,u,V,v,ne,a,b⟩

end TapeRigidity.JD04

end

/- Deficit -/
section

/- Each parent contributes only three points to the union of affected sets.
   The only possible extra point of a child is its mate. It counts as
   extra only if its home is outside the set of parents with losses. -/

noncomputable section
namespace JDDeficit
open Finset JRSeven JEight PhaseRows

def owners (B : Finset ℕ) := B.image (fun i => i % 28)

def dups (B : Finset ℕ) :=
  B.filter fun i => ∃ j ∈ B, j ≠ i ∧ j % 28 = i % 28

lemma owner_mem {B : Finset ℕ} {i : ℕ} (hi : i ∈ B) : i % 28 ∈ owners B :=
  mem_image_of_mem (fun x => x % 28) hi

lemma owner_small (B : Finset ℕ) : owners B ⊆ PI := by
  intro p hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  exact mem_range.mpr (Nat.mod_lt _ (by decide))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma coreSize : ∀ p ∈ PI, (affected p).card = 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma coreData : ∀ i ∈ I,
    (i ∈ J → c i = c (i % 28) ||| 2 ^ mate i ∧ (c (home i)).testBit (mate i) = true) ∧
    (i ∉ J → c i = c (i % 28)) := by decide +kernel

lemma extra {i x : ℕ} (hi : i ∈ I) (hx : x ∈ affected i)
    (h : x ∉ affected (i % 28)) :
    i ∈ J ∧ x = mate i ∧ x ∈ affected (home i) := by
  obtain ⟨hd,hc⟩ := mem_filter.mp hx
  have hn : ¬ (c (i % 28)).testBit x = true :=
    fun hm => h (mem_filter.mpr ⟨hd,hm⟩)
  by_cases hj : i ∈ J
  · obtain ⟨e,t⟩ := (coreData i hi).1 hj
    rw [e,Nat.testBit_or,Bool.or_eq_true] at hc
    have ht := hc.resolve_left hn
    have he : x = mate i := by simpa [Nat.testBit_two_pow,eq_comm] using ht
    subst x
    exact ⟨hj,rfl,mem_filter.mpr ⟨hd,t⟩⟩
  · rw [(coreData i hi).2 hj] at hc
    exact (hn hc).elim

lemma cores_le {T : Finset ℕ} (h : T ⊆ PI) :
    (T.biUnion affected).card ≤ 3 * T.card := by
  calc
    _ ≤ ∑ p ∈ T, (affected p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ T, 3 := sum_le_sum fun p hp => (coreSize _ (h hp)).le
    _ = _ := by simp [Nat.mul_comm]

lemma coreBound (B : Finset ℕ) :
    ((owners B).biUnion affected).card ≤ 3 * (owners B).card :=
  cores_le (owner_small B)

lemma duplicates {B : Finset ℕ} (h10 : B.card ≤ 10) (h9 : 9 ≤ (owners B).card) :
    (owners (dups B)).card ≤ 1 ∧ (dups B).card ≤ 2 ∧
    ((owners B).card = 10 → (dups B).card = 0) := by
  by_cases h : (dups B).Nonempty
  · obtain ⟨i,hi⟩ := h
    obtain ⟨hi,j,hj,hne,he⟩ := mem_filter.mp hi
    have hj' : j ∈ B.erase i := mem_erase.mpr ⟨hne,hj⟩
    have ho : owners B ⊆ owners (B.erase i) := by
      intro p hp
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hp
      by_cases e : k = i
      · subst k
        exact mem_image.mpr ⟨j,hj',he⟩
      · exact owner_mem (mem_erase.mpr ⟨e,hk⟩)
    have low := card_le_card ho
    have high : (owners (B.erase i)).card ≤ (B.erase i).card := card_image_le
    have ce := card_erase_of_mem hi
    have inj : Set.InjOn (fun i : ℕ => i % 28) (↑(B.erase i) : Set ℕ) := by
      apply injOn_of_card_image_eq
      change (owners (B.erase i)).card = _
      omega
    have sub : dups B ⊆ {i,j} := by
      intro u hu
      obtain ⟨hu,v,hv,hvu,ev⟩ := mem_filter.mp hu
      by_cases ui : u = i
      · exact mem_insert.mpr (Or.inl ui)
      have hu' : u ∈ B.erase i := mem_erase.mpr ⟨ui,hu⟩
      by_cases vi : v = i
      · subst v
        have uj : u = j := inj hu' hj' (ev.symm.trans he.symm)
        exact mem_insert.mpr (Or.inr (mem_singleton.mpr uj))
      · exact (hvu (inj (mem_erase.mpr ⟨vi,hv⟩) hu' ev)).elim
    have sub' : owners (dups B) ⊆ {i % 28} := by
      intro p hp
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hp
      rcases mem_insert.mp (sub hk) with rfl | h
      · exact mem_singleton_self _
      · rw [mem_singleton.mp h]
        exact mem_singleton.mpr he
    refine ⟨(card_le_card sub').trans (by simp), (card_le_card sub).trans ?_, ?_⟩
    · simp [Ne.symm hne]
    · intro hh
      omega
  · simp [not_nonempty_iff_eq_empty.mp h,owners]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma tipSizes : ∀ p ∈ PI,
    (J.filter (fun i => tip i ∈ R p ∧ i % 28 ≠ p)).card ≤ 4 ∧
    (J.filter (fun i => tip i ∈ R p ∧ home i ≠ p)).card ≤ 4 := by decide +kernel

open scoped Classical

def safe (f : ℕ → ℕ) (B : Finset ℕ) :=
  B.filter (fun i => i ∈ J ∧ home i ∉ owners B ∧ ¬ invisible f (mate i))

def solid (f : ℕ → ℕ) (B : Finset ℕ) :=
  (safe f B).filter (fun i => ∀ j ∈ B, j % 28 = i % 28 → j = i)

variable {f : ℕ → ℕ} {B : Finset ℕ}

lemma safe_subset : safe f B ⊆ B := filter_subset _ _
lemma solid_subset : solid f B ⊆ safe f B := filter_subset _ _

lemma tipBound (f : ℕ → ℕ) (B : Finset ℕ) (p : ℕ) (hp : p ∈ PI) :
    ((safe f B).filter (fun i => tip i ∈ R p)).card ≤ 4 := by
  by_cases h : p ∈ owners B
  · refine le_trans (card_le_card ?_) (tipSizes p hp).2
    intro i hi
    obtain ⟨hs,ht⟩ := mem_filter.mp hi
    obtain ⟨_,hj,hn,_⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨hj,ht,fun e => hn (e.symm ▸ h)⟩
  · refine le_trans (card_le_card ?_) (tipSizes p hp).1
    intro i hi
    obtain ⟨hs,ht⟩ := mem_filter.mp hi
    obtain ⟨hb,hj,_⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨hj,ht,fun e => h (e ▸ owner_mem hb)⟩

lemma solidBound (f : ℕ → ℕ) (B : Finset ℕ) :
    (safe f B).card ≤ (solid f B).card + (dups B).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro i hi
  by_cases h : ∀ j ∈ B, j % 28 = i % 28 → j = i
  · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
  · push Not at h
    obtain ⟨j,hj,he,hne⟩ := h
    exact mem_union_right _ (mem_filter.mpr ⟨safe_subset hi,j,hj,hne,he⟩)

lemma cover_mono {A : Finset ℕ} {x : ℕ} (h : A ⊆ B) (hv : ¬ invisible f x)
    (hu : x ∉ A.biUnion affected → invisible f x) : x ∈ B.biUnion affected := by
  by_contra hn
  exact hv (hu (fun k => hn (biUnion_subset_biUnion_of_subset_left affected h k)))

set_option maxRecDepth 8192 in
lemma hit (hf : Set.InjOn f (↑D : Set ℕ)) (hFB : flaws f ⊆ B) {x : ℕ}
    (hx : x ∈ F) (hv : ¬ invisible f x) : x ∈ B.biUnion affected :=
  cover_mono hFB hv (avoid (isFlaw f) hf hx)

lemma visibleBound (hQ : D.image f = rowset) (hf : Set.InjOn f (↑D : Set ℕ))
    (hFB : flaws f ⊆ B) :
    36 ≤ (F.filter (fun x => ¬ invisible f x)).card ∧
    F.filter (fun x => ¬ invisible f x) ⊆ B.biUnion affected := by
  let V := F.filter (fun x => ¬ invisible f x)
  have hs : F \ V ⊆ D := sdiff_subset.trans (filter_subset _ _)
  have hz : ∀ x ∈ F \ V, invisible f x := by
    intro x hx
    obtain ⟨hF,hV⟩ := mem_sdiff.mp hx
    by_contra hn
    exact hV (mem_filter.mpr ⟨hF,hn⟩)
  have hl := sparse_bound hQ hf hs hz
  rw [card_sdiff_of_subset (show V ⊆ F from filter_subset _ _), many] at hl
  refine ⟨show 36 ≤ V.card from by omega, ?_⟩
  intro x hx
  obtain ⟨hF,hV⟩ := mem_filter.mp hx
  exact hit hf hFB hF hV

lemma estimate (hQ : D.image f = rowset) (hf : Set.InjOn f (↑D : Set ℕ))
    (hFB : flaws f ⊆ B) (hB : B ⊆ I) :
    36 ≤ 3 * (owners B).card + (safe f B).card := by
  obtain ⟨hl,hu⟩ := visibleBound hQ hf hFB
  let U := (owners B).biUnion affected
  have sub : F.filter (fun x => ¬ invisible f x) ⊆ U ∪ (safe f B).image mate := by
    intro x hx
    by_cases h : x ∈ U
    · exact mem_union_left _ h
    obtain ⟨i,hi,ha⟩ := mem_biUnion.mp (hu hx)
    obtain ⟨hj,he,ht⟩ := extra (hB hi) ha
      (fun hc => h (mem_biUnion.mpr ⟨_,owner_mem hi,hc⟩))
    subst x
    have hn : home i ∉ owners B := fun hm => h (mem_biUnion.mpr ⟨_,hm,ht⟩)
    exact mem_union_right _ (mem_image_of_mem mate
      (mem_filter.mpr ⟨hi,hj,hn,(mem_filter.mp hx).2⟩))
  exact hl.trans ((card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add (coreBound B) card_image_le)))

lemma nine (hQ : D.image f = rowset) (hf : Set.InjOn f (↑D : Set ℕ))
    (hFB : flaws f ⊆ B) (hB : B ⊆ I) (h10 : B.card ≤ 10) (h9 : (owners B).card = 9) :
    9 ≤ (safe f B).card ∧ 7 ≤ (solid f B).card ∧
    (owners (dups B)).card ≤ 1 ∧ (dups B).card ≤ 2 := by
  have low := estimate hQ hf hFB hB
  obtain ⟨hd,hd',_⟩ := duplicates h10 h9.ge
  have high := solidBound f B
  exact ⟨by omega,by omega,hd,hd'⟩

lemma six (hQ : D.image f = rowset) (hf : Set.InjOn f (↑D : Set ℕ))
    (hFB : flaws f ⊆ B) (hB : B ⊆ I) (h10 : B.card ≤ 10) :
    6 ≤ (solid f B).card := by
  have low := estimate hQ hf hFB hB
  have high := solidBound f B
  have sc := card_le_card (safe_subset (f := f) (B := B))
  have oc : (owners B).card ≤ B.card := card_image_le
  by_cases h9 : (owners B).card = 9
  · exact (show 6 ≤ 7 from by decide).trans (nine hQ hf hFB hB h10 h9).2.1
  have hh : (owners B).card = 10 := by omega
  have hd := (duplicates h10 (by omega)).2.2 hh
  omega


/- The marked points are holes or mates. A retained pair has the same
   visibility at both endpoints. Thus only a lost pair can contribute
   a visible mate at an invisible hole. -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
lemma coreHole : ∀ p ∈ PI, hole p ∈ F ∧
    ∀ i ∈ I, (c i).testBit (hole p) = true → i % 28 = p := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
lemma classification : ∀ x ∈ F,
    (∃ p ∈ PI, x = hole p ∧ (c p).testBit x = true) ∨
    (∃ j ∈ J, x = mate j) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma twoAtHome : ∀ p ∈ PI, (J.filter (fun i => home i = p)).card ≤ 2 := by
  decide +kernel

def active (f : ℕ → ℕ) := PI.filter (fun p => ¬ invisible f (hole p))

def bright (f : ℕ → ℕ) (B : Finset ℕ) :=
  B.filter (fun i => i ∈ J ∧ home i ∉ active f ∧ ¬ invisible f (mate i))

lemma bright_sub : bright f B ⊆ B := filter_subset _ _

lemma active_sub (hf : Set.InjOn f (↑D : Set ℕ)) (hFB : flaws f ⊆ B) (hB : B ⊆ I) :
    active f ⊆ owners B := by
  intro p hp
  obtain ⟨hp,hv⟩ := mem_filter.mp hp
  obtain ⟨hh,hc⟩ := coreHole p hp
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp (hit hf hFB hh hv)
  exact mem_image.mpr ⟨i,hi,hc i (hB hi) (mem_filter.mp hx).2⟩

lemma loss_of_pair (hf : Set.InjOn f (↑D : Set ℕ)) (hFB : flaws f ⊆ B) {i : ℕ}
    (hi : i ∈ J) (ht : invisible f (tip i)) (hm : ¬ invisible f (mate i)) : i ∈ B := by
  apply hFB
  refine (isFlaw f i).mpr ⟨oldRows hi,?_⟩
  rintro ⟨s,hs,hh⟩
  rw [rowEq i (oldRows hi)] at hh
  have sil := valid_silent hf (rsub (oldRows hi)) (mem_powerset.mp hs) hh
  obtain ⟨_,_,_,_,hr,hn,_⟩ := pairData i hi
  apply hm
  intro k h
  have e := sil k
  rw [hr,sum_insert (by simpa using hn),sum_singleton,tint,ite_eq_right (ht k),tint,ite_eq_left h,
    zero_add] at e
  exact one_ne_zero e

lemma activeEstimate (hQ : D.image f = rowset) (hf : Set.InjOn f (↑D : Set ℕ))
    (hFB : flaws f ⊆ B) :
    36 ≤ 3 * (active f).card + (bright f B).card := by
  have hl := (visibleBound hQ hf hFB).1
  let U := (active f).biUnion affected
  have sub : F.filter (fun x => ¬ invisible f x) ⊆ U ∪ (bright f B).image mate := by
    intro x hx
    obtain ⟨hx,hv⟩ := mem_filter.mp hx
    have hd : x ∈ D := (mem_filter.mp hx).1
    rcases classification x hx with ⟨p,hp,rfl,hc⟩ | ⟨j,hj,rfl⟩
    · exact mem_union_left _ (mem_biUnion.mpr
        ⟨p,mem_filter.mpr ⟨hp,hv⟩,mem_filter.mpr ⟨hd,hc⟩⟩)
    · obtain ⟨hp,he,_⟩ := pairData j hj
      by_cases h : home j ∈ active f
      · have hc := ((coreData j (oldRows hj)).1 hj).2
        exact mem_union_left _ (mem_biUnion.mpr ⟨_,h,mem_filter.mpr ⟨hd,hc⟩⟩)
      have ht : invisible f (tip j) := by
        rw [← he]
        by_contra hn
        exact h (mem_filter.mpr ⟨hp,hn⟩)
      have hb := loss_of_pair hf hFB hj ht hv
      exact mem_union_right _ (mem_image_of_mem mate (mem_filter.mpr ⟨hb,hj,h,hv⟩))
  have hu : U.card ≤ 3 * (active f).card :=
    cores_le (show active f ⊆ PI from filter_subset _ _)
  exact hl.trans ((card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add hu card_image_le)))

lemma missed (f : ℕ → ℕ) (B : Finset ℕ) :
    (B \ J).card ≤ B.card - (bright f B).card := by
  rw [← card_sdiff_of_subset bright_sub]
  apply card_le_card
  intro i hi
  obtain ⟨hi,h⟩ := mem_sdiff.mp hi
  exact mem_sdiff.mpr ⟨hi,fun k => h (mem_filter.mp k).2.1⟩

lemma activeBounds (hQ : D.image f = rowset) (hf : Set.InjOn f (↑D : Set ℕ))
    (hFB : flaws f ⊆ B) (hB : B ⊆ I) (h10 : B.card ≤ 10) :
    9 ≤ (active f).card ∧ (active f).card ≤ 10 := by
  have h := activeEstimate hQ hf hFB
  have hi := card_le_card (active_sub hf hFB hB)
  have oc : (owners B).card ≤ B.card := card_image_le
  have hc := card_le_card (bright_sub (f := f) (B := B))
  omega

lemma nonJ (hQ : D.image f = rowset) (hf : Set.InjOn f (↑D : Set ℕ))
    (hFB : flaws f ⊆ B) (hB : B ⊆ I) (h10 : B.card ≤ 10) : (B \ J).card ≤ 4 := by
  have he := activeEstimate hQ hf hFB
  have hc := activeBounds hQ hf hFB hB h10
  have hm := missed f B
  omega

lemma inactive (hQ : D.image f = rowset) (hf : Set.InjOn f (↑D : Set ℕ))
    (hFB : flaws f ⊆ B) (hB : B ⊆ I) (h10 : B.card ≤ 10) {p : ℕ}
    (hp : p ∈ owners B) (hz : invisible f (hole p)) :
    (active f).card = 9 ∧ 9 ≤ (bright f B).card ∧ (B \ J).card ≤ 1 ∧
    7 ≤ (solid f B).card := by
  have sub : active f ⊆ (owners B).erase p := by
    intro q hq
    refine mem_erase.mpr ⟨?_,active_sub hf hFB hB hq⟩
    rintro rfl
    exact (mem_filter.mp hq).2 hz
  have hcard := card_le_card sub
  rw [card_erase_of_mem hp] at hcard
  have oc : (owners B).card ≤ B.card := card_image_le
  have hb := activeBounds hQ hf hFB hB h10
  have ho : (owners B).card = 10 := by omega
  have ha : (active f).card = 9 := by omega
  have he := activeEstimate hQ hf hFB
  have hm := missed f B
  refine ⟨ha,by omega,by omega,?_⟩
  have eq := eq_of_subset_of_card_le sub (by rw [card_erase_of_mem hp];omega)
  have bs : bright f B ⊆ safe f B ∪ (J.filter (fun i => home i = p)) := by
    intro i hi
    obtain ⟨hi,hj,hn,hv⟩ := mem_filter.mp hi
    by_cases e : home i = p
    · exact mem_union_right _ (mem_filter.mpr ⟨hj,e⟩)
    rw [eq] at hn
    exact mem_union_left _ (mem_filter.mpr
      ⟨hi,hj,fun h => hn (mem_erase.mpr ⟨e,h⟩),hv⟩)
  have cs := (card_le_card bs).trans (card_union_le _ _)
  have ct := twoAtHome p (owner_small B hp)
  have hd := (duplicates h10 (by omega)).2.2 ho
  have hs := solidBound f B
  omega

lemma inactive_tip (hQ : D.image f = rowset) (hf : Set.InjOn f (↑D : Set ℕ))
    (hFB : flaws f ⊆ B) (hB : B ⊆ I) (h10 : B.card ≤ 10) {i : ℕ}
    (hi : i ∈ J) (hh : home i ∈ owners B) (hz : invisible f (tip i)) :
    B.card = 10 ∧ (owners B).card = 10 ∧
    Set.InjOn (fun i : ℕ => i % 28) (↑B : Set ℕ) ∧ (B \ J).card ≤ 1 := by
  rw [← (pairData i hi).2.1] at hz
  obtain ⟨ha,_,hm,_⟩ := inactive hQ hf hFB hB h10 hh hz
  have lt := card_lt_card ((Finset.ssubset_iff_of_subset (active_sub hf hFB hB)).mpr
    ⟨home i,hh,fun h => (mem_filter.mp h).2 hz⟩)
  have ho : (owners B).card ≤ B.card := card_image_le
  exact ⟨by omega,by omega,injOn_of_card_image_eq
    (show (owners B).card = B.card from by omega),hm⟩

lemma inactive_parent (hQ : D.image f = rowset) (hf : Set.InjOn f (↑D : Set ℕ))
    (hFB : flaws f ⊆ B) (hB : B ⊆ I) (h10 : B.card ≤ 10) {p : ℕ}
    (hp : p ∈ PI) (hl : p ∈ B) (hz : invisible f (hole p)) : B.erase p ⊆ J := by
  have ho : p ∈ owners B := mem_image.mpr ⟨p,hl,Nat.mod_eq_of_lt (mem_range.mp hp)⟩
  have hc := (inactive hQ hf hFB hB h10 ho hz).2.2.1
  have hm : p ∈ B \ J :=
    mem_sdiff.mpr ⟨hl,fun h => (Nat.not_le_of_lt (mem_range.mp hp)) (mem_Ico.mp h).1⟩
  intro i hi
  obtain ⟨hne,hb⟩ := mem_erase.mp hi
  by_contra hn
  exact hne (card_le_one_iff.mp hc (mem_sdiff.mpr ⟨hb,hn⟩) hm)

end JDDeficit
end

end

/- Split -/
section

/- Each point occurs in three parents. Hence if exactly one parent is
   lost, its label sum vanishes as well. The active holes must then be
   accounted for entirely by lost children. -/

noncomputable section
open Finset BalancedCuts JDDeficit
open scoped Classical
namespace TapeRigidity.JD04

variable {f : ℕ → ℕ} {L K : Block} {H : Family} {i p : ℕ}

lemma totalLabel (g : State f L H) : ∑ x ∈ pts, label f x = 0 := by
  have hm : JRSeven.cut ∅ = PhaseRows.rowset \ pts.image f := by
    rw [g.image,sdiff_self]
    ext x
    simp [JRSeven.cut]
  have hs := JEight.valid_silent g.inj (Subset.refl pts) (empty_subset _) (Or.inr hm)
  funext k
  rw [Finset.sum_apply]
  exact hs k

lemma parentLabels (g : State f L H) :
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
    _ = 0 := by rw [totalLabel g,smul_zero]

lemma oneLabel (g : State f L H) (hp : p ∈ par) (_lp : p ∈ L)
    (only : ∀ q ∈ par, q ∈ L → q = p) : ∑ x ∈ row p, label f x = 0 := by
  have h := parentLabels g
  rw [sum_eq_single_of_mem p hp (fun q hq ne =>
    g.laws _ (g.ret q (par_rows hq) (fun e => ne (only q hq e))))] at h
  exact h

lemma allParentsZero (g : State f L H) (hp : p ∈ par) (lp : p ∈ L)
    (only : ∀ q ∈ par, q ∈ L → q = p) : ∀ q ∈ par, ∑ x ∈ row q, label f x = 0 := by
  intro q hq
  by_cases h : q ∈ L
  · rw [only q hq h]
    exact oneLabel g hp lp only
  · exact g.laws _ (g.ret q (par_rows hq) h)

lemma active_mem : p ∈ active f ↔ p ∈ par ∧ label f (gap p) ≠ 0 := by
  rw [active,mem_filter]
  exact and_congr Iff.rfl (not_congr (isBlank (f := f) (x := gap p)).symm)

set_option maxRecDepth 8192 in
lemma arm_geometry : ∀ i ∈ pairs, JEight.home i = base i ∧ JEight.mate i = tip i := by
  decide +kernel

lemma bright_mem : i ∈ bright f L ↔ i ∈ L ∧ i ∈ pairs ∧
    label f (tip i) ≠ 0 ∧ label f (pivot i) = 0 := by
  constructor
  · intro h
    obtain ⟨hl,hi,hn,hv⟩ := mem_filter.mp h
    obtain ⟨a,b⟩ := arm_geometry i hi
    rw [a] at hn
    rw [b] at hv
    refine ⟨hl,hi,fun e => hv (isBlank.mp e),?_⟩
    by_contra e
    exact hn (active_mem.mpr ⟨baseP hi,e⟩)
  · rintro ⟨hl,hi,hv,hn⟩
    obtain ⟨a,b⟩ := arm_geometry i hi
    refine mem_filter.mpr ⟨hl,hi,?_,?_⟩
    · rw [a]
      exact fun h => (active_mem.mp h).2 hn
    · rw [b]
      exact fun h => hv (isBlank.mpr h)

lemma bright_links (e : touched K = active f) : bright f L ⊆ links K := by
  intro i h
  obtain ⟨_,hi,_,hn⟩ := bright_mem.mp h
  refine mem_filter.mpr ⟨hi,mem_sdiff.mpr ⟨baseP hi,?_⟩⟩
  rw [e]
  exact fun ha => (active_mem.mp ha).2 hn

lemma bright_children : bright f L ⊆ L \ par := by
  intro i h
  obtain ⟨hl,hi,_⟩ := bright_mem.mp h
  exact mem_sdiff.mpr ⟨hl,fun hp => Nat.not_le_of_lt (mem_range.mp hp) (mem_Ico.mp hi).1⟩

lemma manySplit (g : State f L H) (hm : 2 ≤ (par ∩ L).card) :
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

lemma active_subset_erase (g : State f L H) (hp : p ∈ par) (lp : p ∈ L)
    (only : ∀ q ∈ par, q ∈ L → q = p) : active f ⊆ touched (L.erase p) := by
  intro q h
  obtain ⟨hq,hv⟩ := active_mem.mp h
  by_contra hn
  refine hv (cancel_gap hq (allParentsZero g hp lp only q hq) ?_)
  intro i hi
  obtain ⟨ki,iq⟩ := unchild hi
  have ne : i ≠ p := fun e => Nat.not_le_of_lt (mem_range.mp hp) (e ▸ (mem_Ico.mp ki).1)
  exact g.laws _ (g.ret _ (kids_rows ki) fun l =>
    hn (mem_image.mpr ⟨i,mem_erase.mpr ⟨ne,l⟩,iq⟩))

lemma oneSplit (g : State f L H) (hp : p ∈ par) (lp : p ∈ L)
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
  have sub := active_subset_erase g hp lp only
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

/- ManyLocal -/
section

/- For a broken pair with a clean base, analyze the three parents
   through the pivot. An extra point shared by both arm owners would
   have to be a nonzero tip. At a single parent, at most two pivots
   besides its own gap need to be considered for coverage. -/

noncomputable section
open Finset BalancedCuts
open scoped Classical
namespace TapeRigidity.JD04

variable {f : ℕ → ℕ} {L U : Block} {H : Family} {p i j x : ℕ}

namespace ManyLocal

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma gapPositions : ∀ p ∈ par, ∀ q ∈ par, q ≠ p → gap q ∈ row p →
    gap q = pivot (p+28) ∨ gap q = pivot (p+56) := by decide +kernel

lemma pairIndex (hi : i ∈ pairs) (e : owner i = p) : i = p+28 ∨ i = p+56 := by
  obtain ⟨hl,hh⟩ := mem_Ico.mp hi
  unfold owner at e
  omega

lemma twoPositions (su : Set.InjOn owner (↑L : Set ℕ)) (hp : p ∈ par) (n : p ∉ L)
    (hx : x ∈ row p) (bad : ¬ Covered L x) :
    x = pivot (p+28) ∨ x = pivot (p+56) := by
  obtain ⟨q,hq,lq,rfl⟩ := uncovered su bad
  exact gapPositions p hp q hq (fun e => n (e ▸ lq)) hx

lemma lit (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0) (bad : ¬ Covered L x) :
    label f x ≠ 0 := by
  obtain ⟨p,hp,lp,rfl⟩ := uncovered su bad
  exact br p (mem_image.mpr ⟨p,lp,own_par hp⟩)

lemma pivotCovered (su : Set.InjOn owner (↑L : Set ℕ))
    (cp : base i ∈ clean L) : Covered L (pivot i) := by
  by_contra bad
  obtain ⟨p,hp,lp,h⟩ := uncovered su bad
  have e := armUnique.1 _ (clean_sub cp) _ hp h
  exact intact cp (e.symm ▸ lp)

lemma twoClean (su : Set.InjOn owner (↑L : Set ℕ)) (hp : p ∈ par) (n : p ∉ L)
    (pi : i ∈ pairs) (pj : j ∈ pairs) (ip : owner i = p) (jp : owner j = p) (ne : i ≠ j)
    (ci : base i ∈ clean L) (cj : base j ∈ clean L) :
    ∀ x ∈ row p, Covered L x := by
  intro x hx
  by_contra bad
  have hi := pivotCovered su ci
  have hj := pivotCovered su cj
  have hi' := pairIndex pi ip
  have hj' := pairIndex pj jp
  rcases twoPositions su hp n hx bad with rfl|rfl
  · have h : p+28 = i ∨ p+28 = j := by omega
    rcases h with h|h
    · exact bad (h.symm ▸ hi)
    · exact bad (h.symm ▸ hj)
  · have h : p+56 = i ∨ p+56 = j := by omega
    rcases h with h|h
    · exact bad (h.symm ▸ hi)
    · exact bad (h.symm ▸ hj)

lemma cleanCase (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0) (u : U ∈ H) (loc : Local p U)
    (cl : p ∈ clean L) (nc : NoChild L p U)
    (skip : (∀ x ∈ U, ¬ Covered L x → x ≠ pivot (p+28)) ∨
      (∀ x ∈ U, ¬ Covered L x → x ≠ pivot (p+56))) : Controlled L U := by
  refine cleanControl g u loc cl nc (fun _ _ => lit su br) ?_
  intro x hx bx y hy by'
  have xn := twoPositions su (clean_sub cl) (intact cl) (loc.1 hx) bx
  have yn := twoPositions su (clean_sub cl) (intact cl) (loc.1 hy) by'
  rcases skip with h|h
  · exact (xn.resolve_left (h x hx bx)).trans (yn.resolve_left (h y hy by')).symm
  · exact (xn.resolve_right (h x hx bx)).trans (yn.resolve_right (h y hy by')).symm

lemma baseCase (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0) (cp : base i ∈ clean L)
    (u : U ∈ H) (loc : Local (base i) U) (xu : pivot i ∈ U)
    (cut : ∃ k : Bool, Yw i k ∉ U ∧ Zw i k ∉ U) : Controlled L U := by
  have nc : NoChild L (base i) U := fun _ hj _ h => gap_miss (clean_sub cp) hj (h xu)
  apply cleanCase g su br u loc cp nc
  obtain ⟨k,h,_⟩ := cut
  cases k
  · change pivot (base i+28) ∉ U at h
    exact Or.inl (fun _ hx _ e => h (e ▸ hx))
  · change pivot (base i+56) ∉ U at h
    exact Or.inr (fun _ hx _ e => h (e ▸ hx))

lemma mateCase (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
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
      apply armControl g u (i := j) (by rw [ji];exact loc) pj (singleOfInj su lj) cj h
      · rw [ji]
        exact nc
      · exact fun x hx => cov x (loc.1 hx)
    · refine cleanCase g su br u loc (mem_sdiff.mpr ⟨own i,q⟩) nc ?_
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

lemma forcedTip (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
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
    exact no_corner g u hk hj hp eq pb.symm pc.symm lk n ub uc
      (fun h => xk (h xu)) (fun h => xj (h xu)) (fun h => xp (h xu)) yk yj yp yu (cleanP y yb)
  have pj := (un _ lj (unchild hj).2).1
  rw [pair_row pj,mem_insert,mem_singleton] at yj
  exact ⟨j,lj,(unchild hj).2,yj.resolve_left (both _ (baseP pj))⟩

lemma notDouble (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0)
    (pi : i ∈ pairs) (li : i ∈ L) (cp : base i ∈ clean L)
    (un : ∀ j ∈ L, owner j = owner (mate i) → j ∈ pairs ∧ base j ∈ clean L)
    (cleanP : ∀ x ∈ row (owner i), Covered L x) (u : U ∈ H)
    (xu : pivot i ∈ U) (ub : U ⊆ row (owner i)) (uc : U ⊆ row (owner (mate i)))
    (big : ¬ U ⊆ {pivot i}) : False := by
  obtain ⟨y,yu,yn⟩ := not_subset.mp big
  have force {x} (hx : x ∈ U) (n : x ≠ pivot i) :=
    forcedTip g su pi li un cleanP u xu ub uc hx n
  obtain ⟨j,lj,jq,e⟩ := force yu (fun h => yn (mem_singleton.mpr h))
  obtain ⟨pj,cj⟩ := un _ lj jq
  have eq : U = {pivot i,tip j} := by
    refine Subset.antisymm ?_ (insert_subset xu (singleton_subset_iff.mpr (e ▸ yu)))
    intro x hx
    rw [mem_insert,mem_singleton]
    by_cases n : x = pivot i
    · exact Or.inl n
    obtain ⟨k,lk,kq,h⟩ := force hx n
    exact Or.inr (h.trans (congrArg tip (su lk lj (kq.trans jq.symm))))
  have z : label f (pivot i) = 0 := darkFixed g (mem_union_left _ (mem_image_of_mem gap cp))
  have hz := g.laws _ u
  rw [eq,sum_pair (show pivot i ≠ tip j from gap_tip (baseP pi) pj),z,zero_add] at hz
  have h := labelBalance g pj (singleOfInj su lj) cj
  rw [hz,add_zero] at h
  exact br (owner j) (mem_image_of_mem owner lj) h

lemma localCases (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0)
    (pi : i ∈ pairs) (li : i ∈ L) (cp : base i ∈ clean L)
    (un : ∀ j ∈ L, owner j = owner (mate i) → j ∈ pairs ∧ base j ∈ clean L)
    (cleanP : ∀ x ∈ row (owner i), Covered L x) (u : U ∈ H)
    (xu : pivot i ∈ U) (big : ¬ U ⊆ {pivot i})
    (whereU : U ⊆ row (base i) ∨ U ⊆ row (owner i) ∨ U ⊆ row (owner (mate i))) :
    Local (base i) U ∨ Local (owner i) U ∨ Local (owner (mate i)) U := by
  obtain ⟨y,yu,yn⟩ := not_subset.mp big
  have left (sub : U ⊆ row (base i)) (b : U ⊆ row (owner i)) : False :=
    yn (mem_singleton.mpr (privateEdge pi (sub yu) (b yu)))
  have right (sub : U ⊆ row (base i)) (b : U ⊆ row (owner (mate i))) : False := by
    apply yn
    rw [mem_singleton,← pivot_mate pi]
    exact privateEdge (mateP pi) (by rw [sameBase pi];exact sub yu) (b yu)
  have both (a : U ⊆ row (owner i)) (b : U ⊆ row (owner (mate i))) :=
    notDouble g su br pi li cp un cleanP u xu a b big
  have pick {q} (hq : q ∈ par) (sub : U ⊆ row q) :
      q = base i ∨ q = owner i ∨ q = owner (mate i) := by
    have h := stems_mem.mpr ⟨hq,sub xu⟩
    simpa only [pivotStems pi,mem_insert,mem_singleton] using h
  rcases whereU with sub|sub|sub
  · left
    refine ⟨sub,?_⟩
    intro q hq h
    rcases pick hq h with e|e|e
    · exact e
    · exact (left sub (e ▸ h)).elim
    · exact (right sub (e ▸ h)).elim
  · right
    left
    refine ⟨sub,?_⟩
    intro q hq h
    rcases pick hq h with e|e|e
    · exact (left (e ▸ h) sub).elim
    · exact e
    · exact (both sub (e ▸ h)).elim
  · right
    right
    refine ⟨sub,?_⟩
    intro q hq h
    rcases pick hq h with e|e|e
    · exact (right (e ▸ h) sub).elim
    · exact (both (e ▸ h) sub).elim
    · exact e

end ManyLocal

lemma manyLocal (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0) (pi : i ∈ pairs) (li : i ∈ L)
    (cp : base i ∈ clean L) (qk : owner (mate i) ∉ L)
    (un : ∀ j ∈ L, owner j = owner (mate i) → j ∈ pairs ∧ base j ∈ clean L)
    (cleanP : ∀ x ∈ row (owner i), Covered L x)
    (cleanQ : mate i ∈ L → ∀ x ∈ row (owner (mate i)), Covered L x)
    (u : U ∈ H) (ca : Candidate L i U) : Controlled L U := by
  obtain ⟨_,xu,whereU,cut⟩ := ca
  by_cases small : U ⊆ {pivot i}
  · have fx : pivot i ∈ fixed L := mem_union_left _ (mem_image_of_mem gap cp)
    exact controlledFixed (small.trans (singleton_subset_iff.mpr fx))
      (show U ⊆ {pivot i,pivot i} from fun _ h => mem_insert_of_mem (small h))
  rcases ManyLocal.localCases g su br pi li cp un cleanP u xu small whereU with l|l|l
  · exact ManyLocal.baseCase g su br cp u l xu cut
  · have nc : NoChild L (owner i) U := by
      intro j hj nj sub
      have e := child_unique hj (child (pair_kid pi)) (sub xu) (in_pair pi).1
      exact nj (e.symm ▸ li)
    exact armControl g u l pi (singleOfInj su li) cp
      (br _ (mem_image_of_mem owner li)) nc (fun x hx => cleanP x (l.1 hx))
  · have cm : base (mate i) ∈ clean L := by rw [sameBase pi];exact cp
    have xm : pivot (mate i) ∈ U := by rw [pivot_mate pi];exact xu
    exact ManyLocal.mateCase g su br (mateP pi) cm qk un cleanQ u l xm

end TapeRigidity.JD04
end

end

/- Rank -/
section

/- Protect the parent rows and the children needed by both proposed
   dependencies. One erased row and three crossing rows leave a basis.
   Erasing the two candidate readings from that basis frees room for
   the total mass equation and a nonzero null vector. -/

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04

variable {f : ℕ → ℕ} {L J : Block} {H : Family} {U V : Block}

lemma zeroTest {d : Signal} (s : ∑ x ∈ pts, d x = 0) {T : Block} (sub : T ⊆ pts) :
    read pts T d = 0 ↔ ∑ x ∈ T, d x = 0 := by
  rw [zero_iff,inter_eq_right.mpr sub,s]
  constructor
  · intro h
    linarith
  · intro h
    rw [h,mul_zero]

set_option maxHeartbeats 3000000 in
lemma rankModulo {Z : Family} (g : State f L H) (hu : U ∈ H) (hv : V ∈ H)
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

lemma rankTwo (g : State f L H) (hu : U ∈ H) (hv : V ∈ H)
    (nu : Fresh L U) (nv : Fresh L V) (diff : U ≠ V)
    (jk : J ⊆ kids) (cj : J.card ≤ 120) (tj : toll J ≤ 114) :
    ∃ d, Guard L J d ∧ ¬ ((∑ x ∈ U, d x) = 0 ∧ (∑ x ∈ V, d x) = 0) := by
  obtain ⟨d,h,_,k⟩ := rankModulo (Z := ∅) g hu hv nu nv diff (by simp) (by simp)
    (by simp) (by simp) jk cj tj
  exact ⟨d,h,k⟩

lemma uniqueControlled (g : State f L H) (hu : U ∈ H) (hv : V ∈ H)
    (nu : Fresh L U) (nv : Fresh L V) (cu : Controlled L U)
    (cv : Controlled L V) : U = V := by
  by_contra diff
  obtain ⟨I,isub,ic,it,ia⟩ := cu
  obtain ⟨K,ksub,kc,kt,ka⟩ := cv
  obtain ⟨d,h,bad⟩ := rankTwo g hu hv nu nv diff (union_subset isub ksub)
    ((card_union_le _ _).trans (by omega)) ((toll_union _ _).trans (by omega))
  exact bad ⟨ia d (h.mono subset_union_left),ka d (h.mono subset_union_right)⟩

end TapeRigidity.JD04
end

end

/- OneSimple -/
section

/- With one parent absent, the total sum restores that parent equation.
   If its children are all present, its gap is the only possible point
   without coverage. Keep the arms whose two owners avoid this gap. -/

noncomputable section
open Finset BalancedCuts
open scoped Classical
namespace TapeRigidity.JD04

variable {f : ℕ → ℕ} {L K J U : Block} {H : Family} {p q i j : ℕ}

lemma restoreGuard (hp : p ∈ par) (only : ∀ q ∈ par, q ∈ L → q = p)
    {d : Signal} (gd : Guard L J d) : Guard (L.erase p) J d := by
  have zp := sum_parents d
  rw [gd.total,mul_zero,sum_eq_single_of_mem p hp (fun q hq e =>
    gd.parents q hq (fun h => e (only q hq h)))] at zp
  refine ⟨gd.total,?_,?_⟩
  · intro q hq _
    by_cases lq : q ∈ L
    · rw [only q hq lq]
      exact zp
    · exact gd.parents _ hq lq
  · intro i hi n
    by_cases e : i = p
    · rw [e]
      exact zp
    · exact gd.children i hi (fun h => n (mem_erase.mpr ⟨e,h⟩))

namespace OneSimple

def outside (K : Block) (p : ℕ) :=
  K.filter fun i => gap p ∉ row (owner i) ∧ gap p ∉ row (owner (mate i))

def blockedArms (p : ℕ) :=
  pairs.filter fun i => gap p ∉ row (owner i) ∧ gap p ∈ row (owner (mate i))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma blockedBound : ∀ p ∈ par, (blockedArms p).card ≤ 4 := by decide +kernel

lemma outsideCount (hp : p ∈ par) (cl : p ∈ clean K)
    (size : K.card = 9) (inj : Set.InjOn owner (↑K : Set ℕ)) (sub : K ⊆ pairs) :
    2 < (outside K p).card := by
  let bad := K.filter fun i => gap p ∈ row (owner i)
  have incl : bad.image owner ⊆ (stems (gap p)).erase p := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    obtain ⟨hk,hx⟩ := mem_filter.mp hi
    exact mem_erase.mpr ⟨fun e => untouched cl e hk,stems_mem.mpr ⟨own i,hx⟩⟩
  have hb := card_le_card incl
  have stm := stems_mem.mpr ⟨hp,memberGap hp⟩
  rw [card_image_of_injOn (inj.mono (show bad ⊆ K from filter_subset _ _)),
    card_erase_of_mem stm,valency _ (gp hp)] at hb
  have cov : K ⊆ outside K p ∪ (bad ∪ blockedArms p) := by
    intro i hi
    by_cases a : gap p ∈ row (owner i)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hi,a⟩))
    by_cases b : gap p ∈ row (owner (mate i))
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨sub hi,a,b⟩))
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,a,b⟩)
  have hc := (card_le_card cov).trans (card_union_le _ _)
  have hd := card_union_le bad (blockedArms p)
  have he := blockedBound p hp
  omega

lemma injective (hp : p ∈ par) (cl : p ∈ clean (L.erase p))
    (inj : Set.InjOn owner (↑(L.erase p) : Set ℕ)) :
    Set.InjOn owner (↑L : Set ℕ) := by
  intro i hi j hj eq
  by_cases a : i = p
  · subst i
    by_contra b
    exact untouched cl (eq.symm.trans (own_par hp)) (mem_erase.mpr ⟨Ne.symm b,hj⟩)
  by_cases b : j = p
  · subst j
    exact (untouched cl (eq.trans (own_par hp)) (mem_erase.mpr ⟨a,hi⟩)).elim
  exact inj (mem_erase.mpr ⟨a,hi⟩) (mem_erase.mpr ⟨b,hj⟩) eq

lemma liftClean (hp : p ∈ par) (cl : q ∈ clean (L.erase p)) (n : q ≠ p) : q ∈ clean L := by
  refine mem_sdiff.mpr ⟨clean_sub cl,?_⟩
  intro h
  obtain ⟨j,lj,eq⟩ := mem_image.mp h
  have e : j ≠ p := fun r => n (eq.symm.trans ((congrArg owner r).trans (own_par hp)))
  exact untouched cl eq (mem_erase.mpr ⟨e,lj⟩)

lemma safeBase (hp : p ∈ par) (pi : i ∈ pairs) (cl : base i ∈ clean (L.erase p))
    (n : gap p ∉ row (owner i)) : base i ∈ clean L := by
  apply liftClean hp cl
  intro e
  have h := in_owner pi
  rw [pivot,e] at h
  exact n h

lemma room (su : Set.InjOn owner (↑L : Set ℕ)) (only : ∀ q ∈ par, q ∈ L → q = p)
    (n : gap p ∉ row q) : ∀ x ∈ row q, Covered L x := by
  apply covered_row su
  intro r hr lr
  rw [only r hr lr]
  exact n

lemma baseControl (g : State f L H) (hp : p ∈ par) (only : ∀ q ∈ par, q ∈ L → q = p)
    (cl : p ∈ clean (L.erase p)) (su : Set.InjOn owner (↑L : Set ℕ))
    (u : U ∈ H) (loc : Local q U) (cq : q ∈ clean L) (xu : gap q ∈ U) :
    Controlled L U := by
  have hq := clean_sub cq
  have nc : NoChild L q U := fun _j hj _ s => gap_miss hq hj (s xu)
  have sub : rest L q U ⊆ {gap q,gap p} := by
    intro x hx
    rcases remPoint g u loc hq nc hx with e|⟨j,hj,lj,_⟩|bad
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

def Regular (f : ℕ → ℕ) (L : Block) (q : ℕ) : Prop :=
  ∀ j ∈ L, owner j = q → j ∈ pairs ∧ base j ∈ clean L ∧
    SingleLoss L j ∧ label f (tip j) ≠ 0

lemma ownerCase (g : State f L H) (pi : i ∈ pairs) (cp : base i ∈ clean L)
    (ok : Regular f L (owner i)) (cov : ∀ x ∈ row (owner i), Covered L x)
    (u : U ∈ H) (xu : pivot i ∈ U) (loc : Local (owner i) U) : Controlled L U := by
  by_cases nc : NoChild L (owner i) U
  · by_cases h : owner i ∈ touched L
    · obtain ⟨j,lj,ji⟩ := mem_image.mp h
      obtain ⟨pj,cj,sl,tj⟩ := ok j lj ji
      have nz : label f (gap (owner j)) ≠ 0 := by
        intro z
        have e := labelBalance g pj sl cj
        rw [z,zero_add] at e
        exact tj e
      apply armControl g u (i := j) (by rw [ji];exact loc) pj sl cj nz
      · rw [ji]
        exact nc
      · exact fun x hx => cov x (loc.1 hx)
    · exact cleanControl g u loc (mem_sdiff.mpr ⟨own i,h⟩) nc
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

lemma doubleSmall (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (pi : i ∈ pairs) (li : i ∈ L) (cp : base i ∈ clean L)
    (ok : Regular f L (owner (mate i))) (cov : ∀ x ∈ row (owner i), Covered L x)
    (u : U ∈ H) (xu : pivot i ∈ U) (ub : U ⊆ row (owner i))
    (uc : U ⊆ row (owner (mate i))) : U ⊆ {pivot i} := by
  have un : ∀ j ∈ L, owner j = owner (mate i) → j ∈ pairs ∧ base j ∈ clean L :=
    fun j lj e => ⟨(ok j lj e).1,(ok j lj e).2.1⟩
  have force {x} (hx : x ∈ U) (n : x ≠ pivot i) :=
    ManyLocal.forcedTip g su pi li un cov u xu ub uc hx n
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
  have z : label f (pivot i) = 0 := darkFixed g (mem_union_left _ (mem_image_of_mem gap cp))
  have hz := g.laws _ u
  rw [eq,sum_pair (show pivot i ≠ tip j from gap_tip (baseP pi) pj),z,zero_add] at hz
  exact nz hz

lemma singleCandidate (pi : i ∈ pairs) (cp : base i ∈ clean L)
    (a : Local (base i) U → Controlled L U)
    (b : Local (owner i) U → Controlled L U)
    (c : Local (owner (mate i)) U → Controlled L U)
    (both : U ⊆ row (owner i) → U ⊆ row (owner (mate i)) → U ⊆ {pivot i})
    (ca : Candidate L i U) : Controlled L U := by
  obtain ⟨_,xu,whereU,_⟩ := ca
  by_cases small : U ⊆ {pivot i}
  · have fx : pivot i ∈ fixed L := mem_union_left _ (mem_image_of_mem gap cp)
    exact controlledFixed (small.trans (singleton_subset_iff.mpr fx))
      (show U ⊆ {pivot i,pivot i} from fun _ h => mem_insert_of_mem (small h))
  have left (s : U ⊆ row (base i)) (t : U ⊆ row (owner i)) : False :=
    small (fun _ hx => mem_singleton.mpr (privateEdge pi (s hx) (t hx)))
  have right (s : U ⊆ row (base i)) (t : U ⊆ row (owner (mate i))) : False := by
    apply small
    intro y hy
    rw [mem_singleton,← pivot_mate pi]
    exact privateEdge (mateP pi) (by rw [sameBase pi];exact s hy) (t hy)
  have pick {q} (hq : q ∈ par) (sub : U ⊆ row q) :
      q = base i ∨ q = owner i ∨ q = owner (mate i) := by
    have h := stems_mem.mpr ⟨hq,sub xu⟩
    simpa only [pivotStems pi,mem_insert,mem_singleton] using h
  rcases whereU with s|s|s
  · refine a ⟨s,?_⟩
    intro q hq h
    rcases pick hq h with e|e|e
    · exact e
    · exact (left s (e ▸ h)).elim
    · exact (right s (e ▸ h)).elim
  · refine b ⟨s,?_⟩
    intro q hq h
    rcases pick hq h with e|e|e
    · exact (left (e ▸ h) s).elim
    · exact e
    · exact (small (both s (e ▸ h))).elim
  · refine c ⟨s,?_⟩
    intro q hq h
    rcases pick hq h with e|e|e
    · exact (right (e ▸ h) s).elim
    · exact (small (both (e ▸ h) s)).elim
    · exact e

lemma eligible (g : State f L H) (hp : p ∈ par) (only : ∀ q ∈ par, q ∈ L → q = p)
    (hi : i ∈ outside (L.erase p) p) (pi : i ∈ pairs) (cl : base i ∈ clean (L.erase p)) :
    Eligible H L i := by
  obtain ⟨hi,a,b⟩ := mem_filter.mp hi
  have held {q} (hq : q ∈ par) (n : gap p ∉ row q) : row q ∈ H :=
    g.ret q (par_rows hq) (fun l => n ((only q hq l).symm ▸ memberGap hp))
  exact ⟨pi,(mem_erase.mp hi).2,g.ret _ (par_rows (baseP pi)) (intact (safeBase hp pi cl a)),
    held (own i) a,held (own (mate i)) b⟩

end OneSimple

open OneSimple in
lemma oneSimple (g : State f L H) (hp : p ∈ par) (lp : p ∈ L)
    (only : ∀ q ∈ par, q ∈ L → q = p) (empty : ∀ i ∈ below p, i ∉ L) : False := by
  obtain ⟨_,size,inj,_,arms⟩ := oneSplit g hp lp only
  have sub : L.erase p ⊆ pairs := fun i hi => (arms i hi).1
  have cl : p ∈ clean (L.erase p) := by
    refine mem_sdiff.mpr ⟨hp,?_⟩
    intro h
    obtain ⟨i,hi,ip⟩ := mem_image.mp h
    exact empty i (mem_filter.mpr ⟨pair_kid (sub hi),ip⟩) (mem_erase.mp hi).2
  have su := injective hp cl inj
  have ok (i) (hi : i ∈ outside (L.erase p) p) : Eligible H L i :=
    eligible g hp only hi (sub (mem_filter.mp hi).1) (arms i (mem_filter.mp hi).1).2.2.2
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
    refine singleCandidate pi cp ?_ (ownerCase g pi cp (reg a) (OneSimple.room su only a) u xu)
      (ownerCase g (mateP pi) cm (reg b) (OneSimple.room su only b) u xm)
      (doubleSmall g su pi li cp (reg b) (OneSimple.room su only a) u xu) ca
    exact fun loc => baseControl g hp only cl su u loc cp xu
  obtain ⟨i,hi,j,hj,U,u,V,v,ne,cu,cv⟩ :=
    twoCandidates g.recov g.free g.short g.dom ok (outsideCount hp cl size inj sub)
  exact ne (uniqueControlled g u v cu.1 cv.1 (control hi u cu) (control hj v cv))

end TapeRigidity.JD04
end

end

/- Attack -/
section

open Finset BalancedCuts

namespace TapeRigidity.JD04

/-- The side containing x must exclude the two specified private points. -/
def Across (x y z : ℕ) (U : Block) :=
  (x ∈ U ∧ y ∉ U ∧ z ∉ U) ∨ (x ∉ U ∧ y ∈ U ∧ z ∈ U)

def Carries (x : ℕ) (A : Block) (y z : ℕ) (U : Block) :=
  A ⊆ face pts U x ∧ y ∉ face pts U x ∧ z ∉ face pts U x

def cutWord (x y z : ℕ) := (column x ^^^ column y) &&& (column x ^^^ column z)

variable {f : ℕ → ℕ} {L A B C U V W : Block} {H : Family} {i j x y z : ℕ}

lemma Across.out (t : Across x y z U) :
    y ∉ face pts U x ∧ z ∉ face pts U x := by
  rcases t with ⟨a,b,c⟩|⟨a,b,c⟩
  · simpa only [face,ite_eq_left a] using And.intro b c
  · rw [face,ite_eq_right a]
    exact ⟨fun h => (mem_sdiff.mp h).2 b,fun h => (mem_sdiff.mp h).2 c⟩

lemma cutWord_exact (xd : x ∈ pts) (yd : y ∈ pts) (zd : z ∈ pts)
    {k : ℕ} (hk : k ∈ rows) (sep : Across x y z (row k))
    (word : cutWord x y z = 2^i ||| 2^j) : k = i ∨ k = j := by
  have test {t : ℕ} (d : t ∈ pts) : (column t).testBit k = true ↔ t ∈ row k := by
    rw [col_mem,original hk,mem_filter,and_iff_right d]
  have bit : (cutWord x y z).testBit k = true := by
    rw [cutWord,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_xor]
    unfold Across at sep
    rw [← test xd,← test yd,← test zd] at sep
    rcases sep with ⟨a,b,c⟩|⟨a,b,c⟩
    · simp [a,Bool.eq_false_iff.mpr b,Bool.eq_false_iff.mpr c]
    · simp [Bool.eq_false_iff.mpr a,b,c]
  rw [word,Nat.testBit_or,Bool.or_eq_true] at bit
  simpa [Nat.testBit_two_pow,eq_comm] using bit

lemma freshAcross (g : State f L H) (li : i ∈ L)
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
theorem fork_turn (g : State f L H) (t : Fork pts H A B C x) (u : U ∈ H)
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

/-- The surviving fork is the base, the owner of the lost arm and the
    other arm itself. The other arm's owner need not be present. -/
def AttackTest (i a b : ℕ) :=
  i ∈ pairs ∧
  a ∈ row (base i) ∧ a ∉ row (owner i) ∧ a ∉ row (mate i) ∧
  b ∈ row (owner i) ∧ b ∉ row (base i) ∧ b ∉ row (mate i) ∧
  tip (mate i) ∈ row (mate i) ∧ tip (mate i) ∉ row (base i) ∧ tip (mate i) ∉ row (owner i) ∧
  cutWord (pivot i) b (tip (mate i)) = 2^i ||| 2^(base i) ∧
  cutWord (pivot i) (tip (mate i)) a = 2^i ||| 2^(owner i) ∧
  cutWord (pivot i) a b = 2^i ||| 2^(mate i)

instance (i a b : ℕ) : Decidable (AttackTest i a b) := by unfold AttackTest; infer_instance

def attackA (i : ℕ) := Yw i true
def attackB (i : ℕ) := Zw i true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
lemma attackTestAll : ∀ i ∈ pairs, AttackTest i (attackA i) (attackB i) := by
  decide +kernel

def AttackLocal (i : ℕ) (U : Block) :=
  pivot i ∈ U ∧ (U ⊆ row (base i) ∨ U ⊆ row (owner i))

def AttackTriple (i a b : ℕ) (U V W : Block) :=
  U ≠ V ∧ U ≠ W ∧ V ≠ W ∧
  Carries (pivot i) (row (base i)) b (tip (mate i)) U ∧
  Carries (pivot i) (row (owner i)) (tip (mate i)) a V ∧
  Carries (pivot i) (row (mate i)) a b W

private lemma rotate {D : Block} (t : Fork D H A B C x) : Fork D H B C A x := by
  obtain ⟨a,ha,ab,ac⟩ := t.left
  obtain ⟨b,hb,ba,bc⟩ := t.mid
  obtain ⟨c,hc,ca,cb⟩ := t.right
  refine ⟨⟨t.rows.2.1,t.rows.2.2,t.rows.1⟩,⟨t.top.2.1,t.top.2.2,t.top.1⟩,
    ⟨b,hb,bc,ba⟩,⟨c,hc,cb,ca⟩,⟨a,ha,ab,ac⟩,?_⟩
  have := t.thin
  omega

private lemma short_attack (pi : i ∈ pairs) (keep : mate i ∉ L) (new : Fresh L U)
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

theorem attack_test {a b : ℕ} (g : State f L H) (h : AttackTest i a b) (li : i ∈ L)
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
  obtain ⟨U,u,nu,du⟩ := freshAcross g li ib kb xd bd cd xb' xc bne w1
  obtain ⟨V,v,nv,dv⟩ := freshAcross g li ip kp xd cd ad xc xa cne w2
  obtain ⟨W,w,nw,dw⟩ := freshAcross g li im km xd ad bd xa xb' ane w3
  rcases fork_turn g fork u du bp bb bm cm cb cp with ⟨xu,ub|up|um⟩|ru
  · exact .inl ⟨U,u,nu,xu,.inl ub⟩
  · exact .inl ⟨U,u,nu,xu,.inr up⟩
  · exact .inl ⟨U,u,nu,short_attack pi km nu xu um⟩
  rcases fork_turn g (rotate fork) v dv cm cp cb ab ap am with ⟨xv,vp|vm|vb⟩|rv
  · exact .inl ⟨V,v,nv,xv,.inr vp⟩
  · exact .inl ⟨V,v,nv,short_attack pi km nv xv vm⟩
  · exact .inl ⟨V,v,nv,xv,.inl vb⟩
  rcases fork_turn g (rotate (rotate fork)) w dw ab am ap bp bm bb with ⟨xw,wm|wb|wp⟩|rw'
  · exact .inl ⟨W,w,nw,short_attack pi km nw xw wm⟩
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

theorem attack_three (g : State f L H) (pi : i ∈ pairs) (li : i ∈ L)
    (kb : base i ∉ L) (kp : owner i ∉ L) (km : mate i ∉ L) :
    (∃ U ∈ H, Fresh L U ∧ AttackLocal i U) ∨
      ∃ U ∈ H, ∃ V ∈ H, ∃ W ∈ H, Fresh L U ∧ Fresh L V ∧ Fresh L W ∧
        AttackTriple i (attackA i) (attackB i) U V W :=
  attack_test g (attackTestAll i pi) li kb kp km

end TapeRigidity.JD04

end
