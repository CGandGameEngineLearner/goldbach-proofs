import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.FourPlan
import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.RowControl
import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.CertifiedPart01

/- Scalar -/
section

/- A scalar form of two-sided propagation. For a point on the negative
   side, all explanations except a given row can be excluded by looking at
   the positive anchor. Such an explanation forces the entire row negative.
   A list of proposed rows only tells the checker which implications to try. -/

noncomputable section
open Finset BalancedCuts
namespace TapeRigidity.JD04.Wide.Scalar

variable {f : ℕ → ℕ} {L K U X : Block} {H : Family} {i j x a v : ℕ} {s : Bool}

def ids (K : Block) : List ℕ :=
  (List.range 175).filter fun i => if i < 28 then decide (i ∉ K) else decide (owner i ∈ K)

def holes (K : Block) : ℕ :=
  bitmap (((List.range 28).filter fun p => decide (p ∈ K)).map gap)

def catalog (K : Block) : List (ℕ × ℕ) :=
  (holes K, 0) :: (ids K).map (fun j => (bitrow j,bitrow j)) ++ corners

lemma mem_ids (e : par ∩ L = K) (h : i ∈ carrierRows L) : i ∈ ids K := by
  rw [ids,List.mem_filter,List.mem_range]
  rcases mem_carrierRows.mp h with ⟨hp,hl⟩|⟨hk,hl⟩
  · have z := mem_range.mp hp
    have n : i ∉ K := by rw [← e]; exact fun m => hl (mem_inter.mp m).2
    simp [z,n,show i < 175 by omega]
  · obtain ⟨a,b⟩ := mem_Ico.mp hk
    have l : owner i ∈ K := e ▸ mem_inter.mpr ⟨own i,hl⟩
    simp [b,not_lt_of_ge a,l]

lemma row_id (h : i ∈ ids K) : i ∈ rows :=
  mem_range.mpr (List.mem_range.mp (List.mem_filter.mp h).1)

lemma listed (e : par ∩ L = K) (hx : x ∈ pts) (h : Support L x X) :
    ∃ t ∈ catalog K, x ∈ bits t.1 ∧ bits t.2 ⊆ X := by
  rcases h with ⟨p,hp,rfl⟩|⟨p,j,d,u,w⟩|⟨c,m,u,w,_⟩
  · refine ⟨(holes K,0),by simp [catalog],bits_mem.mpr ⟨hx,?_⟩,?_⟩
    · exact (from_bits _ _).mpr (List.mem_map.mpr ⟨p,
        List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp (mem_inter.mp hp).1),
          decide_eq_true (e ▸ hp)⟩,rfl⟩)
    · change bits 0 ⊆ X
      rw [(bits_empty _).mpr (by decide)]
      exact empty_subset _
  · refine ⟨(bitrow j,bitrow j),?_,?_,?_⟩
    · simp [catalog]
      exact .inr (.inl ⟨j,mem_ids e d.carrier,rfl⟩)
    · exact (bits_row d.index).symm ▸ u
    · exact (bits_row d.index).symm ▸ w
  · exact ⟨c,by simp [catalog,m],u,w⟩

def deny (K : Block) (v : ℕ) := v ||| diff full (canStay v (catalog K))

lemma deny_sub (e : par ∩ L = K) (onX : OnSide L X) (n : bits v ⊆ pts \ X) :
    bits (deny K v) ⊆ pts \ X := by
  rw [deny,bits_or,bits_diff,bits_full]
  apply union_subset n
  intro x hx
  obtain ⟨h,r⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨h,fun u => ?_⟩
  obtain ⟨t,m,z,k⟩ := listed e h (onX _ u)
  exact r (still_there m (disjoint_left.mpr fun _ b c => (mem_sdiff.mp (n c)).2 (k b)) z)

def force (K : Block) (a v r : ℕ) : ℕ :=
  let rest := canStay a ((catalog K).filter fun t => t.2 != r)
  if (diff (v &&& r) rest) % 2^171 == 0 then 0 else r

lemma force_sub (e : par ∩ L = K) (onY : OnSide L (pts \ X))
    (p : bits a ⊆ X) (n : bits v ⊆ pts \ X) (r : ℕ) :
    bits (force K a v r) ⊆ pts \ X := by
  unfold force
  dsimp only
  split
  · rw [(bits_empty 0).mpr (by decide)]
    exact empty_subset _
  next h =>
    rw [beq_iff_eq,← bits_empty,bits_diff,bits_and] at h
    obtain ⟨x,xh⟩ := nonempty_iff_ne_empty.mpr h
    obtain ⟨z,nb⟩ := mem_sdiff.mp xh
    have u := n (mem_inter.mp z).1
    obtain ⟨t,m,b,k⟩ := listed e (mem_sdiff.mp u).1 (onY _ u)
    by_cases eq : t.2 = r
    · exact eq ▸ k
    · exact (nb (still_there (List.mem_filter.mpr ⟨m,by simp [eq]⟩)
        (disjoint_left.mpr fun _ y c => (mem_sdiff.mp (k y)).2 (p c)) b)).elim

def extendMask (K : Block) (a v : ℕ) : List ℕ → ℕ
  | [] => v
  | j :: js => force K a v (bitrow j) ||| extendMask K a v js

lemma extend_sub (e : par ∩ L = K) (onY : OnSide L (pts \ X))
    (p : bits a ⊆ X) (n : bits v ⊆ pts \ X) (js : List ℕ) :
    bits (extendMask K a v js) ⊆ pts \ X := by
  induction js with
  | nil => exact n
  | cons j js ih =>
    rw [extendMask,bits_or]
    exact union_subset (force_sub e onY p n _) ih

def run (K : Block) (a v : ℕ) : List (List ℕ) → ℕ
  | [] => v
  | js :: tail => run K a (extendMask K a (deny K v) js) tail

lemma run_sub (e : par ∩ L = K) (onX : OnSide L X) (onY : OnSide L (pts \ X))
    (p : bits a ⊆ X) (n : bits v ⊆ pts \ X) (steps : List (List ℕ)) :
    bits (run K a v steps) ⊆ pts \ X := by
  induction steps generalizing v with
  | nil => exact n
  | cons js tail ih =>
    exact ih (extend_sub e onY p (deny_sub e onX n) js)

def mask (K : Block) (i : ℕ) (s : Bool) (steps : List (List ℕ)) :=
  run K (anchor i s) (nega i s) steps

lemma mask_sub (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (e : par ∩ L = K) (c : Tagged L H i s U) (steps : List (List ℕ)) :
    bits (mask K i s steps) ⊆ pts \ face pts U (pivot i) := by
  obtain ⟨_,onX,onY⟩ := side_data g su c.mem c.wide (face_eq U (pivot i))
  exact run_sub e onX onY c.pos c.neg steps

end TapeRigidity.JD04.Wide.Scalar
end

end

/- Dropped -/
section

/- An overlapping two-point arm need not be part of the disjoint cover.
   If one endpoint remains, its label must vanish. A clean arm permits
   one additional gap since its two endpoints already have zero label. -/

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04.Wide

variable {f : ℕ → ℕ} {L J R U X A B : Block} {H : Family} {i : ℕ}

private lemma arm_rest (g : State f L H)
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0)
    (pi : i ∈ pairs) (keep : i ∉ L)
    (sub : B ⊆ par ∩ L) (few : B.card ≤ 1) (live : B.Nonempty → base i ∈ clean L)
    (cov : R ⊆ row i ∪ B.image gap) (z : ∑ x ∈ R, label f x = 0)
    {d : Signal} (gd : Guard L (insert i (below (base i))) d) :
    ∑ x ∈ R, d x = 0 := by
  have old := g.laws _ (g.ret _ (kids_rows (pair_kid pi)) keep)
  rw [tip_sum _ pi] at old
  have eq := gd.children i (mem_insert_self _ _) keep
  by_cases cl : base i ∈ clean L
  · have px : label f (pivot i) = 0 :=
      darkFixed g (mem_union_left _ (mem_image_of_mem gap cl))
    have py : label f (tip i) = 0 := by rwa [px,zero_add] at old
    have lab : ∀ x ∈ row i, label f x = 0 := by
      intro x hx
      rw [pair_row pi,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact px
      · exact py
    have vr : R ⊆ row i := by
      let T := R \ (R ∩ row i)
      have ts : T ⊆ B.image gap := by
        intro t ht
        obtain ⟨rt,ot⟩ := mem_sdiff.mp ht
        exact (mem_union.mp (cov rt)).resolve_left fun h => ot (mem_inter.mpr ⟨rt,h⟩)
      have s : ∑ x ∈ T, label f x = 0 := by
        rw [show T = R \ (R ∩ row i) from rfl,sum_sdiff_eq_sub inter_subset_left,
          z,sum_eq_zero (fun _ h => lab _ (mem_inter.mp h).2),sub_zero]
      intro x rx
      by_contra nx
      have xt : x ∈ T := mem_sdiff.mpr ⟨rx,fun h => nx (mem_inter.mp h).2⟩
      have e : T = {x} := by
        apply Eq.symm
        apply eq_of_subset_of_card_le (singleton_subset_iff.mpr xt)
        rw [card_singleton]
        exact (card_le_card ts).trans (card_image_le.trans few)
      obtain ⟨p,hp,h⟩ := mem_image.mp (ts xt)
      have k := mem_inter.mp (sub hp)
      rw [e,sum_singleton,← h] at s
      exact br p (mem_image.mpr ⟨p,k.2,own_par k.1⟩) s
    have dx : d (pivot i) = 0 := zeroAtGap cl gd (subset_insert _ _)
    have dy : d (tip i) = 0 := by rwa [tip_sum _ pi,dx,zero_add] at eq
    apply sum_eq_zero
    intro x hx
    have t := vr hx
    rw [pair_row pi,mem_insert,mem_singleton] at t
    rcases t with rfl|rfl
    · exact dx
    · exact dy
  · have e : B = ∅ := by
      by_contra h
      exact cl (live (nonempty_iff_ne_empty.mpr h))
    have vr : R ⊆ row i := by simpa only [e,image_empty,union_empty] using cov
    have acts : base i ∈ touched L := Classical.byContradiction fun h =>
      cl (mem_sdiff.mpr ⟨baseP pi,h⟩)
    have px : label f (pivot i) ≠ 0 := br _ acts
    have py : label f (tip i) ≠ 0 := fun h => px (by simpa [h] using old)
    by_cases r : R = ∅
    · simp [r]
    have notOne : R.card ≠ 1 := by
      intro n
      obtain ⟨x,rfl⟩ := card_eq_one.mp n
      rw [sum_singleton] at z
      have xr := vr (mem_singleton_self _)
      rw [pair_row pi,mem_insert,mem_singleton] at xr
      rcases xr with rfl|rfl
      · exact px z
      · exact py z
    have rpos := card_pos.mpr (nonempty_iff_ne_empty.mpr r)
    have same : R = row i := eq_of_subset_of_card_le vr (by
      rw [pair_row pi]
      exact (card_insert_le _ _).trans (by rw [card_singleton]; omega))
    rwa [same]

theorem drop_pair (g : State f L H)
    (su : Set.InjOn owner (↑L : Set ℕ)) (br : ∀ p ∈ touched L, label f (gap p) ≠ 0)
    (u : U ∈ H) (h : X = U ∨ X = pts \ U)
    (pi : i ∈ pairs) (keep : i ∉ L)
    (dis : Set.PairwiseDisjoint (↑A : Set ℕ) row) (count : (A ∩ kids).card ≤ 8)
    (sub : B ⊆ par ∩ L) (few : B.card ≤ 1) (live : B.Nonempty → base i ∈ clean L)
    (cover : ∀ x ∈ X, x ∈ row i ∨ (∃ p ∈ B, x = gap p) ∨
      ∃ j ∈ A, j ∈ carrierRows L ∧ x ∈ row j ∧ row j ⊆ X) : Controlled L U := by
  let J := A.filter fun j => j ∈ carrierRows L ∧ row j ⊆ X
  let Y := J.biUnion row
  have ja : J ⊆ A := filter_subset _ _
  have jc : J ⊆ carrierRows L := fun _ hj => (mem_filter.mp hj).2.1
  have jd : Set.PairwiseDisjoint (↑J : Set ℕ) row :=
    fun _ hi _ hj ne => dis (ja hi) (ja hj) ne
  have ys : Y ⊆ X := by
    intro x hx
    obtain ⟨j,hj,xj⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hj).2.2 xj
  have cov : X \ Y ⊆ row i ∪ B.image gap := by
    intro x hx
    obtain ⟨xx,ny⟩ := mem_sdiff.mp hx
    rcases cover x xx with xi|⟨p,bp,e⟩|⟨j,hj,cj,xj,s⟩
    · exact mem_union_left _ xi
    · exact mem_union_right _ (mem_image.mpr ⟨p,bp,e.symm⟩)
    · exact (ny (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hj,cj,s⟩,xj⟩)).elim
  have us := mem_powerset.mp (g.dom u)
  have zx : ∑ x ∈ X, label f x = 0 := by
    rcases h with rfl|rfl
    · exact g.laws _ u
    · rw [sum_sdiff_eq_sub us,totalLabel g,g.laws _ u,sub_zero]
  have rest : ∑ x ∈ X \ Y, label f x = 0 := by
    rw [sum_sdiff_eq_sub ys,zx,show Y = J.biUnion row from rfl,
      sum_biUnion jd,sum_eq_zero (fun j hj => carrier_label g su j (jc hj)),sub_zero]
  have t := kid_toll A
  have a := toll_arm (pair_kid pi) (baseP pi)
  have e := sizes.2.2 _ (baseP pi)
  refine ⟨(A ∩ kids) ∪ insert i (below (base i)),
    union_subset inter_subset_right (insert_subset (pair_kid pi) (filter_subset _ _)),
    (card_union_le _ _).trans ?_,(toll_union _ _).trans (by omega),?_⟩
  · have := card_insert_le i (below (base i))
    omega
  intro d gd
  have zy : ∑ x ∈ Y, d x = 0 := by
    rw [show Y = J.biUnion row from rfl,sum_biUnion jd]
    apply sum_eq_zero
    intro j hj
    rcases mem_union.mp (jc hj) with k|k
    · exact gd.parents j (mem_sdiff.mp k).1 (mem_sdiff.mp k).2
    · exact gd.children j (mem_union_left _ (mem_inter.mpr ⟨ja hj,wideKids_sub L k⟩))
        (wideKid_kept su k)
  have answer := arm_rest g br pi keep sub few live cov rest (gd.mono subset_union_right)
  rw [sum_sdiff_eq_sub ys,zy,sub_zero] at answer
  rcases h with rfl|rfl
  · exact answer
  · rwa [sum_sdiff_eq_sub us,gd.total,zero_sub,neg_eq_zero] at answer

end TapeRigidity.JD04.Wide
end

end

/- ScalarCover -/
section

/- For each uncovered gap, test every possible supplier of its local
   representative. When both the supplier's pivot and the opposite tip
   are excluded, the gap lies in a whole row of the positive side. -/

noncomputable section
open Finset BalancedCuts
namespace TapeRigidity.JD04.Wide.Scalar

variable {f : ℕ → ℕ} {L K F B U X A T : Block} {H : Family}
  {i j x a v p r : ℕ} {s : Bool}

def viable (K F : Block) (j : ℕ) :=
  j ∉ F ∧ mate j ∉ F ∧ owner j ∉ K ∧ base j ∉ K ∧
    ∀ i ∈ F, owner j ≠ owner i ∧ owner j ≠ base i ∧ base j ≠ owner i

instance (K F : Block) (j : ℕ) : Decidable (viable K F j) := by
  unfold viable
  infer_instance

lemma viable_of (su : Set.InjOn owner (↑L : Set ℕ)) (e : par ∩ L = K)
    (d : failures L H = F) (z : j ∈ broken L \ failures L H) : viable K F j := by
  obtain ⟨b,n⟩ := mem_sdiff.mp z
  have l := broken_lost b
  have pj := broken_pair b
  rw [← e,← d]
  refine ⟨n,?_,?_,?_,?_⟩
  · intro h
    apply (mem_failures.mp h).2.1
    rw [mate2 pj]
    exact l
  · exact fun h => parentIntact pj (singleOfInj su l) (mem_inter.mp h).2
  · exact fun h => goodOwner (broken_base b) (mem_inter.mp h).2
  · intro i hi
    have bi := failures_sub hi
    have li := broken_lost bi
    exact ⟨fun q => n ((su l li q).symm ▸ hi),
      fun q => untouched (broken_base bi) q l,
      fun q => untouched (broken_base b) q.symm li⟩

def busy (K F : Block) (v p : ℕ) :=
  ∀ j ∈ pairs, Matching.near j = p → viable K F j →
    v.testBit (pivot j) = true ∧ v.testBit (tip (Matching.other j)) = true

instance (K F : Block) (v p : ℕ) : Decidable (busy K F v p) := by
  unfold busy
  infer_instance

lemma busy_row (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (e : par ∩ L = K) (d : failures L H = F) (u : U ∈ H)
    (wide : ∀ q ∈ par, ¬ U ⊆ row q) (side : X = U ∨ X = pts \ U)
    (n : bits v ⊆ pts \ X) (xg : gap p ∈ X)
    (sup : Matching.Supplies L (broken L \ failures L H) H p)
    (h : busy K F v p) :
    ∃ r ∈ carrierRows L, gap p ∈ row r ∧ row r ⊆ X := by
  obtain ⟨j,hj,ej,W,w,_,_,a,loc,wj⟩ := sup
  have b := (mem_sdiff.mp hj).1
  have pj := broken_pair b
  have eq : pivot (Matching.other j) = gap p := congrArg gap ej
  obtain ⟨pk,eo,_⟩ := Matching.otherData pj
  obtain ⟨pv,t⟩ := h _ pj ej (viable_of su e d hj)
  have hit := (Matching.split pj ej a loc).1
  have gone {y : ℕ} (k : v.testBit y = true) : y ∉ X := by
    intro hy
    have dom := (side_data g su u wide side).1
    exact (mem_sdiff.mp (n (bits_mem.mpr ⟨dom hy,k⟩))).2 hy
  rw [← eq] at hit xg ⊢
  exact blocked_gap g su u wide side pj pk (Matching.otherKept su b) eo.symm
    w loc wj hit xg (gone pv) (gone t)

def plain (K : Block) (v : ℕ) : Block :=
  ((ids K).filter fun j => (bitrow j &&& v) % 2^171 == 0).toFinset

lemma in_plain (e : par ∩ L = K) (n : bits v ⊆ pts \ X)
    (h : r ∈ carrierRows L) (sub : row r ⊆ X) : r ∈ plain K v := by
  have m := mem_ids e h
  refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨m,?_⟩)
  rw [beq_iff_eq,← bits_empty,bits_and,bits_row (row_id m)]
  exact disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr fun _ y z => (mem_sdiff.mp (n z)).2 (sub y))

def sep (A : Block) := ∀ j ∈ A, ∀ k ∈ A, j ≠ k → bitrow j &&& bitrow k = 0

instance (A : Block) : Decidable (sep A) := by unfold sep; infer_instance

lemma sep_rows (h : sep A) : Set.PairwiseDisjoint (↑A : Set ℕ) row := by
  intro j hj k hk nr
  apply disjoint_left.mpr
  intro x a b
  have z : (bitrow j &&& bitrow k).testBit x = true := by
    rw [Nat.testBit_and,asRow.mp a,asRow.mp b]
    rfl
  rw [h _ hj _ hk nr] at z
  simp at z

def gaps (K F B : Block) (a v : ℕ) :=
  ∀ p ∈ K, p ∈ B ∨ v.testBit (gap p) = true ∨ a.testBit (gap p) = true ∨ busy K F v p

instance (K F B : Block) (a v : ℕ) : Decidable (gaps K F B a v) := by
  unfold gaps
  infer_instance

lemma scalar_cover (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (e : par ∩ L = K) (d : failures L H = F)
    (sup : ∀ p ∈ par ∩ L, Matching.Supplies L (broken L \ failures L H) H p)
    (mi : Miss L H i) (c : Tagged L H i s U)
    (n : bits v ⊆ pts \ face pts U (pivot i))
    (clear : canStay v corners = 0) (q : gaps K F B (anchor i s) v) :
    let Y := face pts U (pivot i)
    ∀ x ∈ Y, (∃ p ∈ B, x = gap p) ∨
      ∃ r ∈ plain K v, r ∈ carrierRows L ∧ x ∈ row r ∧ row r ⊆ Y := by
  let Y := face pts U (pivot i)
  have side := face_eq U (pivot i)
  obtain ⟨dom,onX,_⟩ := side_data g su c.mem c.wide side
  dsimp only
  intro x hx
  have take (z : ∃ r ∈ carrierRows L, x ∈ row r ∧ row r ⊆ Y) :
      ∃ r ∈ plain K v, r ∈ carrierRows L ∧ x ∈ row r ∧ row r ⊆ Y := by
    obtain ⟨r,hr,xr,m⟩ := z
    exact ⟨r,in_plain e n hr m,hr,xr,m⟩
  rcases onX x hx with ⟨p,hp,rfl⟩|⟨p,r,y,rx,ry⟩|⟨t,m,z,w,_⟩
  · rcases q p (e ▸ hp) with b|b|b|b
    · exact .inl ⟨p,b,rfl⟩
    · exact ((mem_sdiff.mp (n (bits_mem.mpr ⟨dom hx,b⟩))).2 hx).elim
    · obtain ⟨kb,kp⟩ := mi.keep su
      have pos := c.pos
      rw [anchorRow (broken_pair mi.1)] at pos
      exact .inr (take ⟨anchorIndex i s,mem_carrierRows.mpr
        (.inl ⟨anchorPar (broken_pair mi.1) s,anchorKept kb kp s⟩),asRow.mpr b,pos⟩)
    · exact .inr (take (busy_row g su e d c.mem c.wide side n hx (sup p hp) b))
  · exact .inr (take ⟨r,y.carrier,rx,ry⟩)
  · have k := still_there m (seed := v)
      (disjoint_left.mpr fun _ y z => (mem_sdiff.mp (n z)).2 (w y)) z
    rw [clear,(bits_empty 0).mpr (by decide)] at k
    exact (notMem_empty _ k).elim

structure Script where
  arm : ℕ
  dir : Bool
  omitRow : ℕ
  free : Block
  steps : List (List ℕ)

def valid (K F : Block) (D : Script) :=
  let v := mask K D.arm D.dir D.steps
  let A := (plain K v).erase D.omitRow
  D.arm ∈ F ∧ D.omitRow ∈ pairs ∧ owner D.omitRow ∈ K ∧
    D.free ⊆ K ∧ D.free.card ≤ 1 ∧ canStay v corners = 0 ∧
    gaps K F D.free (anchor D.arm D.dir) v ∧ sep A ∧ (A ∩ kids).card ≤ 8

instance (K F : Block) (D : Script) : Decidable (valid K F D) := by
  unfold valid
  dsimp only
  infer_instance

theorem checked {D : Script} (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ q ∈ touched L, label f (gap q) ≠ 0)
    (e : par ∩ L = K) (d : failures L H = F)
    (sup : ∀ p ∈ par ∩ L, Matching.Supplies L (broken L \ failures L H) H p)
    (h : valid K F D) (live : D.free.Nonempty → base D.omitRow ∈ clean L) :
    FreeWide L H := by
  obtain ⟨i,pi,lo,sub,few,clear,gp,dis,cnt⟩ := h
  have mi := mem_failures.mp (d.symm ▸ i : D.arm ∈ failures L H)
  have keep : D.omitRow ∉ L :=
    wideKid_kept su (mem_wideKids.mpr ⟨pair_kid pi,(mem_inter.mp
      (e.symm ▸ lo : owner D.omitRow ∈ par ∩ L)).2⟩)
  obtain ⟨U,c⟩ : ∃ U, Tagged L H D.arm D.dir U := by
    obtain ⟨U,V,u,v,_⟩ := mi.tags g su
    cases hs : D.dir with
    | false => exact ⟨U,u⟩
    | true => exact ⟨V,v⟩
  have n := mask_sub g su e c D.steps
  have cov := scalar_cover g su e d sup mi c n clear gp
  refine ⟨U,c.mem,c.fresh,c.wide,drop_pair g su br c.mem (face_eq U (pivot D.arm))
    pi keep (sep_rows dis) cnt (sub.trans e.symm.subset) few live ?_⟩
  intro x hx
  rcases cov x hx with z|⟨r,a,b,y,w⟩
  · exact .inr (.inl z)
  by_cases eq : r = D.omitRow
  · exact .inl (eq ▸ y)
  · exact .inr (.inr ⟨r,mem_erase.mpr ⟨eq,a⟩,b,y,w⟩)

end TapeRigidity.JD04.Wide.Scalar
end

end
