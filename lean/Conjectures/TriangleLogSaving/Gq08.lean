import Mathlib
import Conjectures.TriangleLogSaving.Gq01
import Conjectures.TriangleLogSaving.Gq06
import Conjectures.TriangleLogSaving.Gq07

open Finset
open scoped Classical
namespace ShortOpt

private noncomputable def comb (P : Finset ℕ) (C : Finset ℤ) (v : ℤ → ℝ) (z : ℤ) : ℝ :=
  ∑ j ∈ C, if ∃ p ∈ P, z = (p:ℤ)+j then v j else 0

private noncomputable def cut (C : Finset ℤ) (v : ℤ → ℝ) (z : ℤ) : ℝ :=
  if z ∈ C then v z else 0

private theorem swap (P : Finset ℕ) (C : Finset ℤ) (v : ℤ → ℝ) (z : ℤ) :
    comb P C v z = ∑ p ∈ P, cut C v (z-p) := by
  let H := fun (j : ℤ) (p : ℕ) => if z=(p:ℤ)+j then v j else 0
  calc
    _ = ∑ j ∈ C, ∑ p ∈ P, H j p := by
      apply sum_congr rfl
      intro j _
      by_cases h : ∃ p ∈ P, z=(p:ℤ)+j
      · rw [ite_eq_left h]
        obtain ⟨p,hp,e⟩ := h
        rw [sum_eq_single_of_mem p hp (fun q _ hq => ite_eq_right (by omega : z ≠ (q:ℤ)+j))]
        exact (ite_eq_left e).symm
      rw [ite_eq_right h]
      exact (sum_eq_zero (fun p hp => ite_eq_right (fun e => h ⟨p,hp,e⟩))).symm
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      unfold cut
      by_cases h : z-p ∈ C
      · rw [ite_eq_left h, sum_eq_single_of_mem _ h (fun i _ hi =>
          ite_eq_right (by omega : z ≠ (p:ℤ)+i))]
        exact ite_eq_left (by omega : z=(p:ℤ)+(z-p))
      rw [ite_eq_right h]
      exact sum_eq_zero (fun j hj => ite_eq_right (fun e : z = (p:ℤ)+j =>
        h ((show j=z-p by omega) ▸ hj)))

set_option maxHeartbeats 800000 in
private theorem symmetry {P : Finset ℕ} {C : Finset ℤ} {s : ℤ} {v : ℤ → ℝ}
    (hp : P.Nonempty)
    (hs : ∀ d : ℤ, ∑ p ∈ P, comb P C v ((p:ℤ)+d) =
      ∑ p ∈ P, comb P C v ((p:ℤ)+(s-d))) :
    ∀ j, cut C v j = cut C v (s-j) := by
  let V := cut C v
  let B := (C ∪ C.image (fun i => s-i)).filter fun j => V j ≠ V (s-j)
  have memB (j : ℤ) (hj : V j ≠ V (s-j)) : j ∈ B := by
    refine mem_filter.mpr ⟨?_,hj⟩
    by_cases h : j ∈ C
    · exact mem_union_left _ h
    by_cases h' : s-j ∈ C
    · exact mem_union_right _ (mem_image.mpr ⟨s-j,h',by omega⟩)
    exact (hj (by simp [V,cut,h,h'])).elim
  by_contra! h
  obtain ⟨i,hi⟩ := h
  have hB : B.Nonempty := ⟨i,memB i hi⟩
  let j := B.max' hB
  have hj := (mem_filter.mp (B.max'_mem hB)).2
  let a := P.min' hp
  let b := P.max' hp
  let d := j + b - a
  let D := fun (p q : ℕ) => (p:ℤ)+d-q
  let g := fun p q => V (D p q)-V (s-D p q)
  have vanish (p q : ℕ) (hp' : p ∈ P) (hq' : q ∈ P) (ne : p ≠ a ∨ q ≠ b) :
      g p q = 0 := by
    have ap : a ≤ p := min'_le P _ hp'
    have qb : q ≤ b := le_max' P _ hq'
    apply sub_eq_zero.mpr
    by_contra hn
    have hh : D p q ≤ j := le_max' B _ (memB _ hn)
    unfold D d at hh
    omega
  have total : ∑ p ∈ P, ∑ q ∈ P, g p q = 0 := by
    have he := hs d
    simp only [swap] at he
    rw [sum_comm (s:=P) (f:=fun p q : ℕ => cut C v ((p:ℤ)+(s-d)-q))] at he
    simp only [g,sum_sub_distrib]
    apply sub_eq_zero.mpr
    refine he.trans (sum_congr rfl ?_)
    intro p _
    apply sum_congr rfl
    intro q _
    exact congrArg V (by unfold D;omega)
  rw [sum_eq_single_of_mem a (P.min'_mem hp) (fun p hp' hne =>
        sum_eq_zero (fun q hq => vanish p q hp' hq (Or.inl hne))),
      sum_eq_single_of_mem b (P.max'_mem hp) (fun q hq hne =>
        vanish a q (P.min'_mem hp) hq (Or.inr hne))] at total
  unfold g at total
  rw [show D a b = j by unfold D d;omega] at total
  exact hj (sub_eq_zero.mp total)

private noncomputable def matrix (P Q : Finset ℕ) (d x : ℕ) : ℝ :=
  ((P.filter fun p => Nat.dist p x = d).card:ℝ) -
    ((Q.filter fun q => Nat.dist q x = d).card:ℝ)

private def Rel (P Q : Finset ℕ) (s : ℤ) :=
  ∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)

private theorem posShift {P Q : Finset ℕ} {s : ℤ}
    (hs : 0 < s) (h : Rel P Q s) : Q = P.image (fun x => x+s.toNat) := by
  ext q
  constructor
  · intro hq
    obtain ⟨p,hp,e⟩ := (h _).mpr ⟨q,hq,rfl⟩
    exact mem_image.mpr ⟨p,hp,by omega⟩
  · intro hq
    obtain ⟨p,hp,e⟩ := mem_image.mp hq
    obtain ⟨q',hq',eq⟩ := (h _).mp ⟨p,hp,rfl⟩
    rwa [show q=q' by omega]

private theorem balanced {n : ℕ} {P Q E : Finset ℕ} {s : ℤ}
    (hb : P ∪ Q ∪ E ⊆ Icc 0 n) (hs : s ≠ 0) (h : Rel P Q s)
    {w : ℕ → ℝ} (hw : GQ.Valid E (Icc 1 n) (matrix P Q) w) (d : ℤ) :
    ∑ p ∈ P, GQ1.extW E w ((p:ℤ)+d) =
    ∑ p ∈ P, GQ1.extW E w ((p:ℤ)+(s-d)) := by
  by_cases hpos : 0 < s
  · have h' := (GQ1.balance (by omega : 0 < s.toNat) (posShift hpos h) hb w).mp hw.2 d
    rwa [Int.toNat_of_nonneg hpos.le] at h'
  have hrev : Rel Q P (-s) := by
    intro z
    constructor
    · rintro ⟨q,hq,e⟩
      obtain ⟨p,hp,hp'⟩ := (h _).mpr ⟨q,hq,rfl⟩
      exact ⟨p,hp,by omega⟩
    · rintro ⟨p,hp,e⟩
      obtain ⟨q,hq,hq'⟩ := (h _).mp ⟨p,hp,rfl⟩
      exact ⟨q,hq,by omega⟩
  let k := (-s).toNat
  have hk : 0 < k := by unfold k;omega
  have hk' : (k:ℤ) = -s := by unfold k;omega
  have hP : P = Q.image (fun x => x+k) := posShift (by omega) hrev
  have hv : ∀ d ∈ Icc 1 n, ∑ x ∈ E, matrix Q P d x * w x = 0 := by
    intro b hB
    rw [← neg_eq_zero, ← sum_neg_distrib]
    simpa only [matrix,← neg_mul,neg_sub] using hw.2 b hB
  have h' := (GQ1.balance hk hP (by rwa [union_comm Q P] : Q ∪ P ∪ E ⊆ Icc 0 n) w).mp hv
    ((k:ℤ)+d)
  rw [hP,sum_image (fun _ _ _ _ e => Nat.add_right_cancel e),
    sum_image (fun _ _ _ _ e => Nat.add_right_cancel e)]
  simp only [Nat.cast_add,add_assoc]
  rwa [show (k:ℤ) - (k+d) = k+(s-d) by omega] at h'

private def full (P E : Finset ℕ) (j : ℤ) :=
  ∀ p ∈ P, ∃ x ∈ E, (x:ℤ) = (p:ℤ)+j

private noncomputable def pool (n : ℕ) (P E : Finset ℕ) (s : ℤ) :=
  (Icc (-(n:ℤ)) (n:ℤ)).filter fun j => full P E j ∧ full P E (s-j)

private theorem closed {n : ℕ} {P Q E : Finset ℕ} {s : ℤ}
    (hp : P.Nonempty) (hb : P ∪ Q ∪ E ⊆ Icc 0 n) (j : ℤ)
    (h : full P E j) (h' : full P E (s-j)) : j ∈ pool n P E s := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨x,hx,ex⟩ := h p hp
  have h1 := (mem_Icc.mp (hb (mem_union_left _ (mem_union_left _ hp)))).2
  have h2 := (mem_Icc.mp (hb (mem_union_right _ hx))).2
  exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),h,h'⟩

private def Short (P E : Finset ℕ) (K : ℕ) (w : ℕ → ℝ) :=
  ∃ C : Finset ℤ, C.card ≤ K ∧ ∃ v : ℤ → ℝ, ∀ z, GQ1.extW E w z = comb P C v z

private theorem restrictSum {P E : Finset ℕ} {w : ℕ → ℝ} {C : Finset ℤ} {v : ℤ → ℝ}
    (hv : ∀ z, GQ1.extW E w z = comb P C v z)
    (x : ℕ) (hx : x ∈ E) :
    w x = ∑ j ∈ C, if ∃ p ∈ P, (x:ℤ) = (p:ℤ)+j then v j else 0 := by
  have h := hv x
  rw [GQ1.extW,ite_eq_left (show ∃ a ∈ E, (x:ℤ) = (a:ℤ) from ⟨x,hx,rfl⟩),
    Int.toNat_natCast] at h
  exact h

set_option maxHeartbeats 1100000 in
private theorem decompose {n : ℕ} {P Q E : Finset ℕ} {s : ℤ}
    (hp : P.Nonempty) (hb : P ∪ Q ∪ E ⊆ Icc 0 n) (hs : s ≠ 0) (h : Rel P Q s)
    {w : ℕ → ℝ} (hw : GQ.Valid E (Icc 1 n) (matrix P Q) w)
    {C : Finset ℤ} {v : ℤ → ℝ} (hv : ∀ z, GQ1.extW E w z = comb P C v z)
    (hn : ∀ j ∈ C, 0 ≤ v j) :
    GQ.Decomp P E s (pool n P E s) w := by
  let D := pool n P E s
  have sy : ∀ j, cut C v j = cut C v (s-j) := by
    apply symmetry hp
    intro d
    simp only [← hv]
    exact balanced hb hs h hw d
  have nn (j : ℤ) : 0 ≤ cut C v j := by
    unfold cut
    split
    · exact hn j ‹_›
    exact le_rfl
  have hfull (j : ℤ) (hj : cut C v j ≠ 0) : full P E j := by
    intro p hp'
    have jC : j ∈ C := by
      by_contra he
      exact hj (ite_eq_right he)
    have pos : 0 < GQ1.extW E w (p+j) := by
      rw [hv,comb]
      have lo := single_le_sum (s:=C)
        (f:=fun i => if ∃ q ∈ P, (p:ℤ)+j = (q:ℤ)+i then v i else 0)
        (fun i hi => ite_nonneg (hn i hi) le_rfl) jC
      rw [ite_eq_left (show ∃ q ∈ P, (p:ℤ)+j = (q:ℤ)+j from ⟨p,hp',rfl⟩)] at lo
      exact lt_of_lt_of_le (lt_of_le_of_ne (hn j jC)
        (fun e => hj ((ite_eq_left jC).trans e.symm))) lo
    unfold GQ1.extW at pos
    split at pos
    · obtain ⟨x,hx,e⟩ := ‹∃ x ∈ E, (p:ℤ)+j = (x:ℤ)›
      exact ⟨x,hx,e.symm⟩
    exact (lt_irrefl _ pos).elim
  have supp (j : ℤ) (hj : cut C v j ≠ 0) : j ∈ D :=
    closed hp hb j (hfull j hj) (hfull _ (by rwa [← sy j]))
  refine ⟨cut C v,fun j _ => ⟨nn j,sy j⟩,?_⟩
  intro x hx
  let g := fun j : ℤ => if x ∈ GQ.piece P E j then cut C v j else 0
  have heq : w x = ∑ j ∈ C, g j := by
    refine (restrictSum hv x hx).trans (sum_congr rfl ?_)
    intro j hj
    simp only [g,GQ.piece,mem_filter,hx,true_and,cut,ite_eq_left hj]
  change w x = ∑ j ∈ D, g j
  apply heq.trans
  have eq0 (i : ℤ) (h0 : cut C v i = 0) : g i = 0 := by simp [g,h0]
  calc
    _ = ∑ j ∈ C ∪ D, g j := sum_subset subset_union_left (fun j _ hj => eq0 j (ite_eq_right hj))
    _ = _ := (sum_subset subset_union_right (fun j _ hj =>
      eq0 j (by by_contra h';exact hj (supp j h')))).symm

open GQ

-- Only the masks used by the given optimum need the block covering argument of GQ02.
private theorem covered {P E W : Finset ℕ} {D : Finset ℤ} {s : ℤ}
    (hp : P.Nonempty) (hd : Closed P E s D) (hw : W ⊆ E)
    (hr : Decomp P E s D (mask W)) {x : ℕ} (hx : x ∈ W) :
    ∃ j ∈ D, good P E s j ∧ x ∈ block P E s j ∧ block P E s j ⊆ W := by
  obtain ⟨v,hv,hs⟩ := hr
  have bin := binary hp hd hv hs
  let f := fun y i => if y ∈ piece P E i then v i else 0
  have hh : ∑ i ∈ D, f x i = 1 := (hs _ (hw hx)).symm.trans (ite_eq_left hx)
  obtain ⟨j,hj,hj'⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i ∈ D, f x i ≠ 0 by rw [hh];norm_num)
  have hpiece : x ∈ piece P E j := by by_contra h;exact hj' (ite_eq_right h)
  have hval : v j = 1 := (bin j hj).resolve_left (fun h => hj' ((ite_eq_left hpiece).trans h))
  have hk := (hd j hj).1
  have hval' := (hv j hj).2.symm.trans hval
  have nn (y : ℕ) (i : ℤ) (hi : i ∈ D) : 0 ≤ f y i := ite_nonneg (hv _ hi).1 le_rfl
  have sub (i : ℤ) (hi : i ∈ D) (hv' : v i = 1) : piece P E i ⊆ W := by
    intro y hy
    have h : f y i ≤ mask W y := (single_le_sum (nn y) hi).trans_eq (hs _ (piece_sub _ _ _ hy)).symm
    by_contra he
    norm_num [mask,he,f,hy,hv'] at h
  refine ⟨j,hj,?_,mem_union_left _ hpiece,union_subset (sub _ hj hval) (sub _ hk hval')⟩
  by_cases e : j = s-j
  · exact Or.inl e
  refine Or.inr (disjoint_left.mpr ?_)
  intro y hy hy'
  have hs' : ({j,s-j} : Finset ℤ) ⊆ D := insert_subset_iff.mpr ⟨hj,singleton_subset_iff.mpr hk⟩
  have h : (∑ i ∈ ({j,s-j} : Finset ℤ), f y i) ≤ mask W y :=
    (sum_le_sum_of_subset_of_nonneg hs' (fun i hi _ => nn y i hi)).trans_eq
      (hs _ (piece_sub _ _ _ hy)).symm
  rw [show mask W y = 1 from ite_eq_left (sub _ hj hval hy)] at h
  norm_num [f,hy,hy',e,hval,hval'] at h

private theorem seven {P E B J : Finset ℕ} {D : Finset ℤ} {s : ℤ}
    {M : ℕ → ℕ → ℝ} {y : Finset ℕ → ℝ} {w : ℕ → ℝ} {t i : ℝ}
    (hp : P.Nonempty) (hd : Closed P E s D)
    (legal : ∀ j ∈ D, good P E s j → Legal E J M (block P E s j))
    (hw : Valid E J M w) (hr : Decomp P E s D w) (hf : t < ∑ x ∈ E ∩ B, w x)
    (ht : ∀ z, Pack E (fam E J M) z → score B (fam E J M) z ≤ t)
    (hi : ∀ W, Legal E J M W → ((W ∩ B).card:ℝ) ≤ i)
    (hy : Pack E (fam E J M) y) (hy' : score B (fam E J M) y = t) (hit : i < t)
    (hyD : ∀ W ∈ fam E J M, 0 < y W → Decomp P E s D (mask W)) :
    7 ≤ D.card := by
  have bad : ∃ j ∈ D, ¬ good P E s j := by
    by_contra! hg
    have sub : ∀ j ∈ D, block P E s j ∈ fam E J M :=
      fun j hj => mem_fam.mpr ⟨block_ne hp hd hj,legal _ hj (hg _ hj)⟩
    obtain ⟨z,hz,hz'⟩ := packBlocks hd hg sub (fun _ h => (mem_fam.mp h).2.1) B hw hr
    exact hf.not_ge (hz' ▸ ht z hz)
  obtain ⟨u,hu,hbad⟩ := bad
  let F := (fam E J M).filter fun W => 0 < y W
  have ze (W : Finset ℕ) (h : W ∈ fam E J M) (h' : W ∉ F) : y W = 0 :=
    le_antisymm (le_of_not_gt fun e => h' (mem_filter.mpr ⟨h,e⟩)) (hy.1 _ h)
  have pp : Pack E F y := by
    refine ⟨fun W hW => (mem_filter.mp hW).2.le,?_⟩
    intro x hx
    refine le_trans ?_ (hy.2 x hx)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun W hW _ => ite_nonneg (hy.1 _ hW) le_rfl)
  have ps : score B F y = t := by
    apply Eq.trans _ hy'
    exact sum_subset (filter_subset _ _) fun W hW hw' => by rw [ze W hW hw',zero_mul]
  have info (W : Finset ℕ) (hW : W ∈ F) := mem_fam.mp (mem_filter.mp hW).1
  have cov (W : Finset ℕ) (hW : W ∈ F) {x : ℕ} (hx : x ∈ W) :=
    covered hp hd (info W hW).2.1 (hyD W (mem_filter.mp hW).1 (mem_filter.mp hW).2) hx
  have emptyL : Legal E J M ∅ := ⟨empty_subset _,fun _ _ => sum_empty⟩
  have hi0 : 0 ≤ i := by simpa using hi ∅ emptyL
  have avoid (x : ℕ) (hx : x ∈ E) :
      ∃ j ∈ D, good P E s j ∧ x ∉ block P E s j := by
    obtain ⟨W,hW,hxW⟩ := evade pp ps hit hi0 (fun W hW => hi W (info W hW).2) hx
    obtain ⟨a,ha⟩ := (info W hW).1
    obtain ⟨j,hj,gj,_,sub⟩ := cov W hW ha
    exact ⟨j,hj,gj,fun h => hxW (sub h)⟩
  have more (U : Finset ℕ) (hU : Legal E J M U) :
      ∃ j ∈ D, good P E s j ∧ ∃ x ∈ block P E s j, x ∉ U := by
    obtain ⟨W,hW,x,hx,hout⟩ := outside pp ps hit hU.1 (hi U hU)
    obtain ⟨j,hj,gj,hm,_⟩ := cov W hW hx
    exact ⟨j,hj,gj,x,hm,hout⟩
  obtain ⟨a,ha,ga,x,hxa,_⟩ := more ∅ emptyL
  obtain ⟨b,hb,gb,hxb⟩ := avoid _ (block_sub _ _ _ _ hxa)
  have ab : block P E s a ≠ block P E s b := fun h => hxb (h ▸ hxa)
  have third : ∃ c ∈ D, good P E s c ∧ block P E s a ≠ block P E s c ∧
      block P E s b ≠ block P E s c := by
    by_cases h : Disjoint (block P E s a) (block P E s b)
    · have hu' : Legal E J M (block P E s a ∪ block P E s b) := by
        refine ⟨union_subset (block_sub _ _ _ _) (block_sub _ _ _ _),?_⟩
        intro d hJ
        rw [sum_union h, (legal a ha ga).2 d hJ, (legal b hb gb).2 d hJ, zero_add]
      obtain ⟨c,hc,gc,z,hz,hz'⟩ := more _ hu'
      exact ⟨c,hc,gc,fun e => hz' (mem_union_left _ (e.symm ▸ hz)),
        fun e => hz' (mem_union_right _ (e.symm ▸ hz))⟩
    obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp h
    obtain ⟨c,hc,gc,hno⟩ := avoid z (block_sub _ _ _ _ hz)
    exact ⟨c,hc,gc,fun e => hno (e ▸ hz),fun e => hno (e ▸ hz')⟩
  obtain ⟨c,hc,gc,ac,bc⟩ := third
  exact (counting hd ha hb hc hu ga gb gc hbad ab ac bc).1

private theorem castmem {x : ℤ} {S : Finset ℕ} :
    x ∈ (S >>= (fun i => pure (i:ℤ))) ↔ ∃ a ∈ S, (a:ℤ) = x := by
  let _ : DecidableEq ℤ := fun a b => Classical.propDecidable (a = b)
  change x ∈ S.sup (fun w : ℕ => {(w:ℤ)}) ↔ _
  rw [Finset.sup_eq_biUnion, Finset.mem_biUnion]
  simp only [mem_singleton,eq_comm]

private noncomputable def hits (P E B : Finset ℕ) (C : Finset ℤ) : Finset ℤ :=
  (E ∩ B).filter fun x => ∃ j ∈ C, ∃ p ∈ P, (x:ℤ) = (p:ℤ)+j

private theorem hitBound {P E B : Finset ℕ} {w : ℕ → ℝ} {C : Finset ℤ} {v : ℤ → ℝ}
    (hv : ∀ z, GQ1.extW E w z = comb P C v z)
    (hw : ∀ x ∈ E, w x ≤ 1) :
    ∑ x ∈ E ∩ B, w x ≤ ((hits P E B C).card:ℝ) := by
  let T := (E ∩ B).filter fun x => w x ≠ 0
  have sub : T.image (fun x : ℕ => (x:ℤ)) ⊆ hits P E B C := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨h,hn⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨castmem.mpr ⟨x,h,rfl⟩,?_⟩
    by_contra he
    apply hn
    rw [restrictSum hv x (mem_inter.mp h).1]
    exact sum_eq_zero fun j hj => ite_eq_right (fun ha => he ⟨j,hj,ha⟩)
  have hs := card_le_card sub
  rw [card_image_of_injective _ (fun _ _ e => Int.ofNat_inj.mp e)] at hs
  calc
    _ = ∑ x ∈ T, w x := (sum_subset (filter_subset _ _) (fun x hx h =>
      by by_contra hn; exact h (mem_filter.mpr ⟨hx,hn⟩))).symm
    _ ≤ ∑ _x ∈ T, (1:ℝ) := sum_le_sum fun x hx => hw x (mem_inter.mp (mem_filter.mp hx).1).1
    _ = (T.card:ℝ) := by simp
    _ ≤ _ := by exact_mod_cast hs

private theorem many {n : ℕ} {P Q E B : Finset ℕ} {s : ℤ}
    {y : Finset ℕ → ℝ} {w : ℕ → ℝ} {t i : ℝ}
    (hp : P.Nonempty) (hb : P ∪ Q ∪ E ⊆ Icc 0 n) (h : Rel P Q s)
    (hw : Valid E (Icc 1 n) (matrix P Q) w)
    (hr : Decomp P E s (pool n P E s) w) (hf : t < ∑ x ∈ E ∩ B, w x)
    (ht : ∀ z, Pack E (fam E (Icc 1 n) (matrix P Q)) z →
      score B (fam E (Icc 1 n) (matrix P Q)) z ≤ t)
    (hi : ∀ W, Legal E (Icc 1 n) (matrix P Q) W → ((W ∩ B).card:ℝ) ≤ i)
    (hy : Pack E (fam E (Icc 1 n) (matrix P Q)) y)
    (hy' : score B (fam E (Icc 1 n) (matrix P Q)) y = t) (hit : i < t)
    (hyD : ∀ W ∈ fam E (Icc 1 n) (matrix P Q), 0 < y W →
       Decomp P E s (pool n P E s) (mask W)) :
    7 ≤ (pool n P E s).card := by
  have hd : Closed P E s (pool n P E s) := by
    intro j hj
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hj
    exact ⟨closed hp hb _ h2 (by rwa [sub_sub_cancel]),h1⟩
  have shift : Shift P Q s := by
    constructor
    · intro p hp'
      obtain ⟨q,_,e⟩ := (h _).mp ⟨p,hp',rfl⟩
      omega
    intro x
    rw [h]
    exact ⟨fun hx => ⟨x,hx,rfl⟩,by rintro ⟨a,ha,e⟩;rwa [Int.ofNat_inj.mp e]⟩
  exact seven hp hd (fun _ hj hg => legal_block shift hd hj hg) hw hr hf ht hi hy hy' hit hyD

set_option maxHeartbeats 1300000 in
private theorem price {n K : ℕ} {P Q A B E U : Finset ℕ} {s : ℤ} {Z : ℝ}
    (hZ : 0 ≤ Z) (hk : 1 ≤ K) (hp : P.Nonempty) (ha : P ⊆ A)
    (hb : P ∪ Q ⊆ B) (he : E ⊆ U) (hd : Disjoint (P ∪ Q) E)
    (hs : s ≠ 0) (h : Rel P Q s) (h7 : 7 ≤ (pool n P E s).card)
    (sieve : ∀ T : Finset ℕ, T ⊆ A → ∀ R D : Finset ℤ, Disjoint R D →
      R.card = 3 → D.card = 6 →
      (∀ x ∈ T, ∀ a ∈ R, ∃ z ∈ B, (x:ℤ)+a = z) →
      (∀ x ∈ T, ∀ a ∈ D, ∃ z ∈ U, (x:ℤ)+a = z) →
      8 * (T.card:ℝ) * Z ≤ n)
    {w : ℕ → ℝ} (hw : ∀ x ∈ E, w x ≤ 1) (hr : Short P E K w) :
    (∑ x ∈ E ∩ B, w x) * Z ≤ (K:ℝ)^2 * n := by
  obtain ⟨C,hC,v,hv⟩ := hr
  let T := fun j : ℤ => P.filter fun p : ℕ => ∃ z ∈ E ∩ B, (p:ℤ)+j = z
  have hval : ∑ x ∈ E ∩ B, w x ≤ ∑ j ∈ C, ((T j).card:ℝ) := by
    have hh := SiftGQ.gqSupport P E (E ∩ B) C w v hw (restrictSum hv)
    rwa [show E ∩ (E ∩ B) = E ∩ B by ext x; simp only [mem_inter]; tauto] at hh
  have diff {p x : ℕ} (hp' : p ∈ P) (hx : x ∈ E) (j : ℤ) (e : (p:ℤ)+j = x) :
      j ≠ 0 ∧ j ≠ s := by
    constructor
    · intro hj
      have eq : x = p := by omega
      exact disjoint_left.mp hd (mem_union_left _ hp') (eq ▸ hx)
    · intro hj
      have hq : x ∈ Q := by
        obtain ⟨q,hq,eq⟩ := (h x).mp ⟨p,hp',by omega⟩
        rwa [Int.ofNat_inj.mp eq]
      exact disjoint_left.mp hd (mem_union_right _ hq) hx
  have bound (j : ℤ) (_hj : j ∈ C) : ((T j).card:ℝ) * Z ≤ n := by
    rcases (T j).eq_empty_or_nonempty with h0|⟨p,hp'⟩
    · simp [h0]
    obtain ⟨hpp,z,hz,ez⟩ := mem_filter.mp hp'
    obtain ⟨hne,hns⟩ := diff hpp (mem_inter.mp hz).1 j ez
    let F := pool n P E s
    have h6 : 6 ≤ (F.erase j).card := by
      rw [card_erase_eq_ite]
      change 7 ≤ F.card at h7
      split <;> omega
    obtain ⟨D,hsub,hcard⟩ := exists_subset_card_eq h6
    have dd : Disjoint ({j,0,s} : Finset ℤ) D := by
      apply disjoint_left.mpr
      intro i hi hiD
      obtain ⟨hij,hiF⟩ := mem_erase.mp (hsub hiD)
      obtain ⟨a,hpa⟩ := hp
      obtain ⟨b,hb',e⟩ := (mem_filter.mp hiF).2.1 a hpa
      obtain ⟨hi0,his⟩ := diff hpa hb' i e.symm
      simp only [mem_insert,mem_singleton] at hi
      exact hi.elim hij (fun hh => hh.elim hi0 his)
    have main : 8 * ((T j).card:ℝ) * Z ≤ n := by
      refine sieve (T j) ((filter_subset _ _).trans ha) {j,0,s} D dd
        (by simp [card_insert_of_notMem,hne,hns,hs.symm]) hcard ?_ ?_
      · intro x hx a ha'
        obtain ⟨hxp,b,hb',eb⟩ := mem_filter.mp hx
        simp only [mem_insert,mem_singleton] at ha'
        rcases ha' with rfl|rfl|rfl
        · exact ⟨b,(mem_inter.mp hb').2,eb⟩
        · exact ⟨x,hb (mem_union_left _ hxp),add_zero _⟩
        obtain ⟨q,hq,eq⟩ := (h _).mp ⟨x,hxp,rfl⟩
        exact ⟨q,hb (mem_union_right _ hq),eq⟩
      intro x hx a ha'
      obtain ⟨b,hb',eb⟩ := (mem_filter.mp (mem_erase.mp (hsub ha')).2).2.1 x (mem_filter.mp hx).1
      exact ⟨b,he hb',eb.symm⟩
    linarith only [main, Nat.cast_nonneg (α:=ℝ) n]
  have total := sum_le_sum bound
  rw [← sum_mul,sum_const,nsmul_eq_mul] at total
  apply (mul_le_mul_of_nonneg_right hval hZ).trans
  exact total.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (hC.trans (show K ≤ K^2 by rw [sq];exact Nat.le_mul_of_pos_right K hk))) (by positivity))

end ShortOpt
open ShortOpt
set_option maxHeartbeats 2800000 in

theorem Conjectures.TriangleLogSaving.Gq08 : (open scoped Classical in
∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let A := I.filter Nat.Prime
let B := I.filter fun x => (n-x).Prime
let U := I.filter fun x => Real.sqrt L < Real.log (n-x).minFac
∀ P Q : Finset ℕ, P.Nonempty → P ⊆ A → P ∪ Q ⊆ B → Disjoint Q A →
∀ s : ℤ, s ≠ 0 → (∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) →
let E := U \ (A ∪ P ∪ Q)
let M := fun (d x : ℕ) =>
   ((P.filter fun p => Nat.dist p x = d).card:ℝ) -
   ((Q.filter fun q => Nat.dist q x = d).card:ℝ)
let J := Finset.Icc 1 n
let opt := fun (E : Finset ℕ) (f t i : ℝ) =>
  let valid := fun w : ℕ → ℝ =>
    (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
  let legal := fun W : Finset ℕ => W ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ W, M d x = 0
  let family := E.powerset.filter fun W => W.Nonempty ∧ legal W
  let pack := fun t : Finset ℕ → ℝ =>
    (∀ W ∈ family, 0 ≤ t W) ∧
    (∀ x ∈ E, (∑ W ∈ family, if x ∈ W then t W else 0) ≤ 1)
  let value := fun t : Finset ℕ → ℝ => ∑ W ∈ family, t W * ((W ∩ B).card:ℝ)
  let val := fun w : ℕ → ℝ => ∑ x ∈ E ∩ B, w x
  (∃ w, valid w ∧ val w = f) ∧ (∀ w, valid w → val w ≤ f) ∧
  (∃ z, pack z ∧ value z = t) ∧ (∀ z, pack z → value z ≤ t) ∧
  (∃ W, legal W ∧ ((W ∩ B).card:ℝ) = i) ∧ (∀ W, legal W → ((W ∩ B).card:ℝ) ≤ i)
let valid := fun w : ℕ → ℝ =>
  (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
let legal := fun W : Finset ℕ => W ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ W, M d x = 0
let family := E.powerset.filter fun W => W.Nonempty ∧ legal W
let pack := fun t : Finset ℕ → ℝ =>
  (∀ W ∈ family, 0 ≤ t W) ∧
  (∀ x ∈ E, (∑ W ∈ family, if x ∈ W then t W else 0) ≤ 1)
let value := fun t : Finset ℕ → ℝ => ∑ W ∈ family, t W * ((W ∩ B).card:ℝ)
∀ K : ℕ, 0 < K →
 let short := fun w : ℕ → ℝ => ∃ C : Finset ℤ, C.card ≤ K ∧ ∃ v : ℤ → ℝ,
    ∀ z : ℤ, (if ∃ x ∈ E, z = (x:ℤ) then w z.toNat else 0) =
     ∑ j ∈ C, if ∃ p ∈ P, z = (p:ℤ)+j then v j else 0
 ∀ f t i : ℝ, opt E f t i → i < t → t < f →
 (∃ w, valid w ∧ (∑ x ∈ E ∩ B, w x) = f ∧ short w) →
 (∃ y, pack y ∧ value y = t ∧ ∀ W ∈ family, 0 < y W →
   short (fun x => if x ∈ W then 1 else 0)) →
 f*L^((7:ℝ)-ε) ≤ (K:ℝ)^2*n) := by
  classical
  intro ε hε
  obtain ⟨N,hN⟩ := Conjectures.TriangleLogSaving.Gq07 ε hε
  obtain ⟨M₀,hM₀⟩ := SiftGQ.connect SiftGQ.scales ε hε
  refine ⟨max N M₀,?_⟩
  intro n hn hn' he L I A B U P Q hp ha hb _hd s hs h E M J opt valid legal family pack value
    K hk short f t i ho hit htf hw hy
  obtain ⟨w,hw,hwf,hws⟩ := hw
  obtain ⟨y,hy,hyt,hys⟩ := hy
  have hsub : P ∪ Q ∪ E ⊆ Icc 0 n := by
    intro x hx
    have hI : x ∈ I := by
      rcases mem_union.mp hx with h'|h'
      · exact (mem_filter.mp (hb h')).1
      exact (mem_filter.mp (mem_sdiff.mp h').1).1
    exact mem_Icc.mpr ⟨Nat.zero_le _,(mem_Icc.mp (mem_filter.mp hI).1).2⟩
  have dis : Disjoint (P ∪ Q) E := by
    refine disjoint_left.mpr ?_
    intro x hx hx'
    apply (mem_sdiff.mp hx').2
    exact (mem_union.mp hx).elim (fun a => mem_union_left _ (mem_union_right _ a))
      (fun b => mem_union_right _ b)
  let Z := L^((7:ℝ)-ε)
  have hZ : 0 ≤ Z := Real.rpow_nonneg (Real.log_natCast_nonneg n) _
  change f * Z ≤ _
  by_contra! high
  have dec (u : ℕ → ℝ) (hu : GQ.Valid E J M u) (hu' : Short P E K u) :
      GQ.Decomp P E s (pool n P E s) u := by
    obtain ⟨C,hC,v,hv⟩ := hu'
    apply decompose hp hsub hs h hu hv
    by_contra! bad
    obtain ⟨D,hD,v',hv'⟩ := (show Short P E K w from hws)
    have pos : ∀ z, 0 ≤ comb P C v z := by
      intro z
      rw [← hv,GQ1.extW]
      split
      · rename_i h'
        obtain ⟨x,hx,rfl⟩ := h'
        simpa using (hu.1 x hx).1
      exact le_rfl
    have small : ((hits P E B D).card:ℝ) * Z ≤ (C.card:ℝ)*D.card*n :=
      hN n (by omega) hn' he P Q hp ha hb _hd s hs h C D v pos bad
    have low : f ≤ ((hits P E B D).card:ℝ) := by
      rw [← hwf]
      exact hitBound hv' (fun x hx => (hw.1 x hx).2)
    apply high.not_ge
    refine ((mul_le_mul_of_nonneg_right low hZ).trans small).trans ?_
    rw [sq]
    gcongr
  have eqF : GQ.fam E J M = family := by
    ext W
    exact ⟨fun h' => mem_filter.mpr (mem_filter.mp h'),fun h' => mem_filter.mpr (mem_filter.mp h')⟩
  have ht : ∀ z, GQ.Pack E (GQ.fam E J M) z → GQ.score B (GQ.fam E J M) z ≤ t := by
    rw [eqF]
    exact ho.2.2.2.1
  have hy' : GQ.Pack E (GQ.fam E J M) y := by rw [eqF];exact hy
  have hyt' : GQ.score B (GQ.fam E J M) y = t := by rw [eqF];exact hyt
  have hyD : ∀ W ∈ GQ.fam E J M, 0 < y W → GQ.Decomp P E s (pool n P E s) (GQ.mask W) := by
    intro W hW hpos
    apply dec _ (GQ.valid_mask (GQ.mem_fam.mp hW).2)
    exact hys W (eqF ▸ hW) hpos
  have h7 : 7 ≤ (pool n P E s).card :=
    many hp hsub h hw (dec w hw hws) (by rw [hwf];exact htf) ht ho.2.2.2.2.2 hy' hyt' hit hyD
  apply high.not_ge
  rw [← hwf]
  exact price hZ hk hp ha hb (fun _ hx => (mem_sdiff.mp hx).1) dis hs h h7
    (fun T hT R D hd' hR hD => hM₀ n (by omega) hn' T hT R D hd' (Or.inr ⟨hR,hD⟩))
    (fun x hx => (hw.1 x hx).2) hws
