import Mathlib
import Conjectures.TriangleLogSaving.Gr02
import Conjectures.TriangleLogSaving.Gc07
import Conjectures.TriangleLogSaving.Gq01
import Conjectures.TriangleLogSaving.Gq02

/-
Adapted from the verified community proof of GQ08 by @yukimiracle (Apache-2.0).
Source: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f7cb2a91dec4d76bbd565d911c4ab1561457f2db/lean/Conjectures/TriangleLogSaving/Gq08.lean
Changes for GR04: use GQ01 and GQ02 directly, expose the decomposition and
counting interface, and omit the short-support and sieve estimates. In seven
and many, the given packing only needs to beat the integral bound. Restricting
it to its positive entries preserves its own score, even if it is suboptimal.
-/

open Finset
open scoped Classical
namespace GR04Pack

noncomputable def comb (P : Finset ℕ) (C : Finset ℤ) (v : ℤ → ℝ) (z : ℤ) : ℝ :=
  ∑ j ∈ C, if ∃ p ∈ P, z = (p:ℤ)+j then v j else 0

noncomputable def cut (C : Finset ℤ) (v : ℤ → ℝ) (z : ℤ) : ℝ :=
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

noncomputable def matrix (P Q : Finset ℕ) (d x : ℕ) : ℝ :=
  ((P.filter fun p => Nat.dist p x = d).card:ℝ) -
    ((Q.filter fun q => Nat.dist q x = d).card:ℝ)

def Rel (P Q : Finset ℕ) (s : ℤ) :=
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

def full (P E : Finset ℕ) (j : ℤ) :=
  ∀ p ∈ P, ∃ x ∈ E, (x:ℤ) = (p:ℤ)+j

noncomputable def pool (n : ℕ) (P E : Finset ℕ) (s : ℤ) :=
  (Icc (-(n:ℤ)) (n:ℤ)).filter fun j => full P E j ∧ full P E (s-j)

private theorem closed {n : ℕ} {P Q E : Finset ℕ} {s : ℤ}
    (hp : P.Nonempty) (hb : P ∪ Q ∪ E ⊆ Icc 0 n) (j : ℤ)
    (h : full P E j) (h' : full P E (s-j)) : j ∈ pool n P E s := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨x,hx,ex⟩ := h p hp
  have h1 := (mem_Icc.mp (hb (mem_union_left _ (mem_union_left _ hp)))).2
  have h2 := (mem_Icc.mp (hb (mem_union_right _ hx))).2
  exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),h,h'⟩

private theorem restrictSum {P E : Finset ℕ} {w : ℕ → ℝ} {C : Finset ℤ} {v : ℤ → ℝ}
    (hv : ∀ z, GQ1.extW E w z = comb P C v z)
    (x : ℕ) (hx : x ∈ E) :
    w x = ∑ j ∈ C, if ∃ p ∈ P, (x:ℤ) = (p:ℤ)+j then v j else 0 := by
  have h := hv x
  rw [GQ1.extW,ite_eq_left (show ∃ a ∈ E, (x:ℤ) = (a:ℤ) from ⟨x,hx,rfl⟩),
    Int.toNat_natCast] at h
  exact h

set_option maxHeartbeats 1100000 in
theorem decompose {n : ℕ} {P Q E : Finset ℕ} {s : ℤ}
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

-- Only masks with positive packing weight need the covering argument of GQ02.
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

theorem seven {P E B J : Finset ℕ} {D : Finset ℤ} {s : ℤ}
    {M : ℕ → ℕ → ℝ} {y : Finset ℕ → ℝ} {w : ℕ → ℝ} {t i : ℝ}
    (hp : P.Nonempty) (hd : Closed P E s D)
    (legal : ∀ j ∈ D, good P E s j → Legal E J M (block P E s j))
    (hw : Valid E J M w) (hr : Decomp P E s D w) (hf : t < ∑ x ∈ E ∩ B, w x)
    (ht : ∀ z, Pack E (fam E J M) z → score B (fam E J M) z ≤ t)
    (hi : ∀ W, Legal E J M W → ((W ∩ B).card:ℝ) ≤ i)
    (hy : Pack E (fam E J M) y) (hit : i < score B (fam E J M) y)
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
  have ps : score B F y = score B (fam E J M) y := by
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

theorem many {n : ℕ} {P Q E B : Finset ℕ} {s : ℤ}
    {y : Finset ℕ → ℝ} {w : ℕ → ℝ} {t i : ℝ}
    (hp : P.Nonempty) (hb : P ∪ Q ∪ E ⊆ Icc 0 n) (h : Rel P Q s)
    (hw : Valid E (Icc 1 n) (matrix P Q) w)
    (hr : Decomp P E s (pool n P E s) w) (hf : t < ∑ x ∈ E ∩ B, w x)
    (ht : ∀ z, Pack E (fam E (Icc 1 n) (matrix P Q)) z →
      score B (fam E (Icc 1 n) (matrix P Q)) z ≤ t)
    (hi : ∀ W, Legal E (Icc 1 n) (matrix P Q) W → ((W ∩ B).card:ℝ) ≤ i)
    (hy : Pack E (fam E (Icc 1 n) (matrix P Q)) y)
    (hit : i < score B (fam E (Icc 1 n) (matrix P Q)) y)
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
  exact seven hp hd (fun _ hj hg => legal_block shift hd hj hg) hw hr hf ht hi hy hit hyD

end GR04Pack

open Finset
namespace GR04
open scoped Classical
noncomputable section

def covers (P : Finset ℕ) (z j : ℤ) : Prop := ∃ p ∈ P, z = (p:ℤ) + j
def full (P E : Finset ℕ) (j : ℤ) : Prop := ∀ p ∈ P, ∃ x ∈ E, (p:ℤ)+j = x
def plus (P E : Finset ℕ) (w : ℕ → ℝ) : Prop :=
  ∃ D : Finset ℤ, D.Nonempty ∧ D.card ≤ 7 ∧ (∀ j ∈ D, full P E j) ∧
    ∃ v : ℤ → ℝ, (∀ j ∈ D, 0 ≤ v j) ∧ ∀ z : ℤ,
      (if ∃ x ∈ E, z = (x:ℤ) then w z.toNat else 0) =
        ∑ j ∈ D, if ∃ p ∈ P, z = (p:ℤ)+j then v j else 0
def twin (P E : Finset ℕ) (w : ℕ → ℝ) : Prop :=
  ∃ j k : ℤ, j ≠ k ∧ (∀ x ∈ E, 0 < w x → covers P x j ∧ covers P x k) ∧
    P.card ≤ 2 * (E.filter fun x => 0 < w x).card

def loc (P E : Finset ℕ) (w : ℕ → ℝ) : Prop :=
  let Pz := P.image (fun x : ℕ => (x:ℤ))
  let Ez := E.image (fun x : ℕ => (x:ℤ))
  let cv := fun (C : Finset ℤ) (f g : ℤ → ℝ) (z : ℤ) => ∑ j ∈ C, f j * g (z-j)
  let ind := fun (A : Finset ℤ) (z : ℤ) => if z ∈ A then (1:ℝ) else 0
  let ext := fun (w : ℕ → ℝ) (z : ℤ) => if z ∈ Ez then w z.toNat else 0
  ∃ X Y : Finset ℤ, X ⊆ Pz ∧ X.Nonempty ∧ Y ⊆ Ez ∧
    6*X.card + Y.card ≤ 13 ∧ ∃ v : ℤ → ℝ, (∀ j ∈ Y, 0 < v j) ∧
    ∀ z : ℤ, cv Y v (ind Pz) z = cv X (ind X) (ext w) z

def sift (n : ℕ) (P E B : Finset ℕ) (Z : ℝ) (m u v : ℕ) : Prop :=
  ∀ X Y J : Finset ℤ, X.card = m → Y.card = u → J.card = v → J ⊆ Y →
    let hit := fun x : ℕ =>
      (∀ a ∈ X, ∃ p ∈ P, (x:ℤ)+a = (p:ℤ)) ∧
      (∀ a ∈ Y, ∃ p ∈ E, (x:ℤ)+a = (p:ℤ)) ∧
      (∀ a ∈ J, ∃ p ∈ B, (x:ℤ)+a = (p:ℤ))
    let S := @Finset.filter ℕ hit (fun _ => Classical.propDecidable _) (Finset.Icc 0 n)
    (S.card:ℝ)*Z ≤ n

/-- At cost 13 the local certificate gives at most seven nonnegative
translates, or every positive point lies in two distinct translates and
these two reverse translates of the positive support cover P. -/
lemma localStructure {P E : Finset ℕ} {w : ℕ → ℝ} (_hp : P.Nonempty)
    (hn : ∀ x ∈ E, 0 ≤ w x) (hpos : ∃ x ∈ E, 0 < w x) (h : loc P E w) :
    plus P E w ∨ twin P E w := by
  let Pz := P.image (fun x : ℕ => (x:ℤ))
  let Ez := E.image (fun x : ℕ => (x:ℤ))
  let ind := fun (A : Finset ℤ) (z : ℤ) => if z ∈ A then (1:ℝ) else 0
  let g := fun z : ℤ => if z ∈ Ez then w z.toNat else 0
  have gmem {x : ℕ} (hx : x ∈ E) : g x = w x := by
    have : (x : ℤ) ∈ Ez := mem_image_of_mem _ hx
    simp [g, this]
  have glive {z : ℤ} (hz : 0 < g z) : ∃ x ∈ E, 0 < w x ∧ (x:ℤ) = z := by
    have hm : z ∈ Ez := by
      by_contra hm
      simp [g, hm] at hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hm
    exact ⟨x, hx, (gmem hx) ▸ hz, rfl⟩
  have hnn (z : ℤ) : 0 ≤ g z := by
    by_cases h : z ∈ Ez
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
      rw [gmem hx]
      exact hn x hx
    · simp [g, h]
  obtain ⟨X, Y, _, hXn, _, hsize, v, hv, he⟩ := h
  change ∀ z : ℤ, (∑ y ∈ Y, v y * ind Pz (z-y)) =
    ∑ a ∈ X, ind X a * g (z-a) at he
  have hXpos := card_pos.mpr hXn
  have hYpos : 0 < Y.card := by
    obtain ⟨p, hp⟩ := hXn
    obtain ⟨x, hx, hw⟩ := hpos
    have hright : 0 < ∑ a ∈ X, ind X a * g (x+p-a) := by
      refine sum_pos' (fun j hj => ?_) ⟨p, hp, ?_⟩
      · simpa [ind, hj] using hnn (x+p-j)
      · simpa [ind, hp, gmem hx] using hw
    rw [← he] at hright
    by_contra! hy
    rw [card_eq_zero.mp (by omega : Y.card = 0)] at hright
    simp at hright
  rcases (show X.card = 1 ∨ X.card = 2 by omega) with hX | hX
  · left
    obtain ⟨a, rfl⟩ := card_eq_one.mp hX
    have eq (z : ℤ) : g z = ∑ y ∈ Y, v y * ind Pz (z+a-y) := by
      rw [he, sum_singleton, add_sub_cancel_right]
      simp [ind]
    refine ⟨Y.image (fun y => y-a), (card_pos.mp hYpos).image _,
      card_image_le.trans (by omega : Y.card ≤ 7), ?_, (fun t => v (t+a)), ?_, ?_⟩
    · intro t ht p hp
      obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
      obtain ⟨x,hx,_,heq⟩ := glive (z := p+(y-a)) (by
        rw [eq]
        have hP : (p : ℤ) ∈ Pz := mem_image_of_mem _ hp
        refine sum_pos' (fun j hj => mul_nonneg (hv j hj).le ?_) ⟨y,hy,?_⟩
        · unfold ind
          split <;> norm_num
        · rw [show (p:ℤ) + (y-a)+a-y = p by omega]
          simpa [ind,hP] using hv y hy)
      exact ⟨x,hx,heq.symm⟩
    · intro t ht
      obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
      simpa using (hv y hy).le
    · intro z
      have gform : (if ∃ x ∈ E, z = (x:ℤ) then w z.toNat else 0) = g z := by
        simp [g, Ez, eq_comm]
      rw [gform, eq, sum_image (show Set.InjOn (fun y : ℤ => y-a) (Y : Set ℤ) from
        fun y _ t _ h => by dsimp at h; omega)]
      refine sum_congr rfl fun y hy => ?_
      have hiff : (∃ p ∈ P, z = (p:ℤ)+(y-a)) ↔ z+a-y ∈ Pz := by
        simp only [Pz, mem_image]
        exact exists_congr fun p => and_congr_right fun _ => by omega
      simp only [sub_add_cancel, hiff, ind]
      split <;> simp
  · right
    obtain ⟨c, rfl⟩ := card_eq_one.mp (show Y.card = 1 by omega)
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hX
    have hvc := hv c (mem_singleton_self _)
    have hsum (z : ℤ) : v c * ind Pz z = g (z + (c-a)) + g (z + (c-b)) := by
      have h := he (z+c)
      rw [sum_singleton, sum_pair hab, add_sub_cancel_right,
        show ind {a,b} a = 1 by simp [ind], show ind {a,b} b = 1 by simp [ind],
        one_mul, one_mul, add_sub_assoc, add_sub_assoc] at h
      exact h
    have hhit (z : ℤ) (hz : 0 < g (z + (c-a)) ∨ 0 < g (z + (c-b))) : z ∈ Pz := by
      by_contra hnz
      have h := hsum z
      simp [ind, hnz] at h
      rcases hz with h1|h1 <;> linarith [hnn (z+(c-a)), hnn (z+(c-b))]
    refine ⟨c-a,c-b,by omega,?_,?_⟩
    · intro x hx hx'
      have hgx : 0 < g x := (gmem hx).symm ▸ hx'
      constructor
      · obtain ⟨p,hp,hpe⟩ := mem_image.mp
          (hhit (x-(c-a)) (.inl (by rwa [sub_add_cancel])))
        exact ⟨p,hp,by omega⟩
      · obtain ⟨p,hp,hpe⟩ := mem_image.mp
          (hhit (x-(c-b)) (.inr (by rwa [sub_add_cancel])))
        exact ⟨p,hp,by omega⟩
    · let T := E.filter fun x => 0 < w x
      let R := fun d : ℤ => T.image fun x : ℕ => (x:ℤ)-d
      have hsub : Pz ⊆ R (c-a) ∪ R (c-b) := by
        intro z hz
        have h := hsum z
        rw [show ind Pz z = 1 by simp [ind, hz], mul_one] at h
        have hR (d : ℤ) (hd : 0 < g (z+d)) : z ∈ R d := by
          obtain ⟨x,hx,hw,hxe⟩ := glive hd
          exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx,hw⟩, by omega⟩
        by_cases hza : 0 < g (z + (c-a))
        · exact mem_union.mpr (.inl (hR _ hza))
        · exact mem_union.mpr (.inr (hR _ (by linarith)))
      have hcast : Pz.card = P.card :=
        card_image_of_injOn (fun _ _ _ _ h => Int.ofNat_inj.mp h)
      calc
        P.card = Pz.card := hcast.symm
        _ ≤ _ := card_le_card hsub
        _ ≤ _ := card_union_le _ _
        _ ≤ T.card + T.card := Nat.add_le_add card_image_le card_image_le
        _ = _ := (two_mul _).symm

/-- Charge each positive contribution to one of at most seven sets. -/
private lemma chargeShiftCover {S : Finset ℕ} {w : ℕ → ℝ} {D : Finset ℤ}
    {n : ℕ} {Z : ℝ} (hZ : 0 ≤ Z) (hD : D.card ≤ 7)
    (hw : ∀ x ∈ S, w x ≤ 1) (R : ℤ → Finset ℕ)
    (hcov : ∀ x ∈ S, 0 < w x → ∃ j ∈ D, x ∈ R j)
    (hR : ∀ j ∈ D, ((R j).card : ℝ) * Z ≤ n) :
    (∑ x ∈ S, w x) * Z ≤ 7 * (n : ℝ) := by
  have he : (∑ x ∈ S, w x) ≤ ∑ j ∈ D, ((R j).card : ℝ) := by
    calc
      _ ≤ ∑ x ∈ S, ∑ j ∈ D, if x ∈ R j then (1 : ℝ) else 0 := by
        refine sum_le_sum fun x hx => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        by_cases hp : 0 < w x
        · obtain ⟨j,hj,hxj⟩ := hcov x hx hp
          exact (hw x hx).trans (by
            exact_mod_cast (Nat.succ_le_of_lt (card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,hxj⟩⟩ :
              0 < (D.filter fun k => x ∈ R k).card)))
        · exact (le_of_not_gt hp).trans (by positivity)
      _ ≤ _ := by
        rw [sum_comm]
        refine sum_le_sum fun j _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast card_le_card (show S.filter (fun x => x ∈ R j) ⊆ R j from
          fun x hx => (mem_filter.mp hx).2)
  calc
    _ ≤ (∑ j ∈ D, ((R j).card : ℝ)) * Z := mul_le_mul_of_nonneg_right he hZ
    _ = ∑ j ∈ D, ((R j).card : ℝ) * Z := sum_mul ..
    _ ≤ ∑ _ ∈ D, (n : ℝ) := sum_le_sum hR
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD) (by positivity)

/-- Apply the uniform sieve to any subset of its admissible base points. -/
private lemma siftSubsetBound {P E B S : Finset ℕ} {n m u v : ℕ} {Z : ℝ}
    (hz : 0 < Z) (hs : sift n P E B Z m u v)
    (hS : S ⊆ Icc 0 n)
    (X Y J : Finset ℤ) (hX : X.card = m) (hY : Y.card = u)
    (hJ : J.card = v) (hJY : J ⊆ Y)
    (h : ∀ x ∈ S, (∀ a ∈ X, ∃ p ∈ P, (x:ℤ)+a = (p:ℤ)) ∧
      (∀ a ∈ Y, ∃ p ∈ E, (x:ℤ)+a = (p:ℤ)) ∧
      (∀ a ∈ J, ∃ p ∈ B, (x:ℤ)+a = (p:ℤ))) :
    (S.card : ℝ) * Z ≤ n := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hz.le) (hs X Y J hX hY hJ hJY)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  exact (@Finset.mem_filter ℕ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨hS hx,h x hx⟩

/-- Two coincident translates give two distinct offsets back into P. -/
private lemma twoShiftOrigins {P : Finset ℕ} {x : ℕ} {j k : ℤ}
    (h : covers P x j ∧ covers P x k) :
    ∀ a ∈ ({-j,-k} : Finset ℤ), ∃ p ∈ P, (x:ℤ)+a = (p:ℤ) := by
  obtain ⟨⟨p,hp,ep⟩,q,hq,eq⟩ := h
  intro a ha
  rcases mem_insert.mp ha with rfl | ha
  · exact ⟨p,hp,by omega⟩
  · rw [mem_singleton.mp ha]
    exact ⟨q,hq,by omega⟩

private lemma positiveHasShift {P E : Finset ℕ} {w : ℕ → ℝ} {D : Finset ℤ}
    {v : ℤ → ℝ} {x : ℕ} (hx : x ∈ E) (hw : 0 < w x)
    (hex : ∀ z : ℤ, (if ∃ y ∈ E, z = (y:ℤ) then w z.toNat else 0) =
      ∑ j ∈ D, if ∃ p ∈ P, z = (p:ℤ)+j then v j else 0) :
    ∃ j ∈ D, covers P x j := by
  have h := hex x
  rw [ite_eq_left (show ∃ y ∈ E, (x:ℤ) = (y:ℤ) from ⟨x,hx,rfl⟩), Int.toNat_natCast] at h
  by_contra! he
  unfold covers at he
  rw [sum_eq_zero (s := D) (f := fun j => if ∃ p ∈ P, (x:ℤ) = (p:ℤ)+j then v j else 0)
    fun j hj => ite_eq_right (he j hj)] at h
  exact hw.ne' h

lemma restrictStructure {P E B : Finset ℕ} {w : ℕ → ℝ} {n : ℕ} {Z : ℝ}
    (he : E ⊆ Icc 0 n) (hz : 0 < Z)
    (h1 : sift n P E B Z 2 1 1) (h2 : sift n P E B Z 2 2 0)
    (h3 : sift n P E B Z 1 7 1)
    (hp : 8*(n:ℝ) < (P.card:ℝ)*Z)
    (hw : 8*(n:ℝ) < (∑ x ∈ E ∩ B, w x)*Z)
    (hv : ∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1)
    (hs : plus P E w ∨ twin P E w) :
    plus P E w ∧ (∀ D : Finset ℤ, (∀ j ∈ D, full P E j) → D.card ≤ 6) ∧
      (∀ u : ℕ → ℝ, ¬twin P E u) := by
  have hEB : E ∩ B ⊆ Icc 0 n := inter_subset_left.trans he
  have hval : ∀ x ∈ E ∩ B, w x ≤ 1 := fun x hx => (hv x (mem_inter.mp hx).1).2
  have upperBlock : ∀ D : Finset ℤ, D.card ≤ 7 → ∀ R : ℤ → Finset ℕ,
      (∀ x ∈ E ∩ B, 0 < w x → ∃ j ∈ D, x ∈ R j) →
      (∀ j ∈ D, ((R j).card : ℝ) * Z ≤ n) → False := by
    intro D hD R hc hR
    have h := chargeShiftCover hz.le hD hval R hc hR
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hplus : plus P E w := by
    rcases hs with h | ⟨j,k,hne,hcov,_⟩
    · exact h
    · exfalso
      let S := (E ∩ B).filter fun x => 0 < w x
      refine upperBlock {0} (by simp) (fun _ => S) ?_ ?_
      · exact fun x hx hp' => ⟨0,mem_singleton_self _,mem_filter.mpr ⟨hx,hp'⟩⟩
      · intro _ _
        refine siftSubsetBound hz h1 (S := S) ((filter_subset _ _).trans hEB)
          {-j,-k} {0} {0} (by simp [hne]) rfl rfl (Subset.rfl) ?_
        intro x hx
        obtain ⟨hx,hpos⟩ := mem_filter.mp hx
        obtain ⟨hxE,hxB⟩ := mem_inter.mp hx
        refine ⟨twoShiftOrigins (hcov x hxE hpos), ?_, ?_⟩
        · exact fun a ha => ⟨x,hxE,by rw [mem_singleton.mp ha,add_zero]⟩
        · exact fun a ha => ⟨x,hxB,by rw [mem_singleton.mp ha,add_zero]⟩
  refine ⟨hplus, ?_⟩
  obtain ⟨D,hD,hD7,hfull,v,_,hex⟩ := hplus
  constructor
  · intro F hF
    by_contra! h7
    refine upperBlock D hD7 (fun j => (E ∩ B).filter fun x => covers P x j) ?_ ?_
    · intro x hx hpos
      obtain ⟨j,hj,hxj⟩ := positiveHasShift (mem_inter.mp hx).1 hpos hex
      exact ⟨j,hj,mem_filter.mpr ⟨hx,hxj⟩⟩
    · intro j hj
      have h6 : 6 ≤ (F.erase j).card := by
        by_cases hjF : j ∈ F
        · rw [card_erase_of_mem hjF]
          omega
        · rw [erase_eq_of_notMem hjF]
          omega
      obtain ⟨G,hGF,hG⟩ := exists_subset_card_eq h6
      have hjG : j ∉ G := fun h => notMem_erase _ _ (hGF h)
      let Y := (insert j G).image fun i => i-j
      have hY : Y.card = 7 := by
        unfold Y
        rw [card_image_of_injective _ (show Function.Injective (fun i : ℤ => i-j)
              from fun a b h => sub_left_inj.mp h), card_insert_of_notMem hjG, hG]
      have hJ : ({0} : Finset ℤ) ⊆ Y := by
        exact singleton_subset_iff.mpr (mem_image.mpr ⟨j,mem_insert_self _ _,sub_self _⟩)
      refine siftSubsetBound hz h3 ((filter_subset _ _).trans hEB)
        {-j} Y {0} rfl hY rfl hJ ?_
      intro x hx
      obtain ⟨hx,p,hpP,ep⟩ := mem_filter.mp hx
      refine ⟨?_,?_,?_⟩
      · intro a ha
        rw [mem_singleton.mp ha]
        exact ⟨p,hpP,by omega⟩
      · intro a ha
        obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
        have hi' : full P E i := by
          rcases mem_insert.mp hi with rfl | h
          · exact hfull _ hj
          · exact hF _ (mem_erase.mp (hGF h)).2
        obtain ⟨q,hq,eq⟩ := hi' p hpP
        exact ⟨q,hq,by omega⟩
      · exact fun a ha => ⟨x,(mem_inter.mp hx).2,by rw [mem_singleton.mp ha,add_zero]⟩
  · rintro u ⟨j,k,hne,hcov,hmass⟩
    obtain ⟨d,hd⟩ := hD
    let S := E.filter fun x => 0 < u x
    have hsmall : (S.card : ℝ) * Z ≤ n := by
      refine siftSubsetBound hz h2 ((filter_subset _ _).trans he)
        {-j,-k} {d-j,d-k} ∅ (by simp [hne]) (by simp [hne]) rfl (empty_subset _) ?_
      intro x hx
      obtain ⟨hx,hpos⟩ := mem_filter.mp hx
      have ht := hcov x hx hpos
      refine ⟨twoShiftOrigins ht, ?_, by simp⟩
      intro a ha
      obtain ⟨⟨p,hpP,ep⟩,q,hqP,eq⟩ := ht
      rcases mem_insert.mp ha with rfl | ha
      · obtain ⟨y,hy,ey⟩ := hfull d hd p hpP
        exact ⟨y,hy,by omega⟩
      · obtain ⟨y,hy,ey⟩ := hfull d hd q hqP
        rw [mem_singleton.mp ha]
        exact ⟨y,hy,by omega⟩
    have hm : (P.card : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast hmass
    linarith [mul_le_mul_of_nonneg_right hm hz.le, Nat.cast_nonneg (α := ℝ) n]

/-- Keep only the short lists. Their weights still form a packing. If its
score beats the integral bound, seven complete shifts would be necessary. -/
lemma packBound {n : ℕ} {P Q E B : Finset ℕ} {s : ℤ}
    {y : Finset ℕ → ℝ} {w : ℕ → ℝ} {t i : ℝ}
    (small : (ℕ → ℝ) → Prop)
    (hp : P.Nonempty) (hb : P ∪ Q ∪ E ⊆ Icc 0 n) (hs : s ≠ 0)
    (h : GR04Pack.Rel P Q s)
    (hw : GQ.Valid E (Icc 1 n) (GR04Pack.matrix P Q) w)
    (hr : plus P E w) (hf : t < ∑ x ∈ E ∩ B, w x)
    (ht : ∀ z, GQ.Pack E (GQ.fam E (Icc 1 n) (GR04Pack.matrix P Q)) z →
      GQ.score B (GQ.fam E (Icc 1 n) (GR04Pack.matrix P Q)) z ≤ t)
    (hi : ∀ W, GQ.Legal E (Icc 1 n) (GR04Pack.matrix P Q) W → ((W ∩ B).card:ℝ) ≤ i)
    (hy : GQ.Pack E (GQ.fam E (Icc 1 n) (GR04Pack.matrix P Q)) y)
    (hd : ∀ D : Finset ℤ, (∀ j ∈ D, full P E j) → D.card ≤ 6)
    (hshort : ∀ u, (∀ x ∈ E, 0 ≤ u x) → (∃ x ∈ E, 0 < u x) → small u → plus P E u) :
    (∑ W ∈ GQ.fam E (Icc 1 n) (GR04Pack.matrix P Q),
      if small (GQ.mask W) then y W * ((W ∩ B).card:ℝ) else 0) ≤ i := by
  let F := GQ.fam E (Icc 1 n) (GR04Pack.matrix P Q)
  let a := fun W => if small (GQ.mask W) then y W else 0
  have ha : GQ.Pack E F a := by
    refine ⟨fun W hW => ite_nonneg (hy.1 W hW) le_rfl, ?_⟩
    intro x hx
    refine le_trans (sum_le_sum fun W hW => ?_) (hy.2 x hx)
    by_cases h₁ : x ∈ W <;> by_cases h₂ : small (GQ.mask W) <;>
      simp [a,h₁,h₂,hy.1 W hW]
  have dec (u : ℕ → ℝ) (hu : GQ.Valid E (Icc 1 n) (GR04Pack.matrix P Q) u)
      (hu' : plus P E u) : GQ.Decomp P E s (GR04Pack.pool n P E s) u := by
    obtain ⟨C,_,_,_,v,hv,he⟩ := hu'
    exact GR04Pack.decompose (C := C) (v := v) hp hb hs h hu he hv
  by_contra! high
  have hi' : i < GQ.score B F a := by
    simpa only [GQ.score,F,a,ite_mul,zero_mul] using high
  have hD : 7 ≤ (GR04Pack.pool n P E s).card := by
    apply GR04Pack.many hp hb h hw (dec w hw hr) hf ht hi ha hi'
    intro W hW hpos
    have hsW : small (GQ.mask W) := by
      by_contra hn
      simp [a,hn] at hpos
    obtain ⟨hne,hleg⟩ := GQ.mem_fam.mp hW
    have hvalid := GQ.valid_mask hleg
    apply dec _ hvalid
    apply hshort _ (fun x hx => (hvalid.1 x hx).1) _ hsW
    obtain ⟨x,hx⟩ := hne
    exact ⟨x,hleg.1 hx,by simp [GQ.mask,hx]⟩
  have h6 := hd (GR04Pack.pool n P E s) (by
    intro j hj p hP
    obtain ⟨x,hx,he⟩ := (mem_filter.mp hj).2.1 p hP
    exact ⟨x,hx,he.symm⟩)
  omega

lemma scale {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < Real.log n ∧
      ∀ x : ℝ, (n:ℝ) < x * Real.log n ^ ((7:ℝ)-ε) →
        8*(n:ℝ) < x * Real.log n ^ ((7:ℝ)-ε/2) := by
  have ht := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hg := (tendsto_rpow_atTop (half_pos hε)).comp ht
  obtain ⟨a,ha⟩ := Filter.eventually_atTop.mp (ht.eventually (Filter.eventually_gt_atTop 0))
  obtain ⟨b,hb⟩ := Filter.eventually_atTop.mp (hg.eventually (Filter.eventually_ge_atTop 8))
  refine ⟨max a b, fun n hn => ?_⟩
  have hl : 0 < Real.log n := ha n (by omega)
  have h8 : 8 ≤ Real.log n ^ (ε/2) := hb n (by omega)
  refine ⟨hl,fun x hx => ?_⟩
  rw [show (7:ℝ)-ε/2 = (7-ε) + ε/2 by ring,Real.rpow_add hl,← mul_assoc]
  exact (show 8*(n:ℝ) < (x * Real.log n ^ ((7:ℝ)-ε))*8 by linarith).trans_le
    (mul_le_mul_of_nonneg_left h8 ((Nat.cast_nonneg n).trans hx.le))

end
end GR04

set_option maxHeartbeats 1800000 in
theorem Conjectures.TriangleLogSaving.Gr04 : (open scoped Classical in
∀ η : ℝ, 0 < η → 2*η < 1 → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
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
let val := fun w : ℕ → ℝ => ∑ x ∈ E ∩ B, w x
let one := fun (W : Finset ℕ) (x : ℕ) => if x ∈ W then (1:ℝ) else 0
let cv := fun (C : Finset ℤ) (f g : ℤ → ℝ) (z : ℤ) => ∑ j ∈ C, f j * g (z-j)
let ind := fun (A : Finset ℤ) (z : ℤ) => if z ∈ A then (1:ℝ) else 0
let Pz := P.image (fun x => (x:ℤ))
let Ez := E.image (fun x => (x:ℤ))
let ext := fun (w : ℕ → ℝ) (z : ℤ) => if z ∈ Ez then w z.toNat else 0
let cert := fun (w : ℕ → ℝ) (a b : ℝ) =>
 ∃ C H : Finset ℤ, C.Nonempty ∧ H.Nonempty ∧ (C.card:ℝ) ≤ a ∧ (H.card:ℝ) ≤ b ∧
 ∃ f g : ℤ → ℝ, (∀ j ∈ C, f j ≠ 0) ∧ (∀ j ∈ H, g j ≠ 0) ∧
 ∀ z : ℤ, cv C f (ind Pz) z = cv H g (ext w) z
let small := fun w => cert w (L^((3:ℝ)-η)) (L^((1:ℝ)/2-η))
∀ f t i : ℝ, opt E f t i →
 (n:ℝ) < P.card * L^((7:ℝ)-ε) →
 (∃ w, valid w ∧ small w ∧ t < val w ∧ (n:ℝ) < val w * L^((7:ℝ)-ε)) →
∀ y, pack y →
 (∑ W ∈ family, if small (one W) then y W * ((W ∩ B).card:ℝ) else 0) ≤ i) := by
  classical
  intro η hη hh ε hε
  have hδ := half_pos hε
  obtain ⟨N₀,h₀⟩ := GR04.scale hε
  obtain ⟨N₁,h₁⟩ := Conjectures.TriangleLogSaving.Gr02 η hη hh 13 (by omega) (ε/2) hδ
  obtain ⟨N₂,h₂⟩ := Conjectures.TriangleLogSaving.Gc07 2 1 1 (by omega) le_rfl (ε/2) hδ
  obtain ⟨N₃,h₃⟩ := Conjectures.TriangleLogSaving.Gc07 2 2 0 (by omega) (by omega) (ε/2) hδ
  obtain ⟨N₄,h₄⟩ := Conjectures.TriangleLogSaving.Gc07 1 7 1 (by omega) (by omega) (ε/2) hδ
  refine ⟨N₀+N₁+N₂+N₃+N₄,?_⟩
  intro n hn hmin heven L I A B U P Q hp ha hb hd s hs hr E M J opt valid legal family pack val one cv ind
  simp (config := {zeta := false}) only [GR02.nat_image]
  intro Pz Ez ext cert small f t i ho hsize hsol y hy
  obtain ⟨w,hw,hws,hwt,hwbig⟩ := hsol
  obtain ⟨hl,hboost⟩ := h₀ n (by omega)
  let Z := L ^ ((7:ℝ) - ε/2)
  have hz : 0 < Z := Real.rpow_pos_of_pos hl _
  have hp' : 8*(n:ℝ) < (P.card:ℝ)*Z := hboost _ hsize
  have hw' : 8*(n:ℝ) < (∑ x ∈ E ∩ B, w x)*Z := hboost _ hwbig
  have hsub : P ∪ Q ∪ E ⊆ Icc 0 n := by
    intro x hx
    have hI : x ∈ I := by
      rcases mem_union.mp hx with h|h
      · exact (mem_filter.mp (hb h)).1
      · exact (mem_filter.mp (mem_sdiff.mp h).1).1
    exact mem_Icc.mpr ⟨Nat.zero_le _,(mem_Icc.mp (mem_filter.mp hI).1).2⟩
  have hs1 : GR04.sift n P E B Z 2 1 1 := by
    have h := h₂ n (by omega) hmin heven P Q hp ha hb hd s hs hr
    rw [show Z = L ^ ((3:ℝ) * (↑(2:ℕ)) + ((↑(1:ℕ) : ℝ) + ↑(1:ℕ))/2 - ε/2)
      by unfold Z; norm_num]
    exact h
  have hs2 : GR04.sift n P E B Z 2 2 0 := by
    have h := h₃ n (by omega) hmin heven P Q hp ha hb hd s hs hr
    rw [show Z = L ^ ((3:ℝ) * (↑(2:ℕ)) + ((↑(2:ℕ) : ℝ) + ↑(0:ℕ))/2 - ε/2)
      by unfold Z; norm_num]
    exact h
  have hs3 : GR04.sift n P E B Z 1 7 1 := by
    have h := h₄ n (by omega) hmin heven P Q hp ha hb hd s hs hr
    rw [show Z = L ^ ((3:ℝ) * (↑(1:ℕ)) + ((↑(7:ℕ) : ℝ) + ↑(1:ℕ))/2 - ε/2)
      by unfold Z; norm_num]
    exact h
  have struct (u : ℕ → ℝ) (hu : ∀ x ∈ E, 0 ≤ u x) (hu' : ∃ x ∈ E, 0 < u x)
      (hu'' : small u) : GR04.plus P E u ∨ GR04.twin P E u := by
    apply GR04.localStructure hp hu hu'
    have h := h₁ n (by omega) hmin heven P Q hp ha hb hd s hs hr
    simp (config := {zeta := false}) only [GR02.nat_image] at h
    specialize h u hu hu' hu''
    by_contra hno
    let localEq := fun (p : ℕ) => ∃ X Y : Finset ℤ, X ⊆ Pz ∧ (p:ℤ) ∈ X ∧ Y ⊆ Ez ∧
      6*X.card + Y.card ≤ 13 ∧ ∃ v : ℤ → ℝ, (∀ j ∈ Y, 0 < v j) ∧
      ∀ z : ℤ, cv Y v (ind Pz) z = cv X (ind X) (ext u) z
    change ((@Finset.filter ℕ (fun p => ¬ localEq p) (fun _ => Classical.propDecidable _) P).card:ℝ)
      * L^(((13:ℝ)+1)/2-ε/2) ≤ n at h
    have allbad : ∀ p ∈ P, ¬localEq p := by
      rintro p _ ⟨X,Y,hX,hin,hY,he⟩
      exact hno ⟨X,Y,hX,⟨p,hin⟩,hY,he⟩
    have he : @Finset.filter ℕ (fun p => ¬localEq p) (fun _ => Classical.propDecidable _) P = P := by
      exact @Finset.filter_true_of_mem ℕ (fun p => ¬localEq p)
        (fun _ => Classical.propDecidable _) P allbad
    rw [he, show ((13:ℝ)+1)/2 = 7 by norm_num] at h
    change (P.card:ℝ)*Z ≤ n at h
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hwpos : ∃ x ∈ E, 0 < w x := by
    by_contra! hneg
    have hle : (∑ x ∈ E ∩ B, w x) ≤ 0 :=
      sum_nonpos (fun x hx => hneg x (mem_inter.mp hx).1)
    have := mul_nonpos_of_nonpos_of_nonneg hle hz.le
    linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨hplus,hpool,htwin⟩ := GR04.restrictStructure (subset_union_right.trans hsub)
    hz hs1 hs2 hs3 hp' hw' hw.1 (struct w (fun x hx => (hw.1 x hx).1) hwpos hws)
  have heq : GQ.fam E J M = family := by
    ext W
    exact ⟨fun h => mem_filter.mpr (mem_filter.mp h), fun h => mem_filter.mpr (mem_filter.mp h)⟩
  rw [← heq]
  have ht : ∀ z, GQ.Pack E (GQ.fam E J M) z → GQ.score B (GQ.fam E J M) z ≤ t := by
    rw [heq]
    exact ho.2.2.2.1
  have hy' : GQ.Pack E (GQ.fam E J M) y := by rw [heq]; exact hy
  exact GR04.packBound small hp hsub hs hr hw hplus hwt ht ho.2.2.2.2.2 hy' hpool
    (fun u hu hv h => (struct u hu hv h).resolve_right (htwin u))
