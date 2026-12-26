import Conjectures.TriangleLogSaving.Ov03.Base
import Conjectures.TriangleLogSaving.Ov01.Exclude
import Conjectures.TriangleLogSaving.Ov01.Suff
import Conjectures.TriangleLogSaving.Ov01.Sorted

namespace OV03
open PairErasure Finset OV01

def joins (C : Finset ℕ) (i : ℕ) : Bool :=
  ((OU02.mark C &&& code i) != 0) && ((OU02.mark C &&& code i) != OU02.mark C) &&
    ((OU02.mark C &&& code i) != code i)

def hit (C : Finset ℕ) (p : ℕ × ℕ) : Bool := joins C p.1 && joins C p.2

/- Positive mass makes the observation strictly decrease along any
   proper inclusion of subsets of D. -/
set_option maxRecDepth 8192 in
private lemma balanced_subset {A B : Finset ℕ} {m : ℕ → ℝ} (hm : Pos m)
    (ha : obs A m = 0) (hb : obs B m = 0) (hd : B ⊆ D) (ab : A ⊆ B) : A = B := by
  apply Subset.antisymm ab
  intro x hx
  by_contra hn
  have lt : obs B m < obs A m := by
    unfold obs
    apply sum_lt_sum
    · intro y hy
      by_cases a : y ∈ A
      · simp only [a,ab a,ite_true,le_refl]
      · rw [ite_eq_right a]
        split
        · exact neg_le_self (hm y hy).le
        · exact le_rfl
    · exact ⟨x,hd hx,by rw [ite_eq_left hx,ite_eq_right hn]; exact neg_lt_self (hm x (hd hx))⟩
  exact lt.ne (hb.trans ha.symm)

/- Columns 0, 1 and 10 provide a direct certificate that no new cut
   is the complement of an old one. -/
set_option maxRecDepth 8192 in
private lemma sparse_new : ∀ b ∈ range 42, 10 ∉ OU02.winner b ∧
    (0 ∉ OU02.winner b ∨ 1 ∉ OU02.winner b) := by
  decide +kernel

set_option maxRecDepth 8192 in
private lemma sparse_old : ∀ i ∈ I, (code i).testBit 10 = true →
    (code i).testBit 0 = false ∧ (code i).testBit 1 = false := by
  decide +kernel

set_option maxRecDepth 8192 in
private lemma not_complement {C : Finset ℕ} (hc : C ∈ OU02.fixes)
    {i : ℕ} (hi : i ∈ I) : C ≠ D \ row i := by
  rw [fix_eq] at hc
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hc
  obtain ⟨no,absent⟩ := sparse_new b hb
  intro eq
  have at10 : 10 ∈ row i :=
    by_contra fun neg => no (eq.symm ▸ mem_sdiff.mpr ⟨by decide,neg⟩)
  obtain ⟨a,c⟩ := sparse_old i hi (mem_row.mp at10).2
  rw [eq] at absent
  simp only [mem_sdiff,mem_row,a,c,Bool.false_eq_true,and_false,not_false_eq_true,and_true] at absent
  exact absent.elim (fun h => h (by decide)) (fun h => h (by decide))

set_option maxRecDepth 8192 in
private lemma crosses {C : Finset ℕ} {i : ℕ} (hc : C ∈ OU02.fixes) (hi : i ∈ I)
    {m : ℕ → ℝ} (hm : Pos m) (c : obs C m = 0) (a : obs (row i) m = 0) :
    joins C i = true := by
  have ne : C ≠ row i := fun e => fix_out hc (e.symm ▸ mem_image_of_mem _ hi)
  have mem (x : ℕ) (hx : x ∈ D) :
      (OU02.mark C &&& code i).testBit x = true ↔ x ∈ C ∧ x ∈ row i := by
    rw [Nat.testBit_and,Bool.and_eq_true,OU02.mem_mark,mem_row,and_iff_right hx]
  simp only [joins,Bool.and_eq_true,bne_iff_ne]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro eq
    apply not_complement hc hi
    have oa : obs (D \ row i) m = 0 := by
      rw [← neg_zero,← a]
      unfold obs
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro x hx
      by_cases h : x ∈ row i <;> simp [mem_sdiff,hx,h]
    apply balanced_subset hm c oa sdiff_subset
    intro x hx
    have xd := fix_sub hc hx
    refine mem_sdiff.mpr ⟨xd,fun h => ?_⟩
    have contradiction := (mem x xd).mpr ⟨hx,h⟩
    simp [eq] at contradiction
  · intro eq
    apply ne
    apply balanced_subset hm c a (row_sub i hi)
    intro x hx
    exact ((mem x (fix_sub hc hx)).mp (by rw [eq,OU02.mem_mark]; exact hx)).2
  · intro eq
    apply ne.symm
    apply balanced_subset hm a c (fix_sub hc)
    intro x hx
    exact ((mem x (row_sub i hi hx)).mp (by rw [eq]; exact (mem_row.mp hx).2)).1

set_option maxRecDepth 8192 in
theorem new_only {C : Finset ℕ} (hc : C ∈ OU02.fixes) {F : Rows}
    (hf : F ∈ modes C) (h : C ∈ F) :
    ∃ p ∈ doublets, hit C p = true ∧ F = insert C (two p) := by
  classical
  obtain ⟨inset,w,v,hw,hv,ne,hs,he⟩ := mem_filter.mp hf
  obtain ⟨sub,card⟩ := mem_powersetCard.mp inset
  have old : F.erase C ⊆ M := by
    intro U hu
    obtain ⟨nc,u⟩ := mem_erase.mp hu
    exact (mem_insert.mp (sub u)).resolve_left nc
  have two_old : (F.erase C).card = 2 := by rw [card_erase_of_mem h,card]
  have ex : Exact (F.erase C) := by
    refine ⟨w,v,hw,hv,ne,fun U hu => hs U (mem_insert_of_mem hu),fun U => ?_⟩
    constructor
    · intro hu
      exact ⟨old hu,((he U).mp (mem_erase.mp hu).2).2⟩
    · rintro ⟨hu,diff⟩
      exact mem_erase.mpr ⟨fun e => fix_out hc (e ▸ hu),
        (he U).mpr ⟨mem_insert_of_mem hu,diff⟩⟩
  obtain ⟨i,hi,j,hj,ij,eq⟩ := split2 old two_old
  change F.erase C = two (i,j) at eq
  have zero (U : Finset ℕ) (hu : U ∈ F) : obs U (fun x => w x + v x) = 0 := by
    obtain ⟨hm,diff⟩ := (he U).mp hu
    rw [obs_plus,(sq_eq_sq_iff_eq_or_eq_neg.mp (hs U hm)).resolve_left diff]
    exact neg_add_cancel _
  have pos : Pos (fun x => w x + v x) := fun x hx => add_pos (hw x hx) (hv x hx)
  have a : row i ∈ F := mem_of_mem_erase (show row i ∈ F.erase C by rw [eq]; exact mem_insert_self _ _)
  have b : row j ∈ F := mem_of_mem_erase (show row j ∈ F.erase C by
    rw [eq]; exact mem_insert_of_mem (mem_singleton_self _))
  refine ⟨(i,j),only2 hi hj ij (eq ▸ ex),?_,?_⟩
  · rw [hit,Bool.and_eq_true]
    exact ⟨crosses hc hi pos (zero _ h) (zero _ a),crosses hc hj pos (zero _ h) (zero _ b)⟩
  · rw [← eq,insert_erase h]

/- A direction witnessing an old two-row change cannot vanish on C.
   Otherwise erasing the two old rows would contradict the repair property.
   The center argument is the same one used for Ov01.Suff. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
private theorem lift_pair {C : Finset ℕ} (hc : C ∈ OU02.fixes) {P : Rows}
    (sub : P ⊆ M) (card : P.card = 2) (pair : Exact P)
    (center : ∀ d : ℕ → ℝ, ∃ m : ℕ → ℝ, (∀ x ∈ D, |d x| < m x) ∧
      ∀ U ∈ insert C P, obs U m = 0) : insert C P ∈ modes C := by
  classical
  obtain ⟨w,v,_,_,ne,_,exactP⟩ := pair
  let d := fun x => w x - v x
  have old (U : Finset ℕ) (hu : U ∈ M) : obs U d ≠ 0 ↔ U ∈ P := by
    unfold d
    rw [obs_minus,ne_eq,sub_eq_zero,exactP,and_iff_right hu]
  have nz : obs C d ≠ 0 := by
    intro zero
    have kept : P ∈ (insert C M).powersetCard 2 :=
      mem_powersetCard.mpr ⟨Subset.trans sub (subset_insert _ _),card⟩
    have van : ∀ x ∈ D, d x = 0 := by
      apply fix_double hc P kept d
      intro U hU
      obtain ⟨mem,out⟩ := mem_sdiff.mp hU
      rcases mem_insert.mp mem with rfl|hu
      · exact zero
      · exact not_ne_iff.mp (mt (old U hu).mp out)
    exact ne (fun x hx => sub_eq_zero.mp (van x hx))
  have support (U : Finset ℕ) (hu : U ∈ insert C M) :
      obs U d ≠ 0 ↔ U ∈ insert C P := by
    rcases mem_insert.mp hu with rfl|u
    · exact iff_of_true nz (mem_insert_self _ _)
    · have no : U ≠ C := fun e => fix_out hc (e ▸ u)
      rw [mem_insert,or_iff_right no,old U u]
  obtain ⟨m,dom,zero⟩ := center d
  let a := fun x => m x + d x
  let b := fun x => m x - d x
  have changed (U : Finset ℕ) (hu : U ∈ insert C M) :
      obs U a ≠ obs U b ↔ U ∈ insert C P := by
    rw [← support U hu]
    unfold a b
    rw [obs_plus U m d,obs_minus U m d]
    constructor
    · intro diff e
      exact diff (by rw [e,add_zero,sub_zero])
    · intro diff e
      exact diff (by linarith only [e])
  have contain : insert C P ⊆ insert C M := insert_subset_insert C sub
  have count : (insert C P).card = 3 := by
    rw [card_insert_of_notMem (fun h => fix_out hc (sub h)),card]
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨contain,count⟩,a,b,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact neg_lt_iff_pos_add'.mp (abs_lt.mp (dom x hx)).1
  · intro x hx
    exact sub_pos.mpr (abs_lt.mp (dom x hx)).2
  · intro e
    apply (changed C (mem_insert_self _ _)).mpr (mem_insert_self _ _)
    unfold obs
    exact sum_congr rfl fun x hx => by rw [e x hx]
  · intro U hu
    by_cases h : U ∈ insert C P
    · unfold a b
      rw [obs_plus U m d,obs_minus U m d,zero U h]
      ring
    · rw [not_ne_iff.mp (mt (changed U hu).mp h)]
  · intro U
    exact ⟨fun h => ⟨contain h,(changed U (contain h)).mpr h⟩,
      fun h => (changed U h.1).mp h.2⟩

set_option maxRecDepth 8192 in
theorem new_gives {C : Finset ℕ} (hc : C ∈ OU02.fixes) {p : ℕ × ℕ}
    (hp : p ∈ doublets) (hh : hit C p = true)
    (hb : ∃ b : Bool, ∀ i j k : Bool, (i ^^ j ^^ k) = b →
      ∃ x ∈ D, (x ∈ row p.1 ↔ i = true) ∧ (x ∈ row p.2 ↔ j = true) ∧
        (x ∈ C ↔ k = true)) : insert C (two p) ∈ modes C := by
  have _ := hh
  obtain ⟨sub,card,pair⟩ := gives2 hp
  apply lift_pair hc sub card pair
  intro d
  obtain ⟨m,dom,a,b,c⟩ := center_three hb d
  refine ⟨m,dom,?_⟩
  intro U hu
  rw [two,mem_insert,mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl
  · exact c
  · exact a
  · exact b

end OV03
