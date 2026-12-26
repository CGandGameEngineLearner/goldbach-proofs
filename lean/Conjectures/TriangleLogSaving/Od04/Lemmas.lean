import Mathlib
import Conjectures.TriangleLogSaving.Od04.Space

/- Geometry -/

namespace Reed
open Finset

theorem lin_pm (V : Finset ℕ) (a : ℝ) (m d : ℕ → ℝ) :
    lin V (fun i => a * m i + d i) = a * lin V m + lin V d ∧
    lin V (fun i => a * m i - d i) = a * lin V m - lin V d := by
  unfold lin
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  constructor <;> exact sum_congr rfl fun i _ => by split <;> ring

set_option maxRecDepth 4096 in
theorem balanced_cross {U V : Finset ℕ} {m : ℕ → ℝ}
    (pm : pos m) (hu : U.card ≤ 25) (hv : V.card ≤ 25) (vs : V ⊆ D)
    (ne : U ≠ V) (bu : lin U m = 0) (bv : lin V m = 0) :
    (U ∩ V).Nonempty ∧ ¬ U ⊆ V := by
  constructor
  · by_contra none
    have gap : ¬ D ⊆ U ∪ V := by
      intro sub
      have h := (card_le_card sub).trans (card_union_le U V)
      rw [show D.card = 171 from card_range _] at h
      omega
    obtain ⟨x,dx,nx⟩ := not_subset.mp gap
    simp only [mem_union,not_or] at nx
    have p : 0 < lin U m + lin V m := by
      unfold lin
      rw [← sum_add_distrib]
      apply sum_pos'
      · intro i hi
        by_cases h : i ∈ U
        · have n : i ∉ V := fun q => none ⟨i,mem_inter.mpr ⟨h,q⟩⟩
          simp [h,n]
        by_cases k : i ∈ V
        · simp [h,k]
        simpa only [ite_eq_right h,ite_eq_right k] using add_nonneg (pm i hi).le (pm i hi).le
      · refine ⟨x,dx,?_⟩
        simpa only [ite_eq_right nx.1,ite_eq_right nx.2] using add_pos (pm x dx) (pm x dx)
    simp [bu,bv] at p
  · intro sub
    have missing : ¬ V ⊆ U := fun r => ne (Subset.antisymm sub r)
    obtain ⟨x,vx,nx⟩ := not_subset.mp missing
    have lt : lin V m < lin U m := by
      apply sum_lt_sum
      · intro i hi
        by_cases h : i ∈ U
        · simp [h,sub h]
        by_cases k : i ∈ V
        · simpa only [ite_eq_left k,ite_eq_right h] using neg_le_self (pm i hi).le
        simp [h,k]
      · refine ⟨x,vs vx,?_⟩
        simpa only [ite_eq_left vx,ite_eq_right nx] using neg_lt_self (pm x (vs vx))
    simp [bu,bv] at lt

theorem geometry {r : ℕ → Finset ℕ} {C : Finset ℕ}
    (small : ∀ i ∈ I, r i ⊆ D ∧ (r i).card ≤ 25)
    (diff : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → r i ≠ r j)
    (c : C ⊆ D) (sz : C.card = 2) (nc : ¬ resolve r C) :
    ∃ S ⊆ I, crossing r S ∧ ∃ m d : ℕ → ℝ, pos m ∧
      (∀ i ∈ S, lin (r i) m = 0) ∧ homogeneous r S d ∧
      (∀ i ∈ S, lin (r i) d ≠ 0) ∧ ¬ eqD d 0 ∧ (lin C m = 0 ∨ lin C d = 0) := by
  classical
  have _ := c
  have _ := sz
  unfold resolve at nc
  push Not at nc
  obtain ⟨w,v,pw,pv,h,e,n⟩ := nc
  let m := fun i => w i + v i
  let d := fun i => w i - v i
  let S := I.filter fun i => lin (r i) d ≠ 0
  have hs : S ⊆ I := filter_subset _ _
  have pm : pos m := fun i hi => add_pos (pw i hi) (pv i hi)
  have split (V : Finset ℕ) (eq : (lin V w)^2 = (lin V v)^2) :
      lin V m = 0 ∨ lin V d = 0 := by
    have q : lin V m = lin V w + lin V v ∧ lin V d = lin V w - lin V v := by
      simpa only [one_mul,m,d] using lin_pm V 1 w v
    rw [q.1,q.2,← mul_eq_zero]
    nlinarith only [eq]
  have dn : ∀ i ∈ S, lin (r i) d ≠ 0 := fun _ hi => (mem_filter.mp hi).2
  have bm : ∀ i ∈ S, lin (r i) m = 0 := fun i hi =>
    (split _ (h i (hs hi))).resolve_right (dn i hi)
  refine ⟨S,hs,?_,m,d,pm,bm,?_,dn,?_,split C e⟩
  · intro i hi j hj ij
    exact balanced_cross pm (small i (hs hi)).2 (small j (hs hj)).2 (small j (hs hj)).1
      (diff i (hs hi) j (hs hj) ij) (bm i hi) (bm j hj)
  · intro i hi
    obtain ⟨iI,out⟩ := mem_sdiff.mp hi
    by_contra bad
    exact out (mem_filter.mpr ⟨iI,bad⟩)
  · exact fun z => n fun i hi => sub_eq_zero.mp (z i hi)

set_option maxRecDepth 4096 in
theorem collide {r : ℕ → Finset ℕ} {C S : Finset ℕ} {m d : ℕ → ℝ}
    (pm : pos m) (bm : ∀ i ∈ S, lin (r i) m = 0) (hd : homogeneous r S d)
    (ne : ¬ eqD d 0) (extra : lin C m = 0 ∨ lin C d = 0) : ¬ resolve r C := by
  let a := (∑ i ∈ D, |d i| / m i) + 1
  have bound (i : ℕ) (hi : i ∈ D) : -(a * m i) < d i ∧ d i < a * m i := by
    rw [← abs_lt,← div_lt_iff₀ (pm i hi)]
    have u : |d i| / m i ≤ ∑ j ∈ D, |d j| / m j :=
      single_le_sum (f := fun j => |d j| / m j)
        (fun j hj => div_nonneg (abs_nonneg _) (pm j hj).le) hi
    exact u.trans_lt (lt_add_of_pos_right _ zero_lt_one)
  let w := fun i => a * m i + d i
  let v := fun i => a * m i - d i
  have pw : pos w := by
    intro i hi
    change 0 < a * m i + d i
    linarith only [(bound i hi).1]
  have pv : pos v := fun i hi => sub_pos.mpr (bound i hi).2
  have same (V : Finset ℕ) (z : lin V m = 0 ∨ lin V d = 0) :
      (lin V w)^2 = (lin V v)^2 := by
    unfold w v
    rw [(lin_pm V a m d).1,(lin_pm V a m d).2]
    rcases z with h|h <;> rw [h] <;> ring
  intro yes
  have eq := yes w v pw pv (fun i hi => same _ (by
    by_cases h : i ∈ S
    · exact .inl (bm i h)
    · exact .inr (hd i (mem_sdiff.mpr ⟨hi,h⟩)))) (same _ extra)
  apply ne
  intro i hi
  have h : a * m i + d i = a * m i - d i := eq i hi
  change d i = 0
  linarith only [h]

end Reed

/- StarD -/

namespace Reed
open Finset

theorem data_cross {P C : Finset ℕ} (sP : P ⊆ D) (sC : C ⊆ D) (n : C.card = 2)
    (p : P.card ≤ 25) (diff : P ≠ C) (m : ℕ → ℝ) (pm : pos m)
    (h : lin P m = 0) (g : lin C m = 0) : (P ∩ C).Nonempty ∧ ¬ C ⊆ P := by
  have _ := sC
  rw [inter_comm]
  exact balanced_cross pm (by omega : C.card ≤ 25) p sP (Ne.symm diff) g h

namespace StarD

noncomputable def share (x : ℕ) (U : Finset ℕ) : ℝ := ((U.erase x).card : ℝ)⁻¹

theorem share_pos {x : ℕ} {U : Finset ℕ} (xu : x ∈ U) (c : 2 ≤ U.card) :
    0 < share x U := by
  have q : 0 < (U.erase x).card := by rw [card_erase_of_mem xu]; omega
  exact inv_pos.mpr (by exact_mod_cast q)

theorem not_hit {x i : ℕ} {U V : Finset ℕ} (e : U ∩ V = {x})
    (iv : i ∈ V) (ne : i ≠ x) : i ∉ U := by
  intro iu
  exact ne (mem_singleton.mp (e ▸ (mem_inter.mpr ⟨iu,iv⟩ : i ∈ U ∩ V)))

set_option maxRecDepth 4096 in
theorem flat_row {x : ℕ} {U : Finset ℕ} (s : U ⊆ D) (xu : x ∈ U)
    (c : 2 ≤ U.card) (f : ℕ → ℝ) (m : ℕ → ℝ)
    (atx : m x = (∑ i ∈ D.erase x, f i) - 2)
    (rest : ∀ i, i ≠ x → m i = f i)
    (petal : ∀ i ∈ U, i ≠ x → f i = share x U) : lin U m = 0 := by
  have total : (∑ i ∈ D, m i) = (∑ i ∈ D.erase x, f i) + m x := by
    rw [← sum_erase_add _ _ (s xu)]
    exact congrArg (· + m x) (sum_congr rfl fun i hi => rest i (mem_erase.mp hi).1)
  have part : (∑ i ∈ U, m i) = 1 + m x := by
    rw [← sum_erase_add _ _ xu]
    congr 1
    calc
      _ = ∑ _i ∈ U.erase x, share x U := sum_congr rfl fun i hi => by
        obtain ⟨ne,h⟩ := mem_erase.mp hi
        exact (rest i ne).trans (petal i h ne)
      _ = 1 := by
        have q : 0 < (U.erase x).card := by rw [card_erase_of_mem xu]; omega
        rw [sum_const, nsmul_eq_mul, share, mul_inv_cancel₀ (by exact_mod_cast q.ne')]
  have fm : D.filter (· ∈ U) = U := by
    ext i
    simp only [mem_filter,and_iff_right_of_imp (show i ∈ U → i ∈ D from fun h => s h)]
  calc
    lin U m = ∑ i ∈ D, (m i - 2 * (if i ∈ U then m i else 0)) := by
      exact sum_congr rfl fun i _ => by split <;> ring
    _ = 0 := by
      rw [sum_sub_distrib, ← mul_sum, ← sum_filter, fm, total, part, atx]
      ring

end StarD
open StarD

set_option maxRecDepth 4096 in
theorem star_flat {P Q T : Finset ℕ} {x : ℕ} (sP : P ⊆ D) (sQ : Q ⊆ D) (sT : T ⊆ D)
    (a : P ∩ Q = {x}) (b : P ∩ T = {x}) (c : Q ∩ T = {x})
    (u : 2 ≤ P.card ∧ P.card ≤ 6) (v : 2 ≤ Q.card ∧ Q.card ≤ 6)
    (w : 2 ≤ T.card ∧ T.card ≤ 6) (C : Finset ℕ) (hc : C ⊆ D) (n : C.card = 2)
    (cover : x ∈ C → ¬ C ⊆ P ∪ Q ∪ T) :
    ∃ m, pos m ∧ lin P m = 0 ∧ lin Q m = 0 ∧ lin T m = 0 ∧ (x ∈ C → lin C m = 0) := by
  obtain ⟨xp,xq⟩ := mem_inter.mp (show x ∈ P ∩ Q by rw [a]; simp)
  have xt : x ∈ T := (mem_inter.mp (show x ∈ P ∩ T by rw [b]; simp)).2
  let f := fun i =>
    if i ∈ P then share x P else if i ∈ Q then share x Q else
    if i ∈ T then share x T else if i ∈ C then (1 : ℝ) else 3
  have fp : ∀ i, 0 < f i := by
    intro i
    unfold f
    split
    · exact share_pos xp u.1
    split
    · exact share_pos xq v.1
    split
    · exact share_pos xt w.1
    split <;> norm_num
  have large : 2 < ∑ i ∈ D.erase x, f i := by
    have gap : ¬ D ⊆ P ∪ Q ∪ T ∪ C := by
      intro sub
      have h := card_le_card sub
      rw [show D.card = 171 from card_range _] at h
      have h1 := card_union_le P Q
      have h2 := card_union_le (P ∪ Q) T
      have h3 := card_union_le (P ∪ Q ∪ T) C
      omega
    obtain ⟨i,di,ni⟩ := not_subset.mp gap
    simp only [mem_union,not_or] at ni
    have ix : i ≠ x := fun e => ni.1.1.1 (e.symm ▸ xp)
    have q : 2 < f i := by
      norm_num [f,ni.1.1.1,ni.1.1.2,ni.1.2,ni.2]
    exact q.trans_le (single_le_sum (f := f) (fun j _ => (fp j).le) (mem_erase.mpr ⟨ix,di⟩))
  let m := fun j => if j = x then (∑ i ∈ D.erase x, f i) - 2 else f j
  have atx : m x = (∑ i ∈ D.erase x, f i) - 2 := by simp only [m,ite_true]
  have rest : ∀ i, i ≠ x → m i = f i := fun i h => ite_eq_right h
  refine ⟨m,?_,flat_row sP xp u.1 f m atx rest ?_,flat_row sQ xq v.1 f m atx rest ?_,
    flat_row sT xt w.1 f m atx rest ?_,?_⟩
  · intro i _
    by_cases h : i = x
    · rw [h,atx]
      exact sub_pos.mpr large
    rw [rest i h]
    exact fp i
  · intro i ip _
    simp only [f,ite_eq_left ip]
  · intro i iq ne
    simp only [f,ite_eq_right (not_hit a iq ne),ite_eq_left iq]
  · intro i it ne
    simp only [f,ite_eq_right (not_hit b it ne),ite_eq_right (not_hit c it ne),ite_eq_left it]
  · intro xc
    apply flat_row hc xc n.ge f m atx rest
    intro i ic ne
    have eq : ({i,x} : Finset ℕ) = C := by
      apply eq_of_subset_of_card_le
      · exact insert_subset ic (singleton_subset_iff.mpr xc)
      · simp [n,ne]
    have out : i ∉ P ∪ Q ∪ T := by
      intro hit
      apply cover xc
      rw [← eq]
      exact insert_subset hit (singleton_subset_iff.mpr (mem_union_left _ (mem_union_left _ xp)))
    simp only [mem_union,not_or] at out
    simp [f,out.1.1,out.1.2,out.2,ic,share,card_erase_of_mem xc,n]

end Reed

/- PairsD -/

namespace Reed
open Finset

namespace PairingD

def pick (x y : ℕ) : Option (ℕ × ℕ) :=
  if x < y ∧ cat x = cat y then some (x,y) else none

def rowAt (n x : ℕ) := (List.range n).filterMap (pick x)

theorem picked {x y a b : ℕ} :
    pick x y = some (a,b) ↔ x = a ∧ y = b ∧ x < y ∧ cat x = cat y := by
  unfold pick
  split <;> simp_all
  grind

theorem in_row {n t x y : ℕ} :
    (x,y) ∈ rowAt n t ↔ t = x ∧ y < n ∧ x < y ∧ cat x = cat y := by
  unfold rowAt
  simp only [List.mem_filterMap, List.mem_range, picked]
  constructor
  · rintro ⟨s,is,rfl,rfl,h⟩
    exact ⟨rfl,is,h⟩
  · rintro ⟨rfl,iy,h⟩
    exact ⟨y,iy,rfl,rfl,h⟩

theorem row_nodup (n : ℕ) : ((List.range n).flatMap (rowAt n)).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro x _
    apply List.Nodup.filterMap _ List.nodup_range
    rintro y z ⟨a,b⟩ hy hz
    exact (picked.mp hy).2.1.trans (picked.mp hz).2.1.symm
  · apply List.nodup_range.imp
    rintro x y ne ⟨a,b⟩ hi hj
    exact ne ((in_row.mp hi).1.trans (in_row.mp hj).1.symm)

theorem pair_mem {x y : ℕ} :
    (x,y) ∈ pairsD ↔ x ∈ D ∧ y ∈ D ∧ x < y ∧ cat x = cat y := by
  change (x,y) ∈ (List.range 171).flatMap (rowAt 171) ↔ _
  simp only [List.mem_flatMap,List.mem_range,in_row,D,mem_range]
  constructor
  · rintro ⟨s,hs,rfl,h⟩
    exact ⟨hs,h⟩
  · rintro ⟨hx,h⟩
    exact ⟨x,hx,rfl,h⟩

theorem pair_even {x y : ℕ} (lt : x < y) (S : Finset ℕ) :
    Even (({x,y} : Finset ℕ) ∩ S).card ↔ (x ∈ S ↔ y ∈ S) := by
  by_cases hx : x ∈ S
  · rw [insert_inter_of_mem hx]
    by_cases hy : y ∈ S
    · rw [singleton_inter_of_mem hy]
      simp [hx,hy,lt.ne]
    rw [singleton_inter_of_notMem hy]
    simp [hx,hy,Nat.even_iff]
  rw [insert_inter_of_notMem hx]
  by_cases hy : y ∈ S
  · rw [singleton_inter_of_mem hy]
    simp [hx,hy,Nat.even_iff]
  rw [singleton_inter_of_notMem hy]
  simp [hx,hy]

theorem pair_enc {x y : ℕ} (dy : y ∈ D) (lt : x < y) :
    enc {x,y} ↔ cat x = cat y := by
  have hy : y < 171 := mem_range.mp dy
  rw [enc, pair_even lt, pair_even lt]
  unfold A B cat
  simp only [mem_union,mem_Ico]
  split_ifs <;> grind

end PairingD
open PairingD

theorem valid_pair {x y : ℕ} (h : (x,y) ∈ pairsD) :
    x ∈ D ∧ y ∈ D ∧ x < y ∧ ({x,y} : Finset ℕ) ⊆ D ∧ ({x,y} : Finset ℕ).card = 2 := by
  obtain ⟨hx,hy,lt,_⟩ := pair_mem.mp h
  exact ⟨hx,hy,lt,insert_subset hx (singleton_subset_iff.mpr hy),by simp [lt.ne]⟩

theorem pair_cut {x y : ℕ} (lt : x < y) :
    (x,y) ∈ pairsD ↔ ({x,y} : Finset ℕ) ∈ cuts := by
  classical
  rw [cuts,mem_filter,mem_powersetCard]
  constructor
  · intro h
    obtain ⟨_,dy,_,s,n⟩ := valid_pair h
    exact ⟨⟨s,n⟩,(pair_enc dy lt).mpr (pair_mem.mp h).2.2.2⟩
  · rintro ⟨⟨s,_⟩,e⟩
    have dy : y ∈ D := s (by simp)
    exact pair_mem.mpr ⟨s (by simp),dy,lt,(pair_enc dy lt).mp e⟩

theorem sorted_cut {C : Finset ℕ} (h : C ∈ cuts) :
    ∃ x y : ℕ, x < y ∧ C = {x,y} := by
  classical
  rw [cuts,mem_filter,mem_powersetCard] at h
  obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp h.1.2
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact ⟨a,b,lt,rfl⟩
  exact ⟨b,a,lt,pair_comm _ _⟩

theorem count_pairs (P : Finset ℕ → Prop) [DecidablePred P] (f : ℕ → ℕ → Bool)
    (h : ∀ x y, (x,y) ∈ pairsD → (P {x,y} ↔ f x y = true)) :
    (cuts.filter P).card = (pairsD.filter fun q => f q.1 q.2).length := by
  have nd : pairsD.Nodup := row_nodup 171
  rw [← List.toFinset_card_of_nodup (nd.filter (fun q => f q.1 q.2))]
  symm
  apply card_bij (fun q _ => ({q.1,q.2} : Finset ℕ))
  · rintro ⟨x,y⟩ hi
    obtain ⟨mem,ok⟩ := List.mem_filter.mp (List.mem_toFinset.mp hi)
    exact mem_filter.mpr ⟨(pair_cut (valid_pair mem).2.2.1).mp mem,(h x y mem).mpr ok⟩
  · rintro ⟨x,y⟩ hi ⟨a,b⟩ hj eq
    have xy := (valid_pair (List.mem_filter.mp (List.mem_toFinset.mp hi)).1).2.2.1
    have ab := (valid_pair (List.mem_filter.mp (List.mem_toFinset.mp hj)).1).2.2.1
    change ({x,y} : Finset ℕ) = {a,b} at eq
    have u : x ∈ ({a,b} : Finset ℕ) := eq ▸ (show x ∈ ({x,y} : Finset ℕ) by simp)
    have v : y ∈ ({a,b} : Finset ℕ) := eq ▸ (show y ∈ ({x,y} : Finset ℕ) by simp)
    simp only [mem_insert,mem_singleton] at u v
    exact Prod.ext (by change x = a; omega) (by change y = b; omega)
  · intro C hc
    obtain ⟨mem,p⟩ := mem_filter.mp hc
    obtain ⟨x,y,lt,rfl⟩ := sorted_cut mem
    have xy := (pair_cut lt).mpr mem
    exact ⟨(x,y),List.mem_toFinset.mpr (List.mem_filter.mpr ⟨xy,(h x y xy).mp p⟩),rfl⟩

end Reed
