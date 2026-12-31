import Conjectures.TriangleLogSaving.Gf03.Geometry

namespace GF03
open Finset
noncomputable section
variable {m i j l a a' : ℕ} {x y b b' : ℤ}

lemma arm_inj (ha : a < s m+10) (ha' : a' < s m+10)
    (hl : label m a = label m a') (hi : arm m a = arm m a')
    (ho : orient m a = orient m a') : a = a' := by
  by_cases h : a < s m
  · exact labels_single h hl
  by_cases h' : a' < s m
  · exact (labels_single h' hl.symm).symm
  simp only [arm,label,orient,h,h',ite_false] at hl hi ho
  split_ifs at hi ho <;> omega

lemma tag_inj (k l : ℕ) (he : (if k=l then (1:ℤ) else 0) = 1) : k = l := by
  split at he <;> omega

lemma block_eq (hm : 2 ≤ m) (ha : a < s m+10) (ha' : a' < s m+10)
    (hx : x ∈ block m a) (hy : x ∈ block m a') : a = a' := by
  have h := (tag_block hm hy (label m a)).symm.trans (tag_block hm hx _)
  rw [ite_eq_left rfl] at h
  have hl := tag_inj _ _ h
  by_cases hu : a < s m
  · exact labels_single hu hl
  have ho := mem_signs.mp (orient_mem m a (by omega))
  have hr := arm_le m a (by omega)
  have hd := (D_block_all hm hx _ hr).symm.trans (D_block_all hm hy _ hr)
  rw [ite_eq_left rfl] at hd
  split at hd
  · exact arm_inj ha ha' hl (by assumption) hd
  · omega

theorem P_card (hm : 2 ≤ m) : (P m).card = 8*(11+9*m) := by
  have hd : Set.PairwiseDisjoint ↑(range (s m+10)) (block m) := by
    intro a ha a' ha' hne
    exact disjoint_left.mpr fun _ hx hy =>
      hne (block_eq hm (mem_range.mp ha) (mem_range.mp ha') hx hy)
  rw [P,card_biUnion hd]
  simp only [block_card hm,sum_const,card_range,smul_eq_mul,s]
  omega

lemma P_nonempty (hm : 2 ≤ m) : (P m).Nonempty := by
  rw [← card_pos,P_card hm]
  omega

end
end GF03

namespace GF03
open Finset
noncomputable section

variable {m i j l a a' : ℕ} {x y b b' : ℤ}

private lemma shift_match (hm : 2 ≤ m) (hi : i < 3) (hl : l < m)
    (ha : a < m) (ha' : a' < m) (hb : b ∈ signs) (hb' : b' ∈ signs)
    (hx : x ∈ X m l) (hy : y ∈ X m l)
    (he : x+2*b*e m i a = y+2*b'*e m i a') : a = a' ∧ b = b' := by
  have test (r : ℕ) (hr : r < m) :
      ∃ c ∈ signs, ∃ d ∈ signs, (if r=l then c else 0) + 2*b*(if r=a then 1 else 0) =
        (if r=l then d else 0) + 2*b'*(if r=a' then 1 else 0) := by
    obtain ⟨c,hc,hc'⟩ := dig_X hm hl hx i r hi hr
    obtain ⟨d,hd,hd'⟩ := dig_X hm hl hy i r hi hr
    refine ⟨c,hc,d,hd,?_⟩
    have h := congrArg (dig m (i*m+r)) he
    rw [jump_digit hm hx hb,jump_digit hm hy hb',hc',hd'] at h
    simpa only [Nat.add_right_inj] using h
  obtain ⟨c,hc,d,hd,h1⟩ := test a ha
  obtain ⟨u,_,v,_,h2⟩ := test a' ha'
  rw [mem_signs] at hb hb' hc hd
  by_cases heq : a = a'
  · subst a'
    rw [ite_eq_left rfl] at h1
    split at h1 <;> omega
  · rw [ite_eq_left rfl,ite_eq_right heq] at h1
    rw [ite_eq_left rfl,ite_eq_right (Ne.symm heq)] at h2
    split at h1 <;> split at h2 <;> omega

lemma ind_biUnion {α : Type} (A : Finset α) (f : α → Finset ℤ) (z : ℤ)
    (hu : ∀ a ∈ A, ∀ b ∈ A, z ∈ f a → z ∈ f b → a = b) :
    ind (A.biUnion f) z = ∑ a ∈ A, ind (f a) z := by
  classical
  by_cases h : z ∈ A.biUnion f
  · obtain ⟨a,ha,hz⟩ := mem_biUnion.mp h
    rw [sum_eq_single_of_mem a ha,ind,ite_eq_left h,ind,ite_eq_left hz]
    exact fun b hb hne => ite_eq_right fun h' => hne (hu _ hb _ ha h' hz)
  · rw [ind,ite_eq_right h]
    exact (sum_eq_zero fun a ha => ite_eq_right fun h' => h (mem_biUnion.mpr ⟨a,ha,h'⟩)).symm

theorem ind_Y (hm : 2 ≤ m) (hi : i < 3) (hl : l < m) (z : ℤ) :
    ind (Y m i l) z =
      (∑ a ∈ range m, ∑ b ∈ signs, ind (X m l) (z-2*b*e m i a)) - ind (X m l) z := by
  let S := fun a b => (X m l).image fun x => x+2*b*e m i a
  let H := (range m).biUnion fun a => signs.biUnion (S a)
  have unique (a : ℕ) (ha : a ∈ range m) (b : ℤ) (hb : b ∈ signs)
      (a' : ℕ) (ha' : a' ∈ range m) (b' : ℤ) (hb' : b' ∈ signs)
      (hx : z ∈ S a b) (hy : z ∈ S a' b') : a = a' ∧ b = b' := by
    obtain ⟨x,hx,ex⟩ := mem_image.mp hx
    obtain ⟨y,hy,ey⟩ := mem_image.mp hy
    exact shift_match hm hi hl (mem_range.mp ha) (mem_range.mp ha') hb hb' hx hy (ex.trans ey.symm)
  have hu : ind H z = ∑ a ∈ range m, ∑ b ∈ signs, ind (X m l) (z-2*b*e m i a) := by
    apply (ind_biUnion (range m) (fun a => signs.biUnion (S a)) z ?_).trans
    · refine sum_congr rfl fun a ha => ?_
      apply (ind_biUnion signs (S a) z ?_).trans
      · refine sum_congr rfl fun b _ => ?_
        have h : z ∈ S a b ↔ z-2*b*e m i a ∈ X m l := by
          constructor
          · intro hz
            obtain ⟨x,hx,he⟩ := mem_image.mp hz
            rwa [← he,add_sub_cancel_right]
          · exact fun h => mem_image.mpr ⟨_,h,sub_add_cancel _ _⟩
        simp only [ind,h]
      · exact fun b hb b' hb' hx hy => (unique _ ha _ hb _ ha _ hb' hx hy).2
    · intro a ha a' ha' hx hy
      obtain ⟨b,hb,hx⟩ := mem_biUnion.mp hx
      obtain ⟨b',hb',hy⟩ := mem_biUnion.mp hy
      exact (unique _ ha _ hb _ ha' _ hb' hx hy).1
  rw [← hu]
  have hY : z ∈ Y m i l ↔ z ∈ H ∧ z ∉ X m l := by
    rw [mem_Y_of_ne (by omega : i ≠ 3)]
    simp only [H,S,mem_biUnion,mem_image]
    constructor
    · rintro ⟨⟨x,hx,a,ha,b,hb,h⟩,hn⟩
      exact ⟨⟨a,ha,b,hb,x,hx,h⟩,hn⟩
    · rintro ⟨⟨a,ha,b,hb,x,hx,h⟩,hn⟩
      exact ⟨⟨x,hx,a,ha,b,hb,h⟩,hn⟩
  by_cases hx : z ∈ X m l
  · obtain ⟨b,hb,he⟩ := dig_X hm hl hx i l hi hl
    rw [ite_eq_left rfl] at he
    have hz : z ∈ H := mem_biUnion.mpr ⟨l,mem_range.mpr hl,mem_biUnion.mpr
      ⟨b,hb,mem_image.mpr ⟨_,jump_flip hm hi hl hx he,sub_add_cancel _ _⟩⟩⟩
    simp [ind,hY,hx,hz]
  · simp [ind,hY,hx]

end
end GF03

namespace GF03
open Finset
noncomputable section
variable {m i j a a' : ℕ} {x y b b' : ℤ}

lemma D_nonpos (m a i : ℕ) (hi : i < 3) :
    -1 ≤ (if i = arm m a then orient m a else 0) ∧
    (if i = arm m a then orient m a else 0) ≤ 0 := by
  by_cases h : a < s m
  · simp [orient,h]
  split
  next he =>
    have h1 : (a-s m) % 4 ≠ 3 := by
      intro hh
      have hu : arm m a = 3 := by simp [arm,h,hh]
      omega
    simp [orient,h,h1]
  · omega

lemma same_sheet (hm : 2 ≤ m) (hi : i < 3) (ha : a < s m+10) (ha' : a' < s m+10)
    (hb : b ∈ signs) (hb' : b' ∈ signs) (hx : x ∈ sheet m i a b)
    (hy : x ∈ sheet m i a' b') : a = a' ∧ b = b' := by
  have hi' : i < 4 := by omega
  have h := (tag_sheet hm hi' hb' hy (label m a)).symm.trans (tag_sheet hm hi' hb hx _)
  rw [ite_eq_left rfl] at h
  have hl := tag_inj _ _ h
  have eq (k : ℕ) (hk : k < 4) :=
    (D_sheet_all hm hi' hb hx k hk).symm.trans (D_sheet_all hm hi' hb' hy k hk)
  have he : b = b' := by
    have h1 := eq i hi'
    rw [ite_eq_left rfl] at h1
    have h2 := D_nonpos m a i hi
    have h3 := D_nonpos m a' i hi
    rw [mem_signs] at hb hb'
    omega
  refine ⟨?_,he⟩
  subst b'
  by_cases hu : a < s m
  · exact labels_single hu hl
  have ho := mem_signs.mp (orient_mem m a (by omega))
  have hr := arm_le m a (by omega)
  have hd := add_right_cancel (eq _ hr)
  rw [ite_eq_left rfl] at hd
  split at hd
  · exact arm_inj ha ha' hl (by assumption) hd
  · omega

def localW (m i a : ℕ) := signs.biUnion (sheet m i a)

lemma ind_local (hm : 2 ≤ m) (hi : i < 3) (a : ℕ) (z : ℤ) :
    ind (localW m i a) z = ∑ b ∈ signs, ind (sheet m i a b) z := by
  refine ind_biUnion _ _ _ ?_
  intro b hb b' hb' hx hy
  have hh := hi_sheet hm (show i < 4 by omega) hb hx (3*m+i) (by omega)
  have hh' := hi_sheet hm (show i < 4 by omega) hb' hy (3*m+i) (by omega)
  rw [ite_eq_left rfl] at hh hh'
  omega

lemma ind_block (m a : ℕ) (z : ℤ) :
    ind (block m a) z = ind (X m (cls m a)) (z-center m a) := by
  have h : z ∈ block m a ↔ z-center m a ∈ X m (cls m a) := by
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      simpa using hx
    · exact fun hx => mem_image.mpr ⟨_,hx,by omega⟩
  simp only [ind,h]

lemma ind_sheet (m i a : ℕ) (b z : ℤ) :
    ind (sheet m i a b) z = ind (Y m i (cls m a)) (z-b*D m i-center m a) := by
  have h : z ∈ sheet m i a b ↔ z-b*D m i-center m a ∈ Y m i (cls m a) := by
    constructor
    · intro hz
      obtain ⟨x,hx,he⟩ := mem_image.mp hz
      rwa [show z-b*D m i-center m a = x by omega]
    · exact fun hx => mem_image.mpr ⟨_,hx,by omega⟩
  simp only [ind,h]

theorem local_action (hm : 2 ≤ m) (hi : i < 3) (a : ℕ) (z : ℤ) :
    ind (localW m i a) z = action m i (ind (block m a)) z := by
  rw [ind_local hm hi,action]
  refine sum_congr rfl fun b _ => ?_
  rw [ind_sheet,ind_Y hm hi (cls_lt hm)]
  simp only [ind_block]
  refine congrArg₂ (· - ·) ?_ rfl
  refine sum_congr rfl fun j _ => sum_congr rfl fun c _ => ?_
  exact congrArg (ind (X m (cls m a))) (by omega)

theorem W_action (hm : 2 ≤ m) (hi : i < 3) (z : ℤ) :
    ind (W m i) z = action m i (ind (P m)) z := by
  have hu (x : ℤ) : ind (P m) x = ∑ a ∈ range (s m+10), ind (block m a) x :=
    ind_biUnion _ _ _ fun _ ha _ ha' hx hy =>
      block_eq hm (mem_range.mp ha) (mem_range.mp ha') hx hy
  have hv : ind (W m i) z = ∑ a ∈ range (s m+10), ind (localW m i a) z := by
    refine ind_biUnion _ (localW m i) _ ?_
    intro a ha a' ha' hx hy
    obtain ⟨b,hb,hx⟩ := mem_biUnion.mp hx
    obtain ⟨b',hb',hy⟩ := mem_biUnion.mp hy
    exact (same_sheet hm hi (mem_range.mp ha) (mem_range.mp ha') hb hb' hx hy).1
  rw [hv]
  simp only [local_action hm hi,action,hu]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_sub_distrib]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

end
end GF03

namespace GF03
open Finset
noncomputable section

theorem all_rows {m : ℕ} (hm : 2 ≤ m) : ∀ i < 3, matchRows m (ind (W m i)) := by
  intro i hi
  rw [funext (W_action hm hi)]
  exact row_action (self_rows m) i

namespace Board
variable {m : ℕ} (G : Board m)

theorem mem_ww (i : Fin 3) {z : ℤ} (hz : z ∈ E m) :
    G.put 2 z ∈ G.ww i ↔ z ∈ W m i.val :=
  G.imageE (w_subset m (by omega)) hz

theorem d_at {z : ℤ} (hz : z ∈ E m) :
    G.dw (G.put 2 z) = ind (plus m) z + ind (minus m) z := by
  rw [← G.pull_at G.dw hz,G.pull_d]

theorem d_anchor (hm : 2 ≤ m) :
    ∃ x ∈ G.ee, G.dw x = 1 ∧ ∀ i, x ∉ G.ww i := by
  obtain ⟨z,hz,hoff⟩ := side_anchor hm (by decide : 3 < 5)
  have he := side_sub m 3 hz
  have hp : z ∈ plus m := by simpa [side] using hz
  have hn : z ∉ minus m := by simpa [side] using hoff 4 (by decide) (by decide)
  refine ⟨G.put 2 z,mem_image_of_mem _ he,?_,?_⟩
  · rw [G.d_at he]
    simp [ind,hp,hn]
  · intro i
    rw [G.mem_ww i he]
    simpa only [side,ite_eq_left i.isLt] using hoff i.val (by omega) (by omega)

theorem w_anchor (hm : 2 ≤ m) (i : Fin 3) :
    ∃ x ∈ G.ww i, G.dw x = 0 ∧ ∀ j, j ≠ i → x ∉ G.ww j := by
  obtain ⟨z,hz,hoff⟩ := side_anchor hm (show i.val < 5 by omega)
  have he := side_sub m i.val hz
  have hi : z ∈ W m i.val := by simpa only [side,ite_eq_left i.isLt] using hz
  have hp : z ∉ plus m := by simpa [side] using hoff 3 (by decide) (by omega)
  have hn : z ∉ minus m := by simpa [side] using hoff 4 (by decide) (by omega)
  refine ⟨G.put 2 z,(G.mem_ww i he).mpr hi,?_,?_⟩
  · rw [G.d_at he]
    simp [ind,hp,hn]
  · intro j hj
    rw [G.mem_ww j he]
    simpa only [side,ite_eq_left j.isLt] using hoff j.val (by omega) (by omega)

theorem count_inter {A B : Finset ℤ} (ha : A ⊆ E m) (hb : B ⊆ E m) :
    (A.image (G.put 2) ∩ B.image (G.put 2)).card = (A ∩ B).card := by
  rw [← image_inter_of_injOn _ _ (G.einj.mono (Set.union_subset ha hb))]
  exact card_image_of_injOn (G.einj.mono (show ↑(A ∩ B) ⊆ (↑(E m) : Set ℤ) from
    fun _ h => ha (mem_inter.mp h).1))

theorem score_pair {B : Finset ℤ} (hb : B ⊆ E m)
    (hs : ∀ k < 5, (side m k ∩ B).card = amount m k) :
    GCfive.val G.ee (B.image (G.put 2)) G.dw = 2*(4*(s m:ℝ))+4*(2*(s m:ℝ)) := by
  have hp : G.dp ⊆ G.ee := image_subset_image (psu _)
  have hn : G.dn ⊆ G.ee := image_subset_image (msu _)
  have h1 : (plus m ∩ B).card = 8*s m := by simpa [side,amount] using hs 3 (by decide)
  have h2 : (minus m ∩ B).card = 8*s m := by simpa [side,amount] using hs 4 (by decide)
  let L := B.image (G.put 2)
  have he : GCfive.val G.ee L G.dw = GCfive.val G.ee L (GCfive.one G.dp) +
      GCfive.val G.ee L (GCfive.one G.dn) := by
    unfold GCfive.val dw
    rw [sum_add_distrib]
  rw [he, GCfive.valOne hp, GCfive.valOne hn]
  unfold L dp dn
  rw [G.count_inter (psu m) hb,G.count_inter (msu m) hb,h1,h2]
  push_cast
  ring

theorem score_side {B : Finset ℤ} (hb : B ⊆ E m)
    (hs : ∀ k < 5, (side m k ∩ B).card = amount m k) (i : Fin 3) :
    ((G.ww i ∩ B.image (G.put 2)).card:ℝ) = 2*(s m:ℝ) := by
  have hi : (W m i.val ∩ B).card = 2*s m := by
    simpa only [side,amount,ite_eq_left i.isLt] using hs i.val (by omega)
  rw [ww,G.count_inter (w_subset m (by omega)) hb,hi]
  push_cast
  rfl

end Board
end
end GF03

namespace GF03
open Finset
noncomputable section

structure ContactData (m : ℕ) : Prop where
  inter_pm : plus m ∩ minus m = {tag m (s m), tag m (s m+1)}
  contact01 : tag m (s m) ∈ W m 0 ∩ W m 1
  contact02 : tag m (s m+1) ∈ W m 0 ∩ W m 2
  contact12 : tag m (s m+2) ∈ W m 1 ∩ W m 2
  notri : ∀ x ∈ W m 0, x ∈ W m 1 → x ∉ W m 2
  tag_ne : tag m (s m) ≠ tag m (s m+1)

namespace Board
variable {m : ℕ} (G : Board m)

theorem corner_lp {z : ℤ} (hz : z ∈ plus m ∩ minus m) {i j : Fin 3}
    (hw : z ∈ W m i.val ∩ W m j.val) :
    ∃ x ∈ G.ww i, x ∈ G.ww j ∧ G.dw x = 2 := by
  obtain ⟨hp,hn⟩ := mem_inter.mp hz
  have he := psu m hp
  obtain ⟨hi,hj⟩ := mem_inter.mp hw
  refine ⟨G.put 2 z,(G.mem_ww i he).mpr hi,(G.mem_ww j he).mpr hj,?_⟩
  rw [G.d_at he]
  norm_num [ind,hp,hn]

theorem mk_lp (hm : 2 ≤ m) (H : ContactData m) : ∃ B : Finset ℕ,
    GCfive.LPData G.pp G.qq G.ee B G.nn G.dw G.ww (4*(s m:ℝ)) (2*(s m:ℝ)) := by
  obtain ⟨B,hb,hs⟩ := mk_score hm
  have hp : 0 < (s m:ℝ) := by unfold s; positivity
  have hr := all_rows hm
  refine ⟨B.image (G.put 2), by positivity,by positivity,
    G.span (rigid hm hr),G.dbal,fun x _ => G.dbox x,
    fun i => G.wLegal i (hr _ i.isLt),G.score_pair hb hs,G.score_side hb hs,
    G.d_anchor hm,G.w_anchor hm,?_,?_,?_,?_⟩
  · exact G.corner_lp (i := 0) (j := 1) (z := tag m (s m)) (by rw [H.inter_pm]; simp)
      (H.contact01)
  · exact G.corner_lp (i := 0) (j := 2) (z := tag m (s m+1)) (by rw [H.inter_pm]; simp)
      (H.contact02)
  · obtain ⟨h1,h2⟩ := mem_inter.mp (H.contact12)
    exact ⟨G.put 2 (tag m (s m+2)),mem_image_of_mem _ h1,mem_image_of_mem _ h2⟩
  · intro x hx hy hz
    obtain ⟨z,hz0,rfl⟩ := mem_image.mp hx
    have he := w_subset m (by decide : 0 < 4) hz0
    exact H.notri z hz0 ((G.mem_ww 1 he).mp hy) ((G.mem_ww 2 he).mp hz)

theorem pne (hm : 2 ≤ m) : G.pp.Nonempty := by
  rw [← card_pos,G.pcard,P_card hm]
  omega

theorem margins (hm : 2 ≤ m) :
    (G.pp.card:ℝ) ≤ 50*((4*(s m:ℝ)+2*(2*(s m:ℝ))) - (3*(2*(s m:ℝ))/2)) ∧
    (G.pp.card:ℝ) ≤ 50*(3*(2*(s m:ℝ))/2 - 2*(s m:ℝ)) := by
  rw [G.pcard,P_card hm,s]
  push_cast
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  constructor <;> linarith

end Board
end
end GF03

namespace GF03
open Finset
noncomputable section
namespace Board
variable {m : ℕ} (G : Board m)

theorem diffBound
    (hdiff : ∀ d : ℤ, d ≠ 0 → ((P m).filter fun x => x+d ∈ P m).card ≤ 160)
    (d : ℕ) (hd : 0 < d) : (G.pp.filter fun p => p+d ∈ G.pp).card ≤ 160 := by
  let S := (P m).filter fun x => x + (d : ℤ) ∈ P m
  have h : (G.pp.filter fun p => p+d ∈ G.pp) ⊆ S.image (G.put 1) := by
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨y,hy,he⟩ := mem_image.mp hp'
    have e : x + (d:ℤ) = y := by
      have := G.putP hx
      have := G.putP hy
      omega
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,e.symm ▸ hy⟩,rfl⟩
  exact (card_le_card h).trans (card_image_le.trans (hdiff d (by omega)))

def pairWitnessAt (w : ℕ → ℝ) : Prop :=
  let Pz := G.pp.image (fun x : ℕ => (x:ℤ))
  let Ez := G.ee.image (fun x : ℕ => (x:ℤ))
  let ext := fun (z : ℤ) => if z ∈ Ez then w z.toNat else 0
  let tr := fun j : ℤ => ∀ p ∈ Pz, p+j ∈ Ez
  ∃ j k : ℤ, j ≠ k ∧ tr j ∧ tr k ∧ (∀ l : ℤ, tr l → l = j ∨ l = k) ∧
    ((Pz.image (fun x => x+j)) ∩ (Pz.image (fun x => x+k))).card = 2 ∧
    ∀ z : ℤ, 2 * ext z = ind Pz (z-j) + ind Pz (z-k)

lemma cardPD (a : ℤ) (S T : Finset ℤ) :
    ((S.image (fun z => a+z)) ∩ T.image (fun z => a+z)).card = (S ∩ T).card := by
  rw [←image_inter _ _ (add_right_injective a),
    card_image_of_injective _ (add_right_injective a)]

lemma putE_iff (x : ℤ) : x ∈ G.ee.image (fun p : ℕ => (p:ℤ)) ↔ x - 2*G.k ∈ E m := by
  constructor
  · intro hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
    rwa [G.putE hy, add_comm, add_sub_cancel_right]
  · intro h
    exact mem_image.mpr ⟨_,mem_image_of_mem _ h, by rw [G.putE h]; omega⟩

lemma putP_iff (x : ℤ) : x ∈ G.pp.image (fun p : ℕ => (p:ℤ)) ↔ x - G.k ∈ P m := by
  rw [G.imgP]
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rwa [add_comm, add_sub_cancel_right]
  · intro h
    exact mem_image.mpr ⟨_, h, by omega⟩

lemma trans_iff (j : ℤ) :
    (∀ p ∈ G.pp.image (fun x : ℕ => (x:ℤ)), p+j ∈ G.ee.image (fun x : ℕ => (x:ℤ))) ↔
    ∀ x ∈ P m, x + (j-G.k) ∈ E m := by
  simp only [G.putE_iff]
  constructor
  · intro h x hx
    have h' := h (G.k+x) ((G.putP_iff _).mpr (by rwa [add_comm,add_sub_cancel_right]))
    rwa [show x + (j-G.k) = (G.k:ℤ)+x+j-2*G.k by omega]
  · intro h p hp
    have h' := h _ ((G.putP_iff p).mp hp)
    rwa [show p+j-2*G.k = (p-G.k)+(j-G.k) by omega]

lemma cardPair :
    (((G.pp.image (fun x : ℕ => (x:ℤ))).image (fun x => x+(G.k+D m 3))) ∩
      (G.pp.image (fun x : ℕ => (x:ℤ))).image (fun x => x+(G.k-D m 3))).card =
      (plus m ∩ minus m).card := by
  have h₁ : (G.pp.image (fun x : ℕ => (x:ℤ))).image (fun x => x+(G.k+D m 3)) =
      (plus m).image (fun z : ℤ => 2*(G.k:ℤ)+z) := by
    rw [G.imgP,plus,image_image,image_image]
    exact image_congr fun _ _ => by simp only [Function.comp_apply]; omega
  have h₂ : (G.pp.image (fun x : ℕ => (x:ℤ))).image (fun x => x+(G.k-D m 3)) =
      (minus m).image (fun z : ℤ => 2*(G.k:ℤ)+z) := by
    rw [G.imgP,minus,image_image,image_image]
    exact image_congr fun _ _ => by simp only [Function.comp_apply]; omega
  rw [h₁,h₂,cardPD]

lemma extPair (z : ℤ) :
    2 * (if z ∈ G.ee.image (fun x : ℕ => (x:ℤ)) then G.dw z.toNat / 2 else 0) =
      ind (G.pp.image (fun x : ℕ => (x:ℤ))) (z-(G.k+D m 3)) +
      ind (G.pp.image (fun x : ℕ => (x:ℤ))) (z-(G.k-D m 3)) := by
  let y := z - 2*G.k
  have hd := congrFun G.pull_d y
  have hmem : (∃ x ∈ G.ee, z = (x:ℤ)) ↔ z ∈ G.ee.image (fun x : ℕ => (x:ℤ)) := by
    simp only [mem_image, eq_comm]
  change G.pull G.dw y = ind (plus m) y + ind (minus m) y at hd
  rw [pull, GQ1.extW,show 2*(G.k:ℤ) + y = z by unfold y; omega] at hd
  simp only [ind,(mem_pm (m:=m) (z:=y)).1,(mem_pm (m:=m) (z:=y)).2,hmem] at hd
  simp only [ind,G.putP_iff]
  rw [
    show z-(G.k+D m 3)-G.k=y-D m 3 by unfold y; omega,
    show z-(G.k-D m 3)-G.k=y+D m 3 by unfold y; omega, ←hd]
  split <;> ring

theorem pairWitness (hm : 2 ≤ m)
    (honly : ∀ z : ℤ, (∀ x ∈ P m, x+z ∈ E m) → z = D m 3 ∨ z = -D m 3)
    (hcard : (plus m ∩ minus m).card = 2) :
    G.pairWitnessAt (fun x => G.dw x / 2) := by
  have hpos : 0 < D m 3 := by unfold D R; positivity
  refine ⟨G.k+D m 3,G.k-D m 3,by omega,?_,?_,?_,G.cardPair.trans hcard,G.extPair⟩
  · apply (G.trans_iff _).mpr
    intro x hx
    exact psu m (mem_image.mpr ⟨x,hx,by omega⟩)
  · apply (G.trans_iff _).mpr
    intro x hx
    exact msu m (mem_image.mpr ⟨x,hx,by omega⟩)
  intro l hl
  have := honly _ ((G.trans_iff _).mp hl)
  omega

end Board
end
end GF03

namespace GF03
open Finset

abbrev Leg (m : ℕ) := Bool × Option (Bool × Fin m)
abbrev Tip (m : ℕ) := Bool × Bool × Fin m
abbrev LegVec (m : ℕ) := Option (Fin m) → ℤ

def legSign (b : Bool) : ℤ := if b then 1 else -1
def legMark {m : ℕ} (t : Tip m) : Leg m := (t.1,some t.2)
def legVec {m : ℕ} (a : Leg m) : LegVec m
  | none => legSign a.1
  | some l => if a.2 = some (true,l) then 2 else if a.2 = some (false,l) then -2 else 0

noncomputable def legCoef {m : ℕ} (a : Leg m) : ℝ := if a.2 = none then -1 else 1

def legScore {m : ℕ} (t : Tip m) (v : LegVec m) : ℤ :=
  legSign t.1 * v none + legSign t.2.1 * v (some t.2.2)

theorem leg_score_add {m : ℕ} (t : Tip m) (x y : LegVec m) :
    legScore t (x+y) = legScore t x + legScore t y := by
  simp only [legScore,Pi.add_apply]
  ring

theorem leg_score_max {m : ℕ} (t : Tip m) :
    legScore t (legVec (legMark t)) = 3 := by
  rcases t with ⟨a,b,l⟩
  cases a <;> cases b <;> norm_num [legScore,legSign,legMark,legVec]

theorem leg_score_lt {m : ℕ} (t : Tip m) (v : Leg m) (hne : v ≠ legMark t) :
    legScore t (legVec v) < 3 := by
  rcases t with ⟨a,b,l⟩
  rcases v with ⟨c,_|⟨d,k⟩⟩
  · cases a <;> cases c <;> simp [legScore,legSign,legVec]
  by_cases h : k = l
  · subst k
    cases a <;> cases b <;> cases c <;> cases d <;>
      norm_num [legScore,legSign,legMark,legVec] at *
  · cases a <;> cases c <;> simp [legScore,legSign,legVec,h]

theorem leg_mark_inj {m : ℕ} : Function.Injective (legMark (m := m)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simpa only [legMark,Prod.mk.injEq,Option.some.injEq] using h

theorem leg_count (m : ℕ) : Fintype.card (Leg m) = 4*m+2 := by
  simp [Leg,Fintype.card_option]
  ring

theorem tip_count (m : ℕ) : Fintype.card (Tip m) = 4*m := by
  simp [Tip]
  ring

def legOff (m i : ℕ) (a : Leg m) : ℤ :=
  legSign a.1 * D m i + match a.2 with
    | none => 0
    | some (b,l) => 2 * legSign b * e m i l.val

theorem leg_coef_ne {m : ℕ} (a : Leg m) : legCoef a ≠ 0 := by
  unfold legCoef
  split <;> norm_num

end GF03

namespace GF03
open Finset

private theorem leg_sign_sum (f : ℤ → ℝ) :
    ∑ x ∈ signs, f x = ∑ b : Bool, f (legSign b) := by
  rw [Fintype.sum_bool, signs, sum_insert (by norm_num), sum_singleton]
  exact add_comm _ _

theorem action_leg (m i : ℕ) (f : ℤ → ℝ) (z : ℤ) :
    action m i f z = ∑ a : Leg m, legCoef a * f (z - legOff m i a) := by
  unfold action
  rw [leg_sign_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [legCoef,legOff,ite_true,reduceCtorEq,ite_false,
    one_mul,neg_mul,add_zero]
  rw [sum_comm (s := (univ : Finset Bool)), add_comm, sub_eq_add_neg]
  congr 1
  rw [Finset.sum_fin_eq_sum_range]
  refine sum_congr rfl fun l hl => ?_
  rw [dite_eq_left (mem_range.mp hl), leg_sign_sum]

end GF03

namespace GF03
open Finset

private theorem prod_ind (A : Finset ℕ) (f : ℤ →₀ ℝ) (z : ℤ) :
    ∑ x ∈ A, f (z - (x:ℤ)) =
    ∑ w ∈ f.support, f w * ind (A.image (fun x : ℕ => (x:ℤ))) (z-w) := by
  have hi (r : ℤ) : ind (A.image (fun x : ℕ => (x:ℤ))) r =
      ∑ x ∈ A, if r = (x:ℤ) then (1:ℝ) else 0 := by
    rw [ind]
    by_cases h : r ∈ A.image (fun x : ℕ => (x:ℤ))
    · rw [ite_eq_left h]
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      rw [sum_eq_single_of_mem x hx,ite_eq_left rfl]
      exact fun y _ hy => ite_eq_right fun h => hy (Int.ofNat_inj.mp h.symm)
    · rw [ite_eq_right h]
      exact (sum_eq_zero fun y hy => ite_eq_right fun he => h (mem_image.mpr ⟨y,hy,he.symm⟩)).symm
  simp only [hi,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm (s := f.support)]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [show ∀ w : ℤ, z-w = (x:ℤ) ↔ z-x = w from fun w => by omega]
  rw [sum_ite_eq]
  split
  · rfl
  · next h => exact not_ne_iff.mp (fun hn => h (Finsupp.mem_support_iff.mpr hn))

theorem leg_column {m i : ℕ} {K : ℤ} {A B : Finset ℕ}
    (hc : ∀ z : ℤ, ind (A.image (fun x : ℕ => (x:ℤ))) z =
      action m i (ind (B.image (fun x : ℕ => (x:ℤ)))) (z-K))
    (f : ℤ →₀ ℝ) (z : ℤ) :
    (∑ x ∈ A, f (z-(x:ℤ))) = ∑ p ∈ B, action m i f (z-(p:ℤ)-K) := by
  rw [prod_ind]
  simp only [hc,action_leg,mul_sum]
  rw [sum_comm,sum_comm (s := B)]
  refine sum_congr rfl fun a _ => ?_
  let t := z-K-legOff m i a
  have he (p : ℕ) : z-(p:ℤ)-K-legOff m i a = t-p := by unfold t; omega
  simp_rw [he]
  rw [← mul_sum, prod_ind, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [show z-w-K-legOff m i a = t-w by unfold t; omega,mul_left_comm]

end GF03

namespace GF03.Board
open Finset
variable {m : ℕ} (G : Board m)

private theorem move_ind (A : Finset ℤ) (g : ℤ → ℕ) (k : ℤ)
    (hg : ∀ x ∈ A, (g x : ℤ) = k + x) (z : ℤ) :
    ind ((A.image g).image fun x : ℕ => (x:ℤ)) z = ind A (z-k) := by
  have he : z ∈ ((A.image g).image fun x : ℕ => (x:ℤ)) ↔ z-k ∈ A := by
    rw [image_image]
    constructor
    · intro h
      obtain ⟨w,hw,rfl⟩ := mem_image.mp h
      rwa [Function.comp_apply,hg w hw,add_sub_cancel_left]
    · intro h
      exact mem_image.mpr ⟨z-k,h,by rw [Function.comp_apply,hg _ h]; omega⟩
  simp only [ind,he]

private theorem move_col (i : Fin 3) {A B : Finset ℤ} (ha : A ⊆ P m) (hb : B ⊆ E m)
    (hc : ∀ z, ind B z = action m i.val (ind A) z) (z : ℤ) :
    ind ((B.image (G.put 2)).image fun x : ℕ => (x:ℤ)) z =
      action m i.val (ind ((A.image (G.put 1)).image fun x : ℕ => (x:ℤ))) (z-G.k) := by
  rw [move_ind B _ (2*G.k) (fun _ hx => G.putE (hb hx)),hc,action_leg,action_leg]
  refine sum_congr rfl fun v _ => ?_
  rw [move_ind A _ G.k (fun _ hx => G.putP (ha hx)),
    show z-↑G.k-legOff m i.val v-↑G.k = z-2*↑G.k-legOff m i.val v by omega]

theorem col (i : Fin 3) (hc : ∀ z, ind (W m i.val) z = action m i.val (ind (P m)) z) (z : ℤ) :
    ind ((G.ww i).image fun x : ℕ => (x:ℤ)) z =
      action m i.val (ind (G.pp.image fun x : ℕ => (x:ℤ))) (z-G.k) :=
  G.move_col i (Subset.refl _) (w_subset _ (by omega)) hc z

theorem repWitness (i : Fin 3)
    (hc : ∀ z, ind (W m i.val) z = action m i.val (ind (P m)) z) :
    ∃ (C : Finset ℤ) (f : ℤ → ℝ), ∀ z : ℤ,
      (if z ∈ G.ee.image (fun x : ℕ => (x:ℤ)) then
        if z.toNat ∈ G.ww i then (1:ℝ) else 0 else 0) =
      ∑ j ∈ C, f j * ind (G.pp.image (fun x : ℕ => (x:ℤ))) (z-j) := by
  let F := fun v : Leg m => (G.k:ℤ) + legOff m i.val v
  let C := univ.image F
  let f := fun j : ℤ => ∑ v : Leg m, if F v = j then legCoef v else 0
  refine ⟨C,f,fun z => ?_⟩
  have he :
      (if z ∈ G.ee.image (fun x : ℕ => (x:ℤ)) then
        if z.toNat ∈ G.ww i then (1:ℝ) else 0 else 0) =
      ind ((G.ww i).image fun x : ℕ => (x:ℤ)) z := by
    split
    · next hz =>
      obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      simp [ind]
    · next hz =>
      exact (ite_eq_right (fun hh => hz (image_subset_image (G.wsub i) hh))).symm
  rw [he,G.col i hc,action_leg]
  simp only [f,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s := C)]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_ite_eq,ite_eq_left (mem_image_of_mem _ (mem_univ v))]
  simp [F,sub_add_eq_sub_sub]

private theorem swapped (A B : Finset ℕ) (z : ℤ) :
    (∑ x ∈ A, ind (B.image fun x : ℕ => (x:ℤ)) (z-x)) =
    ∑ y ∈ B, ind (A.image fun x : ℕ => (x:ℤ)) (z-y) := by
  have aux (C : Finset ℕ) (w : ℤ) : ind (C.image fun x : ℕ => (x:ℤ)) w =
      ∑ y ∈ C, if w = y then (1:ℝ) else 0 := by
    rw [ind]
    split
    · next h =>
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      rw [sum_eq_single_of_mem x hx,ite_eq_left rfl]
      exact fun y _ hy => ite_eq_right fun h => hy (Int.ofNat_inj.mp h.symm)
    · next h =>
      exact (sum_eq_zero fun y hy => ite_eq_right fun he => h (mem_image.mpr ⟨y,hy,he.symm⟩)).symm
  simp only [aux]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  simp only [show z - (x:ℤ) = y ↔ z - (y:ℤ) = x by omega]

theorem localWitness (hm : 2 ≤ m) (i : Fin 3)
    (hc : ∀ z, ind (W m i.val) z = action m i.val (ind (P m)) z)
    (hl : ∀ a z, ind (signs.biUnion (sheet m i.val a)) z =
      action m i.val (ind (block m a)) z)
    (p : ℕ) (hp : p ∈ G.pp) :
    ∃ X Y : Finset ℕ, X ⊆ G.pp ∧ p ∈ X ∧ X.card = 8 ∧ Y ⊆ G.ww i ∧
      ∀ z : ℤ, (∑ x ∈ X, ind ((G.ww i).image (fun y : ℕ => (y:ℤ))) (z-x)) =
        ∑ y ∈ Y, ind (G.pp.image (fun x : ℕ => (x:ℤ))) (z-y) := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
  obtain ⟨a,ha,hv⟩ := mem_biUnion.mp hv
  let T := signs.biUnion (sheet m i.val a)
  have ha' : block m a ⊆ P m := subset_biUnion_of_mem _ ha
  have ht : T ⊆ W m i.val :=
    subset_biUnion_of_mem (fun a => signs.biUnion (sheet m i.val a)) ha
  have ht' := ht.trans (w_subset m (show i.val < 4 by omega))
  have hj : Set.InjOn (G.put 1) ↑(block m a) :=
    fun _ h _ h' he => G.pinj (ha' h) (ha' h') he
  refine ⟨(block m a).image (G.put 1),T.image (G.put 2),image_subset_image ha',
    mem_image_of_mem _ hv,(card_image_of_injOn hj).trans (block_card hm a),
    image_subset_image ht,fun z => ?_⟩
  rw [swapped (T.image _)]
  have hl' := G.move_col i ha' ht' (hl a)
  simp only [G.col i hc,hl',action_leg]
  rw [sum_comm,sum_comm (s := G.pp)]
  refine sum_congr rfl fun a _ => ?_
  let w := z-G.k-legOff m i.val a
  have he (x : ℕ) : z-x-G.k-legOff m i.val a = w-x := by unfold w; omega
  simp_rw [he]
  rw [← mul_sum,← mul_sum,swapped]

end GF03.Board

namespace GF03
open Finset
variable {m i l : ℕ} {z : ℤ}

private theorem no_cross_shift (hm : 2 ≤ m) (hi : i < 3)
    (hs : ∀ l < m, ∀ x ∈ X m l, x+z ∈ Y m i l) : False := by
  have hm0 : 0 < m := by omega
  have hfit : Fits m z 8 := by
    have ht := (fits_Y hm (hs 0 hm0 _ (mem_u m))).sub (fits_X hm (mem_u m))
    rwa [add_sub_cancel_left] at ht
  have hlow (l : ℕ) (hl : l < m) (a : ℤ) (ha : a ∈ signs) :
      (a = -1 → -1 ≤ a + dig m (i*m+l) z) ∧ (a = 1 → a + dig m (i*m+l) z ≤ 1) := by
    obtain ⟨x,hx,hax⟩ := jump_corner hm hi hl ha
    obtain ⟨⟨y,hy,r,_,b,hb,he⟩,_⟩ := (mem_Y_of_ne (show i ≠ 3 by omega)).mp (hs l hl x hx)
    have h := congrArg (dig m (i*m+l)) he
    rw [jump_digit hm hy hb,dig_add hm (fits_X hm hx) hfit (by decide),hax] at h
    obtain ⟨c,hc,hc'⟩ := dig_X hm hl hy i l hi hl
    rw [hc',ite_eq_left rfl] at h
    by_cases hr : l = r
    · subst r
      have hne : a ≠ b := by
        intro hh
        have hflip := hs l hl _ (jump_flip hm hi hl hx hax)
        apply ((mem_Y_of_ne (show i ≠ 3 by omega)).mp hflip).2
        rw [hh,show x-2*b*e m i l+z = y by omega]
        exact hy
      rw [ite_eq_left rfl] at h
      have hout := jump_out hm hi hl hy hb (he.symm ▸ hs l hl x hx)
      rw [ite_eq_left rfl] at hc'
      rw [mem_signs] at ha hb
      omega
    rw [ite_eq_right (by omega : i*m+l ≠ i*m+r)] at h
    rw [mem_signs] at hc
    omega
  have hz (l : ℕ) (hl : l < m) : dig m (i*m+l) z = 0 := by
    have := hlow l hl 1 (by simp)
    have := hlow l hl (-1) (by simp)
    omega
  have hu := hs 0 hm0 _ (mem_u m)
  obtain ⟨⟨y,hy,r,hr,b,hb,he⟩,_⟩ := (mem_Y_of_ne (show i ≠ 3 by omega)).mp hu
  have hr' := mem_range.mp hr
  have h := congrArg (dig m (i*m+r)) he
  rw [jump_digit hm hy hb,dig_add hm (fits_X hm (mem_u m)) hfit (by decide),
    hz r hr',ite_eq_left rfl] at h
  obtain ⟨a,ha,ha'⟩ := dig_X hm hm0 (mem_u m) i r hi hr'
  obtain ⟨c,_,hc'⟩ := dig_X hm hm0 hy i r hi hr'
  by_cases hh : r = 0
  · subst r
    have hout := jump_out hm hi hm0 hy hb (he.symm ▸ hu)
    rw [hout,ha',ite_eq_left rfl] at h
    rw [mem_signs] at ha hb
    omega
  rw [hc',ha',ite_eq_right hh,ite_eq_right hh] at h
  rw [mem_signs] at hb
  omega

private theorem land_sheet (hm : 2 ≤ m) (h : ∀ x ∈ P m, x+z ∈ E m) (a : ℕ)
    (ha : a < s m) {x : ℤ} (hx : x ∈ block m a) :
    ∃ i < 4, ∃ b ∈ signs, x+z ∈ sheet m i a b := by
  have land (u : ℕ) (hu : u < s m) {y : ℤ} (hy : y ∈ block m u) :
      ∃ j < 4, ∃ v, ∃ c ∈ signs, y+z ∈ sheet m j v c := by
    have hp : y ∈ P m := mem_biUnion.mpr ⟨u,mem_range.mpr (by omega),hy⟩
    obtain ⟨j,hj,hy'⟩ := mem_biUnion.mp (h y hp)
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp hy'
    obtain ⟨c,hc,hc'⟩ := mem_biUnion.mp hv
    exact ⟨j,mem_range.mp hj,v,c,hc,hc'⟩
  obtain ⟨i,hi,v,b,hb,hx'⟩ := land a ha hx
  obtain ⟨u,hu,hne⟩ : ∃ u < s m, u ≠ a := by
    unfold s
    by_cases he : a = 0
    · exact ⟨1,by omega,by omega⟩
    exact ⟨0,by omega,by omega⟩
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (block m u).card by rw [block_card hm]; decide)
  obtain ⟨j,hj,w,c,hc,hy'⟩ := land u hu hy
  have he := congrArg (dig m (3*m+4+label m a)) (show x+z-x = y+z-y by omega)
  rw [dig_sub hm (fits_sheet hm hb hx') (fits_block hm hx) (by decide),
    dig_sub hm (fits_sheet hm hc hy') (fits_block hm hy) (by decide),
    tag_sheet hm hi hb hx',tag_sheet hm hj hc hy',tag_block hm hx,tag_block hm hy,
    ite_eq_left rfl,ite_eq_right (show label m a ≠ label m u from
      fun he => hne (labels_single hu he.symm))] at he
  have hea : a = v := by
    apply labels_single ha
    split_ifs at he <;> first | assumption | omega
  subst v
  exact ⟨i,hi,b,hb,hx'⟩

theorem only_pm {m : ℕ} (hm : 2 ≤ m) {z : ℤ} (h : ∀ x ∈ P m, x+z ∈ E m) :
    z = D m 3 ∨ z = -D m 3 := by
  have hs0 : 0 < s m := by unfold s; omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (block m 0).card by rw [block_card hm]; decide)
  obtain ⟨i,hi,b,hb,hx'⟩ := land_sheet hm h 0 hs0 hx
  let v := z-b*D m i
  have hs (l : ℕ) (hl : l < m) (y : ℤ) (hy : y ∈ X m l) : y+v ∈ Y m i l := by
    have hl' : l < s m := by unfold s; omega
    have hcl : cls m l = l := by simp [cls,hl',Nat.mod_eq_of_lt hl]
    let w := center m l + y
    have hw : w ∈ block m l := mem_image.mpr ⟨y,by rwa [hcl],rfl⟩
    obtain ⟨j,hj,c,hc,hw'⟩ := land_sheet hm h l hl' hw
    have he := congrArg (dig m (3*m+i)) (show x+z-x = w+z-w by omega)
    rw [dig_sub hm (fits_sheet hm hb hx') (fits_block hm hx) (by decide),
      dig_sub hm (fits_sheet hm hc hw') (fits_block hm hw) (by decide),
      D_sheet hm hs0 hi hb hx' i hi,D_sheet hm hl' hj hc hw' i hi,
      D_block hm hs0 hx i hi,D_block hm hl' hw i hi,ite_eq_left rfl,sub_zero,sub_zero] at he
    have hij : i = j := by
      have := mem_signs.mp hb
      split at he <;> omega
    subst j
    rw [ite_eq_left rfl] at he
    subst c
    obtain ⟨q,hq,heq⟩ := mem_image.mp hw'
    rw [hcl] at hq
    rwa [show y+v = q by unfold v; unfold w at heq; omega]
  by_cases he : i = 3
  · have h0 (x : ℤ) (hx : x ∈ X m 0) : x+v ∈ X m 0 := by
      simpa only [Y,ite_eq_left he] using hs 0 (by omega) x hx
    have hX : (X m 0).Nonempty := ⟨_,mem_u m⟩
    have hmin := min'_le (X m 0) _ (h0 _ (min'_mem _ hX))
    have hmax := le_max' (X m 0) _ (h0 _ (max'_mem _ hX))
    have hv : v = 0 := by omega
    unfold v at hv
    rw [he] at hv
    rcases mem_signs.mp hb with rfl | rfl
    · right; rw [neg_one_mul] at hv; omega
    · left; rw [one_mul] at hv; omega
  exact (no_cross_shift hm (by omega : i < 3) hs).elim

end GF03

namespace GF03
open Finset
variable {m a b : ℕ} {d x y : ℤ}

private theorem diff_same_class (hm : 2 ≤ m) (hd : d ≠ 0) (ha : a < s m) (hb : b < s m)
    (hx : x ∈ block m a) (hx' : x+d ∈ P m)
    (hy : y ∈ block m b) (hy' : y+d ∈ P m) : a % m = b % m := by
  by_contra hne
  have hne' : label m a ≠ label m b := fun h => hne (congrArg (· % m) (labels_single ha h))
  obtain ⟨a',_,hax⟩ := mem_biUnion.mp hx'
  obtain ⟨b',_,hby⟩ := mem_biUnion.mp hy'
  have hcomp (k : ℕ) :
      (if k = label m a' then (1:ℤ) else 0) - (if k = label m a then 1 else 0) =
      (if k = label m b' then (1:ℤ) else 0) - (if k = label m b then 1 else 0) := by
    rw [← tag_block hm hax,← tag_block hm hx,← tag_block hm hby,← tag_block hm hy,
      ← dig_sub hm (fits_block hm hax) (fits_block hm hx) (by decide),
      ← dig_sub hm (fits_block hm hby) (fits_block hm hy) (by decide)]
    simp only [add_sub_cancel_left]
  have hea : a = a' := by
    apply labels_single ha
    have h := hcomp (label m a)
    rw [ite_eq_left rfl,ite_eq_right hne'] at h
    split_ifs at h <;> first | assumption | omega
  have heb : b = b' := by
    apply labels_single hb
    have h := hcomp (label m b)
    rw [ite_eq_left rfl,ite_eq_right hne'.symm] at h
    split_ifs at h <;> first | assumption | omega
  subst a'
  subst b'
  obtain ⟨x₀,hx₀,hx₁⟩ := mem_image.mp hx
  obtain ⟨x₁,hx₂,hx₃⟩ := mem_image.mp hax
  obtain ⟨y₀,hy₀,hy₁⟩ := mem_image.mp hy
  obtain ⟨y₁,hy₂,hy₃⟩ := mem_image.mp hby
  have hcl : cls m a ≠ cls m b := by simpa [cls,ha,hb] using hne
  have he : x₁-x₀ = y₁-y₀ := by omega
  suffices x₁ = x₀ by omega
  have hl : cls m a < m := cls_lt hm
  have hr : cls m b < m := cls_lt hm
  apply split_ext hm hl hx₂ hx₀
  intro i hi
  have hh := congrArg (dig m (i*m+cls m a)) he
  rw [dig_sub hm (fits_X hm hx₂) (fits_X hm hx₀) (by decide),
    dig_sub hm (fits_X hm hy₂) (fits_X hm hy₀) (by decide),
    split_zero hm hr hl hcl.symm hy₂ i hi,split_zero hm hr hl hcl.symm hy₀ i hi] at hh
  omega

theorem P_diff {m : ℕ} (hm : 2 ≤ m) {d : ℤ} (hd : d ≠ 0) :
    ((P m).filter fun x => x+d ∈ P m).card ≤ 160 := by
  classical
  let A := (range (s m)).filter fun a => ∃ x ∈ block m a, x+d ∈ P m
  let B := (range 10).image fun j => s m + j
  have ha : A.card ≤ 10 := by
    have hin : Set.InjOn (fun a : ℕ => a / m) ↑A := by
      intro a ha b hb he
      obtain ⟨ha,x,hx,hx'⟩ := mem_filter.mp ha
      obtain ⟨hb,y,hy,hy'⟩ := mem_filter.mp hb
      have hh := diff_same_class hm hd (mem_range.mp ha) (mem_range.mp hb) hx hx' hy hy'
      have h1 := Nat.mod_add_div a m
      have h2 := Nat.mod_add_div b m
      change a / m = b / m at he
      rw [he,hh] at h1
      omega
    rw [← card_image_of_injOn hin]
    apply le_trans _ (le_of_eq (card_range 10))
    refine card_le_card fun x hx => ?_
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    have hs := mem_range.mp (mem_filter.mp ha).1
    unfold s at hs
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr (by omega))
  have hb : B.card ≤ 10 := card_image_le.trans (le_of_eq (card_range _))
  have hc : (A ∪ B).card ≤ 20 := (card_union_le _ _).trans (by omega)
  have hs : ((P m).filter fun x => x+d ∈ P m) ⊆ (A ∪ B).biUnion (block m) := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
    refine mem_biUnion.mpr ⟨a,?_,hx⟩
    by_cases h : a < s m
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr h,x,hx,hx'⟩)
    have := mem_range.mp ha
    exact mem_union_right _ (mem_image.mpr ⟨a-s m,mem_range.mpr (by omega),by omega⟩)
  exact (card_le_card hs).trans ((card_biUnion_le_card_mul _ _ 8 (fun a _ =>
    (block_card hm a).le)).trans (by omega))

end GF03

namespace GF03
open Finset

private theorem shifted_quot (P R : ℤ) (hP : 0 < P) (S : Finset ℤ)
    (hS : 12 * ((S.card : ℤ) + 1) + 6 ≤ R) :
    ∃ H : ℤ → ℤ, ∀ x ∈ S, ∀ u v : ℤ, P * R ∣ v → |u-v| ≤ 4*P →
      H (x+u) = H x + v := by
  let Q := P * R
  have hQ : 0 < Q := mul_pos hP (by omega)
  let bad := fun x : ℤ => (Q - x % Q + 4*P) / (12*P)
  have hcard : (S.image bad).card < (Icc (1:ℤ) (S.card + 1)).card := by
    rw [Int.card_Icc]
    have := card_image_le (s := S) (f := bad)
    omega
  obtain ⟨t, ht, hbad⟩ := exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨ht₁,ht₂⟩ := mem_Icc.mp ht
  let c := 12*P*t
  have hc₁ : 12*P ≤ c := by unfold c; nlinarith
  have hc₂ : c + 6*P ≤ Q := by
    have h := mul_le_mul_of_nonneg_left (show 12*t+6 ≤ R by omega) hP.le
    unfold Q c
    linarith
  refine ⟨fun y => Q * ((y+c)/Q), ?_⟩
  intro x hx u v hv hd
  have hx₀ := Int.emod_nonneg x hQ.ne'
  have hx₁ := Int.emod_lt_of_pos x hQ
  have away : x % Q + c + 4*P < Q ∨ Q + 4*P ≤ x % Q + c := by
    by_contra h
    apply hbad
    apply mem_image.mpr
    refine ⟨x, hx, ?_⟩
    unfold bad
    exact ((Int.ediv_emod_unique (a := Q - x % Q + 4*P) (q := t)
      (r := Q - x % Q + 4*P - c) (show 0 < 12*P by omega)).mpr
      ⟨by unfold c; omega, by omega, by omega⟩).1
  obtain ⟨q, hq⟩ : ∃ q : ℤ, 4*P ≤ x+c-Q*q ∧ x+c-Q*q+4*P < Q := by
    have h := Int.emod_add_mul_ediv x Q
    rcases away with h | h
    · exact ⟨x/Q, by omega, by omega⟩
    · exact ⟨x/Q+1, by rw [mul_add, mul_one]; omega, by rw [mul_add, mul_one]; omega⟩
  obtain ⟨l,hl⟩ := hv
  change v = Q*l at hl
  obtain ⟨hd₁,hd₂⟩ := abs_le.mp hd
  have h₁ : (x+c)/Q = q :=
    ((Int.ediv_emod_unique (r := x+c-Q*q) hQ).mpr ⟨by omega, by omega, by omega⟩).1
  have h₂ : (x+u+c)/Q = q+l := by
    refine ((Int.ediv_emod_unique (r := x+c-Q*q+(u-v)) hQ).mpr ?_).1
    rw [mul_add]
    omega
  dsimp only
  rw [h₁,h₂,mul_add,hl]

private def idxPos (k i : ℕ) : Option (Fin k) → ℕ
  | none => 3*k+i
  | some l => i*k+l.val

private theorem coeff_bound {k : ℕ} (a : Leg k) (z : Option (Fin k)) :
    |legVec a z| ≤ 2 := by
  cases z with
  | none => rw [legVec, legSign]; split <;> norm_num
  | some l => rw [legVec]; split_ifs <;> norm_num

private theorem digit_repr (k i : ℕ) (a : Leg k) :
    legOff k i a = ∑ z : Option (Fin k), legVec a z * R k ^ idxPos k i z := by
  rw [Fintype.sum_option]
  rcases a with ⟨a,_|⟨b,l⟩⟩
  · simp [legOff,legVec,D,idxPos]
  · rw [sum_eq_single_of_mem l (mem_univ _)]
    · cases b <;> simp [legOff,legVec,D,e,idxPos,legSign]
    · intro y _ hy
      simp [legVec,Ne.symm hy]

private theorem idxPos_unique {k i j : ℕ} (hi : i < 3) (hj : j < 3)
    (x y : Option (Fin k)) (h : idxPos k i x = idxPos k j y) :
    i = j ∧ x = y := by
  have h₁ := Nat.mul_le_mul_right k hi
  have h₂ := Nat.mul_le_mul_right k hj
  rw [Nat.succ_mul] at h₁ h₂
  cases x <;> cases y <;> simp only [idxPos] at h
  · exact ⟨by omega,rfl⟩
  · omega
  · omega
  · rcases lt_trichotomy i j with hlt|heq|hgt
    · have := Nat.mul_le_mul_right k hlt
      rw [Nat.succ_mul] at this
      omega
    · subst j
      exact ⟨rfl,congrArg some (Fin.ext (by omega))⟩
    · have := Nat.mul_le_mul_right k hgt
      rw [Nat.succ_mul] at this
      omega

private theorem geom_digit (R : ℤ) (hR : 2 ≤ (R:ℤ)) (t : ℕ) :
    (∑ n ∈ range (t+1), 2*(R:ℤ)^n) ≤ 4*(R:ℤ)^t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [sum_range_succ,pow_succ]
    have hc := mul_le_mul_of_nonneg_left hR (show 0 ≤ (R:ℤ)^t by positivity)
    linarith

private def high {k : ℕ} (i : ℕ) (a : Leg k) (t : ℕ) :=
  ∑ z : Option (Fin k), if t ≤ idxPos k i z then legVec a z * (R k)^idxPos k i z else 0

private theorem high_dvd {k : ℕ} (i : ℕ) (a : Leg k) (t : ℕ) :
    (R k)^t ∣ high i a t := by
  unfold high
  apply Finset.dvd_sum
  intro z _
  split
  · next h => exact dvd_mul_of_dvd_right (pow_dvd_pow _ h) _
  · exact dvd_zero _

private theorem low_bound {k i : ℕ} (hR : 2 ≤ (R k)) (hi : i < 3)
    (a : Leg k) (t : ℕ) : |legOff k i a - high i a (t+1)| ≤ 4*(R k)^t := by
  let L := univ.filter fun z => idxPos k i z < t+1
  have hsub : L.image (idxPos k i) ⊆ range (t+1) := by
    intro n hn
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (mem_filter.mp hz).2
  have inj : Set.InjOn (idxPos k i) (L : Set (Option (Fin k))) :=
    fun x _ y _ h => (idxPos_unique hi hi x y h).2
  have hsum : legOff k i a - high i a (t+1) =
      ∑ z ∈ L, legVec a z * (R k)^idxPos k i z := by
    rw [digit_repr, high, ← sum_sub_distrib]
    unfold L
    rw [sum_filter]
    refine sum_congr rfl fun z _ => ?_
    by_cases h : t+1 ≤ idxPos k i z
    · simp only [h, not_lt.mpr h, ite_true, ite_false, sub_self]
    · simp only [h, lt_of_not_ge h, ite_true, ite_false, sub_zero]
  rw [hsum]
  calc
    _ ≤ ∑ z ∈ L, |legVec a z * (R k)^idxPos k i z| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ L.image (idxPos k i), 2*(R k)^n := by
      rw [sum_image inj]
      refine sum_le_sum fun z _ => ?_
      rw [abs_mul, abs_of_nonneg (show 0 ≤ (R k)^idxPos k i z by positivity)]
      exact mul_le_mul_of_nonneg_right (coeff_bound a z) (by positivity)
    _ ≤ ∑ n ∈ range (t+1), 2*(R k)^n :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ _ := geom_digit (R k) hR t

private theorem high_steps {k : ℕ} (hk : 2 ≤ k) (S : Finset ℤ)
    (hs : S.card ≤ 4*k+2) (t : ℕ) :
    ∃ H : ℤ → ℤ, ∀ x ∈ S, ∀ i < 3, ∀ a : Leg k,
      H (x + legOff k i a) = H x + high i a t := by
  have hr : 12 * ((S.card : ℤ) + 1) + 6 ≤ R k := by
    have hk' : 2 ≤ (k:ℤ) := by exact_mod_cast hk
    have hs' : (S.card:ℤ) ≤ 4*k+2 := by exact_mod_cast hs
    unfold R
    nlinarith
  have hR' : 2 ≤ (R k) := by omega
  cases t with
  | zero =>
    refine ⟨id, fun x _ i _ a => ?_⟩
    simp only [id_eq, digit_repr, high, Nat.zero_le, ite_true]
  | succ t =>
    have hp' : 0 < (R k)^t := pow_pos (by omega) _
    obtain ⟨H, hh⟩ := shifted_quot _ (R k) hp' S (by omega)
    refine ⟨H,fun x hx i hi a => hh x hx _ _ ?_ (low_bound hR' hi a t)⟩
    rw [← pow_succ]
    exact high_dvd _ _ _

private theorem high_diff {k : ℕ} (i : ℕ) (a : Leg k) (t : ℕ) :
    high i a t - high i a (t+1) =
      ∑ z : Option (Fin k), if idxPos k i z = t then legVec a z * (R k)^idxPos k i z else 0 := by
  unfold high
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  split_ifs <;> omega

private theorem digit_step {k i : ℕ} (hk : 2 ≤ k) (hi : i < 3)
    (S : Finset ℤ) (hs : S.card ≤ 4*k+2) (z : Option (Fin k)) :
    ∃ H : ℤ → ℤ, ∀ x ∈ S, ∀ j < 3, ∀ a : Leg k,
      H (x + legOff k j a) = H x +
        if j = i then legVec a z * (R k)^idxPos k i z else 0 := by
  obtain ⟨f, hf⟩ := high_steps hk S hs (idxPos k i z)
  obtain ⟨g, hg⟩ := high_steps hk S hs (idxPos k i z + 1)
  refine ⟨fun x => f x - g x, ?_⟩
  intro x hx j hj a
  dsimp only
  rw [hf x hx j hj a,hg x hx j hj a,add_sub_add_comm,high_diff]
  apply congrArg (f x - g x + ·)
  by_cases hji : j = i
  · subst j
    rw [sum_eq_single_of_mem z (mem_univ _),ite_eq_left rfl,ite_eq_left rfl]
    intro y _ hne
    exact ite_eq_right fun h => hne (idxPos_unique hi hi y z h).2
  · rw [ite_eq_right hji]
    refine sum_eq_zero fun y _ => ?_
    exact ite_eq_right fun h => hji (idxPos_unique hj hi y z h).1


theorem leg_project {m i : ℕ} (hm : 2 ≤ m) (hi : i < 3)
    (S : Finset ℤ) (hs : S.card ≤ 4*m+2) :
    ∃ π : ℤ → LegVec m, ∀ x ∈ S, ∀ j < 3, ∀ a : Leg m,
      π (x + legOff m j a) = π x + if j = i then legVec a else 0 := by
  choose f hf using digit_step hm hi S hs
  have hp : 0 < R m := by unfold R; positivity
  refine ⟨fun x z => f z x / ((R m)^idxPos m i z), ?_⟩
  intro x hx j hj a
  funext z
  simp only [Pi.add_apply,hf z x hx j hj a]
  by_cases h : j = i
  · rw [ite_eq_left h, ite_eq_left h, Int.add_mul_ediv_right _ _ (pow_ne_zero _ hp.ne')]
  · simp only [ite_eq_right h,add_zero,Pi.zero_apply]

end GF03

namespace GF03
open Finset

private theorem impingement {m : ℕ} (hm : 2 ≤ m)
    (x y : LegVec m) (h : y none ≤ x none)
    (v : Leg m) (hne : v ≠ (true,none))
    (hv : x + legVec (true,none) = y + legVec v) :
    x ≠ y ∧ ∃ t : Tip m, legScore t x = legScore t y := by
  have hh := congrFun hv none
  rcases v with ⟨_|_,w⟩
  · simp only [Pi.add_apply,legVec,legSign,Bool.false_eq_true,ite_false,ite_true] at hh
    omega
  cases w with
  | none => exact (hne rfl).elim
  | some w =>
    rcases w with ⟨b,l⟩
    have hx := congrFun hv (some l)
    constructor
    · intro he
      rw [he] at hx
      cases b <;> simp [legVec] at hx
    · obtain ⟨k,hk⟩ : ∃ k : Fin m, l ≠ k := by
        by_cases h0 : l.val = 0
        · exact ⟨⟨1, by omega⟩, by intro h'; have := congrArg Fin.val h'; simp at this; omega⟩
        · exact ⟨⟨0, by omega⟩, by intro h'; exact h0 (congrArg Fin.val h')⟩
      have hy := congrFun hv (some k)
      simp [legVec, hk] at hy
      simp [legVec] at hh
      exact ⟨(true,true,k),by simp [legScore,hh,hy]⟩

private theorem centre_different {m : ℕ} (a v : Leg m)
    (hne : v ≠ a) (ha : a.2 = none) : legVec v ≠ legVec a := by
  rcases a with ⟨b,_|w⟩
  · rcases v with ⟨c,_|⟨d,l⟩⟩
    · intro h
      have := congrFun h none
      cases b <;> cases c <;> simp_all [legVec,legSign]
    · intro h
      have := congrFun h (some l)
      cases d <;> simp [legVec] at this
  · exact (by simp at ha)

theorem leg_counting {m : ℕ} (hm : 2 ≤ m) (X : Finset ℤ) (O : Finset (LegVec m))
    (π : ℤ → LegVec m) (hx : X.Nonempty)
    (hcover : ∀ x ∈ X, ∀ v : Leg m, π x + legVec v ∈ O ∨
      ∃ y ∈ X, ∃ w : Leg m, w ≠ v ∧ π x + legVec v = π y + legVec w) :
    4*m+3 ≤ X.card + O.card := by
  classical
  have exposed (t : Tip m) (x : ℤ) (_h : x ∈ X)
      (hmax : ∀ y ∈ X, legScore t (π y) ≤ legScore t (π x))
      (y : ℤ) (hy : y ∈ X) (v : Leg m) (hne : v ≠ legMark t) :
      π x + legVec (legMark t) ≠ π y + legVec v := by
    intro he
    have hl := congrArg (legScore t) he
    rw [leg_score_add,leg_score_add,leg_score_max] at hl
    have := leg_score_lt t v hne
    have := hmax y hy
    omega
  have selected (t : Tip m) (x : ℤ) (h : x ∈ X)
      (hmax : ∀ y ∈ X, legScore t (π y) ≤ legScore t (π x)) :
      π x + legVec (legMark t) ∈ O := by
    rcases hcover x h (legMark t) with hhit | ⟨y,hy,v,hv,he⟩
    · exact hhit
    · exact (exposed t x h hmax y hy v hv he).elim
  choose a ha hmax using fun t : Tip m =>
    X.exists_max_image (fun x => legScore t (π x)) hx
  let f := fun t : Tip m => π (a t) + legVec (legMark t)
  let F := univ.image f
  have hf : F ⊆ O := by
    intro v hv
    obtain ⟨t,_,rfl⟩ := mem_image.mp hv
    exact selected t (a t) (ha t) (hmax t)
  have hinj : Function.Injective f := by
    intro t u he
    by_contra hne
    exact exposed t (a t) (ha t) (hmax t) (a u) (ha u) (legMark u)
      (fun h => hne (leg_mark_inj h.symm)) he
  have hfc : F.card = 4*m := by
    rw [show F = univ.image f from rfl, card_image_of_injective _ hinj,card_univ,tip_count]
  have offF (x : ℤ) (h : x ∈ X) (b : Bool) :
      π x + legVec (b,none) ∉ F := by
    intro hmem
    obtain ⟨t,_,he⟩ := mem_image.mp hmem
    exact exposed t (a t) (ha t) (hmax t) x h (b,none) (by simp [legMark]) he
  by_contra hc
  have hxo := card_le_card hf
  have hxcard := card_pos.mpr hx
  obtain ⟨x,hx',hmx⟩ := X.exists_max_image (fun x => π x none) hx
  by_cases hsmall : X.card ≤ 1
  · have hout (b : Bool) : π x + legVec (b,none) ∈ O := by
      rcases hcover x hx' (b,none) with h | ⟨y,hy,v,hv,he⟩
      · exact h
      · rw [card_le_one.mp hsmall y hy x hx'] at he
        exact (centre_different _ _ hv rfl (add_left_cancel he).symm).elim
    let A : Finset (LegVec m) := {π x + legVec (true,none),π x + legVec (false,none)}
    have hA : A.card = 2 := by
      apply card_pair
      intro he
      have hh := congrFun (add_left_cancel he) none
      norm_num [legVec,legSign] at hh
    have hi : A ⊆ O := by
      intro v hv
      rcases mem_insert.mp hv with rfl | hs
      · exact hout _
      · exact (mem_singleton.mp hs).symm ▸ hout false
    have hd : Disjoint A F := by
      apply disjoint_left.mpr
      intro v hv
      rcases mem_insert.mp hv with rfl | hs
      · exact offF x hx' true
      · rw [mem_singleton.mp hs]
        exact offF x hx' false
    have hcard := card_le_card (union_subset hi hf)
    rw [card_union_of_disjoint hd] at hcard
    omega
  have hsat : F = O := eq_of_subset_of_card_le hf (by omega)
  have unique (t : Tip m) (z : ℤ) (hz : z ∈ X)
      (hmz : ∀ y ∈ X, legScore t (π y) ≤ legScore t (π z)) : π (a t) = π z := by
    have h := selected t z hz hmz
    rw [← hsat] at h
    obtain ⟨u,_,he⟩ := mem_image.mp h
    have hut : u = t := by
      by_contra hne
      exact exposed t z hz hmz (a u) (ha u) (legMark u)
        (fun h' => hne (leg_mark_inj h')) he.symm
    subst u
    exact add_right_cancel he
  rcases hcover x hx' (true,none) with ho | ⟨y,hy,v,hv,he⟩
  · exact offF x hx' true (hsat.symm ▸ ho)
  obtain ⟨hxy,t,ht⟩ := impingement hm (π x) (π y) (hmx y hy) v hv he
  have hne : x ≠ y := fun h => hxy (congrArg π h)
  have hsub : ({x,y} : Finset ℤ) ⊆ X := insert_subset hx' (singleton_subset_iff.mpr hy)
  have hpair : ({x,y} : Finset ℤ) = X := eq_of_subset_of_card_le hsub (by rw [card_pair hne]; omega)
  have hh (z : ℤ) (hz : z ∈ X) : legScore t (π z) = legScore t (π x) := by
    rw [← hpair,mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl
    · rfl
    · exact ht.symm
  exact hxy ((unique t x hx' (fun z hz => (hh z hz).le)).symm.trans
    (unique t y hy (fun z hz => ((hh z hz).trans ht).le)))

end GF03

namespace GF03
open Finset

theorem leg_lower {m : ℕ} (hm : 2 ≤ m) (K : ℤ) (g : Fin 3 → (ℤ →₀ ℝ)) (u : ℤ →₀ ℝ)
    (hne : ∃ i, g i ≠ 0)
    (hrel : ∀ z : ℤ, (∑ i : Fin 3, action m i.val (g i) z) + u (z+K) = 0) :
    4*m+3 ≤ (∑ i : Fin 3, (g i).support.card) + u.support.card := by
  classical
  obtain ⟨i,hi⟩ := hne
  let X := (g i).support
  let I := (univ : Finset (Fin 3)).erase i
  let W := (I.biUnion fun j => (g j).support) ∪ (u.support.image fun z => z-K)
  have hx : X.Nonempty := Finsupp.support_nonempty_iff.mpr hi
  have hw : X.card + W.card ≤ (∑ j : Fin 3, (g j).support.card) + u.support.card := by
    have hh : W.card ≤ (∑ j ∈ I, (g j).support.card) + u.support.card :=
      (card_union_le _ _).trans (Nat.add_le_add card_biUnion_le card_image_le)
    have he : (∑ j ∈ I, (g j).support.card) + X.card = ∑ j : Fin 3, (g j).support.card :=
      sum_erase_add _ (fun j : Fin 3 => (g j).support.card) (mem_univ i)
    omega
  by_contra hsmall
  have hsz : (X ∪ W).card ≤ 4*m+2 := (card_union_le _ _).trans (by omega)
  obtain ⟨π,hπ⟩ := leg_project hm i.isLt _ hsz
  have stay (x : ℤ) (hx : x ∈ X) (v : Leg m) :
      π (x + legOff m i.val v) = π x + legVec v := by
    rw [hπ x (mem_union_left _ hx) i.val i.isLt v,ite_eq_left rfl]
  have silent (z : ℤ) (ho : π z ∉ W.image π) : action m i.val (g i) z = 0 := by
    have hu : u (z+K) = 0 := by
      by_contra h
      apply ho
      apply mem_image_of_mem
      exact mem_union_right _ (mem_image.mpr ⟨z+K,Finsupp.mem_support_iff.mpr h,by omega⟩)
    have h := hrel z
    rw [hu,add_zero,sum_eq_single_of_mem i (mem_univ _)] at h
    · exact h
    intro j _ hji
    rw [action_leg]
    refine sum_eq_zero fun v _ => mul_eq_zero_of_right _ ?_
    by_contra hn
    let y := z - legOff m j.val v
    have hy : y ∈ W := mem_union_left _ (mem_biUnion.mpr
      ⟨j,mem_erase.mpr ⟨hji,mem_univ _⟩,Finsupp.mem_support_iff.mpr hn⟩)
    have hh := hπ y (mem_union_right _ hy) j.val j.isLt v
    rw [ite_eq_right (fun h => hji (Fin.ext h)),add_zero,
      show y + legOff m j.val v = z by unfold y; omega] at hh
    exact ho (mem_image.mpr ⟨y,hy,hh.symm⟩)
  have hcover (x : ℤ) (hx : x ∈ X) (v : Leg m) :
      π x + legVec v ∈ W.image π ∨
      ∃ y ∈ X, ∃ w : Leg m, w ≠ v ∧ π x + legVec v = π y + legVec w := by
    by_cases ho : π x + legVec v ∈ W.image π
    · exact Or.inl ho
    right
    rw [← stay x hx v] at ho
    have h := silent _ ho
    rw [action_leg] at h
    by_contra hnone
    rw [sum_eq_single_of_mem v (mem_univ _)] at h
    · rw [add_sub_cancel_right] at h
      exact mul_ne_zero (leg_coef_ne _) (Finsupp.mem_support_iff.mp hx) h
    intro w _ hwv
    apply mul_eq_zero_of_right
    by_contra hn
    let y := x + legOff m i.val v - legOff m i.val w
    have hy : y ∈ X := Finsupp.mem_support_iff.mpr hn
    apply hnone
    refine ⟨y,hy,w,hwv,?_⟩
    rw [← stay x hx v, ← stay y hy w, show y + legOff m i.val w = x + legOff m i.val v by
      unfold y
      omega]
  have hl := leg_counting hm X (W.image π) π hx hcover
  have hW : (W.image π).card ≤ W.card := card_image_le
  omega

end GF03

namespace GF03
open Finset
noncomputable section

def legEval (m : ℕ) (K : ℤ) (g : Fin 4 → (ℤ →₀ ℝ)) (z : ℤ) : ℝ :=
  (∑ i : Fin 3, action m i.val (g i.castSucc) z) + g 3 (z+K)

private theorem leg_support (m : ℕ) (K : ℤ) (g : Fin 4 → (ℤ →₀ ℝ)) :
    ∃ A : Finset ℤ, ∀ z : ℤ, legEval m K g z ≠ 0 → z ∈ A := by
  let X := (univ : Finset (Fin 3)).biUnion fun i =>
    (univ : Finset (Leg m)).biUnion fun v =>
      (g i.castSucc).support.image fun x => x + legOff m i.val v
  refine ⟨X ∪ ((g 3).support.image fun x => x-K),?_⟩
  intro z hn
  by_cases h : g 3 (z+K) = 0
  · rw [legEval,h,add_zero] at hn
    obtain ⟨i,hi,hi'⟩ := exists_ne_zero_of_sum_ne_zero hn
    rw [action_leg] at hi'
    obtain ⟨v,hv,hv'⟩ := exists_ne_zero_of_sum_ne_zero hi'
    exact mem_union_left _ (mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr
      ⟨v,hv,mem_image.mpr ⟨z-legOff m i.val v,
        Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hv'),by omega⟩⟩⟩)
  exact mem_union_right _ (mem_image.mpr ⟨z+K,Finsupp.mem_support_iff.mpr h,by omega⟩)

theorem leg_equiv {m : ℕ} {K : ℤ} {S : Fin 4 → Finset ℕ}
    (hp : (S 3).Nonempty)
    (hcol : ∀ i : Fin 3, ∀ z : ℤ,
      ind ((S i.castSucc).image fun x : ℕ => (x:ℤ)) z =
        action m i.val (ind ((S 3).image fun x : ℕ => (x:ℤ))) (z-K))
    (g : Fin 4 → (ℤ →₀ ℝ)) :
    (∀ z : ℤ, (∑ i : Fin 4, ∑ x ∈ S i, (g i) (z-(x:ℤ))) = 0) ↔
      ∀ z : ℤ, legEval m K g z = 0 := by
  have hform (z : ℤ) :
      (∑ i : Fin 4, ∑ x ∈ S i, (g i) (z-(x:ℤ))) =
        ∑ p ∈ S 3, legEval m K g (z-(p:ℤ)-K) := by
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin 3, ∑ x ∈ S i.castSucc, g i.castSucc (z-(x:ℤ))) +
      (∑ x ∈ S 3, g 3 (z-(x:ℤ))) = _
    simp only [legEval,sub_add_cancel,sum_add_distrib]
    congr 1
    rw [sum_comm (s := S 3)]
    exact sum_congr rfl fun i _ => leg_column (hcol i) _ _
  constructor
  · intro hrel z
    by_contra hz
    obtain ⟨A,hA⟩ := leg_support m K g
    let B := A.filter fun y => legEval m K g y ≠ 0
    have hB : B.Nonempty := ⟨z,mem_filter.mpr ⟨hA z hz,hz⟩⟩
    let x := B.min' hB
    let p := (S 3).min' hp
    have he := hrel (x+p+K)
    rw [hform, sum_eq_single_of_mem p (min'_mem _ hp)] at he
    · rw [show x+p+K-(p:ℤ)-K=x by omega] at he
      exact (mem_filter.mp (min'_mem _ hB)).2 he
    intro q hq hqp
    by_contra hne
    have hx : x ≤ x+p+K-(q:ℤ)-K :=
      min'_le B _ (mem_filter.mpr ⟨hA _ hne,hne⟩)
    have hpq : p ≤ q := min'_le _ q hq
    omega
  · intro h z
    rw [hform]
    exact sum_eq_zero fun _ _ => h _

end
end GF03

namespace GF03
open Finset

private theorem leg_upper (m : ℕ) (K : ℤ) : ∃ g : Fin 4 → (ℤ →₀ ℝ),
    (∃ i, g i ≠ 0) ∧ (∑ i, (g i).support.card) ≤ 4*m+3 ∧
      ∀ z : ℤ, legEval m K g z = 0 := by
  let δ := Finsupp.single (0 : ℤ) (1 : ℝ)
  let Z := univ.image fun a : Leg m => K+legOff m 0 a
  let v := fun w : ℤ => -action m 0 δ (w-K)
  have hv (w : ℤ) (hw : v w ≠ 0) : w ∈ Z := by
    by_contra hz
    apply hw
    unfold v
    rw [action_leg, neg_eq_zero]
    refine sum_eq_zero fun a _ => mul_eq_zero_of_right _ ?_
    unfold δ
    rw [Finsupp.single_apply]
    exact ite_eq_right (fun h => hz (mem_image.mpr ⟨a,mem_univ _,by omega⟩))
  let φ := Finsupp.onFinset Z v hv
  have hφ : φ.support.card ≤ 4*m+2 := by
    have h : φ.support ⊆ Z := fun w hw => hv w (Finsupp.mem_support_iff.mp hw)
    exact (card_le_card h).trans (card_image_le.trans (by rw [card_univ,leg_count]))
  let g := fun i : Fin 4 => if i.val = 0 then δ else if i.val = 3 then φ else 0
  refine ⟨g,⟨0,?_⟩,?_,?_⟩
  · change δ ≠ 0
    exact Finsupp.single_ne_zero.mpr one_ne_zero
  · have hδ : δ.support.card ≤ 1 :=
      (card_le_card Finsupp.support_single_subset).trans (le_of_eq (card_singleton _))
    rw [Fin.sum_univ_four]
    change δ.support.card + (0 : ℤ →₀ ℝ).support.card + (0 : ℤ →₀ ℝ).support.card +
      φ.support.card ≤ _
    simp only [Finsupp.support_zero,card_empty]
    omega
  intro z
  rw [legEval, Fin.sum_univ_three]
  change action m 0 δ z + action m 1 (0 : ℤ →₀ ℝ) z + action m 2 (0 : ℤ →₀ ℝ) z +
    φ (z+K) = 0
  have hz (i : ℕ) : action m i (0 : ℤ →₀ ℝ) z = 0 := by simp [action_leg]
  rw [hz,hz,show φ (z+K) = v (z+K) from Finsupp.onFinset_apply]
  simp [v]

theorem relation_length {m : ℕ} (hm : 2 ≤ m) (S : Fin 4 → Finset ℕ) (K : ℤ)
    (hp : (S 3).Nonempty)
    (hcol : ∀ i : Fin 3, ∀ z : ℤ,
      ind ((S i.castSucc).image fun x : ℕ => (x:ℤ)) z =
        action m i.val (ind ((S 3).image fun x : ℕ => (x:ℤ))) (z-K))
    (b : ℕ) :
    (∃ g : Fin 4 → (ℤ →₀ ℝ), (∃ i, g i ≠ 0) ∧ (∑ i, (g i).support.card) ≤ b ∧
      ∀ z : ℤ, (∑ i : Fin 4, ∑ x ∈ S i, (g i) (z-(x:ℤ))) = 0) ↔ 4*m+3 ≤ b := by
  constructor
  · rintro ⟨g,hne,hb,hrel⟩
    have hh := (leg_equiv hp hcol g).mp hrel
    have hn : ∃ i : Fin 3, g i.castSucc ≠ 0 := by
      by_contra hn
      push Not at hn
      have h3 : g 3 = 0 := by
        ext x
        have h := hh (x-K)
        simp [legEval,hn,action_leg] at h
        exact h
      obtain ⟨i,hi⟩ := hne
      exact hi (Fin.lastCases (motive := fun j : Fin 4 => g j = 0) h3 hn i)
    rw [Fin.sum_univ_castSucc] at hb
    exact (leg_lower hm K (fun i => g i.castSucc) (g 3) hn hh).trans hb
  · intro hb
    obtain ⟨g,hne,hl,he⟩ := leg_upper m K
    exact ⟨g,hne,hl.trans hb,(leg_equiv hp hcol g).mpr he⟩

end GF03

namespace GF03
open Finset
noncomputable section

variable {m i j a a' : ℕ} {x b b' : ℤ}

lemma common_label (hm : 2 ≤ m) (hi : i < 4) (hj : j < 4)
    (hb : b ∈ signs) (hb' : b' ∈ signs) (hx : x ∈ sheet m i a b)
    (hy : x ∈ sheet m j a' b') : label m a = label m a' := by
  have h := (tag_sheet hm hj hb' hy (label m a)).symm.trans (tag_sheet hm hi hb hx _)
  rw [ite_eq_left rfl] at h
  exact tag_inj _ _ h

def skip (m t : ℕ) := 2 - (t - s m)

lemma skip_ne (m a : ℕ) : skip m (label m a) ≠ arm m a := by
  by_cases h : a < s m
  · simp [skip,label,arm,h]; omega
  simp only [skip,label,arm,h,ite_false]
  split_ifs <;> omega

lemma skip_read (hm : 2 ≤ m) (hi : i < 4) (hb : b ∈ signs) (hx : x ∈ sheet m i a b)
    (k : ℕ) (he : k = skip m (label m a)) :
    dig m (3*m+k) x = if k = i then b else 0 := by
  have hk : k < 4 := by unfold skip at he; omega
  rw [D_sheet_all hm hi hb hx k hk,ite_eq_right (he.symm ▸ skip_ne m a : k ≠ arm m a),zero_add]

private lemma exclude3 (k : ℕ) (hk : k ≤ 2) (x b d v : ℤ)
    (hb : b ∈ signs) (hd : d ∈ signs) (hv : v ∈ signs)
    (h0 : x = if k = 0 then b else 0)
    (h1 : x = if k = 1 then d else 0)
    (h2 : x = if k = 2 then v else 0) : False := by
  rw [mem_signs] at hb hd hv
  split_ifs at h0 h1 h2 <;> omega

private lemma W_read (hm : 2 ≤ m) (hi : i < 4) (hx : x ∈ W m i) :
    (∃ t, dig m (3*m+4+t) x = 1) ∧ ∀ t, dig m (3*m+4+t) x = 1 →
    ∀ k, k = skip m t → ∃ b ∈ signs, dig m (3*m+k) x = if k=i then b else 0 := by
  obtain ⟨a,_,hh⟩ := mem_biUnion.mp hx
  obtain ⟨b,hb,hy⟩ := mem_biUnion.mp hh
  refine ⟨⟨label m a,?_⟩,?_⟩
  · rw [tag_sheet hm hi hb hy,ite_eq_left rfl]
  · intro t ht k hk
    rw [tag_sheet hm hi hb hy] at ht
    obtain rfl := tag_inj _ _ ht
    exact ⟨b,hb,skip_read hm hi hb hy k hk⟩

private lemma notri_general (hm : 2 ≤ m) (i j l : ℕ) (hi : i = 0) (hj : j = 1) (hl : l = 2)
    (x : ℤ) (h0 : x ∈ W m i) (h1 : x ∈ W m j) (h2 : x ∈ W m l) : False := by
  obtain ⟨⟨t,ht⟩,e0⟩ := W_read (i:=i) hm (by omega) h0
  obtain ⟨k,hk⟩ : ∃ k, k = skip m t := ⟨_,rfl⟩
  obtain ⟨b,hb,hb'⟩ := e0 t ht k hk
  obtain ⟨d,hd,hd'⟩ := (W_read (i:=j) hm (by omega) h1).2 t ht k hk
  obtain ⟨v,hv,hv'⟩ := (W_read (i:=l) hm (by omega) h2).2 t ht k hk
  rw [hi] at hb'
  rw [hj] at hd'
  rw [hl] at hv'
  exact exclude3 k (hk.trans_le (Nat.sub_le _ _)) _ _ _ _ hb hd hv hb' hd' hv'

theorem notri (hm : 2 ≤ m) : ∀ x ∈ W m 0, x ∈ W m 1 → x ∉ W m 2 :=
  notri_general hm 0 1 2 rfl rfl rfl

lemma extra_arm (hm : 2 ≤ m) (ha : s m ≤ a) (ha' : a < s m + 10) (hi : arm m a < 3) :
    tag m (label m a) ∈ W m (arm m a) := by
  have h : orient m a = -1 := by
    simp only [orient,arm,not_lt.mpr ha,ite_false] at hi ⊢
    split_ifs at hi ⊢ <;> omega
  have hc : cls m a = 0 := by simp [cls,not_lt.mpr ha]
  have hv := Y_tip hm (show 0 < m by omega) hi (show (1:ℤ) ∈ signs by simp)
  refine mem_biUnion.mpr ⟨a,mem_range.mpr ha',mem_biUnion.mpr ⟨1,by simp,?_⟩⟩
  rw [sheet,hc]
  refine mem_image.mpr ⟨_,hv,?_⟩
  rw [center,ite_eq_right (not_lt.mpr ha),offset,ite_eq_right (not_lt.mpr ha),
    ite_eq_right hi.ne,h,u]
  ring

lemma extra_slot (hm : 2 ≤ m) (r : ℕ) (hr : r < 10)
    (hi : arm m (s m+r) < 3) :
    tag m (s m+r/4) ∈ W m (arm m (s m+r)) := by
  simpa only [label,not_lt.mpr (Nat.le_add_right (s m) r),ite_false,
    Nat.add_sub_cancel_left] using extra_arm hm (Nat.le_add_right _ _) (by omega) hi

lemma contact_slot (hm : 2 ≤ m) (r q i : ℕ) (hr : r < 10)
    (hi : i < 3) (he : arm m (s m+r) = i) (hq : s m+r/4 = q) :
    tag m q ∈ W m i := by
  have h := extra_slot hm r hr (he.trans_lt hi)
  rw [he,hq] at h
  exact h

theorem contact01 (hm : 2 ≤ m) : tag m (s m) ∈ W m 0 ∩ W m 1 :=
  mem_inter.mpr ⟨contact_slot hm 0 _ 0 (by decide) (by decide) (by simp [arm]) (by omega),
    contact_slot hm 1 _ 1 (by decide) (by decide) (by simp [arm]) (by omega)⟩

theorem contact02 (hm : 2 ≤ m) : tag m (s m+1) ∈ W m 0 ∩ W m 2 :=
  mem_inter.mpr ⟨contact_slot hm 4 _ 0 (by decide) (by decide) (by simp [arm]) (by omega),
    contact_slot hm 5 _ 2 (by decide) (by decide) (by simp [arm]) (by omega)⟩

theorem contact12 (hm : 2 ≤ m) : tag m (s m+2) ∈ W m 1 ∩ W m 2 :=
  mem_inter.mpr ⟨contact_slot hm 8 _ 1 (by decide) (by decide) (by simp [arm]) (by omega),
    contact_slot hm 9 _ 2 (by decide) (by decide) (by simp [arm]) (by omega)⟩

theorem tag_ne (hm : 2 ≤ m) : tag m (s m) ≠ tag m (s m+1) := by
  intro h
  have hu := congrArg (dig m (3*m+4+s m)) h
  rw [dig_tag hm,dig_tag hm,ite_eq_left rfl,ite_eq_right
    (by omega : 3*m+4+s m ≠ 3*m+4+(s m+1))] at hu
  omega

end
end GF03

namespace GF03
open Finset
noncomputable section
variable {m a a' : ℕ} {x b : ℤ}

lemma bounds_u (hm : 2 ≤ m) (hx : x ∈ X m 0) : -u m ≤ x ∧ x ≤ u m := by
  have h := radix_pos hm
  have hs (i : ℕ) (b : ℤ) (hb : b ∈ signs) :
      -e m i 0 ≤ b*e m i 0 ∧ b*e m i 0 ≤ e m i 0 := by
    have hp : 0 < e m i 0 := pow_pos h _
    rcases mem_signs.mp hb with rfl|rfl <;> omega
  obtain ⟨⟨a,b,c⟩,hv,rfl⟩ := mem_image.mp hx
  simp only [mem_product] at hv
  have h0 := hs 0 a hv.1
  have h1 := hs 1 b hv.2.1
  have h2 := hs 2 c hv.2.2
  simp only [corner,u,one_mul]
  omega

lemma sheet_three {v : ℤ} (ha : arm m a = 3) (ho : orient m a = -b)
    (hv : v ∈ X m 0) :
    tag m (label m a) - b*u m + v ∈ sheet m 3 a b := by
  have hk : ¬ a < s m := by intro h; simp [arm,h] at ha
  rw [sheet,Y,ite_eq_left rfl,cls,ite_eq_right hk]
  refine mem_image.mpr ⟨v,hv,?_⟩
  rw [center,ite_eq_right hk,offset,ite_eq_right hk,ha,ite_eq_left rfl,ho]
  ring

lemma touch_pm (m r : ℕ) (hr : r ≤ 1) : tag m (s m+r) ∈ plus m ∩ minus m := by
  have hh (k : ℕ) (hk : k = 2 ∨ k = 3) :
      arm m (s m+4*r+k) = 3 ∧ label m (s m+4*r+k) = s m+r ∧
      orient m (s m+4*r+k) = (if k=2 then -1 else 1) := by
    simp only [arm,label,orient]
    split_ifs <;> omega
  have hp := hh 2 (by omega)
  have hn := hh 3 (by omega)
  rw [plus_eq,minus_eq]
  refine mem_inter.mpr ⟨mem_biUnion.mpr ⟨s m+4*r+2,mem_range.mpr (by omega),?_⟩,
    mem_biUnion.mpr ⟨s m+4*r+3,mem_range.mpr (by omega),?_⟩⟩
  · have h := sheet_three (b:=1) hp.1 (by simp [hp.2.2]) (mem_u m)
    simpa only [hp.2.1,one_mul,sub_add_cancel] using h
  · have h := sheet_three (b:=-1) hn.1 (by simp [hn.2.2]) (rc_X (mem_u m))
    simpa only [hn.2.1,neg_one_mul,sub_add_cancel] using h

lemma ends_pm (hm : 2 ≤ m) (ha : a < s m + 10)
    (hx : x ∈ sheet m 3 a 1) (hy : x ∈ sheet m 3 a' (-1)) :
    x = tag m (s m) ∨ x = tag m (s m+1) := by
  have hl := common_label hm (by decide) (by decide) (by simp) (by simp) hx hy
  have h1 := D_sheet_all hm (by decide) (by simp) hx 3 (by decide)
  have h2 := D_sheet_all hm (by decide) (by simp) hy 3 (by decide)
  rw [ite_eq_left rfl] at h1 h2
  have key : arm m a = 3 ∧ arm m a' = 3 ∧ orient m a = -1 ∧ orient m a' = 1 := by
    have hq (j : ℕ) : -1 ≤ orient m j ∧ orient m j ≤ 1 := by unfold orient; split_ifs <;> omega
    have hr := hq a
    have hs := hq a'
    split_ifs at h1 h2 <;> omega
  obtain ⟨ha1,ha2,ho1,ho2⟩ := key
  have hn : ¬a < s m := by intro h; simp [arm,h] at ha1
  have hn' : ¬a' < s m := by intro h; simp [arm,h] at ha2
  have hz : label m a = s m ∨ label m a = s m+1 := by
    simp only [label,arm,orient,ite_eq_right hn] at ha1 ho1 ⊢
    split_ifs at ha1 ho1 <;> omega
  rw [sheet,Y,ite_eq_left rfl,cls,ite_eq_right hn] at hx
  rw [sheet,Y,ite_eq_left rfl,cls,ite_eq_right hn'] at hy
  obtain ⟨v,hv,ev⟩ := mem_image.mp hx
  obtain ⟨w,hw,ew⟩ := mem_image.mp hy
  rw [center,ite_eq_right hn,offset,ite_eq_right hn,ha1,ite_eq_left rfl,ho1] at ev
  rw [center,ite_eq_right hn',offset,ite_eq_right hn',ha2,ite_eq_left rfl,ho2,←hl] at ew
  have hu := bounds_u hm hv
  have hu' := bounds_u hm hw
  have he : x = tag m (label m a) := by omega
  rw [he]
  rcases hz with h|h
  · exact Or.inl (congrArg (tag m) h)
  · exact Or.inr (congrArg (tag m) h)

theorem inter_pm (hm : 2 ≤ m) : plus m ∩ minus m = {tag m (s m), tag m (s m+1)} := by
  apply Subset.antisymm
  · intro x hx
    rw [plus_eq,minus_eq] at hx
    obtain ⟨h0,h1⟩ := mem_inter.mp hx
    obtain ⟨a,ha,hx⟩ := mem_biUnion.mp h0
    obtain ⟨a',_,hy⟩ := mem_biUnion.mp h1
    rw [mem_insert,mem_singleton]
    exact ends_pm hm (mem_range.mp ha) hx hy
  · exact insert_subset (touch_pm m 0 (by decide)) (singleton_subset_iff.mpr (touch_pm m 1 (by decide)))

end
end GF03

theorem Conjectures.TriangleLogSaving.Gf03 : (open scoped Classical in
∀ m : ℕ, 2 ≤ m → ∃ n : ℕ, ∃ P Q E B : Finset ℕ, P ∪ Q ∪ E ⊆ Finset.Icc 0 n ∧
 P.Nonempty ∧ Disjoint P Q ∧ Disjoint (P ∪ Q) E ∧ (∃ s : ℤ, s ≠ 0 ∧ ∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) ∧
(∀ d : ℕ, 0 < d → (P.filter fun p => p+d ∈ P).card ≤ 160) ∧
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
let val := fun w : ℕ → ℝ => ∑ x ∈ E ∩ B, w x
let legal := fun W : Finset ℕ => W ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ W, M d x = 0
let one := fun (W : Finset ℕ) (x : ℕ) => if x ∈ W then (1:ℝ) else 0
let cv := fun (C : Finset ℤ) (f g : ℤ → ℝ) (z : ℤ) => ∑ j ∈ C, f j * g (z-j)
let ind := fun (A : Finset ℤ) (z : ℤ) => if z ∈ A then (1:ℝ) else 0
let Pz := P.image (fun x => (x:ℤ))
let Ez := E.image (fun x => (x:ℤ))
let ext := fun (w : ℕ → ℝ) (z : ℤ) => if z ∈ Ez then w z.toNat else 0
let rep := fun (w : ℕ → ℝ) (C : Finset ℤ) (f : ℤ → ℝ) =>
 ∀ z : ℤ, ext w z = cv C f (ind Pz) z
let tr := fun j : ℤ => ∀ p ∈ Pz, p+j ∈ Ez
let pair := fun w : ℕ → ℝ =>
 ∃ j k : ℤ, j ≠ k ∧ tr j ∧ tr k ∧ (∀ l : ℤ, tr l → l = j ∨ l = k) ∧
   ((Pz.image (fun x => x+j)) ∩ (Pz.image (fun x => x+k))).card = 2 ∧
   ∀ z : ℤ, 2 * ext w z = ind Pz (z-j) + ind Pz (z-k)
let fam := E.powerset.filter fun W => W.Nonempty ∧ legal W
let cost := fun (S : Fin 4 → Finset ℕ) (b : ℕ) =>
 ∃ g : Fin 4 → (ℤ →₀ ℝ), (∃ i, g i ≠ 0) ∧ (∑ i, (g i).support.card) ≤ b ∧
   ∀ z : ℤ, (∑ i : Fin 4, ∑ x ∈ S i, (g i) (z-(x:ℤ))) = 0
let tables := fun (S : Fin 4 → Finset ℕ) =>
 S 3 = P ∧ S 0 ∈ fam ∧ S 1 ∈ fam ∧ S 2 ∈ fam ∧ S 0 ≠ S 1 ∧ S 1 ≠ S 2 ∧ S 0 ≠ S 2
let r : ℝ := P.card
P.card = 8*(11+9*m) ∧
∃ f t i : ℝ, opt E f t i ∧ r ≤ 50*(f-t) ∧ r ≤ 50*(t-i) ∧ 2*t = 3*i ∧
(∃ w, valid w ∧ val w = f ∧ pair w ∧
   ∀ u, valid u → val u = f → ∀ x ∈ E, u x = w x) ∧
 fam.card = 3 ∧ (∀ W ∈ fam, ∃ C a, rep (one W) C a) ∧
(∀ W ∈ fam, ∀ p ∈ P, ∃ X Y : Finset ℕ, X ⊆ P ∧ p ∈ X ∧ X.card = 8 ∧ Y ⊆ W ∧
  ∀ z : ℤ, (∑ x ∈ X, ind (W.image (fun y => (y:ℤ))) (z-x)) =
           ∑ y ∈ Y, ind Pz (z-y)) ∧
∃ S, tables S ∧ ∀ b : ℕ, cost S b ↔ 4*m+3 ≤ b) := by
  intro m hm
  have H : GF03.ContactData m := ⟨GF03.inter_pm hm, GF03.contact01 hm,
    GF03.contact02 hm, GF03.contact12 hm, GF03.notri hm, GF03.tag_ne hm⟩
  obtain ⟨G⟩ := GF03.mkBoard m
  obtain ⟨B,h⟩ := G.mk_lp hm H
  have hp := G.pne hm
  refine ⟨G.nn,G.pp,G.qq,G.ee,B,G.subsetAll,hp,G.pqDis,G.eDis,G.shiftQ,
    G.diffBound (fun _ hd => GF03.P_diff hm hd),?_⟩
  have hcard : (GF03.plus m ∩ GF03.minus m).card = 2 := by
    rw [H.inter_pm, Finset.card_pair H.tag_ne]
  have hpair := G.pairWitness hm (fun _ hz => GF03.only_pm hm hz) hcard
  obtain ⟨h1,h2⟩ := G.margins hm
  simp only [GCfive.rawZImage]
  refine ⟨G.pcard.trans (GF03.P_card hm),_,_,_,h.optimal,h1,h2,by ring,
    ⟨_,h.best.1,h.best.2,hpair,h.unique⟩,h.card,?_,?_,?_⟩
  · intro A hA
    obtain ⟨i,rfl⟩ := (h.mem A).mp hA
    exact G.repWitness i (GF03.W_action hm i.isLt)
  · intro A hA
    obtain ⟨i,rfl⟩ := (h.mem A).mp hA
    exact G.localWitness hm i (GF03.W_action hm i.isLt) (GF03.local_action hm i.isLt)
  · let S : Fin 4 → Finset ℕ := ![G.ww 0,G.ww 1,G.ww 2,G.pp]
    have hw (i : Fin 3) : S i.castSucc = G.ww i := by fin_cases i <;> rfl
    refine ⟨S,⟨rfl,h.table 0,h.table 1,h.table 2,
      fun e => (by decide : (0:Fin 3) ≠ 1) (h.inj e),
      fun e => (by decide : (1:Fin 3) ≠ 2) (h.inj e),
      fun e => (by decide : (0:Fin 3) ≠ 2) (h.inj e)⟩,?_⟩
    refine GF03.relation_length hm S (G.k:ℤ) hp ?_
    intro i z
    rw [hw]
    exact G.col i (GF03.W_action hm i.isLt) z
