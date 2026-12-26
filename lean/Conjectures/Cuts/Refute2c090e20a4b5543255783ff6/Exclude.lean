import Mathlib
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.NoDouble

namespace OA09Fix
open Finset
abbrev Hyp := ℕ × ℕ × ℕ × Bool

def Means (r : ℕ → Finset ℕ) (t : Hyp) : Prop :=
  share r t.1 t.2.1 t.2.2.1 ↔ t.2.2.2 = true

/- Each unfixed row containing x has an owner in active x.
   There is at most one such row per owner. -/
def active (x : ℕ) : Finset ℕ :=
  ((KAO.pts x).filter fun i => 28 ≤ i ∧ 2 < (KAO.r i).card).image KAO.owner
def pars (x : ℕ) := (KAO.pts x).filter fun i => i < 28

def accepts (t : Hyp) (p x y : ℕ) (v : Bool) : Bool :=
  decide (t.1 = p → (t.2.1 = x ∧ t.2.2.1 = y) ∨
    (t.2.1 = y ∧ t.2.2.1 = x) → t.2.2.2 = v)

def allows (l : List Hyp) (p x y : ℕ) (v : Bool) : Bool :=
  (if v then decide (p ∈ active y ∧
    (x = y ∨ ∀ q ∈ pars x, q = p ∨ q ∉ pars y)) else decide (x ≠ y)) &&
    l.all fun t => accepts t p x y v

/- An oriented witness containing x but not y has just two
   possible patterns on the four points, 1000 and 1011. -/
def possible (l : List Hyp) (p x y z w : ℕ) : Bool :=
  allows l p x y false &&
    ((allows l p x z false && allows l p x w false) ||
     (decide (y ≠ z ∧ y ≠ w) && allows l p x z true && allows l p x w true))

def fixedRows (x y z w : ℕ) : Finset ℕ :=
  (KAO.pts x).filter fun i =>
    (i < 28 ∨ (KAO.r i).card = 2) ∧ i ∉ KAO.pts y ∧ (i ∈ KAO.pts z ↔ i ∈ KAO.pts w)

def budget (l : List Hyp) (x y z w : ℕ) :=
  (fixedRows x y z w).card + ∑ p ∈ active x, if possible l p x y z w then 1 else 0

def small (l : List Hyp) (x y z w : ℕ) : Bool :=
  decide (x < y ∧ y < 171 ∧ z < w ∧ w < 171 ∧ (x ≠ z ∨ y ≠ w) ∧
    budget l x y z w + budget l y x z w < 2)

variable {r : ℕ → Finset ℕ} {x y z w p q i : ℕ} {l : List Hyp}

lemma pts_iff (hx : x ∈ D) : i ∈ KAO.pts x ↔ i ∈ I ∧ x ∈ KAO.r i := by
  rw [←KAO.ptsOK x hx,mem_filter]

lemma pars_iff (hx : x ∈ D) : p ∈ pars x ↔ p ∈ P ∧ x ∈ KAO.r p := by
  rw [pars,mem_filter,pts_iff hx]
  exact ⟨fun h => ⟨mem_range.mpr h.2,h.1.2⟩,
    fun h => ⟨⟨pI h.1,h.2⟩,mem_range.mp h.1⟩⟩

lemma active_of (h : Laws r) (hp : p ∈ P) (hx : x ∈ D) (hi : i ∈ mov p)
    (hxi : x ∈ r i) : p ∈ active x := by
  have h0 : x ∈ (mov p).biUnion r := mem_biUnion.mpr ⟨i,hi,hxi⟩
  rw [h.unions p hp] at h0
  obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp h0
  obtain ⟨hj,e,hc⟩ := mem_filter.mp hj
  exact mem_image.mpr ⟨j,mem_filter.mpr
    ⟨(pts_iff hx).mpr ⟨kI hj,hxj⟩,(mem_Ico.mp hj).1,hc⟩,e⟩

lemma share_swap : share r p x y ↔ share r p y x := by
  unfold share
  exact exists_congr fun _ => and_congr_right fun _ => and_comm

lemma accepts_ok (hl : ∀ t ∈ l, Means r t)
    {v : Bool} (hs : share r p x y ↔ v = true) :
    (l.all fun t => accepts t p x y v) = true := by
  rw [List.all_eq_true]
  rintro ⟨p',x',y',b⟩ ht
  have ht' := hl _ ht
  change share r p' x' y' ↔ b = true at ht'
  change decide (p' = p → (x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x) → b = v) = true
  rw [decide_eq_true_eq]
  rintro rfl (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact Bool.eq_iff_iff.mpr (ht'.symm.trans hs)
  · exact Bool.eq_iff_iff.mpr (ht'.symm.trans (share_swap.trans hs))

lemma allows_no (h : Laws r) (hl : ∀ t ∈ l, Means r t)
    (hi : i ∈ mov p) (hxi : x ∈ r i) (hyi : y ∉ r i) :
    allows l p x y false = true := by
  simp only [allows,Bool.false_eq_true,ite_false,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨fun he => hyi (he ▸ hxi),accepts_ok hl ?_⟩
  constructor
  · rintro ⟨j,hj,hxj,hyj⟩
    obtain ⟨hi,hi',_⟩ := mem_filter.mp hi
    obtain ⟨hj,hj',_⟩ := mem_filter.mp hj
    have e := h.eqchild hj hi (hj'.trans hi'.symm) hxj hxi
    exact (hyi (e ▸ hyj)).elim
  · intro hf
    contradiction

lemma allows_yes (h : Laws r) (hl : ∀ t ∈ l, Means r t)
    (hp : p ∈ P) (hx : x ∈ D) (hy : y ∈ D)
    (hi : i ∈ mov p) (hxi : x ∈ r i) (hyi : y ∈ r i) :
    allows l p x y true = true := by
  have hs : share r p x y := ⟨i,hi,hxi,hyi⟩
  have compat : x = y ∨ ∀ q ∈ pars x, q = p ∨ q ∉ pars y := by
    by_cases hxy : x = y
    · exact .inl hxy
    right
    intro q hqx
    by_cases hq : q = p
    · exact .inl hq
    right
    intro hqy
    obtain ⟨hq',hxq⟩ := (pars_iff hx).mp hqx
    obtain ⟨_,hyq⟩ := (pars_iff hy).mp hqy
    exact noDouble h hp hq' (Ne.symm hq) hxy hxq hyq hs
  have hok := accepts_ok hl (show share r p x y ↔ true = true from
    ⟨fun _ => rfl,fun _ => hs⟩)
  simp only [allows,ite_true,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨active_of h hp hy hi hyi,compat⟩,hok⟩


abbrev dir (U : Finset ℕ) (x y z w : ℕ) :=
  x ∈ U ∧ y ∉ U ∧ (z ∈ U ↔ w ∈ U)

lemma possible_of (h : Laws r) (hl : ∀ t ∈ l, Means r t)
    (hp : p ∈ P) (hx : x ∈ D) (hz : z ∈ D) (hw : w ∈ D)
    (hi : i ∈ mov p) (he : dir (r i) x y z w) :
    possible l p x y z w = true := by
  obtain ⟨hxi,hyi,he⟩ := he
  simp only [possible,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  refine ⟨allows_no h hl hi hxi hyi,?_⟩
  by_cases hzi : z ∈ r i
  · have hwi := he.mp hzi
    refine .inr ⟨⟨⟨?_,?_⟩,allows_yes h hl hp hx hz hi hxi hzi⟩,
      allows_yes h hl hp hx hw hi hxi hwi⟩
    · exact fun e => hyi (e.symm ▸ hzi)
    · exact fun e => hyi (e.symm ▸ hwi)
  · exact .inl ⟨allows_no h hl hi hxi hzi,allows_no h hl hi hxi (fun hw => hzi (he.mpr hw))⟩

lemma owner_bound (h : Laws r) (hl : ∀ t ∈ l, Means r t)
    (hx : x ∈ D) (hz : z ∈ D) (hw : w ∈ D) (p : ℕ) :
    ((mov p).filter fun i => dir (r i) x y z w).card ≤
      if possible l p x y z w then 1 else 0 := by
  have unique : ((mov p).filter fun i => dir (r i) x y z w).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,hxi,_⟩ := mem_filter.mp hi
    obtain ⟨hj,hxj,_⟩ := mem_filter.mp hj
    obtain ⟨hi,hi',_⟩ := mem_filter.mp hi
    obtain ⟨hj,hj',_⟩ := mem_filter.mp hj
    exact h.eqchild hi hj (hi'.trans hj'.symm) hxi hxj
  by_cases hn : ((mov p).filter fun i => dir (r i) x y z w).Nonempty
  · obtain ⟨i,hi⟩ := hn
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have hp : p ∈ P := (mem_filter.mp hi).2.1 ▸ (child (mem_filter.mp hi).1).1
    rw [ite_eq_left (possible_of h hl hp hx hz hw hi he)]
    exact unique
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
    exact Nat.zero_le _

lemma direction_bound (h : Laws r) (hl : ∀ t ∈ l, Means r t)
    (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hw : w ∈ D) :
    ((I.image r).filter fun U => dir U x y z w).card ≤ budget l x y z w := by
  let hits (p : ℕ) := (mov p).filter fun i => dir (r i) x y z w
  have sub : ((I.image r).filter fun U => dir U x y z w) ⊆
      (fixedRows x y z w ∪ (active x).biUnion hits).image r := by
    intro U hU
    obtain ⟨hU,he⟩ := mem_filter.mp hU
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hU
    refine mem_image.mpr ⟨i,mem_union.mpr ?_,rfl⟩
    by_cases hf : i ∈ P ∨ (KAO.r i).card = 2
    · left
      rw [h.fixed i hi hf] at he
      obtain ⟨hxi,hyi,he⟩ := he
      refine mem_filter.mpr ⟨(pts_iff hx).mpr ⟨hi,hxi⟩,hf.imp_left mem_range.mp,?_,?_⟩
      · exact fun v => hyi ((pts_iff hy).mp v).2
      · simp only [pts_iff hz,pts_iff hw,hi,true_and,he]
    · right
      have hk := (splitRow hi).resolve_left (fun he => hf (.inl he))
      have hn : 2 < (KAO.r i).card :=
        lt_of_le_of_ne (child hk).2.2.1 (fun he => hf (.inr he.symm))
      have hm : i ∈ mov (KAO.owner i) := mem_filter.mpr ⟨hk,rfl,hn⟩
      exact mem_biUnion.mpr ⟨KAO.owner i,active_of h (child hk).1 hx hm he.1,
        mem_filter.mpr ⟨hm,he⟩⟩
  refine (card_le_card sub).trans (card_image_le.trans ((card_union_le _ _).trans ?_))
  exact Nat.add_le_add_left (card_biUnion_le.trans
    (sum_le_sum fun p _ => owner_bound h hl hx hz hw p)) _


private lemma firstSep {A B C : Prop} (h : B ↔ ¬ A) (g : B ↔ ¬ C) :
    (A ↔ ¬ B) ∧ ¬ (A ↔ ¬ C) := by tauto

private lemma secondSep {A B C : Prop} (h : A ↔ ¬ B) (g : A ↔ ¬ C) :
    (A ↔ ¬ B) ∧ ¬ (B ↔ ¬ C) := by tauto

private lemma thirdSep {A B C : Prop} (h : B ↔ ¬ A) (g : B ↔ ¬ C) :
    (A ↔ ¬ B) ∧ ¬ (C ↔ ¬ A) := by tauto

private lemma fourthSep {A B C : Prop} (h : A ↔ ¬ B) (g : A ↔ ¬ C) :
    (A ↔ ¬ B) ∧ ¬ (C ↔ ¬ B) := by tauto

private lemma orientSep {A B C E : Prop} (h : A ↔ ¬ B) (g : ¬ (C ↔ ¬ E)) :
    (A ∧ ¬ B ∧ (C ↔ E)) ∨ (B ∧ ¬ A ∧ (C ↔ E)) := by tauto

/- Sharing a point between the two test pairs reduces the required
   inequality to the corresponding three-point test. -/
lemma test_lower (h : Laws r)
    (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hw : w ∈ D)
    (hxy : x < y) (hzw : z < w) (hne : x ≠ z ∨ y ≠ w) :
    2 ≤ ((I.image r).filter fun U => sep U x y ∧ ¬ sep U z w).card := by
  by_cases e : x = z
  · subst z
    refine (h.triple y hy x hx w hw (by omega) (by omega) (by omega)).trans
      (card_le_card ?_)
    intro U hU
    obtain ⟨hU,ha,hb⟩ := mem_filter.mp hU
    refine mem_filter.mpr ⟨hU,?_⟩
    exact firstSep ha hb
  by_cases f : y = z
  · subst z
    refine (h.triple x hx y hy w hw (by omega) (by omega) (by omega)).trans
      (card_le_card ?_)
    intro U hU
    obtain ⟨hU,ha,hb⟩ := mem_filter.mp hU
    refine mem_filter.mpr ⟨hU,?_⟩
    exact secondSep ha hb
  by_cases g : w = x
  · subst w
    refine (h.triple y hy x hx z hz (by omega) (by omega) (by omega)).trans
      (card_le_card ?_)
    intro U hU
    obtain ⟨hU,ha,hb⟩ := mem_filter.mp hU
    refine mem_filter.mpr ⟨hU,?_⟩
    exact thirdSep ha hb
  by_cases j : w = y
  · subst w
    refine (h.triple x hx y hy z hz (by omega) (by omega) (by omega)).trans
      (card_le_card ?_)
    intro U hU
    obtain ⟨hU,ha,hb⟩ := mem_filter.mp hU
    refine mem_filter.mpr ⟨hU,?_⟩
    exact fourthSep ha hb
  exact h.quad x hx y hy z hz w hw hxy.ne e f g j hzw.ne'

lemma exclude (h : Laws r) (hs : small l x y z w = true) :
    ¬ ∀ t ∈ l, Means r t := by
  intro hl
  unfold small at hs
  obtain ⟨hxy,hy,hzw,hw,hne,hs⟩ := of_decide_eq_true hs
  have hx : x ∈ D := mem_range.mpr (hxy.trans hy)
  have hz : z ∈ D := mem_range.mpr (hzw.trans hw)
  have hy : y ∈ D := mem_range.mpr hy
  have hw : w ∈ D := mem_range.mpr hw
  have sub : ((I.image r).filter fun U => sep U x y ∧ ¬ sep U z w) ⊆
      ((I.image r).filter fun U => dir U x y z w) ∪
      ((I.image r).filter fun U => dir U y x z w) := by
    intro U hU
    obtain ⟨hU,ha,hb⟩ := mem_filter.mp hU
    simp only [mem_union,mem_filter,hU,true_and]
    exact orientSep ha hb
  exact hs.not_ge ((test_lower h hx hy hz hw hxy hzw hne).trans ((card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add
      (direction_bound h hl hx hy hz hw) (direction_bound h hl hy hx hz hw)))))

end OA09Fix
