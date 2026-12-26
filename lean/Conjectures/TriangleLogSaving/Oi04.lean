import Mathlib
import Conjectures.TriangleLogSaving.Oi01
import Conjectures.TriangleLogSaving.Oi05

/- The table is JG13. Use the OI01 wide-cut classification and clique bound,
   OI05 parity and separation, and adapt the five-point argument of OI03.
   A signed integer vector separates every missing row from the retained span. -/
namespace RestoreRows
open Finset Orchard
noncomputable section

def sep (U : Finset ℕ) (x y : ℕ) := x ∈ U ↔ y ∉ U
open scoped Classical in
def lone (W : Finset ℕ) :=
  ∃ x ∈ D, ∃ y ∈ D, ∃ z ∈ D, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    (B.filter fun U => sep U x y ∧ sep U x z).card = 1 ∧
    ∀ U ∈ pool, Even (U ∩ W).card → sep U x y → sep U x z → spanTest keep U

lemma lostI : lost ⊆ I := by decide
lemma PK : P ⊆ keep := by decide
lemma keepI : keep ⊆ I := sdiff_subset

def packed : ℕ := 0x7a12082ae77a1207f3d7717599c41357e2dd5acd8459974e697e7957547275aab2af6b5f27e7edce1e773941007a6d77a12079b697a120601407d1db583b49be8cc92d56fca75dcf6e5cd3770653f2ec1e773a692e4d91233bb5754f474e69bab885cdbf7a1207a1207edced5acd6d69bc92d57e1de7f3d794fc2827057a12075aab7a1207a1207a12082ae757e2db4f547e79579b691e7737a6d7d5acd94fc2601407ed4c7547274e692af6b4d912941009c413770656fca77f3d77a120845990e56d75aabb95c97d1db97481a692e5f27e7edced5acd1e773c068b7a1207175979b699be8c583b482ae77a120c92d59654a1e77371b3b754727a120d5acd2af6b396b894fc257e2d760627a6d75f27e601404d912a692e13a2169a500e56d98d2c9be8cc068b5921b77065bb2137a1207a12047726b118f583b4583b4683c1bc7c59654a7d1db6fca78459993f6d9748155c925ec24396b8b4f54d5acd4f8f5476d77ed4c84e7271b3b1e773491aecccc40849180cc61d5b0d001f63b067a120e5a5a71a09da77b466fa0c43a99c9184d90e83c07a120f12d9871ae6fca73b63b981e176062635437ed4c

def peso (x : ℕ) : ℤ := ((packed >>> (20*x)) % 1048576:ℕ) - (500000:ℤ)
def w (x : ℕ) : ℝ := (peso x:ℝ)
def dot (u : ℕ) : ℤ := ((List.range 171).map fun x =>
  if u.testBit x then -peso x else peso x).sum

set_option maxRecDepth 8192 in
set_option maxHeartbeats 120000000 in
lemma readout : ∀ i ∈ I, dot (rowCode i) = 0 ↔ i ∉ lost := by decide +kernel

lemma evalDot (i : ℕ) (hi : i ∈ I) : lin (r i) w = (dot (rowCode i) : ℝ) := by
  rw [actual i hi,lin,dot,←List.sum_toFinset _ (List.nodup_range),List.toFinset_range]
  push_cast
  refine sum_congr rfl ?_
  intro x hx
  simp only [mem_cells,D,hx,true_and,w]

lemma evalRow (i : ℕ) (hi : i ∈ I) : lin (r i) w = 0 ↔ i ∉ lost := by
  rw [evalDot i hi, Int.cast_eq_zero]
  exact readout i hi

lemma noSpan {i : ℕ} (hi : i ∈ lost) : ¬ spanTest keep (r i) := by
  intro h
  exact ((evalRow _ (lostI hi)).mp (h w (fun j hj =>
    (evalRow _ (keepI hj)).mpr (mem_sdiff.mp hj).2))) hi

open Orchard.Good in
lemma block (i : ℕ) (hi : i ∈ I) :
    (rowCode i, tag i) ∈ entries :=
  List.mem_map.mpr ⟨i,List.mem_range.mpr (mem_range.mp hi),rfl⟩

open Orchard.Good in
lemma every (p : ℕ × ℕ) (hp : p ∈ entries) :
    p.2 < 14 ∧ sized p.1 ∧ ∀ q ∈ entries, pass p q := by
  have h := List.all_eq_true.mp baseCheck _ hp
  simpa only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h

open Orchard.Good in
lemma noFourOld {F : Finset (Finset ℕ)} (hs : F ⊆ I.image r) (hF : F.card = 4)
    (m : ℕ → ℝ) (hm : ∀ i ∈ D, 0 < m i) (hw : ∀ V ∈ F, lin V m = 0) : False := by
  have cover : ∀ V ∈ F, ∃ p ∈ entries, V = cells p.1 ∧
      p.2 < 14 ∧ sized p.1 ∧ lin (cells p.1) m = 0 := by
    intro V hV
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (hs hV)
    have ht := every _ (block i hi)
    exact ⟨_,block i hi,actual _ hi,ht.1,ht.2.1,by rw [←actual _ hi];exact hw _ hV⟩
  have join : ∀ p ∈ entries, ∀ q ∈ entries, sized p.1 → sized q.1 →
      lin (cells p.1) m = 0 → lin (cells q.1) m = 0 →
      cells p.1 ≠ cells q.1 → adj p.2 q.2 := by
    intro p hp q hq sp sq hp0 hq0 hne
    exact (edge hm sp sq ((every _ hp).2.2 _ hq) hp0 hq0 hne).1
  obtain ⟨a, ha, b, hb, d, hd, e, he, ab, ad, ae, bd, be, de⟩ :=
    three_lt_card.mp (show 3 < F.card by omega)
  obtain ⟨i, hi, rfl, hi', si, wi⟩ := cover _ ha
  obtain ⟨j, hj, rfl, hj', sj, wj⟩ := cover _ hb
  obtain ⟨k, hk, rfl, hk', sk, wk⟩ := cover _ hd
  obtain ⟨l, hl, rfl, _, sl, wl⟩ := cover _ he
  exact noClique hi' hj' hk' (join i hi j hj si sj wi wj ab)
    (join i hi k hk si sk wi wk ad) (join i hi l hl si sl wi wl ae)
    (join j hj k hk sj sk wj wk bd) (join j hj l hl sj sl wj wl be)
    (join k hk l hl sk sl wk wl de)

lemma inPool {i : ℕ} (hi : i ∈ lost) : r i ∈ pool := by
  have hi' := lostI hi
  classical
  refine mem_filter.mpr ⟨mem_powerset.mpr (row_sub _),?_,?_,?_,?_⟩
  · have hn : ∀ j ∈ lost, (cells (rowCode j)).Nonempty := by decide +kernel
    rw [actual _ hi']
    exact hn i hi
  · rw [actual _ hi']
    exact Good.card (every _ (block _ hi')).2.1
  · intro hb
    obtain ⟨j,hj,he⟩ := mem_image.mp hb
    apply noSpan hi
    rw [←he]
    exact fun _ h => h j hj
  · rintro ⟨F,hF,m,hm,hw⟩
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hF
    refine noFourOld (hs.trans ?_) hc m hm hw
    exact insert_subset (mem_image_of_mem _ hi') (image_mono r keepI)

end
end RestoreRows

namespace RestoreRows
open Finset Orchard OI.LawCheck
noncomputable section

def sig (x y z : ℕ) := single 171 x y z % 2^175
def many (s : ℕ) := s == 0 || (s &&& (s-1)) != 0

def test64 (x : ℕ) := (List.range 171).all fun y =>
  many (sig 64 x y) && many (sig x 64 y)
def part (q : ℕ) := (List.range 9).all fun t => test64 (q * 9 + t)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
lemma part0 : part 0 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
lemma part1 : part 1 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
lemma part2 : part 2 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
lemma part3 : part 3 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
lemma part4 : part 4 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
lemma part5 : part 5 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
lemma part6 : part 6 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
lemma part7 : part 7 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
lemma part8 : part 8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
lemma part9 : part 9 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
lemma part10 : part 10 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
lemma part11 : part 11 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
lemma part12 : part 12 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
lemma part13 : part 13 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
lemma part14 : part 14 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
lemma part15 : part 15 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
lemma part16 : part 16 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
lemma part17 : part 17 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
lemma part18 : part 18 = true := by decide +kernel
lemma at64 (x : ℕ) (hx : x ∈ D) (y : ℕ) (hy : y ∈ D) :
    many (sig 64 x y) = true ∧ many (sig x 64 y) = true := by
  have hx' : x < 171 := mem_range.mp hx
  have allparts (q : ℕ) (hq : q < 19) : part q = true := by
    interval_cases q
    · exact part0
    · exact part1
    · exact part2
    · exact part3
    · exact part4
    · exact part5
    · exact part6
    · exact part7
    · exact part8
    · exact part9
    · exact part10
    · exact part11
    · exact part12
    · exact part13
    · exact part14
    · exact part15
    · exact part16
    · exact part17
    · exact part18
  have ht := List.all_eq_true.mp (allparts (x / 9) (by omega)) (x % 9)
    (List.mem_range.mpr (by omega))
  rw [show x / 9 * 9 + x % 9 = x by omega] at ht
  exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp ht y
    (List.mem_range.mpr (mem_range.mp hy)))

end
end RestoreRows

namespace RestoreRows
open Finset Orchard OI.LawCheck
noncomputable section

lemma corrected {i : ℕ} (hi : i ∈ lost) {W : Finset ℕ} (hw : W ∈ OI.laws) :
    Odd (r i ∩ W).card ↔ 64 ∈ W := by
  have h := all_rows i (lostI hi) W hw
  rw [OI.tab, ite_eq_left (show i ∈ OI.lost from hi)] at h
  change Even (insert 64 (r i) ∩ W).card at h
  rw [Nat.odd_iff]
  by_cases e : 64 ∈ W
  · rw [insert_inter_of_mem e, card_insert_of_notMem
        (fun hm => (show 64 ∉ r i from free64 i hi) (mem_inter.mp hm).1), Nat.even_iff] at h
    exact iff_of_true (by omega) e
  · rw [insert_inter_of_notMem e, Nat.even_iff] at h
    exact iff_of_false (by omega) e

lemma keptInj : Set.InjOn r (↑keep : Set ℕ) := by
  have h : Set.InjOn (OI.tab 64) (↑I : Set ℕ) :=
    card_image_iff.mp (by rw [I,card_range];exact distinct)
  intro i hi j hj he
  apply h (keepI hi) (keepI hj)
  rw [OI.tab, ite_eq_right (show i ∉ OI.lost from (mem_sdiff.mp hi).2),
    OI.tab, ite_eq_right (show j ∉ OI.lost from (mem_sdiff.mp hj).2)]
  exact he

lemma point {a x : ℕ} (i : ℕ) (hx : x ≠ a) : x ∈ OI.tab a i ↔ x ∈ r i := by
  unfold OI.tab
  split
  · rw [mem_insert,or_iff_right hx]
    rfl
  · rfl

lemma convertSep {a x y z : ℕ} (i : ℕ) (hx : x ≠ a) (hy : y ≠ a) (hz : z ≠ a) :
    (OI.sep (OI.tab a i) x y ∧ OI.sep (OI.tab a i) x z) ↔
    (sep (r i) x y ∧ sep (r i) x z) := by
  simp only [sep,OI.sep,point i hx,point i hy,point i hz]

lemma sig_iff {x y z i : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hi : i ∈ I) :
    (sig x y z).testBit i = true ↔ sep (r i) x y ∧ sep (r i) x z := by
  rw [sig,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,
    and_iff_right (show i < 175 from mem_range.mp hi),single_iff 171 hx hy hz hi]
  exact convertSep i (ne_of_lt (mem_range.mp hx)) (ne_of_lt (mem_range.mp hy))
    (ne_of_lt (mem_range.mp hz))

lemma oneSig {x y z e : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (he : e ∈ I)
    (hu : ∀ i ∈ I, (sep (r i) x y ∧ sep (r i) x z) ↔ i = e) :
    many (sig x y z) ≠ true := by
  have eq : sig x y z = 2^e := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_two_pow,Bool.eq_iff_iff,decide_eq_true_eq]
    by_cases h : i ∈ I
    · rw [sig_iff hx hy hz h,hu _ h,eq_comm]
    · have e' := mem_range.mp he
      have nh : ¬i < 175 := fun hi => h (mem_range.mpr hi)
      rw [sig,Nat.testBit_mod_two_pow]
      simp [nh,show e ≠ i by omega]
  simp [eq,many,Nat.and_two_pow_sub_one_eq_mod]

open scoped Classical in
lemma uniqueOld {W : Finset ℕ} (hw : W ∈ OI.laws) (h64 : 64 ∉ W)
    {x y z : ℕ} (h : (B.filter fun U => sep U x y ∧ sep U x z).card = 1)
    (pass : ∀ U ∈ pool, Even (U ∩ W).card → sep U x y → sep U x z → spanTest keep U) :
    ∃ e ∈ I, ∀ i ∈ I, (sep (r i) x y ∧ sep (r i) x z) ↔ i = e := by
  obtain ⟨U,hU⟩ := card_eq_one.mp h
  have h' : U ∈ B ∧ sep U x y ∧ sep U x z :=
    mem_filter.mp (hU.symm ▸ mem_singleton_self _)
  obtain ⟨e,he,rfl⟩ := mem_image.mp h'.1
  refine ⟨e,keepI he,?_⟩
  intro i hi
  refine ⟨fun ht => ?_,by rintro rfl;exact h'.2⟩
  have hk : i ∈ keep := by
    refine mem_sdiff.mpr ⟨hi,?_⟩
    intro hl
    apply noSpan hl
    apply pass _ (inPool hl) _ ht.1 ht.2
    exact Nat.not_odd_iff_even.mp (fun ho => h64 ((corrected hl hw).mp ho))
  apply keptInj hk he
  exact mem_singleton.mp (hU ▸ mem_filter.mpr ⟨mem_image_of_mem _ hk, ht⟩ :
    r i ∈ ({r e} : Finset (Finset ℕ)))

lemma necessary (at64 : ∀ x ∈ D, ∀ y ∈ D,
    many (sig 64 x y) = true ∧ many (sig x 64 y) = true)
    {W : Finset ℕ} (hw : W ∈ OI.laws) (h : lone W) : 64 ∈ W := by
  classical
  by_contra hn
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz,c,b⟩ := h
  obtain ⟨e,he,hu⟩ := uniqueOld hw hn c b
  by_cases ax : x = 64
  · subst x
    exact oneSig hx hy hz he hu (at64 y hy z hz).1
  by_cases ay : y = 64
  · subst y
    exact oneSig hx hy hz he hu (at64 x hx z hz).2
  by_cases az : z = 64
  · subst z
    exact oneSig hx hz hy he (fun i hi => and_comm.trans (hu i hi)) (at64 x hx y hy).2
  have two := (OI.separate x hx y hy z hz hxy hxz hyz).1
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp two
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  exact ne (((hu i hi).mp ((convertSep _ ax ay az).mp hi')).trans
    ((hu j hj).mp ((convertSep _ ax ay az).mp hj')).symm)

end
end RestoreRows

namespace RestoreRows
open Finset Orchard
noncomputable section

/- Generalization of OI03.Pairs to a variable anchor. -/
namespace LinkPair
open Orchard.Tilt

def mark (a b c x i : ℕ) : Bool :=
  decide (x < 171) && ((rowCode a).testBit x == i.testBit 0) &&
  ((rowCode b).testBit x == i.testBit 1) && ((rowCode c).testBit x == i.testBit 2)

def check (h anchor x y a b c u v : ℕ) : Bool :=
  decide (h ∈ I ∧ a ∈ keep ∧ b ∈ keep ∧ c ∈ keep) &&
  !(rowCode h).testBit u && !(rowCode h).testBit v &&
  mark a b c anchor 0 && mark a b c x 7 && mark a b c u 1 && mark a b c v 2 && mark a b c y 4

theorem marked (rows : ∀ i ∈ I, r i = cells (rowCode i)) {a b c x i : ℕ}
    (ha : a ∈ keep) (hb : b ∈ keep) (hc : c ∈ keep) (hm : mark a b c x i) :
    tag (r a) (r b) (r c) i x := by
  simp only [mark, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
  obtain ⟨⟨⟨hx,ea⟩,eb⟩,ec⟩ := hm
  have dx : x ∈ D := mem_range.mpr hx
  rw [rows _ (mem_sdiff.mp ha).1, rows _ (mem_sdiff.mp hb).1, rows _ (mem_sdiff.mp hc).1]
  simp [tag, mem_cells, dx, ea, eb, ec]

theorem rule {U A E C : Finset ℕ} {anchor x y u v : ℕ}
    (hu : U ∈ pool) (ha : A ∈ B) (he : E ∈ B) (hc : C ∈ B)
    (p0 : tag A E C 0 anchor) (p7 : tag A E C 7 x)
    (p1 : tag A E C 1 u) (p2 : tag A E C 2 v) (p4 : tag A E C 4 y)
    (nu : u ∉ U) (nv : v ∉ U) (hx : anchor ∈ U) (xx : x ∈ U) : y ∈ U := by
  classical
  by_contra ny
  have h7 : hit A E C 7 := ⟨x, p7⟩
  have p : takeAt A E C U 0 := ⟨anchor,hx,p0⟩
  have q : takeAt A E C U 7 := ⟨x,xx,p7⟩
  have u1 : takeAt A E C (D \ U) 1 := ⟨u,mem_sdiff.mpr ⟨p1.1,nu⟩,p1⟩
  have v2 : takeAt A E C (D \ U) 2 := ⟨v,mem_sdiff.mpr ⟨p2.1,nv⟩,p2⟩
  have y4 : takeAt A E C (D \ U) 4 := ⟨y,mem_sdiff.mpr ⟨p4.1,ny⟩,p4⟩
  obtain ⟨m,hm,mU,mA,mE,mC⟩ := Orchard.Tilt.join
    (base ⟨u,p1⟩ ⟨v,p2⟩ ⟨y,p4⟩ h7)
    (tilt p q p h7 (by decide)) (tilt u1 v2 y4 h7 (by decide))
  obtain ⟨_,_,_,miss,ban⟩ := mem_filter.mp hu
  apply ban
  refine ⟨{U,A,E,C}, mem_powersetCard.mpr ⟨?_,?_⟩, m, hm, ?_⟩
  · intro V hV
    simp at hV
    rcases hV with rfl|rfl|rfl|rfl <;> simp [ha,he,hc]
  · have n : ∀ V ∈ B, U ≠ V := fun _ h e => miss (e.symm ▸ h)
    have ua : u ∈ A := p1.2.1.mpr (by decide)
    have ve : v ∈ E := p2.2.2.1.mpr (by decide)
    have ae : A ≠ E := fun e => (by decide : (1:ℕ).testBit 1 ≠ true) (p1.2.2.1.mp (e ▸ ua))
    have ac : A ≠ C := fun e => (by decide : (1:ℕ).testBit 2 ≠ true) (p1.2.2.2.mp (e ▸ ua))
    have ec : E ≠ C := fun e => (by decide : (2:ℕ).testBit 2 ≠ true) (p2.2.2.2.mp (e ▸ ve))
    simp [n A ha,n E he,n C hc,ae,ac,ec]
  · intro V hV
    simp at hV
    rcases hV with rfl|rfl|rfl|rfl <;> assumption

theorem force (rows : ∀ i ∈ I, r i = cells (rowCode i)) {U : Finset ℕ} {h anchor : ℕ}
    (hu : U ∈ pool) (sub : U ⊆ r h) (ha : anchor ∈ U)
    (x y a b c u v : ℕ) (cert : check h anchor x y a b c u v) : x ∈ U → y ∈ U := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at cert
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hi,ia,ib,ic⟩,nu⟩,nv⟩,t0⟩,t7⟩,t1⟩,t2⟩,t4⟩ := cert
  have out {z : ℕ} (nz : (rowCode h).testBit z = false) : z ∉ U := by
    intro hz
    have g := sub hz
    rw [rows h hi, mem_cells, nz] at g
    exact Bool.false_ne_true g.2
  have take : ∀ j ∈ keep, r j ∈ B := fun j hj => mem_image.mpr ⟨j,hj,rfl⟩
  exact rule hu (take a ia) (take b ib) (take c ic)
    (marked rows ia ib ic t0) (marked rows ia ib ic t7) (marked rows ia ib ic t1)
    (marked rows ia ib ic t2) (marked rows ia ib ic t4) (out nu) (out nv) ha

end LinkPair
def mark (U : Finset ℕ) (x : ℕ) : ℕ := if x ∈ U then 1 else 0

lemma mark_eq {U : Finset ℕ} {i j : ℕ} (h : i ∈ U ↔ j ∈ U) :
    mark U i = mark U j := by simp only [mark,h]

lemma parity {U W S : Finset ℕ} {i : ℕ} (hi : i ∈ I) (s : U ⊆ r i)
    (e : cells (rowCode i) ∩ W = S) (ok : Even (U ∩ W).card) :
    Even (∑ x ∈ S, mark U x) := by
  rw [← actual i hi] at e
  have he : S.filter (· ∈ U) = U ∩ W := by
    ext x
    rw [← e,mem_filter,mem_inter,mem_inter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨s h.1,h.2⟩,h.1⟩⟩
  rw [← he,card_filter] at ok
  exact ok

lemma zeroRows {f : ℕ → ℝ} (hf : ∀ i ∈ keep, lin (r i) f = 0)
    (i : ℕ) (hi : i ∈ keep) : ∑ x ∈ cells (rowCode i), f x = 0 := by
  have t := Span.total_zero actual f (fun j hj => hf j (PK hj))
  have h := hf _ hi
  rw [Span.signed _ (row_sub _),actual i (keepI hi),t] at h
  linarith only [h]

lemma onCells {U : Finset ℕ} {p : ℕ} (hp : p ∈ I) (sub : U ⊆ r p)
    {f : ℕ → ℝ} (hf : ∀ i ∈ keep, lin (r i) f = 0) :
    lin U f = 0 ↔ ∑ x ∈ cells (rowCode p), (if x ∈ U then f x else 0) = 0 := by
  have t := Span.total_zero actual f (fun j hj => hf j (PK hj))
  rw [Span.signed _ (sub.trans (row_sub _)),t, ← sum_filter,filter_mem_eq_inter,
    ← actual _ hp, inter_eq_right.mpr sub]
  constructor <;> intro h <;> linarith

lemma restrictPair {U : Finset ℕ} {a b : ℕ} {f : ℕ → ℝ}
    (h : a ∈ U ↔ b ∈ U) (e : f a + f b = 0) :
    (if a ∈ U then f a else 0) + (if b ∈ U then f b else 0) = 0 := by
  by_cases hb : b ∈ U <;> simp [h,hb,e]

end
end RestoreRows

namespace RestoreRows
open Finset Orchard
noncomputable section

/- A triple has a single surviving separator, and at most three parent rows
   can contain a cut separating this triple. The rest are covered by OI01. -/
lemma makeLone (x y z e d : ℕ) (ps W : Finset ℕ)
    (data : x ∈ D ∧ y ∈ D ∧ z ∈ D ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ e ∈ keep ∧ d ∈ lost)
    (code : sig x y z = (2^e ||| 2^d))
    (parents : ∀ p ∈ P, ¬ (y ∈ cells (rowCode p) ∧ z ∈ cells (rowCode p)) ∧
        (x ∈ cells (rowCode p) → p ∈ ps))
    (localize : ∀ p ∈ ps, ∀ U ∈ pool, U ⊆ r p → x ∈ U → y ∉ U → z ∉ U →
        Even (U ∩ W).card → spanTest keep U) : lone W := by
  classical
  obtain ⟨hx,hy,hz,xy,xz,yz,he,hd⟩ := data
  refine ⟨x,hx,y,hy,z,hz,xy,xz,yz,?_,?_⟩
  · have sepKeep (i : ℕ) (hi : i ∈ keep) :
        (sep (r i) x y ∧ sep (r i) x z) ↔ e = i := by
      have ne : d ≠ i := fun h => (mem_sdiff.mp hi).2 (h ▸ hd)
      rw [← sig_iff hx hy hz (keepI hi),code,Nat.testBit_or,Nat.testBit_two_pow,
        Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq,
        or_iff_left ne]
    refine card_eq_one.mpr ⟨r e,?_⟩
    ext U
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hu,hw⟩
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      rw [(sepKeep i hi).mp hw]
    · rintro rfl
      exact ⟨mem_image_of_mem _ he,(sepKeep e he).mpr rfl⟩
  · intro U hu hw u v
    by_cases h : ∀ i ∈ P, ¬ U ⊆ r i
    · have test := solved.2.2 U (mem_filter.mpr ⟨hu,h⟩)
      exact fun f hf => test f (fun i hi => hf i (PK hi))
    push Not at h
    obtain ⟨p,hp,s⟩ := h
    have fact := parents _ hp
    rw [← actual p (keepI (PK hp))] at fact
    have xU : x ∈ U := by
      by_contra hh
      exact fact.1 ⟨s (by by_contra hy'; exact hh (u.mpr hy')),
        s (by by_contra hz'; exact hh (v.mpr hz'))⟩
    exact localize p (fact.2 (s xU)) U hu s xU (u.mp xU) (v.mp xU) hw

end
end RestoreRows

namespace RestoreRows
open Finset Orchard
noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
lemma caseA6 (k : ℕ) (hk : k ∈ ({1,3,5,7} : Finset ℕ))
    (U : Finset ℕ) (hu : U ∈ pool) (sub : U ⊆ r 6) (hx : 164 ∈ U)
    (hy : 99 ∉ U) (_hz : 121 ∉ U) (hw : Even (U ∩ OI.bits (OI.law k)).card) :
    spanTest keep U := by
  have go := LinkPair.force actual hu sub hx
  have t74p142 : 74 ∈ U ↔ 142 ∈ U :=
    ⟨(go 74 142 160 145 112 1 45 (by decide +kernel)),
     (go 142 74 113 21 112 41 0 (by decide +kernel))⟩
  have m74p142 := mark_eq t74p142
  have t118p170 : 118 ∈ U ↔ 170 ∈ U :=
    ⟨(go 118 170 161 146 48 44 12 (by decide +kernel)),
     (go 170 118 49 14 48 82 31 (by decide +kernel))⟩
  have m118p170 := mark_eq t118p170
  have t125p157 : 125 ∈ U ↔ 157 ∈ U :=
    ⟨(go 125 157 158 149 62 3 4 (by decide +kernel)),
     (go 157 125 63 23 62 75 32 (by decide +kernel))⟩
  have m125p157 := mark_eq t125p157
  have t109p150 : 109 ∈ U ↔ 150 ∈ U :=
    ⟨(go 109 150 159 154 110 22 24 (by decide +kernel)),
     (go 150 109 111 20 110 63 6 (by decide +kernel))⟩
  have m109p150 := mark_eq t109p150
  have m148 : mark U 148 = 0 := by
    have hn : 148 ∉ U := fun hi => hy (LinkPair.force actual hu sub hi 164 99 13 19 46 85 1 (by decide +kernel) hx)
    simp [mark,hn]
  have m153 : mark U 153 = 0 := by
    have hn : 153 ∉ U := fun hi => hy (LinkPair.force actual hu sub hi 164 99 13 19 46 85 1 (by decide +kernel) hx)
    simp [mark,hn]
  have mx : mark U 164 = 1 := by simp [mark,hx]
  have my : mark U 99 = 0 := by simp [mark,hy]
  exfalso
  simp only [mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl|rfl|rfl
  · have eq : cells (rowCode 6) ∩ OI.bits (OI.law 1) =
        {74,99,118,142,148,153,164,170} := by decide +kernel
    obtain ⟨n,hn⟩ := parity (by decide) sub eq hw
    simp [sum_insert] at hn
    omega
  · have eq : cells (rowCode 6) ∩ OI.bits (OI.law 3) =
        {99,118,125,157,164,170} := by decide +kernel
    obtain ⟨n,hn⟩ := parity (by decide) sub eq hw
    simp [sum_insert] at hn
    omega
  · have eq : cells (rowCode 6) ∩ OI.bits (OI.law 5) =
        {74,99,109,125,142,148,150,153,157,164} := by decide +kernel
    obtain ⟨n,hn⟩ := parity (by decide) sub eq hw
    simp [sum_insert] at hn
    omega
  · have eq : cells (rowCode 6) ∩ OI.bits (OI.law 7) =
        {99,109,150,164} := by decide +kernel
    obtain ⟨n,hn⟩ := parity (by decide) sub eq hw
    simp [sum_insert] at hn
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
lemma caseA19 (k : ℕ) (hk : k ∈ ({1,3,5,7} : Finset ℕ))
    (U : Finset ℕ) (hu : U ∈ pool) (sub : U ⊆ r 19) (hx : 164 ∈ U)
    (_hy : 99 ∉ U) (hz : 121 ∉ U) (hw : Even (U ∩ OI.bits (OI.law k)).card) :
    spanTest keep U := by
  have go := LinkPair.force actual hu sub hx
  have t28p74 : 28 ∈ U ↔ 74 ∈ U :=
    ⟨(go 28 74 151 61 160 6 134 (by decide +kernel)),
     (go 74 28 145 112 160 45 142 (by decide +kernel))⟩
  have m28p74 := mark_eq t28p74
  have t11p41 : 11 ∈ U ↔ 41 ∈ U :=
    ⟨(go 11 41 143 122 164 2 8 (by decide +kernel)),
     (go 41 11 126 113 164 21 142 (by decide +kernel))⟩
  have m11p41 := mark_eq t11p41
  have t57p113 : 57 ∈ U ↔ 113 ∈ U :=
    ⟨(go 57 113 149 120 164 4 10 (by decide +kernel)),
     (go 113 57 154 58 164 24 139 (by decide +kernel))⟩
  have m57p113 := mark_eq t57p113
  have t15p105 : 15 ∈ U ↔ 105 ∈ U :=
    ⟨(go 15 105 147 118 163 0 33 (by decide +kernel)),
     (go 105 15 135 60 163 7 134 (by decide +kernel))⟩
  have m15p105 := mark_eq t15p105
  have t18p43 : 18 ∈ U ↔ 43 ∈ U :=
    ⟨(go 18 43 144 132 162 35 59 (by decide +kernel)),
     (go 43 18 153 129 162 27 3 (by decide +kernel))⟩
  have m18p43 := mark_eq t18p43
  have t44p118 : 44 ∈ U ↔ 118 ∈ U :=
    ⟨(go 44 118 142 119 161 3 13 (by decide +kernel)),
     (go 118 44 146 48 161 12 170 (by decide +kernel))⟩
  have m44p118 := mark_eq t44p118
  have t1p28 : 1 ∈ U ↔ 28 ∈ U :=
    ⟨(go 1 28 140 128 160 29 32 (by decide +kernel)),
     (go 28 1 151 61 160 6 134 (by decide +kernel))⟩
  have m1p28 := mark_eq t1p28
  have t11p113 : 11 ∈ U ↔ 113 ∈ U :=
    ⟨(go 11 113 143 122 164 2 8 (by decide +kernel)),
     (go 113 11 154 58 164 24 139 (by decide +kernel))⟩
  have m11p113 := mark_eq t11p113
  have t18p23 : 18 ∈ U ↔ 23 ∈ U :=
    ⟨(go 18 23 144 132 162 35 59 (by decide +kernel)),
     (go 23 18 148 116 162 9 34 (by decide +kernel))⟩
  have m18p23 := mark_eq t18p23
  have t79p118 : 79 ∈ U ↔ 118 ∈ U :=
    ⟨(go 79 118 125 84 161 9 146 (by decide +kernel)),
     (go 118 79 146 48 161 12 170 (by decide +kernel))⟩
  have m79p118 := mark_eq t79p118
  have t58p113 : 58 ∈ U ↔ 113 ∈ U :=
    ⟨(go 58 113 138 130 164 16 27 (by decide +kernel)),
     (go 113 58 154 58 164 24 139 (by decide +kernel))⟩
  have m58p113 := mark_eq t58p113
  have t20p105 : 20 ∈ U ↔ 105 ∈ U :=
    ⟨(go 20 105 152 133 163 17 19 (by decide +kernel)),
     (go 105 20 135 60 163 7 134 (by decide +kernel))⟩
  have m20p105 := mark_eq t20p105
  have t23p30 : 23 ∈ U ↔ 30 ∈ U :=
    ⟨(go 23 30 148 116 162 9 34 (by decide +kernel)),
     (go 30 23 139 1 162 42 0 (by decide +kernel))⟩
  have m23p30 := mark_eq t23p30
  have t11p57 : 11 ∈ U ↔ 57 ∈ U :=
    ⟨(go 11 57 143 122 164 2 8 (by decide +kernel)),
     (go 57 11 149 120 164 4 10 (by decide +kernel))⟩
  have m11p57 := mark_eq t11p57
  have t30p43 : 30 ∈ U ↔ 43 ∈ U :=
    ⟨(go 30 43 139 1 162 42 0 (by decide +kernel)),
     (go 43 30 153 129 162 27 3 (by decide +kernel))⟩
  have m30p43 := mark_eq t30p43
  have t44p79 : 44 ∈ U ↔ 79 ∈ U :=
    ⟨(go 44 79 142 119 161 3 13 (by decide +kernel)),
     (go 79 44 125 84 161 9 146 (by decide +kernel))⟩
  have m44p79 := mark_eq t44p79
  have mx : mark U 164 = 1 := by simp [mark,hx]
  have mz : mark U 121 = 0 := by simp [mark,hz]
  exfalso
  simp only [mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl|rfl|rfl
  · have eq : cells (rowCode 19) ∩ OI.bits (OI.law 1) =
        {11,15,18,28,41,43,44,57,74,105,113,118,121,164} := by decide +kernel
    obtain ⟨n,hn⟩ := parity (by decide) sub eq hw
    simp [sum_insert] at hn
    omega
  · have eq : cells (rowCode 19) ∩ OI.bits (OI.law 3) =
        {1,11,15,18,23,28,79,105,113,118,121,164} := by decide +kernel
    obtain ⟨n,hn⟩ := parity (by decide) sub eq hw
    simp [sum_insert] at hn
    omega
  · have eq : cells (rowCode 19) ∩ OI.bits (OI.law 5) =
        {11,20,23,28,30,41,58,74,105,113,121,164} := by decide +kernel
    obtain ⟨n,hn⟩ := parity (by decide) sub eq hw
    simp [sum_insert] at hn
    omega
  · have eq : cells (rowCode 19) ∩ OI.bits (OI.law 7) =
        {1,11,20,28,30,43,44,57,58,79,105,113,121,164} := by decide +kernel
    obtain ⟨n,hn⟩ := parity (by decide) sub eq hw
    simp [sum_insert] at hn
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
lemma caseA13 (k : ℕ) (hk : k ∈ ({1,3,5,7} : Finset ℕ))
    (U : Finset ℕ) (hu : U ∈ pool) (sub : U ⊆ r 13) (hx : 164 ∈ U)
    (_hy : 99 ∉ U) (_hz : 121 ∉ U) (hw : Even (U ∩ OI.bits (OI.law k)).card) :
    spanTest keep U := by
  have go := LinkPair.force actual hu sub hx
  have t133p167 : 133 ∈ U ↔ 167 ∈ U :=
    ⟨(go 133 167 159 122 26 22 8 (by decide +kernel)),
     (go 167 133 27 4 26 103 105 (by decide +kernel))⟩
  have m133p167 := mark_eq t133p167
  have t110p163 : 110 ∈ U ↔ 163 ∈ U :=
    ⟨(go 110 163 156 124 38 10 6 (by decide +kernel)),
     (go 163 110 39 7 38 73 67 (by decide +kernel))⟩
  have m110p163 := mark_eq t110p163
  have t120p151 : 120 ∈ U ↔ 151 ∈ U :=
    ⟨(go 120 151 158 132 42 3 18 (by decide +kernel)),
     (go 151 120 43 8 42 49 64 (by decide +kernel))⟩
  have m120p151 := mark_eq t120p151
  have t85p138 : 85 ∈ U ↔ 138 ∈ U :=
    ⟨(go 85 138 155 130 80 34 27 (by decide +kernel)),
     (go 138 85 81 2 80 31 1 (by decide +kernel))⟩
  have m85p138 := mark_eq t85p138
  have mx : mark U 164 = 1 := by simp [mark,hx]
  have hd : 165 ∈ U := by
    by_contra hh
    have md : mark U 165 = 0 := by simp [mark,hh]
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl|rfl|rfl
    · have eq : cells (rowCode 13) ∩ OI.bits (OI.law 1) =
          {133,164,165,167} := by decide +kernel
      obtain ⟨n,hn⟩ := parity (by decide) sub eq hw
      simp [sum_insert] at hn
      omega
    · have eq : cells (rowCode 13) ∩ OI.bits (OI.law 3) =
          {85,110,133,138,163,164,165,167} := by decide +kernel
      obtain ⟨n,hn⟩ := parity (by decide) sub eq hw
      simp [sum_insert] at hn
      omega
    · have eq : cells (rowCode 13) ∩ OI.bits (OI.law 5) =
          {164,165} := by decide +kernel
      obtain ⟨n,hn⟩ := parity (by decide) sub eq hw
      simp [sum_insert] at hn
      omega
    · have eq : cells (rowCode 13) ∩ OI.bits (OI.law 7) =
          {85,110,138,163,164,165} := by decide +kernel
      obtain ⟨n,hn⟩ := parity (by decide) sub eq hw
      simp [sum_insert] at hn
      omega
  intro f hf
  have big : cells (rowCode 13) = {85,110,120,133,138,151,163,164,165,167} := by decide +kernel
  have hbig := zeroRows hf 13 (by decide)
  rw [big] at hbig
  simp [sum_insert] at hbig
  have z26 : f 133 + f 167 = 0 := by
    have ht := zeroRows hf 26 (by decide)
    rw [show cells (rowCode 26) = {133,167} by decide +kernel] at ht
    simpa [sum_insert] using ht
  have z38 : f 110 + f 163 = 0 := by
    have ht := zeroRows hf 38 (by decide)
    rw [show cells (rowCode 38) = {110,163} by decide +kernel] at ht
    simpa [sum_insert] using ht
  have z42 : f 120 + f 151 = 0 := by
    have ht := zeroRows hf 42 (by decide)
    rw [show cells (rowCode 42) = {120,151} by decide +kernel] at ht
    simpa [sum_insert] using ht
  have z80 : f 85 + f 138 = 0 := by
    have ht := zeroRows hf 80 (by decide)
    rw [show cells (rowCode 80) = {85,138} by decide +kernel] at ht
    simpa [sum_insert] using ht
  have zd : f 164 + f 165 = 0 := by
    linarith only [hbig,z26,z38,z42,z80]
  rw [onCells (by decide) sub hf]
  let g (j : ℕ) : ℝ := if j ∈ U then f j else 0
  change ∑ j ∈ cells (rowCode 13), g j = 0
  rw [big]
  simp [sum_insert]
  simp only [g,hx,hd,ite_true]
  linarith only [zd,
    restrictPair t133p167 z26,
    restrictPair t110p163 z38,
    restrictPair t120p151 z42,
    restrictPair t85p138 z80]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
lemma witnessA (k : ℕ) (hk : k ∈ ({1,3,5,7} : Finset ℕ)) :
    lone (OI.bits (OI.law k)) := by
  apply makeLone 164 99 121 13 47 {6,13,19}
    _ (by decide) (by decide +kernel) (by decide +kernel)
  intro p hp
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl
  · exact caseA6 k hk
  · exact caseA13 k hk
  · exact caseA19 k hk

end
end RestoreRows

namespace RestoreRows
open Finset Orchard
noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
lemma caseB17 (k : ℕ) (hk : k ∈ ({11,15} : Finset ℕ))
    (U : Finset ℕ) (hu : U ∈ pool) (sub : U ⊆ r 17) (hx : 148 ∈ U)
    (hy : 100 ∉ U) (_hz : 134 ∉ U) (hw : Even (U ∩ OI.bits (OI.law k)).card) :
    spanTest keep U := by
  have go := LinkPair.force actual hu sub hx
  have t108p154 : 108 ∈ U ↔ 154 ∈ U :=
    ⟨(go 108 154 165 119 40 29 13 (by decide +kernel)),
     (go 154 108 41 7 40 69 67 (by decide +kernel))⟩
  have m108p154 := mark_eq t108p154
  have t83p135 : 83 ∈ U ↔ 135 ∈ U :=
    ⟨(go 83 135 120 21 78 10 0 (by decide +kernel)),
     (go 135 83 79 1 78 53 0 (by decide +kernel))⟩
  have m83p135 := mark_eq t83p135
  have t84p127 : 84 ∈ U ↔ 127 ∈ U :=
    ⟨(go 84 127 170 117 82 0 36 (by decide +kernel)),
     (go 127 84 83 2 82 25 1 (by decide +kernel))⟩
  have m84p127 := mark_eq t84p127
  have t62p122 : 62 ∈ U ↔ 122 ∈ U :=
    ⟨(go 62 122 166 132 69 16 18 (by decide +kernel)),
     (go 122 62 68 24 69 87 8 (by decide +kernel))⟩
  have m62p122 := mark_eq t62p122
  have t71p155 : 71 ∈ U ↔ 155 ∈ U :=
    ⟨(go 71 155 171 116 73 24 23 (by decide +kernel)),
     (go 155 71 72 25 73 104 38 (by decide +kernel))⟩
  have m71p155 := mark_eq t71p155
  have m91 : mark U 91 = 0 := by
    have hn : 91 ∉ U := fun hi => hy (LinkPair.force actual hu sub hi 148 100 6 22 36 74 2 (by decide +kernel) hx)
    simp [mark,hn]
  have m139 : mark U 139 = 0 := by
    have hn : 139 ∉ U := fun hi => hy (LinkPair.force actual hu sub hi 148 100 6 22 36 74 2 (by decide +kernel) hx)
    simp [mark,hn]
  have m158 : mark U 158 = 0 := by
    have hn : 158 ∉ U := fun hi => hy (LinkPair.force actual hu sub hi 148 100 6 22 36 74 2 (by decide +kernel) hx)
    simp [mark,hn]
  have mx : mark U 148 = 1 := by simp [mark,hx]
  have my : mark U 100 = 0 := by simp [mark,hy]
  exfalso
  simp only [mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl
  · have eq : cells (rowCode 17) ∩ OI.bits (OI.law 11) =
        {62,83,84,100,108,122,127,135,139,148,154,158} := by decide +kernel
    obtain ⟨n,hn⟩ := parity (by decide) sub eq hw
    simp [sum_insert] at hn
    omega
  · have eq : cells (rowCode 17) ∩ OI.bits (OI.law 15) =
        {71,84,91,100,108,127,139,148,154,155} := by decide +kernel
    obtain ⟨n,hn⟩ := parity (by decide) sub eq hw
    simp [sum_insert] at hn
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
lemma caseB22 (k : ℕ) (hk : k ∈ ({11,15} : Finset ℕ))
    (U : Finset ℕ) (hu : U ∈ pool) (sub : U ⊆ r 22) (hx : 148 ∈ U)
    (_hy : 100 ∉ U) (hz : 134 ∉ U) (hw : Even (U ∩ OI.bits (OI.law k)).card) :
    spanTest keep U := by
  have go := LinkPair.force actual hu sub hx
  have t2p124 : 2 ∈ U ↔ 124 ∈ U :=
    ⟨(go 2 124 143 131 95 11 5 (by decide +kernel)),
     (go 124 2 94 11 95 64 0 (by decide +kernel))⟩
  have m2p124 := mark_eq t2p124
  have t25p127 : 25 ∈ U ↔ 127 ∈ U :=
    ⟨(go 25 127 141 120 83 14 10 (by decide +kernel)),
     (go 127 25 82 2 83 84 1 (by decide +kernel))⟩
  have m25p127 := mark_eq t25p127
  have t53p135 : 53 ∈ U ↔ 135 ∈ U :=
    ⟨(go 53 135 140 117 79 1 36 (by decide +kernel)),
     (go 135 53 78 1 79 83 0 (by decide +kernel))⟩
  have m53p135 := mark_eq t53p135
  have t59p136 : 59 ∈ U ↔ 136 ∈ U :=
    ⟨(go 59 136 137 132 99 61 18 (by decide +kernel)),
     (go 136 59 98 12 99 88 6 (by decide +kernel))⟩
  have m59p136 := mark_eq t59p136
  have t69p154 : 69 ∈ U ↔ 154 ∈ U :=
    ⟨(go 69 154 144 118 41 18 15 (by decide +kernel)),
     (go 154 69 40 7 41 108 67 (by decide +kernel))⟩
  have m69p154 := mark_eq t69p154
  have mx : mark U 148 = 1 := by simp [mark,hx]
  have mz : mark U 134 = 0 := by simp [mark,hz]
  exfalso
  simp only [mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl
  · have eq : cells (rowCode 22) ∩ OI.bits (OI.law 11) =
        {2,25,53,59,69,124,127,134,135,136,148,154} := by decide +kernel
    obtain ⟨n,hn⟩ := parity (by decide) sub eq hw
    simp [sum_insert] at hn
    omega
  · have eq : cells (rowCode 22) ∩ OI.bits (OI.law 15) =
        {2,25,69,124,127,134,148,154} := by decide +kernel
    obtain ⟨n,hn⟩ := parity (by decide) sub eq hw
    simp [sum_insert] at hn
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
lemma caseB6 (k : ℕ) (hk : k ∈ ({11,15} : Finset ℕ))
    (U : Finset ℕ) (hu : U ∈ pool) (sub : U ⊆ r 6) (hx : 148 ∈ U)
    (_hy : 100 ∉ U) (_hz : 134 ∉ U) (hw : Even (U ∩ OI.bits (OI.law k)).card) :
    spanTest keep U := by
  have go := LinkPair.force actual hu sub hx
  have t99p164 : 99 ∈ U ↔ 164 ∈ U :=
    ⟨(go 99 164 157 152 46 21 17 (by decide +kernel)),
     (go 164 99 19 13 46 1 85 (by decide +kernel))⟩
  have m99p164 := mark_eq t99p164
  have t118p170 : 118 ∈ U ↔ 170 ∈ U :=
    ⟨(go 118 170 161 146 48 44 12 (by decide +kernel)),
     (go 170 118 49 14 48 82 31 (by decide +kernel))⟩
  have m118p170 := mark_eq t118p170
  have t125p157 : 125 ∈ U ↔ 157 ∈ U :=
    ⟨(go 125 157 158 149 62 3 4 (by decide +kernel)),
     (go 157 125 63 23 62 75 32 (by decide +kernel))⟩
  have m125p157 := mark_eq t125p157
  have t76p129 : 76 ∈ U ↔ 129 ∈ U :=
    ⟨(go 76 129 155 151 88 34 6 (by decide +kernel)),
     (go 129 76 89 9 88 8 5 (by decide +kernel))⟩
  have m76p129 := mark_eq t76p129
  have t97p162 : 97 ∈ U ↔ 162 ∈ U :=
    ⟨(go 97 162 156 153 90 10 27 (by decide +kernel)),
     (go 162 97 91 10 90 39 1 (by decide +kernel))⟩
  have m97p162 := mark_eq t97p162
  have t109p150 : 109 ∈ U ↔ 150 ∈ U :=
    ⟨(go 109 150 159 154 110 22 24 (by decide +kernel)),
     (go 150 109 111 20 110 63 6 (by decide +kernel))⟩
  have m109p150 := mark_eq t109p150
  have t74p142 : 74 ∈ U ↔ 142 ∈ U :=
    ⟨(go 74 142 160 145 112 1 45 (by decide +kernel)),
     (go 142 74 113 21 112 41 0 (by decide +kernel))⟩
  have m74p142 := mark_eq t74p142
  have mx : mark U 148 = 1 := by simp [mark,hx]
  have hd : 153 ∈ U := by
    by_contra hh
    have md : mark U 153 = 0 := by simp [mark,hh]
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl
    · have eq : cells (rowCode 6) ∩ OI.bits (OI.law 11) =
          {74,97,142,148,153,162} := by decide +kernel
      obtain ⟨n,hn⟩ := parity (by decide) sub eq hw
      simp [sum_insert] at hn
      omega
    · have eq : cells (rowCode 6) ∩ OI.bits (OI.law 15) =
          {74,97,109,118,125,142,148,150,153,157,162,170} := by decide +kernel
      obtain ⟨n,hn⟩ := parity (by decide) sub eq hw
      simp [sum_insert] at hn
      omega
  intro f hf
  have big : cells (rowCode 6) = {74,76,97,99,109,118,125,129,142,148,150,153,157,162,164,170} := by decide +kernel
  have hbig := zeroRows hf 6 (by decide)
  rw [big] at hbig
  simp [sum_insert] at hbig
  have z46 : f 99 + f 164 = 0 := by
    have ht := zeroRows hf 46 (by decide)
    rw [show cells (rowCode 46) = {99,164} by decide +kernel] at ht
    simpa [sum_insert] using ht
  have z48 : f 118 + f 170 = 0 := by
    have ht := zeroRows hf 48 (by decide)
    rw [show cells (rowCode 48) = {118,170} by decide +kernel] at ht
    simpa [sum_insert] using ht
  have z62 : f 125 + f 157 = 0 := by
    have ht := zeroRows hf 62 (by decide)
    rw [show cells (rowCode 62) = {125,157} by decide +kernel] at ht
    simpa [sum_insert] using ht
  have z88 : f 76 + f 129 = 0 := by
    have ht := zeroRows hf 88 (by decide)
    rw [show cells (rowCode 88) = {76,129} by decide +kernel] at ht
    simpa [sum_insert] using ht
  have z90 : f 97 + f 162 = 0 := by
    have ht := zeroRows hf 90 (by decide)
    rw [show cells (rowCode 90) = {97,162} by decide +kernel] at ht
    simpa [sum_insert] using ht
  have z110 : f 109 + f 150 = 0 := by
    have ht := zeroRows hf 110 (by decide)
    rw [show cells (rowCode 110) = {109,150} by decide +kernel] at ht
    simpa [sum_insert] using ht
  have z112 : f 74 + f 142 = 0 := by
    have ht := zeroRows hf 112 (by decide)
    rw [show cells (rowCode 112) = {74,142} by decide +kernel] at ht
    simpa [sum_insert] using ht
  have zd : f 148 + f 153 = 0 := by
    linarith only [hbig,z46,z48,z62,z88,z90,z110,z112]
  rw [onCells (by decide) sub hf]
  let g (j : ℕ) : ℝ := if j ∈ U then f j else 0
  change ∑ j ∈ cells (rowCode 6), g j = 0
  rw [big]
  simp [sum_insert]
  simp only [g,hx,hd,ite_true]
  linarith only [zd,
    restrictPair t99p164 z46,
    restrictPair t118p170 z48,
    restrictPair t125p157 z62,
    restrictPair t76p129 z88,
    restrictPair t97p162 z90,
    restrictPair t109p150 z110,
    restrictPair t74p142 z112]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
lemma witnessB (k : ℕ) (hk : k ∈ ({11,15} : Finset ℕ)) :
    lone (OI.bits (OI.law k)) := by
  apply makeLone 148 100 134 6 37 {6,17,22}
    _ (by decide) (by decide +kernel) (by decide +kernel)
  intro p hp
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl
  · exact caseB6 k hk
  · exact caseB17 k hk
  · exact caseB22 k hk

end
end RestoreRows

namespace RestoreRows
open Finset Orchard
noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
lemma caseC24 (k : ℕ) (hk : k ∈ ({9,13} : Finset ℕ))
    (U : Finset ℕ) (hu : U ∈ pool) (sub : U ⊆ r 24) (hx : 169 ∈ U)
    (hy : 81 ∉ U) (_hz : 124 ∉ U) (hw : Even (U ∩ OI.bits (OI.law k)).card) :
    spanTest keep U := by
  have go := LinkPair.force actual hu sub hx
  have t96p161 : 96 ∈ U ↔ 161 ∈ U :=
    ⟨(go 96 161 145 129 29 45 3 (by decide +kernel)),
     (go 161 96 28 4 29 123 105 (by decide +kernel))⟩
  have m96p161 := mark_eq t96p161
  have t39p162 : 39 ∈ U ↔ 162 ∈ U :=
    ⟨(go 39 162 154 125 91 24 9 (by decide +kernel)),
     (go 162 39 90 10 91 97 1 (by decide +kernel))⟩
  have m39p162 := mark_eq t39p162
  have t54p146 : 54 ∈ U ↔ 146 ∈ U :=
    ⟨(go 54 146 151 126 85 6 21 (by decide +kernel)),
     (go 146 54 84 3 85 79 2 (by decide +kernel))⟩
  have m54p146 := mark_eq t54p146
  have t82p170 : 82 ∈ U ↔ 170 ∈ U :=
    ⟨(go 82 170 149 128 49 4 1 (by decide +kernel)),
     (go 170 82 48 14 49 118 31 (by decide +kernel))⟩
  have m82p170 := mark_eq t82p170
  have m122 : mark U 122 = 0 := by
    have hn : 122 ∉ U := fun hi => hy (LinkPair.force actual hu sub hi 169 81 5 11 31 28 0 (by decide +kernel) hx)
    simp [mark,hn]
  have m156 : mark U 156 = 0 := by
    have hn : 156 ∉ U := fun hi => hy (LinkPair.force actual hu sub hi 169 81 5 11 31 28 0 (by decide +kernel) hx)
    simp [mark,hn]
  have mx : mark U 169 = 1 := by simp [mark,hx]
  have my : mark U 81 = 0 := by simp [mark,hy]
  exfalso
  simp only [mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl
  · have eq : cells (rowCode 24) ∩ OI.bits (OI.law 9) =
        {39,54,81,96,122,146,156,161,162,169} := by decide +kernel
    obtain ⟨n,hn⟩ := parity (by decide) sub eq hw
    simp [sum_insert] at hn
    omega
  · have eq : cells (rowCode 24) ∩ OI.bits (OI.law 13) =
        {39,54,81,82,146,162,169,170} := by decide +kernel
    obtain ⟨n,hn⟩ := parity (by decide) sub eq hw
    simp [sum_insert] at hn
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
lemma caseC11 (k : ℕ) (hk : k ∈ ({9,13} : Finset ℕ))
    (U : Finset ℕ) (hu : U ∈ pool) (sub : U ⊆ r 11) (hx : 169 ∈ U)
    (_hy : 81 ∉ U) (hz : 124 ∉ U) (hw : Even (U ∩ OI.bits (OI.law k)).card) :
    spanTest keep U := by
  have go := LinkPair.force actual hu sub hx
  have t0p15 : 0 ∈ U ↔ 15 ∈ U :=
    ⟨(go 0 15 170 1 147 31 6 (by decide +kernel)),
     (go 15 0 163 118 147 14 33 (by decide +kernel))⟩
  have m0p15 := mark_eq t0p15
  have t21p98 : 21 ∈ U ↔ 98 ∈ U :=
    ⟨(go 21 98 157 126 147 35 38 (by decide +kernel)),
     (go 98 21 167 52 147 6 147 (by decide +kernel))⟩
  have m21p98 := mark_eq t21p98
  have t57p125 : 57 ∈ U ↔ 125 ∈ U :=
    ⟨(go 57 125 164 120 149 11 10 (by decide +kernel)),
     (go 125 57 158 62 149 3 157 (by decide +kernel))⟩
  have m57p125 := mark_eq t57p125
  have t9p102 : 9 ∈ U ↔ 102 ∈ U :=
    ⟨(go 9 102 172 125 148 27 39 (by decide +kernel)),
     (go 102 9 169 64 148 88 144 (by decide +kernel))⟩
  have m9p102 := mark_eq t9p102
  have t51p107 : 51 ∈ U ↔ 107 ∈ U :=
    ⟨(go 51 107 119 53 146 13 147 (by decide +kernel)),
     (go 107 51 168 66 146 37 156 (by decide +kernel))⟩
  have m51p107 := mark_eq t51p107
  have t45p50 : 45 ∈ U ↔ 50 ∈ U :=
    ⟨(go 45 50 117 87 145 36 145 (by decide +kernel)),
     (go 50 45 165 122 145 29 8 (by decide +kernel))⟩
  have m45p50 := mark_eq t45p50
  have t67p96 : 67 ∈ U ↔ 96 ∈ U :=
    ⟨(go 67 96 155 114 145 34 132 (by decide +kernel)),
     (go 96 67 129 29 145 3 161 (by decide +kernel))⟩
  have m67p96 := mark_eq t67p96
  have t0p98 : 0 ∈ U ↔ 98 ∈ U :=
    ⟨(go 0 98 170 1 147 31 6 (by decide +kernel)),
     (go 98 0 167 52 147 6 147 (by decide +kernel))⟩
  have m0p98 := mark_eq t0p98
  have t4p82 : 4 ∈ U ↔ 82 ∈ U :=
    ⟨(go 4 82 174 123 149 7 16 (by decide +kernel)),
     (go 82 4 128 49 149 1 170 (by decide +kernel))⟩
  have m4p82 := mark_eq t4p82
  have t22p23 : 22 ∈ U ↔ 23 ∈ U :=
    ⟨(go 22 23 159 134 148 36 7 (by decide +kernel)),
     (go 23 22 162 116 148 18 34 (by decide +kernel))⟩
  have m22p23 := mark_eq t22p23
  have t51p118 : 51 ∈ U ↔ 118 ∈ U :=
    ⟨(go 51 118 119 53 146 13 147 (by decide +kernel)),
     (go 118 51 161 48 146 44 170 (by decide +kernel))⟩
  have m51p118 := mark_eq t51p118
  have t45p67 : 45 ∈ U ↔ 67 ∈ U :=
    ⟨(go 45 67 117 87 145 36 145 (by decide +kernel)),
     (go 67 45 155 114 145 34 132 (by decide +kernel))⟩
  have m45p67 := mark_eq t45p67
  have mx : mark U 169 = 1 := by simp [mark,hx]
  have mz : mark U 124 = 0 := by simp [mark,hz]
  exfalso
  simp only [mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl
  · have eq : cells (rowCode 11) ∩ OI.bits (OI.law 9) =
        {0,9,15,21,45,50,51,57,67,96,98,102,107,124,125,169} := by decide +kernel
    obtain ⟨n,hn⟩ := parity (by decide) sub eq hw
    simp [sum_insert] at hn
    omega
  · have eq : cells (rowCode 11) ∩ OI.bits (OI.law 13) =
        {0,4,22,23,45,51,67,82,98,118,124,169} := by decide +kernel
    obtain ⟨n,hn⟩ := parity (by decide) sub eq hw
    simp [sum_insert] at hn
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
lemma caseC5 (k : ℕ) (hk : k ∈ ({9,13} : Finset ℕ))
    (U : Finset ℕ) (hu : U ∈ pool) (sub : U ⊆ r 5) (hx : 169 ∈ U)
    (_hy : 81 ∉ U) (_hz : 124 ∉ U) (hw : Even (U ∩ OI.bits (OI.law k)).card) :
    spanTest keep U := by
  have go := LinkPair.force actual hu sub hx
  have t113p139 : 113 ∈ U ↔ 139 ∈ U :=
    ⟨(go 113 139 164 154 58 11 24 (by decide +kernel)),
     (go 139 113 59 17 58 32 26 (by decide +kernel))⟩
  have m113p139 := mark_eq t113p139
  have t28p134 : 28 ∈ U ↔ 134 ∈ U :=
    ⟨(go 28 134 160 151 61 1 6 (by decide +kernel)),
     (go 134 28 60 22 61 105 2 (by decide +kernel))⟩
  have m28p134 := mark_eq t28p134
  have t92p160 : 92 ∈ U ↔ 160 ∈ U :=
    ⟨(go 92 160 170 150 101 0 8 (by decide +kernel)),
     (go 160 92 100 18 101 119 3 (by decide +kernel))⟩
  have m92p160 := mark_eq t92p160
  have t80p152 : 80 ∈ U ↔ 152 ∈ U :=
    ⟨(go 80 152 152 21 109 17 0 (by decide +kernel)),
     (go 152 80 108 20 109 111 6 (by decide +kernel))⟩
  have m80p152 := mark_eq t80p152
  have mx : mark U 169 = 1 := by simp [mark,hx]
  have hd : 166 ∈ U := by
    by_contra hh
    have md : mark U 166 = 0 := by simp [mark,hh]
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl
    · have eq : cells (rowCode 5) ∩ OI.bits (OI.law 9) =
          {28,92,113,134,139,160,166,169} := by decide +kernel
      obtain ⟨n,hn⟩ := parity (by decide) sub eq hw
      simp [sum_insert] at hn
      omega
    · have eq : cells (rowCode 5) ∩ OI.bits (OI.law 13) =
          {28,80,113,134,139,152,166,169} := by decide +kernel
      obtain ⟨n,hn⟩ := parity (by decide) sub eq hw
      simp [sum_insert] at hn
      omega
  intro f hf
  have big : cells (rowCode 5) = {28,80,92,113,134,139,152,160,166,169} := by decide +kernel
  have hbig := zeroRows hf 5 (by decide)
  rw [big] at hbig
  simp [sum_insert] at hbig
  have z58 : f 113 + f 139 = 0 := by
    have ht := zeroRows hf 58 (by decide)
    rw [show cells (rowCode 58) = {113,139} by decide +kernel] at ht
    simpa [sum_insert] using ht
  have z61 : f 28 + f 134 = 0 := by
    have ht := zeroRows hf 61 (by decide)
    rw [show cells (rowCode 61) = {28,134} by decide +kernel] at ht
    simpa [sum_insert] using ht
  have z101 : f 92 + f 160 = 0 := by
    have ht := zeroRows hf 101 (by decide)
    rw [show cells (rowCode 101) = {92,160} by decide +kernel] at ht
    simpa [sum_insert] using ht
  have z109 : f 80 + f 152 = 0 := by
    have ht := zeroRows hf 109 (by decide)
    rw [show cells (rowCode 109) = {80,152} by decide +kernel] at ht
    simpa [sum_insert] using ht
  have zd : f 169 + f 166 = 0 := by
    linarith only [hbig,z58,z61,z101,z109]
  rw [onCells (by decide) sub hf]
  let g (j : ℕ) : ℝ := if j ∈ U then f j else 0
  change ∑ j ∈ cells (rowCode 5), g j = 0
  rw [big]
  simp [sum_insert]
  simp only [g,hx,hd,ite_true]
  linarith only [zd,
    restrictPair t113p139 z58,
    restrictPair t28p134 z61,
    restrictPair t92p160 z101,
    restrictPair t80p152 z109]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
lemma witnessC (k : ℕ) (hk : k ∈ ({9,13} : Finset ℕ)) :
    lone (OI.bits (OI.law k)) := by
  apply makeLone 169 81 124 5 30 {5,11,24}
    _ (by decide) (by decide +kernel) (by decide +kernel)
  intro p hp
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl
  · exact caseC5 k hk
  · exact caseC11 k hk
  · exact caseC24 k hk

end
end RestoreRows

namespace RestoreRows
open Finset Orchard
noncomputable section

lemma known {W : Finset ℕ} (hw : W ∈ OI.laws) :
    ∃ k ∈ range 16, W = OI.bits (OI.law k) := by
  obtain ⟨hs,he,h⟩ := mem_filter.mp hw
  exact OI.force W (mem_powerset.mp hs) he
    (fun j hj => h _ (mem_image_of_mem _ hj))

def table := (range 16).image fun k => OI.bits (OI.law k)

lemma lawList : OI.laws = table := by
  ext W
  exact ⟨fun hw => by
    obtain ⟨k,hk,rfl⟩ := known hw
    exact mem_image_of_mem _ hk, fun hw => by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hw
    exact OI.LawCheck.in_laws k hk⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
lemma totals : (table.erase ∅).card = 15 ∧
    ((table.erase ∅).filter fun W => 64 ∈ W).card = 8 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
lemma tags : ∀ k ∈ range 16, 64 ∈ OI.bits (OI.law k) →
    k ∈ ({1,3,5,7} : Finset ℕ) ∨ k ∈ ({11,15} : Finset ℕ) ∨ k ∈ ({9,13} : Finset ℕ) :=
  by decide +kernel

end
end RestoreRows

namespace RestoreRows
open Finset Orchard
noncomputable section

lemma criterion {W : Finset ℕ} (hw : W ∈ OI.laws) : lone W ↔ 64 ∈ W := by
  refine ⟨necessary at64 hw,?_⟩
  intro h
  obtain ⟨k,hk,rfl⟩ := known hw
  rcases tags k hk h with a|b|c
  · exact witnessA k a
  · exact witnessB k b
  · exact witnessC k c

open scoped Classical in
lemma result : (OI.laws.erase ∅).card = 15 ∧
    ((OI.laws.erase ∅).filter lone).card = 8 ∧
    ∀ W ∈ OI.laws.erase ∅, lone W ↔ ∀ i ∈ lost, Odd (r i ∩ W).card := by
  refine ⟨by rw [lawList];exact totals.1,?_,?_⟩
  · have eq : (OI.laws.erase ∅).filter lone =
        (OI.laws.erase ∅).filter (fun W => 64 ∈ W) := by
      ext W
      rw [mem_filter,mem_filter]
      exact and_congr_right (fun h => criterion (mem_erase.mp h).2)
    rw [eq,lawList]
    exact totals.2
  · intro W h
    have hw := (mem_erase.mp h).2
    rw [criterion hw]
    exact ⟨fun hs i hi => (corrected hi hw).mpr hs,
      fun t => (corrected (by decide : 30 ∈ lost) hw).mp (t _ (by decide))⟩

end
end RestoreRows
open Finset

theorem Conjectures.TriangleLogSaving.Oi04 : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 175
let tape : ℕ := 54746599855679912651685733722632347140997728338096719167556336130017400502713738083430194004153302011736869809812167123308899679099156269244821314666230228390551431421841225306793323903662497776984016751803423100555890997335082998491634892505063619706175210282831115530262657260705985009593820381796018164826189080098071626425489520872934157787841503564563923208638359270366780245143259556960083176045911592715155061550648598325559588608668434627839261128003343434098670435082476151360102981651971295550092193129713765507707285132690332604500169730867043813036712781266731231404832691405334023362013404529550884039496944925306195249404766792102028923909356571525648162102403917010718452789102240316090116828551875455184701730811277267523596034390510909931419477343593129695346623901329780818568726130391755063762203810575324981445854121821963960029579939834525249631021696310559340493895359014561925576420510854678229314939101711213100662489352685126733419498172372718611829603586878256994689660078461862826517368399174798798732032780987338324689801187552993684467595480476681310969073392220019030861329202627852679900909828290776719866443252922858237862423601746867899152126905434432988593975623349134618998591530431696930429533542102224375595287123062943554604203104455125998087185181278268104243779950552824459338944633791678968988667379744200092952040485586381328928027145540840531600177662486649117311334148790841354592187263811987294401046034679068738151703211304737767438438494964666213434294590423651959972889251570713864715219161058130438828066668303268788825558358683028360800570844712305921538484822704402527138027090421814842030489388477717132521464902159689190306192441587002062898508028035952212067185316969412418592086090751572318967976647147591670589926441258887821322217754325257184988159100295740887148841821145939396622261207898231176384162351330606772619496253830947392958058049128982352424698846081397268525193871869287255602539554091750580491802272923370730280565422645471496197656728367368941663471370150223146547593031423076748759746890141947501279865988407300275477934017884302230864398005159073456203993146288244910522367414057238203323999844451770546712571843963536192765651955176866368887046157167679556040302005137607146596639656513947577112269653648573066443003824251791226498692775491202071150326892357971015073909150961746486307065926421650654605197695914244236187739731973962227282015360030105209750207647123792940396852468084381191170
let r := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let lost : Finset ℕ := {30,37,47,103,121,173}
let keep := I \ lost
let B := keep.image r
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ i ∈ D, if i ∈ U then -w i else w i
let pool := D.powerset.filter fun U =>
  U.Nonempty ∧ U.card ≤ 85 ∧ U ∉ B ∧
  ¬ ∃ F ∈ (insert U B).powersetCard 4, ∃ m : ℕ → ℝ,
    (∀ i ∈ D, 0 < m i) ∧ ∀ V ∈ F, lin V m = 0
let spanTest := fun (L : Finset ℕ) (U : Finset ℕ) =>
  ∀ w : ℕ → ℝ, (∀ i ∈ L, lin (r i) w = 0) → lin U w = 0
let laws := D.powerset.filter fun W =>
  Even W.card ∧ ∀ U ∈ B, Even (U ∩ W).card
let sep := fun (U : Finset ℕ) (x y : ℕ) => (x ∈ U ↔ y ∉ U)
let lone := fun W =>
  ∃ x ∈ D, ∃ y ∈ D, ∃ z ∈ D, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    (B.filter fun U => sep U x y ∧ sep U x z).card = 1 ∧
    ∀ U ∈ pool, Even (U ∩ W).card → sep U x y → sep U x z → spanTest keep U
let nonempty := laws.erase ∅
nonempty.card = 15 ∧ (nonempty.filter lone).card = 8 ∧
  ∀ W ∈ nonempty, lone W ↔ ∀ i ∈ lost, Odd (r i ∩ W).card) := by
  have con := RestoreRows.result
  intro d i t g lost0 keep0 b lin0 pool0 span0 laws0 sep0 lone0 nonempty
  have er : g = Orchard.r := by
    funext j
    ext x
    simp only [g,Orchard.r,mem_filter]
    rfl
  have eb : b = Orchard.B := by
    ext u
    simp only [b, Orchard.B, er, keep0, Orchard.keep, lost0, Orchard.lost,
      mem_image,mem_sdiff,mem_insert,mem_singleton]
    rfl
  have el : lin0 = Orchard.lin := by
    funext U w
    unfold lin0 Orchard.lin
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ U <;> simp only [hx,ite_true,ite_false]
  have ep : pool0 = Orchard.pool := by
    ext U
    simp only [pool0,Orchard.pool,mem_filter,eb,el,Finset.mem_powersetCard,Finset.subset_iff,
      Finset.mem_insert]
    rfl
  have et : span0 = Orchard.spanTest := by
    funext L U
    unfold span0 Orchard.spanTest
    rw [el,er]
  have eInt (U V : Finset ℕ) :
      @Min.min _ (@Finset.instMin ℕ fun a b => Classical.propDecidable (a = b)) U V =
      @Min.min _ (@Finset.instMin ℕ instDecidableEqNat) U V := by
    ext x
    simp only [mem_inter]
  have elo : lost0 = Orchard.lost := by
    ext z
    simp only [lost0,Orchard.lost,mem_insert,mem_singleton]
  have ek : keep0 = Orchard.keep := by
    ext z
    simp only [keep0,Orchard.keep,mem_sdiff,elo]
    rfl
  have eL : laws0 = OI.laws := by
    ext W
    simp only [laws0,OI.laws,mem_filter,eb,eInt]
    rfl
  have en : nonempty = OI.laws.erase ∅ := by
    ext U
    simp only [nonempty,mem_erase,eL]
  have eo : lone0 = RestoreRows.lone := by
    funext W
    simp only [lone0,RestoreRows.lone,eb,ep,et,ek,eInt]
    apply propext
    refine exists_congr fun x => and_congr_right fun _ => exists_congr fun y =>
      and_congr_right fun _ => exists_congr fun z => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    apply and_congr
    · apply iff_of_eq
      apply congrArg (· = 1)
      apply congrArg card
      ext U
      simp only [mem_filter]
      rfl
    · rfl
  rw [en]
  refine ⟨con.1,?_,?_⟩
  · apply Eq.trans _ con.2.1
    apply congrArg card
    ext U
    simp only [mem_filter,eo]
  · simp only [eo,er,elo,eInt]
    exact con.2.2
