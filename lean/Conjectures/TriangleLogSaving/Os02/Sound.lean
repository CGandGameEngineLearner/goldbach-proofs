import Conjectures.TriangleLogSaving.Os02.Distinct

namespace OS02
open Finset
open scoped Classical

namespace Lower

/- The parity check uses XOR certificates as in Ol04.LawCert, with the
   erased set and the target cuts of this problem. -/
open OL.Law

private def combine : List ℕ → ℕ
  | [] => 0
  | i :: xs => (if i = 175 then full else OL.R i) ^^^ combine xs

private def sources (v : ℕ) := (List.range 176).filter fun i =>
  v.testBit i && (i == 175 || decide (i ∉ L))

private lemma validDot {W : Finset ℕ} (hW : W ∈ laws) {xs : List ℕ}
    (hx : ∀ i ∈ xs, i = 175 ∨ i ∈ I \ L) : dot (combine xs) (mark W) = false := by
  obtain ⟨hs,he,hb⟩ := mem_filter.mp hW
  have hsub := mem_powerset.mp hs
  have hw : ∀ x ∈ D, (mark W).testBit x = true ↔ x ∈ W := fun x _ => mem_mark W x
  induction xs with
  | nil =>
    have h : ∀ x ∈ D, (0 : ℕ).testBit x = true ↔ x ∈ (∅ : Finset ℕ) := by simp
    exact (dot_spec hsub h hw).mpr (by simp)
  | cons i xs ih =>
    have hrow : dot (if i = 175 then full else OL.R i) (mark W) = false := by
      rcases hx i (List.mem_cons_self ..) with rfl|hi
      · rw [ite_eq_left rfl,dot_spec hsub full_eq hw,inter_eq_right.mpr (show W ⊆ OL.D from hsub)]
        exact he
      · have hiI := (mem_sdiff.mp hi).1
        have hn : i ≠ 175 := ne_of_lt (mem_range.mp hiI)
        rw [ite_eq_right hn,dot_spec hsub (OL.R_eq _ hiI) hw]
        exact hb _ (mem_image.mpr ⟨i,hi,rfl⟩)
    rw [combine,dot_add,hrow,ih (fun j hj => hx j (List.mem_cons_of_mem _ hj))]
    rfl

private lemma good {C : Finset ℕ} {v : ℕ} (hc : combine (sources v) = mark C) : ok C := by
  intro W hW
  have hv : ∀ i ∈ sources v, i = 175 ∨ i ∈ I \ L := by
    intro i hi
    simp only [sources,List.mem_filter,List.mem_range,Bool.and_eq_true,Bool.or_eq_true,
      beq_iff_eq,decide_eq_true_eq] at hi
    rcases hi.2.2 with h | h
    · exact .inl h
    · by_cases h' : i = 175
      · exact .inl h'
      · exact .inr (mem_sdiff.mpr ⟨mem_range.mpr (by omega : i < 175),h⟩)
  have hz := validDot hW hv
  rw [hc] at hz
  exact (dot_spec (U := C) (u := mark C) (w := mark W)
    (mem_powerset.mp (mem_filter.mp hW).1) (fun x _ => mem_mark C x)
    (fun x _ => mem_mark W x)).mp hz

/- Adapt the sign and enumeration argument of Ok01.Coverage to arbitrary
   171-bit cut masks. A strictly nested pair cannot both bisect positive mass.
   A disjoint pair must cover the domain. Four bisectors with no point in
   three cuts must together cover the domain. -/
private def edge (a b : ℕ) : Bool :=
  let c := a &&& b
  ((c != a && c != b) || a == b) && (c != 0 || (a ||| b) == 2^171 - 1)

private def triple (a b c d : ℕ) : Bool :=
  ((a &&& b &&& (c ||| d)) ||| (c &&& d &&& (a ||| b))) != 0 ||
  (a ||| b ||| c ||| d) == 2^171 - 1

private def along (a : ℕ) (xs : List ℕ) : List ℕ :=
  xs.filter fun b => decide (a < b) && edge a b

private def check : ℕ → List ℕ → List ℕ → Bool
  | 0, _, [a,b,c,d] => !(triple a b c d)
  | 0, _, _ => true
  | n+1, xs, z => xs.all fun a => check n (along a xs) (a :: z)

private def signed (m : ℕ → ℝ) (a x : ℕ) : ℝ := if a.testBit x then -m x else m x
private def Zero (m : ℕ → ℝ) (a : ℕ) := a < 2^171 ∧ ∑ x ∈ D, signed m a x = 0

private lemma rig {f g : ℕ → ℝ} (h : ∀ x ∈ D, f x ≤ g x)
    (he : ∑ x ∈ D, f x = ∑ x ∈ D, g x) : ∀ x ∈ D, f x = g x := by
  intro x hx
  by_contra hn
  exact (ne_of_lt (sum_lt_sum h ⟨x, hx, lt_of_le_of_ne (h x hx) hn⟩)) he

variable {m : ℕ → ℝ} {a b c d : ℕ}

private lemma high (ha : Zero m a) {x : ℕ} (hx : ¬x < 171) : a.testBit x = false := by
  rw [← Nat.mod_eq_of_lt ha.1, Nat.testBit_mod_two_pow, decide_eq_false hx, Bool.false_and]

private lemma nested (hp : ∀ x ∈ D, 0 < m x) (ha : Zero m a) (hb : Zero m b)
    (hs : a &&& b = a) : a = b := by
  have le : ∀ x ∈ D, signed m b x ≤ signed m a x := by
    intro x hx
    have ht : (a.testBit x && b.testBit x) = a.testBit x :=
      (Nat.testBit_and _ _ _).symm.trans (congrArg (fun u : ℕ => u.testBit x) hs)
    cases h1 : a.testBit x <;> cases h2 : b.testBit x <;>
      simp [h1,h2,signed] at ht ⊢
    linarith [hp x hx]
  apply Nat.eq_of_testBit_eq
  intro x
  by_cases hx : x < 171
  · have hd : x ∈ D := mem_range.mpr hx
    have e := rig le (by rw [ha.2, hb.2]) x hd
    cases h1 : a.testBit x <;> cases h2 : b.testBit x <;>
      simp [h1,h2,signed] at e ⊢ <;> linarith [hp x hd]
  · rw [high ha hx, high hb hx]

private lemma cover (hp : ∀ x ∈ D, 0 < m x) (ha : Zero m a) (hb : Zero m b)
    (hs : a &&& b = 0) : a ||| b = 2^171 - 1 := by
  have le : ∀ x ∈ D, -signed m b x ≤ signed m a x := by
    intro x hx
    have ht := congrArg (fun u : ℕ => u.testBit x) hs
    change (a &&& b).testBit x = (0 : ℕ).testBit x at ht
    cases h1 : a.testBit x <;> cases h2 : b.testBit x <;>
      simp [Nat.testBit_and,h1,h2,signed] at ht ⊢
    linarith [hp x hx]
  apply Nat.eq_of_testBit_eq
  intro x
  rw [Nat.testBit_or, Nat.testBit_two_pow_sub_one]
  by_cases hx : x < 171
  · have hd : x ∈ D := mem_range.mpr hx
    have e := rig le (by rw [sum_neg_distrib, ha.2, hb.2, neg_zero]) x hd
    cases h1 : a.testBit x <;> cases h2 : b.testBit x <;>
      simp [h1,h2,hx,signed] at e ⊢
    linarith [hp x hd]
  · simp [high ha hx, high hb hx, hx]

private lemma compatible (hp : ∀ x ∈ D, 0 < m x) (ha : Zero m a) (hb : Zero m b) :
    edge a b = true := by
  have h := nested hp hb ha
  rw [Nat.and_comm b a] at h
  simp only [edge, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
  exact ⟨or_iff_not_imp_right.mpr fun hn => ⟨mt (nested hp ha hb) hn, mt h (Ne.symm hn)⟩,
    or_iff_not_imp_left.mpr fun hn => cover hp ha hb (not_not.mp hn)⟩

private lemma four (hp : ∀ x ∈ D, 0 < m x) (ha : Zero m a) (hb : Zero m b)
    (hc : Zero m c) (hd : Zero m d) : triple a b c d = true := by
  simp only [triple, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
  apply or_iff_not_imp_left.mpr
  intro h
  have hz := not_not.mp h
  let f := fun x => signed m a x + signed m b x + signed m c x + signed m d x
  have hsum : ∑ x ∈ D, f x = 0 := by
    simp only [f, sum_add_distrib, ha.2, hb.2, hc.2, hd.2, add_zero]
  have hn : ∀ x ∈ D, 0 ≤ f x := by
    intro x hx
    have ht := congrArg (fun v : ℕ => v.testBit x) hz
    simp only [Nat.testBit_or,Nat.testBit_and] at ht
    have hm := hp x hx
    cases e1 : a.testBit x <;> cases e2 : b.testBit x <;>
      cases e3 : c.testBit x <;> cases e4 : d.testBit x <;>
      simp [e1,e2,e3,e4,f,signed] at ht ⊢ <;> linarith only [hm]
  apply Nat.eq_of_testBit_eq
  intro x
  simp only [Nat.testBit_or, Nat.testBit_two_pow_sub_one]
  by_cases hx : x < 171
  · have hm : x ∈ D := mem_range.mpr hx
    have e := rig (f := fun _ => 0) (g := f) hn (by rw [hsum,sum_const_zero]) x hm
    by_contra hh
    simp [hx] at hh
    simp [f,signed,hh] at e
    linarith [hp x hm]
  · simp [high ha hx, high hb hx, high hc hx, high hd hx, hx]

private lemma reject (hp : ∀ x ∈ D, 0 < m x) (n : ℕ) (q : Finset ℕ)
    (xs z : List ℕ) (hq : q.card = n) (hlen : z.length + n = 4)
    (hin : ∀ i ∈ q, i ∈ xs) (hz : ∀ i ∈ q ∪ z.toFinset, Zero m i) :
    check n xs z = false := by
  induction n generalizing q xs z with
  | zero =>
    obtain ⟨d,c,b,a,rfl⟩ : ∃ d c b a, z = [d,c,b,a] := by
      rcases z with _|⟨d,z⟩
      · simp at hlen
      rcases z with _|⟨c,z⟩
      · simp at hlen
      rcases z with _|⟨b,z⟩
      · simp at hlen
      rcases z with _|⟨a,z⟩
      · simp at hlen
      simp only [List.length_cons] at hlen
      have he : z = [] := List.length_eq_zero_iff.mp (by omega)
      subst z
      exact ⟨d,c,b,a,rfl⟩
    have h4 := four hp (hz d (by simp)) (hz c (by simp)) (hz b (by simp))
      (hz a (by simp))
    simp only [check,h4,Bool.not_true]
  | succ n ih =>
    have hne : q.Nonempty := card_pos.mp (by omega)
    let i := q.min' hne
    have hi : i ∈ q := min'_mem _ hne
    have heq : q.erase i ∪ (i::z).toFinset = q ∪ z.toFinset := by
      ext j
      simp only [mem_union,mem_erase,List.mem_toFinset,List.mem_cons]
      by_cases h : j = i
      · subst j
        simp [hi]
      · simp [h]
    have hz' : ∀ j ∈ q, Zero m j := fun j hj => hz j (mem_union_left _ hj)
    have hstep : ∀ j ∈ q.erase i, j ∈ along i xs := by
      intro j hj
      obtain ⟨hne', hj'⟩ := mem_erase.mp hj
      have hlt : i < j := lt_of_le_of_ne (min'_le q j hj') (Ne.symm hne')
      exact List.mem_filter.mpr ⟨hin j hj',by
        simp only [decide_eq_true hlt,Bool.true_and,compatible hp (hz' i hi) (hz' j hj')]⟩
    have hno := ih (q.erase i) _ (i::z) (by rw [card_erase_of_mem hi,hq,Nat.succ_sub_one])
      (by simp only [List.length_cons]; omega) hstep (by rw [heq]; exact hz)
    rw [check,Bool.eq_false_iff]
    intro h
    have := List.all_eq_true.mp h i (hin i hi)
    exact Bool.false_ne_true (hno.symm.trans this)

lemma mark_inj : Function.Injective mark := by
  intro C V he
  ext x
  rw [← mem_mark,← mem_mark,he]

lemma mark_lt {C : Finset ℕ} (h : C ⊆ D) : mark C < 2^171 := by
  have he : mark C = mark C % 2^171 := by
    apply Nat.eq_of_testBit_eq
    intro x
    rw [Nat.testBit_mod_two_pow]
    by_cases hx : x < 171
    · simp [hx]
    · have hn : x ∉ C := fun hc => hx (mem_range.mp (h hc))
      simp [hx,Bool.eq_false_iff,mem_mark,hn]
  exact he.trans_lt (Nat.mod_lt _ (by positivity))

lemma mark_row {i : ℕ} (hi : i ∈ I) : mark (r i) = OL.R i := by
  apply Nat.eq_of_testBit_eq
  intro x
  by_cases hx : x < 171
  · apply Bool.eq_iff_iff.mpr
    rw [mem_mark]
    exact (OL.R_eq _ hi x (mem_range.mpr hx)).symm
  · have hn : x ∉ r i := fun hc => hx (mem_range.mp (mem_filter.mp hc).1)
    rw [OL.R,Nat.testBit_mod_two_pow,decide_eq_false hx,Bool.false_and,Bool.eq_false_iff]
    exact fun he => hn ((mem_mark _ _).mp he)

private def old := ((List.range 175).filter fun i => decide (i ∉ L)).map OL.R

private lemma mem_old {U : Finset ℕ} (hu : U ∈ B) : mark U ∈ old := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain ⟨hiI,hiL⟩ := mem_sdiff.mp hi
  exact List.mem_map.mpr ⟨i,List.mem_filter.mpr
    ⟨List.mem_range.mpr (mem_range.mp hiI),decide_eq_true hiL⟩,(mark_row hiI).symm⟩

private def witness : ℕ → ℕ
  | 0 => 0xf800000000000000000000000000000000040000
  | 1 => 0x100000000044004002000
  | 2 => 0x8800880000280220000400000
  | 3 => 0x800000442200000011000020000
  | 4 => 0x3e000000000000000000000000000000000800
  | 5 => 0x1f0000000000000000000000000000000000080000
  | 6 => 0x1c000000000000000000000000000002
  | 7 => 0x108d48019599a0fdf54d5c9225c2e078444b3d4089cf
  | 8 => 0x3fffe31
  | 9 => 0x106e0fcf9bc99de64544f682e2015027478ba14017cf
  | _ => 0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
private theorem verify : ∀ i ∈ range 10, cand i ⊆ D ∧ (cand i).card ≤ 85 ∧
    mark (cand i) ∉ old ∧ combine (sources (witness i)) = mark (cand i) := by
  decide +kernel

theorem ok_first {i : ℕ} (hi : i < 10) : ok (cand i) :=
  good ((verify i (mem_range.mpr hi)).2.2.2)

private def extension (n : ℕ) := old ++ (((List.range 15).filter fun i => decide (i ∈ ix n)).map fun i => mark (cand i))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
private theorem passed6 : check 4 (extension 6) [] = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
private theorem passed7 : check 4 (extension 7) [] = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
private theorem passed8 : check 4 (extension 8) [] = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
private theorem passed9 : check 4 (extension 9) [] = true := by decide +kernel

private theorem passed {n : ℕ} (hn : n ∈ budgets) : check 4 (extension n) [] = true := by
  simp only [budgets,mem_insert,mem_singleton] at hn
  rcases hn with rfl|rfl|rfl|rfl
  · exact passed6
  · exact passed7
  · exact passed8
  · exact passed9

lemma safe {t : ℕ} (hn : t ∈ budgets) : free (B ∪ H t) := by
  apply Finset.eq_empty_of_forall_notMem
  intro F hF
  obtain ⟨hsub,m,hp,hz⟩ := mem_filter.mp hF
  obtain ⟨hs,h4⟩ := mem_powersetCard.mp hsub
  let q := F.image mark
  have hq : q.card = 4 := (card_image_of_injective F mark_inj).trans h4
  have hqz : ∀ a ∈ q, Zero m a := by
    intro a ha
    obtain ⟨U,hU,rfl⟩ := mem_image.mp ha
    refine ⟨mark_lt ?_,?_⟩
    · rcases mem_union.mp (hs hU) with hu|hu
      · obtain ⟨i,_,rfl⟩ := mem_image.mp hu
        exact filter_subset _ _
      · exact (basicH hn _ hu).1
    · rw [← hz U hU]
      exact sum_congr rfl fun x _ => by simp only [signed,mem_mark]
  have hext : ∀ a ∈ q, a ∈ extension t := by
    intro a ha
    obtain ⟨U,hU,rfl⟩ := mem_image.mp ha
    apply List.mem_append.mpr
    rcases mem_union.mp (hs hU) with hu|hu
    · exact .inl (mem_old hu)
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      exact .inr (List.mem_map.mpr ⟨i,List.mem_filter.mpr
        ⟨List.mem_range.mpr (mem_range.mp (ix_subset hn hi)),decide_eq_true hi⟩,rfl⟩)
  have ht := reject hp 4 q (extension t) [] hq rfl hext (by simpa using hqz)
  exact Bool.false_ne_true (ht.symm.trans (passed hn))

end Lower


end OS02
