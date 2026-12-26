import Conjectures.TriangleLogSaving.Ot01.Distinct

namespace OT01
open Finset
open scoped Classical

namespace Balanced



/- Adapt Ou02.PositiveMass and the sign argument of Ok01.Coverage.
   A strictly nested pair cannot both bisect positive mass.
   A disjoint pair must cover the domain. Four bisectors with no point in
   three cuts must together cover the domain. -/
private def edge (a b : ℕ) : Bool :=
  let c := a &&& b
  ((c != a && c != b) || a == b) && (c != 0 || (a ||| b) == 2^171 - 1)

private def triple (a b c d : ℕ) : Bool :=
  ((a &&& b &&& (c ||| d)) ||| (c &&& d &&& (a ||| b))) != 0 ||
  (a ||| b ||| c ||| d) == 2^171 - 1

/- Membership bitsets allow one enumeration over the union of all 41
   families. Two cuts can occur in a common quadruple only if some
   family contains both. The retained rows occur in every family. -/
private def members (a : ℕ) : ℕ :=
  if a == 0x100000000002000000000000000000000000000000 then 0x1e00 else
  if a == 0x1000800000000800000000000000000000 then 0x1 else
  if a == 0x401000800000000100000000000000000000 then 0x2222222222 else
  if a == 0x44100000000000000000000 then 0x4444444445 else
  if a == 0x400000000000000900000000000000000000 then 0x8888888888 else
  if a == 0x1000800000044900000000000000000000 then 0x11111111110 else
  if a == 0x800000000000000000000400000000000 then 0x1fffffffe00 else
  if a == 0x100000000802000000000000000000400000000000 then 0x1ff else
  if a == 0x8000000040000000 then 0x1e else
  if a == 0x100000000002000000000000000000080040840000 then 0x1e000 else
  if a == 0x8000000040020000 then 0x1e0 else
  if a == 0x10000000000200020000000000000000000010c000 then 0x1e0000 else
  if a == 0x10000000000200020000000000000008004094c000 then 0x1e00000 else
  if a == 0x400000000000000000000000000000001000 then 0x11111111111 else
  if a == 0x1000800000044000000000000000001000 then 0x8888888888 else
  if a == 0x401000800000000800000000000000001000 then 0x4444444444 else
  if a == 0x44800000000000000001000 then 0x2222222222 else
  if a == 0x100000000002020000000000000600020000000800 then 0x1e000000 else
  if a == 0x1000000000020200000000000006000a0040840800 then 0x1e0000000 else
  if a == 0x10000000000202020000000000060002000010c800 then 0x1e00000000 else
  if a == 0x1000000000020202000000000006000a004094c800 then 0x1e000000000 else
  if a == 0x208000000000000000008000000040020001 then 0x1fffffffe01 else
  if a == 0x208000000000000000000000000000020001 then 0x1e else
  if a == 0x208000000000000000000000000000000001 then 0x1e0 else
  2^41 - 1

private def along (a : ℕ) (xs : List ℕ) : List ℕ :=
  xs.filter fun b => decide (a < b) && edge a b && (members a &&& members b) != 0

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

private lemma reject (k : ℕ) (hp : ∀ x ∈ D, 0 < m x) (n : ℕ) (q : Finset ℕ)
    (xs z : List ℕ) (hq : q.card = n) (hlen : z.length + n = 4)
    (hin : ∀ i ∈ q, i ∈ xs) (hh : ∀ i ∈ q, (members i).testBit k = true)
    (hz : ∀ i ∈ q ∪ z.toFinset, Zero m i) :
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
      have ov : members i &&& members j ≠ 0 := by
        intro h
        have both := congrArg (fun z : ℕ => z.testBit k) h
        simp [Nat.testBit_and,hh i hi,hh j hj'] at both
      exact List.mem_filter.mpr ⟨hin j hj',by
        simp only [decide_eq_true hlt,Bool.true_and,compatible hp (hz' i hi) (hz' j hj'),
          bne_iff_ne.mpr ov]⟩
    have hno := ih (q.erase i) _ (i::z) (by rw [card_erase_of_mem hi,hq,Nat.succ_sub_one])
      (by simp only [List.length_cons]; omega) hstep (fun j hj => hh j (mem_erase.mp hj).2)
      (by rw [heq]; exact hz)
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

private def old := ((List.range 175).filter fun i => decide (i ∉ L)).map (K.code false)
private def extras : List ℕ := [
  0x300000000000000000000000000000000000000000,
  0x14000000000000000000000000000000000000000,
  0x2000000000050000000000000000000000000000000,
  0x100000000002000000000000000000000000000000,
  0x4000080000000000080000000000000000000000,
  0x1000800000000800000000000000000000,
  0x401000800000000100000000000000000000,
  0x44100000000000000000000,
  0x400000000000000900000000000000000000,
  0x1000800000044900000000000000000000,
  0x10004000000000000000000080000000000000,
  0x800000000000000000000400000000000,
  0x100000000802000000000000000000400000000000,
  0x8000000040000000,
  0x100000000002000000000000000000080040840000,
  0x8000000040020000,
  0x10000000000200020000000000000000000010c000,
  0x10000000000200020000000000000008004094c000,
  0x400000000000000000000000000000001000,
  0x1000800000044000000000000000001000,
  0x401000800000000800000000000000001000,
  0x44800000000000000001000,
  0x100000000002020000000000000600020000000800,
  0x1000000000020200000000000006000a0040840800,
  0x10000000000202020000000000060002000010c800,
  0x1000000000020202000000000006000a004094c800,
  0x2e38100084500869210101940a412a9b0361280a400,
  0x208000000000000000008000000040020001,
  0x208000000000000000000000000000020001,
  0x208000000000000000000000000000000001]

private def fixed := old ++ extras

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private lemma old_members : ∀ i ∈ I \ L, members (K.code false i) = 2^41 - 1 :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private lemma added : ∀ n ∈ budgets, ∀ i ∈ ix n,
    mark (cand i) ∈ extras ∧ (members (mark (cand i))).testBit n = true := by
  decide +kernel

private lemma covered {n : ℕ} (h : n ∈ budgets) {C : Finset ℕ} (hc : C ∈ B ∪ H n) :
    C ⊆ D ∧ mark C ∈ fixed ∧ (members (mark C)).testBit n = true := by
  rcases mem_union.mp hc with hc | hc
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
    have h0 := mem_sdiff.mp hi
    rw [mark_row hi,old_members i hi,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    refine ⟨filter_subset _ _,List.mem_append.mpr (.inl ?_),mem_range.mp h⟩
    exact List.mem_map.mpr ⟨i,List.mem_filter.mpr
      ⟨List.mem_range.mpr (mem_range.mp h0.1),decide_eq_true h0.2⟩,rfl⟩
  · refine ⟨(basicH h C hc).1,?_⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
    have h0 := added n h i hi
    exact ⟨List.mem_append.mpr (.inr h0.1),h0.2⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
private theorem initial : check 4 fixed [] = true := by decide +kernel

theorem all_free {k : ℕ} (hk : k ∈ budgets) : free (B ∪ H k) := by
  apply Finset.eq_empty_of_forall_notMem
  intro F hF
  obtain ⟨hsub,m,hp,hz⟩ := mem_filter.mp hF
  obtain ⟨hs,h4⟩ := mem_powersetCard.mp hsub
  let q := F.image mark
  have hq : q.card = 4 := (card_image_of_injective F mark_inj).trans h4
  have hqz : ∀ a ∈ q, Zero m a := by
    intro a ha
    obtain ⟨U,hU,rfl⟩ := mem_image.mp ha
    refine ⟨mark_lt (covered hk (hs hU)).1,?_⟩
    rw [← hz U hU]
    exact sum_congr rfl fun x _ => by simp only [signed,mem_mark]
  have hcov : ∀ a ∈ q, a ∈ fixed ∧ (members a).testBit k = true := by
    intro a ha
    obtain ⟨U,hU,rfl⟩ := mem_image.mp ha
    exact (covered hk (hs hU)).2
  have e := reject k hp 4 q fixed [] hq rfl (fun a h => (hcov a h).1)
    (fun a h => (hcov a h).2) (by simpa using hqz)
  exact Bool.false_ne_true (e.symm.trans initial)

end Balanced
end OT01
