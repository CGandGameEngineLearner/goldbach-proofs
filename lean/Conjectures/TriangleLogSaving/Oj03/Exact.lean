import Mathlib
import Conjectures.TriangleLogSaving.Oj03.Data

namespace J
open scoped Classical
def R (i : ℕ) := D.filter fun x => (code i).testBit x = true
open Finset
def upEdge (i j : ℕ) : Bool :=
  let a := code i
  let b := code j
  let c := a &&& b
  ((c != a && c != b) || a == b) && (c != 0 || (a ||| b) == 2^171 - 1)
def upTri (a b c d : ℕ) : Bool :=
  ((a &&& b &&& (c ||| d)) ||| (c &&& d &&& (a ||| b))) != 0 ||
  (a ||| b ||| c ||| d) == 2^171 - 1
def upLeaves : List ℕ → List (List ℕ)
  | [d,c,b,a] =>
    if upTri (code a) (code b) (code c) (code d) then [[a,b,c,d]] else []
  | _ => []
def upScan : ℕ → List ℕ → List ℕ → List (List ℕ)
  | 0, _, z => upLeaves z
  | n+1, ns, z => ns.flatMap fun i =>
    upScan n (ns.filter fun j => decide (i < j) && upEdge i j) (i :: z)
theorem upRig {f g : ℕ → ℝ} (h : ∀ x ∈ D, f x ≤ g x)
    (he : ∑ x ∈ D, f x = ∑ x ∈ D, g x) : ∀ x ∈ D, f x = g x := by
  intro x hx
  by_contra hn
  exact (ne_of_lt (sum_lt_sum h ⟨x, hx, lt_of_le_of_ne (h x hx) hn⟩)) he

def upM (i : ℕ) (m : ℕ → ℝ) (x : ℕ) : ℝ := if (code i).testBit x then -m x else m x

theorem upMzero {m : ℕ → ℝ} {i : ℕ} (h : lin (R i) m = 0) :
    ∑ x ∈ D, upM i m x = 0 := by
  rw [← h]
  exact sum_congr rfl fun x hx => by simp [R, upM, hx]

theorem upMono {m : ℕ → ℝ} {i j : ℕ} (hp : ∀ x ∈ D, 0 < m x)
    (hi : lin (R i) m = 0) (hj : lin (R j) m = 0)
    (hs : code i &&& code j = code i) : code i = code j := by
  have hs' (x : ℕ) : ((code i).testBit x && (code j).testBit x) = (code i).testBit x :=
    (Nat.testBit_and _ _ _).symm.trans (congrArg (fun a : ℕ => a.testBit x) hs)
  have le : ∀ x ∈ D, upM j m x ≤ upM i m x := by
    intro x hx
    have ht := hs' x
    cases h1 : (code i).testBit x <;> cases h2 : (code j).testBit x <;>
      simp [h1,h2,upM] at ht ⊢
    linarith [hp x hx]
  apply Nat.eq_of_testBit_eq
  intro x
  by_cases hx : x < 171
  · have hd : x ∈ D := mem_range.mpr hx
    have e := upRig le (by rw [upMzero hi, upMzero hj]) x hd
    cases h1 : (code i).testBit x <;> cases h2 : (code j).testBit x <;>
      simp [h1,h2,upM] at e ⊢ <;> linarith [hp x hd]
  · unfold code
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    simp [hx]

theorem upCover {m : ℕ → ℝ} {i j : ℕ} (hp : ∀ x ∈ D, 0 < m x)
    (hi : lin (R i) m = 0) (hj : lin (R j) m = 0)
    (hs : code i &&& code j = 0) : code i ||| code j = 2^171 - 1 := by
  have le : ∀ x ∈ D, -upM j m x ≤ upM i m x := by
    intro x hx
    have ht := congrArg (fun a : ℕ => a.testBit x) hs
    change (code i &&& code j).testBit x = (0 : ℕ).testBit x at ht
    cases h1 : (code i).testBit x <;> cases h2 : (code j).testBit x <;>
      simp [Nat.testBit_and,h1,h2,upM] at ht ⊢
    linarith [hp x hx]
  apply Nat.eq_of_testBit_eq
  intro x
  rw [Nat.testBit_or, Nat.testBit_two_pow_sub_one]
  by_cases hx : x < 171
  · have hd : x ∈ D := mem_range.mpr hx
    have e := upRig le (by rw [sum_neg_distrib, upMzero hi, upMzero hj, neg_zero]) x hd
    cases h1 : (code i).testBit x <;> cases h2 : (code j).testBit x <;>
      simp [h1,h2,hx,upM] at e ⊢
    linarith [hp x hd]
  · unfold code
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    simp [hx]

theorem upNec {m : ℕ → ℝ} {i j : ℕ} (hp : ∀ x ∈ D, 0 < m x)
    (hi : lin (R i) m = 0) (hj : lin (R j) m = 0) : upEdge i j = true := by
  have m1 := upMono hp hi hj
  have m2 := upMono hp hj hi
  rw [Nat.and_comm (code j) (code i)] at m2
  have m3 := upCover hp hi hj
  simp only [upEdge, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
  exact ⟨or_iff_not_imp_right.mpr fun h => ⟨mt m1 h, mt m2 (Ne.symm h)⟩,
    or_iff_not_imp_left.mpr fun h => m3 (not_not.mp h)⟩

theorem upFour {m : ℕ → ℝ} {a b c d : ℕ} (hp : ∀ x ∈ D, 0 < m x)
    (ha : lin (R a) m = 0) (hb : lin (R b) m = 0)
    (hc : lin (R c) m = 0) (hd : lin (R d) m = 0) :
    upTri (code a) (code b) (code c) (code d) = true := by
  simp only [upTri, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
  apply or_iff_not_imp_left.mpr
  intro h
  have hz := not_not.mp h
  let f := fun x => upM a m x + upM b m x + upM c m x + upM d m x
  have hsum : ∑ x ∈ D, f x = 0 := by
    simp only [f, sum_add_distrib, upMzero ha, upMzero hb, upMzero hc, upMzero hd, add_zero]
  have hn : ∀ x ∈ D, 0 ≤ f x := by
    intro x hx
    have ht := congrArg (fun v : ℕ => v.testBit x) hz
    simp only [Nat.testBit_or,Nat.testBit_and] at ht
    have hm := hp x hx
    cases e1 : (code a).testBit x <;> cases e2 : (code b).testBit x <;>
      cases e3 : (code c).testBit x <;> cases e4 : (code d).testBit x <;>
      simp [e1,e2,e3,e4,f,upM] at ht ⊢ <;> linarith only [hm]
  apply Nat.eq_of_testBit_eq
  intro x
  simp only [Nat.testBit_or, Nat.testBit_two_pow_sub_one]
  by_cases hx : x < 171
  · have hm : x ∈ D := mem_range.mpr hx
    have e := upRig (f := fun _ => 0) (g := f) hn (by rw [hsum,sum_const_zero]) x hm
    by_contra hh
    simp [hx] at hh
    simp [f,upM,hh] at e
    linarith [hp x hm]
  · simp only [code, Nat.testBit_mod_two_pow, decide_eq_false hx, Bool.false_and, Bool.false_or]

theorem upGenerate {m : ℕ → ℝ} (hp : ∀ x ∈ D, 0 < m x) (n : ℕ)
    (q : Finset ℕ) (ns z : List ℕ) (hq : q.card = n)
    (hlen : z.length + n = 4) (hn : ∀ i ∈ q, i ∈ ns)
    (hgood : ∀ i ∈ q ∪ z.toFinset, lin (R i) m = 0) :
    ∃ l ∈ upScan n ns z, l.toFinset = q ∪ z.toFinset := by
  induction n generalizing q ns z with
  | zero =>
    have hnil := card_eq_zero.mp hq
    subst q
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
    have h4 := upFour hp (hgood a (by simp)) (hgood b (by simp)) (hgood c (by simp))
      (hgood d (by simp))
    refine ⟨[a,b,c,d], by simp [upScan,upLeaves,h4], ?_⟩
    ext x
    simp only [empty_union,List.mem_toFinset,List.mem_cons,List.not_mem_nil]
    tauto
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
    have hh : ∀ j ∈ q, j ∈ q ∪ z.toFinset := fun j hj => mem_union_left _ hj
    have hn' : ∀ j ∈ q.erase i,
        j ∈ ns.filter (fun j => decide (i < j) && upEdge i j) := by
      intro j hj
      obtain ⟨hne', hj'⟩ := mem_erase.mp hj
      have hlt : i < j := lt_of_le_of_ne (min'_le q j hj') (Ne.symm hne')
      have e := upNec hp (hgood i (hh i hi)) (hgood j (hh j hj'))
      exact List.mem_filter.mpr ⟨hn j hj', by simp only [decide_eq_true hlt,e,Bool.true_and]⟩
    obtain ⟨l,hl,he⟩ := ih (q.erase i) _ (i::z) (by rw [card_erase_of_mem hi,hq,Nat.succ_sub_one])
      (by simp only [List.length_cons]; omega) hn' (by rw [heq]; exact hgood)
    refine ⟨l, ?_, he.trans heq⟩
    rw [upScan]
    exact List.mem_flatMap.mpr ⟨i,hn i hi,hl⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 65536 in
theorem upCalc : (upScan 4 (List.range 176) []).length = 798 := by decide +kernel
theorem opt_upper : (quads (row best)).card ≤ 798 := by
  let l := upScan 4 (List.range 176) []
  have h : quads (row best) ⊆ (l.map List.toFinset).toFinset := by
    intro q hq
    obtain ⟨hc,m,hp,hz⟩ := mem_filter.mp hq
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hc
    have hu (i : ℕ) (hi : i ∈ q) : lin (R i) m = 0 := by
      have t := hz i hi
      rw [row_best i (hsub hi)] at t
      exact t
    obtain ⟨v,hv,he⟩ := upGenerate hp 4 q (List.range 176) [] hcard rfl
      (fun i hi => List.mem_range.mpr (mem_range.mp (hsub hi))) (by simpa using hu)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,hv,by simpa using he⟩)
  refine (card_le_card h).trans ((List.toFinset_card_le _).trans ?_)
  rw [List.length_map]
  exact upCalc.le
end J
