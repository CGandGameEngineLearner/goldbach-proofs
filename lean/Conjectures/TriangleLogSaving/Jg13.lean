import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.NormNum
import Conjectures.TriangleLogSaving.Jg13.PrimeBridge
import Conjectures.TriangleLogSaving.Jg13.PrimeEnc
import Conjectures.TriangleLogSaving.Jg13.Recover
import Conjectures.TriangleLogSaving.Jg13.Pairs
import Conjectures.TriangleLogSaving.Jg13.Sweep
import Conjectures.TriangleLogSaving.Jg13.Checks

/- Adapted from KTTwo / KT04 / JD05 / JR06 proof architecture in goldbach-proofs (Apache-2.0).
   Generalized for arbitrary NP, per-row rational denominators, and B167 prime encoding for Jg13. -/
namespace JG13KEntry
open Finset JG13K JG13K.PairCert JG13KPrime

def vSet (i : Nat) : Finset Nat := (vList i).toFinset

lemma vSet_sub (i : Nat) (hi : i < nRows) : vSet i ⊆ Finset.range kPrimes := by
  have hc := (rangeAll_eq_true_iff nRows checkEncRow).mp h_encAll i hi
  unfold checkEncRow at hc; simp only [Bool.and_eq_true] at hc
  intro j hj; exact Finset.mem_range.mpr (by simpa using List.all_eq_true.mp hc.1.2 j (List.mem_toFinset.mp hj))

lemma vSet_inj {i j : Nat} (hi : i < nRows) (hj : j < nRows) (heq : vSet i = vSet j) : i = j := by
  by_contra hne
  have hci := (rangeAll_eq_true_iff nRows checkEncRow).mp h_encAll i hi
  have hcj := (rangeAll_eq_true_iff nRows checkEncRow).mp h_encAll j hj
  unfold checkEncRow at hci hcj; simp only [Bool.and_eq_true] at hci hcj
  have hpw_i := strictAsc_pairwise _ hci.1.1
  have hpw_j := strictAsc_pairwise _ hcj.1.1
  have hleq : vList i = vList j := by
    have huniq : ∀ (l1 l2 : List Nat), l1.Pairwise (· < ·) → l2.Pairwise (· < ·) → l1.toFinset = l2.toFinset → l1 = l2 := by
      intro l1; induction l1 with
      | nil => intro l2 _ _ h; cases l2 with | nil => rfl | cons b bs => exfalso; have : b ∈ ([] : List Nat).toFinset := h ▸ List.mem_toFinset.mpr (List.mem_cons_self ..); simp at this
      | cons a as ih =>
        intro l2 h1 h2 h; cases l2 with
        | nil => exfalso; have : a ∈ ([] : List Nat).toFinset := h.symm ▸ List.mem_toFinset.mpr (List.mem_cons_self ..); simp at this
        | cons b bs =>
          obtain ⟨ha_lt, has⟩ := List.pairwise_cons.mp h1
          obtain ⟨hb_lt, hbs⟩ := List.pairwise_cons.mp h2
          have ha_in : a ∈ b :: bs := List.mem_toFinset.mp (h ▸ List.mem_toFinset.mpr (List.mem_cons_self ..))
          have hb_in : b ∈ a :: as := List.mem_toFinset.mp (h.symm ▸ List.mem_toFinset.mpr (List.mem_cons_self ..))
          have hab : a = b := by
            rcases List.mem_cons.mp ha_in with rfl | h1'
            · rfl
            · rcases List.mem_cons.mp hb_in with rfl | h2'
              · rfl
              · have := hb_lt a h1'; have := ha_lt b h2'; omega
          subst hab
          congr 1; apply ih bs has hbs; ext x
          have hx := Finset.ext_iff.mp h x
          simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hx ⊢
          constructor
          · intro hxa; rcases hx.mp (Or.inr hxa) with rfl | hxb
            · exfalso; have := ha_lt _ hxa; omega
            · exact hxb
          · intro hxb; rcases hx.mpr (Or.inr hxb) with rfl | hxa
            · exfalso; have := hb_lt _ hxb; omega
            · exact hxa
    exact huniq (vList i) (vList j) hpw_i hpw_j heq
  have hvd : rangeAll nRows (fun i => rangeSliceAll (i + 1) (nRows - (i + 1)) (fun j => (vList i != vList j))) = true := h_vDistinct
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hc := (rangeSliceAll_eq_true_iff (i + 1) (nRows - (i + 1)) _).mp ((rangeAll_eq_true_iff nRows _).mp hvd i hi) j (by omega) (by omega)
    exact (bne_iff_ne.mp hc) hleq
  · have hc := (rangeSliceAll_eq_true_iff (j + 1) (nRows - (j + 1)) _).mp ((rangeAll_eq_true_iff nRows _).mp hvd j hj) i (by omega) (by omega)
    exact (bne_iff_ne.mp hc) hleq.symm

lemma cut0_vSet_eq (i : Nat) (hi : i < nRows) :
    (cut0 (vSet i)).image idx0 = r i ∨ (cut0 (vSet i)).image idx0 = D \ r i := by
  have hiI : i ∈ I := Finset.mem_range.mpr hi
  have hc := (rangeAll_eq_true_iff nRows checkEncRow).mp h_encAll i hi
  unfold checkEncRow at hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have hnd := strictAsc_nodup _ hc.1.1
  have hb : ∀ j ∈ vList i, j < kPrimes := fun j hj => by simpa using List.all_eq_true.mp hc.1.2 j hj
  have hcut := cut0_of_xorColMask (vList i) hnd hb _ hc.2
  have hq_bij : ∀ q ∈ Q0, ∃ x < nPts, qAt x = q := by
    intro q hq; rw [← qList_toFinset_eq_Q0, List.mem_toFinset] at hq
    obtain ⟨x, hx, rfl⟩ := List.mem_iff_getElem.mp hq
    have hlen : qList.length = nPts := eq_of_beq h_qLen
    exact ⟨x, by omega, qAt_eq_getElem x (by omega)⟩
  have heq_img : (cut0 (vSet i)).image idx0 = D.filter fun x => (if compBit i then allD ^^^ rb i else rb i).testBit x = true := by
    ext x; simp only [Finset.mem_image, Finset.mem_filter, D, Finset.mem_range]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨y, hy, rfl⟩ := hq_bij q (Finset.mem_filter.mp hq).1
      rw [idx0_qAt y hy]; exact ⟨hy, (hcut y hy).mp hq⟩
    · rintro ⟨hx, htb⟩
      exact ⟨qAt x, (hcut x hx).mpr htb, idx0_qAt x hx⟩
  rw [heq_img]
  by_cases hcb : compBit i = true
  · right; simp only [hcb, ite_true]; ext x
    simp only [Finset.mem_filter, Finset.mem_sdiff, D, Finset.mem_range, ← bit hiI x]
    have hall : allD = 2 ^ 171 - 1 := by decide
    constructor
    · rintro ⟨hx, htb⟩
      rw [Nat.testBit_xor, show allD.testBit x = true by rw [hall, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hx] at htb
      exact ⟨hx, by cases hv : (rb i).testBit x <;> simp_all⟩
    · rintro ⟨hx, hnf⟩
      rw [Nat.testBit_xor, show allD.testBit x = true by rw [hall, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hx]
      cases hv : (rb i).testBit x <;> simp_all
  · left; have hcf : compBit i = false := by cases hv : compBit i <;> simp_all
    simp only [hcf, Bool.false_eq_true, ite_false]; ext x
    simp only [Finset.mem_filter, D, Finset.mem_range, ← bit hiI x]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_range.mp (rowOK i hiI ((bit hiI x).mp h)), h⟩⟩

end JG13KEntry

theorem Conjectures.TriangleLogSaving.Jg13 : (open scoped Classical in
let rows := fun N : ℕ => (Finset.range N).filter fun q =>
  N < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (N-q) ∧ Odd (N-q)
let nonres := fun q p : ℕ => ¬ ∃ x : ℕ, x < q ∧ (x*x) % q = p % q
let bit := fun q j : ℕ => if nonres q (Nat.nth Nat.Prime j) then (1:ℕ) else 0
let Q := rows 16814
let cut := fun V : Finset ℕ => Q.filter fun q => Odd (∑ j ∈ V, bit q j)
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
∃ H : Finset (Finset ℕ), H ⊆ (Finset.range 167).powerset ∧ H.card = 175 ∧
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good Q w → good Q v →
    (∀ U ∈ H.erase E, sq Q (cut U) w = sq Q (cut U) v) → ∀ i ∈ Q, w i = v i) := by
  intro rows nonres bit Q cut good sq
  have hQ : Q = JG13KPrime.Q0 := by ext q; simp only [Q, JG13KPrime.Q0, rows, JG13KPrime.rowsQ, Finset.mem_filter, Finset.mem_range]
  have hbit : bit = JG13KPrime.bit0 := by funext q j; unfold bit JG13KPrime.bit0 nonres JG13KPrime.nonres0; by_cases h : ¬∃ x < q, x * x % q = Nat.nth Nat.Prime j % q <;> simp [h]
  have hcut : cut = JG13KPrime.cut0 := by funext V; ext q; simp only [cut, JG13KPrime.cut0, Finset.mem_filter, hQ, hbit]
  refine ⟨JG13K.I.image JG13KEntry.vSet, ?_, ?_, ?_⟩
  · intro V hV; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hV
    exact Finset.mem_powerset.mpr (JG13KEntry.vSet_sub i (Finset.mem_range.mp hi))
  · unfold JG13K.I
    have hinj : Set.InjOn JG13KEntry.vSet (Finset.range 175 : Set Nat) := fun a ha b hb heq =>
      JG13KEntry.vSet_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) heq
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  · intro E hE w v hw hv heq q hq
    obtain ⟨eIdx, heIdx, rfl⟩ := Finset.mem_image.mp hE
    have hq_bij : ∀ z ∈ Q, ∃ x < JG13KPrime.nPts, JG13KPrime.qAt x = z := by
      intro z hz; rw [hQ, ← JG13KPrime.qList_toFinset_eq_Q0, List.mem_toFinset] at hz
      obtain ⟨x, hx, rfl⟩ := List.mem_iff_getElem.mp hz; have hlen : JG13KPrime.qList.length = JG13KPrime.nPts := eq_of_beq JG13KPrime.h_qLen
      exact ⟨x, by omega, JG13KPrime.qAt_eq_getElem x (by omega)⟩
    let w' : Nat -> Real := fun x => if x < JG13KPrime.nPts then w (JG13KPrime.qAt x) else 0
    let v' : Nat -> Real := fun x => if x < JG13KPrime.nPts then v (JG13KPrime.qAt x) else 0
    have hreidx : ∀ (f : Nat -> Real) (V : Finset Nat),
        (∑ z ∈ Q, if z ∈ cut V then -f z else f z) = JG13K.sc (fun x => if x < JG13KPrime.nPts then f (JG13KPrime.qAt x) else 0) ((cut V).image JG13KPrime.idx0) := by
      intro f V
      rw [hQ, ← JG13KPrime.qList_toFinset_eq_Q0, JG13K.sc, JG13K.D]
      apply Finset.sum_bij (fun z _ => JG13KPrime.idx0 z)
      · intro z hz; obtain ⟨x, hx, rfl⟩ := hq_bij z (by rwa [hQ, ← JG13KPrime.qList_toFinset_eq_Q0]); rw [JG13KPrime.idx0_qAt x hx]; exact Finset.mem_range.mpr hx
      · intro z1 h1 z2 h2 hij; obtain ⟨x1, hx1, rfl⟩ := hq_bij z1 (by rwa [hQ, ← JG13KPrime.qList_toFinset_eq_Q0])
        obtain ⟨x2, hx2, rfl⟩ := hq_bij z2 (by rwa [hQ, ← JG13KPrime.qList_toFinset_eq_Q0]); rw [JG13KPrime.idx0_qAt x1 hx1, JG13KPrime.idx0_qAt x2 hx2] at hij; rw [hij]
      · intro x hx; exact ⟨JG13KPrime.qAt x, by rw [List.mem_toFinset, JG13KPrime.qAt_eq_getElem x (Finset.mem_range.mp hx)]; exact List.getElem_mem _, JG13KPrime.idx0_qAt x (Finset.mem_range.mp hx)⟩
      · intro z hz; obtain ⟨x, hx, rfl⟩ := hq_bij z (by rwa [hQ, ← JG13KPrime.qList_toFinset_eq_Q0])
        rw [JG13KPrime.idx0_qAt x hx]; simp only [hx, ite_true]
        have hmem_i : x ∈ (cut V).image JG13KPrime.idx0 ↔ JG13KPrime.qAt x ∈ cut V := by
          constructor
          · rintro hm; obtain ⟨z', hz', hzi⟩ := Finset.mem_image.mp hm
            obtain ⟨y, hy, rfl⟩ := hq_bij z' (by rw [hQ]; exact (Finset.mem_filter.mp (by rwa [hcut] at hz')).1)
            rw [JG13KPrime.idx0_qAt y hy] at hzi; rwa [← hzi]
          · intro hm; exact Finset.mem_image.mpr ⟨JG13KPrime.qAt x, hm, JG13KPrime.idx0_qAt x hx⟩
        by_cases hqm : JG13KPrime.qAt x ∈ cut V
        · simp only [hqm, hmem_i.mpr hqm, ite_true]
        · simp only [hqm, mt hmem_i.mp hqm, ite_false]
    have hw' : JG13K.Good w' := by
      refine ⟨fun x hx => ?_, ?_⟩
      · have hx' : x < JG13KPrime.nPts := Finset.mem_range.mp hx
        simp only [w', hx', ite_true]; exact hw.1 _ (by rw [hQ]; exact JG13KPrime.qAt_mem_Q0 x hx')
      have hcard_eq : (Q.filter fun z => 0 < w z).card = (JG13K.D.filter fun x => 0 < w' x).card := by
        apply Finset.card_bij (fun z _ => JG13KPrime.idx0 z)
        · intro z hz; obtain ⟨hzQ, hzw⟩ := Finset.mem_filter.mp hz; obtain ⟨x, hx, rfl⟩ := hq_bij z hzQ
          rw [JG13KPrime.idx0_qAt x hx]; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, by simpa [w', hx] using hzw⟩
        · intro z1 h1 z2 h2 hij; obtain ⟨x1, hx1, rfl⟩ := hq_bij z1 (Finset.mem_filter.mp h1).1
          obtain ⟨x2, hx2, rfl⟩ := hq_bij z2 (Finset.mem_filter.mp h2).1; rw [JG13KPrime.idx0_qAt x1 hx1, JG13KPrime.idx0_qAt x2 hx2] at hij; rw [hij]
        · intro x hx; obtain ⟨hxD, hxw⟩ := Finset.mem_filter.mp hx
          have hx' : x < JG13KPrime.nPts := Finset.mem_range.mp hxD
          exact ⟨JG13KPrime.qAt x, Finset.mem_filter.mpr ⟨by rw [hQ]; exact JG13KPrime.qAt_mem_Q0 x hx', by simpa [w', hx'] using hxw⟩, JG13KPrime.idx0_qAt x hx'⟩
      rw [← hcard_eq]; exact hw.2
    have hv' : JG13K.Good v' := by
      refine ⟨fun x hx => ?_, ?_⟩
      · have hx' : x < JG13KPrime.nPts := Finset.mem_range.mp hx
        simp only [v', hx', ite_true]; exact hv.1 _ (by rw [hQ]; exact JG13KPrime.qAt_mem_Q0 x hx')
      have hcard_eq : (Q.filter fun z => 0 < v z).card = (JG13K.D.filter fun x => 0 < v' x).card := by
        apply Finset.card_bij (fun z _ => JG13KPrime.idx0 z)
        · intro z hz; obtain ⟨hzQ, hzw⟩ := Finset.mem_filter.mp hz; obtain ⟨x, hx, rfl⟩ := hq_bij z hzQ
          rw [JG13KPrime.idx0_qAt x hx]; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, by simpa [v', hx] using hzw⟩
        · intro z1 h1 z2 h2 hij; obtain ⟨x1, hx1, rfl⟩ := hq_bij z1 (Finset.mem_filter.mp h1).1
          obtain ⟨x2, hx2, rfl⟩ := hq_bij z2 (Finset.mem_filter.mp h2).1; rw [JG13KPrime.idx0_qAt x1 hx1, JG13KPrime.idx0_qAt x2 hx2] at hij; rw [hij]
        · intro x hx; obtain ⟨hxD, hxw⟩ := Finset.mem_filter.mp hx
          have hx' : x < JG13KPrime.nPts := Finset.mem_range.mp hxD
          exact ⟨JG13KPrime.qAt x, Finset.mem_filter.mpr ⟨by rw [hQ]; exact JG13KPrime.qAt_mem_Q0 x hx', by simpa [v', hx'] using hxw⟩, JG13KPrime.idx0_qAt x hx'⟩
      rw [← hcard_eq]; exact hv.2
    have hres := JG13K.bridge JG13K.rootOK JG13K.emptyOK JG13K.pairDone JG13K.sweepDone (JG13K.r eIdx) (Finset.mem_image_of_mem _ heIdx) w' v' hw' hv' ?_
    · obtain ⟨x, hx, rfl⟩ := hq_bij q hq; simpa [w', v', hx] using hres x (Finset.mem_range.mpr hx)
    · intro U hU; obtain ⟨hUne, hUimg⟩ := Finset.mem_erase.mp hU; obtain ⟨uIdx, huIdx, rfl⟩ := Finset.mem_image.mp hUimg
      have hne_idx : uIdx ≠ eIdx := fun heq => hUne (by rw [heq])
      have hne_v : JG13KEntry.vSet uIdx ≠ JG13KEntry.vSet eIdx := fun heq => hne_idx (JG13KEntry.vSet_inj (Finset.mem_range.mp huIdx) (Finset.mem_range.mp heIdx) heq)
      have hsq := heq (JG13KEntry.vSet uIdx) (Finset.mem_erase.mpr ⟨hne_v, Finset.mem_image_of_mem _ huIdx⟩)
      simp only [sq] at hsq; rw [hreidx w, hreidx v] at hsq; rw [hcut] at hsq
      rcases JG13KEntry.cut0_vSet_eq uIdx (Finset.mem_range.mp huIdx) with hc | hc
      · rwa [hc] at hsq
      · have hflip : ∀ f : Nat -> Real, JG13K.sc f (JG13K.D \ JG13K.r uIdx) = -JG13K.sc f (JG13K.r uIdx) := fun f => by
          unfold JG13K.sc; rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro x hx; by_cases hxb : x ∈ JG13K.r uIdx <;> simp [hx, hxb]
        rw [hc, hflip w', hflip v', neg_sq, neg_sq] at hsq; exact hsq
