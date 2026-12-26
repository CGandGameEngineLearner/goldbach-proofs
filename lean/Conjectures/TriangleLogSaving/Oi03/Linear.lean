import Mathlib
import Conjectures.TriangleLogSaving.Oi03.Counting
import Conjectures.TriangleLogSaving.Oi03.Data

/- SpanCalc -/

namespace Orchard.Span
open Finset Book

def allMask := 2^171 - 1
theorem everything : cells allMask = D := by
  ext x
  simp only [mem_cells,allMask,Nat.testBit_two_pow_sub_one,D,mem_range,decide_eq_true_eq,and_self]

abbrev Layers := ℕ × ℕ × ℕ × Bool

def push (a : ℕ) (q : Layers) : Layers :=
  (a ||| q.1, (a &&& q.1) ||| q.2.1,
    ((a &&& q.1) &&& q.2.1) ||| q.2.2.1,
    q.2.2.2 && apart ((a &&& q.1) &&& q.2.1) q.2.2.1)

def levels : List ℕ → Layers
  | [] => (0,0,0,true)
  | i :: l => push (rowCode i) (levels l)

def mass (w : ℕ → ℝ) (q : Layers) :=
  (∑ x ∈ cells q.1, w x) + (∑ x ∈ cells q.2.1, w x) + ∑ x ∈ cells q.2.2.1, w x

theorem push_mass (w : ℕ → ℝ) (a : ℕ) (q : Layers) (h : (push a q).2.2.2 = true) :
    mass w (push a q) = (∑ x ∈ cells a, w x) + mass w q := by
  simp only [push,Bool.and_eq_true,apart_iff] at h
  have dis := h.2
  simp only [push,mass,cells_or,cells_and]
  rw [cells_and,cells_and] at dis
  rw [sum_union dis]
  rw [← add_assoc,add_assoc _ (∑ x ∈ (cells a ∩ cells q.1) ∪ cells q.2.1, w x),
    sum_union_inter,← add_assoc,sum_union_inter]
  ring

theorem signed (A : Finset ℕ) (hA : A ⊆ D) (w : ℕ → ℝ) :
    lin A w = (∑ x ∈ D, w x) - 2 * ∑ x ∈ A, w x := by
  have hu : (D.filter (· ∈ A)) = A := by rw [filter_mem_eq_inter,inter_eq_right.mpr hA]
  unfold lin
  conv_rhs => rhs; rhs; rw [← hu, sum_filter]
  rw [Finset.mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  split <;> ring

variable (rows : ∀ i ∈ I, r i = cells (rowCode i))

include rows in
theorem level_mass (w : ℕ → ℝ) (hw : ∀ i ∈ P, lin (r i) w = 0)
    (l : List ℕ) (inside : ∀ i ∈ l, i ∈ P) (ok : (levels l).2.2.2 = true) :
    2 * mass w (levels l) = l.length * (∑ x ∈ D, w x) := by
  induction l with
  | nil => simp [levels,mass,zero_c]
  | cons i l ih =>
    have hi := inside i (List.mem_cons_self ..)
    have prev := ok
    simp only [levels,push,Bool.and_eq_true] at prev
    have step := ih (fun j hj => inside j (List.mem_cons_of_mem i hj)) prev.1
    have e := hw _ hi
    rw [signed _ (row_sub _) w,rows i (par_sub hi)] at e
    rw [levels,push_mass w _ _ ok,List.length_cons,Nat.cast_add,Nat.cast_one]
    linear_combination step - e

set_option maxRecDepth 32768 in
private theorem triple : levels (List.range 26) = (allMask,allMask,allMask,true) := by
  decide +kernel

include rows in
theorem total_zero (w : ℕ → ℝ) (hw : ∀ i ∈ P, lin (r i) w = 0) :
    ∑ x ∈ D, w x = 0 := by
  have h := level_mass rows w hw (List.range 26)
    (fun i hi => mem_range.mpr (List.mem_range.mp hi)) (by rw [triple])
  rw [triple,List.length_range] at h
  simp only [mass,everything] at h
  norm_num at h
  linarith only [h]
end Orchard.Span

/- FinishSpan -/

namespace Orchard.Span
open Finset Book

def entries : List (ℕ × List ℕ) := [
  (2140372002725832245623639687118162193634159778332672,[13,14,18,19,20,21,22,23,24,25]),
  (2140372002726513584062975701338033588799004844557472,[9,13,14,18,19,20,21,22,23,24,25]),
  (2146218020425868907698618485607728067394441396373518,[10,13,14,18,19,20,21,22,23,24,25]),
  (2146218020426550246137954499827599462559286462598318,[9,10,13,14,18,19,20,21,22,23,24,25]),
  (2143479395532150140484690653736529902628529774788608,[13,14,15,18,19,20,21,22,23,24,25]),
  (2143479395532831478924026667956401297793374841013408,[9,13,14,15,18,19,20,21,22,23,24,25]),
  (2149325413232186802559669452226095776388811392829454,[10,13,14,15,18,19,20,21,22,23,24,25]),
  (2149325413232868140999005466445967171553656459054254,[9,10,13,14,15,18,19,20,21,22,23,24,25]),
  (434241112475204420706769298811792273337991962944,[12,17]),
  (748723079426046704551246285353720219798831558734673,[11,12,17]),
  (94073891057369737110933575263821969300365193126208,[12,16,17]),
  (842362729370941237241473091318730396825858759897937,[11,12,16,17])]

def certify (p : ℕ × List ℕ) : Bool :=
  p.2.all (fun i => decide (i < 26)) &&
  let q := levels p.2
  q == (p.1,0,0,true) || q == (allMask,p.1,0,true) || q == (allMask,allMask,p.1,true)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
private theorem fits : entries.all certify = true ∧ entries.map Prod.fst = broad := by
  decide +kernel

theorem from_levels (rows : ∀ i ∈ I, r i = cells (rowCode i))
    (u : ℕ) (l : List ℕ) (ok : certify (u,l) = true) : spanTest P (cells u) := by
  simp only [certify,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  have h : ∀ i ∈ l, i ∈ P := fun i hi =>
    mem_range.mpr (of_decide_eq_true (List.all_eq_true.mp ok.1 i hi))
  have good : (levels l).2.2.2 = true := by
    rcases ok.2 with (eq | eq) | eq <;> rw [eq]
  intro w hw
  have hz := total_zero rows w hw
  have mul := level_mass rows w hw l h good
  rw [hz,mul_zero] at mul
  rw [signed _ (small _) w,hz]
  rcases ok.2 with (eq | eq) | eq <;>
    simp only [eq,mass,everything,zero_c,sum_empty,hz,zero_add,add_zero] at mul <;>
    rw [mul,sub_zero]

theorem wing_span (rows : ∀ i ∈ I, r i = cells (rowCode i)) :
    ∀ U ∈ wing, spanTest P U := by
  intro U h
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  rw [← fits.2] at hu
  obtain ⟨⟨x,l⟩,hx,rfl⟩ := List.mem_map.mp hu
  exact from_levels rows x l (List.all_eq_true.mp fits.1 _ hx)

def missing : List (ℕ × List ℕ) := [
  (81846946534366449592279492025752384708953589678080,[26]),
  (257227143024963834220117488148827427372857995296768,[38]),
  (70154933435719224948575798730315213419082047029248,[26,38]),
  (268916301628224317716063279956452795865396492107776,[42]),
  (81844092038979708444521590537940581911620543840256,[26,42]),
  (257224288529577093072359586661015624575524949458944,[38,42]),
  (70152078940332483800817897242503410621749001191424,[26,38,42]),
  (268919155775161915136780156172142772984465298817024,[80]),
  (81846946185917305865238466753630559030689350549504,[26,80]),
  (257227142676514690493076462876705601694593756168192,[38,80]),
  (70154933087270081221534773458193387740817807900672,[26,38,80]),
  (268916301279775173989022254684330970187132252979200,[42,80]),
  (81844091690530564717480565265818756233356304711680,[26,42,80]),
  (257224288181127949345318561388893798897260710330368,[38,42,80]),
  (70152078591883340073776871970381584943484762062848,[26,38,42,80])]

def complementary (p : ℕ × List ℕ) : Bool :=
  p.2.all (fun i => decide (i ∈ keep3)) &&
  push p.1 (levels p.2) == (rowCode 13,0,0,true)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem balance : missing.all complementary = true ∧ missing.map Prod.fst = thin ∧
    P ⊆ keep3 ∧ 13 ∈ keep3 := by decide +kernel

theorem complete_span (rows : ∀ i ∈ I, r i = cells (rowCode i)) :
    ∀ U ∈ solutions, spanTest keep3 U := by
  intro U hsol w hw
  have parent : ∀ i ∈ P, lin (r i) w = 0 :=
    fun i hi => hw _ (balance.2.2.1 hi)
  rcases mem_union.mp hsol with h | h
  case inr => exact wing_span rows U h w parent
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  rw [← balance.2.1] at hu
  obtain ⟨⟨a,l⟩,hpairs,rfl⟩ := List.mem_map.mp hu
  have chk : complementary (a,l) = true := List.all_eq_true.mp balance.1 _ hpairs
  simp only [complementary,Bool.and_eq_true,beq_iff_eq] at chk
  have hz := total_zero rows w parent
  have row_zero (i : ℕ) (hi : i ∈ keep3) : ∑ x ∈ cells (rowCode i), w x = 0 := by
    have hI : i ∈ I := (mem_sdiff.mp (mem_sdiff.mp hi).1).1
    have hb := hw _ hi
    rw [signed _ (row_sub _) w,rows i hI,hz] at hb
    linarith only [hb]
  have zero (q : List ℕ) (hq : ∀ i ∈ q, i ∈ keep3) (ok : (levels q).2.2.2 = true) :
      mass w (levels q) = 0 := by
    induction q with
    | nil => simp [levels,mass,zero_c]
    | cons i q ih =>
      have e := hq i (List.mem_cons_self ..)
      have prev := ok
      simp only [levels,push,Bool.and_eq_true] at prev
      rw [levels,push_mass w _ _ ok,row_zero _ e,
        ih (fun j hj => hq _ (List.mem_cons_of_mem _ hj)) prev.1,zero_add]
  have pos : (push a (levels l)).2.2.2 = true := by rw [chk.2]
  have eq := push_mass w _ _ pos
  simp only [push,Bool.and_eq_true] at pos
  rw [chk.2, zero l (fun i hi => of_decide_eq_true (List.all_eq_true.mp chk.1 _ hi)) pos.1] at eq
  simp only [mass,zero_c,sum_empty,add_zero,row_zero 13 balance.2.2.2] at eq
  rw [signed _ (small _) w,hz,← eq,mul_zero,sub_zero]
end Orchard.Span
