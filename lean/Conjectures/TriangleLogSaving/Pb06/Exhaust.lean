import Conjectures.TriangleLogSaving.Pb06.Examples
import Conjectures.TriangleLogSaving.Pb06.Mask

namespace F.Cup.PB06
open Finset

def vital (i : ℕ) : List ℕ :=
  if i = 630 then [196, 197, 175, 178, 179, 182, 184, 188] else
  if i = 43 then [100, 99, 394, 421, 423, 45, 376, 401, 404, 406] else
  if i = 441 then [382, 391, 458, 462, 463, 464, 466, 467] else
  if i = 4690 then [163, 173, 254, 359, 216, 224] else
  if i = 4117 then [746, 751, 760, 761, 474, 475, 482, 483, 504, 506] else
  if i = 2672 then [738, 730, 269, 270, 276, 279, 281, 285, 286, 295, 296] else
  if i = 849 then [541, 50, 313, 314, 335, 336, 347, 57, 327, 343, 345, 325, 342, 344] else
  if i = 1856 then [697, 437, 439, 444, 446, 35, 449, 450, 453, 454] else
  if i = 4226 then [538, 763] else
  if i = 3090 then [726, 725] else
  if i = 2297 then [677, 678] else
  []

def possible (i : ℕ) : ℕ :=
  if i = 630 then 0xa0000000100000000000000000000000000000000000000000000000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100040000000 else
  if i = 43 then 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else
  if i = 441 then 0xa0000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else
  if i = 4690 then 0x0 else
  if i = 4117 then 0x0 else
  if i = 2672 then 0x0 else
  if i = 849 then 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else
  if i = 1856 then 0x1011000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else
  if i = 4226 then 0x1fffe00000000000000000000000003fc0007ffe01fe01fe01fe000001fe0001fe00000001fe0001fe0007f803fffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fc03fc01fe01fe00000000000000000000000000000000000000000000000000000001fe0001fe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e00000001e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else
  if i = 3090 then 0x57fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cf000000000000000000000000a0000000000000000000000000000000000000000000000000000000000000000000000000000000f38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else
  if i = 2297 then 0x2000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008020000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffdc000000000000000000000ff00ff00000000000000000000000000ff000000ff000000ff00ff00000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else
  0

def retain (a : ℕ) : List ℕ → Bool
  | [] => true
  | t :: ts => if mt t a then retain a ts else ts.all fun u => mt u a

def verifyAt (i a : ℕ) : Bool :=
  !retain a (vital i) || (possible i).testBit a || decide (a ∈ masterIx)

end F.Cup.PB06

namespace F.Cup.PB06
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem vital_check : ∀ i ∈ essential, (vital i).Nodup ∧
    ∀ t ∈ vital i, t < 784 ∧ ∀ k ∈ masterIx.erase i, mt t k = false := by
  decide +kernel

theorem retain_of_exception {e a : ℕ} {l : List ℕ} (hd : l.Nodup)
    (h : ∀ t ∈ l, mt t a = false → t = e) : retain a l = true := by
  induction l with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hd
    rw [retain]
    split
    · exact ih hd fun u hu => h u (List.mem_cons_of_mem _ hu)
    · rename_i he
      apply List.all_eq_true.mpr
      intro u hu
      by_contra hg
      have ht := h _ List.mem_cons_self (Bool.eq_false_iff.mpr he)
      have hv := h _ (List.mem_cons_of_mem _ hu) (Bool.eq_false_iff.mpr hg)
      exact hn ((hv.trans ht.symm) ▸ hu)

theorem retain_trial {i j a : ℕ} (hi : i ∈ essential) (h : (misses (trial i j a)).card = 1) :
    retain a (vital i) = true := by
  obtain ⟨e,he⟩ := card_eq_one.mp h
  obtain ⟨hn,hx⟩ := vital_check i hi
  apply retain_of_exception (e := e) hn
  intro t ht hm
  obtain ⟨hb,hs⟩ := hx t ht
  have h₀ : ((trial i j a).filter fun k => mt t k).card = 0 := by
    apply card_eq_zero.mpr
    apply subset_empty.mp
    intro k hk
    obtain ⟨hk,hm'⟩ := mem_filter.mp hk
    rcases mem_insert.mp hk with rfl | hj
    · simp [hm] at hm'
    · rw [hs k (mem_erase.mp hj).2] at hm'
      exact False.elim (Bool.false_ne_true hm')
  apply mem_singleton.mp
  rw [← he]
  exact mem_filter.mpr ⟨mem_range.mpr hb, by rw [h₀]; split <;> decide⟩

end F.Cup.PB06

namespace F.Cup.PB06
open Finset


set_option maxRecDepth 32768 in
set_option maxHeartbeats 27000000 in
theorem check630 : (List.range 4777).all (verifyAt 630) = true := by decide +kernel

end F.Cup.PB06

namespace F.Cup.PB06
open Finset


set_option maxRecDepth 32768 in
set_option maxHeartbeats 27000000 in
theorem check43 : (List.range 4777).all (verifyAt 43) = true := by decide +kernel

end F.Cup.PB06

namespace F.Cup.PB06
open Finset


set_option maxRecDepth 32768 in
set_option maxHeartbeats 27000000 in
theorem check441 : (List.range 4777).all (verifyAt 441) = true := by decide +kernel

end F.Cup.PB06

namespace F.Cup.PB06
open Finset


set_option maxRecDepth 32768 in
set_option maxHeartbeats 27000000 in
theorem check4690 : (List.range 4777).all (verifyAt 4690) = true := by decide +kernel

end F.Cup.PB06

namespace F.Cup.PB06
open Finset


set_option maxRecDepth 32768 in
set_option maxHeartbeats 27000000 in
theorem check4117 : (List.range 4777).all (verifyAt 4117) = true := by decide +kernel

end F.Cup.PB06

namespace F.Cup.PB06
open Finset


set_option maxRecDepth 32768 in
set_option maxHeartbeats 27000000 in
theorem check2672 : (List.range 4777).all (verifyAt 2672) = true := by decide +kernel

end F.Cup.PB06

namespace F.Cup.PB06
open Finset


set_option maxRecDepth 32768 in
set_option maxHeartbeats 27000000 in
theorem check849 : (List.range 4777).all (verifyAt 849) = true := by decide +kernel

end F.Cup.PB06

namespace F.Cup.PB06
open Finset


set_option maxRecDepth 32768 in
set_option maxHeartbeats 27000000 in
theorem check1856 : (List.range 4777).all (verifyAt 1856) = true := by decide +kernel

end F.Cup.PB06

namespace F.Cup.PB06
open Finset


set_option maxRecDepth 32768 in
set_option maxHeartbeats 27000000 in
theorem check4226 : (List.range 4777).all (verifyAt 4226) = true := by decide +kernel

end F.Cup.PB06

namespace F.Cup.PB06
open Finset


set_option maxRecDepth 32768 in
set_option maxHeartbeats 27000000 in
theorem check3090 : (List.range 4777).all (verifyAt 3090) = true := by decide +kernel

end F.Cup.PB06

namespace F.Cup.PB06
open Finset


set_option maxRecDepth 32768 in
set_option maxHeartbeats 27000000 in
theorem check2297 : (List.range 4777).all (verifyAt 2297) = true := by decide +kernel

end F.Cup.PB06

namespace F.Cup.PB06
open Finset

theorem verified (i : ℕ) (hi : i ∈ essential) :
    (List.range 4777).all (verifyAt i) = true := by
  have he : essential = ({630,43,441,4690,4117,2672,849,1856,4226,3090,2297} : Finset ℕ) := by decide +kernel
  rw [he] at hi
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check630
  · exact check43
  · exact check441
  · exact check4690
  · exact check4117
  · exact check2672
  · exact check849
  · exact check1856
  · exact check4226
  · exact check3090
  · exact check2297

theorem keep {i j a : ℕ} (hi : i ∈ essential) (ha : a < 4777) (hne : a ∉ masterIx)
    (h : (misses (trial i j a)).card = 1) : (possible i).testBit a = true := by
  have he := List.all_eq_true.mp (verified i hi) a (List.mem_range.mpr ha)
  simpa only [verifyAt, retain_trial hi h, Bool.not_true, Bool.false_or, decide_eq_false hne,
    Bool.or_false] using he

theorem trial_symm (i j a : ℕ) : trial i j a = trial j i a := by
  unfold trial
  rw [erase_right_comm]

private def overlap (i j : ℕ) : ℕ :=
  if i = 441 ∧ j = 630 then 2^665 ||| 2^667 else
  if i = 43 ∧ j = 441 then 2^443 else
  if i = 1856 ∧ j = 2297 then 2^1848 ||| 2^1852 else 0

set_option maxHeartbeats 4000000 in
private theorem common : ∀ i ∈ essential, ∀ j ∈ essential, i < j →
    possible i &&& possible j = overlap i j := by decide +kernel

theorem pair_increasing {i j a : ℕ} (hi : i ∈ essential) (hj : j ∈ essential)
    (hlt : i < j) (ha : a < 4777) (hne : a ∉ masterIx)
    (h : (misses (trial i j a)).card = 1) : trial i j a = trial 1856 2297 1848 := by
  have hu := keep hi ha hne h
  have hv := keep hj ha hne ((trial_symm i j a) ▸ h : (misses (trial j i a)).card = 1)
  have hp : (overlap i j).testBit a = true := by
    rw [← common i hi j hj hlt,Nat.testBit_and,hu,hv]; rfl
  unfold overlap at hp
  split at hp
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hp
    rw [trial_symm] at h
    exact (exclude_630_441 a (by simpa only [mem_insert,mem_singleton,eq_comm] using hp) h).elim
  split at hp
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at hp
    subst a
    exact (exclude_43_441 h).elim
  split at hp
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hp
    rcases hp with hp|hp <;> subst a
    · rfl
    exact (exclude_1856_2297 h).elim
  simp at hp

end F.Cup.PB06

namespace F.Cup.PB06
open Finset

private def spare (i : ℕ) : ℕ :=
  if i = 630 then 2^30 ||| 2^44 ||| 2^440 ||| 2^442 else
  if i = 3090 then (2^32-1) <<< 2639 else 0

private theorem single_allowed : ∀ i ∈ essential, possible i &&& (harmlessMask ||| spare i)
    = possible i := by decide +kernel

theorem single_exception {i j a : ℕ}
    (hi : i ∈ essential) (hj : j ∈ ({4,2,8,9} : Finset ℕ))
    (ha : a < 4777) (hne : a ∉ masterIx)
    (h : (misses (trial i j a)).card = 1)
    (hz : harmlessMask.testBit a ≠ true) : i = 3090 ∧ 2639 ≤ a ∧ a ≤ 2670 := by
  have hx := keep hi ha hne h
  have he := congrArg (fun x : ℕ => x.testBit a) (single_allowed i hi)
  change (possible i &&& (harmlessMask ||| spare i)).testBit a = (possible i).testBit a at he
  rw [Nat.testBit_and,Nat.testBit_or,hx,Bool.eq_false_iff.mpr hz,Bool.false_or,Bool.true_and] at he
  unfold spare at he
  split at he
  · rename_i h630
    subst i
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at he
    apply (exclude_630_tail j hj a _ h).elim
    simp only [mem_insert,mem_singleton]
    rcases he with ((h1|h1)|h1)|h1
    · exact .inl h1.symm
    · exact .inr (.inl h1.symm)
    · exact .inr (.inr (.inl h1.symm))
    · exact .inr (.inr (.inr h1.symm))
  split at he
  · rw [Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,
      decide_eq_true_eq,decide_eq_true_eq] at he
    exact ⟨by assumption, he.1, by omega⟩
  simp at he

end F.Cup.PB06
