import Mathlib
import Conjectures.Cuts.Refute0b6ff85ad7650ab5ed4b378d
import Conjectures.TriangleLogSaving.Ow05
import Conjectures.TriangleLogSaving.Pb05
import Conjectures.TriangleLogSaving.Pb06.Winners

/- The neighbors of the fifteen-row family are indexed by the omitted
   inventory element and the one new inventory element. We reuse the
   verified inventory, probes, normalized rows and real-linear tests
   of Ow05 and Pb06, as well as the two kernel directions of Pb01. -/

namespace F.Switch
open Finset Cup Cup.PB06
abbrev Move := ℕ × ℕ
def pick (p : Move) := insert p.2 (masterIx.erase p.1)
def realize (p : Move) := (pick p).image normRow
def tailIds : Finset ℕ := {4,2,8,9}
def frontIds := masterIx \ tailIds

def alphabet : Finset ℕ := {2,4,8,9,11,12,13,14,15,17,18,19,20,23,25,27,32,43,54,55,62,63,67,86,87,96,101,109,110,111,126,156,157,192,193,255,292,293,312,313,408,441,443,482,630,632,665,667,849,1848,1852,1856,1860,2294,2295,2296,2297,2298,2299,2300,2301,2302,2303,2304,2305,2306,2307,2308,2309,2310,2311,2312,2313,2314,2315,2316,2317,2318,2319,2320,2321,2322,2323,2324,2639,2672,2733,3090,3091,3092,3093,3096,3097,3098,3099,3419,3516,3517,3518,3519,3522,3523,3524,4117,4219,4220,4221,4222,4223,4224,4225,4226,4470,4471,4472,4473,4474,4475,4476,4477,4478,4690,4692,4693}
def entries : List Move := [(630, 632), (630, 665), (630, 667), (43, 443), (441, 443), (441, 665), (441, 667), (1856, 1848), (1856, 1852), (1856, 1860), (4226, 4219), (4226, 4220), (4226, 4221), (4226, 4222), (4226, 4223), (4226, 4224), (4226, 4225), (3090, 3091), (3090, 3092), (3090, 3093), (3090, 3096), (3090, 3097), (3090, 3098), (3090, 3099), (3090, 3419), (3090, 3516), (3090, 3517), (3090, 3518), (3090, 3519), (3090, 3522), (3090, 3523), (3090, 3524), (3090, 4470), (3090, 4471), (3090, 4472), (3090, 4473), (3090, 4474), (3090, 4475), (3090, 4476), (3090, 4477), (3090, 4478), (2297, 2294), (2297, 2295), (2297, 2296), (2297, 2298), (2297, 2299), (2297, 2300), (2297, 2301), (2297, 2302), (2297, 2303), (2297, 2304), (2297, 2305), (2297, 2306), (2297, 2307), (2297, 2308), (2297, 2309), (2297, 2310), (2297, 2311), (2297, 2312), (2297, 2313), (2297, 2314), (2297, 2315), (2297, 2316), (2297, 2317), (2297, 2318), (2297, 2319), (2297, 2320), (2297, 2321), (2297, 2322), (2297, 2323), (2297, 2324), (2297, 2733), (4, 11), (4, 12), (4, 13), (4, 14), (4, 17), (4, 20), (4, 23), (4, 25), (4, 27), (4, 54), (4, 55), (4, 62), (4, 63), (4, 67), (4, 86), (4, 87), (4, 96), (4, 101), (4, 126), (4, 156), (4, 157), (4, 192), (4, 193), (4, 255), (4, 292), (4, 293), (4, 312), (4, 313), (4, 408), (4, 482), (4, 2639), (4, 4692), (4, 4693), (2, 11), (2, 12), (2, 13), (2, 14), (2, 15), (2, 20), (2, 23), (2, 25), (2, 27), (2, 54), (2, 55), (2, 86), (2, 87), (2, 96), (2, 101), (2, 156), (2, 192), (2, 193), (2, 255), (2, 292), (2, 293), (2, 313), (2, 408), (2, 482), (2, 2639), (2, 4692), (2, 4693), (8, 11), (8, 12), (8, 13), (8, 14), (8, 17), (8, 18), (8, 19), (8, 20), (8, 23), (8, 25), (8, 54), (8, 55), (8, 62), (8, 67), (8, 86), (8, 87), (8, 96), (8, 101), (8, 109), (8, 110), (8, 111), (8, 126), (8, 156), (8, 157), (8, 192), (8, 193), (8, 255), (8, 292), (8, 293), (8, 312), (8, 313), (8, 408), (8, 482), (8, 2639), (8, 4692), (8, 4693), (9, 13), (9, 14), (9, 17), (9, 20), (9, 23), (9, 25), (9, 27), (9, 32), (9, 54), (9, 62), (9, 67), (9, 86), (9, 87), (9, 96), (9, 101), (9, 126), (9, 156), (9, 157), (9, 192), (9, 193), (9, 255), (9, 292), (9, 293), (9, 312), (9, 313)]
def winners := entries.toFinset
def excluded : Finset Move := {(4, 15),(4, 32),(4, 111),(2, 17),(2, 32),(2, 62),(2, 63),(2, 67),(2, 111),(2, 126),(2, 157),(2, 312),(8, 15),(8, 27),(8, 32),(8, 63),(9, 11),(9, 12),(9, 15),(9, 55),(9, 63),(9, 111),(9, 408),(9, 482),(9, 2639),(9, 4692),(9, 4693)}

def key (v : ℕ) := min (v % 2^171) ((v ^^^ full) % 2^171)
def side (i : ℕ) := if lawWt (extra i) ≤ 85 then extra i else extra i ^^^ full

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem complement (v : ℕ) : paint (v ^^^ full) = D \ paint v := by
  ext x
  by_cases hx : x ∈ D
  · have hf : full.testBit x = true := by
      rw [full, Nat.testBit_two_pow_sub_one, decide_eq_true (mem_range.mp hx)]
    simp [paint, Nat.testBit_xor, hx, hf]
  · simp [paint,hx]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem normalized_side (i : ℕ) : paint (side i) = normRow i := by
  unfold side normRow
  rw [lawWt_eq]
  split
  · rfl
  exact complement _

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem key_eq {v w : ℕ} (h : paint v = paint w) : key v = key w := by
  have hf : paint (v ^^^ full) = paint (w ^^^ full) := by rw [complement, complement,h]
  unfold key
  rw [Twin.same h,Twin.same hf]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
theorem alphabet_test :
    (∀ i ∈ alphabet, i < 4777) ∧ (alphabet.image (fun i => key (side i))).card = alphabet.card ∧
    masterIx ⊆ alphabet ∧ tailIds ⊆ masterIx ∧
    (∀ p ∈ winners, p.1 ∈ masterIx ∧ p.2 ∉ masterIx ∧ p.2 ∈ alphabet) ∧
    winners.card = 193 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem distinct : Set.InjOn normRow (↑alphabet : Set ℕ) := by
  intro i hi j hj e
  rw [← normalized_side,← normalized_side] at e
  exact (card_image_iff.mp alphabet_test.2.1) hi hj (key_eq e)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem ax {i : ℕ} (hi : i ∈ alphabet) : Axis (normRow i) i := by
  refine ⟨alphabet_test.1 i hi,?_⟩
  unfold normRow
  split
  · exact Or.inl rfl
  exact Or.inr rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem cover {p : Move} (hp : p ∈ winners) : pick p ⊆ alphabet :=
  insert_subset (alphabet_test.2.2.2.2.1 p hp).2.2
    ((erase_subset _ _).trans alphabet_test.2.2.1)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem encode {p : Move} (hp : p ∈ winners) :
    ∃ z, Encodes (F.Switch.realize p) z ∧ (F.Switch.realize p).image z = pick p :=
  encode_image (distinct.mono (cover hp)) (fun _ h => ax (cover hp h))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem edit {S : Finset ℕ} (hc : S.card = 15) (hd : (masterIx \ S).card = 1) :
    ∃ i a, i ∈ masterIx ∧ a ∉ masterIx ∧ S = pick (i,a) := by
  have hnew : (S \ masterIx).card = 1 := by
    have h₀ : masterIx.card = 15 := by decide +kernel
    have h₁ := card_sdiff_add_card_inter S masterIx
    have h₂ := card_sdiff_add_card_inter masterIx S
    rw [inter_comm] at h₂
    omega
  obtain ⟨i,hi⟩ := card_eq_one.mp hd
  obtain ⟨a,ha⟩ := card_eq_one.mp hnew
  have h1 := mem_sdiff.mp (show i ∈ masterIx \ S by rw [hi]; simp)
  have h2 := mem_sdiff.mp (show a ∈ S \ masterIx by rw [ha]; simp)
  refine ⟨i,a,h1.1,h2.2,?_⟩
  ext k
  simp only [pick,mem_insert,mem_erase]
  constructor
  · intro hk
    by_cases hm : k ∈ masterIx
    · exact .inr ⟨fun e => h1.2 (e ▸ hk),hm⟩
    have hn : k ∈ S \ masterIx := mem_sdiff.mpr ⟨hk,hm⟩
    rw [ha] at hn
    exact .inl (mem_singleton.mp hn)
  · rintro (rfl|⟨hn,hm⟩)
    · exact h2.1
    by_contra hk
    have ht : k ∈ masterIx \ S := mem_sdiff.mpr ⟨hm,hk⟩
    rw [hi] at ht
    exact hn (mem_singleton.mp ht)

open scoped Classical

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem sep_iff {H : Finset (Finset ℕ)} {z : Finset ℕ → ℕ} (he : H ⊆ E) (hz : Encodes H z) :
    sep (B ∪ H) ↔ misses (H.image z) = ∅ := by
  rw [← card_eq_zero,← gaps_card he hz,card_eq_zero]
  constructor
  · intro hs
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨hm,hn⟩ := mem_filter.mp ht
    by_cases h : t.1 = t.2.2.1
    · exact hn.not_ge (hs.1 t hm h)
    exact hn.not_ge (hs.2 t hm h)
  intro h
  have ht (t) (hm : t ∈ tests) : 2 ≤ count (B ∪ H) t :=
    le_of_not_gt fun hn => eq_empty_iff_forall_notMem.mp h t (mem_filter.mpr ⟨hm,hn⟩)
  exact ⟨fun t hm _ => ht t hm,fun t hm _ => ht t hm⟩
end F.Switch
