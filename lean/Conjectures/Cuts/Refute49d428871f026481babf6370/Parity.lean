import Conjectures.Cuts.Refute49d428871f026481babf6370.Run
import Conjectures.Cuts.Refute49d428871f026481babf6370.Forced
import Conjectures.Cuts.Refute49d428871f026481babf6370.O4.Normalize
import Conjectures.TriangleLogSaving.Oe02.Bridge
import Conjectures.TriangleLogSaving.Oe02.Key

/-! Any realizable normalized side has zero pairing with every relabeled
column check.  An assignment can therefore be closed as soon as it
covers all the coordinates of such a check and gives it odd weight. -/
namespace RH
open Finset OE OI OI.Search
open scoped Classical

def lift0 := OE.fold G [21,22,44,96,102,122]
def clear (U : Finset ℕ) (z : ℕ) := (∑ i ∈ U, dig z i) = 0
def Clear (U : Finset ℕ) := ∀ j < 8, clear U (lift0 ^^^ C j)

lemma side_even {f : ℕ → ℕ} (hf : bij f) {a : ℕ} (ha : a < 16)
    {V U : Finset ℕ} (hV : V ⊆ firstCols) (hs : O4.Small f V U) :
    clear U (relabel f (T a)) := by
  have hi : Set.InjOn f (↑U : Set ℕ) := fun _ hx _ hy => hf.injOn (hs.1 hx) (hs.1 hy)
  have him : U.image f ⊆ JG13KPrime.Q0 := by
    intro q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    exact hf.mapsTo (hs.1 hx)
  have hh : ∑ q ∈ U.image f, dig (T a) (JG13KPrime.idx0 q) = 0 := by
    have hc := Bridge.cut_even ha hV
    rcases hs.2.2 with he|he
    · rwa [he] at hc
    · have ht := sum_sdiff (f := fun q => dig (T a) (JG13KPrime.idx0 q)) him
      rw [←he,hc,zero_add,Bridge.total_even ha] at ht
      exact ht
  rw [sum_image hi] at hh
  unfold clear
  refine Eq.trans (sum_congr rfl ?_) hh
  intro x hx
  unfold dig
  rw [relabel_inside _ _ (hs.1 hx)]

theorem clean {f : ℕ → ℕ} (hf : bij f)
    (h0 : ∀ i < 8, relabel f (T (i*2)) = C i)
    (h1 : ∃ c < 8, relabel f (T 1) = lift0 ^^^ C c)
    {V U : Finset ℕ} (hV : V ⊆ firstCols) (hs : O4.Small f V U) : Clear U := by
  have hC (i : ℕ) (hi : i < 8) : clear U (C i) := by
    rw [←h0 i hi]
    exact side_even hf (by omega) hV hs
  obtain ⟨c,hc,e⟩ := h1
  have p := side_even hf (show 1 < 16 by decide) hV hs
  rw [e] at p
  intro j hj
  have pc := hC c hc
  have pj := hC j hj
  simp only [clear,Bridge.dig_xor,sum_add_distrib] at p pc pj ⊢
  rw [pc,add_zero] at p
  rw [pj,add_zero,p]

def idx (op : ℕ) : ℕ := if op = 2001 then 7 else if op = 2011 then 2 else 0

def conflict (op a v : ℕ) : Bool :=
  let z := lift0 ^^^ C (idx op)
  decide (z < 2^171) && !(OI.Search.hit (minus z (a ||| v))) &&
    (Bridge.squash (z &&& a) 8).testBit 0

lemma conflict_false {op a v : ℕ} {U : Finset ℕ} (hd : U ⊆ D) (h : Clear U)
    (ha : bits a ⊆ U) (hv : bits v ⊆ D \ U) (hp : conflict op a v = true) : False := by
  let z := lift0 ^^^ C (idx op)
  have ih : idx op < 8 := by unfold idx; split_ifs <;> decide
  have he : ∑ i ∈ U, dig z i = 0 := h _ ih
  change (decide (z < 2^171) && !(OI.Search.hit (minus z (a ||| v))) &&
    (Bridge.squash (z &&& a) 8).testBit 0) = true at hp
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at hp
  obtain ⟨⟨hz,hm⟩,ho⟩ := hp
  have sub : bits z ⊆ bits a ∪ bits v := by
    rw [←bits_union]
    by_contra nh
    have hx := (miss_iff _ _).mpr nh
    simp [hm] at hx
  have he' : (∑ i ∈ D, dig (z &&& a) i) = 0 := by
    rw [←he]
    symm
    calc
      _ = ∑ i ∈ U, dig (z &&& a) i := by
        refine sum_congr rfl ?_
        intro i hi
        have h' : i < 171 := mem_range.mp (hd hi)
        cases e : z.testBit i with
        | false => simp [dig,Nat.testBit_and,e]
        | true =>
          have hin := (mem_union.mp (sub (mem_bits.mpr ⟨h',e⟩))).resolve_right
            (fun hh => (mem_sdiff.mp (hv hh)).2 hi)
          simp [dig,Nat.testBit_and,e,(mem_bits.mp hin).2]
      _ = _ := by
        apply sum_subset hd
        intro i hi hn
        have hn' : a.testBit i ≠ true := fun he => hn (ha (mem_bits.mpr ⟨mem_range.mp hi,he⟩))
        simp [dig,Nat.testBit_and,hn']
  rw [←Bridge.squash_sum _ (lt_of_le_of_lt Nat.and_le_left hz)] at he'
  simp [dig,ho] at he'

end RH
