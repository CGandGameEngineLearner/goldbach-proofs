import Conjectures.TriangleLogSaving.Oo02.Data

namespace OO02
open Finset OA07Frame OF02Frame OF05 OF04
open scoped Classical
noncomputable section

abbrev Item := Edge × ℕ
def size (t : Bool) : ℕ := if t then 49 else 54

-- Bit i records membership of the cut in family i.
def items (t : Bool) : List Item :=
  let L := candidates t
  let table := if t then maskTrue else maskFalse
  L.zip ((List.range L.length).map fun j => (table >>> (56*j)) % 2^56)

def rows (t : Bool) (i : ℕ) := (items t).filter fun e => e.2.testBit i
def block (t : Bool) (i : ℕ) : Family := ((rows t i).map (fun e => pairSet e.1)).toFinset

lemma projection (t : Bool) : (items t).map Prod.fst = candidates t := by
  unfold items
  exact List.map_fst_zip (by simp)

lemma in_candidates {t : Bool} {e : Item} (h : e ∈ items t) : e.1 ∈ candidates t := by
  rw [← projection]
  exact List.mem_map.mpr ⟨e,h,rfl⟩

lemma block_sub (t : Bool) (i : ℕ) : block t i ⊆ V t := by
  intro C hc
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
  exact mem_filter.mpr (one (in_candidates (List.mem_filter.mp he).1))

lemma included {t : Bool} {C : Finset ℕ} (hc : C ∈ V t) : ∃ e ∈ items t, pairSet e.1 = C := by
  obtain ⟨c,hc',h⟩ := from_cut (t := t) (mem_filter.mp hc)
  rw [← projection] at hc'
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc'
  exact ⟨e,he,h⟩

lemma inject {t : Bool} {e f : Item} (he : e ∈ items t) (hf : f ∈ items t)
    (h : pairSet e.1 = pairSet f.1) : e = f := by
  have nd : ((items t).map Prod.fst).Nodup := by rw [projection]; exact candidates_nodup t
  exact List.inj_on_of_nodup_map nd he hf
    (edge_inj (basic (in_candidates he)) (basic (in_candidates hf)) h)

lemma block_card (t : Bool) (i : ℕ) : (block t i).card = (rows t i).length := by
  have nd : ((items t).map Prod.fst).Nodup := by rw [projection]; exact candidates_nodup t
  have ht : ((rows t i).map (fun e => pairSet e.1)).Nodup := by
    refine List.Nodup.map_on ?_ (nd.of_map.filter _)
    exact fun a ha b hb => inject (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1
  rw [block,List.toFinset_card_of_nodup ht,List.length_map]

lemma has_bit {t : Bool} {i : ℕ} {e : Item} (h : e ∈ items t) :
    pairSet e.1 ∈ block t i ↔ e.2.testBit i = true := by
  rw [block,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨f,hf,he⟩
    obtain ⟨hf,hb⟩ := List.mem_filter.mp hf
    exact (inject hf h he) ▸ hb
  · intro hb
    exact ⟨e,List.mem_filter.mpr ⟨h,hb⟩,rfl⟩

def common (l : List Item) (a : ℕ) := l.foldl (fun b e => b &&& e.2) a

lemma common_iff {l : List Item} {a i : ℕ} :
    (common l a).testBit i = true ↔ a.testBit i = true ∧ ∀ e ∈ l, e.2.testBit i = true := by
  induction l generalizing a with
  | nil => simp [common]
  | cons e l ih =>
    change (common l (a &&& e.2)).testBit i = true ↔ _
    simp only [ih,Nat.testBit_and,Bool.and_eq_true,List.forall_mem_cons,and_assoc]

end
end OO02
