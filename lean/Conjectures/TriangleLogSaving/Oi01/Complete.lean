import Mathlib
import Conjectures.TriangleLogSaving.Oi01.Data
import Conjectures.TriangleLogSaving.Oi01.Half
import Conjectures.TriangleLogSaving.Oi01.Tree

/- ClassCover -/

namespace Orchard.Classify
open Finset Book

def invBits (u : ℕ) := allbits ^^^ u
def pick (u : ℕ) (b : Bool) := if b then u else invBits u
def occurs (a b c k : ℕ) : Bool :=
  ((pick a (k.testBit 0) &&& pick b (k.testBit 1) &&& pick c (k.testBit 2)) % 2^171 != 0)
def vote (a b c : ℕ) := (a &&& b) ||| (a &&& c) ||| (b &&& c)
def can (x m : ℕ) := blocks.any fun h => h.testBit x && below h m
def clues (x a b c : ℕ) :=
  occurs a b c 0 && occurs a b c 1 && occurs a b c 2 && occurs a b c 4 && occurs a b c 7 &&
  can x a && can x b && can x c &&
  (occurs a b c 3 || can x (vote a b (invBits c))) &&
  (occurs a b c 5 || can x (vote a (invBits b) c)) &&
  (occurs a b c 6 || can x (vote (invBits a) b c))
def which (x j : ℕ) := (tape >>> (8 * (6*x+j))) % 256 - 1
def clueAt (x : ℕ) :=
  let i := which x 0
  let j := which x 1
  let k := which x 2
  decide (i < 26) && decide (j < 26) && decide (k < 26) &&
    clues x (rowCode i) (rowCode j) (rowCode k)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem checked_clues : (List.range 171).all clueAt = true := by decide +kernel

theorem cells_inv (u : ℕ) : cells (invBits u) = D \ cells u := by
  ext x
  by_cases e : x ∈ D
  · have h : x < 171 := mem_range.mp e
    have k : allbits.testBit x = true := by
      rw [allbits,Nat.testBit_two_pow_sub_one]
      exact decide_eq_true h
    simp [mem_cells,invBits,Nat.testBit_xor,e,k]
  · simp [mem_cells,e]

theorem pick_spec {x : ℕ} (hx : x ∈ D) (u : ℕ) (b : Bool) :
    x ∈ cells (pick u b) ↔ (x ∈ cells u ↔ b = true) := by
  cases b <;> simp [pick,cells_inv,hx]

theorem occurs_iff (a b c k : ℕ) :
    occurs a b c k = true ↔ hit (cells a) (cells b) (cells c) k := by
  have nz (u : ℕ) : (u % 2^171 != 0) = true ↔ (cells u).Nonempty := by
    rw [nonempty_iff_ne_empty,←zero_c,ne_eq,same]
    simp
  rw [occurs,nz,cells_and,cells_and]
  constructor
  · rintro ⟨x,hx⟩
    have hd := small _ (mem_inter.mp hx).2
    rw [mem_inter,mem_inter,pick_spec hd,pick_spec hd,pick_spec hd] at hx
    exact ⟨x,hd,hx.1.1,hx.1.2,hx.2⟩
  · rintro ⟨x,hd,h1,h2,h3⟩
    exact ⟨x,by rw [mem_inter,mem_inter,pick_spec hd,pick_spec hd,pick_spec hd]; exact ⟨⟨h1,h2⟩,h3⟩⟩

theorem vote_spec (a b c : ℕ) : cells (vote a b c) = maj (cells a) (cells b) (cells c) := by
  simp only [vote,maj,cells_or,cells_and]

def Witness (x : ℕ) (U : Finset ℕ) := ∃ h ∈ blocks, x ∈ cells h ∧ mono (cells h) U

theorem witness {x m : ℕ} {U : Finset ℕ} (hx : x ∈ D) (hc : can x m = true)
    (hm : mono (cells m) U) : Witness x U := by
  obtain ⟨h,hh,he⟩ := List.any_eq_true.mp hc
  simp only [Bool.and_eq_true] at he
  obtain ⟨hx',hs⟩ := he
  have hi := (below_iff _ _).mp hs
  exact ⟨h,hh,mem_cells.mpr ⟨hx,hx'⟩,hm.imp (hi.trans ·) (Disjoint.mono_left hi)⟩

theorem distinct {A B C : Finset ℕ} (a : hit A B C 1) (b : hit A B C 2) :
    A ≠ B ∧ A ≠ C ∧ B ≠ C := by
  obtain ⟨x,_,u,v,w⟩ := a
  obtain ⟨y,_,_,z,t⟩ := b
  have xu := u.mpr (by decide)
  have yz := z.mpr (by decide)
  exact ⟨fun h => (by decide : ¬ (1:ℕ).testBit 1 = true) (v.mp (h ▸ xu)),
    fun h => (by decide : ¬ (1:ℕ).testBit 2 = true) (w.mp (h ▸ xu)),
    fun h => (by decide : ¬ (2:ℕ).testBit 2 = true) (t.mp (h ▸ yz))⟩

theorem inpool (rows : ∀ i ∈ I, r i = cells (rowCode i)) {U : Finset ℕ}
    (hu : U ∈ wide) (i : ℕ) (hi : i ∈ P) :
    cells (rowCode i) ∈ B ∧ ¬U ⊆ cells (rowCode i) ∧ (cells (rowCode i)).card ≤ 85 := by
  rw [← rows i (par_sub hi)]
  have hk : i ∈ keep := by
    have h : i < 26 := mem_range.mp hi
    exact mem_sdiff.mpr ⟨par_sub hi,by simp [lost]; omega⟩
  exact ⟨mem_image_of_mem _ hk, (mem_filter.mp hu).2 i hi, parent_bound rows i hi⟩
end Orchard.Classify

/- Classify -/

namespace Orchard
open Finset Book
namespace Classify

theorem witness_at (rows : ∀ i ∈ I, r i = cells (rowCode i)) {U : Finset ℕ}
    (hu : U ∈ wide) (x : ℕ) (hx : x ∈ D) : Witness x U := by
  have h := List.all_eq_true.mp checked_clues x (List.mem_range.mpr (mem_range.mp hx))
  simp only [clueAt,clues,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    occurs_iff,and_assoc] at h
  obtain ⟨hi,hj,hk,h0,h1,h2,h4,h7,ca,cb,cc,h3,h5,h6⟩ := h
  obtain ⟨ha,ua,sa⟩ := inpool rows hu _ (mem_range.mpr hi)
  obtain ⟨hb,ub,sb⟩ := inpool rows hu _ (mem_range.mpr hj)
  obtain ⟨hc,uc,sc⟩ := inpool rows hu _ (mem_range.mpr hk)
  obtain ⟨ab,ac,bc⟩ := distinct h1 h2
  rcases tri_mono hu ha hb hc ab ac bc ua ub uc sa sb sc h0 h1 h2 h4 h7 with
    d | d | d | ⟨f,d⟩ | ⟨f,d⟩ | ⟨f,d⟩
  · exact witness hx ca d
  · exact witness hx cb d
  · exact witness hx cc d
  · exact witness hx (h3.resolve_left f) (by rw [vote_spec,cells_inv]; exact d)
  · exact witness hx (h5.resolve_left f) (by rw [vote_spec,cells_inv]; exact d)
  · exact witness hx (h6.resolve_left f) (by rw [vote_spec,cells_inv]; exact d)

theorem classification (rows : ∀ i ∈ I, r i = cells (rowCode i)) {U : Finset ℕ}
    (hu : U ∈ wide) (sub : U ⊆ D) : ∃ m ∈ bank, U = cells m ∨ D \ U = cells m := by
  have a : Covered U blocks := by
    intro x hx
    obtain ⟨m,hm,j,h⟩ := witness_at rows hu x (sub hx)
    exact ⟨m,hm,j,h.resolve_right fun d => disjoint_left.mp d j hx⟩
  have b : Covered (D \ U) blocks := by
    intro x hx
    obtain ⟨dx,nx⟩ := mem_sdiff.mp hx
    obtain ⟨m,hm,j,h⟩ := witness_at rows hu x dx
    have d := h.resolve_left fun s => nx (s j)
    exact ⟨m,hm,j,fun y hy => mem_sdiff.mpr ⟨small m hy,disjoint_left.mp d hy⟩⟩
  rcases tested a b (union_sdiff_of_subset sub) disjoint_sdiff_self_right with
    ⟨m,hm,e⟩ | ⟨m,hm,e⟩
  · exact ⟨m,hm,.inl e⟩
  · exact ⟨m,hm,.inr e⟩

end Classify

open Classify in
theorem wide_family (rows : ∀ i ∈ I, r i = cells (rowCode i)) (small_fam : family ⊆ wide) :
    wide ⊆ family := by
  classical
  intro U hu
  obtain ⟨hp,no⟩ := mem_filter.mp hu
  obtain ⟨hs,ne,sz,_⟩ := mem_filter.mp hp
  have sub := mem_powerset.mp hs
  have large : 85 < (D \ U).card := by
    rw [card_sdiff_of_subset sub,show D.card = 171 from card_range _]
    omega
  obtain ⟨m,hm,e⟩ := classification rows hu sub
  rcases List.mem_cons.mp hm with h | h
  · rw [h,zero_c] at e
    rcases e with k | k
    · exact (ne.ne_empty k).elim
    · rw [k,card_empty] at large
      omega
  rcases List.mem_append.mp h with h | h
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have iP : i ∈ P := mem_range.mpr (List.mem_range.mp hi)
    rw [← rows i (par_sub iP)] at e
    rcases e with k | k
    · exact (no i iP k.subset).elim
    · rw [k] at large
      exact (not_lt_of_ge (parent_bound rows i iP) large).elim
  · rcases e with k | k
    · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨m,h,k.symm⟩)
    · have rev := reversed_bound small_fam m h
      rw [← k,Finset.sdiff_sdiff_eq_self sub] at rev
      exact (not_lt_of_ge sz rev).elim

end Orchard
