import Mathlib

namespace Conjectures.Goldbach.BinaryShiftResidueTransfer_aux
open Finset

/-- One prime plus exactly `k` positive powers of two, with witnesses bounded by the target. -/
def Represents (k n : ℕ) : Prop :=
  ∃ (p : Fin (n+1)) (e : Fin k → Fin (n+1)),
    Nat.Prime (p : ℕ) ∧ n = (p : ℕ) + ∑ i, 2 ^ ((e i : ℕ)+1)

def oddWindow (N : ℕ) : Finset ℕ := (Ioo 0 N).filter Odd

def residue (s : Finset ℕ) (r : ℕ) : Finset ℕ := s.filter (fun n => Nat.mod n 4 = r)

noncomputable def support (k N : ℕ) : Finset ℕ := by
  classical
  exact (oddWindow N).filter (Represents k)

theorem add_two {k n : ℕ} (h : Represents k n) : Represents (k+1) (n+2) := by
  obtain ⟨p,e,hp,he⟩ := h
  let grow (i : Fin (n+1)) : Fin (n+2+1) := ⟨i.val, by omega⟩
  refine ⟨grow p, Fin.cons (0 : Fin (n+2+1)) (fun i => grow (e i)), hp, ?_⟩
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  change n + 2 = p.val + (2 + ∑ i, 2 ^ ((e i).val+1))
  omega

theorem odd_card_split {s : Finset ℕ} (hs : ∀ n ∈ s, Odd n) :
    s.card = (residue s 1).card + (residue s 3).card := by
  have hu : residue s 1 ∪ residue s 3 = s := by
    ext n
    simp only [residue, mem_union, mem_filter]
    change ((n ∈ s ∧ HMod.hMod n 4 = 1) ∨ (n ∈ s ∧ HMod.hMod n 4 = 3)) ↔ n ∈ s
    constructor
    · rintro (h|h) <;> exact h.1
    · intro hn
      obtain ⟨a,ha⟩ := hs n hn
      by_cases h : HMod.hMod n 4 = 1
      · exact Or.inl ⟨hn,h⟩
      · exact Or.inr ⟨hn, by omega⟩
  have hd : Disjoint (residue s 1) (residue s 3) := by
    apply disjoint_left.mpr
    intro n h1 h3
    have h := (mem_filter.mp h1).2
    have h' := (mem_filter.mp h3).2
    change HMod.hMod n 4 = 1 at h
    change HMod.hMod n 4 = 3 at h'
    omega
  exact (congrArg Finset.card hu).symm.trans (card_union_of_disjoint hd)

/-- Adding two stays below the endpoint when `n ≡ 1 (mod 4)` and `4 ∣ N`. -/
theorem shift_card (k N : ℕ) (hN : Nat.mod N 4 = 0) :
    (residue (support k N) 1).card ≤ (residue (support (k+1) N) 3).card := by
  classical
  change HMod.hMod N 4 = 0 at hN
  apply card_le_card_of_injOn (fun n => n+2)
  · intro n hn
    change n+2 ∈ residue (support (k+1) N) 3
    obtain ⟨hs,h1⟩ := mem_filter.mp hn
    change HMod.hMod n 4 = 1 at h1
    obtain ⟨ho,hr⟩ := mem_filter.mp (show n ∈ (oddWindow N).filter (Represents k) from hs)
    obtain ⟨hi,⟨a,ha⟩⟩ := mem_filter.mp ho
    obtain ⟨hn0,hnN⟩ := mem_Ioo.mp hi
    apply mem_filter.mpr
    refine ⟨?_, by change HMod.hMod (n+2) 4 = 3; omega⟩
    change n+2 ∈ (oddWindow N).filter (Represents (k+1))
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,by omega⟩,
      ⟨a+1,by omega⟩⟩, add_two hr⟩
  · intro m _ n _ h
    simpa using h

theorem residue_card_le_half (N : ℕ) :
    2 * (residue (oddWindow N) 3).card ≤ (oddWindow N).card := by
  have h : (residue (oddWindow N) 3).card ≤ (residue (oddWindow N) 1).card := by
    apply card_le_card_of_injOn (fun n => n-2)
    · intro n hn
      change n-2 ∈ residue (oddWindow N) 1
      obtain ⟨ho,h3⟩ := mem_filter.mp hn
      change HMod.hMod n 4 = 3 at h3
      obtain ⟨hi,⟨a,ha⟩⟩ := mem_filter.mp ho
      obtain ⟨hn0,hnN⟩ := mem_Ioo.mp hi
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega, by omega⟩,
        ⟨a-1,by omega⟩⟩,by change HMod.hMod (n-2) 4 = 1; omega⟩
    · intro m hm n hn he
      have hm3 := (mem_filter.mp hm).2
      have hn3 := (mem_filter.mp hn).2
      change HMod.hMod m 4 = 3 at hm3
      change HMod.hMod n 4 = 3 at hn3
      change m-2=n-2 at he
      omega
  rw [odd_card_split (s := oddWindow N) (fun _ hn => (mem_filter.mp hn).2)]
  omega

/-- The sum of the two residue-support cardinalities is at least the size of the original support; the residue supports may overlap. -/
theorem support_le_residue_sum (k N : ℕ) (hN : Nat.mod N 4 = 0) :
    (support k N).card ≤ (residue (support k N) 3).card + (residue (support (k+1) N) 3).card := by
  classical
  have hsplit := odd_card_split (s := support k N) (fun n hn =>
    (mem_filter.mp (mem_filter.mp (show n ∈ (oddWindow N).filter (Represents k) from hn)).1).2)
  have h := shift_card k N hN
  omega

end Conjectures.Goldbach.BinaryShiftResidueTransfer_aux

open Conjectures.Goldbach.BinaryShiftResidueTransfer_aux in
/-- The only analytic hypothesis is the density of the `k`-power support among all odd targets. -/
theorem Conjectures.Goldbach.BinaryShiftResidueTransfer (k N : ℕ) (hN : Nat.mod N 4 = 0) (c : ℝ) (hc : 0 ≤ c)
    (hdensity : (1+c)*((oddWindow N).card:ℝ) ≤ 2*((support k N).card:ℝ)) :
    (1+c)*((residue (oddWindow N) 3).card:ℝ) ≤
      ((residue (support k N) 3).card:ℝ) + ((residue (support (k+1) N) 3).card:ℝ) := by
  have hcard := support_le_residue_sum k N hN
  have hwin : 2 * ((residue (oddWindow N) 3).card:ℝ) ≤ ((oddWindow N).card:ℝ) :=
    by exact_mod_cast residue_card_le_half N
  have hsum : ((support k N).card:ℝ) ≤ ((residue (support k N) 3).card:ℝ) +
      ((residue (support (k+1) N) 3).card:ℝ) := by exact_mod_cast hcard
  have hscaled := mul_le_mul_of_nonneg_left hwin (show 0 ≤ 1+c by linarith)
  linarith
