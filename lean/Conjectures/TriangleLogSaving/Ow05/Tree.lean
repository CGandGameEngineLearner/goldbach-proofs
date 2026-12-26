import Mathlib
import Conjectures.TriangleLogSaving.Ow05.Basis
import Conjectures.TriangleLogSaving.Ow05.Bits

namespace F.Run
open Finset

theorem flags_iff (s : List ℕ) (i : ℕ) : (flags s).testBit (192*i+191) = true ↔ i ∈ s := by
  induction s with
  | nil => simp [flags]
  | cons j s ih =>
    change (2^(192*j+191) ||| flags s).testBit (192*i+191) = true ↔ _
    rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,ih,List.mem_cons]
    simp only [decide_eq_true_eq, Nat.add_right_cancel_iff]
    apply or_congr_left
    omega

theorem scale {x : ℤ} {u : ℕ → ℤ} {i : ℕ} (hx : x.natAbs < 2^137)
    (hu : fits u) (hi : i ∈ range 184) : |x * u i| ≤ (2:ℤ)^179 := by
  have he := of_decide_eq_true (List.all_eq_true.mp hu i (List.mem_range.mpr (mem_range.mp hi)))
  have ha : |x| ≤ (2:ℤ)^137 := by rw [abs_le]; omega
  have hb : |u i| ≤ (2:ℤ)^42 := by rw [abs_le]; omega
  rw [abs_mul]
  exact (mul_le_mul ha hb (abs_nonneg _) (by positivity)).trans (by norm_num)

theorem proof {s : List ℕ} (hs : keep s = true) :
    ∀ i ∈ range 184, (combo s).value i = 0 ↔ i ∈ s := by
  simp only [keep,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hs
  obtain ⟨⟨⟨⟨⟨hp,hq⟩,hr⟩,ht⟩,hs⟩,w⟩ := hs
  have bnd : ∀ i ∈ range 184, |(combo s).value i| < (2:ℤ)^190 := by
    intro i hi
    obtain ⟨ha,hb,hc,hd,_⟩ := data
    have u := scale hp ha hi
    have v := scale hq hb hi
    have y := scale hr hc hi
    have z := scale ht hd hi
    rw [abs_le] at u v y z
    rw [abs_lt]
    unfold Mix.value
    omega
  intro i hi
  constructor
  · intro eq
    have hb := bit bnd hi eq
    rw [mix_lane] at hb
    have e := congrArg (fun n : ℕ => n.testBit (192*i+191)) w
    have ht := (flags_iff pool i).mpr (List.mem_range.mpr (mem_range.mp hi))
    apply (flags_iff s i).mp
    simpa only [Nat.testBit_or,Nat.testBit_and,hb,ht,Bool.true_and,Bool.true_or] using e.symm
  intro mem
  exact beq_iff_eq.mp (List.all_eq_true.mp hs i mem)

theorem extinguish {s : List ℕ} (hs : keep s = true) (z : ℕ → ℝ)
    {j : ℕ} (hj : j ∈ range 184) (hj' : j ∉ s)
    (ho : ∀ i ∈ range 184, i ∉ s → i ≠ j → lin (row i) z = 0) : lin (row j) z = 0 := by
  have h := mix_rel (combo s) z
  rw [sum_eq_single_of_mem j hj] at h
  · have hn : ((combo s).value j : ℝ) ≠ 0 := by exact_mod_cast mt (proof hs j hj).mp hj'
    exact (mul_eq_zero.mp h).resolve_left hn
  intro i hi hn
  by_cases m : i ∈ s
  · simp only [(proof hs i hi).mpr m,Int.cast_zero,zero_mul]
  rw [ho i hi m hn,mul_zero]

end F.Run

namespace F.Run
open Finset

def noisy (z : ℕ → ℝ) (e i : ℕ) : Prop := i ≠ e ∧ lin (row i) z ≠ 0

def linked (z : ℕ → ℝ) (e : ℕ) :=
  ∀ i ∈ range 184, ∀ j ∈ range 184, i ≠ j →
    noisy z e i → noisy z e j → TQuad.adj (sig i) (sig j) = true

theorem clear (z : ℕ → ℝ) (e : ℕ) (cross : linked z e) (n : ℕ) (s u : List ℕ)
    (ch : audit n s u = true)
    (subset : ∀ i ∈ range 184, i ∉ s → noisy z e i → i ∈ u) :
    ∀ i ∈ range 184, i ∉ s → lin (row i) z = 0 := by
  classical
  induction n generalizing s u with
  | zero =>
    rw [audit,Bool.and_eq_true,List.isEmpty_iff] at ch
    intro i hi hn
    by_contra nz
    have emp : ∀ j ∈ range 184, j ∉ s → noisy z e j → False := by
      intro j hj hf no
      have h := subset j hj hf no
      simp [ch.2] at h
    have ie : i = e := by by_contra ne; exact emp i hi hn ⟨ne,nz⟩
    subst i
    exact nz (extinguish ch.1 z hi hn (fun j hj hf ne => by
      by_contra hn'; exact emp j hj hf ⟨ne,hn'⟩))
  | succ n ih =>
    rw [audit,Bool.and_eq_true] at ch
    let C := (range 184).filter fun i => i ∉ s ∧ noisy z e i
    by_cases hC : C.Nonempty
    · let j := C.max' hC
      have hj := C.max'_mem hC
      obtain ⟨hj',hj'',hnj⟩ := mem_filter.mp hj
      have hu := subset j hj' hj'' hnj
      have res := ih (j::s) (smaller u j) (List.all_eq_true.mp ch.2 j hu) (by
        intro k hk kn nz
        simp only [List.mem_cons,not_or] at kn
        have le : k ≤ j := Finset.le_max' C k (mem_filter.mpr ⟨hk,kn.2,nz⟩)
        exact List.mem_filter.mpr ⟨subset k hk kn.2 nz,by rw [Bool.and_eq_true]; exact ⟨decide_eq_true (lt_of_le_of_ne le kn.1),cross j hj' k hk (Ne.symm kn.1) hnj nz⟩⟩)
      exfalso
      exact hnj.2 (extinguish ch.1 z hj' hj'' fun k hk hf ne =>
        res k hk (fun h => (List.mem_cons.mp h).elim ne hf))
    have emp : ∀ j ∈ range 184, j ∉ s → noisy z e j → False :=
      fun j hj hf no => hC ⟨j,mem_filter.mpr ⟨hj,hf,no⟩⟩
    intro i hi hn
    by_contra nz
    have ie : i = e := by by_contra ne; exact emp i hi hn ⟨ne,nz⟩
    subst i
    exact nz (extinguish ch.1 z hi hn (fun j hj hf ne => by
      by_contra hn'; exact emp j hj hf ⟨ne,hn'⟩))

end F.Run
