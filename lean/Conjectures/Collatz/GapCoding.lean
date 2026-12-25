import Mathlib
import Conjectures.Collatz.GapRank

open Finset
open scoped Classical

namespace RankBoxes

private abbrev allowed (h z b : ℕ) :=
  0 < b ∧ 2^b*z % 3 = 1 ∧ (h = 0 ∨ 2^b*z % 9 ≠ 1)

private def back (z b : ℕ) := (2^b*z-1)/3

private lemma unit {h z b : ℕ} (pos : 0 < h) (a : allowed h z b) : back z b % 3 ≠ 0 := by
  unfold back
  have one := a.2.1
  have nine := a.2.2.resolve_left pos.ne'
  omega

private def width (h : ℕ) := if h = 0 then 2 else 3

private noncomputable def idx (h z b : ℕ) := ((Icc 1 b).filter (allowed h z)).card

private def groupSize (k : ℕ) := if k = 0 then 1 else 2 * 3^(k-1)

private noncomputable def slotSet (N h z b : ℕ) :=
  univ.filter (fun a : Fin N => idx h z b = a.val / width h + 1)

private lemma slotMem {N h z b : ℕ} {a : Fin N} :
    a ∈ slotSet N h z b ↔ idx h z b = a.val / width h + 1 := by
  simp [slotSet]

private lemma slots (N h z b : ℕ) (hz : z % 3 ≠ 0) (ha : allowed h z b) (hc : b+3 ≤ N) :
    (slotSet N h z b).card = width h := by
  have pos : 0 < idx h z b := card_pos.mpr ⟨b,mem_filter.mpr
    ⟨mem_Icc.mpr ⟨ha.1,le_rfl⟩,ha⟩⟩
  obtain ⟨u,v⟩ := (Conjectures.Collatz.GapRank h z _ hz pos).2 b ha rfl
  rw [← card_range (width h)]
  refine card_bij' (fun a _ => a.val % width h)
    (fun j hj => ⟨(idx h z b - 1)*width h+j,?_⟩) ?_ ?_ ?_ ?_
  all_goals
    try intro a ha'
    try rw [mem_range] at hj
    try rw [mem_range] at ha'
    try rw [slotMem] at ha'
    try rw [slotMem]
    try rw [mem_range]
    try apply Fin.ext
    by_cases eq : h = 0
    · have hu : 2*idx h z b ≤ b+1 := (u eq).1
      simp only [width,ite_eq_left eq]
      simp only [width,ite_eq_left eq] at *
      omega
    · have hv : 3*idx h z b ≤ b+3 := (v (by omega)).1
      simp only [width,ite_eq_right eq]
      simp only [width,ite_eq_right eq] at *
      omega

private def admissible {N k : ℕ} (n y : ℕ) (a : Fin k → Fin N) : Prop :=
  ∃ b : Fin k → ℕ, ∃ z : ℕ → ℕ, z 0 = y ∧ (∑ i, b i) ≤ n ∧
    ∀ i : Fin k, let h := k-(i.val+1)
                 allowed h (z i.val) (b i) ∧ z (i.val+1) = back (z i.val) (b i) ∧
                 idx h (z i.val) (b i) = (a i).val / width h + 1

private lemma cons_iff {N k : ℕ} (n y : ℕ) (a : Fin N) (as' : Fin k → Fin N) :
    admissible n y (Fin.cons (α := fun _ => Fin N) a as') ↔
      ∃ b ∈ (Icc 1 n).filter (allowed k y), a ∈ slotSet N k y b ∧
        admissible (n-b) (back y b) as' := by
  constructor
  · rintro ⟨b,z,hy,hn,h⟩
    rw [Fin.sum_univ_succ] at hn
    have f := h 0
    simp only [Fin.val_zero,hy,Fin.cons_zero,Nat.zero_add,Nat.add_sub_cancel] at f
    refine ⟨b 0,mem_filter.mpr ⟨mem_Icc.mpr ⟨f.1.1,by omega⟩, f.1⟩,
      slotMem.mpr f.2.2,fun i => b i.succ,fun i => z (i+1),f.2.1,by dsimp only; omega,?_⟩
    intro i
    simpa only [Fin.val_succ,Fin.cons_succ,Nat.succ_sub_succ_eq_sub] using h i.succ
  · rintro ⟨b,hb,ha,c,z,hz,hn,h⟩
    obtain ⟨le',ok⟩ := mem_filter.mp hb
    have le := (mem_Icc.mp le').2
    let w : ℕ → ℕ := fun j => Nat.casesOn j y z
    refine ⟨Fin.cons (α := fun _ => ℕ) b c,w,rfl,?_,?_⟩
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      omega
    · intro i
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.val_zero,Nat.zero_add,Nat.add_sub_cancel,Fin.cons_zero]
        exact ⟨ok,hz,slotMem.mp ha⟩
      | succ i =>
        simp only [Fin.val_succ,Fin.cons_succ,Nat.succ_sub_succ_eq_sub]
        exact h i

private noncomputable def words (N k n y : ℕ) :=
  (univ : Finset (Fin k → Fin N)).filter (admissible n y)

private lemma contains {N k n y : ℕ} {a : Fin k → Fin N} :
    a ∈ words N k n y ↔ admissible n y a := by simp [words]

private lemma empty_count (N n y : ℕ) : (words N 0 n y).card = 1 := by
  have e : words N 0 n y = univ := by
    ext a
    simp only [contains,mem_univ,iff_true]
    exact ⟨fun _ => 0,fun _ => y,rfl,by simp,fun i => Fin.elim0 i⟩
  rw [e,card_univ]
  simp

private lemma count (N k n y : ℕ) (hz : y % 3 ≠ 0) (cap : n+3 ≤ N) :
    (words N (k+1) n y).card = ∑ b ∈ (Icc 1 n).filter (allowed k y),
      width k * (words N k (n-b) (back y b)).card := by
  let e := Fin.consEquiv (n := k) (fun _ => Fin N)
  let B := (Icc 1 n).filter (allowed k y)
  let W (b : ℕ) := ((slotSet N k y b) ×ˢ (words N k (n-b) (back y b))).image e
  have union_eq : words N (k+1) n y = B.biUnion W := by
    ext a
    obtain ⟨⟨u,v⟩,rfl⟩ := e.surjective a
    rw [contains,mem_biUnion]
    change admissible n y (Fin.cons (α := fun _ => Fin N) u v) ↔ _
    rw [cons_iff]
    simp only [W,mem_image,e.injective.eq_iff,exists_eq_right,mem_product,B,contains]
  have unique : (B : Set ℕ).PairwiseDisjoint W := by
    intro b hb c hc ne
    apply disjoint_left.mpr
    intro a ab ac
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ab
    have hv := (mem_product.mp hu).1
    obtain ⟨v,vh,eq⟩ := mem_image.mp ac
    have ve : v = u := e.injective eq
    subst v
    have hw := (mem_product.mp vh).1
    let j := u.1.val / width k + 1
    have t := (Conjectures.Collatz.GapRank k y j hz (Nat.succ_pos _)).1
    exact ne (t.unique ⟨(mem_filter.mp hb).2,slotMem.mp hv⟩ ⟨(mem_filter.mp hc).2,slotMem.mp hw⟩)
  rw [union_eq,card_biUnion unique]
  refine sum_congr rfl fun b hb => ?_
  have he := mem_filter.mp hb
  have le := (mem_Icc.mp he.1).2
  unfold W
  rw [card_image_of_injective _ e.injective,card_product,
    slots N k y b hz he.2 (by omega)]

end RankBoxes

open RankBoxes

theorem Conjectures.Collatz.GapCoding : (by
  classical
  exact (let A : ℕ → ℕ → ℕ → Prop := fun h z b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1); let D : ℕ → ℕ → ℕ := fun z b => (2 ^ b * z - 1) / 3; let R : ℕ → ℕ → ℕ → ℕ := fun h z b => ((Finset.Icc 1 b).filter (A h z)).card; let G : ℕ → ℕ → ℕ → ℕ := fun k n z => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1) (fun h g m w => (Finset.Icc 1 m).sum (fun b => if A h w b then g (m - b) (D w b) else 0)) k n z; let q : ℕ → ℕ := fun k => 2 * 3 ^ (k - 1); ∀ k n y : ℕ, 0 < k → y % 3 ≠ 0 → q k * G k n y = ((Finset.univ : Finset (Fin k → Fin (n + 3 * k))).filter (fun a => ∃ b : Fin k → ℕ, ∃ z : ℕ → ℕ, z 0 = y ∧ (Finset.univ.sum b) ≤ n ∧ ∀ i : Fin k, let h := k - (i.val + 1); A h (z i.val) (b i) ∧ z (i.val + 1) = D (z i.val) (b i) ∧ R h (z i.val) (b i) = (a i).val / (if h = 0 then 2 else 3) + 1)).card)) := by
  intro A D R G q k n y hk hy
  have recCount (N j m z : ℕ) (cap : m + 3*j ≤ N) (unitz : j = 0 ∨ z % 3 ≠ 0) :
      (words N j m z).card = groupSize j * G j m z := by
    induction j generalizing m z with
    | zero =>
      rw [empty_count]
      rfl
    | succ j ih =>
      have e : groupSize (j+1) = width j * groupSize j := by
        cases j with
        | zero => rfl
        | succ j => simp [width,groupSize,pow_succ]; ring
      have gz : G (j+1) m z = ∑ b ∈ (Icc 1 m).filter (allowed j z), G j (m-b) (back z b) := by
        rw [sum_filter]; rfl
      rw [count N j m z (unitz.resolve_left (by omega)) (by omega), e, gz, mul_sum]
      refine sum_congr rfl fun b hb => ?_
      rw [ih (m-b) (back z b) (by omega) (or_iff_not_imp_left.mpr
        fun p => unit (by omega) (mem_filter.mp hb).2),mul_assoc]
  have e := recCount (n+3*k) k n y le_rfl (.inr hy)
  rw [groupSize,ite_eq_right hk.ne'] at e
  exact e.symm
