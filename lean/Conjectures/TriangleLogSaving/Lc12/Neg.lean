import Mathlib
open Finset
namespace LC12

private lemma singleMem (x : ℕ) (U : Finset ℕ) (h : ({x} ∩ U).card = 1) : x ∈ U := by
  by_contra hn
  simp [singleton_inter_of_notMem hn] at h

private lemma pairMem (x y : ℕ) (hne : x ≠ y) (U : Finset ℕ)
    (h : ({x,y} ∩ U).card = 1) : ¬ (x ∈ U ↔ y ∈ U) := by
  intro he
  by_cases hx : x ∈ U
  · rw [insert_inter_of_mem hx,singleton_inter_of_mem (he.mp hx)] at h
    simp [hne] at h
  · rw [insert_inter_of_notMem hx,singleton_inter_of_notMem (mt he.mpr hx)] at h
    simp at h

private lemma check173_179 : 123734 ≤ 4 * (173*179) ∧ 2*(173*179) < 123734 ∧
    (123734-173*179).Prime ∧ 123734 < (173*179).minFac^3 ∧
    (173*179).sqrt^2 ≠ 173*179 := by norm_num
private lemma check173_197 : 123734 ≤ 4 * (173*197) ∧ 2*(173*197) < 123734 ∧
    (123734-173*197).Prime ∧ 123734 < (173*197).minFac^3 ∧
    (173*197).sqrt^2 ≠ 173*197 := by norm_num
private lemma check173_239 : 123734 ≤ 4 * (173*239) ∧ 2*(173*239) < 123734 ∧
    (123734-173*239).Prime ∧ 123734 < (173*239).minFac^3 ∧
    (173*239).sqrt^2 ≠ 173*239 := by norm_num
private lemma check179_197 : 123734 ≤ 4 * (179*197) ∧ 2*(179*197) < 123734 ∧
    (123734-179*197).Prime ∧ 123734 < (179*197).minFac^3 ∧
    (179*197).sqrt^2 ≠ 179*197 := by norm_num
private lemma check179_239 : 123734 ≤ 4 * (179*239) ∧ 2*(179*239) < 123734 ∧
    (123734-179*239).Prime ∧ 123734 < (179*239).minFac^3 ∧
    (179*239).sqrt^2 ≠ 179*239 := by norm_num
private lemma check197_239 : 123734 ≤ 4 * (197*239) ∧ 2*(197*239) < 123734 ∧
    (123734-197*239).Prime ∧ 123734 < (197*239).minFac^3 ∧
    (197*239).sqrt^2 ≠ 197*239 := by norm_num

private lemma ob (A : Finset ℕ) (g : ℕ → Finset ℕ) (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A) :
    g x ∩ g y ∈ A.biUnion (fun i => A.image (fun j => g i ∩ g j)) :=
  mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨y,hy,rfl⟩⟩

private lemma good (N x : ℕ) (h : 1 ≤ x ∧ x ≤ N)
    (q : N ≤ 4*x ∧ 2*x < N ∧ (N-x).Prime ∧ N < x.minFac^3 ∧ x.sqrt^2 ≠ x) :
    x ∈ (Icc 1 N).filter (fun y => N ≤ 4*y ∧ 2*y < N ∧ (N-y).Prime ∧ N < y.minFac^3 ∧ y.sqrt^2 ≠ y) :=
  mem_filter.mpr ⟨mem_Icc.mpr h,q⟩

set_option maxHeartbeats 400000 in
private theorem obstruction (A : Finset ℕ) (vtx : ℕ → Finset ℕ) (U W : Finset ℕ)
    (h : ∀ T ∈ A.biUnion (fun i => A.image (fun j => vtx i ∩ vtx j)), T ≠ ∅ →
      (T ∩ U).card = 1 ∨ (T ∩ W).card = 1)
    (vf : ∀ a b : ℕ, a.Prime → b.Prime → a ≤ 248 → b ≤ 248 → vtx (a*b) = {a,b})
    (r173_179 : 173*179 ∈ A)
    (r173_197 : 173*197 ∈ A)
    (r173_239 : 173*239 ∈ A)
    (r179_197 : 179*197 ∈ A)
    (r179_239 : 179*239 ∈ A)
    (r197_239 : 197*239 ∈ A) : False := by
  have hit (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A) :
      vtx x ∩ vtx y ∈ A.biUnion (fun i => A.image (fun j => vtx i ∩ vtx j)) :=
    ob (A) (vtx) x y hx hy
  have v173_179 := vf 173 179 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e173_179 : ¬ (173 ∈ U ↔ 179 ∈ U) ∨ ¬ (173 ∈ W ↔ 179 ∈ W) := by
    have t := hit _ _ r173_179 r173_179
    rw [v173_179, inter_self] at t
    exact (h _ t (by simp)).imp (pairMem _ _ (by decide) _) (pairMem _ _ (by decide) _)
  have v173_197 := vf 173 197 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e173_197 : ¬ (173 ∈ U ↔ 197 ∈ U) ∨ ¬ (173 ∈ W ↔ 197 ∈ W) := by
    have t := hit _ _ r173_197 r173_197
    rw [v173_197, inter_self] at t
    exact (h _ t (by simp)).imp (pairMem _ _ (by decide) _) (pairMem _ _ (by decide) _)
  have v173_239 := vf 173 239 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e173_239 : ¬ (173 ∈ U ↔ 239 ∈ U) ∨ ¬ (173 ∈ W ↔ 239 ∈ W) := by
    have t := hit _ _ r173_239 r173_239
    rw [v173_239, inter_self] at t
    exact (h _ t (by simp)).imp (pairMem _ _ (by decide) _) (pairMem _ _ (by decide) _)
  have v179_197 := vf 179 197 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e179_197 : ¬ (179 ∈ U ↔ 197 ∈ U) ∨ ¬ (179 ∈ W ↔ 197 ∈ W) := by
    have t := hit _ _ r179_197 r179_197
    rw [v179_197, inter_self] at t
    exact (h _ t (by simp)).imp (pairMem _ _ (by decide) _) (pairMem _ _ (by decide) _)
  have v179_239 := vf 179 239 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e179_239 : ¬ (179 ∈ U ↔ 239 ∈ U) ∨ ¬ (179 ∈ W ↔ 239 ∈ W) := by
    have t := hit _ _ r179_239 r179_239
    rw [v179_239, inter_self] at t
    exact (h _ t (by simp)).imp (pairMem _ _ (by decide) _) (pairMem _ _ (by decide) _)
  have v197_239 := vf 197 239 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e197_239 : ¬ (197 ∈ U ↔ 239 ∈ U) ∨ ¬ (197 ∈ W ↔ 239 ∈ W) := by
    have t := hit _ _ r197_239 r197_239
    rw [v197_239, inter_self] at t
    exact (h _ t (by simp)).imp (pairMem _ _ (by decide) _) (pairMem _ _ (by decide) _)
  have s173 : 173 ∈ U ∨ 173 ∈ W := by
    have t := hit _ _ r173_179 r173_197
    have e : vtx (173*179) ∩ vtx (173*197) = {173} := by
      rw [v173_179,v173_197]
      decide
    rw [e] at t
    exact (h _ t (by simp)).imp (singleMem _ _) (singleMem _ _)
  have s179 : 179 ∈ U ∨ 179 ∈ W := by
    have t := hit _ _ r173_179 r179_197
    have e : vtx (173*179) ∩ vtx (179*197) = {179} := by
      rw [v173_179,v179_197]
      decide
    rw [e] at t
    exact (h _ t (by simp)).imp (singleMem _ _) (singleMem _ _)
  have s197 : 197 ∈ U ∨ 197 ∈ W := by
    have t := hit _ _ r173_197 r179_197
    have e : vtx (173*197) ∩ vtx (179*197) = {197} := by
      rw [v173_197,v179_197]
      decide
    rw [e] at t
    exact (h _ t (by simp)).imp (singleMem _ _) (singleMem _ _)
  have s239 : 239 ∈ U ∨ 239 ∈ W := by
    have t := hit _ _ r173_239 r179_239
    have e : vtx (173*239) ∩ vtx (179*239) = {239} := by
      rw [v173_239,v179_239]
      decide
    rw [e] at t
    exact (h _ t (by simp)).imp (singleMem _ _) (singleMem _ _)
  clear * - s173 s179 s197 s239 e173_179 e173_197 e173_239 e179_197 e179_239 e197_239
  clear * - e173_179 e173_197 e173_239 e179_197 e179_239 e197_239 s173 s179 s197 s239
  grind only

theorem neg : (open scoped Classical in
let V := fun (D x : ℕ) => (Finset.Icc 2 D).filter fun p => p.Prime ∧ p ∣ x
let obs := fun (D : ℕ) (R : Finset ℕ) => R.biUnion fun x => R.image fun y => V D x ∩ V D y
let R := fun N : ℕ => (Finset.Icc 1 N).filter fun x =>
  N ≤ 4*x ∧ 2*x < N ∧ (N-x).Prime ∧ N < x.minFac^3 ∧ x.sqrt^2 ≠ x
let D := fun N : ℕ => (N/2).sqrt
let B := fun N : ℕ => obs (D N) (R N)
let two := fun N : ℕ =>
  ∃ U W : Finset ℕ, U ⊆ Finset.Icc 2 (D N) ∧ W ⊆ Finset.Icc 2 (D N) ∧
    ∀ T ∈ B N, T ≠ ∅ → (T ∩ U).card = 1 ∨ (T ∩ W).card = 1
¬ two 123734) := by
  classical
  intro V obs R D B two h
  obtain ⟨U,W,_,_,h⟩ := h
  have vf (a b : ℕ) (ha : a.Prime) (hb : b.Prime) (ha' : a ≤ 248) (hb' : b ≤ 248) :
      V (D 123734) (a*b) = {a,b} := by
    have hd : D 123734 = 248 := by norm_num [D]
    rw [hd]
    ext x
    simp only [V,mem_filter,mem_Icc,mem_insert,mem_singleton]
    constructor
    · rintro ⟨_,hx,he⟩
      exact (hx.dvd_mul.mp he).imp (fun e => (Nat.prime_dvd_prime_iff_eq hx ha).mp e)
        (fun e => (Nat.prime_dvd_prime_iff_eq hx hb).mp e)
    · rintro (rfl|rfl)
      · exact ⟨⟨ha.two_le,ha'⟩,ha,dvd_mul_right _ _⟩
      · exact ⟨⟨hb.two_le,hb'⟩,hb,dvd_mul_left _ _⟩
  have r173_179 : 173*179 ∈ R 123734 := good 123734 (173*179) (by norm_num) check173_179
  have r173_197 : 173*197 ∈ R 123734 := good 123734 (173*197) (by norm_num) check173_197
  have r173_239 : 173*239 ∈ R 123734 := good 123734 (173*239) (by norm_num) check173_239
  have r179_197 : 179*197 ∈ R 123734 := good 123734 (179*197) (by norm_num) check179_197
  have r179_239 : 179*239 ∈ R 123734 := good 123734 (179*239) (by norm_num) check179_239
  have r197_239 : 197*239 ∈ R 123734 := good 123734 (197*239) (by norm_num) check197_239
  unfold B obs at h
  exact obstruction (R 123734) (V (D 123734)) U W h vf
    r173_179 r173_197 r173_239 r179_197 r179_239 r197_239

end LC12
