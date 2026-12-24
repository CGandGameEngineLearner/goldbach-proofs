import Conjectures.CenterManuscripts.GoelRationalQuotients.G24Threshold

/-
SPDX-License-Identifier: Apache-2.0
Original proof using the effective subspace theorem in lsernau/abc-lean
at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Copyright 2026 Anthropic, PBC
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Proof of the subspace theorem by Alpöge et al. with Claude, rewritten by
Luke Sernau with Claude. See the root file for the full Apache 2.0 license,
attribution and notices.
-/

open NumberField Finset
namespace SparseRat

open Real PowerSum
variable {ι : Type} [Fintype ι] {a b : ι → ℚ} {B n : ℕ} {s : List ℕ}
  {S : Finset (Place ℚ)}

theorem box_vec (r : Fintype.card ι ≤ B) (hb : ∀ i, Box B (b i)) :
    affineAbsLogHeight b ≤ ((B*B:ℕ):ℝ) := by
  rw [Nat.cast_mul]
  exact affineAbsLogHeight_le_mul r fun i ↦ (hb i).height

theorem pow_vec (r : Fintype.card ι ≤ B) (hb : ∀ i, Box B (b i)) (n : ℕ) :
    absLogHeight (b^n) ≤ n * ((B*B:ℕ):ℝ) := by
  rw [show absLogHeight (b^n) = n * absLogHeight b from absLogHeight_pow b n]
  exact mul_le_mul_of_nonneg_left
    ((absLogHeight_le_affineAbsLogHeight _).trans (box_vec r hb)) (Nat.cast_nonneg _)

theorem local_large {v : PrimeQ} (hv : Place.finite v ∈ S) {x y : ℚ}
    (hx : 2 ≤ (Place.finite v).abs x) (hy : y ≠ 0) (hyv : (Place.finite v).abs y ≤ 1)
    (n : ℕ) :
    (n : ℝ)/2 ≤ proximityOn S (x^n / y) := by
  let w := Place.finite v
  have h : (2:ℝ)^n ≤ w.abs (x^n / y) := by
    rw [map_div₀,map_pow]
    exact (pow_le_pow_left₀ (by norm_num) hx _).trans
      (le_div_self (by positivity) (w.abs.pos hy) hyv)
  have h1 := log_le_finrank_mul_proximityOn hv (x^n / y)
  rw [Module.finrank_self, Nat.cast_one, one_mul] at h1
  refine le_trans ?_ ((Real.log_le_log (by positivity) h).trans h1)
  rw [Real.log_pow,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg _)

def primeCut (B : ℕ) :=
  domStart B (B*B) B + relAt B (B*B) B (B*B) +
    domStart B (3^relSize B (B*B)) B

theorem good_bases (size : Fintype.card ι ≤ B) (ca : ∀ i, Box B (a i))
    (cb : ∀ i, Box B (b i)) (bp : ∀ i, 0 < b i) (inj : Function.Injective b)
    (large : primeCut B ≤ n) (good : GoodDen s (a ⬝ᵥ b^n)) (k : ι) (ak : a k ≠ 0) :
    GoodDen s (b k) := by
  classical
  by_contra hn
  obtain ⟨v,off,bad⟩ := bad_place hn
  obtain ⟨S,hS⟩ := exists_smallPrimes B
  have mem : Place.finite v ∈ S := by
    by_contra hv
    rw [hS.unit hv (cb k) (bp k).ne'] at bad
    norm_num at bad
  have nz : a ⬝ᵥ b^n ≠ 0 := by
    have na : a ≠ 0 := fun he ↦ ak (congrFun he k)
    have l : domStart B (B*B) (Fintype.card ι) ≤ n := by
      refine le_trans ?_ large
      unfold primeCut
      exact le_trans (by unfold domStart; gcongr : domStart B (B*B) (Fintype.card ι)
        ≤ domStart B (B*B) B) (by omega)
    simpa only [dotProduct,Pi.pow_apply] using
      relation_impossible na cb bp inj (fun i j hj ↦ (ca i).rel (ca j) hj) l
  have unit (w : Place ℚ) (hw : w ∉ S) (i : ι) : w.abs ((b^n) i) = 1 := by
    rw [Pi.pow_apply,map_pow,hS.unit hw (cb i) (bp i).ne',one_pow]
  have loc := local_large mem bad nz (good.off off) n
  have l : relAt B (B*B) B (B*B) ≤ n := by unfold primeCut at large; omega
  obtain ⟨z,hz,he,ht⟩ := small_relation hS ak (fun w hw i _ ↦ unit w hw i)
    size (box_vec size ca) (pow_vec size cb n) l
    (Or.inr ⟨fun w hw ↦ unit w hw k,by simpa only [Pi.pow_apply] using loc⟩)
  apply no_short_relation hz cb bp inj ht _ he
  refine le_trans ?_ large
  unfold primeCut
  apply le_trans _ (Nat.le_add_left ..)
  unfold domStart
  gcongr
end SparseRat
