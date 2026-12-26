import Conjectures.TriangleLogSaving.Ra01.Cut
import Conjectures.TriangleLogSaving.Ra05.Soundness

/-! An integer certificate for each cut bound. The 12-bit signed
factor entries use Ra05Graph's dot product decoder. The certificate
can be approximate because the exact remainder is diagonally dominant. -/

namespace RAOne
open Finset Ra05Graph Ra05Data

def zsum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => zsum f n + f n

lemma zsum_eq (f : ℕ → ℤ) (n : ℕ) : zsum f n = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [zsum]
  | succ n ih =>
    rw [zsum, ih, Fin.sum_univ_castSucc]
    rfl

structure CutData where
  deg : List ℕ
  diag : List ℕ
  rows : List ℕ
  scale : ℕ

variable (g : List ℕ) (A : CutData) (n k U : ℕ)

def approx (i j : ℕ) : ℤ :=
  let a := A.rows.getD i 0
  let b := A.rows.getD j 0
  ((dotP12 n a b).1 : ℤ) - (dotP12 n a b).2

def certEntry (i j : ℕ) : ℤ :=
  let d₁ : ℤ := A.deg.getD i 0
  let d₂ : ℤ := A.deg.getD j 0
  let v₁ : ℤ := A.diag.getD i 0
  let v₂ : ℤ := A.diag.getD j 0
  let e : ℤ := if (g.getD i 0).testBit j then 1 else 0
  2 * (k:ℤ)^2 * (32 * e + if i = j then v₁ else 0)
    - k * ((32 * d₁ + v₁) + (32 * d₂ + v₂)) + 64 * U

def gap (i j : ℕ) : ℤ := A.scale * certEntry g A k U i j - approx A n i j

def checkDD : Bool :=
  allFinAux (fun i =>
    decide (zsum (fun j => if i = j then 0 else |gap g A n k U i j|) n ≤
      gap g A n k U i i)) n

def checkDegree (M V : ℕ) : Bool :=
  allFinAux (fun i => popMask n (g.getD i 0) == A.deg.getD i 0) n &&
    (zsum (fun i => A.deg.getD i 0) n == (M:ℤ)) &&
    (zsum (fun i => (A.deg.getD i 0 : ℤ)^2) n == (V:ℤ))

def chol (i j : Fin n) : ℤ := getS12 (A.rows.getD i.val 0) j.val
def dual (i : Fin n) : ℤ := A.diag.getD i.val 0

lemma degree_data (M V : ℕ) (h : checkDegree g A n M V = true) :
    (∀ i, degZ (gFn g n) i = (A.deg.getD i.val 0 : ℤ)) ∧
    mass (gFn g n) = (M:ℤ) ∧ energy (gFn g n) = (V:ℤ) := by
  simp only [checkDegree, Bool.and_eq_true, beq_iff_eq] at h
  have he (i : Fin n) : degZ (gFn g n) i = (A.deg.getD i.val 0 : ℤ) := by
    have ht : popMask n (g.getD i.val 0) = A.deg.getD i.val 0 :=
      beq_iff_eq.mp (allFinAux_sound h.1.1 i.val i.isLt)
    rw [← ht, popMask_eq, Nat.cast_sum]
    simp only [degZ, gVal, gFn, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    refine sum_congr rfl fun j _ => ?_
    congr!
  simp only [zsum_eq] at h
  refine ⟨he, ?_, ?_⟩
  · simpa only [mass, he] using h.1.2
  · simpa only [energy, he] using h.2

lemma gap_eq (hd : ∀ i, degZ (gFn g n) i = (A.deg.getD i.val 0 : ℤ)) (i j : Fin n) :
    gap g A n k U i.val j.val =
      (A.scale:ℤ) * cutM (gFn g n) k U (dual A n) i j -
        ∑ t, chol A n i t * chol A n j t := by
  simp only [gap, certEntry, approx, dotP12_eq, cutM, hd, dual, chol, gVal,
    gFn, Fin.val_inj]
  congr!

lemma DD_data (hd : ∀ i, degZ (gFn g n) i = (A.deg.getD i.val 0 : ℤ))
    (h : checkDD g A n k U = true) (i : Fin n) :
    ∑ j ∈ univ.erase i, |(A.scale:ℤ) * cutM (gFn g n) k U (dual A n) i j -
        ∑ t, chol A n i t * chol A n j t| ≤
      (A.scale:ℤ) * cutM (gFn g n) k U (dual A n) i i -
        ∑ t, chol A n i t * chol A n i t := by
  have hj := allFinAux_sound h i.val i.isLt
  rw [decide_eq_true_eq, zsum_eq] at hj
  rw [← add_sum_erase _ _ (mem_univ i)] at hj
  simp only [ite_true, zero_add, Fin.val_inj] at hj
  refine le_trans (le_of_eq ?_) (hj.trans_eq (gap_eq g A n k U hd i i))
  refine sum_congr rfl fun j hji => ?_
  rw [ite_eq_right (Ne.symm (mem_erase.mp hji).1), gap_eq g A n k U hd]

theorem certify_cut (M V : ℕ) (hS : ∀ i j, gFn g n i j = gFn g n j i)
    (hscale : 0 < A.scale) (hk : 0 < k)
    (hd : checkDegree g A n M V = true) (h : checkDD g A n k U = true) :
    mass (gFn g n) = (M:ℤ) ∧ energy (gFn g n) = (V:ℤ) ∧
    ∀ C ∈ parts n k, crossCount (gFn g n) C ≤ U := by
  obtain ⟨he,hm,hv⟩ := degree_data g A n M V hd
  refine ⟨hm,hv,fun C hc => ?_⟩
  exact cut_bound _ hS (L := chol A n) (v := dual A n) (b := (A.scale:ℤ))
    (by exact_mod_cast hscale) hk (DD_data g A n k U he h) C (mem_parts.mp hc)

end RAOne
