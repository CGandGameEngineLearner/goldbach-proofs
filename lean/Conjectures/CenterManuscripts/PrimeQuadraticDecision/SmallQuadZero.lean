import Mathlib
import Conjectures.CenterManuscripts.PrimeQuadraticDecision.QuadAlgebra
import Conjectures.CenterManuscripts.PrimeQuadraticDecision.SplitDegrees

/-!
# SmallQuadZero

Generalized Cassels theorem for an arbitrary `m × m` symmetric integer matrix `M`:
if `x^T M x = 0` has a nonzero integer solution `x : Fin m → ℤ`, then it has one with
`max_i |x i| ≤ (3 * S(M) + 2)^m`, where `S(M) = ∑ i, ∑ j, |M i j|`.
Also proves that non-trivial rational solvability of `x^T M x = 0` is computable.
-/

namespace PrimeQuadraticDecision

section Cassels

variable {m : ℕ}

def matB (M : Fin m → Fin m → ℤ) (x y : Fin m → ℤ) : ℤ :=
  ∑ i : Fin m, ∑ j : Fin m, M i j * x i * y j

def matQ (M : Fin m → Fin m → ℤ) (x : Fin m → ℤ) : ℤ :=
  matB M x x

def matS (M : Fin m → Fin m → ℤ) : ℤ :=
  ∑ i : Fin m, ∑ j : Fin m, |M i j|

def vecH (x : Fin m → ℤ) : ℤ :=
  Finset.univ.fold max 0 (fun i => |x i|)

def matR (M : Fin m → Fin m → ℤ) (x z : Fin m → ℤ) : Fin m → ℤ :=
  fun i => matQ M z * x i - 2 * matB M x z * z i

private lemma vecH_nonneg (x : Fin m → ℤ) : 0 ≤ vecH x := by
  unfold vecH
  induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.fold_cons]
    exact le_trans ih (le_max_right _ _)

private lemma abs_le_vecH (x : Fin m → ℤ) (i : Fin m) : |x i| ≤ vecH x := by
  unfold vecH
  have hmem : i ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ i
  generalize (Finset.univ : Finset (Fin m)) = s at hmem ⊢
  induction s using Finset.cons_induction with
  | empty => simp at hmem
  | cons a t ha ih =>
    rw [Finset.fold_cons]
    rcases Finset.mem_cons.mp hmem with rfl | ht
    · exact le_max_left _ _
    · exact le_trans (ih ht) (le_max_right _ _)

private lemma vecH_le {x : Fin m → ℤ} {B : ℤ} (hB : 0 ≤ B) (h : ∀ i, |x i| ≤ B) :
    vecH x ≤ B := by
  unfold vecH
  have : ∀ i ∈ (Finset.univ : Finset (Fin m)), |x i| ≤ B := fun i _ => h i
  generalize (Finset.univ : Finset (Fin m)) = s at this ⊢
  induction s using Finset.cons_induction with
  | empty => simpa
  | cons a t ha ih =>
    rw [Finset.fold_cons]
    exact max_le (this a (Finset.mem_cons_self a t))
      (ih (fun i hi => this i (Finset.mem_cons_of_mem hi)))

private lemma vecH_pos {x : Fin m → ℤ} (hx : x ≠ 0) : 0 < vecH x := by
  by_contra hle
  push Not at hle
  apply hx
  funext i
  have h1 : |x i| ≤ 0 := le_trans (abs_le_vecH x i) hle
  exact abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))

private lemma vecH_smul_eq (t : ℤ) (x : Fin m → ℤ) : vecH (fun i => t * x i) = |t| * vecH x := by
  apply le_antisymm
  · apply vecH_le (mul_nonneg (abs_nonneg t) (vecH_nonneg x))
    intro i; rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le_vecH x i) (abs_nonneg t)
  · have hstep : ∀ s : Finset (Fin m),
        |t| * s.fold max 0 (fun i => |x i|) ≤ vecH (fun j => t * x j) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp [vecH_nonneg]
      | cons a u ha ih =>
        rw [Finset.fold_cons, mul_max_of_nonneg _ _ (abs_nonneg t)]
        exact max_le (by rw [← abs_mul]; exact abs_le_vecH (fun j => t * x j) a) ih
    exact hstep Finset.univ

private lemma vecH_triangle (x y : Fin m → ℤ) :
    vecH x ≤ vecH (fun i => x i - y i) + vecH y := by
  apply vecH_le (add_nonneg (vecH_nonneg _) (vecH_nonneg _))
  intro i
  have h1 := abs_add_le (x i - y i) (y i)
  rw [sub_add_cancel] at h1
  have h2 := abs_le_vecH (fun j => x j - y j) i
  have h3 := abs_le_vecH y i
  omega

private lemma matS_nonneg (M : Fin m → Fin m → ℤ) : 0 ≤ matS M := by
  unfold matS
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma matB_symm {M : Fin m → Fin m → ℤ} (hM : ∀ i j, M i j = M j i)
    (x y : Fin m → ℤ) : matB M x y = matB M y x := by
  unfold matB
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hM j i]; ring

private lemma matB_add_left (M : Fin m → Fin m → ℤ) (x₁ x₂ y : Fin m → ℤ) :
    matB M (fun i => x₁ i + x₂ i) y = matB M x₁ y + matB M x₂ y := by
  unfold matB
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma matB_add_right (M : Fin m → Fin m → ℤ) (x y₁ y₂ : Fin m → ℤ) :
    matB M x (fun i => y₁ i + y₂ i) = matB M x y₁ + matB M x y₂ := by
  unfold matB
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma matB_smul_left (M : Fin m → Fin m → ℤ) (c : ℤ) (x y : Fin m → ℤ) :
    matB M (fun i => c * x i) y = c * matB M x y := by
  unfold matB
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma matB_smul_right (M : Fin m → Fin m → ℤ) (c : ℤ) (x y : Fin m → ℤ) :
    matB M x (fun i => c * y i) = c * matB M x y := by
  unfold matB
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma matB_sub_left (M : Fin m → Fin m → ℤ) (x₁ x₂ y : Fin m → ℤ) :
    matB M (fun i => x₁ i - x₂ i) y = matB M x₁ y - matB M x₂ y := by
  have h : (fun i => x₁ i - x₂ i) = (fun i => x₁ i + (-1) * x₂ i) := by funext i; ring
  rw [h, matB_add_left, matB_smul_left]; ring

private lemma matB_sub_right (M : Fin m → Fin m → ℤ) (x y₁ y₂ : Fin m → ℤ) :
    matB M x (fun i => y₁ i - y₂ i) = matB M x y₁ - matB M x y₂ := by
  have h : (fun i => y₁ i - y₂ i) = (fun i => y₁ i + (-1) * y₂ i) := by funext i; ring
  rw [h, matB_add_right, matB_smul_right]; ring

private lemma matB_zero_left (M : Fin m → Fin m → ℤ) (y : Fin m → ℤ) :
    matB M 0 y = 0 := by
  simp [matB]

private lemma abs_matB_le (M : Fin m → Fin m → ℤ) (x y : Fin m → ℤ) :
    |matB M x y| ≤ matS M * vecH x * vecH y := by
  unfold matB matS
  calc |∑ i : Fin m, ∑ j : Fin m, M i j * x i * y j|
      ≤ ∑ i : Fin m, |∑ j : Fin m, M i j * x i * y j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, |M i j * x i * y j| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, |M i j| * vecH x * vecH y := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul]
        have hx := abs_le_vecH x i
        have hy := abs_le_vecH y j
        have h1 : |M i j| * |x i| ≤ |M i j| * vecH x :=
          mul_le_mul_of_nonneg_left hx (abs_nonneg _)
        exact mul_le_mul h1 hy (abs_nonneg _) (mul_nonneg (abs_nonneg _) (vecH_nonneg _))
    _ = (∑ i : Fin m, ∑ j : Fin m, |M i j|) * vecH x * vecH y := by
        simp only [← Finset.sum_mul]

private lemma matR_spec {M : Fin m → Fin m → ℤ} (hM : ∀ i j, M i j = M j i)
    (x z : Fin m → ℤ) (hx : x ≠ 0) (hq : matQ M x = 0) (hz : matQ M z ≠ 0) :
    matR M x z ≠ 0 ∧ matQ M (matR M x z) = 0 ∧
      vecH (matR M x z) ≤ 3 * matS M * vecH z ^ 2 * vecH x := by
  refine ⟨?_, ?_, ?_⟩
  · intro hr
    have hBz : matB M (matR M x z) z = -(matQ M z * matB M x z) := by
      unfold matR matQ
      rw [matB_sub_left, matB_smul_left, matB_smul_left]
      ring
    rw [hr, matB_zero_left, eq_comm, neg_eq_zero] at hBz
    have hB0 : matB M x z = 0 := (mul_eq_zero.mp hBz).resolve_left hz
    apply hx
    funext i
    have hi := congrFun hr i
    simp [matR, hB0, hz] at hi
    exact hi
  · unfold matQ matR
    simp only [matB_sub_left, matB_sub_right, matB_smul_left, matB_smul_right]
    rw [matB_symm hM z x]
    unfold matQ at hq ⊢
    linear_combination matB M z z ^ 2 * hq
  · apply vecH_le (by have := matS_nonneg M; have := vecH_nonneg x; positivity)
    intro i
    unfold matR
    have h1 := abs_sub (matQ M z * x i) (2 * matB M x z * z i)
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)] at h1
    have hQ : |matQ M z| ≤ matS M * vecH z * vecH z := abs_matB_le M z z
    have hB : |matB M x z| ≤ matS M * vecH x * vecH z := abs_matB_le M x z
    have hxi := abs_le_vecH x i
    have hzi := abs_le_vecH z i
    have hS0 := matS_nonneg M
    have hHx0 := vecH_nonneg x
    have hHz0 := vecH_nonneg z
    have t1 : |matQ M z| * |x i| ≤ matS M * vecH z * vecH z * vecH x :=
      mul_le_mul hQ hxi (abs_nonneg _) (by positivity)
    have t2 : 2 * |matB M x z| * |z i| ≤ 2 * (matS M * vecH x * vecH z) * vecH z := by
      have : 2 * |matB M x z| ≤ 2 * (matS M * vecH x * vecH z) := by linarith
      exact mul_le_mul this hzi (abs_nonneg _) (by positivity)
    calc |matQ M z * x i - 2 * matB M x z * z i|
        ≤ |matQ M z| * |x i| + 2 * |matB M x z| * |z i| := h1
      _ ≤ matS M * vecH z * vecH z * vecH x + 2 * (matS M * vecH x * vecH z) * vecH z := by linarith
      _ = 3 * matS M * vecH z ^ 2 * vecH x := by ring

private lemma matR_error {M : Fin m → Fin m → ℤ} (hM : ∀ i j, M i j = M j i)
    (x z : Fin m → ℤ) (N k : ℤ) (hq : matQ M x = 0) :
    matR M x (fun i => N * z i - k * x i) = fun i => N ^ 2 * matR M x z i := by
  funext i
  unfold matR
  have hQ : matQ M (fun j => N * z j - k * x j) =
      N ^ 2 * matQ M z - 2 * N * k * matB M x z := by
    unfold matQ
    simp only [matB_sub_left, matB_sub_right, matB_smul_left, matB_smul_right]
    rw [matB_symm hM z x]
    unfold matQ at hq
    linear_combination k ^ 2 * hq
  have hB : matB M x (fun j => N * z j - k * x j) = N * matB M x z := by
    rw [matB_sub_right, matB_smul_right, matB_smul_right]
    change N * matB M x z - k * matQ M x = _
    rw [hq]; ring
  rw [hQ, hB]; ring

private lemma int_emod_eq_hmod (a b : ℤ) : Int.emod a b = HMod.hMod a b := rfl

private lemma simultaneous_approx (x : Fin m → ℤ) (n : ℕ) (hn : 0 < n) :
    ∃ (k : ℤ) (z : Fin m → ℤ),
      0 < |k| ∧ |k| ≤ (n : ℤ) ^ m ∧
      vecH (fun i => (n : ℤ) * (n : ℤ) ^ m * z i - k * x i) < (n : ℤ) ^ m := by
  let D : ℤ := (n : ℤ) ^ m
  have hD : 0 < D := by dsimp [D]; positivity
  have hp : 0 < (n : ℤ) := by exact_mod_cast hn
  let T := Fin (n ^ m + 1)
  let q := fun (t : T) (a : ℤ) => (t.val : ℤ) * a / D
  let c := fun (t : T) (a : ℤ) => (⟨(Int.emod (q t a) (n : ℤ)).toNat, by
    rw [int_emod_eq_hmod]
    have h1 := Int.emod_lt_of_pos (q t a) hp
    have h2 := Int.emod_nonneg (q t a) hp.ne'
    omega⟩ : Fin n)
  let f : T → (Fin m → Fin n) := fun t i => c t (x i)
  have hcard : Fintype.card (Fin m → Fin n) < Fintype.card T := by
    simp [T]
  obtain ⟨t₁, t₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let k : ℤ := (t₁.val : ℤ) - (t₂.val : ℤ)
  let z : Fin m → ℤ := fun i => q t₁ (x i) / (n : ℤ) - q t₂ (x i) / (n : ℤ)
  have hk_ne : t₁.val ≠ t₂.val := fun e => hne (Fin.ext e)
  have ht1 : t₁.val < n ^ m + 1 := t₁.isLt
  have ht2 : t₂.val < n ^ m + 1 := t₂.isLt
  refine ⟨k, z, abs_pos.mpr (by dsimp [k]; omega), abs_le.mpr ?_, ?_⟩
  · dsimp [k]
    have e : ((n : ℤ) ^ m) = ((n ^ m : ℕ) : ℤ) := by simp
    omega
  · have hbound : ∀ i : Fin m, |(n : ℤ) * D * z i - k * x i| ≤ D - 1 := by
      intro i
      have hci : c t₁ (x i) = c t₂ (x i) := congrFun heq i
      have hval : (Int.emod (q t₁ (x i)) (n : ℤ)).toNat =
          (Int.emod (q t₂ (x i)) (n : ℤ)).toNat := congrArg Fin.val hci
      have hmod : HMod.hMod (q t₁ (x i)) (n : ℤ) = HMod.hMod (q t₂ (x i)) (n : ℤ) := by
        rw [int_emod_eq_hmod, int_emod_eq_hmod] at hval
        have h1 := Int.emod_nonneg (q t₁ (x i)) hp.ne'
        have h2 := Int.emod_nonneg (q t₂ (x i)) hp.ne'
        omega
      have he2 : (n : ℤ) * z i = q t₁ (x i) - q t₂ (x i) := by
        dsimp [z]
        rw [mul_sub]
        have h1 := Int.emod_add_mul_ediv (q t₁ (x i)) (n : ℤ)
        have h2 := Int.emod_add_mul_ediv (q t₂ (x i)) (n : ℤ)
        omega
      have he3 : (n : ℤ) * D * z i - k * x i =
          HMod.hMod ((t₂.val : ℤ) * x i) D - HMod.hMod ((t₁.val : ℤ) * x i) D := by
        rw [mul_comm (n : ℤ) D, mul_assoc, he2]
        dsimp [q, k]
        have h1 := Int.emod_add_mul_ediv ((t₁.val : ℤ) * x i) D
        have h2 := Int.emod_add_mul_ediv ((t₂.val : ℤ) * x i) D
        linear_combination h1 - h2
      rw [he3]
      have hi1 := Int.emod_nonneg ((t₁.val : ℤ) * x i) hD.ne'
      have hj1 := Int.emod_nonneg ((t₂.val : ℤ) * x i) hD.ne'
      have hi2 := Int.emod_lt_of_pos ((t₁.val : ℤ) * x i) hD
      have hj2 := Int.emod_lt_of_pos ((t₂.val : ℤ) * x i) hD
      exact abs_le.mpr ⟨by omega, by omega⟩
    have hle : vecH (fun i => (n : ℤ) * (n : ℤ) ^ m * z i - k * x i) ≤ D - 1 :=
      vecH_le (by omega : 0 ≤ D - 1) hbound
    exact lt_of_le_of_lt hle (by omega)

theorem small_zero_general {M : Fin m → Fin m → ℤ} (hM : ∀ i j, M i j = M j i)
    (h : ∃ x : Fin m → ℤ, x ≠ 0 ∧ matQ M x = 0) :
    ∃ x : Fin m → ℤ, x ≠ 0 ∧ matQ M x = 0 ∧ vecH x ≤ (3 * matS M + 2) ^ m := by
  classical
  let Good (k : ℕ) := ∃ x : Fin m → ℤ, x ≠ 0 ∧ matQ M x = 0 ∧ vecH x = (k : ℤ)
  have hex : ∃ k, Good k := by
    obtain ⟨x, hx, hq⟩ := h
    exact ⟨(vecH x).toNat, x, hx, hq, (Int.toNat_of_nonneg (vecH_nonneg x)).symm⟩
  obtain ⟨x, hx, hq, hh⟩ := Nat.find_spec hex
  have hmin (y : Fin m → ℤ) (hy : y ≠ 0) (hqy : matQ M y = 0) : vecH x ≤ vecH y := by
    have hy' : Good (vecH y).toNat := ⟨y, hy, hqy, (Int.toNat_of_nonneg (vecH_nonneg y)).symm⟩
    have hm := Nat.find_min' hex hy'
    have hm' : (Nat.find hex : ℤ) ≤ ((vecH y).toNat : ℤ) := by exact_mod_cast hm
    simpa only [← hh, Int.toNat_of_nonneg (vecH_nonneg y)] using hm'
  refine ⟨x, hx, hq, ?_⟩
  by_contra hlarge
  push Not at hlarge
  let n : ℕ := (3 * matS M + 2).toNat
  have hS := matS_nonneg M
  have hn' : (n : ℤ) = 3 * matS M + 2 := by dsimp [n]; rw [Int.toNat_of_nonneg (by omega)]
  have hn : 0 < n := by omega
  let D : ℤ := (n : ℤ) ^ m
  let N : ℤ := (n : ℤ) * D
  have hpD : 0 < D := by dsimp [D]; positivity
  have hpN : 0 < N := by dsimp [N]; positivity
  obtain ⟨k, z, hk, hkb, he⟩ := simultaneous_approx x n hn
  let e : Fin m → ℤ := fun i => N * z i - k * x i
  have herr : vecH e < D := he
  have hbig : D < vecH x := by dsimp [D]; rwa [hn']
  have hxH := vecH_pos hx
  have hz : z ≠ 0 := by
    intro hz0
    have heq : e = fun i => (-k) * x i := by
      funext i; dsimp [e]; rw [hz0]; simp
    rw [heq, vecH_smul_eq, abs_neg] at herr
    have hk1 : 1 ≤ |k| := by omega
    have hle := mul_le_mul_of_nonneg_right hk1 hxH.le
    simp only [one_mul] at hle
    exact not_lt_of_ge hle (herr.trans hbig)
  by_cases hzq : matQ M z = 0
  · have hminz := hmin z hz hzq
    have htri := vecH_triangle (fun i => N * z i) (fun i => k * x i)
    change vecH (fun i => N * z i) ≤ vecH e + vecH (fun i => k * x i) at htri
    rw [vecH_smul_eq, vecH_smul_eq, abs_of_pos hpN] at htri
    have hNz := mul_le_mul_of_nonneg_left hminz hpN.le
    have hkb' : |k| * vecH x ≤ D * vecH x := mul_le_mul_of_nonneg_right hkb hxH.le
    have hx1 : 1 ≤ vecH x := by omega
    have hn2 : 2 ≤ (n : ℤ) := by omega
    have hDle : D ≤ D * vecH x := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hx1 hpD.le
    have hN2 : 2 * (D * vecH x) ≤ N * vecH x := calc
      2 * (D * vecH x) ≤ (n : ℤ) * (D * vecH x) :=
        mul_le_mul_of_nonneg_right hn2 (mul_nonneg hpD.le hxH.le)
      _ = N * vecH x := by dsimp [N]; ring
    omega
  · obtain ⟨hr, hqr, _⟩ := matR_spec hM x z hx hq hzq
    have hminr := hmin (matR M x z) hr hqr
    have hmineq := mul_le_mul_of_nonneg_left hminr (sq_nonneg N)
    have hNb : N ^ 2 ≠ 0 := pow_ne_zero 2 hpN.ne'
    have hRerr : matR M x e = fun i => N ^ 2 * matR M x z i := matR_error hM x z N k hq
    have hnz : matQ M e ≠ 0 := by
      intro hqe
      by_cases hzero : e = 0
      · have hR0 : matR M x e = 0 := by funext i; simp [matR, hzero, matQ, matB]
        rw [hR0] at hRerr
        apply hr
        have hh0 : vecH (fun i => N ^ 2 * matR M x z i) = 0 := by
          rw [← hRerr]; exact le_antisymm (vecH_le le_rfl (fun _ => by simp)) (vecH_nonneg _)
        rw [vecH_smul_eq, abs_of_nonneg (sq_nonneg N)] at hh0
        have below := (mul_eq_zero.mp hh0).resolve_left hNb
        exact False.elim ((vecH_pos hr).ne' below)
      · exact not_lt_of_ge (hmin e hzero hqe) (herr.trans hbig)
    obtain ⟨_, _, hbd⟩ := matR_spec hM x e hx hq hnz
    rw [hRerr, vecH_smul_eq, abs_of_nonneg (sq_nonneg N)] at hbd
    have he2 : vecH e ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (vecH_nonneg e) herr.le 2
    have hbD : 3 * matS M * vecH e ^ 2 * vecH x ≤ 3 * matS M * D ^ 2 * vecH x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he2 (by positivity)) hxH.le
    have hnI : (1 : ℤ) ≤ n := by omega
    have hns : 3 * matS M < (n : ℤ) ^ 2 := by
      have h0 : (n : ℤ) ≤ (n : ℤ) ^ 2 := by nlinarith
      omega
    have hsD := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hns (pow_pos hpD 2)) hxH
    have heN : (n : ℤ) ^ 2 * D ^ 2 * vecH x = N ^ 2 * vecH x := by dsimp [N]; ring
    rw [heN] at hsD
    omega

theorem rat_hom_zero_iff_small {M : Fin m → Fin m → ℤ} (hM : ∀ i j, M i j = M j i) :
    (∃ x : Fin m → ℚ, x ≠ 0 ∧ ∑ i, ∑ j, (M i j : ℚ) * x i * x j = 0) ↔
    (∃ x : Fin m → ℤ, x ≠ 0 ∧ matQ M x = 0 ∧ vecH x ≤ (3 * matS M + 2) ^ m) := by
  constructor
  · rintro ⟨x, hx, hq⟩
    let d : ℕ := ∏ i : Fin m, (x i).den
    have hd_pos : 0 < d := Finset.prod_pos fun i _ => (x i).pos
    have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
    let q : Fin m → ℕ := fun i => d / (x i).den
    let y : Fin m → ℤ := fun i => (x i).num * (q i : ℤ)
    have hy_cast : ∀ i, (y i : ℚ) = (d : ℚ) * x i := by
      intro i
      dsimp [y]
      have hdvd : (x i).den ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      have hmul : (x i).den * q i = d := Nat.mul_div_cancel' hdvd
      have hden0 : ((x i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x i).den_nz
      have hmulQ : ((x i).den : ℚ) * (q i : ℚ) = (d : ℚ) := by exact_mod_cast hmul
      rw [Int.cast_mul, Int.cast_natCast]
      conv_rhs => rw [← Rat.num_div_den (x i)]
      field_simp [hden0]
      linear_combination (x i).num * hmulQ
    have hy_ne : y ≠ 0 := by
      intro hy0
      apply hx
      funext i
      have h1 : (d : ℚ) * x i = 0 := by rw [← hy_cast i, hy0]; simp
      exact (mul_eq_zero.mp h1).resolve_left hd0
    have hy_q : matQ M y = 0 := by
      apply Int.cast_injective (α := ℚ)
      unfold matQ matB
      push_cast
      have hsum : ∑ i : Fin m, ∑ j : Fin m, (M i j : ℚ) * (y i : ℚ) * (y j : ℚ) =
          (d : ℚ) ^ 2 * ∑ i : Fin m, ∑ j : Fin m, (M i j : ℚ) * x i * x j := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hy_cast i, hy_cast j]; ring
      rw [hsum, hq, mul_zero]
    exact small_zero_general hM ⟨y, hy_ne, hy_q⟩
  · rintro ⟨x, hx, hq, _⟩
    refine ⟨fun i => (x i : ℚ), ?_, ?_⟩
    · intro h0; apply hx; funext i; exact Int.cast_injective (α := ℚ) (congrFun h0 i)
    · have : (matQ M x : ℚ) = 0 := by exact_mod_cast hq
      simpa [matQ, matB] using this

end Cassels

end PrimeQuadraticDecision
