import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.Common.DPart5

/-!
# Frozen Statement Definitions and Exact Equivalence

Reproduces the exact frozen definitions (`M`, `L`, `μ`, and the signed long-divisor sum)
from `refs/frozen-statement.txt` (`L-goldbach-gou-function-field-signed-long-divisor`,
SHA-256 `281b3ab0bc21231e87e316e4209e86a5485739af3452600592fcace95ad50a91`) and proves
exact pointwise identity with `GFG.M`, `GFG.L`, `GFG.mu`, `GFG.piece`, and
`GFGStep.selectedTail`.
-/

noncomputable section
open scoped Classical BigOperators
open Polynomial Finset GFG GFGStep

namespace LongDivisor

/-- The frozen set of monic degree-`n` polynomials over `F`. -/
def frozenM (F : Type) [Field F] [Fintype F] (n : ℕ) : Finset F[X] :=
  (Finset.univ : Finset (Fin n → F)).image (fun a =>
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.monomial i.1 (a i))

/-- The frozen polynomial von Mangoldt function `Λ`. -/
def frozenL {F : Type} [Field F] (f : F[X]) : ℝ :=
  if h : ∃ (p : F[X]) (k : ℕ), p.Monic ∧ Irreducible p ∧ 0 < k ∧ f = p ^ k then
    ((Classical.choose h).natDegree : ℝ) else 0

/-- The frozen polynomial Möbius function `μ`. -/
def frozenMu {F : Type} [Field F] (f : F[X]) : ℝ :=
  if Squarefree f then (-1 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card else 0

/-- The frozen long-divisor cutoff `K = ⌊5n/6⌋` with `n = d - 1`. -/
def frozenK (n : ℕ) : ℕ := 5 * n / 6

/-- The exact frozen signed long-divisor sum before taking absolute value. -/
def frozenSum (F : Type) [Field F] [Fintype F] (d : ℕ) (N : F[X]) : ℝ :=
  let n := d - 1
  let K := 5 * n / 6
  ∑ j ∈ Finset.Icc (K + 1) d, (j : ℝ) *
    (∑ c ∈ (frozenM F j).filter (fun c => IsCoprime c N), frozenMu c *
      (∑ f ∈ (frozenM F n).filter (fun f => IsCoprime f N ∧ c ∣ N - f), frozenL f))

/-- Parameterized uniform signed long-divisor statement for odd `q ≥ Q₀`. -/
def SignedLongDivisorAbove (Q₀ : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [Fintype F],
    let q := Fintype.card F
    Odd q → Q₀ ≤ q →
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 3 ≤ d → ∀ N ∈ frozenM F d,
      |frozenSum F d N| ≤ C * (q : ℝ) ^ ((23 : ℝ) * d / 24)

theorem frozenM_eq (F : Type) [Field F] [Fintype F] (n : ℕ) :
    frozenM F n = GFG.M F n := by
  ext f
  simp only [frozenM, GFG.M, GFG.monicOf, GFG.polyOf, Finset.mem_image, Finset.mem_univ, true_and]

theorem frozenL_eq {F : Type} [Field F] (f : F[X]) :
    frozenL f = GFG.L f := rfl

theorem frozenMu_eq {F : Type} [Field F] (f : F[X]) :
    frozenMu f = GFG.mu f := rfl

theorem frozenSum_eq_neg_selectedTail (F : Type) [Field F] [Fintype F]
    {d : ℕ} (hd : 1 ≤ d) (N : F[X]) :
    frozenSum F d N = -GFGStep.selectedTail (d - 1) N (frozenK (d - 1)) := by
  have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel hd
  unfold frozenSum GFGStep.selectedTail frozenK
  rw [hd1, neg_neg]
  rfl

theorem abs_frozenSum_eq_selectedTail (F : Type) [Field F] [Fintype F]
    {d : ℕ} (hd : 1 ≤ d) (N : F[X]) :
    |frozenSum F d N| = |GFGStep.selectedTail (d - 1) N (frozenK (d - 1))| := by
  rw [frozenSum_eq_neg_selectedTail F hd N, abs_neg]

theorem target_eq_frozen_rpow (F : Type) [Field F] [Fintype F] {d : ℕ} (hd : 1 ≤ d) :
    GFG.target (GFG.q F) (d - 1) = (Fintype.card F : ℝ) ^ ((23 : ℝ) * d / 24) := by
  unfold GFG.target GFG.q
  congr 1
  have hcast : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hd
  rw [hcast]

theorem frozenL_nonneg {F : Type} [Field F] (f : F[X]) : 0 ≤ frozenL f := by
  unfold frozenL
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

theorem frozenL_le_natDegree {F : Type} [Field F] (f : F[X]) :
    frozenL f ≤ (f.natDegree : ℝ) := by
  unfold frozenL
  split_ifs with h
  · obtain ⟨k, hp, hI, hk, hfeq⟩ := Classical.choose_spec h
    set p := Classical.choose h
    have hdeg : p.natDegree ≤ f.natDegree := by
      rw [hfeq, Polynomial.natDegree_pow]
      exact Nat.le_mul_of_pos_left p.natDegree hk
    exact_mod_cast hdeg
  · exact Nat.cast_nonneg _

theorem abs_frozenSum_trivial (F : Type) [Field F] [Fintype F] {d : ℕ} (hd : 1 ≤ d) (N : F[X]) :
    |frozenSum F d N| ≤ ((d : ℝ) + 1) ^ 3 * (Fintype.card F : ℝ) ^ (2 * d) := by
  have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hq0 : (0 : ℝ) ≤ (Fintype.card F : ℝ) := by positivity
  unfold frozenSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ j ∈ Finset.Icc (5 * (d - 1) / 6 + 1) d,
      |(j : ℝ) * ∑ c ∈ (frozenM F j).filter (fun c => IsCoprime c N), frozenMu c *
        ∑ f ∈ (frozenM F (d - 1)).filter (fun f => IsCoprime f N ∧ c ∣ N - f), frozenL f| ≤
      ((d : ℝ) + 1) ^ 2 * (Fintype.card F : ℝ) ^ (2 * d) := by
    intro j hj
    have hjd : j ≤ d := (Finset.mem_Icc.mp hj).2
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
    have hinner : |∑ c ∈ (frozenM F j).filter (fun c => IsCoprime c N), frozenMu c *
        ∑ f ∈ (frozenM F (d - 1)).filter (fun f => IsCoprime f N ∧ c ∣ N - f), frozenL f| ≤
        (Fintype.card F : ℝ) ^ j * ((Fintype.card F : ℝ) ^ (d - 1) * (d : ℝ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hc : ∀ c ∈ (frozenM F j).filter (fun c => IsCoprime c N),
          |frozenMu c * ∑ f ∈ (frozenM F (d - 1)).filter (fun f => IsCoprime f N ∧ c ∣ N - f),
            frozenL f| ≤ (Fintype.card F : ℝ) ^ (d - 1) * (d : ℝ) := by
        intro c _
        rw [abs_mul, frozenMu_eq]
        refine (mul_le_of_le_one_left (abs_nonneg _) (GFG.mu_abs c)).trans ?_
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hf : ∀ f ∈ (frozenM F (d - 1)).filter (fun f => IsCoprime f N ∧ c ∣ N - f),
            |frozenL f| ≤ (d : ℝ) := by
          intro f hf
          rw [abs_of_nonneg (frozenL_nonneg f)]
          have hmem : f ∈ GFG.M F (d - 1) := by
            rw [← frozenM_eq]; exact (Finset.mem_filter.mp hf).1
          have hdeg : f.natDegree = d - 1 := (GFG.mem_M.mp hmem).natDegree_eq
          refine (frozenL_le_natDegree f).trans ?_
          rw [hdeg]
          exact_mod_cast Nat.sub_le d 1
        refine (Finset.sum_le_card_nsmul _ _ (d : ℝ) hf).trans ?_
        rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg d)
        have hcard : ((frozenM F (d - 1)).filter (fun f => IsCoprime f N ∧ c ∣ N - f)).card ≤
            Fintype.card F ^ (d - 1) := by
          calc
            _ ≤ (frozenM F (d - 1)).card := Finset.card_filter_le _ _
            _ = (GFG.M F (d - 1)).card := by rw [frozenM_eq]
            _ = Fintype.card F ^ (d - 1) := GFG.card_M F (d - 1)
        exact_mod_cast hcard
      refine (Finset.sum_le_card_nsmul _ _ _ hc).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hcard : ((frozenM F j).filter (fun c => IsCoprime c N)).card ≤ Fintype.card F ^ j := by
        calc
          _ ≤ (frozenM F j).card := Finset.card_filter_le _ _
          _ = (GFG.M F j).card := by rw [frozenM_eq]
          _ = Fintype.card F ^ j := GFG.card_M F j
      exact_mod_cast hcard
    have hj_le : (j : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast (hjd.trans (Nat.le_succ d))
    have hd_le : (d : ℝ) ≤ (d : ℝ) + 1 := by linarith
    have hpow : (Fintype.card F : ℝ) ^ j * (Fintype.card F : ℝ) ^ (d - 1) ≤
        (Fintype.card F : ℝ) ^ (2 * d) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hq1 (by omega)
    calc
      (j : ℝ) * |∑ c ∈ (frozenM F j).filter (fun c => IsCoprime c N), frozenMu c *
          ∑ f ∈ (frozenM F (d - 1)).filter (fun f => IsCoprime f N ∧ c ∣ N - f), frozenL f|
        ≤ (j : ℝ) * ((Fintype.card F : ℝ) ^ j * ((Fintype.card F : ℝ) ^ (d - 1) * (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg j)
      _ = ((j : ℝ) * (d : ℝ)) * ((Fintype.card F : ℝ) ^ j * (Fintype.card F : ℝ) ^ (d - 1)) := by
          ring
      _ ≤ (((d : ℝ) + 1) * ((d : ℝ) + 1)) * (Fintype.card F : ℝ) ^ (2 * d) := by
          refine mul_le_mul ?_ hpow (by positivity) (by positivity)
          exact mul_le_mul hj_le hd_le (Nat.cast_nonneg d) (by positivity)
      _ = ((d : ℝ) + 1) ^ 2 * (Fintype.card F : ℝ) ^ (2 * d) := by ring
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [nsmul_eq_mul, Nat.card_Icc]
  have hcard : ((d + 1 - (5 * (d - 1) / 6 + 1) : ℕ) : ℝ) ≤ (d : ℝ) + 1 := by
    exact_mod_cast (show d + 1 - (5 * (d - 1) / 6 + 1) ≤ d + 1 by omega)
  calc
    ((d + 1 - (5 * (d - 1) / 6 + 1) : ℕ) : ℝ) *
        (((d : ℝ) + 1) ^ 2 * (Fintype.card F : ℝ) ^ (2 * d))
      ≤ ((d : ℝ) + 1) * (((d : ℝ) + 1) ^ 2 * (Fintype.card F : ℝ) ^ (2 * d)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ((d : ℝ) + 1) ^ 3 * (Fintype.card F : ℝ) ^ (2 * d) := by ring

/-- Uniform bound over any finite initial segment `3 ≤ d ≤ d₀`, with constant depending only on `F` and `d₀`. -/
theorem small_d_uniform_bound (F : Type) [Field F] [Fintype F] (d₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 3 ≤ d → d ≤ d₀ → ∀ N ∈ frozenM F d,
      |frozenSum F d N| ≤ C * (Fintype.card F : ℝ) ^ ((23 : ℝ) * d / 24) := by
  let C : ℝ := ((d₀ : ℝ) + 1) ^ 3 * (Fintype.card F : ℝ) ^ (2 * d₀) + 1
  have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  refine ⟨C, by positivity, fun d hd hle N _ => ?_⟩
  have htriv := abs_frozenSum_trivial F (by omega : 1 ≤ d) N
  have h1 : ((d : ℝ) + 1) ^ 3 ≤ ((d₀ : ℝ) + 1) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hle 1) 3
  have h2 : (Fintype.card F : ℝ) ^ (2 * d) ≤ (Fintype.card F : ℝ) ^ (2 * d₀) :=
    pow_le_pow_right₀ hq1 (by omega)
  have h3 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ ((23 : ℝ) * d / 24) :=
    Real.one_le_rpow hq1 (by positivity)
  have hleC : ((d : ℝ) + 1) ^ 3 * (Fintype.card F : ℝ) ^ (2 * d) ≤ C := by
    have hm := mul_le_mul h1 h2 (by positivity) (by positivity)
    unfold C
    linarith
  calc
    |frozenSum F d N| ≤ ((d : ℝ) + 1) ^ 3 * (Fintype.card F : ℝ) ^ (2 * d) := htriv
    _ ≤ C := hleC
    _ = C * 1 := (mul_one C).symm
    _ ≤ C * (Fintype.card F : ℝ) ^ ((23 : ℝ) * d / 24) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)

end LongDivisor
