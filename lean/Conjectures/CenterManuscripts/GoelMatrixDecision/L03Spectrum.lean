import Conjectures.CenterManuscripts.GoelMatrixDecision.L02Collect

/-
SPDX-License-Identifier: Apache-2.0
Orbit intersection using the effective subspace theorem in lsernau/abc-lean
at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Copyright 2026 Anthropic, PBC
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Proof of the subspace theorem by Alpöge et al. with Claude, rewritten by
Luke Sernau with Claude. See the root file for the full Apache 2.0 license,
attribution and notices.
-/

open NumberField Finset
namespace OrbitMeet

open Size Recurrence Polynomial

abbrev Vec (d : ℕ) := Fin d → ℤ
abbrev Path (d : ℕ) := ℕ → Vec d

structure Scalar (τ : GrowthScale) (t : ℕ) where
  s : ℕ
  β : Fin s → ℂ
  Q : Fin s → ℂ[X]
  small : IsSmallPowerSum τ t β Q

structure Spectrum (τ : GrowthScale) (t d : ℕ) (X : Path d) where
  width : d ≤ τ.dim t
  row : Fin d → Scalar τ t
  values : ∀ n i, (X n i : ℂ) = expPolySum (row i).β (row i).Q n
  nd : ∀ i j a b, IsOfFinOrder ((row i).β a / (row j).β b) → (row i).β a = (row j).β b
  finite : ∀ i a, IsOfFinOrder ((row i).β a) → (row i).β a = 1
  forward : ∀ i l, l < τ.dim t → ∃ w : Fin d → ℂ,
    (∀ j, w j ∈ smallPolyRoots (τ (t+30)) ∅) ∧
    ∀ n, (X (n+l) i : ℂ) = ∑ j, w j * (X n j : ℂ)

variable {τ : GrowthScale} {d t : ℕ} {X : Path d}

def combineAt (τ : GrowthScale) (t : ℕ) := t+61 + τ.dim t * τ.dim t
def matchedAt (τ : GrowthScale) (t : ℕ) := combineAt τ t + 11

namespace Spectrum

abbrev Ix (S : Spectrum τ t d X) := Σ i, Fin (S.row i).s

def base (S : Spectrum τ t d X) (a : S.Ix) := (S.row a.1).β a.2

def Active (S : Spectrum τ t d X) (z : ℂ) := ∃ a, S.base a = z

def HasGrowth (S : Spectrum τ t d X) := ∃ z, S.Active z ∧ ¬ IsOfFinOrder z

theorem base_ne (S : Spectrum τ t d X) (a : S.Ix) : S.base a ≠ 0 :=
  (S.row a.1).small.root_ne_zero _

theorem base_size (S : Spectrum τ t d X) (a : S.Ix) : S.base a ∈ smallPolyRoots (τ t) ∅ :=
  (S.row a.1).small.root_mem _

theorem base_unique (S : Spectrum τ t d X) (a b : S.Ix)
    (rel : IsOfFinOrder (S.base a / S.base b)) : S.base a = S.base b :=
  S.nd _ _ _ _ rel

theorem card_le (S : Spectrum τ t d X) : Fintype.card S.Ix ≤ τ.dim (combineAt τ t) := by
  rw [Fintype.card_sigma]
  have h := sum_le_card_nsmul (univ : Finset (Fin d)) (fun i ↦ Fintype.card (Fin (S.row i).s))
    (τ.dim t) fun i _ ↦ by rw [Fintype.card_fin]; exact (S.row i).small.card_le
  refine h.trans ?_
  rw [card_univ, Fintype.card_fin, smul_eq_mul]
  exact (Nat.mul_le_mul_right _ S.width).trans (GrowthScale.le_dim_of_le_add_two
    (by unfold combineAt; omega))

theorem read (S : Spectrum τ t d X) (a : S.Ix) :
    ∃ v : Fin d → ℂ, (∀ i, v i ∈ smallPolyRoots (τ (t+51)) ∅) ∧
      ∀ n, S.base a ^ n = ∑ i, v i * (X n i : ℂ) := by
  obtain ⟨w, size, eq⟩ := read_exp (S.row a.1).small a.2
  have order : countTerms (S.row a.1).Q ≤ τ.dim t := (S.row a.1).small.order_le
  choose u hu step using fun l : Fin (countTerms (S.row a.1).Q) ↦
    S.forward a.1 l.val (l.isLt.trans_le order)
  refine ⟨fun i ↦ ∑ l, w l * u l i, ?_, ?_⟩
  · intro i
    refine sum_mem_smallPolyRoots (s := t+40) ?_ fun l _ ↦ mul_mem_smallPolyRoots (size l) (hu l i)
    rw [card_univ, Fintype.card_fin]
    exact GrowthScale.le_dim_of_level_le order le_self_add
  · intro n
    refine (eq n).trans ?_
    simp_rw [← S.values, step, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm

theorem expand (S : Spectrum τ t d X) {v : Fin d → ℂ}
    (size : ∀ i, v i ∈ smallPolyRoots (τ (t+51)) ∅) :
    ∃ F : Expansion τ (matchedAt τ t), (∀ n, F.seq n = ∑ i, v i * (X n i : ℂ)) ∧
      ∀ j, S.Active (F.β j) := by
  let R (x : S.Ix) := C (v x.1) * (S.row x.1).Q x.2
  have ht : t+61 ≤ combineAt τ t := le_self_add
  have h0 : t ≤ combineAt τ t := by omega
  have deg (x) : (R x).natDegree ≤ τ.dim (combineAt τ t) := by
    exact (natDegree_C_mul_le ..).trans (GrowthScale.le_dim_of_level_le
      ((S.row x.1).small.natDegree_lt x.2).le h0)
  have cf (x i) : (R x).coeff i ∈ smallPolyRoots (τ (combineAt τ t)) ∅ := by
    rw [show R x = _ from rfl, coeff_C_mul]
    exact mem_smallPolyRoots_of_le (mul_mem_smallPolyRoots (size x.1)
      (mem_smallPolyRoots_of_le ((S.row x.1).small.coeff_mem x.2 i) le_self_add)) ht
  obtain ⟨F, eq, covers⟩ := collect S.card_le S.base_ne S.base_unique
    (fun x ↦ mem_smallPolyRoots_of_le (S.base_size x) h0) deg cf
  refine ⟨F, ?_, fun j ↦ (covers j).imp fun _ h ↦ h.symm⟩
  intro n
  refine (eq n).trans ?_
  rw [Fintype.sum_sigma]
  simp only [R, base, eval_mul, eval_C, S.values, expPolySum, Finset.mul_sum, mul_assoc]

end Spectrum
end OrbitMeet
