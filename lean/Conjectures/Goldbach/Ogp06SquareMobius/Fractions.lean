import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Fractions.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! Quantitative lower bound for the total length of disjoint arcs at level N. -/
noncomputable section
open Finset MeasureTheory
namespace OGP.Arcs

theorem double_count (X : ℕ) :
    (∑ d ∈ Ioc 0 X, (X / d) * d.totient) = ∑ n ∈ range X, (n + 1) := by
  calc
    _ = ∑ d ∈ Ioc 0 X, ∑ n ∈ range X, if d ∣ n+1 then d.totient else 0 := by
      refine sum_congr rfl fun d _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, Nat.card_multiples]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun n hn => ?_
      rw [← sum_filter]
      have eq : (Ioc 0 X).filter (fun d => d ∣ n+1) = (n+1).divisors := by
        ext d
        simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
        exact ⟨fun h => ⟨h.2, Nat.succ_ne_zero _⟩, fun h =>
          ⟨⟨Nat.pos_of_dvd_of_pos h.1 (Nat.succ_pos n),
            (Nat.le_of_dvd (Nat.succ_pos n) h.1).trans (mem_range.mp hn)⟩, h.1⟩⟩
      rw [eq, Nat.sum_totient]

theorem dyadic (J : ℕ) : J^2 ≤ ∑ t ∈ Ioc J (4*J), t.totient := by
  let F := fun d : ℕ => (4 * J / d) * d.totient
  have hsmall : ∑ d ∈ Ioc 0 J, F d ≤ J * (4*J) := by
    calc
      _ ≤ ∑ _ ∈ Ioc 0 J, 4*J := sum_le_sum fun d _ =>
        (Nat.mul_le_mul_left _ (Nat.totient_le d)).trans (Nat.div_mul_le_self _ _)
      _ = _ := by simp
  have hlarge : ∑ d ∈ Ioc J (4*J), F d ≤ 4 * ∑ d ∈ Ioc J (4*J), d.totient := by
    rw [mul_sum]
    refine sum_le_sum fun d hd => Nat.mul_le_mul_right _ ?_
    have h := (mem_Ioc.mp hd).1
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr (by omega))
  have hi : (∑ d ∈ Ioc 0 (4*J), F d) * 2 = 4*J * (4*J+1) := by
    unfold F
    rw [double_count, sum_add_distrib, add_mul, sum_range_id_mul_two, sum_const, card_range,
      smul_eq_mul, mul_one]
    rcases J.eq_zero_or_pos with rfl|hj
    · simp
    rw [Nat.mul_sub_left_distrib, mul_one]
    have ht : 4*J ≤ 4*J * (4*J) := Nat.le_mul_of_pos_right _ (by omega)
    nlinarith [Nat.sub_add_cancel ht]
  rw [← sum_Ioc_consecutive F (Nat.zero_le J) (by omega : J ≤ 4*J)] at hi
  nlinarith only [hsmall,hlarge,hi,Nat.zero_le J]

abbrev Index := Σ _ : ℕ, ℕ

def den (N : ℕ) (r : Index) := N * r.1

def pool (N J : ℕ) : Finset Index :=
  (Ioc J (4*J)).sigma fun t => (range (N*t)).filter (Nat.Coprime (N*t))

lemma card {N : ℕ} (hN : 0 < N) (J : ℕ) : J^2 ≤ (pool N J).card := by
  rw [pool, card_sigma]
  refine (dyadic J).trans (sum_le_sum fun d hd => ?_)
  have hp : 0 < d := lt_of_le_of_lt (Nat.zero_le J) (mem_Ioc.mp hd).1
  exact Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.mul_pos hN hp))
    (Nat.totient_dvd_of_dvd (dvd_mul_left _ _))

lemma mem {N J : ℕ} {r : Index} (h : r ∈ pool N J) :
    J < r.1 ∧ r.1 ≤ 4*J ∧ r.2 < den N r ∧ (den N r).Coprime r.2 := by
  simpa only [pool, den, mem_sigma, mem_Ioc, mem_filter, mem_range, and_assoc] using h

lemma den_pos {N J : ℕ} {r : Index} (h : r ∈ pool N J) : 0 < den N r :=
  lt_of_le_of_lt (Nat.zero_le _) (mem h).2.2.1

lemma den_le {N J : ℕ} {r : Index} (h : r ∈ pool N J) : den N r ≤ N * (4*J) :=
  Nat.mul_le_mul_left _ (mem h).2.1

lemma same {N J : ℕ} (hN : 0 < N) {r s : Index} (hr : r ∈ pool N J) (hs : s ∈ pool N J)
    (he : r.2 * den N s = s.2 * den N r) : r = s := by
  have h1 : den N r ∣ den N s := (mem hr).2.2.2.dvd_of_dvd_mul_left (he ▸ dvd_mul_left _ _)
  have h2 : den N s ∣ den N r := (mem hs).2.2.2.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_left _ _)
  have hd := Nat.dvd_antisymm h1 h2
  rw [hd] at he
  have ht : r.1 = s.1 := Nat.eq_of_mul_eq_mul_left hN hd
  have hu : r.2 = s.2 := Nat.eq_of_mul_eq_mul_right (den_pos hs) he
  exact Sigma.ext ht (heq_of_eq hu)

def left (N : ℕ) (r : Index) : ℝ := (r.2 : ℝ) / den N r

def arc (N : ℕ) (y : ℝ) (r : Index) : Set ℝ :=
  Set.Ioc (left N r) (left N r + y)

def union (N J : ℕ) (y : ℝ) : Set ℝ := ⋃ r ∈ pool N J, arc N y r

lemma measurable (N J : ℕ) (y : ℝ) : MeasurableSet (union N J y) :=
  (pool N J).measurableSet_biUnion fun _ _ => measurableSet_Ioc

lemma disjoint {N J : ℕ} (hN : 0 < N) {y : ℝ} (hy : 0 < y)
    (h : (N:ℝ)*(4*J)*((N:ℝ)*(4*J))*y ≤ 1) :
    Set.PairwiseDisjoint (↑(pool N J) : Set Index) (arc N y) := by
  intro r hr s hs hne
  have r0 : 0 < (den N r:ℝ) := Nat.cast_pos.mpr (den_pos hr)
  have s0 : 0 < (den N s:ℝ) := Nat.cast_pos.mpr (den_pos hs)
  have hrs : (den N r:ℝ) * den N s * y ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ s0.le (by positivity)) hy.le) h
    · exact_mod_cast den_le hr
    · exact_mod_cast den_le hs
  refine Set.disjoint_left.mpr fun x hx hx' => hne (same hN hr hs ?_)
  change left N r < x ∧ x ≤ left N r + y at hx
  change left N s < x ∧ x ≤ left N s + y at hx'
  unfold left at hx hx'
  have hrx := (div_lt_iff₀ r0).mp hx.1
  have hsx := (div_lt_iff₀ s0).mp hx'.1
  have hrx' := (le_div_iff₀ r0).mp (sub_le_iff_le_add.mpr hx.2)
  have hsx' := (le_div_iff₀ s0).mp (sub_le_iff_le_add.mpr hx'.2)
  rcases lt_trichotomy (r.2 * den N s) (s.2 * den N r) with hlt|he|hgt
  · have ht : (r.2:ℝ) * den N s + 1 ≤ (s.2:ℝ) * den N r := by exact_mod_cast hlt
    linarith only [ht,hrs,mul_lt_mul_of_pos_right hsx r0,mul_le_mul_of_nonneg_right hrx' s0.le]
  · exact he
  · have ht : (s.2:ℝ) * den N r + 1 ≤ (r.2:ℝ) * den N s := by exact_mod_cast hgt
    linarith only [ht,hrs,mul_lt_mul_of_pos_right hrx s0,mul_le_mul_of_nonneg_right hsx' r0.le]

lemma subset {N J : ℕ} {y : ℝ} (hy : 0 < y)
    (h : (N:ℝ)*(4*J)*((N:ℝ)*(4*J))*y ≤ 1) : union N J y ⊆ Set.Ioc 0 1 := by
  intro x hx
  obtain ⟨r,hx⟩ := Set.mem_iUnion.mp hx
  obtain ⟨hr,hx⟩ := Set.mem_iUnion.mp hx
  have r0 : 0 < (den N r:ℝ) := Nat.cast_pos.mpr (den_pos hr)
  have hu : (den N r:ℝ) ≤ N*(4*(J:ℝ)) := by exact_mod_cast den_le hr
  have h1 : 1 ≤ (den N r:ℝ) := by exact_mod_cast den_pos hr
  have hl : (r.2:ℝ) + 1 ≤ den N r := by exact_mod_cast (mem hr).2.2.1
  have hv : (den N r:ℝ) * y ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right (hu.trans ?_) hy.le) h
    exact le_mul_of_one_le_right (by positivity) (h1.trans hu)
  change (r.2:ℝ)/den N r < x ∧ x ≤ (r.2:ℝ)/den N r + y at hx
  refine ⟨lt_of_le_of_lt (by positivity) hx.1, hx.2.trans ?_⟩
  rw [← le_sub_iff_add_le, div_le_iff₀ r0]
  linarith

lemma measure {N J : ℕ} (hN : 0 < N) {y : ℝ} (hy : 0 < y)
    (h : (N:ℝ)*(4*J)*((N:ℝ)*(4*J))*y ≤ 1) :
    (J:ℝ)^2 * y ≤ volume.real (union N J y) := by
  rw [union, measureReal_biUnion_finset (disjoint hN hy h)
    (fun _ _ => measurableSet_Ioc) (fun r _ => by rw [arc, Real.volume_Ioc]; finiteness)]
  simp only [arc, Real.volume_real_Ioc, add_sub_cancel_left, max_eq_left hy.le, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card hN J) hy.le

end OGP.Arcs
