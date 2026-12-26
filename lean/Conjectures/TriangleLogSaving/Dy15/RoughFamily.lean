import Conjectures.TriangleLogSaving.Dy14.SieveProduct
import Conjectures.TriangleLogSaving.Dy14.Scale

/-! A signed sum of tests for divisibility by rough integers.
    The index set may consist of tuples, and the products need not be
    distinct. Both the mass and the total number of errors are controlled. -/

namespace TriangleDensity
open Finset Filter KcSieveInterior

variable {ι : Type*} {s : ℝ} {N : ℕ}

def FamilyTest (N : ℕ) (S : Finset ι) (D : ι → ℕ) (w : ι → ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ n, 1 ≤ n → n ≤ N →
    f n = ∑ i ∈ S, w i * ((if D i ∣ n then (1 : ℝ) else 0) - 1 / (D i : ℝ))

def RoughFamily (s : ℝ) (N : ℕ) (S : Finset ι) (D : ι → ℕ) : Prop :=
  ∀ i ∈ S, 1 ≤ D i ∧ ∀ q : ℕ, q.Prime → q ∣ D i → (N : ℝ) ^ (2 * s) < (q : ℝ)

theorem family_stable {S : Finset ι} {D : ι → ℕ} {w : ι → ℝ} {f : ℕ → ℝ}
    (hz : zz zeta N ≤ (N : ℝ) ^ (2 * s)) (hD : RoughFamily s N S D)
    (hf : FamilyTest N S D w f) : Stable N f := by
  intro a n ha hn han _ _ hpf
  rw [hf _ (Nat.mul_pos ha hn) han, hf _ hn ((Nat.le_mul_of_pos_left n ha).trans han)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hc : Nat.Coprime (D i) a := by
    apply Nat.coprime_of_dvd
    intro q hq hd hqa
    have hmem := Nat.mem_primeFactors.mpr ⟨hq, hqa, Nat.ne_of_gt ha⟩
    exact ((hD i hi).2 q hq hd).not_ge ((hpf q hmem).trans hz)
  simp only [hc.dvd_mul_left]

private theorem family_expansion {S : Finset ι} {D : ι → ℕ} {w : ι → ℝ} {f : ℕ → ℝ}
    {a h l r : ℕ} (ha : 1 ≤ a) (hl : 1 ≤ l) (har : a * r < N)
    (hf : FamilyTest N S D w f) :
    localSum N a h l r f = ∑ i ∈ S, w i *
      localSum N a h l r (fun n => (if D i ∣ n then (1 : ℝ) else 0) - 1 / (D i : ℝ)) := by
  unfold localSum
  simp only [← Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨hln, hnr⟩ := mem_Icc.mp (mem_filter.mp hn).1
  exact hf n (hl.trans hln) (hnr.trans ((Nat.le_mul_of_pos_left r ha).trans har.le))

theorem family_control (hs : 0 < s) :
    ∀ᶠ N : ℕ in atTop, Dyadic N →
    ∀ (S : Finset ι) (D : ι → ℕ) (w : ι → ℝ) (f : ℕ → ℝ),
      RoughFamily s N S D → (S.card : ℝ) ≤ (N : ℝ) ^ (1 - 6 * s) →
      (∀ i ∈ S, |w i| ≤ 1) → (∑ i ∈ S, |w i| / (D i : ℝ)) ≤ 1 →
      FamilyTest N S D w f → LocalControl s N f := by
  filter_upwards [local_divisor_error hs] with N hlocal
  intro hd S D w f hD hcard hw hm hf a h l r ha has haN hap hh hhs hhN hhp hl hlr har
  let A := (N : ℝ) / ((a : ℝ) * h * lg N ^ 12)
  let B := (N : ℝ) ^ s
  let g (i : ι) (n : ℕ) := (if D i ∣ n then (1 : ℝ) else 0) - 1 / (D i : ℝ)
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hcount : (S.card : ℝ) * B ≤ (N : ℝ) ^ (1 - 5 * s) := by
    have hN : 0 < (N : ℝ) := by
      obtain ⟨k, _, rfl⟩ := hd
      positivity
    apply (mul_le_mul_of_nonneg_right hcard hB).trans_eq
    unfold B
    rw [← Real.rpow_add hN, show 1 - 6 * s + s = 1 - 5 * s by ring]
  have hpoint (i : ι) (hi : i ∈ S) :
      |w i * localSum N a h l r (g i)| ≤ |w i| / (D i : ℝ) * A + B := by
    have hbound := hlocal hd a h l r (D i) ha has haN hap hh hhs hhN hhp hl hlr har
      (hD i hi).1 (hD i hi).2
    have he : (N : ℝ) / ((a : ℝ) * h * D i * lg N ^ 12) = A / (D i : ℝ) := by
      unfold A
      rw [div_div]
      congr 1
      ring
    rw [he] at hbound
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left hbound (abs_nonneg (w i))).trans ?_
    rw [mul_add]
    exact add_le_add (le_of_eq (by ring)) (mul_le_of_le_one_left hB (hw i hi))
  rw [family_expansion ha hl har hf]
  calc
    _ ≤ ∑ i ∈ S, |w i * localSum N a h l r (g i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S, (|w i| / (D i : ℝ) * A + B) := Finset.sum_le_sum hpoint
    _ = (∑ i ∈ S, |w i| / (D i : ℝ)) * A + (S.card : ℝ) * B := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := add_le_add (mul_le_of_le_one_left hA hm) hcount

end TriangleDensity
