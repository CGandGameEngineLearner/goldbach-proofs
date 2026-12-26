import Mathlib
import Conjectures.Erdos.DissociatedMetricGap.Code

open Finset
namespace Gap963
open Oz.Sweep

/-- Congruence which exposes the total signed weight of a second block. -/
def Buffer (j k N : ℕ) (q : ℤ) (w : Fin j → ℤ) : Prop :=
  ∀ (m : ℤ) (e : Fin j → ℤ), |m| ≤ (k : ℤ) → (∀ i, |e i| ≤ 1) →
    (N : ℤ) ∣ q * m + ∑ i, e i * w i →
    q * m + ∑ i, e i * w i = 0 ∧ m + ∑ i, e i = 0 ∧ (m = 0 → e = 0)

/-
The proofs of buf_mass, buf_double, buf_initial and buffer_exists below
are modified from scaled_zero, good_succ, good_initial and good_of_cube
in the licensed GapCode port of Astra963, by Chris Ozols and GPT-6.3 Astra.
https://github.com/cozuya/erdos-963-dissociated/tree/008501885acae25b3cad14a35a13ad80fba2820b
Apache License 2.0. The changes retain the signed weights, add a bounded
initial mass, and carry an exact integer identity through the padding.
License copy in the repository root and at
https://raw.githubusercontent.com/cozuya/erdos-963-dissociated/008501885acae25b3cad14a35a13ad80fba2820b/LICENSE
-/

private theorem buf_constant (w : List ℕ) (a : ℤ) :
    out w (fun _ => a) = 2^w.length * a := by
  induction w generalizing a with
  | nil => simp [out]
  | cons i w ih =>
    have ht : twice i (fun _ => a) = fun _ => 2 * a := by
      funext j
      unfold twice
      split <;> ring
    rw [out, ht, ih, List.length_cons, pow_succ, mul_assoc]

-- Every integral average of two strictly positive entries stays positive.
private theorem buf_positive {w : List ℕ} (hw : Walk w) (v : ℕ → ℤ)
    (hv : ∀ j, 0 < v j) (e : Fin w.length → ℤ) (he : ∀ i, |e i| ≤ 1)
    (hz : out w v + ∑ i, e i * weight w i = 0) : False := by
  induction w generalizing v with
  | nil =>
    have h : v 0 = 0 := by simpa [out] using hz
    exact (hv 0).ne' h
  | cons i w ih =>
    obtain ⟨a, ha, hz'⟩ := peel hw v e hz
    have hp : 0 < a := by
      have h₀ := hv i
      have h₁ := hv (i+1)
      have h₂ := abs_le.mp (he 0)
      omega
    refine ih hw.2 (advance i v a) ?_ (fun j => e j.succ) (fun j => he j.succ) hz'
    intro j
    unfold advance
    split
    · exact hp
    · exact hv j

-- A negative quotient can be absorbed by a uniform positive translation.
private theorem buf_negative {w : List ℕ} (hw : Walk w) (k : ℕ)
    (m : ℤ) (e : Fin w.length → ℤ) (hm : |m| ≤ (k : ℤ)) (he : ∀ i, |e i| ≤ 1)
    (u : ℤ) (hu : u < 0)
    (hz : out w unitZ * m + ∑ i, e i * weight w i =
      u * (2^w.length + (k : ℤ) * out w unitZ)) : False := by
  have ha : 0 ≤ m - u * (k : ℤ) := by
    have hn : u ≤ -1 := by omega
    have h₀ := mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg k)
    have h₁ := (abs_le.mp hm).1
    linarith
  let v := fun j => (m - u * (k : ℤ)) * unitZ j + (-u) * (1 : ℤ)
  have hv : ∀ j, 0 < v j := by
    intro j
    have hn : 0 ≤ unitZ j := by unfold unitZ; split <;> norm_num
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha hn) (by simpa using neg_pos.mpr hu)
  apply buf_positive hw v hv e he
  dsimp only [v]
  rw [out_lin w unitZ (fun _ => 1), buf_constant]
  linear_combination hz

private theorem buf_mass {w : List ℕ} (hw : Walk w)
    (m : ℤ) (hm : 0 ≤ m) (e : Fin w.length → ℤ) (he : ∀ i, |e i| ≤ 1)
    (hz : out w unitZ * m + ∑ i, e i * weight w i = 0) :
    m + ∑ i, e i = 0 := by
  let v := fun j => m * unitZ j
  have hv : Antitone v := by
    intro i j hij
    unfold v unitZ
    split_ifs <;> simp <;> omega
  have hp : ∀ i, 0 ≤ v i := by
    intro i
    exact mul_nonneg hm (by unfold unitZ; split <;> norm_num)
  have hB : ∀ i ∈ w, i + 1 < w.toFinset.sup id + 2 := by
    intro i hi
    have h : i ≤ w.toFinset.sup id := le_sup (f := id) (List.mem_toFinset.mpr hi)
    omega
  rw [mul_comm (out w unitZ), ← out_mul] at hz
  have ht := mass_zero hw v hv hp e he hz _ hB
  simpa [v, unitZ, mul_ite] using ht

private theorem buf_walk {w : List ℕ} (hw : Walk w) (k q : ℕ)
    (hq : (q : ℤ) = out w unitZ) :
    Buffer w.length k (2^w.length + k*q) (out w unitZ) (weight w) := by
  intro m e hm he hd
  obtain ⟨u, hu⟩ := hd
  rw [mul_comm _ u] at hu
  push_cast at hu
  rw [hq] at hu
  have hu₀ : u = 0 := by
    rcases lt_trichotomy u 0 with h | h | h
    · exact (buf_negative hw k m e hm he u h hu).elim
    · exact h
    · apply False.elim
      apply buf_negative hw k (-m) (-e) (by simpa using hm)
        (by simpa using he) (-u) (by omega)
      simp only [Pi.neg_apply, neg_mul, sum_neg_distrib, mul_neg]
      linear_combination -hu
  rw [hu₀, zero_mul] at hu
  refine ⟨hu, ?_, ?_⟩
  · rcases le_total 0 m with h | h
    · exact buf_mass hw m h e he hu
    · have ht := buf_mass hw (-m) (by omega) (-e) (by simpa using he) (by
        simp only [Pi.neg_apply, neg_mul, sum_neg_distrib, mul_neg]
        linear_combination -hu)
      simp only [Pi.neg_apply, sum_neg_distrib] at ht
      omega
  · intro hm₀
    apply empty_zero hw e he
    have ho : out w 0 = 0 := by simpa using! out_mul w 0 0
    simpa [ho, hm₀] using hu

private theorem buf_double {j k N : ℕ} {q : ℤ} {w : Fin j → ℤ}
    (hb : Buffer j k N q w) :
    Buffer (j+1) k (2*N) (2*q) (Fin.cons 1 (fun i => 2*w i)) := by
  intro m e hm he hd
  let f := fun i : Fin j => e i.succ
  let P := q * m + ∑ i, f i * w i
  have hsum : (2*q) * m + (∑ i : Fin (j+1), e i *
      (Fin.cons 1 (fun i => 2*w i) : Fin (j+1) → ℤ) i) = e 0 + 2 * P := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, mul_one, P, f, mul_add, mul_sum,
      mul_left_comm (2 : ℤ)]
    ring
  rw [hsum] at hd
  obtain ⟨z, hz⟩ := hd
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] at hz
  have h0 : e 0 = 0 := by
    have := abs_le.mp (he 0)
    omega
  have hd' : (N : ℤ) ∣ P := ⟨z, by omega⟩
  obtain ⟨hp, ht, hf⟩ := hb m f hm (fun i => he i.succ) hd'
  refine ⟨?_, ?_, fun h => Oz.zero_of_tail h0 (hf h)⟩
  · change P = 0 at hp
    rw [hsum, h0, hp]
    ring
  · rw [Fin.sum_univ_succ, h0, zero_add]
    exact ht

private theorem buf_initial (d k : ℕ) :
    ∃ N : ℕ, 0 < N ∧ (d+2) * N ≤ (d+2 + 2*k) * 2^(0::circuit d).length ∧
      ∃ (q : ℤ) (w : Fin (0::circuit d).length → ℤ),
        Buffer (0::circuit d).length k N q w := by
  let w := 0 :: circuit d
  have hw : Walk w := circuit_path d
  obtain ⟨q, hq, he, _⟩ := schedule_modulus hw
  have ho : (q : ℤ) = out w unitZ := by
    have hr : (q : ℝ) = (out w unitZ : ℝ) := he.trans (out_eq w unitZ).symm
    exact_mod_cast hr
  have hbd : (d+2) * q ≤ 2 * 2^w.length := by
    have h : ((d : ℝ) + 2) * q ≤ 2 * (2 : ℝ)^w.length := by
      rw [he, mul_left_comm, mul_comm 2 ((2 : ℝ)^_)]
      exact mul_le_mul_of_nonneg_left (head_bound d) (by positivity)
    exact_mod_cast h
  refine ⟨2^w.length + k*q, by positivity, ?_, out w unitZ, weight w, buf_walk hw k q ho⟩
  calc
    _ = (d+2)*2^w.length + k*((d+2)*q) := by ring
    _ ≤ (d+2)*2^w.length + k*(2*2^w.length) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left k hbd) _
    _ = (d+2 + 2*k) * 2^w.length := by ring

theorem buffer_exists {j k D : ℕ} (hD : 2 ≤ D) (hj : D^3 ≤ j) :
    ∃ N : ℕ, 0 < N ∧ D * N ≤ (D + 2*k) * 2^j ∧
      ∃ (q : ℤ) (w : Fin j → ℤ), Buffer j k N q w := by
  let d := D - 2
  have hd : d + 2 = D := Nat.sub_add_cancel hD
  have hlen : (0 :: circuit d).length ≤ j := (circuit_length d).trans (by rwa [hd])
  clear hj
  induction j, hlen using Nat.le_induction with
  | base =>
    rw [← hd]
    exact buf_initial d k
  | succ j _ ih =>
    obtain ⟨N, hN, hb, q, w, hw⟩ := ih
    refine ⟨2*N, by positivity, ?_, 2*q, Fin.cons 1 (fun i => 2*w i), buf_double hw⟩
    rw [pow_succ]
    calc
      D * (2*N) = 2 * (D*N) := by ring
      _ ≤ 2 * ((D + 2*k) * 2^j) := Nat.mul_le_mul_left 2 hb
      _ = _ := by ring

end Gap963
