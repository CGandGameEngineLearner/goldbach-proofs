import Conjectures.TriangleLogSaving.Oc02.First
import Conjectures.TriangleLogSaving.Oc02.Second

/- SPDX-License-Identifier: Apache-2.0
The rank checker follows kagamichan, OC03 (e486e07b74), with four
relations so that every possible flip triple can be tested.
-/
namespace OC02Cert
open Finset
def packed := firstBlock ++ secondBlock
set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
def adj (j i : ℕ) : ℤ := ((((packed.getD j 0) >>> (19 * i)) % 524288 : ℕ) : ℤ) - 262144
set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
def totals : List ℤ := [30, -30, 30, -42, -12, -42, -30, -30, -12, 30, -18, 30, 18, -30, 18, 18, 58298, -30, -30, 12, -12, 18, -18, -18, -18, 18, -30, -30, -30, -24, -30, -24, 42, -42, -18, 12, 30, 30, -12, -30, -18, -12, -18, 18, 18, -12, 2738, -2738, 58198, -56260, -79690, -81628, 81628, -7468, -56260, 139500, -111992, 78152, -55688, 42442, -31434, -22978, 137562, 18114, 20052, -20052, -8424, -942, -8424, -13008, -3430, 15684, -95782, -61048, 9412, 39240, 19860, 12742, -7932, -11272, -35850, 32668, 30730, -30730, -40420, 42358, 42358, 922, -10980, 6728, 60400, 14404, 78256, -80194, -80194, 70504, 68566, -68566, 25554, -91710, -6174, 8112, 8112, 3516, 5454, 5454, -6794, -76672, 76672, 65044, 63106, -63106, 6640, -4702, -4702, 13268, -15206, -15206, -14392, 16330, 16330, 9392, -7454, -7454, 104, -9984, 59494, -64926, -2328, 3926, -32058, 72330, -108606, -53552, 1436, 57216, -2790, 37314, -3216, 3216, 46358, -48296, -48296, -40544, 38606, -38606, 37314, -3216, -43128, 45066, 45066, -45066, -47004, 47004, 34486, -41600, 102188, -111526, 106064, 2234, 223308, 3144, 32600, 5036, -1008, 62508, 9312, 123506, 142430, 10094, 55056, -24, 6870, -24304, 18]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
def total (j : ℕ) := totals.getD j 0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
def scales : List ℤ := [-44, -44, 44, 44, 22, -44, -44, -44, 22, 44, 44, 44, -44, 44, 22, 22, -14212, -44, -44, 22, 22, 22, -22, 22, -22, 22, 44, -44, -44, -22, 44, -22, 44, -44, 22, 22, -44, 44, 22, -44, -22, 22, -22, 22, 22, 22, 646, -646, 14212, 14212, 14212, -14212, 14212, -1292, 14212, 14212, 14212, -14212, 14212, 14212, -14212, -14212, -14212, -14212, 14212, -14212, 14212, -1292, 14212, 14212, 1292, -14212, 14212, 14212, 14212, -14212, 14212, -14212, -14212, 1292, -14212, 14212, -14212, 14212, 14212, 14212, 14212, -748, 14212, 748, -14212, 1292, -14212, -14212, -14212, 14212, -14212, 14212, -14212, 14212, 14212, 14212, 14212, -14212, 14212, 14212, 1292, -14212, 14212, 14212, -14212, 14212, 14212, 14212, 14212, -14212, -14212, -14212, 14212, 14212, 14212, 14212, 14212, 14212, 68, -14212, -14212, 14212, 1292, -14212, 14212, 14212, 14212, -14212, -14212, -14212, 836, 14212, 1292, -1292, -14212, -14212, -14212, -14212, -14212, 14212, 14212, 1292, 14212, 14212, 14212, 14212, -14212, 14212, 14212, -14212, 14212, 14212, 14212, -748, -14212, 14212, -14212, 836, 748, -14212, -14212, -14212, 14212, 836, 14212, 0, 0, 0, 0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
def factor (j : ℕ) := scales.getD j 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
def certCol (j x : ℕ) : Prop :=
  total j - 2 * (∑ i ∈ points x, adj j i) = if x = j then factor j else 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
instance (j x : ℕ) : Decidable (certCol j x) := by unfold certCol; infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 200000000 in
lemma sums : ∀ j : Fin 175, (∑ i ∈ I, adj j i) = total j := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
lemma factors : ∀ j : Fin 171, factor j ≠ 0 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
lemma checked0 : ∀ z : Fin 35, ∀ x : Fin 171, certCol (0 + z.val) x := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
lemma checked1 : ∀ z : Fin 35, ∀ x : Fin 171, certCol (35 + z.val) x := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
lemma checked2 : ∀ z : Fin 35, ∀ x : Fin 171, certCol (70 + z.val) x := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
lemma checked3 : ∀ z : Fin 35, ∀ x : Fin 171, certCol (105 + z.val) x := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
lemma checked4 : ∀ z : Fin 35, ∀ x : Fin 171, certCol (140 + z.val) x := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
lemma checked {i : ℕ} (hi : i < 175) : ∀ x : Fin 171, certCol i x := by
  by_cases h0 : i < 35
  · have h : ∀ x : Fin 171, certCol (0 + (i - 0)) x := checked0 ⟨i - 0, by omega⟩
    rwa [show 0 + (i - 0) = i by omega] at h
  by_cases h1 : i < 70
  · have h : ∀ x : Fin 171, certCol (35 + (i - 35)) x := checked1 ⟨i - 35, by omega⟩
    rwa [show 35 + (i - 35) = i by omega] at h
  by_cases h2 : i < 105
  · have h : ∀ x : Fin 171, certCol (70 + (i - 70)) x := checked2 ⟨i - 70, by omega⟩
    rwa [show 70 + (i - 70) = i by omega] at h
  by_cases h3 : i < 140
  · have h : ∀ x : Fin 171, certCol (105 + (i - 105)) x := checked3 ⟨i - 105, by omega⟩
    rwa [show 105 + (i - 105) = i by omega] at h
  have h : ∀ x : Fin 171, certCol (140 + (i - 140)) x := checked4 ⟨i - 140, by omega⟩
  rwa [show 140 + (i - 140) = i by omega] at h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
lemma column {j x : ℕ} (hj : j < 175) (hx : x ∈ D) :
    (∑ i ∈ I, adj j i) - 2*(∑ i ∈ traceCol x, adj j i) =
    if x = j then factor j else 0 := by
  have hs : (∑ i ∈ I, adj j i) = total j := sums ⟨_,hj⟩
  rw [hs,point_eq hx]
  exact checked (hj) ⟨_,mem_range.mp hx⟩

end OC02Cert

-- Inverse
namespace OC02Cert
open Finset
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
noncomputable def score (w : ℕ → ℝ) (i : ℕ) :=
  (∑ x ∈ D, w x) - 2 * ∑ x ∈ D.filter (fun x => x ∈ r i), w x

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
lemma expansion (d : ℕ → ℝ) {j : ℕ} (hj : j < 175) :
    (∑ i ∈ I, (adj j i : ℝ) * score d i) =
      ∑ x ∈ D, if j = x then (factor j : ℝ) * d x else 0 := by
  have he (i : ℕ) :
      (adj j i : ℝ) * score d i =
        ∑ x ∈ D, ((adj j i : ℝ) - 2 * if x ∈ r i then (adj j i : ℝ) else 0) * d x := by
    rw [score,sum_filter]
    simp only [sub_mul,mul_assoc,ite_mul,zero_mul,sum_sub_distrib,← mul_sum]
    rw [mul_sub, mul_left_comm _ 2]
    simp only [mul_sum,mul_ite,mul_zero]
  simp_rw [he]
  rw [sum_comm]
  have hx (x) (h : x ∈ D) : (∑ i ∈ I, ((adj j i : ℝ) -
      2 * if x ∈ r i then (adj j i : ℝ) else 0) * d x) =
      if j = x then (factor j:ℝ)*d x else 0 := by
    have hc : (∑ i ∈ I, (adj j i : ℝ)) - 2*(∑ i ∈ traceCol x,(adj j i : ℝ)) =
        if x = j then (factor j:ℝ) else 0 := by exact_mod_cast column hj h
    rw [← sum_mul,sum_sub_distrib,← mul_sum,← sum_filter]
    unfold traceCol at hc
    simp only [hc,ite_mul,zero_mul,eq_comm (a:=x)]
  exact sum_congr rfl hx

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
lemma from_zero (d : ℕ → ℝ) (h : ∀ i ∈ I, score d i = 0) : ∀ x ∈ D, d x = 0 := by
  intro x hx
  have hx' : x < 171 := mem_range.mp hx
  have eq := expansion d (j:=x) (by omega)
  rw [sum_eq_zero (fun i hi => by rw [h i hi,mul_zero]),sum_ite_eq,ite_eq_left hx] at eq
  have nz : factor x ≠ 0 := factors ⟨x,hx'⟩
  have hn : (factor x : ℝ) ≠ 0 := by exact_mod_cast nz
  exact (mul_eq_zero.mp eq.symm).resolve_left hn

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
def vec (i : ℕ) (l : Fin 4) := adj (171 + l.val) i

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
lemma annihilate (d : ℕ → ℝ) (l : Fin 4) :
    ∑ i ∈ I, (vec i l : ℝ) * score d i = 0 := by
  unfold vec
  rw [expansion d (by omega)]
  refine sum_eq_zero fun x hx => ?_
  have : x < 171 := mem_range.mp hx
  rw [ite_eq_right (by omega)]


set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16384 in
lemma cover : ∀ i : Fin 175, ∃ l : Fin 4, vec i l ≠ 0 := by decide +kernel
end OC02Cert

-- Rank
namespace OC02Cert
open Finset
set_option maxHeartbeats 4000000 in
lemma lin_score (d : ℕ → ℝ) (i : ℕ) :
    (∑ x ∈ D, if x ∈ r i then -d x else d x) = score d i := by
  rw [score, sum_filter, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  split <;> ring
set_option maxHeartbeats 4000000 in
lemma erase_rank : ∀ E ∈ I.image r, ∀ d : ℕ → ℝ,
    (∀ U ∈ (I.image r).erase E, (∑ x ∈ D, if x ∈ U then -d x else d x) = 0) →
    ∀ x ∈ D, d x = 0 := by
  intro E hE d h
  obtain ⟨e,he,rfl⟩ := mem_image.mp hE
  have vanish (i) (hi : i ∈ I) (ne : i ≠ e) : score d i = 0 := by
    rw [← lin_score]
    exact h (r i) (mem_erase.mpr ⟨fun eq => ne (distinct hi he eq),mem_image_of_mem r hi⟩)
  obtain ⟨l,hl⟩ := cover ⟨e,mem_range.mp he⟩
  have nz : (vec e l : ℝ) ≠ 0 := by
    have hn : vec e l ≠ 0 := hl
    exact_mod_cast hn
  have eq := annihilate d l
  rw [sum_eq_single_of_mem e he (fun i hi ne => by rw [vanish i hi ne,mul_zero])] at eq
  apply from_zero d
  intro i hi
  by_cases ne : i = e
  · subst i
    exact (mul_eq_zero.mp eq).resolve_left nz
  exact vanish i hi ne
end OC02Cert
