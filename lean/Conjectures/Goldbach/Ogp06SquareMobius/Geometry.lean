import Conjectures.Goldbach.Ogp06SquareMobius.High
import Conjectures.Goldbach.Ogp06SquareMobius.Fractions

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Geometry.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! At small height the chosen arcs map into a fixed band in the upper half plane. -/
noncomputable section
open Finset MeasureTheory UpperHalfPlane
namespace OGP.Arcs

def Fits (N J : ℕ) (B y : ℝ) : Prop :=
  (J:ℝ)^2 * y * (4*N*B)^2 ≤ 1 ∧ 1 ≤ (J:ℝ)^2 * y * (8*N*B)^2

variable {N J : ℕ} {B y : ℝ}

lemma choose (hN : 0 < N) (hB : 1 ≤ B) (hy : 0 < y) :
    1 / (4*(N:ℝ)*B)^2 ≤ y ∨ ∃ J, Fits N J B y := by
  have hp : 0 < B := by linarith
  let t := Real.sqrt (1/((4*(N:ℝ)*B)^2*y))
  have hs : t^2 * y * (4*N*B)^2 = 1 := by
    rw [show t^2 = _ from Real.sq_sqrt (by positivity : 0 ≤ 1 / ((4*(N:ℝ)*B)^2 * y))]
    field_simp
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  rcases le_total t 1 with ht1 | h1t
  · left
    rw [div_le_iff₀ (by positivity)]
    exact hs.symm.le.trans (by
      rw [mul_assoc]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ ht ht1))
  · let J := ⌊t⌋₊
    have h1 : 1 ≤ (J:ℝ) := by exact_mod_cast (Nat.floor_pos.mpr h1t)
    have hu : t ≤ 2 * J := by linarith only [h1, show t < ↑J + 1 from Nat.lt_floor_add_one t]
    right
    refine ⟨J, ?_, ?_⟩
    · refine le_trans ?_ hs.le
      gcongr
      exact Nat.floor_le ht
    · refine hs.symm.le.trans ?_
      calc
        _ ≤ (2*(J:ℝ))^2 * y * (4*N*B)^2 := by gcongr
        _ = _ := by ring

lemma Fits.small (h : Fits N J B y) (hB : 1 ≤ B) (hy : 0 < y) :
    (N:ℝ)*(4*J)*((N:ℝ)*(4*J))*y ≤ 1 := by
  have h1 : (1:ℝ) ≤ B^2 := one_le_pow₀ hB
  calc
    _ ≤ (N:ℝ)*(4*J)*((N:ℝ)*(4*J))*y * B^2 :=
      le_mul_of_one_le_right (by positivity) h1
    _ = (J:ℝ)^2 * y * (4*N*B)^2 := by ring
    _ ≤ 1 := h.1

lemma norm_bounds {x : ℝ} (hy : 0 < y) {r : Index} (hr : r ∈ pool N J)
    (hx : x ∈ arc N y r) :
    ((den N r:ℝ)*y)^2 ≤ ‖(den N r:ℂ) * (line y hy x : ℂ) - r.2‖^2 ∧
    ‖(den N r:ℂ) * (line y hy x : ℂ) - r.2‖^2 ≤ 2 * ((den N r:ℝ)*y)^2 := by
  have hd : 0 < (den N r:ℝ) := Nat.cast_pos.mpr (den_pos hr)
  change (r.2:ℝ) / den N r < x ∧ x ≤ (r.2:ℝ) / den N r + y at hx
  have h1 := (div_lt_iff₀ hd).mp hx.1
  have h2 := (le_div_iff₀ hd).mp (sub_le_iff_le_add.mpr hx.2)
  have h3 : ((den N r:ℝ)*x-r.2)^2 ≤ ((den N r:ℝ)*y)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hh : ‖(den N r:ℂ) * (line y hy x : ℂ) - r.2‖^2 =
      ((den N r:ℝ)*x-r.2)^2 + ((den N r:ℝ)*y)^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [line, sq]
  rw [hh]
  exact ⟨le_add_of_nonneg_left (sq_nonneg _), by linarith only [h3]⟩

lemma bounds (h : Fits N J B y) (hy : 0 < y) {x : ℝ} {r : Index}
    (hr : r ∈ pool N J) (hx : x ∈ arc N y r) :
    let D := ‖(den N r:ℂ) * (line y hy x : ℂ) - r.2‖^2
    0 < D ∧ B^2 / 2 ≤ y / D ∧ y / D ≤ (8*B)^2 := by
  intro D
  obtain ⟨hl,hu⟩ := norm_bounds hy hr hx
  have hd : 0 < (den N r:ℝ) := Nat.cast_pos.mpr (den_pos hr)
  have hp : 0 < D := lt_of_lt_of_le (by positivity) hl
  have hd1 : (N:ℝ)*J ≤ den N r := by
    exact_mod_cast Nat.mul_le_mul_left N (mem hr).1.le
  have hd2 : (den N r:ℝ) ≤ N*(4*(J:ℝ)) := by exact_mod_cast den_le hr
  refine ⟨hp, (le_div_iff₀ hp).mpr ?_, (div_le_iff₀ hp).mpr ?_⟩
  · calc
      _ ≤ B^2 / 2 * (2 * ((N*(4*(J:ℝ)))*y)^2) := by
        refine mul_le_mul_of_nonneg_left (hu.trans ?_) (by positivity)
        gcongr
      _ = (J:ℝ)^2 * y * (4*N*B)^2 * y := by ring
      _ ≤ _ := mul_le_of_le_one_left hy.le h.1
  · calc
      _ ≤ (J:ℝ)^2 * y * (8*N*B)^2 * y := le_mul_of_one_le_left hy.le h.2
      _ = (8*B)^2 * ((N*(J:ℝ))*y)^2 := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ hl) (sq_nonneg _)
        gcongr

lemma map_to_band (h : Fits N J B y) (hy : 0 < y) {x : ℝ} (hx : x ∈ union N J y)
    {k : ℕ} {a : ℕ → ℂ} (f : Wave N k a) :
    ∃ z : ℍ, B^2 / 2 ≤ z.im ∧ z.im ≤ (8*B)^2 ∧
      energy k a z = ‖waveFun a (line y hy x)‖^2 * y^k := by
  obtain ⟨r,hx⟩ := Set.mem_iUnion.mp hx
  obtain ⟨hr,hx⟩ := Set.mem_iUnion.mp hx
  obtain ⟨u,v,he⟩ := (mem hr).2.2.2.symm.isCoprime
  obtain ⟨hp,hlo,hhi⟩ := bounds h hy hr hx
  let z := (line y hy x : ℂ)
  let w : ℤ := den N r
  let d : ℤ := -(r.2:ℤ)
  have hd : (-u)*d-(-v)*w = 1 := by unfold d w; linear_combination he
  have hw : (N:ℤ) ∣ w := by
    unfold w den
    rw [Nat.cast_mul]
    exact dvd_mul_right _ _
  have hi : z.im = y := line_im y hy x
  have hz : 0 < z.im := hi.symm ▸ hy
  have hnorm : ‖(w:ℂ)*z+d‖^2 = ‖(den N r:ℂ) * (line y hy x : ℂ) - r.2‖^2 := by
    simp only [w,d,z,Int.cast_neg,Int.cast_natCast,sub_eq_add_neg]
  have hn := hnorm.symm ▸ hp
  let t := (((-u:ℤ) : ℂ) * z + ((-v:ℤ) : ℂ)) / (w*z+d)
  have ht : t.im = y / ‖(den N r:ℂ) * (line y hy x : ℂ) - r.2‖^2 := by
    rw [show t.im = _ from im_transform hd z,hi,hnorm]
  refine ⟨⟨t,ht.symm ▸ div_pos hy hp⟩, ?_, ?_, ?_⟩
  · exact hlo.trans_eq ht.symm
  · exact ht.le.trans hhi
  · exact (f.pull hd hw hz hn).trans (by rw [hi]; rfl)

end OGP.Arcs
