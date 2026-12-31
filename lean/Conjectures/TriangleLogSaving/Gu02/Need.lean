import Conjectures.TriangleLogSaving.Gu02.World
import Conjectures.TriangleLogSaving.Gu02.Sky
import Conjectures.TriangleLogSaving.Gu02.Masks

open Finset Filter Real
open scoped Classical
namespace ShiftR

private theorem fourInside (n m b : ℕ) (l : ℝ) (X : Finset ℕ)
    (hh : ∀ x ∈ B m b X ∪ C m b X, l < Real.log (3*n-x).minFac)
    (hs : B m b X ⊆ range n) : X ⊆ sky n l (root4 n m b) := by
  intro x hx
  have x0 : x ∈ B m b X := mem_union_left _ (mem_union_left _ hx)
  have x1 : x+210 ∈ B m b X := mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hx))
  have x2 : x+210+b*m ∈ C m b X := mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hx))
  have x3 : x+420+b*m ∈ B m b X := mem_union_right _ (mem_image_of_mem _ hx)
  have endx := mem_range.mp (hs x3)
  refine mem_filter.mpr ⟨hs x0, ?_⟩
  intro a ha
  simp only [root4, mem_insert, mem_singleton] at ha
  rcases ha with rfl|rfl|rfl|rfl
  · rw [show ((x:ℤ) + -(3*(n:ℤ))).natAbs = 3*n-x by omega]
    exact hh _ (mem_union_left _ x0)
  · rw [show ((x:ℤ) + (210-3*(n:ℤ))).natAbs = 3*n-(x+210) by omega]
    exact hh _ (mem_union_left _ x1)
  · rw [show ((x:ℤ) + (210+↑(b*m)-3*(n:ℤ))).natAbs = 3*n-(x+210+b*m) by omega]
    exact hh _ (mem_union_right _ x2)
  · rw [show ((x:ℤ) + (420+↑(b*m)-3*(n:ℤ))).natAbs = 3*n-(x+420+b*m) by omega]
    exact hh _ (mem_union_left _ x3)

private theorem capB (m b : ℕ) (X : Finset ℕ) : (B m b X).card ≤ 3*X.card := by
  unfold B
  refine (card_union_le _ _).trans ?_
  refine (Nat.add_le_add (card_union_le _ _) card_image_le).trans ?_
  have h : (X.image fun x => x+210).card ≤ X.card := card_image_le
  omega

theorem necessary (β : ℝ) (hb : (1:ℝ)/4 < β) (hu : β < 1) :
    ∀ᶠ k : ℕ in Filter.atTop,
    let m := (2:ℕ)^k
    let h := Nat.sqrt k
    let n := m*h
    ∀ b : ℕ, h < 2*b → 10*b ≤ 7*h → ∀ X : Finset ℕ,
      (∀ x ∈ B m b X ∪ C m b X, (k:ℝ)^β < Real.log (3*n-x).minFac) →
      B m b X ⊆ range n → n ≤ 2*k*(B m b X).card → False := by
  let ε := (4*β-1)/2
  have he : 0 < ε := by unfold ε; linarith
  filter_upwards [eventually_ge_atTop 100000, skies β (by linarith) hu ε he,
    ((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 7)] with k hk roof grow
  intro m h n b hbig hsmall X hh hs hn
  have hp : 1 ≤ h := by
    unfold h
    exact Nat.le_sqrt.mpr (by omega)
  have hkm : k < m := Nat.lt_two_pow_self
  have low : 2^k ≤ n := Nat.le_mul_of_pos_right m hp
  have high : n ≤ 4^k := by
    rw [show 4 = (2:ℕ)*2 by decide, mul_pow]
    exact Nat.mul_le_mul_left m ((Nat.le_mul_of_pos_right h hp).trans ((Nat.sqrt_le k).trans hkm.le))
  have hn0 : 100000 ≤ n := hk.trans (hkm.le.trans low)
  have hbm : n < 2*(b*m) := by
    simpa only [n, mul_assoc, mul_comm, mul_left_comm] using
      Nat.mul_lt_mul_of_pos_left hbig (show 0 < m by omega)
  have hbm' : 10*(b*m) ≤ 7*n := by
    simpa only [n, mul_assoc, mul_comm, mul_left_comm] using Nat.mul_le_mul_left m hsmall
  have hc := four_card n m b hn0 hbm
  have hR := roof n low high (root4 n m b) (by omega) (by omega) (by
    intro a ha
    simp only [root4, mem_insert, mem_singleton] at ha
    rw [abs_le]
    omega)
  rw [hc, Nat.cast_ofNat] at hR
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  rw [show β*4-ε = 1+ε by unfold ε; ring, Real.rpow_add kp, Real.rpow_one] at hR
  have le := hn.trans (Nat.mul_le_mul_left _ ((capB m b X).trans
    (Nat.mul_le_mul_left _ (card_le_card (fourInside n m b _ X hh hs)))))
  let z := (sky n ((k:ℝ)^β) (root4 n m b)).card
  have le' : (n:ℝ) ≤ 2*k*(3*(z:ℝ)) := by exact_mod_cast le
  change 7 ≤ (k:ℝ)^ε at grow
  have aux := mul_le_mul_of_nonneg_left grow (show 0 ≤ (z:ℝ)*k by positivity)
  change (z:ℝ)*((k:ℝ)*((k:ℝ)^ε)) ≤ n at hR
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  linarith only [aux,le',hR,np]

end ShiftR
