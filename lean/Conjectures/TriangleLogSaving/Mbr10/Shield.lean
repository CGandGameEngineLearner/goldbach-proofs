import Conjectures.TriangleLogSaving.Mbr10.Operator

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Finset
open GammaSketch (en act)
open scoped Classical
noncomputable section
namespace MBR.Shield

variable {δ : Type} [Fintype δ] {m : ℕ}

def liftM (e : δ ≃ Fin m) (A : δ → δ → ℝ) (i j : Fin m) := (A (e.symm i) (e.symm j) : ℂ)

def proj (e : δ ≃ Fin m) (b : Bool) (z : Fin m → ℂ) (i : δ) :=
  if b then (z (e i)).re else (z (e i)).im

theorem decompose (e : δ ≃ Fin m) (z : Fin m → ℂ) :
    en z = sumSq (proj e true z) + sumSq (proj e false z) := by
  rw [en,←e.sum_comp (fun i => ‖z i‖^2),sumSq,sumSq,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [proj,sq]

theorem trace_eq (e : δ ≃ Fin m) (A : δ → δ → ℝ) :
    (∑ i, ∑ j, ‖liftM e A i j‖^2) = sizeSq A := by
  rw [sizeSq,←e.sum_comp (fun i => ∑ j, ‖liftM e A i j‖^2)]
  apply sum_congr rfl
  intro i _
  rw [←e.sum_comp (fun j => ‖liftM e A (e i) j‖^2)]
  simp [liftM,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem proj_act (e : δ ≃ Fin m) (b : Bool) (A : δ → δ → ℝ) (z : Fin m → ℂ) :
    proj e b (act (liftM e A) z) = mv A (proj e b z) := by
  funext i
  unfold proj act mv
  rw [←e.sum_comp (fun j => liftM e A (e i) j * z j)]
  cases b <;> simp [liftM,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im]

theorem lift_bound (e : δ ≃ Fin m) (A : δ → δ → ℝ) {R : ℝ} (h : Bounded A R)
    (z : Fin m → ℂ) : en (act (liftM e A) z) ≤ R * en z := by
  rw [decompose e,decompose e z,proj_act,proj_act,mul_add]
  exact add_le_add (h _) (h _)

theorem proj_cap (e : δ ≃ Fin m) (b : Bool) (z : Fin m → ℂ) (h : ∀ i, ‖z i‖ ≤ 1)
    (i : δ) : |proj e b z i| ≤ 1 := by
  cases b
  · exact (Complex.abs_im_le_norm _).trans (h _)
  · exact (Complex.abs_re_le_norm _).trans (h _)

theorem proj_zero (e : δ ≃ Fin m) (b : Bool) (r : δ → ℝ) (z : Fin m → ℂ)
    (h : ∑ j, (r (e.symm j):ℂ) * z j = 0) : ∑ i, r i * proj e b z i = 0 := by
  rw [←e.sum_comp (fun j => (r (e.symm j):ℂ) * z j)] at h
  cases b
  · simpa [Complex.im_sum,Complex.mul_im,proj] using congrArg Complex.im h
  · simpa [Complex.re_sum,Complex.mul_re,proj] using congrArg Complex.re h

def Property (b R c ε : ℝ) := ∀ (δ κ : Type) [Fintype δ] [Fintype κ]
  (A : δ → δ → ℝ) (W : κ → δ → ℝ), Bounded A R → b * Fintype.card δ ≤ sizeSq A →
  (Fintype.card κ:ℝ) < c * Fintype.card δ →
    ∃ u : δ → ℝ, (∀ k, ∑ i, W k i * u i = 0) ∧
      (∀ i, |u i| ≤ 1 ∧ |mv A u i| ≤ 1) ∧ ε*Fintype.card δ ≤ sumSq (mv A u)

theorem real_shield {b R : ℝ} (hb : 0 < b) (hr : 0 < R) :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ Property b R c ε := by
  obtain ⟨c,η,hc,hη,hh⟩ := GammaSketch.shield b R hb hr
  refine ⟨c,η/2,hc,by positivity,?_⟩
  intro δ κ _ _ A W ha ht hw
  let e := Fintype.equivFin δ
  let r := Fintype.equivFin κ
  let V (k : Fin (Fintype.card κ)) (i : Fin (Fintype.card δ)) := (W (r.symm k) (e.symm i):ℂ)
  obtain ⟨z,hz,hc₁,hc₂⟩ := hh _ (liftM e A) (lift_bound e A ha)
    (by rw [trace_eq]; exact ht) _ hw V
  have hex : ∃ d : Bool, η/2 * Fintype.card δ ≤ sumSq (proj e d (act (liftM e A) z)) := by
    rw [decompose e] at hc₂
    by_cases h : η/2 * Fintype.card δ ≤ sumSq (proj e true (act (liftM e A) z))
    · exact ⟨true,h⟩
    · exact ⟨false,by linarith⟩
  obtain ⟨d,hd⟩ := hex
  rw [proj_act] at hd
  refine ⟨proj e d z,?_,?_,hd⟩
  · intro k
    apply proj_zero
    simpa only [V,Equiv.symm_apply_apply] using hz (r k)
  · intro i
    refine ⟨proj_cap e d z (fun j => (hc₁ j).1) i,?_⟩
    rw [←proj_act]
    exact proj_cap e d _ (fun j => (hc₁ j).2) i

end MBR.Shield
end
