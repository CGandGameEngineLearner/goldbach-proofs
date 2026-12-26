import Conjectures.Erdos.P388.Part064

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- Runs.CRTDecoder
section FileCRTDecoder
section
noncomputable section
namespace Consecutive.Decode
open Consecutive.WittGrid.CRT
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

variable {σ K : Type} [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {z : σ → W p s K} {μ : W p s K} {d radius : ℝ}
namespace Projective
variable {D : ℕ}

theorem correction (σ : Type) (p s : ℕ) [Fact p.Prime] [NeZero s]
    (K : Type) [Field K] (D : ℕ) (radius : ℝ) :
    ∃ Q : WP (Option σ) s K, Deg (wt p) radius Q ∧
      ∀ z : σ → W p s K, Jet (lift 1 z) radius (scale σ s K ^ D * Q) 1 := by
  let w := fun _ : Unit => (1 : W p s K)
  let F : WP Unit s K := (X ((), 0)^s)^D
  have hu : IsUnit (waeval w F) := by
    unfold F
    rw [map_pow, map_pow, waeval_X, ← W.base_apply]
    simp [w]
  obtain ⟨q,hq,hj⟩ := exists_jet_inverse hu radius
  refine ⟨waeval (p := p) (fun _ : Unit => wx none) q, hq.waeval_wt (fun _ => WDeg.wx), ?_⟩
  intro z
  let G := fun _ : Unit => (X none : MvPolynomial (Option σ) (W p s K))
  have hg : (fun i => eval (lift 1 z) (G i)) = w := by
    funext i
    simp [G,w,lift]
  rw [← hg] at hj
  have ht := Jet.expandW (z := lift 1 z) (F := G) hj
  simpa only [G, expandW_X, map_mul, map_pow, F, waeval_X, slot_wx, map_one, scale] using ht

omit [NeZero s] [Fact p.Prime] in
theorem degree_floor {f : WP σ s K} (hf : Deg (wt p) d f) : Deg (wt p) ⌊d⌋₊ f := by
  intro m hm
  rw [← order_cast]
  exact Nat.cast_le.mpr (Nat.le_floor ((order_cast m).trans_le (hf m hm)))

variable {R C₁ C₂ : Type*} [Fintype R]

def liftMatrix (p : ℕ) [Fact p.Prime] (D : ℕ) (Q : WP (Option σ) s K)
    (G : Matrix C₁ R (WP σ s K)) : Matrix C₁ R (WP (Option σ) s K) :=
  G.map fun f => homogeneous p D f * Q

omit [Fintype R] in
theorem liftMatrix_degree {G : Matrix C₁ R (WP σ s K)}
    (hG : ∀ c r, Deg (wt p) d (G c r)) (hd : 0 ≤ d)
    {Q : WP (Option σ) s K} (hQ : Deg (wt p) radius Q)
    (c : C₁) (r : R) :
    Deg (wt p) (s*d + radius) (liftMatrix p ⌊d⌋₊ Q G c r) :=
  ((homogeneous_degree (degree_floor (hG c r))).mul hQ).mono
    (add_le_add_left (mul_le_mul_of_nonneg_left (Nat.floor_le hd) (Nat.cast_nonneg _)) _)

variable [CharP K p]

theorem matrix_jet {G : Matrix C₁ R (WP σ s K)}
    (hG : ∀ c r, Deg (wt p) d (G c r))
    {ν : W p s K} (hν : μ * ν = 1)
    {n : ℕ} (hn : radius < n) (z : σ → W p s K)
    (Q : WP (Option σ) s K) (S : Matrix R C₂ K) (c : C₁) (c' : C₂) :
    Jet (lift μ z) radius
      ((liftMatrix p ⌊d⌋₊ Q G * S.map (C (σ := Option σ × Fin s))) c c')
      ((scale σ s K ^ ⌊d⌋₊ * Q) *
        waeval (fun i => expandW (quotientAt ν n i))
          ((G * S.map (C (σ := σ × Fin s))) c c')) := by
  rw [Matrix.mul_apply, Matrix.mul_apply, map_sum, Finset.mul_sum]
  refine Jet.sum fun r _ => ?_
  simp only [liftMatrix, Matrix.map_apply, map_mul, waeval_C, algebraMap_eq]
  apply ((homogeneous_jet hν hn z (degree_floor (hG c r))).mul_right Q |>.mul_right _).trans
  exact Jet.of_eq (by ring)

theorem matrix_pair {G : Matrix C₁ R (WP σ s K)}
    (hG : ∀ c r, Deg (wt p) d (G c r)) (hμ : W.base μ ≠ 0)
    (Q : WP (Option σ) s K)
    {S₁ S₂ : Matrix R C₂ K} {c : C₁} {c' : C₂}
    (h : Jet z radius ((G * S₁.map (C (σ := σ × Fin s))) c c')
      ((G * S₂.map (C (σ := σ × Fin s))) c c')) :
    Jet (lift μ z) radius
      ((liftMatrix p ⌊d⌋₊ Q G * S₁.map (C (σ := Option σ × Fin s))) c c')
      ((liftMatrix p ⌊d⌋₊ Q G * S₂.map (C (σ := Option σ × Fin s))) c c') := by
  obtain ⟨ν,hν⟩ := isUnit_iff_exists_inv.mp ((W.isUnit_iff μ).mpr (isUnit_iff_ne_zero.mpr hμ))
  obtain ⟨n,hn⟩ := exists_nat_gt radius
  have hn' : radius < ((n+1 : ℕ) : ℝ) := hn.trans_le (Nat.cast_le.mpr (Nat.le_succ _))
  exact (matrix_jet hG hν hn' z Q S₁ c c').trans
    (((jet_quotientAt hν (Nat.succ_pos n) h).mul_left _).trans
      (matrix_jet hG hν hn' z Q S₂ c c').symm)

theorem matrix_target {G : Matrix C₁ R (WP σ s K)}
    (hG : ∀ c r, Deg (wt p) d (G c r))
    {Q : WP (Option σ) s K}
    (hQ : Jet (lift 1 z) radius (scale σ s K ^ ⌊d⌋₊ * Q) 1)
    {S : Matrix R C₂ K} {c : C₁} {c' : C₂} {a : K}
    (h : Jet z radius ((G * S.map (C (σ := σ × Fin s))) c c') (C a)) :
    Jet (lift 1 z) radius
      ((liftMatrix p ⌊d⌋₊ Q G * S.map (C (σ := Option σ × Fin s))) c c')
      (C a) := by
  obtain ⟨n,hn⟩ := exists_nat_gt radius
  have hn' : radius < ((n+1 : ℕ) : ℝ) := hn.trans_le (Nat.cast_le.mpr (Nat.le_succ _))
  have hν : (1 : W p s K) * 1 = 1 := one_mul 1
  refine (matrix_jet hG hν hn' z Q S c c').trans ?_
  simpa only [waeval_C, algebraMap_eq, one_mul] using
    hQ.mul (jet_quotientAt hν (Nat.succ_pos n) h)

end Projective

open Projective
variable {ι Λ Alt Rw Col : Type*} [Fintype Rw] [DecidableEq Λ] [DecidableEq Col]
variable {z : ι → σ → W p s K} {S : ι → Alt → Matrix Rw Col K}
variable {first : Alt} {target : Λ → ι} {μ : ι → W p s K}
variable [CharP K p]

theorem SimCert.projective_sharp (h : SimCert z S first target d radius)
    (hd : 0 ≤ d) (hμ : ∀ i, W.base (μ i) ≠ 0)
    (hone : ∀ l, μ (target l) = 1) :
    SimCert (fun i => lift (μ i) (z i)) S first target (s*d + radius) radius := by
  obtain ⟨G,hG,hpair,htarget⟩ := h
  obtain ⟨Q,hQ,hQ'⟩ := correction σ p s K ⌊d⌋₊ radius
  refine ⟨liftMatrix p ⌊d⌋₊ Q G, liftMatrix_degree hG hd hQ,
    fun i a c c' => matrix_pair hG (hμ i) Q (hpair i a c c'), ?_⟩
  intro l c c'
  simp only [hone l]
  have hh := htarget l c c'
  by_cases hc : c = (l,c')
  · rw [ite_eq_left hc] at hh ⊢
    simpa only [map_one] using matrix_target hG (hQ' (z (target l))) (a := 1)
      (by simpa only [map_one] using hh)
  · rw [ite_eq_right hc] at hh ⊢
    simpa only [map_zero] using matrix_target hG (hQ' (z (target l))) (a := 0)
      (by simpa only [map_zero] using hh)

theorem SimCert.projective (h : SimCert z S first target d radius)
    (hd : 0 ≤ d) (hμ : ∀ i, W.base (μ i) ≠ 0)
    (hone : ∀ l, μ (target l) = 1) :
    SimCert (fun i => lift (μ i) (z i)) S first target (((s:ℝ)+2)*d + radius) radius := by
  obtain ⟨G,hG,hpair,htarget⟩ := h.projective_sharp hd hμ hone
  exact ⟨G, fun c r => (hG c r).mono (by linarith), hpair, htarget⟩

end Consecutive.Decode
end
end
end FileCRTDecoder
