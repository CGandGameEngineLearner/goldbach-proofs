import Conjectures.Erdos.P388.Part041
import Conjectures.Erdos.P388.Part054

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

-- Runs.DecodeBasis
section FileDecodeBasis
section
noncomputable section

namespace Consecutive.Decode

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open Finsupp (weight)

open OAI.NumberTheory.Transcendence.PolyAction

variable {σ ι Λ A Rw Col K : Type*} [Field K] {p s : ℕ} [Fact p.Prime]
    [Fintype Rw] [DecidableEq Λ] [DecidableEq Col]
    {z : ι → σ → W p s K} {S : ι → A → Matrix Rw Col K}
    {first : A} {target : Λ → ι} {D r : ℝ}

theorem SimCert.change [DecidableEq Rw] {H : Type*} [Fintype H]
    (h : SimCert z S first target D r) {S' : ι → A → Matrix H Col K}
    {U : Matrix Rw H K} {V : Matrix H Rw K}
    (hi : U * V = 1) (he : ∀ i a, V * S i a = S' i a) :
    SimCert z S' first target D r := by
  obtain ⟨G,hG,hA,hB⟩ := h
  have heq (i : ι) (a : A) :
      G * U.map C * (S' i a).map C = G * (S i a).map C := by
    rw [Matrix.mul_assoc, ← Matrix.map_mul, ← he, ← Matrix.mul_assoc U, hi, Matrix.one_mul]
  refine ⟨G * U.map C, ?_, ?_, ?_⟩
  · intro c h'
    rw [Matrix.mul_apply]
    refine Deg.sum fun i _ => ?_
    rw [Matrix.map_apply, mul_comm]
    exact (hG c i).C_mul _
  · intro i a c k
    rw [heq, heq]
    exact hA i a c k
  · intro l c k
    rw [heq]
    exact hB l c k

theorem SimCert.restrict {H : Type*} [DecidableEq H]
    (h : SimCert z S first target D r) {f : H → Col} (hf : Function.Injective f) :
    SimCert z (fun i a => (S i a).submatrix id f) first target D r := by
  obtain ⟨G,hG,hA,hB⟩ := h
  refine ⟨G.submatrix (Prod.map id f) id, fun c i => hG _ _, ?_, ?_⟩
  · intro i a c k
    exact hA i a (Prod.map id f c) (f k)
  · rintro l ⟨l', c⟩ k
    have he := hB l (l', f c) (f k)
    simp only [Prod.mk.injEq, hf.eq_iff] at he ⊢
    exact he

variable [Fintype σ] [DecidableEq σ] [Fintype A] [DecidableEq A] [NeZero s]

theorem binomial_cert {J₀ J B N T : ℕ} {q : σ} {v : σ → ℝ}
    (hv : ∀ i, 0 < v i) (L : A → ℝ) (h : A → MvPolynomial σ K)
    (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0) (hT : 0 < T)
    (hm : ∀ b, ∀ m ∈ rowset hv (L b), m q < N*T)
    (cert : SimCert z (fun i => probe J (fun b => rowset hv (L b)) h (center (z i)))
      first target D r) :
    SimCert z (fun i => Fibre.binomialProbe q B N T J₀ J
      (fun b => rowset hv (L b)) h (center (z i))) first target D r :=
  cert.change (Fibre.rowChange_inv_mul hB hN hT hm J₀)
    (fun i => Fibre.rowChange_mul_probe hv L hB hN hT hm J₀ J h (center (z i)))

end Consecutive.Decode
end
end
end FileDecodeBasis
