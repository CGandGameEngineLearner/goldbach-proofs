import Conjectures.Erdos.P388.Part058
import Conjectures.Erdos.P388.Part072
import Conjectures.Erdos.P388.Part073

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

-- Runs.ProjShift
section FileProjShift
section
noncomputable section
namespace Consecutive.WittGrid

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

variable {ι K : Type} [Field K] {p s m b C₀ : ℕ}

def toBases (p m : ℕ) : MvPolynomial Bool K →ₐ[K] WP Bool (m+1) K :=
  aeval fun i => X (i, (0 : Fin (m+1))) ^ (p ^ m)

@[simp] theorem toBases_X (p m : ℕ) (i : Bool) :
    toBases (K:=K) p m (X i) = X (i, (0 : Fin (m+1))) ^ (p ^ m) := aeval_X _ _

@[simp] theorem toBases_C (p m : ℕ) (u : K) :
    toBases p m (C u) = C u := by simp [toBases, algebraMap_eq]

variable [Fact p.Prime] [CharP K p]

theorem toBases_map (p m : ℕ) [Fact p.Prime] [CharP K p] (B : MvPolynomial Bool K) :
    toBases p m (MvPolynomial.map (iterateFrobenius K p m) B) =
      (rename (fun i => (i,(0 : Fin (m+1)))) B) ^ (p ^ m) := by
  induction B using MvPolynomial.induction_on with
  | C a => simp [iterateFrobenius_def]
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg, add_pow_char_pow]
  | mul_X f i hf => rw [map_mul, map_mul, map_mul, hf, map_X, rename_X, toBases_X, mul_pow]

theorem atShift_toBases (p m : ℕ) [Fact p.Prime] [CharP K p]
    (r : Bool → ℤ) (B : MvPolynomial Bool K) :
    atShift p r (toBases p m B) =
      toBases p m (Elim.move (r false : K) (r true : K) B) := by
  suffices (shift (fun i => (r i : W p (m+1) K))).comp (toBases p m) =
      (toBases p m).comp (Elim.move (r false : K) (r true : K)) by
    exact DFunLike.congr_fun this B
  apply algHom_ext
  intro i
  rw [AlgHom.comp_apply, AlgHom.comp_apply, toBases_X, map_pow, shift_X, Elim.move_X,
    map_add, toBases_X, toBases_C]
  change (W.base (W.map C (r i : W p (m+1) K) + wx i)) ^ (p ^ m) =
    X (i, (0 : Fin (m+1))) ^ (p ^ m) + C _
  rw [map_add, map_intCast, map_intCast, W.base_apply, slot_wx, add_pow_char_pow]
  have he := map_intCast (iterateFrobenius (WP Bool (m+1) K) p m) (r i)
  rw [iterateFrobenius_def] at he
  rw [he, add_comm (r i : WP Bool (m+1) K)]
  cases i <;> simp

omit [CharP K p] in
theorem atShift_deg {i : Bool} {d : ℝ} {f : WP Bool s K}
    (hd : Deg (row p i) d f) (r : Bool → ℤ) :
    Deg (row p i) d (atShift p r f) :=
  hd.shift_scaled (fun _ => by split <;> simp) _

omit [CharP K p] in
theorem atShift_en {d : ℝ} {f : WP Bool s K}
    (hd : Deg (energy p) d f) (r : Bool → ℤ) :
    Deg (energy p) d (atShift p r f) :=
  hd.shift_energy _

variable [PerfectRing K p] {z : ι → Bool → W p (m+1) K} {dx dy : ℝ} {f : WP Bool (m+1) K}

theorem Witness.project_shift {a k l : ℕ} (hf : Witness b C₀ dx dy z f)
    (hC : C₀ ≤ a) (hx : dx ≤ k * (a : ℝ)) (hy : dy ≤ l * (a : ℝ))
    (hp : Projection.cap m a < p) :
    ∃ (B : MvPolynomial Bool K) (S : Finset (Bool × Fin (m+1) →₀ ℕ))
      (u : (Bool → ℤ) → (Bool × Fin (m+1) →₀ ℕ) → WP Bool (m+1) K),
      B ≠ 0 ∧ B.degreeOf false ≤ k * Projection.cap m a ∧
      B.degreeOf true ≤ l * Projection.cap m a ∧
      (∀ t ∈ S, weight (wt p) t ≤ 4 * (↑(m+1 : ℕ) : ℝ) * (p : ℝ)^m) ∧
      (∀ r t, Deg (row p false) ((k : ℝ) * Projection.cap m a * (p : ℝ)^m) (u r t)) ∧
      (∀ r t, Deg (row p true) ((l : ℝ) * Projection.cap m a * (p : ℝ)^m) (u r t)) ∧
      (∀ r t, Deg (energy p) (Projection.cap m a * (p : ℝ)^m) (u r t)) ∧
      ∀ r : Bool → ℤ,
        toBases p m (Elim.move (r false : K) (r true : K) B) =
        ∑ t ∈ S, u r t * atShift p r (invDeriv p t f) := by
  obtain ⟨B,S,u,hn,hx',hy',ht,hux,huy,hue,he⟩ := hf.project hC hx hy hp
  let F := iterateFrobenius K p m
  refine ⟨MvPolynomial.map F B,S,fun r t => atShift p r (u t), ?_, ?_, ?_, ht,
    fun r t => atShift_deg (hux t) r, fun r t => atShift_deg (huy t) r,
    fun r t => atShift_en (hue t) r, fun r => ?_⟩
  · exact (map_ne_zero_iff _ (MvPolynomial.map_injective F F.injective)).mpr hn
  · exact degreeOf_le_iff.mpr fun t h => degreeOf_le_iff.mp hx' t (support_map_subset _ _ h)
  · exact degreeOf_le_iff.mpr fun t h => degreeOf_le_iff.mp hy' t (support_map_subset _ _ h)
  · rw [← atShift_toBases, toBases_map, he]
    simp only [atShift, map_sum, map_mul]

end Consecutive.WittGrid
end
end
end FileProjShift
