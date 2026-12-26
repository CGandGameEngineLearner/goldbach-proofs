import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Spike

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Dw.Lift.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

-- SPDX-License-Identifier: Apache-2.0
-- Adapted and generalized from the Goldbach-Proofs contributors'
-- RedTeamAHeckeProgressionMoments, blocks B01–B05.

namespace OGP.Dw
open R44 R40.PAdic Finset Filter Topology
open R45 hiding Axis Seed home Blocks Big Term inside torus gain tie amp home_cost amp_cost machine BigKey depth depth_step falls big_pushes elevate
open R46 (pick rule_one has_read rawCut raw_limit)
open R47 hiding band_shove core_ready curve_link wide_link
open R48 (High Cycle high_get diff_null direct_zero)
open R49 (wall wall_iff wall_closed read_witness diff_witness)
open R50 (focus spot_preserves spot_range Marked Stay stay_iff marked_iff stay_proj)
open R51

-- EulerSeries
section
noncomputable section
variable {Ω : Spec}
variable {p q : ℕ} {V J : Type} [Fintype J]
variable {E : Region V} {ν : J → V → ℕ}
variable [Fintype V] {r : V → ℕ}
open R40.PAdic R42
variable [hp : Fact p.Prime] (C : Chart p E ν) (D : Scale p)
variable (k : ℕ) (h : (1344*(Ω.d+1)) ≤ p)
open R41
def bigIndex (Z : ZMod p → Scale p) (z : ℂ_[p]) :=
  ∑ a ∈ univ.erase 0, (machine k h).euler (Z a) z
theorem bigIndex_nonzero {Z : ZMod p → Scale p} (g : Z 1 = D)
    {z : ℂ_[p]} {s : ℤ} (a : ∀ L, 0 ≤ s*(machine k h).euler L z)
    (b : 0 < s*(machine k h).euler D z) : bigIndex k h Z z ≠ 0 := by
  have e : 0 < s*bigIndex k h Z z := by
    rw [bigIndex,Finset.mul_sum]
    exact sum_pos' (fun _ _ => a _) ⟨1,mem_erase.mpr ⟨one_ne_zero,mem_univ _⟩,g.symm ▸ b⟩
  exact right_ne_zero_of_mul e.ne'
end
end

-- LiftStep
section
noncomputable section
variable {Ω : Spec}
open Module Module.End Finset
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : (1344*(Ω.d+1)) ≤ p)
variable {z : ℂ_[p]} (hz : z≠0)
def indices (S : Finset (Blocks Ω k)) : Set (Big Ω k) := some '' (S : Set (Blocks Ω k))
theorem indices_excl (S : Finset (Blocks Ω k)) : none∉indices S := by
  rintro ⟨i,_,e⟩
  contradiction
theorem indices_one {S : Finset (Blocks Ω k)} {i : Blocks Ω k} :
    some i∈indices S ↔ i∈S := by
  simp only [indices,Set.mem_image,Option.some.injEq,exists_eq_right,Finset.mem_coe]
include hz in
theorem aff_onto (S : Finset (Blocks Ω k)) (i : Blocks Ω k) (e : i∉S) :
    Onto (machine k h) D z (indices S) (some i) := by
  have g := mt indices_one.mp e
  intro y a
  rw [carried] at a
  obtain ⟨x,b,m,t,l⟩ := relative_onto D h (highOn (indices S) (some i)) hz a.1 e
    (fun v w => (low_add _ _ g _).mp (a.2.1 v w))
    (fun j d => a.2.2 _ (indices_one.mpr d))
  refine ⟨x,(carried _ _ _ _ _).mpr ⟨b,m,?_⟩,l⟩
  rintro _ ⟨j,d,rfl⟩
  exact t j d
include hz in
theorem last_onto (k : ℕ) :
    Onto (machine k h) D z (indices univ) none := by
  let S := indices (univ : Finset (Blocks Ω k))
  intro y a
  rw [carried] at a
  obtain ⟨x,b,m,t,l⟩ := toric_onto D h (highOn S none) (fun _ q => q.2) hz a.1
    (fun v w => (low_add _ _ (indices_excl univ) _).mp (a.2.1 v w))
    (fun j => a.2.2 _ (indices_one.mpr (mem_univ j)))
  refine ⟨x,(carried _ _ _ _ _).mpr ⟨b,m,?_⟩,l⟩
  rintro _ ⟨j,_,rfl⟩
  exact t j
end
end

-- AllCut
section
noncomputable section
variable {Ω : Spec}
open Module Module.End Finset
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : (1344*(Ω.d+1)) ≤ p)
variable {z : ℂ_[p]} (hz : z≠0)
include hz in
theorem cut_blocks (S : Finset (Blocks Ω k)) :
    eChar (machine k h) D z ∅ = eChar (machine k h) D z (indices S) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [indices,coe_empty,Set.image_empty]
  | @insert i S e ih =>
    have b := eChar_step (machine k h) D (some i) z (indices S) hz
      (affine_ready _ _) (mt indices_one.mp e) (aff_onto D h hz _ _ e)
    rw [ih,b]
    simp only [indices,coe_insert,Set.image_insert_eq]
theorem final_step (Ω : Spec) (k : ℕ) :
    insert none (indices (univ : Finset (Blocks Ω k)))=Set.univ := by
  apply Set.eq_univ_of_forall
  rintro (_|i)
  · exact Set.mem_insert _ _
  exact Set.mem_insert_of_mem _ (indices_one.mpr (mem_univ i))
include hz in
theorem cut_all (k : ℕ) :
    eChar (machine k h) D z ∅ = eChar (machine k h) D z Set.univ := by
  have b := eChar_step (machine k h) D none z (indices univ) hz
    (affine_ready _ _) (indices_excl _) (last_onto D h hz _)
  rw [final_step] at b
  exact (cut_blocks D h hz univ).trans b
end
end

-- WideRank
section
noncomputable section
variable {Ω : Spec}
open Module Module.End Finset
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : (1344*(Ω.d+1)) ≤ p)
variable {z : ℂ_[p]} (hz : z≠0)
def orient (Ω : Spec) (k : ℕ) := (-1:ℤ)^Fintype.card (Big Ω k)
theorem square_orient (Ω : Spec) (k : ℕ) : orient Ω k*orient Ω k=1 := by
  rw [orient,← mul_pow,neg_mul_neg,one_mul,one_pow]
include hz in
theorem wide_rank (k : ℕ) :
    orient Ω k * (machine k h).euler D z = totalRank (machine k h) D z := by
  have e := cut_all D h hz k
  rw [char_start _ _ _ hz,char_end _ _ _ hz] at e
  have l : (machine k h).euler D z = orient Ω k*(totalRank (machine k h) D z:ℤ) := by
    apply Int.cast_injective (α:=ℂ_[p])
    simpa only [orient,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
      Int.cast_natCast] using e
  rw [l,← mul_assoc,square_orient,one_mul]
include hz in
theorem positive_term {x : Box ℂ_[p] (BigKey Ω k)} (a : R48.Cycle (machine k h) D x)
    (l : (machine k h).frob D x=z • x) (u : x≠0) :
    0<orient Ω k*(machine k h).euler D z := by
  rw [wide_rank _ _ hz]
  exact_mod_cast rank_pos _ _ _ hz a l u
include hz in
theorem sent_weight {Z : ZMod p → Scale p} (e : Z 1=D) (k : ℕ)
    {x : Box ℂ_[p] (Tile Ω)} (a : R48.Cycle (curveChart h) D x)
    (l : (curveChart h).frob D x=z • x) (u : x≠0) :
    bigIndex k h Z (z^(k+1)) ≠ 0 := by
  obtain ⟨v,b,g,m⟩ := cycle_lift h D hz a l u k
  refine bigIndex_nonzero D k h e (s:=orient Ω k) (fun L => ?_)
    (positive_term D h (pow_ne_zero _ hz) m g b)
  rw [wide_rank _ _ (pow_ne_zero _ hz)]
  exact Int.natCast_nonneg _
end
end

end OGP.Dw
