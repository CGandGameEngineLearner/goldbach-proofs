import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.SmoothingSeminorm
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book002
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book003
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book004
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book005
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book007
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book008
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book010
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book011
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book012
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book013
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book019
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book020
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book022

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math (https://github.com/openai/math).
-- Modules combined and updated for version 4.36.0 and Mathlib.


-- >>> OAI.AlgebraicGeometry.Resolution.Arcs.WoundReduction
section
/-!
# Wound stabilizers and integral changes of frame

A stabilizer remains wound under extensions preserving p-independence of a
p-basis. Applying this to the residue field gives two consequences for a
point with wound reduction.

* There is a uniform gap above norm one for frames carrying the point into
  the unit ball. The bound works over every extension that preserves
  p-independence of the residue basis.
* Suppose that the original coordinates lie over a subfield closed under
  anisotropic additive roots modulo the unit ball. If frames over this
  subfield approximate a change of frame with ratio norm arbitrarily close
  to one, some such frame already has integral ratio.

Both statements follow by applying unipotent descent in a coarse reduction
ring of sequences.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs.FrameAction

open OAI.RingTheory OAI.RingTheory.Frobenius OAI.RingTheory.AdditivePolynomial
open OAI.LinearAlgebra.Unitriangular (framesOver mem_framesOver)
open OAI.LinearAlgebra OAI.Analysis.Nonarchimedean Reduction
open UnipotentDescent

universe u

section BaseChange

variable {p : ℕ} [Fact p.Prime]
variable {τ : Type*} [Finite τ]

open Polynomial

variable {n : ℕ} {ι : Type} [Fintype ι] {U : FrameAction.{u} n ι}

private theorem wound_of_residueEmbedding {k L : Type u} [Field k] [CharP k p] [Infinite k]
    [Field L] [Algebra k L] {w : ι → k} (hw : U.WoundStabilizer w)
    {z : τ → k} (hz : IsPBasis p z) (hz' : IsPIndependent p (algebraMap k L ∘ z)) :
    U.WoundStabilizer (algebraMap k L ∘ w) := by
  intro g h0 hg
  let B := (IsScalarTower.toAlgHom k L L[X]).range
  have hb (i j) : g i j ∈ B := by
    refine entries_mem_of_woundStabilizer p hw B ?_ ?_ i j
    · intro _ _ P hP x hx i
      obtain ⟨a, ha⟩ := hx
      change C a = ∑ i, aeval (x i) (P i) at ha
      suffices (x i).natDegree = 0 from
        ⟨_, (eq_C_of_natDegree_eq_zero this).symm⟩
      have h := hP.map_of_isPIndependent hz hz'
      apply h.anisotropic.natDegree_eq_zero h.natDegree_pos x
      simp only [comp_eq_aeval, aeval_map_algebraMap, ← ha, natDegree_C]
    · intro i
      change U.act g (C ∘ algebraMap k L ∘ w) i ∈ B
      rw [hg]
      exact ⟨_, rfl⟩
  apply Unitriangular.ext_lt
  intro i j hij
  obtain ⟨a, ha⟩ := hb i j
  change C a = g i j at ha
  have : a = 0 := by
    simpa [← ha, Unitriangular.one_apply_ne hij.ne] using
      congrArg (fun g : Unitriangular n L => g i j) h0
  rw [← ha, this, C_0, Unitriangular.one_apply_ne hij.ne]

/-- A stabilizer remains wound under field extensions preserving p-independence of a p-basis. -/
theorem WoundStabilizer.map {k L : Type u} [Field k] [CharP k p] [Infinite k] [Field L]
    {w : ι → k} (hw : U.WoundStabilizer w) (φ : k →+* L)
    {z : τ → k} (hz : IsPBasis p z) (hz' : IsPIndependent p (φ ∘ z)) :
    U.WoundStabilizer (φ ∘ w) := by
  let := φ.toAlgebra
  exact wound_of_residueEmbedding hw hz hz'

variable {K L : Type u} [NormedField K] [IsUltrametricDist K]
  [NormedField L] [IsUltrametricDist L]

private theorem charP_residue (K : Type u) [NormedField K] [IsUltrametricDist K]
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    CharP (ResidueRing K) p := by
  have : CharP (UnitBall K) p := UnitBall.coe.charP UnitBall.coe_injective p
  exact (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by
    rw [← map_natCast (ResidueRing.mk (A := K)), CharP.cast_eq_zero, map_zero])

/-- Wound reduction persists when a residue p-basis remains p-independent. -/
theorem WoundReduction.map [CharP K p] [Infinite (ResidueRing K)] {w : ι → K}
    (hw : U.WoundReduction w) (φ :ContractiveHom K L)
    {z : τ → ResidueRing K} (hz : IsPBasis p z)
    (hz' : IsPIndependent p (ResidueRing.map φ ∘ z)) :
    U.WoundReduction (φ ∘ w) := by
  have := charP_residue K p
  refine ⟨(pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
    (φ.norm_le _).trans ((norm_le_pi_norm w i).trans hw.1), ?_⟩
  rw [residue_comp_map φ hw.1]
  exact hw.2.map _ hz hz'

end BaseChange

/-!
## A uniform norm gap

If a frame carries a point with wound reduction to an integral point,
its norm cannot lie in `(1, Δ]` for some `Δ > 1` depending only on the
point and its residue p-basis.

Otherwise there would be a sequence of such frames with norms tending
to one from above. Apply the descent criterion in the coarse reduction
ring, with `B` the image of the sequences of integral elements. Its
closure under the anisotropic additive test follows by lifting coefficients
and using anisotropy to prevent cancellation among the leading terms.
-/

section Isolation

open Finset Filter Topology

open CoarseReduction

section

variable {K : Type u} [NormedField K] [IsUltrametricDist K]
variable {L : ℕ → Type u} [∀ m, NormedField (L m)] [∀ m, IsUltrametricDist (L m)]
variable {σ : Type} [Fintype σ] {p : ℕ} [Fact p.Prime]

open Polynomial in
/-- Lifting sparse coefficients in an evaluation. -/
private theorem lift_eval [CharP (ResidueRing K) p] [Algebra (ResidueRing K) (SequenceResidue L)]
    (f : ∀ m,ContractiveHom K (L m)) (hf : algebraMap (ResidueRing K) (SequenceResidue L) = diagonalMap f)
    {P : σ → Polynomial (ResidueRing K)} (hP : AnisotropicPresentation p P) (x : σ → asymptoticBall L) :
    ∃ (d : σ → ℕ) (a : σ → ℕ → UnitBall K) (b : asymptoticBall L),
      (∀ i, (P i).natDegree = p ^ d i) ∧
      (∀ i, ResidueRing.mk (a i (d i)) = (P i).leadingCoeff) ∧
      quotientMap b = columnMap p hP.additive (SequenceResidue L) (quotientMap ∘ x) ∧
      ∀ m, evalAt m b = ∑ i, ∑ j ∈ range (d i + 1), f m (a i j) * evalAt m (x i) ^ p ^ j := by
  choose d hd using fun i => (hP.additive i).natDegree (hP.ne_zero i)
  choose a ha using fun i (j : ℕ) => ResidueRing.mk_surjective ((P i).coeff (p ^ j))
  let b := ∑ i, ∑ j ∈ range (d i + 1), CoarseReduction.const f (a i j) * x i ^ p ^ j
  refine ⟨d, a, b, hd, fun i => by rw [ha, ← hd]; rfl, ?_, ?_⟩
  · unfold b
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    change _ = aeval (quotientMap (x i)) (P i)
    rw [(P i).as_sum_support_C_mul_X_pow, map_sum, map_sum]
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    have h (j : ℕ) : quotientMap (CoarseReduction.const f (a i j) * x i ^ p ^ j) =
        aeval (quotientMap (x i)) (C ((P i).coeff (p ^ j)) * X ^ p ^ j) := by
      rw [map_mul, map_mul, map_pow quotientMap, map_pow (aeval (quotientMap (x i))), aeval_X, aeval_C,
        hf, ← diagonalMap_mk, ha]
    simp_rw [h]
    rw [← sum_image (g := fun j : ℕ => p ^ j)
      (f := fun r => aeval (quotientMap (x i)) (C ((P i).coeff r) * X ^ r))
      (pow_right_strictMono₀ hp).injective.injOn]
    symm
    apply sum_subset
    · intro r hr
      obtain ⟨j, rfl⟩ := hP.additive i r (mem_support_iff.mp hr)
      have hl := le_natDegree_of_ne_zero (mem_support_iff.mp hr)
      rw [hd] at hl
      have := (pow_right_strictMono₀ hp).le_iff_le.mp hl
      exact mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le this))
    · intro r _ hr
      simp [notMem_support_iff.mp hr]
  · intro m
    simp only [b, map_sum, map_mul, map_pow, evalAt_const]

/-- Dominance by the principal terms, in integral-value form. -/
private theorem norm_le_one_of_anisotropic_sum
    (d : σ → ℕ) (a : σ → ℕ → K) (ha : ∀ i j, ‖a i j‖ ≤ 1)
    (hanis : ∀ y : σ → ResidueRing K,
      ∑ i, residue (a i (d i)) * y i ^ p ^ d i = 0 → y = 0)
    (x : σ → K)
    (hx : ‖∑ i, ∑ j ∈ range (d i + 1), a i j * x i ^ p ^ j‖ ≤ 1)
    (i) : ‖x i‖ ≤ 1 := by
  classical
  by_contra! h
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  let N (i : σ) := ‖x i‖ ^ p ^ d i
  obtain ⟨s, -, hs⟩ := exists_max_image univ N ⟨i, mem_univ _⟩
  have hNs : 1 < N s :=
    lt_of_lt_of_le (one_lt_pow₀ h (pow_ne_zero _ (by omega))) (hs i (mem_univ i))
  obtain ⟨t, ht, hmax⟩ := exists_max_image {i | N i = N s} d ⟨s, by simp⟩
  let c := x t ^ p ^ d t
  have hc : ‖c‖ = N s := (norm_pow ..).trans (mem_filter.mp ht).2
  have hc1 : 1 < ‖c‖ := hNs.trans_eq hc.symm
  have hc0 : 0 < ‖c‖ := zero_lt_one.trans hc1
  let z (i : σ) (j : ℕ) := x i ^ p ^ j / c

  have hl (i j) (hj : j < d i) : ‖z i j‖ < 1 := by
    rw [show z i j = _ / c from rfl, norm_div, norm_pow, div_lt_one hc0]
    obtain hn | hn := le_or_gt ‖x i‖ 1
    · exact lt_of_le_of_lt (pow_le_one₀ (norm_nonneg _) hn) hc1
    · exact lt_of_lt_of_le ((pow_right_strictMono₀ hn) ((pow_right_strictMono₀ hp) hj))
        ((hs i (mem_univ i)).trans_eq hc.symm)
  have hb (i) (j) (hj : j ∈ range (d i + 1)) : ‖z i j‖ ≤ 1 := by
    obtain hj' | rfl := (Nat.lt_succ_iff.mp (mem_range.mp hj)).lt_or_eq
    · exact (hl i j hj').le
    · unfold z
      rw [norm_div, norm_pow, div_le_one hc0, hc]
      exact hs i (mem_univ i)
  have hy (i) : ∃ y : ResidueRing K, y ^ p ^ d i = residue (z i (d i)) := by
    obtain hn | hn := (hs i (mem_univ i)).lt_or_eq
    · have : ‖z i (d i)‖ < 1 := by
        unfold z; rw [norm_div, norm_pow, div_lt_one hc0, hc]; exact hn
      exact ⟨0, by rw [zero_pow (pow_ne_zero _ (by omega)), (residue_eq_zero this.le).mpr this]⟩
    · have : d i ≤ d t := hmax i (by simp [hn])
      refine ⟨residue (x i / x t ^ p ^ (d t - d i)), ?_⟩
      rw [← residue_pow', div_pow, ← pow_mul, ← pow_add, Nat.sub_add_cancel this]
  choose y hy using hy
  have hy0 : y = 0 := by
    have hsmall : ‖∑ i, ∑ j ∈ range (d i + 1), a i j * z i j‖ < 1 := by
      simp_rw [z, div_eq_mul_inv, ← mul_assoc, ← sum_mul]
      rw [← div_eq_mul_inv]
      rw [norm_div, div_lt_one hc0]
      exact hx.trans_lt hc1
    have hterm (i) (j) (hj : j ∈ range (d i + 1)) :
        ‖a i j * z i j‖ ≤ 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ha i j)).trans (hb i j hj)
    apply hanis
    rw [← (residue_eq_zero hsmall.le).mpr hsmall, residue_sum (fun i _ =>
      (UnitBall.subring K).sum_mem (hterm i))]
    refine sum_congr rfl fun i _ => ?_
    rw [residue_sum (hterm i), sum_range_succ, sum_eq_zero, zero_add, hy,
      residue_mul (ha _ _) (hb i _ (by simp))]
    intro j hj
    have := hl i j (mem_range.mp hj)
    rw [residue_mul (ha _ _) this.le, (residue_eq_zero this.le).mpr this, mul_zero]
  have := hy t
  rw [hy0, Pi.zero_apply, zero_pow (pow_ne_zero _ (by omega)),
    show z t (d t) = 1 from div_self (norm_pos_iff.mp hc0), residue_one] at this
  exact zero_ne_one this

variable {τ : Type*} [Finite τ] [CharP K p] [Infinite (ResidueRing K)]
variable {n : ℕ} {ι : Type} [Fintype ι] {U : FrameAction.{u} n ι}

set_option maxHeartbeats 800000 in
private theorem sequence_isolation {w : ι → K} (hw : U.WoundReduction w) {z : τ → ResidueRing K}
    (hz : IsPBasis p z) (f : ∀ m,ContractiveHom K (L m))
    (hz' : ∀ m, IsPIndependent p (ResidueRing.map (f m) ∘ z))
    (g : Unitriangular n (asymptoticBall L))
    (hg : ∀ m, ‖U.act (Unitriangular.map (evalAt m) g) (f m ∘ w)‖ ≤ 1) :
    ∀ᶠ m in atTop, ‖Unitriangular.map (evalAt m) g‖ ≤ 1 := by
  let B := fun m => UnitBall.subring (L m)
  let := (diagonalMap f).toAlgebra
  have := FrameAction.charP_residue K p
  let T : Subalgebra (ResidueRing K) (SequenceResidue L) := {
    reducedSubring B with
    algebraMap_mem' := diagonalMap_mem B f (fun m x => ((f m).norm_le x).trans x.norm_le)
  }
  apply eventually_integral
  refine entries_mem_of_woundStabilizer p hw.2 T ?_ (g := Unitriangular.map quotientMap g)
    (CoarseReduction.act_mem B f g hw.1 (fun m i => (norm_le_pi_norm _ i).trans (hg m)))
  intro σ _ P hP y hy j
  obtain ⟨x, rfl⟩ : ∃ x, quotientMap ∘ x = y := by
    choose x hx using fun i => quotientMap_surjective (y i)
    exact ⟨x, funext hx⟩
  obtain ⟨d, a, b, hd, ha, hb, he⟩ := lift_eval f rfl hP x
  rw [← hb] at hy
  apply (mem_unitBall_reduction_iff (x j)).mpr
  filter_upwards [(mem_unitBall_reduction_iff b).mp hy] with m hm
  rw [he] at hm
  refine norm_le_one_of_anisotropic_sum d (fun i j => f m (a i j))
    (fun i j => ((f m).norm_le _).trans (a i j).norm_le) ?_ (evalAt m ∘ x) hm j
  intro y hy
  let := (ResidueRing.map (f m)).toAlgebra
  refine hP.eq_zero_of_leading_sum_eq_zero hz (hz' m) y ?_
  refine Eq.trans (sum_congr rfl ?_) hy
  intro i _
  rw [Algebra.smul_def, hd, residue_map _ (a _ _).norm_le, residue_coe, ha]
  rfl

end

variable {τ : Type*} [Finite τ] {p : ℕ} [Fact p.Prime]
variable {K : Type u} [NormedField K] [IsUltrametricDist K]
  [CharP K p] [Infinite (ResidueRing K)]
variable {n : ℕ} {ι : Type} [Fintype ι] {U : FrameAction.{u} n ι}

/-- Isolation of integral frames, uniform under extension with the given
p-basis of the residue field remaining p-independent. -/
theorem WoundReduction.exists_norm_gap_of_residue_pBasis {w : ι → K} (hw : U.WoundReduction w)
    {z : τ → ResidueRing K}
    (hz : IsPBasis p z) :
    ∃ Δ : ℝ, 1 < Δ ∧
      ∀ {L : Type u} [NormedField L] [IsUltrametricDist L] (f :ContractiveHom K L),
        IsPIndependent p (ResidueRing.map f ∘ z) →
        ∀ g : Unitriangular n L, ‖g‖ ≤ Δ → ‖U.act g (f ∘ w)‖ ≤ 1 → ‖g‖ ≤ 1 := by
  by_contra! bad
  obtain ⟨r, -, hr, hr'⟩ := exists_seq_strictAnti_tendsto (1 : ℝ)
  choose L il iu f hf using fun m => bad _ (hr m)
  choose g hg ha hbad using fun m => (hf m).2
  obtain ⟨g', hg'⟩ := exists_frame_of_tendsto_one g hr' hg
  obtain ⟨m, hm⟩ := (sequence_isolation hw hz f (fun m => (hf m).1) g'
    (fun m => by rw [hg']; exact ha m)).exists
  rw [hg'] at hm
  exact (hbad m).not_ge hm

end Isolation

/-!
## Orthonormal p-bases
-/

section OrthonormalBasis

variable {p : ℕ} [Fact p.Prime]
variable {K L : Type u} [NormedField K] [IsUltrametricDist K] [CharP K p]
  [NormedField L] [IsUltrametricDist L]
variable {σ : Type*} [Finite σ] {b : σ → K}

private theorem isPIndependent_map_residue (hb : IsOrthonormalPBasis p b) (f :ContractiveHom K L)
    (hm : PMonomialBound p (fun i => f (b i)) 1) :
    IsPIndependent p (ResidueRing.map f ∘ fun i => residue (b i)) := by
  let := f.toRingHom.toAlgebra
  have := charP_of_injective_algebraMap (algebraMap K L).injective p
  rw [show ResidueRing.map f ∘ (fun i => residue (b i)) = fun i => residue (f (b i)) from
    funext fun i => (residue_map f (hb.unit i).le).symm]
  exact hm.isPIndependent_residue (fun i => (f.norm_map _).trans (hb.unit i))

variable [Infinite (ResidueRing K)] {n : ℕ} {ι : Type} [Fintype ι]
  {U : FrameAction.{u} n ι} {x : ι → K}

/-- Wound reduction persists if the image of an orthonormal p-basis
retains its p-monomial bound. -/
theorem WoundReduction.map_of_orthonormalPBasis
    (hw : U.WoundReduction x) (hb : IsOrthonormalPBasis p b) (f :ContractiveHom K L)
    (hm : PMonomialBound p (fun i => f (b i)) 1) :
    U.WoundReduction (fun i => f (x i)) :=
  hw.map f hb.residue (isPIndependent_map_residue hb f hm)

/-- A uniform gap for integral frames over extensions preserving the
p-monomial bound of an orthonormal p-basis. -/
theorem WoundReduction.exists_norm_gap (hw : U.WoundReduction x) (hb : IsOrthonormalPBasis p b) :
    ∃ Δ : ℝ, 1 < Δ ∧
      ∀ {L : Type u} [NormedField L] [IsUltrametricDist L] (f :ContractiveHom K L),
        PMonomialBound p (f ∘ b) 1 →
        ∀ g : Unitriangular n L, ‖g‖ ≤ Δ → ‖U.act g (f ∘ x)‖ ≤ 1 → ‖g‖ ≤ 1 := by
  obtain ⟨Δ, h₁, h⟩ := hw.exists_norm_gap_of_residue_pBasis hb.residue
  exact ⟨Δ, h₁, fun f hm => h f (isPIndependent_map_residue hb f hm)⟩

end OrthonormalBasis

/-!
## Exact descent

If the norms of frame ratios can be made arbitrarily close to one,
`WoundReduction.exists_integral_ratio` gives a frame with integral ratio.
We apply descent to a sequence of approximations and compare it with
its left shift. Closure under additive roots modulo the unit ball gives
the required condition on the coarse reduction.
-/

section Descent

open Finset Filter Topology

variable {M : Type u} [NormedField M] [IsUltrametricDist M]

open CoarseReduction


variable (K : Subfield M)

private abbrev consts : ResidueRing M →+* SequenceResidue (fun _ : ℕ => M) :=
  diagonalMap (fun _ => ContractiveHom.id M)

private abbrev rings : ℕ → Subring M := fun _ => K.toSubring

private abbrev near (x : M) := ∃ b ∈ K, ‖x - b‖ ≤ 1

private theorem eventually_near (x : asymptoticBall ((fun _ : ℕ => M))) (a : ResidueRing M)
    (h : quotientMap x - consts a ∈ reducedSubring (rings K)) :
    ∀ᶠ m in atTop, near K (evalAt m x) := by
  obtain ⟨a, rfl⟩ := ResidueRing.mk_surjective a
  rw [consts, diagonalMap_mk, ← map_sub, mem_reducedSubring_iff] at h
  obtain ⟨r, hr, h⟩ := h
  filter_upwards [h] with m hm
  obtain ⟨y, hy, hd⟩ := hm
  rw [map_sub, evalAt_const, sub_right_comm] at hd
  exact ⟨y, hy, by
    rw [← sub_add_cancel (evalAt m x - y) (a : M)]
    exact (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le (hd.trans hr.le) a.norm_le)⟩

private theorem approx_const (x : asymptoticBall ((fun _ : ℕ => M)))
    (hshift : quotientMap x - shift (quotientMap x) ∈ reducedSubring (rings K))
    (h : ∀ᶠ m in atTop, near K (evalAt m x)) :
    ∃ a, quotientMap x - consts a ∈ reducedSubring (rings K) := by
  rw [shift_quotientMap, ← map_sub, mem_reducedSubring_iff] at hshift
  obtain ⟨r, hr, hstep⟩ := hshift
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hstep.and h)
  obtain ⟨b, hb, ha⟩ := (hN N le_rfl).2
  let a : UnitBall M := ⟨_, ha⟩
  refine ⟨ResidueRing.mk a, ?_⟩
  rw [consts, diagonalMap_mk, ← map_sub, mem_reducedSubring_iff]
  refine ⟨r, hr, eventually_atTop.2 ⟨N, ?_⟩⟩
  simp only [map_sub, evalAt_const]
  change ∀ m ≥ N, ∃ y ∈ K, ‖evalAt m x - a - y‖ ≤ r
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
      obtain ⟨_, _, hd⟩ := (hN N le_rfl).1
      exact ⟨b, hb, by simpa [a] using ((norm_nonneg _).trans hd)⟩
  | succ m hm ih =>
      obtain ⟨y, hy, hdy⟩ := ih
      obtain ⟨z, hz, hdz⟩ := (hN m hm).1
      rw [map_sub, evalAt_leftShift] at hdz
      refine ⟨y-z, K.sub_mem hy hz, ?_⟩
      rw [show evalAt (m+1) x - a - (y-z) = (evalAt m x - a - y) -
        (evalAt m x - evalAt (m+1) x - z) by abel]
      exact (norm_sub_bound ..).trans (max_le hdy hdz)

private def inclusion :ContractiveHom K M := ⟨K.subtype, fun _ => le_rfl⟩

private theorem inter (x : ResidueRing M) (h : consts x ∈ reducedSubring (rings K)) :
    x ∈ Set.range (ResidueRing.map (inclusion K)) := by
  obtain ⟨x, rfl⟩ := ResidueRing.mk_surjective x
  rw [consts, diagonalMap_mk, mem_reducedSubring_iff] at h
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨m, y, hy, h⟩ := h.exists
  change ‖(x : M) - y‖ ≤ r at h
  have hy' : ‖y‖ ≤ 1 := by
    rw [← sub_sub_cancel (x : M) y]
    exact (norm_sub_bound ..).trans (max_le x.norm_le (h.trans hr.le))
  let y' : UnitBall K := ⟨⟨y, hy⟩, hy'⟩
  refine ⟨ResidueRing.mk y', ?_⟩
  rw [Reduction.map_mk]
  exact (ResidueRing.mk_eq_mk.mpr (h.trans_lt hr)).symm

variable {p : ℕ} [Fact p.Prime] [CharP M p]
variable {n : ℕ} {ι : Type} [Fintype ι] {U : FrameAction.{u} n ι}

private theorem descend [Infinite (ResidueRing K)] (hc : ClosedUnderAdditiveRoots p K)
    {w : ι → ResidueRing M} (hw : U.WoundStabilizer w) (h : Unitriangular n (SequenceResidue ((fun _ : ℕ => M))))
    (hm : ∀ i, U.act h (consts ∘ w) i ∈ reducedSubring (rings K))
    (hp : h * (Unitriangular.map shift h)⁻¹ ∈ framesOver n (reducedSubring (rings K))) :
    ∃ a : Unitriangular n (ResidueRing M), h * (Unitriangular.map consts a)⁻¹ ∈
        framesOver n (reducedSubring (rings K)) := by
  let f := fun _ : ℕ => inclusion K
  let := (ResidueRing.map (inclusion K)).toAlgebra
  let := (diagonalMap f).toAlgebra
  have : CharP K p := K.subtype.charP K.subtype_injective p
  have := FrameAction.charP_residue K p
  have comm (x : ResidueRing K) : consts (algebraMap (ResidueRing K) (ResidueRing M) x) =
      algebraMap (ResidueRing K) (SequenceResidue ((fun _ : ℕ => M))) x := by
    change consts (ResidueRing.map (inclusion K) x) = diagonalMap f x
    obtain ⟨x, rfl⟩ := ResidueRing.mk_surjective x
    rw [consts, Reduction.map_mk, diagonalMap_mk, diagonalMap_mk]
    rfl
  let B : Subalgebra (ResidueRing K) (SequenceResidue ((fun _ : ℕ => M))) := {
    reducedSubring (rings K) with
    algebraMap_mem' := diagonalMap_mem _ f (fun _ x => (x : K).property)
  }

  let d : DescentDiagram p (ResidueRing K) (ResidueRing M) (SequenceResidue ((fun _ : ℕ => M))) (SequenceResidue ((fun _ : ℕ => M))) := {
    constants := { consts with commutes' := comm }
    source := B
    mem_base_of_mem_source := inter K
    target := B
    left := AlgHom.id _ _
    right := { shift with
      commutes' := by
        intro x
        change shift (algebraMap (ResidueRing K) (SequenceResidue ((fun _ : ℕ => M))) x) = _
        rw [← comm]
        exact shift_diagonalMap _
    }
    agree_constants := fun x => (shift_diagonalMap x).symm
    left_mem := fun _ h => h
    right_mem := shift_mem _
    additive_test := by
      intro τ _ P hP x c hx hp j
      obtain ⟨x, rfl⟩ : ∃ x', quotientMap ∘ x' = x := by
        choose x' h using fun i => quotientMap_surjective (x i)
        exact ⟨_, funext h⟩
      obtain ⟨d, a, b, hd, ha, hb, he⟩ := lift_eval f rfl hP x
      rw [← hb] at hx
      refine approx_const K (x j) (hp j) ?_
      filter_upwards [eventually_near K b c hx] with m hm
      rw [he] at hm
      exact hc d a (fun y hy => hP.anisotropic y (by simpa only [hd, ha] using hy))
        (fun i => evalAt m (x i)) hm j
  }
  exact d.descendsModuloConstants hw (g := h) hp hm

variable {K}

/-- Under additive closure modulo the unit ball, approximating the ratio
of two frames arbitrarily close to norm one suffices for an integral ratio. -/
theorem WoundReduction.exists_integral_ratio (p : ℕ) [Fact p.Prime] [CharP M p]
    [Infinite (ResidueRing K)] (hc : ClosedUnderAdditiveRoots p K)
    {x : ι → M} (hx : ∀ i, x i ∈ K) {g : Unitriangular n M}
    (hw : U.WoundReduction (U.act g x))
    (h : ∀ ε : ℝ, 1 < ε → ∃ a : Unitriangular n K, ‖Unitriangular.map K.subtype a / g‖ ≤ ε) :
    ∃ a : Unitriangular n K, ‖Unitriangular.map K.subtype a / g‖ ≤ 1 := by
  obtain ⟨r, -, hr, hr'⟩ := exists_seq_strictAnti_tendsto (1 : ℝ)
  choose a ha using fun m => h (r m) (hr m)
  obtain ⟨u, hu⟩ := exists_frame_of_tendsto_one (L := ((fun _ : ℕ => M))) _ hr' ha
  have hm := CoarseReduction.act_mem (U := U) (rings K) (fun _ => ContractiveHom.id M) u hw.1 (by
    intro m i
    change U.act (Unitriangular.map (evalAt (L := ((fun _ : ℕ => M))) m) u) (U.act g x) i ∈ K
    rw [hu, U.div_act_act]
    exact U.act_mem K (fun i j => (a m i j).property) hx i)
  have hp : Unitriangular.map quotientMap u * (Unitriangular.map shift
      (Unitriangular.map quotientMap u))⁻¹ ∈ framesOver n (reducedSubring (rings K)) := by
    rw [show Unitriangular.map shift (Unitriangular.map quotientMap u) =
      Unitriangular.map quotientMap (Unitriangular.map leftShift u)
      from Unitriangular.ext fun i j => shift_quotientMap (u i j), ← map_inv, ← map_mul, mem_framesOver]
    intro i j
    rw [Unitriangular.map_apply]
    apply quotientMap_mem
    intro m
    rw [← Unitriangular.map_apply, map_mul, map_inv,
      show Unitriangular.map (evalAt m) (Unitriangular.map leftShift u) =
          Unitriangular.map (evalAt (m+1)) u
        from Unitriangular.ext fun i j => evalAt_leftShift m (u i j),
      hu, hu, ← div_eq_mul_inv, div_div_div_cancel_right, ← map_div]
    exact ((a m / a (m+1)) i j).property
  obtain ⟨c, hc⟩ := descend K hc hw.2 _ hm hp
  obtain ⟨b, hb, hbK⟩ := exists_lift_over_subrings _ _ hc
  have hq : Unitriangular.map quotientMap (b⁻¹ * u) = Unitriangular.map consts c := by
    rw [map_mul, map_inv, hb, mul_inv_rev, inv_inv, inv_mul_cancel_right]
  obtain ⟨m, hm⟩ := (eventually_integral (b⁻¹ * u) (fun i j => by
    rw [← Unitriangular.map_apply, hq, Unitriangular.map_apply]
    exact diagonalMap_mem _ _ (fun _ x => x.norm_le) _)).exists
  obtain ⟨b', hb'⟩ := Unitriangular.exists_map K.subtype (g := Unitriangular.map (evalAt m) b)
    (fun i j => ⟨⟨_, hbK m i j⟩, rfl⟩)
  refine ⟨b'⁻¹ * a m, ?_⟩
  rw [map_mul, map_inv, hb', mul_div_assoc, ← hu, ← map_inv, ← map_mul]
  exact hm

end Descent

end OAI.AlgebraicGeometry.Resolution.Arcs.FrameAction
end
-- <<< OAI.AlgebraicGeometry.Resolution.Arcs.WoundReduction


-- >>> OAI.AlgebraicGeometry.Resolution.Arcs.FrameRatios
section
/-!
# Integral frame ratios and separated embeddings

Let `g` be a unitriangular frame taking data defined over a subfield `H`
to a point with wound reduction. We compare the images of `g` under
contractive embeddings that agree on `H`.

* `norm_frame_ratio_le_one` proves that the ratio is integral when `H` is
  relatively separably closed and its p-generators give an orthonormal
  p-basis of the extension.
* `not_strictAnti_of_frame_gap` rules out a strictly decreasing chain of
  intermediate fields over which distinct branches stay uniformly separated,
  assuming the p-bases induced from `H` have bounds tending to one.

Both results use a gap in the norms of frames that act integrally. We
preserve this gap under a generic perturbation of a p-basis and apply
`BranchDistance.exists_separable_tests` to the perturbed embeddings.
-/

namespace OAI.AlgebraicGeometry.Resolution.Arcs

open OAI.RingTheory.Frobenius OAI.RingTheory OAI.LinearAlgebra
open OAI.Analysis.Nonarchimedean MvTate BranchDistance

universe u

/-!
## Perturbing an orthonormal p-basis

The Gauss variables are p-independent in the residue field. If a forbidden
frame norm occurred for shifts of size approaching one, a frame of that
norm would survive in a metric ultraproduct. At the limit the perturbed
p-basis is an invertible affine transform of the Gauss variables with
p-th power coefficients. It preserves p-orthogonality, so the original
gap for points with wound reduction excludes this norm.
-/

section Perturbation

open Reduction

/-- For a shift `z i ↦ f (z i) + f t * X i`, the Tate algebra embeds
isometrically in a complete field where no frame of norm `δ` takes the
shifted coordinates of `w` into the unit ball. -/
def PerturbationBound {n : ℕ} {ι σ : Type} [Fintype ι]
    {D : Type u} [NormedField D] (U : FrameAction.{u} n ι)
    (w : ι → D) (z : σ → D) (t : D) (δ : ℝ) : Prop :=
  ∀ {M : Type u} [NormedField M] [IsUltrametricDist M] [CompleteSpace M] [IsAlgClosed M]
    (f :ContractiveHom D M) (α :ContractiveHom D (UnitPolydisc σ M)),
    (∀ i, α (z i) = C (f (z i)) + C (f t) * X i) →
    ∃ (N : Type u) (_ : NormedField N) (_ : IsUltrametricDist N) (_ : CompleteSpace N)
      (k :ContractiveHom (UnitPolydisc σ M) N), Isometry k ∧
      ∀ v : Unitriangular n N, ‖U.act v (k.comp α ∘ w)‖ ≤ 1 → ‖v‖ ≠ δ

variable {p : ℕ}

section Gauss

variable {R : Type u} [NormedCommRing R] [IsUltrametricDist R] [NormOneClass R]

private theorem residue_fraction {K : Type u} [NormedField K] [IsUltrametricDist K]
    (k :ContractiveHom R K) (hk : Isometry k) (frac : ∀ x, ∃ a b, x = k a / k b)
    (scale : ∀ b : R, ∃ s : R, ‖s‖ = ‖b‖⁻¹) :
    letI := (ResidueRing.map k).toAlgebra; IsFractionRing (ResidueRing R) (ResidueRing K) := by
  let := (ResidueRing.map k).toAlgebra
  have : FaithfulSMul (ResidueRing R) (ResidueRing K) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (Reduction.map_injective zero_lt_one hk)
  apply IsFractionRing.of_field
  intro x
  obtain ⟨x, hx, rfl⟩ := exists_residue x
  obtain ⟨a, b, e⟩ := frac x
  by_cases hb : k b = 0
  · exact ⟨0, 1, by simp [e, hb]⟩
  obtain ⟨s, hs⟩ := scale b
  have kn := hk.norm_map_of_map_zero (map_zero k)
  have nb : ‖k (b * s)‖ = 1 := by
    rw [map_mul, norm_mul, kn s, hs, ← kn b, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hb)]
  have eqn : x * k (b * s) = k (a * s) := by
    rw [map_mul, e, ← mul_assoc, div_mul_cancel₀ _ hb, map_mul]
  have na : ‖a * s‖ ≤ 1 := by rwa [← kn, ← eqn, norm_mul, nb, mul_one]
  refine ⟨residue (a * s), residue (b * s), ?_⟩
  change residue x = ResidueRing.map k _ / ResidueRing.map k _
  rw [← residue_map k na, ← residue_map k (((kn _).symm.trans nb).le),
    eq_div_iff (residue_ne_zero.mpr nb), ← residue_mul hx nb.le, eqn]

variable {σ : Type} [Finite σ] [Fact p.Prime]

open scoped nonZeroDivisors in
open UniformSpace in
private theorem realize_orth [NormMulClass R] {z : σ → R} (unit : ∀ i, ‖z i‖ ≤ 1)
    (hz : IsPIndependent p (residue ∘ z)) (scale : ∀ b : R, ∃ s : R, ‖s‖ = ‖b‖⁻¹) :
    ∃ (N : Type u) (_ : NormedField N) (_ : IsUltrametricDist N) (_ : CompleteSpace N)
      (k :ContractiveHom R N), Isometry k ∧ PMonomialBound p (k ∘ z) 1 := by
  obtain ⟨K, _, _, f, hf, frac⟩ := exists_normedField_of_valuation (spectrumPoint (.id R)).val
  change ∀ x, ‖f x‖ = ‖x‖ at hf
  let i :ContractiveHom R K := ⟨f, fun x => (hf x).le⟩
  have hi : Isometry i := AddMonoidHomClass.isometry_of_norm i hf
  let := (ResidueRing.map i).toAlgebra
  have := residue_fraction i hi frac scale
  have bound : PMonomialBound p (i ∘ z) 1 := by
    apply pMonomialBound_of_residue
    simp only [Function.comp_apply, residue_map i (unit _)]
    exact hz.localization (ResidueRing R)⁰ (ResidueRing K)
  let j := ContractiveHom.algebraMap K (Completion K)
  exact ⟨Completion K, inferInstance, CompletedClosure.isUltrametricDist K _, inferInstance, j.comp i,
    j.isometry.comp hi,
    bound.map j.toRingHom j.norm_map Completion.denseRange_coe⟩

/-- Gauss extension. -/
private theorem gauss (p : ℕ) [Fact p.Prime]
    (σ : Type) [Finite σ] (M : Type u) [NormedField M] [IsUltrametricDist M] [CharP M p] :
    ∃ (N : Type u) (_ : NormedField N) (_ : IsUltrametricDist N) (_ : CompleteSpace N)
      (k :ContractiveHom (UnitPolydisc σ M) N), Isometry k ∧ PMonomialBound p (k ∘ X) 1 := by
  refine realize_orth norm_X_le ?_ ?_
  · apply IsPIndependent.of_map residueEquiv _ residueEquiv.injective
    have e (i : σ) : residueEquiv (residue (X i : UnitPolydisc σ M)) = MvPolynomial.X i := by
      rw [← coe_XBall, residue_coe]
      exact reductionEquiv_mk_XBall _ _
    simp only [Function.comp_apply, e]
    have h := isPIndependent_field_empty p (Fin.elim0 : Fin 0 → ResidueRing M)
    exact (h.mvPolynomial σ).subfamily Sum.inr Sum.inr_injective
  · intro b
    obtain ⟨d, e⟩ := exists_norm_coeff_mul_weight_eq b
    exact ⟨C (coeff d b)⁻¹, by rw [norm_C, norm_inv, ← e, weight_one, mul_one]⟩

end Gauss

variable {σ ι : Type} [Finite σ] [Fintype ι] {n : ℕ} {D : Type u} [NormedField D]

/-- A frame of forbidden norm acts integrally after a shift. The parameter
`r` is the norm of a p-th root of the scaling factor. -/
private def Obstruction (p : ℕ) (U : FrameAction.{u} n ι) (w : ι → D) (z : σ → D) (δ r : ℝ) : Prop :=
  ∃ (N : Type u) (_ : NormedField N) (_ : IsUltrametricDist N) (_ : CompleteSpace N)
    (f :ContractiveHom D N) (x a : σ → N) (b : N) (v : Unitriangular n N),
    (∀ j, ‖x j‖ = 1) ∧ PMonomialBound p x 1 ∧ (∀ j, ‖a j‖ ≤ 1) ∧ ‖b‖ = r ∧
    (∀ j, f (z j) = a j ^ p + b ^ p * x j) ∧
    ‖U.act v (f ∘ w)‖ ≤ 1 ∧ ‖v‖ = δ

variable [Fact p.Prime] {U : FrameAction.{u} n ι} {w : ι → D} {z : σ → D} {δ : ℝ}

private theorem perturbationBound_of_no_obstruction [CharP D p] (unit : ∀ j, ‖z j‖ = 1)
    (s : D) (h : ¬ Obstruction p U w z δ ‖s‖) :
    PerturbationBound U w z (s ^ p) δ := by
  intro M _ _ _ _ f α e
  have := charP_of_injective_ringHom f.toRingHom.injective p
  obtain ⟨N, _, _, _, k, hk, pBasis⟩ := gauss p σ M
  let c := k.comp C
  choose a ha using fun j => IsAlgClosed.exists_pow_nat_eq (f (z j)) (NeZero.pos p)
  refine ⟨N, inferInstance, inferInstance, inferInstance, k, hk, fun v hv nv => h
    ⟨N, inferInstance, inferInstance, inferInstance, k.comp α, k ∘ X, c ∘ a, c (f s), v,
      ?_, pBasis, ?_, by rw [c.norm_map, f.norm_map], ?_, hv, nv⟩⟩
  · intro j
    rw [Function.comp_apply, hk.norm_map_of_map_zero (map_zero k), norm_X]
    rfl
  · intro j
    rw [Function.comp_apply, c.norm_map]
    apply le_of_pow_le_pow_left₀ (NeZero.ne p) zero_le_one
    rw [one_pow, ← norm_pow, ha, f.norm_map, unit]
  · intro j
    rw [ContractiveHom.comp_apply, e, map_add, map_mul,
      Function.comp_apply, ← map_pow c, ha, ← map_pow c, ← map_pow f]
    rfl

/-- At r = 1 p-orthogonality survives. -/
private theorem affine [IsUltrametricDist D] [CharP D p]
    {x a : σ → D} {b : D} (ux : ∀ j, ‖x j‖ = 1) (pBasis : PMonomialBound p x 1)
    (ha : ∀ j, ‖a j‖ ≤ 1) (hb : ‖b‖ = 1)
    (e : ∀ j, z j = a j ^ p + b ^ p * x j) :
    PMonomialBound p z 1 := by
  refine pMonomialBound_of_residue
    ((pBasis.isPIndependent_residue ux).of_card_eq_of_mem rfl (fun j => ?_))
  have nb : ‖b ^ p‖ = 1 := by rw [norm_pow, hb, one_pow]
  have na : ‖a j ^ p‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha j)
  have e' : residue (x j) = (residue (z j) - residue (a j ^ p)) / residue (b ^ p) := by
    rw [eq_div_iff_mul_eq (residue_ne_zero.mpr nb), e, residue_add na
      (by rw [norm_mul, nb, ux, mul_one]), residue_mul nb.le (ux j).le, add_sub_cancel_left, mul_comm]
  rw [e', residue_pow (ha j), residue_pow hb.le]
  exact div_mem (sub_mem (subset_pField ⟨j, rfl⟩) (pow_mem_pField p _ _)) (pow_mem_pField p _ _)

section Ultrametric

open Filter Topology


variable {N : ℕ → Type u} [∀ i, NormedField (N i)]

private noncomputable def ev (i : ℕ) : Ultraproduct.boundedSubring (hyperfilter ℕ) N →+* N i :=
  (Pi.evalRingHom N i).comp (Subring.subtype _)

private theorem limit (x : Ultraproduct.boundedSubring (hyperfilter ℕ) N) :
    Tendsto (fun i => ‖ev i x‖) (hyperfilter ℕ) (𝓝 ‖Ultraproduct.mk x‖) :=
  (Ultraproduct.Represents.mk x).norm

omit [Fact p.Prime] in
private theorem bound_limit (x : σ → Ultraproduct.boundedSubring (hyperfilter ℕ) N)
    (h : ∀ i, PMonomialBound p (ev i ∘ x) 1) :
    PMonomialBound p (Ultraproduct.mk ∘ x) 1 := by
  intro c e
  obtain ⟨d, rfl⟩ := Ultraproduct.mk_surjective.comp_left c
  simp only [Function.comp_def, ← map_pMonomial, ← map_pSum, ← map_pow, ← map_mul]
  apply le_of_tendsto_of_tendsto (limit _) ((limit _).const_mul 1)
  exact Eventually.of_forall fun i => by
    simp only [map_mul, map_pow, map_pMonomial, map_pSum]
    exact h i (ev i ∘ d) e

private theorem act_limit
    (w : ι → Ultraproduct.boundedSubring (hyperfilter ℕ) N) (v : ∀ i, Unitriangular n (N i))
    (h : ∀ i, ‖U.act (v i) (ev i ∘ w)‖ ≤ 1) (hv : ∀ i, ‖v i‖ = δ) :
    ∃ g, ‖U.act g (Ultraproduct.mk ∘ w)‖ ≤ 1 ∧ ‖g‖ = δ := by
  let g : Unitriangular n (Ultraproduct.boundedSubring (hyperfilter ℕ) N) :=
    ⟨.of fun j k => ⟨fun i => v i j k,
      ⟨_, Eventually.of_forall fun i => Unitriangular.entry_le (hv i).le j k⟩⟩,
      fun j => Subtype.ext (funext fun i => (v i).diag_one j),
      fun e => Subtype.ext (funext fun i => (v i).below_diag_zero e)⟩
  have eval (i) : Unitriangular.map (ev i) g = v i := rfl
  refine ⟨Unitriangular.map Ultraproduct.mk g, ?_, ?_⟩
  · rw [← U.map_act]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j =>
      le_of_tendsto (limit _) (Eventually.of_forall fun i => ?_)
    change ‖(ev i ∘ U.act g w) j‖ ≤ _
    rw [U.map_act, eval]
    exact (norm_le_pi_norm _ j).trans (h i)
  · have td : Tendsto (fun i => ‖v i‖) (hyperfilter ℕ) (𝓝 δ) :=
      tendsto_const_nhds.congr (fun i => (hv i).symm)
    refine tendsto_nhds_unique ?_ td
    simp only [norm_eq_height]
    exact (continuous_height.tendsto _).comp
      (tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k => limit (g j k))

omit [Fact p.Prime] in
private theorem closed : IsClosed {r | Obstruction p U w z δ r} := by
  apply IsSeqClosed.isClosed
  intro s r hs t
  change ∀ i, Obstruction p U w z δ (s i) at hs
  unfold Obstruction at hs
  choose N _ _ _ f x a b v ux pBasis ua nb eqn act nv using hs
  let S := Ultraproduct.boundedSubring (hyperfilter ℕ) N
  let X (j) : S := ⟨fun i => x i j, 1, Eventually.of_forall fun i => (ux i j).le⟩
  let A (j) : S := ⟨fun i => a i j, 1, Eventually.of_forall fun i => ua i j⟩
  have tb : Tendsto (fun i => ‖b i‖) (hyperfilter ℕ) (𝓝 r) :=
    (t.mono_left Nat.hyperfilter_le_atTop).congr (fun i => (nb i).symm)
  let B : S := ⟨b, r + 1, tb.eventually (ge_mem_nhds (lt_add_one r))⟩
  let F (d) : S := ⟨fun i => f i d, Ultraproduct.EventuallyNormBounded.ofFamily f d⟩
  obtain ⟨g, hg, ng⟩ := act_limit (F ∘ w) v act nv
  refine ⟨Ultraproduct (hyperfilter ℕ) N, inferInstance, inferInstance, inferInstance, Ultraproduct.ofFamily (hyperfilter ℕ) f,
    Ultraproduct.mk ∘ X, Ultraproduct.mk ∘ A, Ultraproduct.mk B, g,
    ?_, bound_limit X pBasis, ?_, tendsto_nhds_unique (limit B) tb, ?_, hg, ng⟩
  · exact fun j => tendsto_nhds_unique (limit (X j))
      (tendsto_const_nhds.congr (fun i => (ux i j).symm))
  · exact fun j => le_of_tendsto (limit (A j)) (Eventually.of_forall fun i => ua i j)
  · intro j
    simp only [Function.comp_apply, ← map_pow, ← map_mul, ← map_add]
    exact congrArg Ultraproduct.mk (show F (z j) = _ from Subtype.ext (funext fun i => eqn i j))

end Ultrametric

open Filter Topology in
/-- A shift of an orthonormal p-basis by Gauss variables preserves a gap in
the norms of frames carrying the shifted data to integral coordinates. The
forbidden norm `δ` can be chosen arbitrarily close to one. -/
theorem exists_perturbationBound [IsUltrametricDist D] [CharP D p]
    [CompleteSpace D] [AllRadii D] [Infinite (ResidueRing D)]
    (hz : IsOrthonormalPBasis p z) (hw : U.WoundReduction w) {Δ : ℝ} (hΔ : 1 < Δ) :
    ∃ (t : D) (a δ : ℝ),
      1 < a ∧ a ^ 2 * ‖t‖ < 1 ∧ 1 < δ ∧ δ < Δ ∧ PerturbationBound U w z t δ := by
  obtain ⟨d, hd, isolate⟩ := hw.exists_norm_gap hz
  obtain ⟨δ, lo, hi⟩ := exists_between (lt_min hΔ hd)
  obtain ⟨hi, bound⟩ := lt_min_iff.mp hi
  have avoid : ¬ Obstruction p U w z δ 1 := by
    rintro ⟨N, _, _, _, f, x, a, b, v, ux, pBasis, ua, nb, eqn, act, nv⟩
    have := charP_of_injective_ringHom f.toRingHom.injective p
    exact lo.not_ge (nv.symm.trans_le
      (isolate f (affine ux pBasis ua nb eqn) v (nv.trans_le bound.le) act))
  have ev : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 < r ∧ ¬ Obstruction p U w z δ r :=
    nhdsWithin_le_nhds (inter_mem (lt_mem_nhds zero_lt_one)
      (closed.isOpen_compl.mem_nhds avoid))
  obtain ⟨r, ⟨pos, hr⟩, small⟩ := (ev.and self_mem_nhdsWithin).exists
  obtain ⟨s, rfl⟩ := AllRadii.exists_norm_eq (R := D) r pos
  have near : ∀ᶠ a in 𝓝[>] (1 : ℝ), a ^ 2 * ‖s ^ p‖ < 1 := by
    apply nhdsWithin_le_nhds
    apply (isOpen_lt ((continuous_id'.pow 2).mul continuous_const) continuous_const).mem_nhds
    change (1 : ℝ) ^ 2 * ‖s ^ p‖ < 1
    rw [one_pow, one_mul, norm_pow]
    exact pow_lt_one₀ pos.le small (NeZero.ne p)
  obtain ⟨a, tiny, ha⟩ := (near.and self_mem_nhdsWithin).exists
  exact ⟨s ^ p, a, δ, ha, tiny, lo, hi, perturbationBound_of_no_obstruction hz.unit s hr⟩

end Perturbation

/-!
## Detecting close branches by finitely many separable elements

For a finite separable extension `D / E` over `H`, the minimum distance
from a perturbed frame to a branch varies continuously on the spectrum
of the completed tensor product of `E` and `D` over `H`. The gap makes
the set where this minimum lies below the forbidden norm clopen. Since
it contains the diagonal, agreement on finitely many elements of `E`
separable over `H` suffices to obtain a branch in this set.
-/

open Filter
open scoped OAI.Analysis.Nonarchimedean.Unramified

section Detection

variable {n p : ℕ} {ι σ τ : Type} [Fintype ι]
variable {D : Type u} [NormedField D]

-- Write E for the intermediate field (C is also the constant inclusion).
variable {H E : Type u} [NormedField H] [NormedField E]
  [NormedAlgebra H D] [NormedAlgebra H E] [NormedAlgebra E D]
variable {M : Type u} [NormedField M] [IsUltrametricDist M]

variable (σ H) in
/-- A near branch for compatible perturbations. -/
private def CloseDeformations (g : Unitriangular n D) (Δ : ℝ) (f :ContractiveHom D M) (q :ContractiveHom E M) : Prop :=
  ∃ (α :ContractiveHom D (UnitPolydisc σ M)) (β :ContractiveHom E (UnitPolydisc σ M)),
    (∀ x, constantCoeff (α x) = f x) ∧
    (∀ x, constantCoeff (β x) = q x) ∧
    (∀ x : H, α (algebraMap H D x) = β (algebraMap H E x)) ∧
    ∃ (N : Type u) (_ : NormedField N) (_ : IsUltrametricDist N)
      (k :ContractiveHom (UnitPolydisc σ M) N) (l : Lift D (k.comp β)),
      Isometry k ∧ ‖mapFrame l.hom g / mapFrame (k.comp α) g‖ < Δ

variable {P : Type u} [NormedCommRing P] [IsUltrametricDist P]
variable [Fact p.Prime]

private theorem disc_eq {L : Type u} [NormedField L] [CharP L p] [Finite τ]
    {b : τ → L} (hb : IsPSpanning p b)
    (s t :ContractiveHom L (UnitPolydisc σ P))
    (h : ∀ x, constantCoeff (s x) = constantCoeff (t x))
    (e : ∀ i, s (b i) = t (b i)) (x : L) :
    s x = t x := by
  have : toSeriesHom.comp s.toRingHom = toSeriesHom.comp t.toRingHom :=
    hb.mvPowerSeries_ext h (fun i => congrArg toSeriesHom (e i))
  exact toSeries_injective (DFunLike.congr_fun this x)

omit [NormedAlgebra E D] in
/-- Simultaneous perturbation. -/
private theorem perturb [Finite σ] [Finite τ] [NormOneLeOne P] [CompleteSpace P]
    [CharP H p] [CharP E p] [CharP D p]
    {z : σ → D} (hz : IsOrthonormalPBasis p z) {t : D} {a : ℝ}
    {b : τ → H} (hb : IsPSpanning p b)
    (hE : IsPBasis p (algebraMap H E ∘ b)) (he : PMonomialBound p (algebraMap H E ∘ b) a)
    (ht : a ^ 2 * ‖t‖ < 1)
    (i :ContractiveHom E P) (j :ContractiveHom D P)
    (e : ∀ x : H, i (algebraMap H E x) = j (algebraMap H D x)) :
    ∃ (α :ContractiveHom D (UnitPolydisc σ P)) (β :ContractiveHom E (UnitPolydisc σ P)),
      (∀ x, constantCoeff (α x) = j x) ∧
      (∀ x, constantCoeff (β x) = i x) ∧
      (∀ x : H, α (algebraMap H D x) = β (algebraMap H E x)) ∧
      (∀ k, α (z k) = C (j (z k)) + C (j t) * X k) := by
  have ht' : (1 : ℝ) ^ 2 * ‖t‖ < 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one he.one_le 2)
      (norm_nonneg t)).trans_lt ht
  let Y (k : σ) : UnitPolydisc σ P := C (j (z k)) + C (j t) * X k
  have hY (k) : ‖Y k - C (j (z k))‖ ≤ ‖t‖ * ‖z k‖ := by
    unfold Y
    rw [add_sub_cancel_left, hz.unit]
    refine (norm_mul_le ..).trans ?_
    rw [norm_C]
    exact mul_le_mul (j.norm_le _) (norm_X_le _) (norm_nonneg _) (norm_nonneg _)
  obtain ⟨α, hα, eqα, bd, -⟩ := hz.pBasis.exists_contractive_perturbation_over hz.bound
    (C.comp j) Y hY (norm_nonneg _) ht' constantCoeff (by simp [Y])
  simp only [ContractiveHom.comp_apply, constantCoeff_C] at hα
  rw [one_mul, ContractiveHom.dist_le_iff (norm_nonneg t)] at bd
  let W (k : τ) := α (algebraMap H D (b k))
  have hW (k) : ‖W k - C (i (algebraMap H E (b k)))‖ ≤ ‖t‖ * ‖algebraMap H E (b k)‖ := by
    rw [e, norm_algebraMap', ← norm_algebraMap' D (b k)]
    exact bd _
  obtain ⟨β, hβ, eqβ, -⟩ :=
    hE.exists_contractive_perturbation_over he (C.comp i) W hW (norm_nonneg _) ht
      constantCoeff (by simp [W, hα, e])
  simp only [ContractiveHom.comp_apply, constantCoeff_C] at hβ
  exact ⟨α, β, hα, hβ, disc_eq hb (α.comp (.algebraMap H D)) (β.comp (.algebraMap H E))
    (by simp [hα, hβ, e]) (fun k => (eqβ k).symm), eqα⟩

variable {U : FrameAction.{u} n ι} {y : ι → D} {g : Unitriangular n D} {Δ : ℝ}

omit [IsUltrametricDist M] in
private theorem integral_div (hw : ‖U.act g y‖ ≤ 1)
    (f s :ContractiveHom D M) (e : f ∘ y = s ∘ y) :
    ‖U.act (mapFrame s g / mapFrame f g) (f ∘ U.act g y)‖ ≤ 1 := by
  have map (q :ContractiveHom D M) : q ∘ U.act g y = U.act (mapFrame q g) (q ∘ y) :=
    U.map_act q.toRingHom ..
  rw [map, U.div_act_act, e, ← map]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    (fun k => (s.norm_le _).trans ((norm_le_pi_norm _ k).trans hw))

section Rigidity

variable [IsScalarTower H E D]

variable [Finite τ] [IsUltrametricDist E] [CompleteSpace E] [CharP E p]
  [FiniteDimensional E D] [Algebra.IsSeparable E D]
  {z : σ → D} {b : τ → H} {t : D} {δ : ℝ}
  (hbE : IsPBasis p (algebraMap H E ∘ b))
  (hy : ∀ i, y i ∈ Set.range (algebraMap H D)) (hw : ‖U.act g y‖ ≤ 1)
  (lo : 1 < δ) (hi : δ < Δ) (trap : PerturbationBound U (U.act g y) z t δ)
  (gap : SeparatedBranches E g Δ)

include hbE hy hw lo hi trap gap

/-- A gap between branches excludes the forbidden ratio norm at each point. -/
private theorem gap_excludes_minRatioNorm [CompleteSpace M] [IsAlgClosed M]
    (f :ContractiveHom D M) (q :ContractiveHom E M)
    (α :ContractiveHom D (UnitPolydisc σ M)) (β :ContractiveHom E (UnitPolydisc σ M))
    (af : ∀ x, constantCoeff (α x) = f x) (bq : ∀ x, constantCoeff (β x) = q x)
    (eqn : ∀ x : H, α (algebraMap H D x) = β (algebraMap H E x))
    (shift : ∀ i, α (z i) = C (f (z i)) + C (f t) * X i)
    (d : ℝ) (measure : ∀ {N : Type u} [NormedField N] (k :ContractiveHom (UnitPolydisc σ M) N),
      Isometry k → IsMinRatioNorm g (k.comp α) (k.comp β) d) :
    d ≠ δ ∧
    ((∀ x, f (algebraMap E D x) = q x) → d < δ) ∧
    (d < δ → CloseDeformations σ H g Δ f q) := by
  obtain ⟨N, i1, i2, i3, k, hk, avoid⟩ := @trap M _ _ _ _ f α shift
  letI := i1; letI := i2; letI := i3
  have hm := @measure N i1 k hk
  refine ⟨?_, ?_, ?_⟩
  · -- At the forbidden threshold a lift descends, giving a forbidden frame.
    rintro rfl
    obtain ⟨l, hl⟩ := hm.exists_lift gap hi
    refine avoid _ (integral_div hw (k.comp α) l.hom ?_) hl
    funext i
    obtain ⟨x, ex⟩ := hy i
    change k (α (y i)) = l.hom (y i)
    rw [← ex, eqn, IsScalarTower.algebraMap_apply H E D, l.commutes]
    rfl
  · -- On the diagonal the perturbations agree.
    intro h
    refine (hm.le_one (fun x => congrArg k ?_)).trans_lt lo
    exact disc_eq hbE.spanning (α.comp (.algebraMap E D)) β
      (by simp [af, bq, h]) (by simp [← IsScalarTower.algebraMap_apply, eqn]) x
  · intro hd
    obtain ⟨l, hl⟩ := hm.exists_lift gap (hd.trans hi)
    exact ⟨α, β, af, bq, eqn, N, inferInstance, inferInstance, k, l, hk, hl.trans_lt (hd.trans hi)⟩

variable [IsUltrametricDist H] [CompleteSpace H] [CharP H p]
  [IsUltrametricDist D] [CompleteSpace D] [CharP D p]

/-- Finite separable tests giving a near branch. -/
private theorem detect [Finite σ] (hz : IsOrthonormalPBasis p z) (hb : IsPSpanning p b)
    {a : ℝ} (he : PMonomialBound p (algebraMap H E ∘ b) a) (ht : a ^ 2 * ‖t‖ < 1) :
    ∃ (m : ℕ) (s : Fin m → E), (∀ k, IsSeparable H (s k)) ∧
      ∀ {M : Type u} [NormedField M] [IsUltrametricDist M] [CompleteSpace M] [IsAlgClosed M]
        (f :ContractiveHom D M) (q :ContractiveHom E M),
        (∀ x : H, f (algebraMap H D x) = q (algebraMap H E x)) →
        (∀ k, f (algebraMap E D (s k)) = q (s k)) →
        CloseDeformations σ H g Δ f q := by
  obtain ⟨P, i, j, po⟩ := Tensor.IsPushout.exists_pushout (.algebraMap H E) (.algebraMap H D)
  obtain ⟨α, β, hα, hβ, e, shift⟩ := perturb hz hb hbE he ht i j (DFunLike.congr_fun po.comm)
  obtain ⟨d, cont, meas⟩ := exists_continuous_minRatioNorm g α β
  have step {M : Type u} [NormedField M] [IsUltrametricDist M] [CompleteSpace M] [IsAlgClosed M]
      (k :ContractiveHom P M) :
      d (spectrumPoint k) ≠ δ ∧
      ((∀ x, k (j (algebraMap E D x)) = k (i x)) → d (spectrumPoint k) < δ) ∧
      (d (spectrumPoint k) < δ → CloseDeformations σ H g Δ (k.comp j) (k.comp i)) :=
    gap_excludes_minRatioNorm hbE hy hw lo hi trap gap (k.comp j) (k.comp i)
      ((MvTate.map k).comp α) ((MvTate.map k).comp β)
      (by simp [hα]) (by simp [hβ]) (by simp [e]) (by simp [shift]) _ (meas k)
  have avoid (x : BerkovichSpectrum P) : d x ≠ δ := by
    obtain ⟨_, _, _, _, _, k, rfl⟩ := exists_hom_of_spectrumPoint x
    exact (step k).1
  obtain ⟨m, s, sep, test⟩ := exists_separable_tests p po cont avoid (fun k => (step k).2.1)
  refine ⟨m, s, sep, ?_⟩
  intro M _ _ _ _ f q h eqn
  obtain ⟨k, rfl, rfl⟩ := po.exists_lift q f (ContractiveHom.ext fun x => (h x).symm)
  exact (step k).2.2 (test k eqn)

end Rigidity

private theorem CloseDeformations.bound {f q :ContractiveHom D M} (h : CloseDeformations σ H g Δ f q) :
    ‖mapFrame f g / mapFrame q g‖ ≤ Δ := by
  obtain ⟨α, β, hα, hβ, -, N, _, _, k, l, hk, d⟩ := h
  have e : l.hom = k.comp β := ContractiveHom.ext l.commutes
  rw [e, mapFrame_comp, mapFrame_comp, ← map_div] at d
  have iso (x : Unitriangular n (UnitPolydisc σ M)) : ‖mapFrame k x‖ = ‖x‖ :=
    Unitriangular.norm_map k hk _
  rw [iso] at d
  rw [Unitriangular.norm_div_symm,
    ← show constantCoeff.comp α = f from ContractiveHom.ext hα,
    ← show constantCoeff.comp β = q from ContractiveHom.ext hβ,
    mapFrame_comp, mapFrame_comp, ← map_div]
  exact (Unitriangular.norm_map_le _ _).trans d.le

/-- If we also have agreement and gap over an intermediate field,
recover agreement on the entire second leg. -/
private theorem CloseDeformations.recover [Finite τ]
    {f :ContractiveHom D M} {q :ContractiveHom E M} (h : CloseDeformations σ H g Δ f q)
    {L : Type u} [NormedField L] [NormedAlgebra H L] [CharP L p]
    [NormedAlgebra L E] [NormedAlgebra L D]
    [IsScalarTower H L D] [IsScalarTower H L E] [IsScalarTower L E D]
    {b : τ → H} (hb : IsPSpanning p (algebraMap H L ∘ b)) (gap : SeparatedBranches L g Δ)
    (e : ∀ x : L, f (algebraMap L D x) = q (algebraMap L E x)) (x : E) :
    f (algebraMap E D x) = q x := by
  obtain ⟨α, β, af, bq, eqn, N, _, _, k, l, hk, d⟩ := h
  have ab (y : L) : α (algebraMap L D y) = β (algebraMap L E y) :=
    disc_eq hb (α.comp (.algebraMap L D)) (β.comp (.algebraMap L E))
      (by simp [af, bq, e]) (by simp [← IsScalarTower.algebraMap_apply, eqn]) y
  have el : l.hom = k.comp α := by
    refine gap (fun y => ?_) d
    rw [ContractiveHom.comp_apply, ab, IsScalarTower.algebraMap_apply L E D, l.commutes]
    rfl
  rw [← af, ← bq]
  apply congrArg constantCoeff
  exact hk.injective ((DFunLike.congr_fun el _).symm.trans (l.commutes x))

open IntermediateField in
private theorem repeat_eval {m : ℕ} {s : Fin m → E} (hs : ∀ k, IsSeparable H (s k))
    {Z : Type u} [Field Z] [Algebra H Z] (q : ℕ → E →ₐ[H] Z) :
    ∃ i j, i < j ∧ ∀ k, q i (s k) = q j (s k) := by
  let test (i : ℕ) (k : Fin m) := (q i).domRestrict H⟮s k⟯
  have (k : Fin m) := adjoin.finiteDimensional (hs k).isIntegral
  obtain ⟨i, j, h, eqn⟩ := Finite.exists_ne_map_eq_of_infinite test
  have e (k) : q i (s k) = q j (s k) := by
    have := DFunLike.congr_fun (congr_fun eqn k) (AdjoinSimple.gen H (s k))
    exact this
  rcases h.lt_or_gt with h|h
  · exact ⟨i, j, h, e⟩
  · exact ⟨j, i, h, fun k => (e k).symm⟩

/-- Produce a map moving a chosen element. -/
private theorem mover {Z : Type u} [NormedField Z] [IsUltrametricDist Z] [IsAlgClosed Z]
    (D : Subfield Z) {L : Subfield Z} [Fact (L ≤ D)]
    [Algebra.IsSeparable L D] [CompleteSpace L] {x : D} (hx : (x : Z) ∉ L) :
    ∃ f :ContractiveHom D Z, (∀ y : D, (y : Z) ∈ L → f y = y) ∧ f x ≠ x := by
  by_contra! h
  let i := ContractiveHom.algebraMap L Z
  have e (l : Lift D i) : l.hom x = x :=
    h l.hom (fun y hy => l.commutes ⟨y, hy⟩)
  obtain ⟨y, rfl⟩ := Lift.mem_range_of_agree (fun l l' => (e l).trans (e l').symm)
  exact hx y.property

end Detection

/-! ## Integrality and descending chains of fields -/

/-- Suppose the frame `g` takes data defined over `H` to a point with wound
reduction over `M`. If `H` is relatively separably closed and its p-generators
form an orthonormal p-basis in `M`, any two contractive embeddings of `M`
agreeing on `H` send `g` to frames with integral ratio. -/
theorem norm_frame_ratio_le_one {p n : ℕ} [Fact p.Prime] {ι σ : Type} [Fintype ι] [Finite σ]
    {M : Type u} [NormedField M] [IsUltrametricDist M] [CompleteSpace M] [CharP M p]
    [AllRadii M] [Infinite (ResidueRing M)] {H : Subfield M} [CompleteSpace H]
    (sep : ∀ x : M, IsSeparable H x → x ∈ H)
    {x : σ → H} (hx : IsPSpanning p x) (hxM : IsOrthonormalPBasis p (H.subtype ∘ x))
    {U : FrameAction.{u} n ι} {g : Unitriangular n M} {y : ι → M}
    (hy : ∀ j, y j ∈ H) (hw : U.WoundReduction (U.act g y))
    {T : Type u} [NormedField T] [IsUltrametricDist T] [CompleteSpace T] [IsAlgClosed T]
    (f f' :ContractiveHom M T) (e : ∀ a : H, f a = f' a) :
    ‖mapFrame f g / mapFrame f' g‖ ≤ 1 := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro Δ hΔ
  obtain ⟨t, a, δ, ha, ht, lo, hi, trap⟩ := exists_perturbationBound hxM hw hΔ
  have gap : SeparatedBranches M g Δ := by
    intro _ _ _ _ _ eqn _
    exact ContractiveHom.ext eqn
  obtain ⟨_, s, hs, test⟩ := detect (H := H) (b := x) hxM.pBasis
    (fun i => ⟨⟨y i, hy i⟩, rfl⟩) hw.1 lo hi trap gap hxM hx (hxM.bound.mono ha.le) ht
  exact (test f f' e (fun k => e ⟨s k, sep _ (hs k)⟩)).bound

/-- Suppose each `D / C i` is finite separable and distinct embeddings over
`C i` send `g` to frames separated by the same gap `Δ > 1`. If p-generators
of the common subfield `H` eventually give p-bases with bounds arbitrarily
close to one, the intermediate fields cannot decrease strictly forever. -/
theorem not_strictAnti_of_frame_gap {p n : ℕ} [Fact p.Prime] {ι σ τ : Type}
    [Fintype ι] [Finite σ] [Finite τ]
    {Z : Type u} [NormedField Z] [IsUltrametricDist Z] [CompleteSpace Z]
    [CharP Z p] [IsAlgClosed Z]
    {H D : Subfield Z} (C : ℕ → Subfield Z)
    [∀ i, Fact (H ≤ C i)] [∀ i, Fact (C i ≤ D)]
    [CompleteSpace H] [CompleteSpace D] [∀ i, CompleteSpace (C i)]
    [AllRadii D] [Infinite (ResidueRing D)]
    [∀ i, FiniteDimensional (C i) D] [∀ i, Algebra.IsSeparable (C i) D]
    {z : σ → D} (hz : IsOrthonormalPBasis p z)
    {b : τ → H} (hb : IsPSpanning p b)
    (hbC : ∀ a : ℝ, 1 < a → ∀ᶠ i in atTop,
      IsPBasis p (algebraMap H (C i) ∘ b) ∧ PMonomialBound p (algebraMap H (C i) ∘ b) a)
    {U : FrameAction.{u} n ι} {g : Unitriangular n D} {y : ι → D}
    (hy : ∀ j, (y j : Z) ∈ H) (hw : U.WoundReduction (U.act g y))
    {Δ : ℝ} (hΔ : 1 < Δ)
    (gap : ∀ i, SeparatedBranches (C i) g Δ) : ¬StrictAnti C := by
  intro anti
  obtain ⟨t, a, δ, ha, ht, lo, hi, trap⟩ := exists_perturbationBound hz hw hΔ
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hbC a ha)
  have HC (i) : H ≤ C i := Fact.out
  have CD (i) : C i ≤ D := Fact.out
  have : Fact (H ≤ D) := ⟨(HC k).trans (CD k)⟩
  obtain ⟨_, s, hs, test⟩ := detect (hk k le_rfl).1
    (fun i => ⟨⟨y i, hy i⟩, rfl⟩) hw.1 lo hi trap (gap k) hz hb (hk k le_rfl).2 ht

  -- Choose maps moving one stage and fixing the next.
  have moves (i : ℕ) :
      ∃ (f :ContractiveHom D Z), (∀ x : D, (x : Z) ∈ C (i+1) → f x = x) ∧
        ∃ x : D, (x : Z) ∈ C i ∧ f x ≠ x := by
    obtain ⟨x, hx, hne⟩ := SetLike.exists_of_lt (anti (Nat.lt_succ_self i))
    obtain ⟨f, hf, hmx⟩ := mover D (x := ⟨x, CD i hx⟩) hne
    exact ⟨f, hf, _, hx, hmx⟩
  choose f fixed moved using moves
  have onH (i) (x : H) : f i (algebraMap H D x) = x := fixed i _ (HC _ x.property)
  let q (i) :ContractiveHom (C k) Z := (f i).comp (.algebraMap _ _)
  obtain ⟨i, j, hj, hij, agree⟩ :
      ∃ i j, k ≤ j ∧ i < j ∧ ∀ l, q i (s l) = q j (s l) := by
    let q' (i : ℕ) : C k →ₐ[H] Z := ⟨(q (k+i)).toRingHom, onH _⟩
    obtain ⟨i, j, hij, agree⟩ := repeat_eval hs q'
    exact ⟨k+i, k+j, Nat.le_add_right .., Nat.add_lt_add_left hij k, agree⟩

  -- Agreement on the tests and on C(j+1) forces agreement on C(k).
  have near := test (f i) (q j) (fun x => (onH i x).trans (onH j x).symm) agree
  obtain ⟨x, hx, hne⟩ := moved j
  have hj' := hj.trans (Nat.le_succ _)
  have : Fact (C (j+1) ≤ C k) := ⟨anti.antitone hj'⟩
  have eqn : f i x = f j x :=
    near.recover (hk _ hj').1.spanning (gap (j+1))
      (fun z =>
        (fixed i _ (anti.antitone (Nat.succ_le_succ hij.le) z.property)).trans
        (fixed j _ z.property).symm)
      ⟨x, anti.antitone hj hx⟩
  exact hne (eqn.symm.trans (fixed i x (anti.antitone hij hx)))

end OAI.AlgebraicGeometry.Resolution.Arcs
end
-- <<< OAI.AlgebraicGeometry.Resolution.Arcs.FrameRatios


-- >>> OAI.AlgebraicGeometry.Resolution.Arcs.AlgebraicFrames
section
/-!
# Algebraic frames with integral ratio

For a tuple over a subfield `H` and a frame `g` taking it to wound reduction,
`exists_algebraic_frame` gives a frame algebraic over `H` whose ratio with
`g` is integral. The ambient field and `H` share an orthonormal p-basis.
In an algebraically closed ambient field, `exists_algebraic_frame_of_isAlgClosed`
dispenses with the p-basis hypothesis.

First bound the spectral radii of the entries of the universal frame ratio
in a tensor product. Taking Frobenius powers gives bounds in the projective
seminorm. Projecting one tensor factor and taking Cartier constant terms
gives a frame over the base with ratio of norm at most `ε` for any `ε > 1`.

Apply this approximation over the relative algebraic closure of `H`.
Confinement for additive polynomials and wound reduction improve the bound
to one.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs

open OAI.LinearAlgebra OAI.RingTheory.Frobenius OAI.RingTheory
open OAI.Analysis.Nonarchimedean

universe u

/-! ## Approximation from bounds on the ratios under pairs of embeddings -/

section Approximation

open Filter TensorProduct
open scoped OAI.Analysis.Nonarchimedean.Tensor

variable {p : ℕ} [Fact p.Prime]

private lemma eventually_pow {R : Type u} [SeminormedCommRing R]
    [IsUltrametricDist R] [NormOneClass R] (z : R)
    (h : ∀ {N : Type u} [NormedField N] [IsUltrametricDist N]
      (f :ContractiveHom R N), ‖f z‖ ≤ 1)
    {ε : ℝ} (he : 1 < ε) :
    ∀ᶠ m : ℕ in atTop, ‖z ^ (p ^ m)‖ < ε ^ (p ^ m) := by
  obtain ⟨F, _, _, f, hf, hfz⟩ := BerkovichSpectrum.exists_hom_attaining_spectralRadius z
  have hle : ‖f z‖ ≤ 1 := h ⟨f, hf⟩
  have hlim := tendsto_smoothingFun_comp (normRingSeminorm R)
    (show ‖(1 : R)‖ ≤ 1 from norm_one.le) z
    (pow_right_strictMono₀ (Fact.out : p.Prime).one_lt)
  rw [hfz] at hle
  filter_upwards [(tendsto_order.mp hlim).2 _ (hle.trans_lt he)] with m hm
  change ‖z ^ (p ^ m)‖ ^ (1 / ((p ^ m : ℕ) : ℝ)) < ε at hm
  rw [one_div] at hm
  have := pow_lt_pow_left₀ hm (by positivity) (NeZero.ne (p ^ m))
  rwa [Real.rpow_inv_natCast_pow (norm_nonneg _) (NeZero.ne _)] at this

variable {M : Type u} [NormedField M] [IsUltrametricDist M]
variable {K : Subfield M}
variable {α β : Type*} [Fintype α] [Fintype β]

/-- Finite-control packing of a family of tensor seminorm bounds. -/
private lemma exists_projection (a b : α → β → M) {r : ℝ} (hr : 0 < r)
    (h : ∀ i, ‖∑ j, a i j ⊗ₜ[K] b i j‖ < r) :
    ∃ π : M →ₗ[K] K, π 1 = 1 ∧ ∀ i, ‖∑ j, (π (a i j) : M) * b i j‖ < r := by
  let : NormedAlgebra K M := { norm_smul_le := fun c z => (norm_mul (c : M) z).le }
  choose n u v e huv using fun i => Tensor.exists_sum_tmul_of_norm_lt _ (h i)
  obtain ⟨π, hπ, c⟩ := NormedSpace.exists_retraction_on_finset (Algebra.linearMap K M)
    (show Function.Injective (algebraMap K M) from RingHom.injective _)
    Finset.univ (fun p : Σ i, Fin (n i) => u p.1 p.2)
  refine ⟨π, LinearMap.congr_fun hπ 1, fun i => ?_⟩
  have d := congrArg (fun t => TensorProduct.lid K M (π.rTensor M t)) (e i)
  simp only [map_sum, LinearMap.rTensor_tmul, lid_tmul] at d
  change ‖∑ j, π (a i j) • b i j‖ < r
  rw [d]
  refine Ultrametric.sum_lt hr fun j _ => ?_
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_right (c ⟨i, j⟩ (Finset.mem_univ _)) (norm_nonneg _)).trans_lt
    (huv i j)

open Algebra.TensorProduct in
private lemma eventually_tensor_bound (a b : β → M)
    (h : ∀ {N : Type u} [NormedField N] [IsUltrametricDist N]
      (f g :ContractiveHom M N), Set.EqOn f g K → ‖∑ j, f (a j) * g (b j)‖ ≤ 1)
    {ε : ℝ} (he : 1 < ε) :
    ∀ᶠ m : ℕ in atTop, ‖(∑ j, a j ⊗ₜ[K] b j) ^ (p ^ m)‖ < ε ^ (p ^ m) := by
  let : NormedAlgebra K M := { norm_smul_le := fun c z => (norm_mul (c : M) z).le }
  let l : M →ₐ[K] M ⊗[K] M := includeLeft
  let r : M →ₐ[K] M ⊗[K] M := includeRight
  let L :ContractiveHom M (M ⊗[K] M) := ⟨l.toRingHom,
    fun z => (Tensor.norm_tmul_le K z 1).trans_eq (by rw [norm_one, mul_one])⟩
  let R :ContractiveHom M (M ⊗[K] M) := ⟨r.toRingHom,
    fun z => (Tensor.norm_tmul_le K 1 z).trans_eq (by rw [norm_one, one_mul])⟩
  refine eventually_pow _ ?_ he
  intro N _ _ f
  specialize h (f.comp L) (f.comp R) (fun z hz => congrArg f
    ((l.commutes ⟨z, hz⟩).trans (r.commutes _).symm))
  simp only [ContractiveHom.comp_apply, ← map_mul, ← map_sum] at h
  have eq (x y : M) : L x * R y = x ⊗ₜ[K] y := by
    change x ⊗ₜ[K] (1 : M) * (1 : M) ⊗ₜ[K] y = _
    rw [tmul_mul_tmul, mul_one, one_mul]
  simpa only [eq] using h

variable [CharP M p] {σ : Type*} [Finite σ] {x : σ → M}

private lemma project (hx : CommonPBasis p K x) (a b : α → β → M)
    (h : ∀ i, ∀ {N : Type u} [NormedField N] [IsUltrametricDist N]
      (f g :ContractiveHom M N), Set.EqOn f g K → ‖∑ j, f (a i j) * g (b i j)‖ ≤ 1)
    {ε : ℝ} (he : 1 < ε) :
    ∃ P : M → M, P 0 = 0 ∧ P 1 = 1 ∧ (∀ z, P z ∈ K) ∧
      ∀ i, ‖∑ j, P (a i j) * b i j‖ < ε := by
  classical
  have := (Algebra.TensorProduct.lmul' (S := M) K).toRingHom.domain_nontrivial
  have : CharP (M ⊗[K] M) p := charP_of_injective_algebraMap (algebraMap M _).injective p
  obtain ⟨m, hm⟩ := (eventually_all.mpr fun i => eventually_tensor_bound (p :=
    p) _ _ (h i) he).exists
  simp only [sum_pow_char_pow, Algebra.TensorProduct.tmul_pow] at hm
  obtain ⟨π, hπ, d⟩ := exists_projection _ _ (pow_pos (zero_lt_one.trans he) _) hm
  have pBasis := hx.pow m
  let C z := pBasis.pBasis.coeff z 0
  let P z := C (π (z ^ (p ^ m)))
  have term (u v) : C ((π (u ^ (p ^ m)) : M) * v ^ (p ^ m)) = P u * v := by
    unfold P C
    rw [mul_comm, pBasis.pBasis.coeff_pow_mul, Pi.smul_apply, smul_eq_mul, mul_comm]
  refine ⟨P, by simp [P, C, NeZero.ne], by simp [P, C, hπ, pBasis.pBasis.coeff_one],
    fun z => pBasis.coeff_mem (Subtype.property _) _, fun i => ?_⟩
  by_contra! lt
  apply (d i).not_ge
  refine (pow_le_pow_left₀ (zero_lt_one.trans he).le lt _).trans ?_
  refine le_trans ?_ (pBasis.toIsOrthonormalPBasis.coeff_bound _ 0)
  simp only [← term, C, pBasis.pBasis.coeff_sum, Finset.sum_apply, le_refl]

/-- If all pairs of embeddings over `K` give an integral ratio, then for every
`ε > 1` there is a frame over `K` whose ratio with `g` has norm at most `ε`. -/
theorem exists_approx_frame_of_norm_ratio_le_one {n : ℕ}
    (hx : CommonPBasis p K x) (g : Unitriangular n M)
    (h : ∀ {N : Type u} [NormedField N] [IsUltrametricDist N]
      (f f' :ContractiveHom M N), Set.EqOn f f' K →
      ‖Unitriangular.map f.toRingHom g / Unitriangular.map f'.toRingHom g‖ ≤ 1)
    (ε : ℝ) (he : 1 < ε) :
    ∃ a : Unitriangular n K, ‖Unitriangular.map K.subtype a / g‖ ≤ ε := by
  obtain ⟨P, hz, ho, hK, hP⟩ := project hx (fun i : Fin n × Fin n => g i.1)
    (fun i j => (g⁻¹) j i.2) (by
      intro i _ _ _ f f' eq
      have := Unitriangular.norm_le_one_iff.mp (h f f' eq) i.1 i.2
      rwa [div_eq_mul_inv, ← map_inv, Unitriangular.mul_apply] at this) he
  let g' : Unitriangular n M := {
    toMatrix := g.toMatrix.map P
    diag_one := fun i => by rw [Matrix.map_apply, g.diag_one, ho]
    below_diag_zero := fun hij => by rw [Matrix.map_apply, g.below_diag_zero hij, hz]
  }
  obtain ⟨a, ha⟩ := Unitriangular.exists_subtype (g := g') K fun _ _ => hK _
  refine ⟨a, Unitriangular.norm_le_iff_upper.mpr ⟨he.le, fun i j hij => ?_⟩⟩
  rw [show Unitriangular.map K.subtype a = _ from ha, div_eq_mul_inv, Unitriangular.mul_apply]
  exact (hP (i, j)).le.trans (le_self_pow₀ he.le (by omega))

end Approximation

/-! ## Descent to the relative algebraic closure -/

open OAI.Analysis Reduction

section

private lemma radii_along {D L : Type*} [NormedField D] [NormedField L] [AllRadii D]
    (f :ContractiveHom D L) : AllRadii L where
  exists_norm_eq r h := by
    obtain ⟨z, hz⟩ := AllRadii.exists_norm_eq (R := D) r h
    exact ⟨_, (f.norm_map z).trans hz⟩

private lemma infinite_along {D L : Type*} [NormedField D] [NormedField L]
    [IsUltrametricDist D] [IsUltrametricDist L] [Infinite (ResidueRing D)]
    (f :ContractiveHom D L) : Infinite (ResidueRing L) :=
  Infinite.of_injective (ResidueRing.map f) (RingHom.injective _)

open Polynomial in
private lemma infinite_residue_alg (M : Type*) [NormedField M] [IsUltrametricDist M]
    [IsAlgClosed M] : Infinite (ResidueRing M) := by
  by_contra! h
  let : Fintype (ResidueRing M) := Fintype.ofFinite _
  let q := Fintype.card (ResidueRing M)
  have hq : 1 < q := Fintype.one_lt_card
  have h0 : 0 < q := by omega
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (X ^ q - (X + 1) : M[X]) (by
    intro he
    have := coeff_eq_zero_of_degree_lt (n := q)
      (he.trans_lt (by exact_mod_cast h0))
    simp [coeff_X_pow, coeff_X, hq.ne, coeff_one, h0.ne'] at this)
  simp only [IsRoot.def, eval_sub, eval_pow, eval_X, eval_add, eval_one, sub_eq_zero] at hz
  have hz1 : ‖z‖ ≤ 1 := by
    by_contra! h
    have hlt := pow_lt_pow_right₀ h hq
    rw [pow_one, ← norm_pow, hz] at hlt
    exact hlt.not_ge (Ultrametric.add le_rfl (by rw [norm_one]; exact h.le))
  have : residue z + 1 = residue z := by
    rw [← residue_one, ← residue_add hz1 norm_one.le, ← hz, residue_pow hz1]
    exact FiniteField.pow_card _
  simp at this

variable {M : Type u} [NormedField M]

private abbrev relativeClosure (H : Subfield M) := (algebraicClosure H M).toSubfield

private lemma le_relativeClosure (H : Subfield M) : H ≤ relativeClosure H :=
  fun z hz => (algebraicClosure H M).algebraMap_mem ⟨z, hz⟩

private lemma algebraic_mem_relativeClosure (H : Subfield M) (z : M)
    (hz : IsAlgebraic (relativeClosure H) z) : z ∈ relativeClosure H := by
  have : z ∈ algebraicClosure (algebraicClosure H M) M := mem_algebraicClosure_iff.mpr hz
  rw [algebraicClosure.algebraicClosure_eq_bot, IntermediateField.mem_bot] at this
  obtain ⟨v, rfl⟩ := this
  exact v.property

variable {p n : ℕ} [Fact p.Prime] [IsUltrametricDist M] [CharP M p]
  {σ : Type} [Finite σ] {x : σ → M} {H K : Subfield M}

section
omit [IsUltrametricDist M]

private lemma commonPBasis_generated {D : Type u} [NormedField D]
    (f :ContractiveHom D M) {β : Type} [Finite β] {b : β → D} (hb : IsPSpanning p b)
    (hx : IsOrthonormalPBasis p x) (hbx : Set.range (f ∘ b) ⊆ Set.range x)
    (hH : H = Subfield.closure (Set.range f ∪ Set.range x)) :
    CommonPBasis p H x := by
  have hi := hH.ge
  have mem i := hi (Subfield.subset_closure (Or.inr ⟨i, rfl⟩))
  refine ⟨hx, mem, IsPIndependent.of_map H.subtype hx.pBasis.independent H.subtype_injective, ?_⟩
  let P := pField p (Set.range fun i => (⟨x i, mem i⟩ : H))
  let L := P.map H.subtype
  have xt : Set.range x ⊆ L := Set.range_subset_iff.mpr fun i =>
    Subfield.mem_map.mpr ⟨_, subset_pField ⟨i, rfl⟩, rfl⟩
  have ft : Set.range f ⊆ L := by
    apply Set.range_subset_iff.mpr
    intro z
    obtain ⟨c, rfl⟩ := hb z
    have := Fintype.ofFinite (β → Fin p)
    rw [map_pSum, pSum_eq]
    refine L.sum_mem fun e _ => mul_mem ?_ (pMonomial_mem_subfield (fun j => xt (hbx ⟨j, rfl⟩)) _)
    have h := hi (Subfield.subset_closure (Or.inl ⟨c e, rfl⟩))
    exact Subfield.mem_map.mpr ⟨_, pow_mem_pField _ _ ⟨_, h⟩, rfl⟩
  have le : H ≤ L := hH.le.trans (Subfield.closure_le.mpr (Set.union_subset ft xt))
  refine isPSpanning_iff_pField_eq_top.mpr (top_unique fun z _ => ?_)
  obtain ⟨w, hw, e⟩ := Subfield.mem_map.mp (le z.property)
  exact (show w = z from Subtype.ext e) ▸ hw

private lemma commonPBasis_of_le_relativeClosure (hx : CommonPBasis p H x)
    (hl : H ≤ K) (hu : K ≤ relativeClosure H) : CommonPBasis p K x := by
  let L := K.toIntermediateField (fun z : H => hl z.property)
  have := (le_algebraicClosure_iff H M L).mp hu
  have h : pRank p K ≤ pRank p H := pRank_le_of_isAlgebraic p H L
  exact ⟨hx.toIsOrthonormalPBasis, fun i => hl (hx.mem i),
    IsPIndependent.isPBasis (.of_map K.subtype hx.pBasis.independent K.subtype_injective)
      (h.trans_eq hx.subfieldBasis.pRank_eq)⟩
end

private lemma orthonormalPBasis_empty [IsAlgClosed M] (x : Empty → M) :
    IsOrthonormalPBasis p x := by
  refine ⟨⟨isPIndependent_field_empty _ _, ?_⟩,
    pMonomialBound_of_residue (isPIndependent_field_empty _ _), fun i => nomatch i⟩
  refine isPSpanning_iff_pField_eq_top.mpr (top_unique fun z _ => ?_)
  obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (NeZero.pos p)
  exact pow_mem_pField _ _ _

variable [CompleteSpace M]
  {ι : Type} [Fintype ι] {U : FrameAction n ι} {y : ι → M} {g : Unitriangular n M}

private lemma ratio_bound [AllRadii K] [Infinite (ResidueRing K)]
    (hx : CommonPBasis p K x)
    (hK : ∀ z : M, IsAlgebraic K z → z ∈ K)
    (hy : ∀ i, y i ∈ K) (hg : U.WoundReduction (U.act g y))
    {N : Type u} [NormedField N] [IsUltrametricDist N]
    (f f' :ContractiveHom M N) (hf : Set.EqOn f f' K) :
      ‖Unitriangular.map f.toRingHom g / Unitriangular.map f'.toRingHom g‖ ≤ 1 := by
  let L := K.topologicalClosure
  have le : K ≤ L := K.le_topologicalClosure
  let inclusion := (ContractiveHom.subtype K).codRestrict L (fun z => le z.property)
  have : CompleteSpace L := K.isClosed_topologicalClosure.completeSpace_coe
  have := radii_along (ContractiveHom.subtype K)
  have := infinite_along (ContractiveHom.subtype K)
  let x' : σ → L := fun j => ⟨x j, le (hx.mem j)⟩
  have hd : DenseRange inclusion := (denseRange_inclusion_iff (s := (K : Set M))
    (t := (L : Set M)) le).mpr (fun _ => id)
  have op : IsPSpanning p x' := hx.subfieldBasis.spanning.map_of_denseRange inclusion.toRingHom hd
  obtain ⟨z, hz⟩ := AllRadii.exists_norm_eq (R := M) 2 zero_lt_two
  have sep : ∀ t : M, IsSeparable L t → t ∈ L :=
    CompletedClosure.mem_closure_of_isSeparable ⟨z, hz.symm ▸ one_lt_two⟩ K hK
  have hfL : Set.EqOn f f' L := hf.closure f.continuous f'.continuous
  obtain ⟨T, _, _, _, _, _, _⟩ := CompletedClosure.exists_dense_isAlgClosed N
  let j := ContractiveHom.algebraMap N T
  rw [← Unitriangular.norm_map j j.isometry, map_div]
  exact norm_frame_ratio_le_one sep op hx.toIsOrthonormalPBasis (fun i => le (hy i)) hg
    (j.comp f) (j.comp f') (fun a => congrArg j (hfL a.property))

/-- Over the relative algebraic closure, a common p-basis and additive confinement
turn approximate frames into a frame with integral ratio. -/
private lemma exists_relative_frame [AllRadii (relativeClosure H)]
    [Infinite (ResidueRing (relativeClosure H))]
    (hx : CommonPBasis p (relativeClosure H) x) (hc : Confined.{u, 0} p (relativeClosure H))
    (hy : ∀ i, y i ∈ H) (hg : U.WoundReduction (U.act g y)) :
    ∃ g' : Unitriangular n M, ‖g' / g‖ ≤ 1 ∧ ∀ i j, IsAlgebraic H (g' i j) := by
  have hy' i := le_relativeClosure H (hy i)
  have near := exists_approx_frame_of_norm_ratio_le_one hx g
    (ratio_bound hx (algebraic_mem_relativeClosure H) hy' hg)
  have hac : UnipotentDescent.ClosedUnderAdditiveRoots p (relativeClosure H) :=
    fun d => hx.approx_of_additive hc d
  obtain ⟨a, ha⟩ := hg.exists_integral_ratio p hac hy' near
  exact ⟨_, ha, fun i j => mem_algebraicClosure_iff.mp (a i j).property⟩

end

/-- Over a spherically complete field `D`, suppose that the generators `x`
of `H` contain p-generators of `D` and form an orthonormal p-basis of the
ambient field. If `g` carries data over `H` to a point with wound reduction,
there is a frame algebraic over `H` whose ratio with `g` is integral. -/
theorem exists_algebraic_frame {p n : ℕ} [Fact p.Prime]
    {D M : Type u}
    [NormedField D] [IsUltrametricDist D] [SphericallyComplete D]
    [AllRadii D] [Infinite (ResidueRing D)]
    [NormedField M] [IsUltrametricDist M] [CompleteSpace M] [CharP M p]
    (f :ContractiveHom D M)
    {β : Type} [Finite β] {b : β → D} (hb : IsPSpanning p b)
    {σ : Type} [Finite σ] {x : σ → M} (hx : IsOrthonormalPBasis p x)
    (hbx : Set.range (f ∘ b) ⊆ Set.range x)
    {H : Subfield M} (hH : H = Subfield.closure (Set.range f ∪ Set.range x))
    {ι : Type} [Fintype ι] {U : FrameAction n ι}
    {y : ι → M} (hy : ∀ i, y i ∈ H)
    {g : Unitriangular n M} (hg : U.WoundReduction (U.act g y)) :
    ∃ g' : Unitriangular n M, ‖g' / g‖ ≤ 1 ∧ ∀ i j, IsAlgebraic H (g' i j) := by
  have hm := commonPBasis_generated f hb hx hbx hH
  let K := relativeClosure H
  have le : H ≤ K := le_relativeClosure H
  have d : Set.range f ⊆ K := fun _ h => le (hH.ge (Subfield.subset_closure (Or.inl h)))
  let F := f.codRestrict K (fun z => d ⟨z, rfl⟩)
  have := radii_along F
  have := infinite_along F
  refine exists_relative_frame (commonPBasis_of_le_relativeClosure hm le le_rfl) ?_ hy hg
  let := f.toNormedAlgebra
  have : CharP D p := f.toRingHom.charP f.injective p
  change Confined p K
  refine confined_of_spanning (D := D) d hb (fun j => le (hm.mem j)) ?_
  intro L hD hL hmem
  have h : H ≤ L := hH.le.trans (Subfield.closure_le.mpr
    (Set.union_subset hD (Set.range_subset_iff.mpr hmem)))
  exact (commonPBasis_of_le_relativeClosure hm h hL).subfieldBasis.spanning

/-- If the ambient field is algebraically closed, the same integral
approximation by a frame algebraic over `H` holds without a p-basis hypothesis. -/
theorem exists_algebraic_frame_of_isAlgClosed (p : ℕ) {n : ℕ} [Fact p.Prime]
    {M : Type u}
    [NormedField M] [IsUltrametricDist M] [CompleteSpace M] [CharP M p] [IsAlgClosed M]
    {H : Subfield M} [AllRadii H]
    {ι : Type} [Fintype ι] {U : FrameAction n ι}
    {y : ι → M} (hy : ∀ i, y i ∈ H)
    {g : Unitriangular n M} (hg : U.WoundReduction (U.act g y)) :
    ∃ g' : Unitriangular n M, ‖g' / g‖ ≤ 1 ∧ ∀ i j, IsAlgebraic H (g' i j) := by
  have : IsAlgClosed (relativeClosure H) :=
    IsAlgClosure.isAlgClosed H (K := algebraicClosure H M)
  have := radii_along ((Nonarchimedean.ContractiveHom.subtype H).codRestrict (relativeClosure H)
    (fun z => le_relativeClosure H z.property))
  have := infinite_residue_alg (relativeClosure H)
  exact exists_relative_frame ⟨orthonormalPBasis_empty (Empty.elim : Empty → M),
    (fun i => nomatch i), (orthonormalPBasis_empty _).pBasis⟩
    (confined_of_isAlgClosed p _) hy hg

end OAI.AlgebraicGeometry.Resolution.Arcs
end
-- <<< OAI.AlgebraicGeometry.Resolution.Arcs.AlgebraicFrames


-- >>> OAI.RingTheory.AdditiveSubstitution.FormalSeries
section
/-!
# Twisted additive substitutions on formal power series

The distinguished series `y` satisfies `c(y) = X ^ q`. The preimage of the
polynomial subring under the twisted substitution is generated by `X`, `y` and constants.
-/

section

noncomputable section
open PowerSeries

namespace OAI.RingTheory
namespace AdditiveSubstitution

open OAI.RingTheory.PowerSeries

variable {p : ℕ} {K L : Type*} [Field K] [Field L]

/-! ### Helpers: coefficientwise projections on series -/

private theorem exists_scalar_projection (φ : K →+* L) :
    ∃ P : L →+ K, P 1 = 1 ∧ ∀ x y, P (φ x * y) = x * P y := by
  let := φ.toAlgebra
  obtain ⟨P, hP⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  exact ⟨P.toAddMonoidHom, hP, fun x y => P.map_smul x y⟩

def coeffProjection (P : L →+ K) : L⟦X⟧ →+ K⟦X⟧ where
  toFun f := PowerSeries.mk fun n => P (coeff n f)
  map_zero' := by ext; simp
  map_add' f g := by ext; simp

theorem coeff_coeffProjection (P : L →+ K) (f : L⟦X⟧) (n : ℕ) :
    coeff n (coeffProjection P f) = P (coeff n f) :=
  coeff_mk n (fun i => P (coeff i f))

theorem coeffProjection_C (P : L →+ K) (a : L) : coeffProjection P (C a) = C (P a) := by
  ext n
  rw [coeff_coeffProjection, coeff_C, coeff_C]
  split <;> simp

theorem coeffProjection_map_mul {P : L →+ K} {φ : K →+* L}
    (h : ∀ x y, P (φ x * y) = x * P y) (f : K⟦X⟧) (g : L⟦X⟧) :
    coeffProjection P (PowerSeries.map φ f * g) = f * coeffProjection P g := by
  ext
  simp only [coeff_coeffProjection, coeff_mul, map_sum, coeff_map, h]

private theorem coeffProjection_reparam {P : L →+ K} {φ : K →+* L}
    (h : ∀ x y, P (φ x * y) = x * P y)
    (f : L⟦X⟧) {x : K⟦X⟧} (hx : constantCoeff x = 0) :
    coeffProjection P (reparam (PowerSeries.map φ x) f) = reparam x (coeffProjection P f) := by
  ext n
  rw [coeff_coeffProjection, coeff_reparam (by simp [hx]), map_sum, coeff_reparam hx]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_coeffProjection, mul_comm (coeff i f), ← map_pow, coeff_map, h, mul_comm]

/-! ### The twisted action -/

variable (A B : AdditiveSubstitution p K)

theorem isUnit_linear : IsUnit (coeff 1 (A.cover : K⟦X⟧)) := by
  rw [Polynomial.coeff_coe, isUnit_iff_ne_zero]
  exact A.linear_ne_zero

theorem constantCoeff_cover [NeZero p] : constantCoeff (A.cover : K⟦X⟧) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, A.isAdditive.coeff_zero]

/-- Distinguished substitution series, satisfying `c(y)=X^q`. -/
def coordinate : K⟦X⟧ := reparam (X ^ p ^ A.twist) (compInverse A.cover)

@[simp] theorem constantCoeff_coordinate : constantCoeff A.coordinate = 0 := by
  simp [coordinate]

variable [Fact p.Prime] [CharP K p]

/-- The twisted substitution raises coefficients to qth powers
and substitutes c for X. -/
def twistedMap : K⟦X⟧ →+* K⟦X⟧ :=
  (reparam A.cover).comp (PowerSeries.map (iterateFrobenius K p A.twist))

theorem twistedMap_apply (f : K⟦X⟧) :
    A.twistedMap f = reparam A.cover (PowerSeries.map (iterateFrobenius K p A.twist) f) := rfl

theorem twistedMap_injective : Function.Injective A.twistedMap :=
  (reparam_injective A.constantCoeff_cover A.isUnit_linear).comp
    (PowerSeries.map_injective _ (RingHom.injective _))

@[simp] theorem twistedMap_C (a : K) : A.twistedMap (C a) = C (a ^ p ^ A.twist) := by
  rw [twistedMap_apply, PowerSeries.map_C, reparam_C, iterateFrobenius_def]

@[simp] theorem twistedMap_X : A.twistedMap X = A.cover := by
  rw [twistedMap_apply, PowerSeries.map_X, reparam_X A.constantCoeff_cover]

@[simp] theorem constantCoeff_twistedMap (f : K⟦X⟧) :
    constantCoeff (A.twistedMap f) = constantCoeff f ^ p ^ A.twist := by
  simp [twistedMap_apply, iterateFrobenius_def]

theorem map_frob_coordinate : PowerSeries.map (iterateFrobenius K p A.twist) A.coordinate =
    (compInverse (A.cover : K⟦X⟧)) ^ p ^ A.twist := by
  rw [coordinate, map_reparam _ (by simp [zero_pow A.q_ne_zero]), map_pow,
      PowerSeries.map_X, reparam_map_iterateFrobenius]

@[simp] theorem twistedMap_coordinate : A.twistedMap A.coordinate = X ^ p ^ A.twist := by
  rw [twistedMap_apply, map_frob_coordinate, map_pow,
    reparam_compInverse_left A.constantCoeff_cover A.isUnit_linear]

@[simp] theorem twistedMap_reparam_coordinate (f : K⟦X⟧) :
    A.twistedMap (reparam A.coordinate f) = f ^ p ^ A.twist := by
  rw [twistedMap_apply, map_reparam _ A.constantCoeff_coordinate, reparam_reparam _ (by simp),
      ← twistedMap_apply, twistedMap_coordinate, reparam_map_iterateFrobenius]

theorem reparam_coordinate_injective : Function.Injective (reparam A.coordinate) := by
  intro f g h
  have hq := congrArg A.twistedMap h
  rw [twistedMap_reparam_coordinate, twistedMap_reparam_coordinate] at hq
  rw [← reparam_map_iterateFrobenius, ← reparam_map_iterateFrobenius _ _ g] at hq
  exact PowerSeries.map_injective _ (RingHom.injective _) (reparam_X_pow_injective A.q_ne_zero hq)

theorem reparam_coordinate_cover : reparam A.coordinate A.cover = X ^ p ^ A.twist := by
  apply A.twistedMap_injective
  rw [twistedMap_reparam_coordinate, map_pow, twistedMap_X]

theorem eval₂_coordinate_cover : A.cover.eval₂ C A.coordinate = X ^ p ^ A.twist :=
  (reparam_coe A.constantCoeff_coordinate A.cover).symm.trans A.reparam_coordinate_cover

@[simp] theorem twistedMap_id (f : K⟦X⟧) : (id p K).twistedMap f = f := by
  simp [twistedMap_apply]

@[simp] theorem coordinate_id : (id p K).coordinate = X := by
  simpa only [twistedMap_id, twist_id, pow_zero, pow_one] using (id p K).twistedMap_coordinate

theorem twistedMap_coe (f : Polynomial K) :
    A.twistedMap f = ((f.map (iterateFrobenius K p A.twist)).comp A.cover : K⟦X⟧) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg, Polynomial.add_comp]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [Polynomial.mul_comp, Polynomial.pow_comp, iterateFrobenius_def]

theorem twistedMap_trans (f : K⟦X⟧) :
    (A.trans B).twistedMap f = B.twistedMap (A.twistedMap f) := by
  suffices (A.trans B).twistedMap = B.twistedMap.comp A.twistedMap from DFunLike.congr_fun this f
  apply hom_ext_of_constantCoeff
  · rw [twistedMap_X, constantCoeff_cover]
  · intro a; rw [twistedMap_C, RingHom.comp_apply, twistedMap_C, twistedMap_C, twist_trans, pow_add, pow_mul]
  · simp [twistedMap_coe, cover_trans]

theorem coordinate_trans : (A.trans B).coordinate = reparam A.coordinate B.coordinate := by
  apply (A.trans B).twistedMap_injective
  rw [twistedMap_coordinate, twistedMap_trans, twistedMap_reparam_coordinate, map_pow, twistedMap_coordinate,
      twist_trans, add_comm, pow_add, pow_mul]

theorem map_twistedMap [CharP L p] (φ : K →+* L) (f : K⟦X⟧) :
    PowerSeries.map φ (A.twistedMap f) = (A.map φ).twistedMap (PowerSeries.map φ f) := by
  suffices (PowerSeries.map φ).comp A.twistedMap = (A.map φ).twistedMap.comp (PowerSeries.map φ)
    from DFunLike.congr_fun this f
  apply hom_ext_of_constantCoeff
  · rw [RingHom.comp_apply, constantCoeff_map_series, twistedMap_X, constantCoeff_cover, map_zero]
  · simp
  · rw [RingHom.comp_apply, RingHom.comp_apply, twistedMap_X, PowerSeries.map_X, twistedMap_X, cover_map]
    ext
    rw [coeff_map, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_map]

theorem map_coordinate [CharP L p] (φ : K →+* L) :
    PowerSeries.map φ A.coordinate = (A.map φ).coordinate := by
  apply (A.map φ).twistedMap_injective
  rw [twistedMap_coordinate, ← map_twistedMap, twistedMap_coordinate, map_pow, PowerSeries.map_X, twist_map]

/-! ### Series becoming polynomial after substitution -/

/-- The ring of series becoming polynomial after the substitution. Equivalently,
the subring generated by constants, X and y (see `AdditiveSubstitution.polynomialSubring_le`). -/
def polynomialSubring : Subring K⟦X⟧ :=
  PowerSeries.polynomialSubring.comap A.twistedMap

theorem mem_polynomialSubring_iff (f : K⟦X⟧) :
    f ∈ A.polynomialSubring ↔ IsPolynomial (A.twistedMap f) := .rfl

theorem C_mem_polynomialSubring (a : K) : C a ∈ A.polynomialSubring := by
  rw [mem_polynomialSubring_iff, twistedMap_C]
  exact isPolynomial_C _

theorem X_mem_polynomialSubring : X ∈ A.polynomialSubring := by
  rw [mem_polynomialSubring_iff, twistedMap_X]
  exact isPolynomial_coe _

theorem coordinate_mem_polynomialSubring : A.coordinate ∈ A.polynomialSubring := by
  rw [mem_polynomialSubring_iff, twistedMap_coordinate]
  exact isPolynomial_X.pow _

theorem mem_polynomialSubring {f : K⟦X⟧} (hf : IsPolynomial f) : f ∈ A.polynomialSubring :=
  PowerSeries.polynomialSubring_le A.C_mem_polynomialSubring A.X_mem_polynomialSubring hf

@[simp] theorem polynomialSubring_id : (id p K).polynomialSubring = PowerSeries.polynomialSubring := by
  ext f
  rw [mem_polynomialSubring_iff, twistedMap_id]; rfl

theorem polynomialSubring_le_trans : A.polynomialSubring ≤ (A.trans B).polynomialSubring := by
  intro f hf
  rw [mem_polynomialSubring_iff, twistedMap_trans, ← mem_polynomialSubring_iff]
  exact B.mem_polynomialSubring ((A.mem_polynomialSubring_iff _).mp hf)

theorem reparam_coordinate_mem_trans_iff (f : K⟦X⟧) :
    reparam A.coordinate f ∈ (A.trans B).polynomialSubring ↔ f ∈ B.polynomialSubring := by
  rw [mem_polynomialSubring_iff, twistedMap_trans, twistedMap_reparam_coordinate, map_pow,
    ← reparam_map_iterateFrobenius, isPolynomial_reparam_X_pow A.q_ne_zero,
    isPolynomial_map_iff (RingHom.injective _), mem_polynomialSubring_iff]

theorem reparam_coordinate_mem_polynomialSubring_iff (f : K⟦X⟧) :
    reparam A.coordinate f ∈ A.polynomialSubring ↔ IsPolynomial f := by
  simpa only [trans_id, polynomialSubring_id, PowerSeries.mem_polynomialSubring] using
    A.reparam_coordinate_mem_trans_iff (id p K) f

theorem map_mem_polynomialSubring_iff [CharP L p] (φ : K →+* L) (f : K⟦X⟧) :
    PowerSeries.map φ f ∈ (A.map φ).polynomialSubring ↔ f ∈ A.polynomialSubring := by
  rw [mem_polynomialSubring_iff, mem_polynomialSubring_iff, ← map_twistedMap,
    isPolynomial_map_iff (RingHom.injective _)]

/-! ### Semilinear projection

If P is a semilinear splitting of q-power on K, send f to
π(f)=P(f(compInverse c)) (acting on coefficients). Then π is a semilinear
splitting of α. It sends polynomials into K[X,y], since K[X] itself is
generated over K by α(X)=c(X), α(y)=X^q.
This also proves that any series becoming polynomial after the substitution is in
K[X,y].
-/

/-- Series projection built from a scalar projection. -/
def projection (P : K →+ K) : K⟦X⟧ →+ K⟦X⟧ :=
  (coeffProjection P).comp (reparam (compInverse A.cover)).toAddMonoidHom

variable {P : K →+ K}

section
omit [Fact p.Prime] [CharP K p]

theorem projection_apply (f : K⟦X⟧) :
    A.projection P f = coeffProjection P (reparam (compInverse A.cover) f) :=
  rfl

theorem projection_C (a : K) : A.projection P (C a) = C (P a) := by
  rw [projection_apply, reparam_C, coeffProjection_C]

theorem constantCoeff_projection (f : K⟦X⟧) :
    constantCoeff (A.projection P f) = P (constantCoeff f) := by
  simp only [projection_apply, ← coeff_zero_eq_constantCoeff, coeff_coeffProjection]
  rw [coeff_zero_eq_constantCoeff, constantCoeff_reparam]

theorem projection_one (hP : P 1 = 1) : A.projection P 1 = 1 := by
  simpa [hP] using A.projection_C (P := P) 1

end

section

variable (hP : ∀ x y, P (iterateFrobenius K p A.twist x * y) = x * P y)
include hP

theorem projection_twistedMap_mul (f g : K⟦X⟧) :
    A.projection P (A.twistedMap f * g) = f * A.projection P g := by
  rw [projection_apply, projection_apply, map_mul, twistedMap_apply,
      reparam_compInverse_leftInverse A.constantCoeff_cover A.isUnit_linear, coeffProjection_map_mul hP]

theorem projection_twistedMap (hP1 : P 1 = 1) (f : K⟦X⟧) : A.projection P (A.twistedMap f) = f := by
  simpa only [projection_one A hP1, mul_one] using A.projection_twistedMap_mul hP f 1

theorem projection_reparam (f : K⟦X⟧) :
    A.projection P (reparam (X ^ p ^ A.twist) f) = reparam A.coordinate (coeffProjection P f) := by
  rw [projection_apply, reparam_reparam _ (by simp [zero_pow A.q_ne_zero]), map_pow,
      reparam_X (constantCoeff_compInverse _), ← map_frob_coordinate,
        coeffProjection_reparam hP _ A.constantCoeff_coordinate]

private theorem projection_mem_of_polynomialSubring {S : Subring K⟦X⟧}
    (hC : ∀ a, C a ∈ S) (hX : X ∈ S) (hY : A.coordinate ∈ S)
    {f : K⟦X⟧} (hf : IsPolynomial f) : A.projection P f ∈ S := by
  have hα : A.twistedMap X = A.cover.eval₂ C X := by
    rw [A.twistedMap_X]
    change _ = Polynomial.aeval X A.cover
    rw [← reparam_coe constantCoeff_X, reparam_id, RingHom.id_apply]
  obtain ⟨T, tx, tc, ht⟩ := A.exists_project_mem C X A.coordinate A.twistedMap (A.projection P)
    hα A.twistedMap_coordinate (A.projection_twistedMap_mul hP) ⊤ (fun _ => trivial) (by trivial) S
    (fun _ _ => by rw [projection_C]; exact hC _) hX hY
  exact ht _ (PowerSeries.polynomialSubring_le (fun _ => tc _ (by trivial)) tx hf)

end

theorem polynomialSubring_le {S : Subring K⟦X⟧} (hC : ∀ a, C a ∈ S) (hX : X ∈ S)
    (hY : A.coordinate ∈ S) : A.polynomialSubring ≤ S := by
  obtain ⟨P, h1, h⟩ := exists_scalar_projection (iterateFrobenius K p A.twist)
  intro f hf
  rw [← A.projection_twistedMap h h1 f]
  exact A.projection_mem_of_polynomialSubring h hC hX hY ((A.mem_polynomialSubring_iff _).mp hf)

/-- Semilinear projection along a substitution. It sends polynomials to substitution polynomials,
and sends series in X^q to series in y. -/
theorem exists_projection : ∃ π : K⟦X⟧ →+ K⟦X⟧,
    π 1 = 1 ∧
    (∀ f g, π (A.twistedMap f * g) = f * π g) ∧
    (∀ f, IsPolynomial f → π f ∈ A.polynomialSubring) ∧
    (∀ f, π (reparam (X ^ p ^ A.twist) f) ∈ (reparam A.coordinate).range) ∧
    (∀ f, constantCoeff f = 0 → constantCoeff (π f) = 0) := by
  obtain ⟨P, h1, h⟩ := exists_scalar_projection (iterateFrobenius K p A.twist)
  exact ⟨A.projection P, A.projection_one h1, A.projection_twistedMap_mul h,
    fun _ => A.projection_mem_of_polynomialSubring h A.C_mem_polynomialSubring
      A.X_mem_polynomialSubring A.coordinate_mem_polynomialSubring,
    fun f => ⟨_, (A.projection_reparam h f).symm⟩,
    fun f hf => by rw [constantCoeff_projection, hf, map_zero]⟩

end AdditiveSubstitution

end OAI.RingTheory
end
-- <<< OAI.RingTheory.AdditiveSubstitution.FormalSeries

-- >>> OAI.AlgebraicGeometry.Resolution.Arcs.Decimation
section
/-!
# Decimation of unitriangular power series

For a unitriangular matrix `v` of formal series with `v(0) = 1`, suppose
`v(X)⁻¹ v(X + Y)` is polynomial in `X`. In characteristic `p`, there are
arbitrarily long gaps in the coefficients just before multiples of
sufficiently large powers `q` of `p`. Taking every `q`th coefficient gives
a formal homomorphism from the additive group. Its expansion by `X ↦ X^q`
times the truncation modulo `X^q` recovers `v`.

The companion modules `JetCancellation` and `PolynomialFactors` use
this splitting and the degree bounds below to construct polynomial
factors after additive substitutions.
-/

section

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs.Decimation

open PowerSeries OAI.RingTheory.PowerSeries
open OAI.RingTheory OAI.RingTheory.Frobenius
open OAI.LinearAlgebra

universe u

section

variable {n : ℕ} {R : Type*} [CommRing R]

/-- A unitriangular series such that v(X)⁻¹ v(X+S) is polynomial in X. -/
def PolynomialTranslationRatio (v : Unitriangular n R⟦X⟧) : Prop :=
  ∀ i j, IsPolynomial (((Unitriangular.map (map C) v)⁻¹ * Unitriangular.map translate v) i j)

/-- A unitriangular series such that v(X+S) = v(X)v(S). -/
def FormalAdditiveHom (v : Unitriangular n R⟦X⟧) : Prop :=
  Unitriangular.map translate v = Unitriangular.map (map C) v * Unitriangular.map C v

theorem FormalAdditiveHom.polynomialTranslationRatio {v : Unitriangular n R⟦X⟧}
    (h : FormalAdditiveHom v) : PolynomialTranslationRatio v := by
  intro i j
  rw [show Unitriangular.map translate v = _ from h, inv_mul_cancel_left, Unitriangular.map_apply]
  exact isPolynomial_C _

end

/-- For a field of finite p-rank, the number of coordinates used to cancel
the first `m` coefficients of a formal homomorphism. -/
def jetCount (p n : ℕ) (k : Type*) [Field k] (m : ℕ) : ℕ :=
  m * (n * (n * (p ^ m) ^ (pRank p k).toNat))

/-- Explicit bound used when applying decimation to a formal homomorphism.
Only the uniformity of this bound matters. -/
def degreeBound (p : ℕ) {n : ℕ} {ι : Type} [Fintype ι]
    (U : FrameAction.{u} n ι) (k : Type u) [Field k] (d : ℕ) : ℕ :=
  p ^ jetCount p n k (U.degree * (d + 1))

theorem degreeBound_eq (p : ℕ) {n : ℕ} {ι : Type} [Fintype ι]
    (U : FrameAction.{u} n ι) (k : Type u) [Field k] (d : ℕ) :
    degreeBound p U k d = p ^ jetCount p n k (U.degree * (d + 1)) := by
  unfold degreeBound
  rfl

/-!
## Coefficient gaps and splitting

`eventually_coefficientGap` gives the gaps in the coefficients.
`eventually_splitsAt` deduces the homomorphism identity in bidegrees
whose first component is divisible by `q`. This weaker identity suffices
for both `SplitsAt.formal_tail` and `SplitsAt.split`.
-/

open Filter

variable {k : Type*} [Field k] {n : ℕ} {v : Unitriangular n k⟦X⟧}

/-! ### Coefficients of translation identities -/

/-- Multiplicativity of v(X+Y) at bidegree (a,b). -/
def CoeffIdentity (v : Unitriangular n k⟦X⟧) (a b : ℕ) : Prop :=
  ∀ i j, (a + b).choose a * coeff (a + b) (v i j) =
    ∑ r, coeff a (v i r) * coeff b (v r j)

theorem formalAdditiveHom_iff_coeffIdentity : FormalAdditiveHom v ↔ ∀ a b, CoeffIdentity v a b := by
  have hext (x y : Unitriangular n k⟦X⟧⟦X⟧) : x = y ↔ ∀ i j, x i j = y i j :=
    ⟨fun h i j => congrArg (fun z => z i j) h, Unitriangular.ext⟩
  simp only [FormalAdditiveHom, hext, Unitriangular.mul_apply,
    Unitriangular.map_apply,
    PowerSeries.ext_iff, coeff_coeff_translate, map_sum, coeff_mul_C,
    coeff_map, coeff_C_mul, CoeffIdentity]
  exact ⟨fun h a b i j => h i j a b, fun h i j a b => h a b i j⟩

theorem formalAdditiveHom_constantCoeff (h : FormalAdditiveHom v) :
    Unitriangular.map constantCoeff v = 1 := by
  apply mul_right_cancel (b := Unitriangular.map constantCoeff v)
  apply Unitriangular.ext; intro i j
  simpa [Unitriangular.mul_apply, coeff_zero_eq_constantCoeff] using
    (formalAdditiveHom_iff_coeffIdentity.mp h 0 0 i j).symm

/-- Multiplicativity whenever a is a multiple of q. -/
def SplitsAt (v : Unitriangular n k⟦X⟧) (q : ℕ) : Prop :=
  ∀ a b, CoeffIdentity v (q * a) b

theorem formalAdditiveHom_splitsAt (h : FormalAdditiveHom v) (q : ℕ) : SplitsAt v q :=
  fun _ => formalAdditiveHom_iff_coeffIdentity.mp h _

private def translationRatio (v : Unitriangular n k⟦X⟧) : Unitriangular n k⟦X⟧⟦X⟧ :=
  (Unitriangular.map (map C) v)⁻¹ * Unitriangular.map translate v

private theorem translationRatio_coeff_zero (h : Unitriangular.map constantCoeff v = 1) (i j) :
    coeff 0 (translationRatio v i j) = v i j := by
  have h₁ : Unitriangular.map constantCoeff (Unitriangular.map (map C) v) = 1 := by
    have hc : Unitriangular.map constantCoeff (Unitriangular.map (map C) v) =
        Unitriangular.map C (Unitriangular.map constantCoeff v) := rfl
    rw [hc, h, map_one]
  rw [coeff_zero_eq_constantCoeff, ← Unitriangular.map_apply, translationRatio,
    map_mul, map_inv, h₁, inv_one, one_mul]
  simp

private theorem coeff_translationRatio (v : Unitriangular n k⟦X⟧) (a b : ℕ) (i j) :
    (a + b).choose a * coeff (a + b) (v i j) =
      ∑ r, ∑ z ∈ Finset.antidiagonal a,
        coeff z.1 (v i r) * coeff b (coeff z.2 (translationRatio v r j)) := by
  have h : Unitriangular.map translate v = Unitriangular.map (map C) v * translationRatio v :=
    by simp [translationRatio]
  rw [← coeff_coeff_translate, ← Unitriangular.map_apply, h, Unitriangular.mul_apply]
  simp only [Unitriangular.map_apply, map_sum, coeff_mul a, coeff_map, coeff_C_mul]

private theorem degree_translationRatio (h : PolynomialTranslationRatio v) :
    ∃ d, ∀ i j, HasDegreeLE (translationRatio v i j) d := by
  obtain ⟨d, hd⟩ := exists_hasDegreeLE
    (v := fun ij : Fin n × Fin n => translationRatio v ij.1 ij.2) (fun _ => h ..)
  exact ⟨d, fun i j => hd (i, j)⟩

/-! ### Gaps

Write X,Y for the outer and inner variables. Suppose
P(X,Y) = v(X)⁻¹ v(X+Y) has X-degree at most d.
To force a certain coefficient at m ≡ -s mod p^t to vanish,
split m = a + b with a ≡ -p^e mod p^t and b = p^e - s,
where 0 < s < p^e (fixed) and t large. By Lucas,
the coefficient of v(X+Y) at bidegree (a,b) is that coefficient at m.
On the other hand, in v(X) P(X,Y) the relevant X-degrees used from v
are a-d to a, still within a fixed range before a multiple of p^t.
Only earlier columns are used, since b > 0. So induct on columns.

For a ≡ 0 mod p^t and any b instead, the same expansion now reduces
to the coefficient of v(X) P(0,Y) at bidegree (a,b),
since X-degrees a-d through a-1 of v contribute nothing.
This gives the cut condition for based v. -/

variable (p : ℕ) [Fact p.Prime] [CharP k p]

private theorem lucas (e a b : ℕ) :
    ((p ^ e * a + b).choose (p ^ e * a) : k) = ((a + b / p ^ e).choose a : k) := by
  have hp : 0 < p := NeZero.pos p
  rw [CharP.natCast_eq_natCast k p]
  induction e generalizing b with
  | zero => simp [Nat.ModEq.refl]
  | succ e ih =>
    refine Choose.choose_modEq_choose_mod_mul_choose_div_nat.trans ?_
    rw [pow_succ', mul_assoc, Nat.mul_mod_right, Nat.choose_zero_right, one_mul,
      Nat.mul_add_div hp, Nat.mul_div_cancel_left _ hp, ← Nat.div_div_eq_div_mul]
    exact ih _

private theorem lucas_one {e a b : ℕ} (ha : p ^ e ∣ a) (hb : b < p ^ e) :
    ((a + b).choose a : k) = 1 := by
  obtain ⟨a, rfl⟩ := ha
  simp [lucas, Nat.div_eq_of_lt hb]

/-- The `N` coefficients immediately preceding each multiple of `q` vanish. -/
def CoefficientGap (f : k⟦X⟧) (q N : ℕ) : Prop :=
  ∀ m s, 0 < s → s ≤ N → q ∣ m + s → coeff m f = 0

theorem eventually_coefficientGap (h : PolynomialTranslationRatio v) (N : ℕ) :
    ∀ᶠ t in atTop, ∀ i j, CoefficientGap (v i j) (p ^ t) N := by
  obtain ⟨d, hd⟩ := degree_translationRatio h
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  induction j using WellFoundedLT.induction generalizing N with
  | ind j ih =>
    let e := N
    have he : N < p ^ e := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
    have ih' : ∀ᶠ t in atTop, ∀ r < j, CoefficientGap (v i r) (p ^ t) (p ^ e + d) :=
      eventually_all.mpr fun r => eventually_all.mpr fun hr => ih r hr _
    filter_upwards [eventually_ge_atTop e, ih'] with t ht hr
    intro m s hs hs' hm
    -- Use bidegree (a,b), reaching back to gaps in earlier columns.
    let a := m + s - p ^ e
    let b := p ^ e - s
    have hu := (pow_dvd_pow p ht).trans hm
    have hu' := Nat.le_of_dvd (by omega) hu
    rw [show m = a + b by omega, ← one_mul (coeff _ _), ← lucas_one p (a := a)
      (b := b) (Nat.dvd_sub hu dvd_rfl) (by omega), coeff_translationRatio]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun z hz => ?_
    rw [Finset.mem_antidiagonal] at hz
    rcases lt_trichotomy r j with hj | rfl | hj
    · rcases le_or_gt z.2 d with h' | h'
      · have hdiv : p ^ t ∣ z.1 + (p ^ e + z.2) :=
          (show z.1 + (p ^ e + z.2) = m + s by omega).symm ▸ hm
        rw [hr r hj _ _ (by omega) (by omega) hdiv, zero_mul]
      · rw [hd r j z.2 h', map_zero, mul_zero]
    · rw [Unitriangular.diag_one, coeff_one]; split <;> simp [coeff_one, show b ≠ 0 by omega]
    · simp [(translationRatio v).below_diag_zero hj]

theorem eventually_splitsAt (h : PolynomialTranslationRatio v)
    (hv : Unitriangular.map constantCoeff v = 1) :
    ∀ᶠ t in atTop, SplitsAt v (p ^ t) := by
  obtain ⟨d, hd⟩ := degree_translationRatio h
  filter_upwards [eventually_coefficientGap p h d] with t ht
  intro a b i j
  rw [coeff_translationRatio]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single_of_mem (p ^ t * a, 0) (by simp)]
  · simp only [translationRatio_coeff_zero hv]
  · intro z hz hne
    rw [Finset.mem_antidiagonal] at hz
    rcases le_or_gt z.2 d with h' | h'
    · have hpos : 0 < z.2 := by
        by_contra! hle
        exact hne (Prod.ext (by simp; omega) (by simp; omega))
      rw [ht i r z.1 z.2 hpos h' (by rw [hz]; exact dvd_mul_right ..), zero_mul]
    · rw [hd r j z.2 h', map_zero, mul_zero]

/-! ### Splitting -/

/-- The decimated series obtained by taking every `p^t`th coefficient. -/
def tail (v : Unitriangular n k⟦X⟧) (t : ℕ) : Unitriangular n k⟦X⟧ where
  toMatrix := Matrix.of fun i j => mk fun a => coeff (p ^ t * a) (v i j)
  diag_one i := by
    ext
    simp [coeff_one, NeZero.ne p]
  below_diag_zero h := by ext; simp [v.below_diag_zero h]

variable {p} {t : ℕ}

omit [CharP k p] in
theorem coeff_tail (v : Unitriangular n k⟦X⟧) (i j a) :
    coeff a (tail p v t i j) = coeff (p ^ t * a) (v i j) := by
  simp [tail]

theorem SplitsAt.formal_tail (h : SplitsAt v (p ^ t)) :
    FormalAdditiveHom (tail p v t) := by
  rw [formalAdditiveHom_iff_coeffIdentity]
  intro a b i j
  simp only [coeff_tail, ← h a _ i j, mul_add, lucas, Nat.mul_div_cancel_left _ (NeZero.pos _)]

private theorem coeff_block (f g : k⟦X⟧) {q : ℕ} (hq : 0 < q) (m : ℕ) :
    coeff m (reparam (X ^ q) f * (trunc q g : k⟦X⟧)) =
      coeff (m / q) f * coeff (m % q) g := by
  rw [coeff_mul, Finset.sum_eq_single_of_mem (q * (m / q), m % q)
    (Finset.mem_antidiagonal.mpr (Nat.div_add_mod _ _))]
  · rw [reparam_X_pow hq.ne', coeff_expand_mul,
      Polynomial.coeff_coe, coeff_trunc, ite_eq_left (Nat.mod_lt _ hq)]
  · rintro ⟨r, s⟩ h hne
    replace h : r + s = m := Finset.mem_antidiagonal.mp h
    rw [coeff_reparam_X_pow hq.ne', Polynomial.coeff_coe, coeff_trunc]
    dsimp only
    split
    next hr =>
      split
      next hs =>
        have : m % q = s := by
          rw [← h, Nat.add_mod, Nat.mod_eq_zero_of_dvd hr,
            zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hs]
        exfalso
        apply hne
        have := Nat.div_add_mod m q
        rw [Prod.mk.injEq]; omega
      · rw [mul_zero]
    · rw [zero_mul]

theorem SplitsAt.split (h : SplitsAt v (p ^ t)) :
    ∃ H : Unitriangular n k⟦X⟧, (∀ i j, HasDegreeLE (H i j) (p ^ t)) ∧
      v = Unitriangular.map (reparam (X ^ (p ^ t))) (tail p v t) * H := by
  have hq := NeZero.pos (p ^ t)
  let H : Unitriangular n k⟦X⟧ :=
    { toMatrix := Matrix.of fun i j => ↑(trunc (p ^ t) (v i j))
      diag_one i := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
        simp [hd]
      below_diag_zero h := by simp [v.below_diag_zero h] }
  refine ⟨H, fun i j d hd => ?_, ?_⟩
  · simp only [H, Matrix.of_apply, Polynomial.coeff_coe, coeff_trunc, ite_eq_right hd.not_gt]
  · apply Unitriangular.ext; intro i j; ext m
    simp only [Unitriangular.mul_apply, Unitriangular.map_apply, map_sum, H, Matrix.of_apply,
      coeff_block _ _ hq,
      coeff_tail]
    rw [← h _ _ i j, lucas_one p (dvd_mul_right _ _) (Nat.mod_lt _ hq),
      one_mul, Nat.div_add_mod]

/-! ### Closure properties of formal homomorphisms -/

variable {R : Type*} [CommRing R] {w z : Unitriangular n k⟦X⟧}

private theorem reparam_comp_f (f g : k⟦X⟧ →+* R⟦X⟧)
    (hf : constantCoeff (f X) = 0) (hc : ∀ a, f (C a) = g (C a)) :
    (reparam₂ g (f X)).comp (map C) = f := by
  symm
  apply hom_ext_of_constantCoeff hf <;> simp [reparam₂_X _ hf, hc]

private theorem reparam_comp_g (g : k⟦X⟧ →+* R⟦X⟧) (x : R⟦X⟧) :
    (reparam₂ g x).comp C = g :=
  RingHom.ext fun _ => reparam₂_C ..

/-- Evaluate the formal homomorphism identity at X = f(X), Y = g(X). -/
theorem formal_eval (hv : FormalAdditiveHom v) (f g h : k⟦X⟧ →+* R⟦X⟧)
    (hf : constantCoeff (f X) = 0) (hc : ∀ a, f (C a) = g (C a))
    (hh : AdicallySeparated (h X)) (hhc : ∀ a, h (C a) = g (C a)) (hx : h X = f X + g X) :
    Unitriangular.map h v = Unitriangular.map f v * Unitriangular.map g v := by
  have eh : h = (reparam₂ g (f X)).comp translate :=
    hom_ext_adicallySeparated hh (by simp [hhc]) (by simp [hx, reparam₂_X _ hf])
  unfold FormalAdditiveHom at hv
  rw [eh, Unitriangular.map_comp, hv, map_mul, ← Unitriangular.map_comp, ← Unitriangular.map_comp,
    reparam_comp_f f g hf hc, reparam_comp_g]

private theorem formal_subst (hv : FormalAdditiveHom v) (f : k⟦X⟧ →+* k⟦X⟧)
    (hf : constantCoeff (f X) = 0) (hc : ∀ a, f (C a) = C a)
    (ha : translate (f X) = map C (f X) + C (f X)) :
    FormalAdditiveHom (Unitriangular.map f v) := by
  unfold FormalAdditiveHom
  rw [← Unitriangular.map_comp, ← Unitriangular.map_comp, ← Unitriangular.map_comp]
  refine formal_eval hv _ _ _ ?_ ?_ (adicallySeparated_powerSeries
    (adicallySeparated_of_constantCoeff ?_)) ?_ ha
  all_goals simp [hf, hc]

theorem formal_expand (hv : FormalAdditiveHom v) (t : ℕ) :
    FormalAdditiveHom (Unitriangular.map (reparam (X ^ p ^ t)) v) := by
  have hx : constantCoeff ((X : k⟦X⟧) ^ p ^ t) = 0 := by simp [NeZero.ne p]
  apply formal_subst hv
  · simp
  · exact reparam_C _
  · simp [reparam_X hx, add_pow_char_pow]

theorem rescale_C (r a : k) : rescale r (C a) = C a := by
  ext n
  rw [coeff_rescale, coeff_C]
  split <;> simp_all

theorem constantCoeff_rescale (r : k) (f : k⟦X⟧) :
    constantCoeff (rescale r f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff, coeff_rescale, pow_zero, one_mul]

theorem formal_rescale (hv : FormalAdditiveHom v) (r : k) :
    FormalAdditiveHom (Unitriangular.map (rescale r) v) := by
  apply formal_subst hv
  · rw [constantCoeff_rescale, constantCoeff_X]
  · exact rescale_C _
  · simp [rescale_X, mul_add]

/-- Commutation in independent variables. Equivalently, all the coefficient matrices
commute across the pair. -/
def CommuteInVariables (v w : Unitriangular n k⟦X⟧) : Prop :=
  Commute (Unitriangular.map (map C) v) (Unitriangular.map C w)

private theorem commuteInVariables_iff : CommuteInVariables v w ↔ ∀ i j a b,
    ∑ r, coeff a (v i r) * coeff b (w r j) =
      ∑ r, coeff b (w i r) * coeff a (v r j) := by
  have hext (x y : Unitriangular n k⟦X⟧⟦X⟧) : x = y ↔ ∀ i j, x i j = y i j :=
    ⟨fun h i j => congrArg (fun z => z i j) h, Unitriangular.ext⟩
  simp only [CommuteInVariables, Commute, SemiconjBy, hext,
    Unitriangular.mul_apply, Unitriangular.map_apply,
    PowerSeries.ext_iff, map_sum, coeff_mul_C, coeff_map, coeff_C_mul]

theorem formalAdditiveHom_commute (hv : FormalAdditiveHom v) : CommuteInVariables v v := by
  rw [commuteInVariables_iff]
  intro i j a b
  rw [← formalAdditiveHom_iff_coeffIdentity.mp hv a b i j,
    ← formalAdditiveHom_iff_coeffIdentity.mp hv b a i j, add_comm b a,
    Nat.choose_symm_add]

theorem CommuteInVariables.symm (h : CommuteInVariables v w) : CommuteInVariables w v :=
  commuteInVariables_iff.mpr fun i j a b => (commuteInVariables_iff.mp h i j b a).symm

omit [CharP k p] in
theorem CommuteInVariables.tail_right (h : CommuteInVariables v w) (t : ℕ) :
    CommuteInVariables v (tail p w t) := by
  rw [commuteInVariables_iff]
  intros
  simp only [coeff_tail]
  exact commuteInVariables_iff.mp h ..

theorem CommuteInVariables.mul_right (hw : CommuteInVariables v w) (hz : CommuteInVariables v z) :
    CommuteInVariables v (w * z) := by
  rw [CommuteInVariables, map_mul]
  exact Commute.mul_right hw hz

theorem formal_mul (hv : FormalAdditiveHom v) (hw : FormalAdditiveHom w)
    (h : CommuteInVariables w v) :
    FormalAdditiveHom (v * w) := by
  unfold FormalAdditiveHom at *
  rw [map_mul, hv, hw, map_mul, map_mul, mul_assoc, mul_assoc]
  rw [Commute.left_comm h]

theorem CommuteInVariables.eval (h : CommuteInVariables v w) (f g : k⟦X⟧ →+* R⟦X⟧)
    (hf : constantCoeff (f X) = 0) (hc : ∀ a, f (C a) = g (C a)) :
    Commute (Unitriangular.map f v) (Unitriangular.map g w) := by
  have H := Commute.map h (Unitriangular.map (reparam₂ g (f X)))
  rwa [← Unitriangular.map_comp, ← Unitriangular.map_comp, reparam_comp_f f g hf hc,
    reparam_comp_g] at H

theorem CommuteInVariables.rescale_right (h : CommuteInVariables v w) (r : k) :
    CommuteInVariables v (Unitriangular.map (rescale r) w) := by
  rw [CommuteInVariables, ← Unitriangular.map_comp]
  exact h.eval _ _ (by simp) (by simp [rescale_C])

end OAI.AlgebraicGeometry.Resolution.Arcs.Decimation
end
-- <<< OAI.AlgebraicGeometry.Resolution.Arcs.Decimation
