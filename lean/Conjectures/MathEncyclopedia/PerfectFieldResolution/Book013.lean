import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Algebra.Field
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book000
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book002
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book003
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book005
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book009
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book010
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book011
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book012

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math (https://github.com/openai/math).
-- Modules combined and updated for version 4.36.0 and Mathlib.


-- >>> OAI.Analysis.Nonarchimedean.Saturation.PBasis
section
/-!
# Saturation and p-bases

Bounds on coefficients show that a finite p-basis of a complete field remains a
p-basis in its metric ultrapower.

Consider a descending sequence of subfields stable under diagonalization. A
p-basis orthonormal in the intersection satisfies each weaker coefficient bound
eventually in the sequence. Otherwise a diagonal sequence of counterexamples
would contradict orthonormality in the intersection.
-/

open OAI.RingTheory.Frobenius OAI.RingTheory OAI.Analysis.Nonarchimedean Ultraproduct

namespace OAI.Analysis.Nonarchimedean.Saturation

open Filter


variable {p : ℕ} {ι : Type*} [Finite ι]

universe u

/-- Polynomial norm estimates transfer along a norm-approximable inclusion. -/
theorem HasNormApproximation.monomialBound {E Ω : Type u} [NormedField E] [NormedField Ω]
    {j : E →+* Ω} (h : HasNormApproximation j) {x : ι → E} {c : ℝ} (hx : PMonomialBound p x c) :
    PMonomialBound p (j ∘ x) c := by
  obtain ⟨A, _, i, f, g, F, hg, hf, hs, hF, lim⟩ := h
  intro d e
  choose a ha using fun e ↦ hs (d e)
  have H : ‖g (a e ^ p * pMonomial (i ∘ x) e)‖ ≤ c * ‖g (pSum p (i ∘ x) a)‖ := by
    refine le_of_tendsto_of_tendsto' (lim _) ((lim _).const_mul c) fun m ↦ ?_
    simp only [map_mul, map_pow, map_pMonomial, map_pSum, Function.comp_apply, hf]
    exact hx (f m ∘ a) e
  simpa only [map_mul, map_pow, map_pMonomial, map_pSum, Function.comp_def, ha, hg] using H

section Transfer

variable {E : Type*} [NormedField E]

private theorem represents_sum {c : ℕ → (ι → Fin p) → E}
    {d : (ι → Fin p) → Ultraproduct (Filter.hyperfilter ℕ) (fun _ => E)}
    (x : ι → E) (h : ∀ e, Represents (fun n => c n e) (d e)) :
    Represents (fun n => pSum p x (c n)) (pSum p (fun i => Ultraproduct.diagonal (Filter.hyperfilter ℕ) E (x i)) d) := by
  let := Fintype.ofFinite (ι → Fin p)
  simp only [pSum_eq, ← map_pMonomial]
  exact Represents.sum fun e _ => ((h e).pow _).mul (Ultraproduct.diagonal_represents ..)

variable [Fact p.Prime] [CharP E p] [CompleteSpace E] {x : ι → E}

private theorem ultrapower_pBasis (h : IsPBasis p x) :
    IsPBasis p (fun i => Ultraproduct.diagonal (Filter.hyperfilter ℕ) E (x i)) := by
  choose δ hδ hcoeff using h.independent.coeff_bound
  constructor
  · have := charP_of_injective_ringHom (Ultraproduct.diagonal (Filter.hyperfilter ℕ) E).toRingHom.injective p
    refine (isPIndependent_iff ..).mpr fun d hd => funext fun e => ?_
    have hsum := represents_sum (c := fun n e => (d e).rep n) x fun _ => (d _).represents
    rw [hd] at hsum
    change d e = 0
    by_contra hne
    have hle := le_of_tendsto_of_tendsto (((d e).represents.norm.pow p).mul_const (δ e))
      hsum.norm (Eventually.of_forall fun n => hcoeff e (fun e => (d e).rep n))
    exact (mul_pos (pow_pos (norm_pos_iff.mpr hne) p) (hδ e)).not_ge (hle.trans_eq norm_zero)
  · intro y
    let c n := h.coeff (y.rep n)
    have hc n : pSum p x (c n) = y.rep n := h.pSum_coeff _
    obtain ⟨a, ha⟩ := y.represents.bounded
    have hb e : EventuallyNormBounded (Filter.hyperfilter ℕ) (fun n => c n e) := by
      refine Saturation.DiagonalStable.bounded_of_pow (q := p) (c := a / δ e)
        (ha.mono fun n hn => (le_div_iff₀ (hδ e)).mpr ((hcoeff _ _).trans ?_))
      rwa [hc]
    choose d hd using fun e => (hb e).exists_rep
    exact ⟨d, (represents_sum x hd).eq y.represents (Eventually.of_forall hc)⟩

theorem IsMetricUltrapower.pBasis {Ω : Type*} [NormedField Ω] {j : E →+* Ω}
    (h : IsMetricUltrapower j) (hx : IsPBasis p x) :
    IsPBasis p (j ∘ x) := by
  obtain ⟨e, he⟩ := h
  simpa only [Function.comp_def, he] using (ultrapower_pBasis hx).map e ⟨e.injective, e.surjective⟩

end Transfer

variable {Z : Type*} [NormedField Z] {s : Saturation Z}

theorem IsDiagonal.pSum_const
    (x : ι → Z) {a : ℕ → (ι → Fin p) → Z} {d : (ℕ → ℕ) → (ι → Fin p) → Z}
    (h : ∀ e, s.IsDiagonal (fun n => a n e) (fun i => d i e)) :
    s.IsDiagonal (fun n => pSum p x (a n)) (fun i => pSum p x (d i)) := by
  let := Fintype.ofFinite (ι → Fin p)
  simp only [pSum_eq]
  exact IsDiagonal.sum fun e => ((h e).pow _).mul (IsDiagonal.const _)

variable [NeZero p]

private theorem failure {x : ι → Z} {c : ℝ} (hx : ∀ i, ‖x i‖ = 1)
    (hc : 1 < c) (hp : ¬ PMonomialBound p x c) :
    ∃ a, c * ‖pSum p x a‖ ≤ 1 ∧ (∀ e, ‖a e‖ ≤ 1) ∧ ∃ e, ‖a e‖ = 1 := by
  unfold PMonomialBound at hp
  push Not at hp
  obtain ⟨a, e, he⟩ := hp
  rw [norm_mul, norm_pow, norm_pMonomial_eq_one hx, mul_one] at he
  obtain ⟨m, hm⟩ := Finite.exists_max (fun e => ‖a e‖)
  have hm' := he.trans_le (pow_le_pow_left₀ (norm_nonneg _) (hm e) _)
  have hpos : 0 < ‖a m‖ := lt_of_pow_lt_pow_left₀ p (norm_nonneg _) (by
    rw [zero_pow (NeZero.ne p)]
    exact lt_of_le_of_lt (by positivity) hm')
  refine ⟨(a m)⁻¹ • a, ?_, fun j => ?_, m, ?_⟩
  · rw [pSum_smul, norm_mul, norm_pow, norm_inv, inv_pow, mul_left_comm,
      inv_mul_le_iff₀ (pow_pos hpos p), mul_one]
    exact hm'.le
  · rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, inv_mul_le_iff₀ hpos, mul_one]
    exact hm j
  · rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, inv_mul_cancel₀ hpos.ne']

/-- An orthonormal p-basis at the intersection is eventually nearly orthonormal. -/
theorem DiagonalStable.iInf_pMonomialBound
    {D : ℕ → Subfield Z} {b : ι → ↑(⨅ n, D n)} {c : ℝ}
    (h : ∀ n, s.DiagonalStable (D n)) (hD : Antitone D)
    (hb : IsOrthonormalPBasis p b) (hc : 1 < c) :
    ∀ᶠ n in atTop, PMonomialBound p (Subfield.inclusion (iInf_le D n) ∘ b) c := by
  let b' n := Subfield.inclusion (iInf_le D n) ∘ b
  by_contra hn
  have hfail (n) : ¬ PMonomialBound p (b' n) c := fun hp =>
    hn ((eventually_ge_atTop n).mono fun k hk =>
      PMonomialBound.of_map (Subfield.inclusion (hD hk)) (fun _ => rfl) hp)
  choose a ha ha' ha'' using fun n => failure (x := b' n) hb.unit hc (hfail n)
  choose d hd using fun e => s.exists_diagonal (x := fun n => a n e)
    ⟨1, Eventually.of_forall fun n => ha' n e⟩
  let C := ⨅ n, D n
  have hd' : ∀ᶠ i in s.filter, ∀ e, d e i ∈ C :=
    eventually_all.mpr fun e => DiagonalStable.mem_iInf h hD (hd e) (fun n => (a n e).property)
  let b₀ j := (b j : Z)
  have hsum : s.IsDiagonal (fun n => pSum p b₀ (fun e => a n e))
      (fun i => pSum p b₀ (fun e => d e i)) := IsDiagonal.pSum_const _ hd
  obtain ⟨i, hi, hi', hi''⟩ := (hd'.and (hsum.norm.and
    (eventually_all.mpr fun e => (hd e).norm))).exists
  let w e : C := ⟨_, hi e⟩
  have hwn : c * ‖pSum p b w‖ ≤ 1 := by
    change c * ‖C.subtype _‖ ≤ 1
    rw [map_pSum]
    refine le_of_tendsto (hi'.const_mul c) (Eventually.of_forall fun n => ?_)
    have hle : c * ‖(D n).subtype (pSum p (b' n) (a n))‖ ≤ 1 := ha n
    rw [map_pSum] at hle
    exact hle
  have hw : ‖pSum p b w‖ < 1 := by
    by_contra! hge
    exact hc.not_ge ((le_mul_of_one_le_right (by positivity) hge).trans hwn)
  have he : ∀ᶠ n in (Filter.hyperfilter ℕ), ∀ e, ‖a n e‖ < 1 := by
    refine eventually_all.mpr fun e => (hi'' e).eventually (gt_mem_nhds ?_)
    rw [← one_pow p] at hw
    exact lt_of_pow_lt_pow_left₀ p zero_le_one
      ((le_norm_pSum hb.unit hb.bound w e).trans_lt hw)
  obtain ⟨n, hn⟩ := he.exists
  obtain ⟨e, he⟩ := ha'' n
  exact (hn e).ne he

end OAI.Analysis.Nonarchimedean.Saturation
end
-- <<< OAI.Analysis.Nonarchimedean.Saturation.PBasis


-- >>> OAI.RingTheory.Frobenius.AdditiveApproximation
section
/-!
# Extraction and additive confinement

For a sum of additive polynomials, use a common p-basis to produce bounded
coordinate extractors for the principal part. Confinement for the resulting
recurrence then gives approximation coordinatewise.

More precisely, write `P(z) = Σᵢ Σⱼ aᵢⱼ zᵢ^{p^j}` with principal part
`y = Σᵢ aᵢ zᵢ^{qᵢ}` anisotropic over the residue field of `K`, and assume
`P(z) ∈ K + O` with O the unit ball of `M`. First we construct extractors
`Eᵢ` computing `zᵢ` from `y`: request the extraction identity on K
and interpolate; it then holds on M by the common p-basis.

This turns the assumption into

`y + Σᵢ Σⱼ Gᵢⱼ(y) ∈ K + O`,

where the terms G come from non-principal degrees, so have
sublinear growth. Thus we get an update rule improving every approximation
with error > 1. Now confinement gives `y ∈ K + O`, and applying E gives
each `zᵢ ∈ K + O`.
-/

section

namespace OAI.RingTheory.Frobenius
open OAI.Analysis.Nonarchimedean Reduction

noncomputable section

universe u v

variable {M : Type u} [NormedField M] {K : Subfield M}
  {σ : Type*} [Finite σ]

/-- An orthonormal p-basis of the ambient field that restricts to a p-basis of `K`. -/
structure CommonPBasis (p : ℕ) (K : Subfield M) (x : σ → M) :
    Prop extends IsOrthonormalPBasis p x where
  mem : ∀ j, x j ∈ K
  subfieldBasis : IsPBasis p (fun j => (⟨x j, mem j⟩ : K))

variable {p : ℕ} {x : σ → M}

theorem CommonPBasis.coeff_mem (hx : CommonPBasis p K x) {z} (hz : z ∈ K) (e) :
    hx.pBasis.coeff z e ∈ K := by
  rw [show hx.pBasis.coeff z e = _ from (hx.subfieldBasis.map_coeff K.subtype hx.pBasis ⟨z,
    hz⟩ e).symm]
  exact Subtype.property _

variable [IsUltrametricDist M]

theorem CommonPBasis.pow [Fact p.Prime] [CharP M p] (hx : CommonPBasis p K x) (n : ℕ) :
    CommonPBasis (p ^ n) K x :=
  ⟨hx.toIsOrthonormalPBasis.pow n, hx.mem, hx.subfieldBasis.pow n⟩

section Interpolate

variable {r q Q : ℕ}

/-- A bounded additive map preserving `K` and intertwining scaling by `Q`-th and `r`-th powers. -/
private structure Extractor (K : Subfield M) (Q r q : ℕ) (E : M →+ M) : Prop where
  scale : ∀ t y, E (t ^ Q * y) = t ^ r * E y
  mapsTo : Set.MapsTo E K K
  bound : ∀ y, ‖E y‖ ^ q ≤ ‖y‖

private lemma add_bound {b : ℝ} {y z : M} (hy : ‖y‖ ^ q ≤ b) (hz : ‖z‖ ^ q ≤ b) :
    ‖y + z‖ ^ q ≤ b := by
  rcases le_max_iff.mp (IsUltrametricDist.norm_add_le_max y z) with h | h
  · exact (pow_le_pow_left₀ (norm_nonneg _) h _).trans hy
  · exact (pow_le_pow_left₀ (norm_nonneg _) h _).trans hz

variable [NeZero Q] [NeZero q] [NeZero r] [IsFrobeniusExponent M Q] [IsFrobeniusExponent M r]

/-- Interpolate a bounded graph over `K` by a bounded Frobenius-semilinear
extractor on `M`. Use Gaussian elimination with maximal pivots; this avoids
any completeness assumption. -/
private lemma interpolate (hx : CommonPBasis Q K x) (hr : r * q = Q)
    (R : M → M → Prop)
    (hb : ∀ y z, R y z → y ∈ K ∧ z ∈ K ∧ ‖z‖ ^ q ≤ ‖y‖)
    (hs : ∀ y z, R y z → ∀ y' z', R y' z' → ∀ t ∈ K,
      R (y - t ^ Q * y') (z - t ^ r * z')) :
    ∃ E : M →+ M, Extractor K Q r q E ∧ ∀ y z, R y z → E y = z := by
  classical
  have := Fintype.ofFinite (σ → Fin Q)
  let C := hx.pBasis.coeff
  let supp (s : Finset (σ → Fin Q)) (y : M) := ∀ e ∉ s, C y e = 0
  suffices ∀ s, ∃ E : M →+ M, Extractor K Q r q E ∧ ∀ y z, R y z → supp s y → E y = z by
    obtain ⟨E, he, h⟩ := this Finset.univ
    exact ⟨E, he, fun y z hR => h y z hR (by simp [supp])⟩
  intro s
  induction s using Finset.strongInductionOn
  rename_i s ih
  by_cases trivialCase : ∀ y z, R y z → supp s y → z = 0
  · exact ⟨0, ⟨by simp, fun _ _ => K.zero_mem, by simp [NeZero.ne]⟩,
      fun y z h h' => (trivialCase y z h h').symm⟩
  push Not at trivialCase
  obtain ⟨b, a, Rba, sb, ha⟩ := trivialCase
  obtain ⟨bK, aK, hab⟩ := hb _ _ Rba
  obtain ⟨e, he⟩ := Finite.exists_max fun e => ‖C b e‖ ^ Q
  have piv : ‖b‖ ≤ ‖C b e‖ ^ Q := by
    calc
      _ = ‖pSum Q x (C b)‖ := by rw [hx.pBasis.pSum_coeff]
      _ ≤ _ := norm_pSum_le (fun i => (hx.unit i).le) (by positivity) he
  have nz : C b e ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_pow (NeZero.ne Q)] at piv
    exact (pow_pos (norm_pos_iff.mpr ha) q).not_ge (hab.trans piv)
  obtain ⟨E, he, ih⟩ := ih (s.erase e)
    (Finset.erase_ssubset (by_contradiction fun h => nz (sb e h)))
  -- Want to additionally hit a on b. Subtract a multiple of (b,a) from
  -- any constraint on y supported on s; the resulting constraint misses e,
  -- so already handled by E.
  let t y := C y e / C b e
  have tK y (h : y ∈ K) : t y ∈ K := div_mem (hx.coeff_mem h e) (hx.coeff_mem bK e)
  let E' : M →+ M := {
    toFun := fun y => E y + t y ^ r * (a - E b)
    map_zero' := by simp [t, C, NeZero.ne]
    map_add' := by
      intro y z
      have h : t (y + z) = t y + t z := by simp [t, C, hx.pBasis.coeff_add, add_div]
      rw [map_add, h, IsFrobeniusExponent.add_pow, add_mul, add_add_add_comm]
  }
  refine ⟨E', ⟨?_, fun y h => add_mem (he.mapsTo h)
    (mul_mem (pow_mem (tK y h) _) (sub_mem aK (he.mapsTo bK))), ?_⟩, ?_⟩
  · intro c y
    have h : t (c ^ Q * y) = c * t y := by simp [t, C, hx.pBasis.coeff_pow_mul, mul_div_assoc]
    simp [E', he.scale, h, mul_pow, mul_add, mul_assoc]
  · intro y
    apply add_bound (he.bound y)
    rw [norm_mul, mul_pow, norm_pow, ← pow_mul, hr]
    have hd : ‖a - E b‖ ^ q ≤ ‖b‖ := by
      rw [sub_eq_add_neg]
      exact add_bound hab (by rw [norm_neg]; exact he.bound b)
    calc
      _ ≤ ‖t y‖ ^ Q * ‖C b e‖ ^ Q := by gcongr; exact hd.trans piv
      _ = ‖C y e‖ ^ Q := by rw [← mul_pow, ← norm_mul, div_mul_cancel₀ _ nz]
      _ ≤ _ := hx.toIsOrthonormalPBasis.coeff_bound y e
  · intro y z hy sy
    have g := ih _ _ (hs _ _ hy _ _ Rba (t y) (tK _ (hb _ _ hy).1)) (by
      intro i hi
      unfold C
      rw [hx.pBasis.coeff_sub, hx.pBasis.coeff_pow_mul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      change C y i - t y * C b i = 0
      by_cases hie : i = e
      · rw [hie, div_mul_cancel₀ _ nz, sub_self]
      · have hout : i ∉ s := fun h => hi (Finset.mem_erase.mpr ⟨hie, h⟩)
        rw [sy i hout, sb i hout, mul_zero, sub_self])
    rw [map_sub, he.scale, sub_eq_sub_iff_add_eq_add] at g
    change E y + _ = z
    rw [mul_sub, ← add_sub_assoc, g, add_sub_cancel_right]

end Interpolate

variable {ι : Type v} [Fintype ι]

/-- Reduction-anisotropy gives a sharp estimate by scaling to unit weight. -/
private lemma coercive [AllRadii M] {Q : ℕ} [NeZero Q]
    (q r : ι → ℕ) (hr : ∀ i, r i * q i = Q)
    (a : ι → M) (ha : ∀ i, ‖a i‖ ≤ 1)
    (han : ∀ v : ι → ResidueRing M, ∑ j, residue (a j) * v j ^ q j = 0 → v = 0)
    (z : ι → M) (i) : ‖z i‖ ^ q i ≤ ‖∑ j, a j * z j ^ q j‖ := by
  let : Nonempty ι := ⟨i⟩
  obtain ⟨k, hk⟩ := Finite.exists_max fun j => ‖z j‖ ^ q j
  refine (hk i).trans ?_
  by_cases h : ‖z k‖ ^ q k ≤ 0
  · exact h.trans (norm_nonneg _)
  replace h := (not_le.mp h)
  obtain ⟨t, ht⟩ := AllRadii.exists_norm_eq (R := M)
    ((‖z k‖ ^ q k) ^ ((Q : ℝ)⁻¹)) (Real.rpow_pos_of_pos h _)
  have he : ‖t‖ ^ Q = ‖z k‖ ^ q k := by
    rw [ht, Real.rpow_inv_natCast_pow h.le (NeZero.ne Q)]
  let v j := z j / t ^ r j
  have eq j : v j ^ q j = z j ^ q j / t ^ Q := by rw [div_pow, ← pow_mul, hr]
  have nv j : ‖v j ^ q j‖ ≤ 1 := by
    rw [eq, norm_div, norm_pow, norm_pow, he]
    exact (div_le_one h).mpr (hk j)
  have v0 j : ‖v j‖ ≤ 1 := by
    have hq := right_ne_zero_of_mul ((hr j).trans_ne (NeZero.ne Q))
    by_contra! h
    exact (one_lt_pow₀ h hq).not_ge (by rw [← norm_pow]; exact nv j)
  have unit : ‖∑ j, a j * v j ^ q j‖ = 1 := by
    apply residue_ne_zero.mp
    rw [residue_sum (fun j _ => by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (ha j)).trans (nv j))]
    simp only [fun j => residue_mul (ha j) (nv j), fun j => residue_pow (v0 j)]
    intro hz
    have van : residue (v k) = 0 := congrFun (han _ hz) k
    have nz : residue (v k ^ q k) ≠ 0 := residue_ne_zero.mpr (by
      rw [eq, norm_div, norm_pow, norm_pow, he, div_self h.ne'])
    apply nz
    rw [residue_pow (v0 k), van, zero_pow]
    exact right_ne_zero_of_mul ((hr k).trans_ne (NeZero.ne Q))
  simp only [eq, div_eq_mul_inv, ← mul_assoc] at unit
  rw [← Finset.sum_mul, ← div_eq_mul_inv, norm_div, norm_pow, he,
    div_eq_one_iff_eq h.ne'] at unit
  exact unit.ge

variable [Fact p.Prime] [CharP M p] [AllRadii K]

private lemma extract (hx : CommonPBasis p K x)
    (d e : ι → ℕ) (n : ℕ) (hr : ∀ i, p ^ e i * p ^ d i = p ^ n)
    (a : ι → K) (ha : ∀ i, ‖a i‖ ≤ 1)
    (han : ∀ v : ι → ResidueRing K, ∑ j, residue (a j) * v j ^ (p ^ d j) = 0 → v = 0)
    (i : ι) :
    ∃ E : M →+ M, Extractor K (p ^ n) (p ^ e i) (p ^ d i) E ∧
      ∀ z : ι → M, E (∑ j, (a j : M) * z j ^ (p ^ d j)) = z i := by
  classical
  let R (y w) := ∃ z : ι → M, (∀ j, z j ∈ K) ∧
    y = ∑ j, (a j : M) * z j ^ (p ^ d j) ∧ w = z i
  obtain ⟨E, he, key⟩ := interpolate (hx.pow n) (hr i) R (by
    rintro _ _ ⟨z, hz, rfl, rfl⟩
    refine ⟨sum_mem (fun j _ => mul_mem (a j).property (pow_mem (hz j) _)), hz i, ?_⟩
    simpa [← K.norm_coe] using coercive _ _ hr a ha han (fun j => ⟨z j, hz j⟩) i)
    (by
      rintro _ _ ⟨z, hz, rfl, rfl⟩ _ _ ⟨z', hz', rfl, rfl⟩ t ht
      refine ⟨fun j => z j - t ^ (p ^ e j) * z' j,
        fun j => sub_mem (hz j) (mul_mem (pow_mem ht _) (hz' j)), ?_, rfl⟩
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sub_pow_char_pow, mul_sub, mul_pow, ← pow_mul, hr, mul_left_comm (t ^ _)])
  -- The extractor on K extends to M: use the common p-basis.
  have single j (z : M) (hz : z ∈ K) :
      E ((a j : M) * z ^ (p ^ d j)) = if i = j then z else 0 := by
    apply key
    refine ⟨fun k => if k = j then z else 0, fun k => by dsimp; split; exact hz; exact K.zero_mem,
      ?_, rfl⟩
    simp [apply_ite, NeZero.ne]
  have all j (z : M) : E ((a j : M) * z ^ (p ^ d j)) = if i = j then z else 0 := by
    obtain ⟨c, rfl⟩ := (hx.pow (e j)).pBasis.spanning z
    have := Fintype.ofFinite (σ → Fin (p ^ e j))
    rw [pSum_eq, sum_pow_char_pow, Finset.mul_sum, map_sum]
    simp_rw [mul_pow, ← pow_mul, hr,
      mul_left_comm ((a j : M)) (_ ^ (p ^ n)), he.scale, single j _ (pMonomial_mem_subfield hx.mem _)]
    split
    · subst j; rfl
    · simp
  exact ⟨E, he, fun z => by simp [all]⟩

/-- Approximation descends through any additive polynomial system
with anisotropic principal part over the residue field of `K`. -/
theorem CommonPBasis.approx_of_additive (hx : CommonPBasis p K x) (h : Confined.{u, v} p K)
    (d : ι → ℕ) (a : ι → ℕ → UnitBall K)
    (han : ∀ v : ι → ResidueRing K,
      ∑ i, ResidueRing.mk (a i (d i)) * v i ^ (p ^ d i) = 0 → v = 0)
    (z : ι → M)
    (hz : ∃ b ∈ K, ‖(∑ i, ∑ j ∈ Finset.range (d i + 1),
      K.subtype (a i j) * z i ^ (p ^ j)) - b‖ ≤ 1) :
    ∀ i, ∃ b ∈ K, ‖z i - b‖ ≤ 1 := by
  obtain ⟨n, hn⟩ := (Set.finite_range d).bddAbove
  let e i := n - d i
  have hr i : p ^ e i * p ^ d i = p ^ n := by
    rw [← pow_add, Nat.sub_add_cancel (hn (Set.mem_range_self i))]
  choose E he key using extract hx d e n hr (fun i => a i (d i))
    (fun i => (a i (d i)).norm_le_one) (by simp only [residue_coe]; exact han)
  let y := ∑ i, K.subtype (a i (d i)) * z i ^ (p ^ d i)
  have hy i : E i y = z i := key i z
  let G (k : Σ i, Fin (d i)) : M →+ M := {
    toFun := fun w => K.subtype (a k.1 k.2) * E k.1 w ^ (p ^ k.2.val)
    map_zero' := by simp [NeZero.ne]
    map_add' := by intros; rw [map_add, add_pow_char_pow, mul_add]
  }
  obtain ⟨b, hb, hz⟩ := hz
  have hyb : ‖(∑ k, G k y) + y - b‖ ≤ 1 := by
    rw [Fintype.sum_sigma]
    simp only [G, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hy]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib,
      ← Fin.sum_univ_eq_sum_range] at hz
    exact hz
  have lt (i) (j : Fin (d i)) : p ^ j.val < p ^ d i :=
    pow_lt_pow_right₀ (Fact.out : p.Prime).one_lt j.isLt
  have approx : ∃ v ∈ K, ‖y - v‖ ≤ 1 := by
    refine h (n := n) (fun k => p ^ e k.1 * p ^ k.2.val) G ?_ ?_ ?_ hb y ?_
    · intro k
      exact (Nat.mul_lt_mul_of_pos_left (lt _ _) (NeZero.pos _)).trans_eq (hr _)
    · intro k t w
      simp only [G, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [(he k.1).scale, mul_pow, ← pow_mul, mul_left_comm]
    · intro k w hw
      exact mul_mem (a k.1 k.2).val.property (pow_mem ((he k.1).mapsTo hw) _)
    · intro w _ hw
      rw [show y - (b - ∑ k, G k w) = (∑ k, G k y) + y - b - ∑ k, G k (y - w) by
        simp_rw [map_sub, Finset.sum_sub_distrib]; abel]
      refine Ultrametric.sub_lt (hyb.trans_lt hw) (Ultrametric.sum_lt (zero_lt_one.trans hw) ?_)
      rintro ⟨i, j⟩ -
      simp only [G, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [norm_mul, norm_pow]
      refine (mul_le_of_le_one_left (by positivity) (show ‖K.subtype (a i j)‖ ≤ 1
        from (a i j).norm_le_one)).trans_lt ?_
      rcases le_or_gt ‖E i (y - w)‖ 1 with hu | hu
      · exact (pow_le_one₀ (norm_nonneg _) hu).trans_lt hw
      · exact (pow_lt_pow_right₀ hu (lt i j)).trans_le ((he i).bound _)
  obtain ⟨v, hK, hv⟩ := approx
  intro i
  refine ⟨E i v, (he i).mapsTo hK, ?_⟩
  rw [← hy, ← map_sub]
  by_contra! h'
  exact (((he i).bound _).trans hv).not_gt (one_lt_pow₀ h' (NeZero.ne _))

end

end OAI.RingTheory.Frobenius
end
-- <<< OAI.RingTheory.Frobenius.AdditiveApproximation


-- >>> OAI.RingTheory.Frobenius.ResidueBasis
section
/-!
# Choosing lifts of a residue p-basis

Over a spherically complete field realizing all radii, best p-monomial
approximations show that lifts of a finite residue p-basis span. In particular
the field and its residue field have the same p-rank.

When a subring realizes all radii and its fractions are dense, denominators
of norm one suffice to represent all residue classes. This lets us choose
p-independent residues and lift bases from that subring.
-/

open OAI.Analysis.Nonarchimedean OAI.Analysis.Nonarchimedean.Reduction

section

namespace OAI.RingTheory.Frobenius

section Spherical

variable {p : ℕ} {K : Type*} [NormedField K] [IsUltrametricDist K]
variable [SphericallyComplete K] [Fact p.Prime] [CharP K p]
variable {ι : Type*} [Finite ι] {x : ι → K}

/-- A closest p-expansion exists: spherically complete on each coefficient. -/
theorem exists_best_pSum (hx : ∀ i, ‖x i‖ = 1) (h : PMonomialBound p x 1) (a : K) :
    ∃ c, ∀ d, ‖pSum p x c - a‖ ≤ ‖pSum p x d - a‖ := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let r (d : (ι → Fin p) → K) := ‖pSum p x d - a‖ ^ ((p : ℝ)⁻¹)
  have best (e) : ∃ z, ∀ d, dist z (d e) ≤ r d := by
    apply SphericallyComplete.exists_dist_le (fun d ↦ d e) r
    intro b d
    dsimp [r]
    rw [← Real.rpow_max (norm_nonneg _) (norm_nonneg _) (by positivity),
      Real.le_rpow_inv_iff_of_pos dist_nonneg (le_max_of_le_left (norm_nonneg _))
        hp,
      Real.rpow_natCast, dist_eq_norm_sub]
    refine (le_norm_pSum hx h (b - d) e).trans ?_
    rw [pSum_sub]
    refine Ultrametric.trans (le_max_left _ _) ?_
    rw [norm_sub_rev]
    exact le_max_right _ _
  choose c hc using best
  refine ⟨c, fun d ↦ Ultrametric.trans ?_ le_rfl⟩
  rw [← pSum_sub]
  refine norm_pSum_le (fun i ↦ (hx i).le) (norm_nonneg _) (fun e ↦ ?_)
  rw [← Real.rpow_natCast, ← Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (norm_nonneg _)
    hp]
  simpa only [Pi.sub_apply, dist_eq_norm_sub] using hc e d

variable [AllRadii K]

theorem isOrthonormalPBasis_spherical (h : IsPBasis p (fun i ↦ residue (x i))) :
    IsOrthonormalPBasis p x := by
  have hi := h.independent
  have hx := norm_eq_one_of_independent_residues hi
  have hb := pMonomialBound_of_residue hi
  refine ⟨⟨isPIndependent_of_residue hi, ?_⟩, hb, hx⟩
  intro a
  obtain ⟨c, hc⟩ := exists_best_pSum hx hb a
  refine ⟨c, ?_⟩
  by_contra hne
  -- Normalize the remainder.
  let y := pSum p x c - a
  have hy : 0 < ‖y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨t, ht⟩ := AllRadii.exists_norm_eq (R := K)
    (‖y‖ ^ ((p : ℝ)⁻¹)) (by positivity)
  have hd : ‖t ^ p‖ = ‖y‖ := by
    rw [norm_pow, ht]
    exact Real.rpow_inv_natCast_pow hy.le (NeZero.ne _)
  have hd0 : t ^ p ≠ 0 := norm_pos_iff.mp (hy.trans_eq hd.symm)
  let z := y / t ^ p
  have hz : ‖z‖ = 1 := by rw [show ‖z‖ = _ from norm_div .., hd, div_self hy.ne']
  -- Approximate it using residue p-expansion.
  obtain ⟨b, hres⟩ := h.surjective_pSum (residue z)
  choose w hw hw' using (fun e ↦ exists_residue (b e))
  have hxl i := (hx i).le
  rw [← funext hw', ← residue_pSum hxl hw] at hres
  have hlt := (residue_eq_residue hz.le (norm_pSum_le_one hxl hw)).mp hres.symm
  apply (hc (c - t • w)).not_gt
  rw [pSum_sub, pSum_smul, sub_right_comm]
  change ‖y - _‖ < ‖y‖
  have eq : y - t ^ p * pSum p x w = t ^ p * (z - pSum p x w) := by
    rw [mul_sub, show t ^ p * z = y from mul_div_cancel₀ _ hd0]
  rw [eq, norm_mul, hd]
  exact mul_lt_of_lt_one_right hy hlt

variable (p K) in
theorem pRank_residue_eq : pRank p (ResidueRing K) = pRank p K := by
  by_cases h : pRank p (ResidueRing K) = ⊤
  · exact le_antisymm (pRank_residue_le p K) (by rw [h]; exact le_top)
  obtain ⟨n, y, hy⟩ := exists_isPBasis_of_finite_pRank h
  choose x _ hx using (fun i ↦ exists_residue (y i))
  rw [← funext hx] at hy
  rw [hy.pRank_eq, (isOrthonormalPBasis_spherical hy).pBasis.pRank_eq]

theorem exists_isOrthonormalPBasis_spherical {n : ℕ} (h : pRank p K = n) :
    ∃ x : Fin n → K, IsOrthonormalPBasis p x :=
  exists_isOrthonormalPBasis h ((pRank_residue_eq p K).trans h)

end Spherical

/-! ## Subrings with dense fractions -/

variable {Z : Type*} [NormedField Z]

theorem exists_norm_one_denominator (R : Subring Z) (hr : AllRadii R)
    {x : Z} (hx : x ∈ Subfield.closure (R : Set Z)) :
    ∃ d ∈ R, ‖d‖ = 1 ∧ d * x ∈ R := by
  rw [Subfield.mem_closure_iff, Subring.closure_eq] at hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  by_cases hb0 : b = 0
  · exact ⟨1, R.one_mem, norm_one, by simp [hb0]⟩
  have hp := norm_pos_iff.mpr hb0
  obtain ⟨c, hc⟩ := AllRadii.exists_norm_eq (R := R) _ (inv_pos.mpr hp)
  change ‖(c : Z)‖ = _ at hc
  refine ⟨c * b, R.mul_mem c.property hb, ?_, ?_⟩
  · rw [norm_mul, hc, inv_mul_cancel₀ hp.ne']
  · rw [mul_assoc, mul_div_cancel₀ _ hb0]
    exact R.mul_mem c.property ha

theorem exists_common_norm_one_denominator (R : Subring Z) (hr : AllRadii R)
    {ι : Type*} [Finite ι] {x : ι → Z} (hx : ∀ i, x i ∈ Subfield.closure (R : Set Z)) :
    ∃ d ∈ R, ‖d‖ = 1 ∧ ∀ i, d * x i ∈ R := by
  classical
  choose d hd hd' hm using fun i ↦ exists_norm_one_denominator R hr (hx i)
  let := Fintype.ofFinite ι
  refine ⟨∏ i, d i, R.prod_mem (fun _ _ ↦ hd _), ?_, fun i ↦ ?_⟩
  · simp [norm_prod, hd']
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
    exact R.mul_mem (R.prod_mem fun _ _ ↦ hd _) (hm i)

variable [IsUltrametricDist Z] {E k : Subfield Z} {R : Subring Z}

theorem residue_generates
    (hd : (Subfield.closure (R : Set Z)).topologicalClosure = E) (hr : AllRadii R)
    (F : Subfield (ResidueRing E)) (h : ∀ x : E, ↑x ∈ R → ‖x‖ = 1 → residue x ∈ F) :
    F = ⊤ := by
  refine top_unique ?_
  intro a _
  obtain ⟨x, -, rfl⟩ := exists_residue a
  by_cases hx0 : residue x = 0
  · rw [hx0]
    exact F.zero_mem
  have hx := residue_ne_zero.mp hx0
  let K := Subfield.closure (R : Set Z)
  have hle : K ≤ E := hd ▸ K.le_topologicalClosure
  have hxK : (x : Z) ∈ closure (K : Set Z) := by
    change (x : Z) ∈ K.topologicalClosure
    exact (show K.topologicalClosure = E from hd).symm ▸ x.property
  obtain ⟨z, hz, hz'⟩ := Metric.mem_closure_iff.mp hxK _ zero_lt_one
  let y : E := ⟨z, hle hz⟩
  have hyx : ‖y - x‖ < 1 := by
    rw [norm_sub_rev, ← dist_eq_norm_sub]
    exact hz'
  have hy : ‖y‖ = 1 := (Ultrametric.norm_eq (hyx.trans_eq hx.symm)).trans hx
  rw [← (residue_eq_residue hy.le hx.le).mpr hyx]
  obtain ⟨d, hdR, hd', hdR'⟩ := exists_norm_one_denominator R hr hz
  let b : E := ⟨d, hle (Subfield.subset_closure hdR)⟩
  have hb : ‖b‖ = 1 := hd'
  have hby : residue (b * y) ∈ F := h (b * y) hdR' (by rw [norm_mul, hb, hy, one_mul])
  have hdiv := F.div_mem hby (h b hdR hb)
  rwa [residue_mul hb.le hy.le, mul_div_cancel_left₀ _ (residue_ne_zero.mpr hb)] at hdiv

variable {p : ℕ} [Fact p.Prime] [CharP Z p]

/-- If a subring with all radii has dense fraction field, the residue
has a p-basis given by residues of elements already in that subring. -/
theorem exists_residue_pBasis_in_subring {n : ℕ}
    (hd : (Subfield.closure (R : Set Z)).topologicalClosure = E) (hr : AllRadii R)
    (h : pRank p (ResidueRing E) = n) :
    ∃ μ : Fin n → E, (∀ i, ↑(μ i) ∈ R) ∧ IsPBasis p (fun i ↦ residue (μ i)) := by
  let s : Set (ResidueRing E) := {a | ∃ x : E, ↑x ∈ R ∧ residue x = a}
  have hs : pField p s = ⊤ :=
    residue_generates hd hr _ (fun x hx _ ↦ subset_pField (s := s) ⟨x, hx, rfl⟩)
  obtain ⟨y, hy, hy'⟩ := exists_isPBasis_mem h hs
  choose x hx hx' using hy'
  rw [← funext hx'] at hy
  exact ⟨x, hx, hy⟩

/-- For a topologically generating set over a field with all radii, integral
elements in the generated subring suffice to lift a residue p-basis. -/
theorem exists_residue_pBasis_in_closure {s : Set Z}
    (hd : (Subfield.closure (k ∪ s)).topologicalClosure = E) (hr : AllRadii k)
    (h : pRank p E ≠ ⊤) :
    ∃ (m : ℕ) (μ : Fin m → UnitBall E),
      (∀ i, ((μ i : E) : Z) ∈ Subring.closure (k ∪ s)) ∧
      IsPBasis p (fun i ↦ ResidueRing.mk (μ i)) := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top h (pRank_residue_le p E))
  let R := Subring.closure (k ∪ s)
  have eq : Subfield.closure (k ∪ s) = Subfield.closure (R : Set Z) :=
    le_antisymm (Subfield.closure_mono Subring.subset_closure)
      (Subfield.closure_le.mpr (Subfield.subring_closure_le _))
  rw [eq] at hd
  have hr' : AllRadii R := by
    refine ⟨fun r h ↦ ?_⟩
    obtain ⟨x, hx⟩ := AllRadii.exists_norm_eq (R := k) r h
    exact ⟨⟨x, Subring.subset_closure (Or.inl x.property)⟩, hx⟩
  obtain ⟨x, hx, hb⟩ := exists_residue_pBasis_in_subring hd hr' hn.symm
  let μ (i) : UnitBall E := ⟨x i, (norm_eq_one_of_independent_residues hb.independent i).le⟩
  refine ⟨n, μ, hx, ?_⟩
  simp only [← residue_coe]
  exact hb

/-- If finite p-rank is preserved under reduction, an orthonormal p-basis
can be chosen in any subring with all radii and dense fractions. -/
theorem exists_isOrthonormalPBasis_dense {n : ℕ}
    (hd : (Subfield.closure (R : Set Z)).topologicalClosure = E) (hr : AllRadii R)
    (hp : ∃ a : Fin n → E, IsPBasis p a)
    (hf : ∃ a : Fin n → ResidueRing E, IsPIndependent p a) :
    ∃ a : Fin n → E, IsOrthonormalPBasis p a ∧ ∀ i, ↑(a i) ∈ R := by
  obtain ⟨x, hx⟩ := hp
  obtain ⟨y, hy⟩ := hf
  have heq : pRank p (ResidueRing E) = n := by
    rw [← Nat.card_fin n]
    exact le_antisymm ((pRank_residue_le p E).trans_eq hx.pRank_eq) hy.card_le_pRank
  obtain ⟨a, ha, hb⟩ := exists_residue_pBasis_in_subring hd hr heq
  exact ⟨a, isOrthonormalPBasis_of_residue hb.independent hx.pRank_eq.le, ha⟩

end OAI.RingTheory.Frobenius
end
-- <<< OAI.RingTheory.Frobenius.ResidueBasis


-- >>> OAI.RingTheory.Frobenius.ResidueExtension
section
/-!
# Finite extensions and residue p-rank

Realize the residue fields of subfields of an ultrametric field inside its residue
field. Independent residue vectors lift to independent vectors, so finite extensions
induce finite residue extensions. The latter preserve p-rank. An orthonormal p-basis
supplies generators of the residue subfield over its p-th powers.
-/

section
noncomputable section

namespace OAI.RingTheory.Frobenius

open OAI.Analysis.Nonarchimedean Reduction
open scoped OAI.Analysis.Nonarchimedean.Unramified

universe u

section Subfields
variable {Z : Type u} [Field Z] {A B C : Subfield Z}

/-- Subfield inclusion with finite degree. -/
def FiniteSubfieldExtension (A B : Subfield Z) : Prop :=
  ∃ _ : Fact (A ≤ B), FiniteDimensional A B

theorem FiniteSubfieldExtension.le (h : FiniteSubfieldExtension A B) : A ≤ B :=
  h.choose.out

theorem FiniteSubfieldExtension.mk (A B : Subfield Z) [Fact (A ≤ B)] [FiniteDimensional A B] :
    FiniteSubfieldExtension A B :=
  ⟨inferInstance, inferInstance⟩

theorem FiniteSubfieldExtension.refl (A : Subfield Z) : FiniteSubfieldExtension A A :=
  ⟨⟨le_rfl⟩, inferInstanceAs (Module.Finite A A)⟩

theorem FiniteSubfieldExtension.trans (h : FiniteSubfieldExtension A B) (h' :
    FiniteSubfieldExtension B C) : FiniteSubfieldExtension A C := by
  have : Fact (A ≤ C) := ⟨h.le.trans h'.le⟩
  obtain ⟨_, _⟩ := h
  obtain ⟨_, _⟩ := h'
  exact ⟨this, FiniteDimensional.trans A B C⟩

theorem FiniteSubfieldExtension.adjoin {s : Set Z} (hs : s.Finite)
    (ha : ∀ x ∈ s, IsAlgebraic A x) :
    FiniteSubfieldExtension A (A ⊔ Subfield.closure s) := by
  have he : (IntermediateField.adjoin A s).toSubfield = A ⊔ Subfield.closure s := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_union,
      show Set.range (algebraMap A Z) = ↑A from Subtype.range_coe, Subfield.closure_eq]
  rw [← he]
  have := hs.to_subtype
  exact ⟨⟨he.symm ▸ le_sup_left⟩, IntermediateField.finiteDimensional_adjoin
    (fun x hx ↦ (ha x hx).isIntegral)⟩

theorem FiniteSubfieldExtension.extend (h : FiniteSubfieldExtension A B) (hAC : A ≤ C) :
    FiniteSubfieldExtension C (C ⊔ B) := by
  obtain ⟨hAB, hfin⟩ := h
  have : Fact (A ≤ C) := ⟨hAC⟩
  let b := Module.finBasis A B
  let s := Set.range (B.subtype ∘ b)
  have he : C ⊔ B = C ⊔ Subfield.closure s := by
    refine le_antisymm (sup_le le_sup_left ?_) (sup_le_sup le_rfl (Subfield.closure_le.mpr ?_))
    · intro x hx
      rw [show x = B.subtype ⟨x, hx⟩ from rfl, ← b.sum_repr ⟨x, hx⟩, map_sum]
      refine sum_mem fun i _ ↦ ?_
      rw [Algebra.smul_def, map_mul]
      exact mul_mem (SetLike.le_def.mp le_sup_left (hAC (b.repr _ i).property))
        (SetLike.le_def.mp le_sup_right (Subfield.subset_closure ⟨i, rfl⟩))
    · exact Set.range_subset_iff.mpr (fun i ↦ (b i).property)
  rw [he]
  apply FiniteSubfieldExtension.adjoin (Set.finite_range _)
  rintro _ ⟨i, rfl⟩
  exact ((IsAlgebraic.of_finite A (b i)).algHom (IsScalarTower.toAlgHom A B Z)).tower_top C

variable {p : ℕ}

theorem FiniteSubfieldExtension.pRank [Fact p.Prime] [CharP Z p] (h : FiniteSubfieldExtension A B) :
    pRank p B = pRank p A := by
  obtain ⟨_, _⟩ := h
  exact pRank_eq_of_finite p A B

end Subfields

/-! ### Residue fields inside the residue of the ambient field -/

variable {Z : Type u} [NormedField Z] [IsUltrametricDist Z]

def residueInclusion (A : Subfield Z) : ResidueRing A →+* ResidueRing Z :=
  ResidueRing.map ⟨A.subtype, fun _ ↦ le_rfl⟩

theorem residueInclusion_residue (A : Subfield Z) (x : A) :
    residueInclusion A (residue x) = residue (x : Z) :=
  (residue_map_of_isometry _ (fun _ _ ↦ rfl) _).symm

/-- The canonical copy of the residue field of `A` inside that of `Z`. -/
def residueSubfield (A : Subfield Z) : Subfield (ResidueRing Z) :=
  (residueInclusion A).fieldRange

variable {A B : Subfield Z} {p : ℕ}

theorem residue_mem_residueSubfield {x : Z} (hx : x ∈ A) : residue x ∈ residueSubfield A :=
  ⟨_, residueInclusion_residue _ ⟨x, hx⟩⟩

theorem residueSubfield_lift {x : ResidueRing Z} (hx : x ∈ residueSubfield A) :
    ∃ y ∈ A, ‖y‖ ≤ 1 ∧ residue y = x := by
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := exists_residue z
  exact ⟨y, y.property, hy, (residueInclusion_residue A y).symm⟩

theorem residueSubfield_mono : Monotone (residueSubfield (Z := Z)) := by
  intro A B h x hx
  obtain ⟨_, hy, _, rfl⟩ := residueSubfield_lift hx
  exact residue_mem_residueSubfield (h hy)

def residueSubfieldEquiv (A : Subfield Z) : ResidueRing A ≃+* residueSubfield A :=
  (residueInclusion A).rangeRestrictFieldEquiv

theorem pRank_residueSubfield (A : Subfield Z) : pRank p (ResidueRing A) = pRank p (residueSubfield A) :=
  pRank_ringEquiv p (residueSubfieldEquiv A)

private theorem linearIndependent_lift [Fact (A ≤ B)] [Fact (residueSubfield A ≤ residueSubfield B)]
    {ι : Type u} (b : ι → residueSubfield B) (h : LinearIndependent (residueSubfield A) b)
    (v : ι → B) (hv : ∀ i, ‖(v i : Z)‖ ≤ 1) (hb : ∀ i, residue (v i : Z) = (b i : ResidueRing Z)) :
    LinearIndependent A v := by
  refine linearIndependent_iff'.mpr fun s c hc i hi ↦ ?_
  by_contra hi0
  obtain ⟨j, hj, hm⟩ := Finset.exists_max_image s (fun i ↦ ‖c i‖) ⟨i, hi⟩
  have hjp : 0 < ‖c j‖ := (norm_pos_iff.mpr hi0).trans_le (hm i hi)
  let a (i : ι) := (c j : Z)⁻¹ * c i
  have ha i (hi : i ∈ s) : ‖a i‖ ≤ 1 := by
    unfold a
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ (show 0 < ‖(c j : Z)‖ from hjp), mul_one]
    exact hm i hi
  have hz : ∑ i ∈ s, a i * (v i : Z) = 0 := by
    simp only [a, mul_assoc, ← Finset.mul_sum]
    change _ * ∑ i ∈ s, B.subtype (c i • v i) = 0
    rw [← map_sum, hc, map_zero, mul_zero]
  let d (i : ι) : residueSubfield A := ⟨residue (a i), residue_mem_residueSubfield
    (mul_mem (inv_mem (c j).property) (c i).property)⟩
  have H : ∑ i ∈ s, d i • b i = 0 := by
    apply (residueSubfield B).subtype.injective
    rw [map_sum, map_zero, ← residue_zero, ← hz, residue_sum]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [residue_mul (ha i hi) (hv i), hb]; rfl
    · intro i hi
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ha i hi)).trans (hv i)
  have hj0 : residue (a j) = 0 :=
    congrArg Subtype.val (linearIndependent_iff'.mp h s d H j hj)
  rw [show a j = 1 from inv_mul_cancel₀ (norm_pos_iff.mp hjp), residue_one] at hj0
  exact one_ne_zero hj0

theorem FiniteSubfieldExtension.on_residue (h : FiniteSubfieldExtension A B) :
    FiniteSubfieldExtension (residueSubfield A) (residueSubfield B) := by
  have : Fact (residueSubfield A ≤ residueSubfield B) := ⟨residueSubfield_mono h.le⟩
  obtain ⟨_, _⟩ := h
  let b := Module.Free.chooseBasis (residueSubfield A) (residueSubfield B)
  choose v hm hv hb using fun i ↦ residueSubfield_lift (b i).property
  have := (linearIndependent_lift b b.linearIndependent (fun i ↦ ⟨v i, hm i⟩) hv hb).finite
  exact ⟨inferInstance, Module.Finite.of_basis b⟩

theorem FiniteSubfieldExtension.reduction_infinite (h : FiniteSubfieldExtension A B)
    (hi : Infinite (ResidueRing B)) : Infinite (ResidueRing A) := by
  refine ⟨fun hf ↦ ?_⟩
  have : Finite (residueSubfield A) := Finite.of_injective (residueSubfieldEquiv A).symm
      (residueSubfieldEquiv A).symm.injective
  obtain ⟨_, _⟩ := h.on_residue
  have : Finite (residueSubfield B) := Module.finite_of_finite (residueSubfield A)
  have := Finite.of_injective (residueSubfieldEquiv B) (residueSubfieldEquiv B).injective
  exact hi.false

variable [Fact p.Prime] [CharP Z p]

theorem IsOrthonormalPBasis.residueSubfield_le {F : Subfield Z} {ι : Type} [Finite ι] {x : ι → F}
    (h : IsOrthonormalPBasis p x) {P : Subfield (ResidueRing Z)}
    (hp : ∀ z ∈ residueSubfield F, z ^ p ∈ P) (hx : ∀ i, Reduction.residue (x i : Z) ∈ P) :
    residueSubfield F ≤ P := by
  rintro _ ⟨z, rfl⟩
  exact h.residue.spanning.map_mem (residueInclusion F) P (fun a ↦ hp _ ⟨_, rfl⟩)
    (fun i ↦ (residueInclusion_residue F (x i)).symm ▸ hx i) z

end OAI.RingTheory.Frobenius
end
-- <<< OAI.RingTheory.Frobenius.ResidueExtension


-- >>> OAI.AlgebraicGeometry.Resolution.Arcs.DefectField
section
/-!
# Residue p-rank defect and the coordinate fields

The rational field and its saturated extension are subfields of a common
ambient field. We track the residue p-rank after adjoining all the original
coordinates to successive base fields and completing. The induction removes a
coordinate while preserving full residue p-rank in this completion. At the
last step this would give full rank in the original field, contrary to the defect.
-/

open OAI.RingTheory.Frobenius OAI.RingTheory OAI.Analysis.Nonarchimedean Reduction
open scoped OAI.Analysis.Nonarchimedean.Unramified

section
noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs

universe u

/-- A field with residue rank defect and no potent arc, together with a saturated
extension. Both are represented as subfields of `Z`. -/
structure DefectField (p n : ℕ) (Z : Type u) [NormedField Z] [IsUltrametricDist Z] where
  /-- The perfect ground field containing elements of every positive norm. -/
  ground : Subfield Z
  /-- The rational field. -/
  rational : Subfield Z
  /-- Its metric ultrapower, stable under diagonalization. -/
  ultrapower : Subfield Z
  coordinates : Fin n → Z
  saturation : Saturation Z
  residueRank : ℕ
  /-- Integral lifts of a p-basis of the residue field. -/
  markers : Fin residueRank → UnitBall rational
  ground_le : ground ≤ rational
  coordinates_mem : ∀ i, coordinates i ∈ rational
  perfect : PerfectRing ground p
  radii : AllRadii ground
  dense_eq : (Subfield.closure (ground ∪ Set.range coordinates)).topologicalClosure = rational
  pBasis : IsPBasis p (fun i ↦ (⟨coordinates i, coordinates_mem i⟩ : rational))
  defect : ¬ ∃ a : Fin n → ResidueRing rational, IsPIndependent p a
  no_potent_arc : ¬ ∃ f : rational →+* PowerSeries rational, IsPotentArc 1 f
  rational_le : rational ≤ ultrapower
  diagonalStable : saturation.DiagonalStable ultrapower
  isMetricUltrapower : Saturation.IsMetricUltrapower (Subfield.inclusion rational_le)
  markers_mem : ∀ i, ((markers i : rational) : Z) ∈ Subring.closure (ground ∪ Set.range coordinates)
  markers_pBasis : IsPBasis p (fun i ↦ ResidueRing.mk (markers i))

namespace DefectField

section Coordinates

variable {p n : ℕ} {Z : Type u} [NormedField Z] [IsUltrametricDist Z]
  (s : DefectField p n Z) {ι : Type}

/-! ## Generated rings and fields -/

def marker (i : Fin s.residueRank) : Z :=
  (s.markers i : s.rational)

def coordinateRing (X : ι → Z) : Subring Z :=
  Subring.closure (s.ground ∪ Set.range X)

def allCoordinateRing : Subring Z :=
  s.coordinateRing s.coordinates

def coordinateField (X : ι → Z) : Subfield Z :=
  Subfield.closure (s.ground ∪ Set.range X)

def generatedField (D : Subfield Z) : Subfield Z :=
  Subfield.closure (D ∪ Set.range s.coordinates)

/-- Adjoin all the original coordinates to `D` and take the closure in `Z`. -/
def completedField (D : Subfield Z) : Subfield Z :=
  (s.generatedField D).topologicalClosure

/-- A subfamily of the original coordinates, raised individually to powers of Frobenius. -/
def PoweredCoordinates (X : ι → Z) : Prop :=
  ∃ (e : ι ↪ Fin n) (a : ι → ℕ), ∀ i, X i = s.coordinates (e i) ^ p ^ a i

/-- The intermediate field `D` has the powered coordinates `X` as p-basis. -/
structure CoordinateBasis [Finite ι] (X : ι → Z) (D : Subfield Z) : Prop where
  powered : s.PoweredCoordinates X
  mem : ∀ i, X i ∈ D
  pBasis : IsPBasis p (fun i ↦ (⟨X i, mem i⟩ : D))
  ground_le : s.ground ≤ D
  le : D ≤ s.ultrapower

/-- The completed field has residue p-rank at least the original dimension. -/
def FullResidueRank (D : Subfield Z) : Prop :=
  ∃ a : Fin n → ResidueRing (s.completedField D), IsPIndependent p a

/-- A coordinate basis in a spherically complete field with infinite residue field. -/
structure CompleteCoordinateBasis [Finite ι] (X : ι → Z) (D : Subfield Z) : Prop
    extends s.CoordinateBasis X D where
  full : s.FullResidueRank D
  sphericallyComplete : SphericallyComplete D
  infinite : Infinite (ResidueRing D)

/-- A complete coordinate basis in a subfield closed under diagonalization. -/
structure AdmissibleBasis [Finite ι] (X : ι → Z) (D : Subfield Z) : Prop
    extends s.CompleteCoordinateBasis X D where
  diagonalStable : s.saturation.DiagonalStable D

/-! ## Inclusions and completeness -/

variable (X : ι → Z) (D : Subfield Z)

theorem ground_le_coordinateRing : s.ground.toSubring ≤ s.coordinateRing X :=
  fun _ ha ↦ Subring.subset_closure (Or.inl ha)

theorem mem_coordinateRing (i : ι) : X i ∈ s.coordinateRing X :=
  Subring.subset_closure (Or.inr ⟨_, rfl⟩)

theorem coordinates_mem_allCoordinateRing (i : Fin n) : s.coordinates i ∈ s.allCoordinateRing :=
  s.mem_coordinateRing _ _

theorem marker_mem_allCoordinateRing (i : Fin s.residueRank) : s.marker i ∈ s.allCoordinateRing :=
  s.markers_mem i

theorem norm_marker (i : Fin s.residueRank) : ‖s.marker i‖ ≤ 1 :=
  (s.markers i).norm_le

theorem allCoordinateRing_le : s.allCoordinateRing ≤ s.rational.toSubring :=
  Subring.closure_le.mpr (Set.union_subset s.ground_le (Set.range_subset_iff.mpr s.coordinates_mem))

theorem coordinateRing_le_coordinateField : s.coordinateRing X ≤ (s.coordinateField X).toSubring :=
  Subring.closure_le.mpr Subfield.subset_closure

theorem coordinateField_le_iff : s.coordinateField X ≤ D ↔ s.coordinateRing X ≤ D.toSubring :=
  Subfield.closure_le.trans Subring.closure_le.symm

theorem le_generatedField : D ≤ s.generatedField D :=
  fun _ ha ↦ Subfield.subset_closure (Or.inl ha)

theorem coordinates_mem_generatedField (i : Fin n) : s.coordinates i ∈ s.generatedField D :=
  Subfield.subset_closure (Or.inr ⟨_, rfl⟩)

theorem generatedField_le_iff (H : Subfield Z) :
    s.generatedField D ≤ H ↔ D ≤ H ∧ ∀ i, s.coordinates i ∈ H :=
  Subfield.closure_le.trans <| Set.union_subset_iff.trans <|
    and_congr_right' Set.range_subset_iff

theorem generatedField_le_completedField : s.generatedField D ≤ s.completedField D :=
  (s.generatedField D).le_topologicalClosure

theorem le_completedField : D ≤ s.completedField D :=
  le_trans (s.le_generatedField D) (s.generatedField_le_completedField D)

theorem coordinates_mem_completedField (i : Fin n) : s.coordinates i ∈ s.completedField D :=
  s.generatedField_le_completedField D (s.coordinates_mem_generatedField D i)

theorem isClosed_completedField : IsClosed (s.completedField D : Set Z) :=
  (s.generatedField D).isClosed_topologicalClosure

theorem completedField_le {H : Subfield Z} (h : D ≤ H) (hr : ∀ i, s.coordinates i ∈ H)
    (hc : IsClosed (H : Set Z)) : s.completedField D ≤ H :=
  (s.generatedField D).topologicalClosure_minimal ((s.generatedField_le_iff D H).mpr ⟨h, hr⟩) hc

theorem completedField_mono : Monotone s.completedField :=
  fun _ _ h ↦ s.completedField_le _ (h.trans (s.le_completedField _))
      (s.coordinates_mem_completedField _) (s.isClosed_completedField _)

theorem completedField_ground : s.completedField s.ground = s.rational :=
  s.dense_eq

theorem rational_le_completedField (h : s.ground ≤ D) : s.rational ≤ s.completedField D :=
  s.completedField_ground ▸ s.completedField_mono h

def inclusion : D →+* s.completedField D :=
  Subfield.inclusion (s.le_completedField D)

def completedCoordinate (i : Fin n) : s.completedField D :=
  ⟨_, s.coordinates_mem_completedField D i⟩

instance : Fact (D ≤ s.completedField D) := ⟨s.le_completedField D⟩

instance : Fact (s.ground ≤ s.rational) := ⟨s.ground_le⟩
instance : Fact (s.rational ≤ s.ultrapower) := ⟨s.rational_le⟩

instance [CompleteSpace Z] : CompleteSpace (s.completedField D) :=
  (s.isClosed_completedField D).completeSpace_coe

instance [CompleteSpace Z] : CompleteSpace s.rational := by rw [← s.completedField_ground]; infer_instance

instance : SphericallyComplete s.ultrapower :=
  s.diagonalStable.sphericallyComplete

theorem completedField_le_ultrapower (h : D ≤ s.ultrapower) : s.completedField D ≤ s.ultrapower :=
  s.completedField_le D h (fun i ↦ s.rational_le (s.coordinates_mem i))
    (completeSpace_coe_iff_isComplete.mp (inferInstanceAs (CompleteSpace s.ultrapower))).isClosed

instance : AllRadii s.ground := s.radii

theorem radii_of_le (h : s.ground ≤ D) : AllRadii D := by
  refine ⟨fun r hr ↦ ?_⟩
  obtain ⟨x, hx⟩ := AllRadii.exists_norm_eq (R := s.ground) r hr
  exact ⟨Subfield.inclusion h x, hx⟩

instance : AllRadii s.rational :=
  s.radii_of_le s.rational s.ground_le

instance : AllRadii s.ultrapower :=
  s.radii_of_le s.ultrapower (s.ground_le.trans s.rational_le)

instance [AllRadii D] : AllRadii (s.completedField D) := by
  refine ⟨fun r hr ↦ ?_⟩
  obtain ⟨x, hx⟩ := AllRadii.exists_norm_eq (R := D) r hr
  exact ⟨s.inclusion D x, hx⟩

theorem poweredCoordinates_self : s.PoweredCoordinates s.coordinates :=
  ⟨.refl _, fun _ ↦ 0, by simp⟩

variable {s X D}

theorem PoweredCoordinates.mem_allCoordinateRing (h : s.PoweredCoordinates X) (i : ι) :
    X i ∈ s.allCoordinateRing := by
  obtain ⟨e, a, he⟩ := h
  rw [he]
  exact pow_mem (s.coordinates_mem_allCoordinateRing _) _

theorem PoweredCoordinates.coordinateRing_le (h : s.PoweredCoordinates X) :
    s.coordinateRing X ≤ s.allCoordinateRing :=
  Subring.closure_le.mpr (Set.union_subset (s.ground_le_coordinateRing _)
      (Set.range_subset_iff.mpr h.mem_allCoordinateRing))

variable [Finite ι]

theorem CoordinateBasis.coordinateField_le (h : s.CoordinateBasis X D) : s.coordinateField X ≤ D :=
  Subfield.closure_le.mpr (Set.union_subset h.ground_le (Set.range_subset_iff.mpr h.mem))

theorem CoordinateBasis.coordinateRing_le (h : s.CoordinateBasis X D) : s.coordinateRing X ≤ D.toSubring :=
  (s.coordinateField_le_iff X D).mp h.coordinateField_le

theorem CoordinateBasis.rational_le (h : s.CoordinateBasis X D) : s.rational ≤ s.completedField D :=
  s.rational_le_completedField D h.ground_le

theorem CoordinateBasis.allCoordinateRing_le (h : s.CoordinateBasis X D) :
    s.allCoordinateRing ≤ (s.completedField D).toSubring :=
  fun _ hx ↦ h.rational_le (s.allCoordinateRing_le hx)

theorem CoordinateBasis.completedField_le (h : s.CoordinateBasis X D) : s.completedField D ≤ s.ultrapower :=
  s.completedField_le_ultrapower D h.le

theorem CoordinateBasis.radii (h : s.CoordinateBasis X D) : AllRadii D :=
  s.radii_of_le D h.ground_le

theorem CoordinateBasis.coordinateRing_ind (h : s.CoordinateBasis X D) (T : Subring D)
    (hk : ∀ x : D, (x : Z) ∈ s.ground → x ∈ T)
    (hX : ∀ x : D, (x : Z) ∈ Set.range X → x ∈ T)
    (x : D) (hx : (x : Z) ∈ s.coordinateRing X) : x ∈ T := by
  have H : s.coordinateRing X ≤ T.map D.subtype := by
    refine Subring.closure_le.mpr (Set.union_subset ?_ ?_)
    · exact fun a ha ↦ ⟨⟨a, h.ground_le ha⟩, hk _ ha, rfl⟩
    · exact Set.range_subset_iff.mpr fun i ↦ ⟨⟨_, h.mem i⟩, hX _ ⟨i, rfl⟩, rfl⟩
  obtain ⟨y, hy, he⟩ := H hx
  exact (show y = x from Subtype.ext he) ▸ hy

end Coordinates

/-! ## Extending p-bases to completed fields -/

section Bases

variable {p n : ℕ} {Z : Type u} [NormedField Z] [IsUltrametricDist Z]
    {ι : Type} [Finite ι]
variable {s : DefectField p n Z} {X : ι → Z} {D : Subfield Z}
    {κ : Type} [Finite κ] {x : κ → s.rational}

theorem CoordinateBasis.monomialBound_map (h : s.CoordinateBasis X D) {c : ℝ} (hx : PMonomialBound p x c) :
    PMonomialBound p (Subfield.inclusion h.rational_le ∘ x) c :=
  .of_map (Subfield.inclusion h.completedField_le) (fun _ ↦ rfl)
      (s.isMetricUltrapower.hasNormApproximation.monomialBound hx)

theorem CoordinateBasis.iInf {D : ℕ → Subfield Z} (h : ∀ i, s.CoordinateBasis X (D i)) (ha : Antitone D) :
    s.CoordinateBasis X (⨅ i, D i) where
  powered := (h 0).powered
  mem i := Subfield.mem_iInf.mpr fun j ↦ (h j).mem i
  pBasis := isPBasis_iInf D ha.directed_ge X (fun j ↦ (h j).mem) (fun j ↦ (h j).pBasis)
  ground_le := le_iInf fun i ↦ (h i).ground_le
  le := iInf_le_of_le 0 (h 0).le

variable [Fact p.Prime] [CharP Z p]

theorem CoordinateBasis.exists_orthonormalPBasis [SphericallyComplete D] (h : s.CoordinateBasis X D) :
    ∃ b : Fin (Nat.card ι) → D, IsOrthonormalPBasis p b := by
  have := h.radii
  exact exists_isOrthonormalPBasis_spherical h.pBasis.pRank_eq

theorem CompleteCoordinateBasis.exists_orthonormalPBasis (h : s.CompleteCoordinateBasis X D) :
    ∃ b : Fin (Nat.card ι) → D, IsOrthonormalPBasis p b := by
  have := h.sphericallyComplete
  exact h.toCoordinateBasis.exists_orthonormalPBasis

variable [CompleteSpace Z]

theorem CoordinateBasis.pBasis_map (h : s.CoordinateBasis X D) (hx : IsPBasis p x) :
    IsPBasis p (Subfield.inclusion h.rational_le ∘ x) := by
  rw [isPBasis_iff]
  constructor
  · exact .of_map (Subfield.inclusion h.completedField_le) (s.isMetricUltrapower.pBasis hx).independent
      (RingHom.injective _)
  let u := Set.range (Subfield.inclusion h.rational_le ∘ x)
  have hclosed : IsClosed (pField p u : Set (s.completedField D)) := by
    have heq : (pField p u : Set (s.completedField D)) =
        Set.range (pSum p (Subfield.inclusion h.rational_le ∘ x)) := Set.ext fun _ ↦ mem_pField_range
    rw [heq]
    exact isClosed_range_pSum ..
  have hE : ∀ a : s.rational, Subfield.inclusion h.rational_le a ∈ pField p u :=
    hx.spanning.map_mem_pField _ (fun i ↦ subset_pField ⟨i, rfl⟩)
  have hD : ∀ a : D, s.inclusion D a ∈ pField p u :=
    h.pBasis.spanning.map_mem_pField _ (fun i ↦ hE ⟨_,
        s.allCoordinateRing_le (h.powered.mem_allCoordinateRing i)⟩)
  have H : s.completedField D ≤ (pField p u).map (s.completedField D).subtype :=
    s.completedField_le D (fun a ha ↦ ⟨_, hD ⟨a, ha⟩, rfl⟩)
      (fun i ↦ ⟨_, hE ⟨_, s.coordinates_mem i⟩, rfl⟩)
      ((s.isClosed_completedField D).isClosedEmbedding_subtypeVal.isClosedMap _ hclosed)
  intro a
  obtain ⟨z, hz, he⟩ := H a.property
  exact (show z = a from Subtype.ext he) ▸ mem_pField_range.mp hz

theorem CoordinateBasis.pBasis_completedField (h : s.CoordinateBasis X D) :
    IsPBasis p (s.completedCoordinate D) :=
  (show Subfield.inclusion h.rational_le ∘ (fun i ↦ ⟨_, s.coordinates_mem i⟩) = s.completedCoordinate D from rfl) ▸
    h.pBasis_map s.pBasis

end Bases

/-!
## Passing full residue rank to smaller subfields

A finite extension of bases gives a finite extension of their completed coordinate
fields. In particular full residue rank descends to a subfield of finite index.
More generally it descends if the old residue field is generated over its p-th
powers by residues from a finite extension of the new completed field.
-/

open OAI.Analysis.Nonarchimedean.NormedSpace

section Finite

variable {Z : Type u} [NormedField Z] [IsUltrametricDist Z] {p : ℕ}

variable {n : ℕ} {s : DefectField p n Z} {C D : Subfield Z}
    {ι : Type} [Finite ι] {X : ι → Z}
    [CompleteSpace Z]

theorem finiteExtension_completedField (h : FiniteSubfieldExtension C D) :
    FiniteSubfieldExtension (s.completedField C) (s.completedField D) := by
  have he : FiniteSubfieldExtension (s.completedField C) (s.completedField C ⊔ D) :=
      h.extend (s.le_completedField C)
  have hc : IsClosed (↑(s.completedField C ⊔ D) : Set Z) := by
    obtain ⟨_, _⟩ := he
    exact (completeSpace_coe_iff_isComplete.mp
      (finiteDimensional_complete (s.completedField C) (↥(s.completedField C ⊔ D)))).isClosed
  have heq : s.completedField D = s.completedField C ⊔ D := le_antisymm
    (s.completedField_le D le_sup_right (fun i ↦ he.le (s.coordinates_mem_completedField C i)) hc)
    (sup_le (s.completedField_mono h.le) (s.le_completedField D))
  rwa [heq]

variable [Fact p.Prime] [CharP Z p]

omit [CompleteSpace Z] in
theorem fullResidueRank_iff : s.FullResidueRank C ↔ n ≤ pRank p (residueSubfield (s.completedField C)) := by
  rw [← pRank_residueSubfield]
  exact ⟨fun ⟨_, ha⟩ ↦ by simpa only [Nat.card_fin] using ha.card_le_pRank,
    fun h ↦ exists_isPIndependent h⟩

variable [Fact (C ≤ D)] [FiniteDimensional C D]

theorem FullResidueRank.of_finite_extension (h : s.FullResidueRank D) : s.FullResidueRank C := by
  rwa [fullResidueRank_iff, ← (finiteExtension_completedField (s := s) (.mk C D)).on_residue.pRank,
    ← fullResidueRank_iff]

theorem AdmissibleBasis.of_finite_extension (h : s.AdmissibleBasis X D) (ha : s.saturation.DiagonalStable C)
    (hr : s.coordinateRing X ≤ C.toSubring) : s.AdmissibleBasis X C where
  powered := h.powered
  mem i := hr (s.mem_coordinateRing X i)
  ground_le := (s.ground_le_coordinateRing X).trans hr
  le := (Fact.out : C ≤ D).trans h.le
  pBasis := by
    apply IsPIndependent.isPBasis
    · exact .of_map (Subfield.inclusion (Fact.out : C ≤ D)) h.pBasis.independent
        (RingHom.injective _)
    · rw [← (FiniteSubfieldExtension.mk C D).pRank, h.pBasis.pRank_eq]
  full := h.full.of_finite_extension
  sphericallyComplete := ha.sphericallyComplete
  infinite := (FiniteSubfieldExtension.mk C D).reduction_infinite h.infinite
  diagonalStable := ha

end Finite

section

variable {p : ℕ} [Fact p.Prime] {Z : Type u} [Field Z]
variable [CharP Z p] {A T : Subfield Z}

private theorem pRank_le_of_generates (h : T ≤ A)
    (gen : ∀ P : Subfield Z, (∀ z ∈ A, z ^ p ∈ P) → T ≤ P → A ≤ P) :
    pRank p A ≤ pRank p T := by
  rcases eq_or_ne (pRank p T) ⊤ with he | he
  · exact he.symm ▸ le_top
  obtain ⟨n, x, hx⟩ := exists_isPBasis_of_finite_pRank he
  let y := Subfield.inclusion h ∘ x
  rw [hx.pRank_eq]
  refine IsPSpanning.pRank_le_card (x := y) ?_
  rw [isPSpanning_iff_pField_eq_top]
  let P := (pField p (Set.range y)).map A.subtype
  have hp : ∀ z ∈ A, z ^ p ∈ P :=
    fun z hz ↦ ⟨_, pow_mem_pField _ _ (⟨z, hz⟩ : A), rfl⟩
  have ht : ∀ a : T, (a : Z) ∈ P :=
    hx.spanning.map_mem T.subtype P (fun a ↦ hp _ (h a.property))
      (fun i ↦ ⟨_, subset_pField ⟨i, rfl⟩, rfl⟩)
  refine top_unique fun a _ ↦ ?_
  obtain ⟨v, hv, he⟩ := gen P hp (fun z hz ↦ ht ⟨_, hz⟩) a.property
  exact (show v = a from Subtype.ext he) ▸ hv

end

variable {p n : ℕ} [Fact p.Prime] {Z : Type u} [NormedField Z]
  [IsUltrametricDist Z] [CharP Z p]

variable {s : DefectField p n Z} {C D : Subfield Z}

/-- A criterion for descent of full residue p-rank. We suppose:
* the residue of the enlarged old base `D'` is p-generated, in compositum,
  by the residue of `s.completedField C` (where `C` is the proposed new base);
* the residue of `s.completedField D` is p-generated, in compositum, by that of `D'` and
  of a finite extension `T` of `s.completedField C`.

Then fullness descends. -/
theorem descend_fullResidueRank (h : s.FullResidueRank D) (hCD : C ≤ D)
    (D' T : Subfield Z) (hD : FiniteSubfieldExtension D D') (hT :
        FiniteSubfieldExtension (s.completedField C) T)
    (gD : ∀ P : Subfield (ResidueRing Z), (∀ z ∈ residueSubfield D', z ^ p ∈ P) →
      residueSubfield (s.completedField C) ≤ P → residueSubfield D' ≤ P)
    (gL : ∀ P : Subfield (ResidueRing Z), (∀ z ∈ residueSubfield (s.completedField D), z ^ p ∈ P) →
      residueSubfield D' ≤ P → residueSubfield T ≤ P → residueSubfield (s.completedField D) ≤ P) :
    s.FullResidueRank C := by
  -- The residue compositum is p-generated by the residue of T,
  -- and finite over the residue of the completed field over D.
  have hL := hD.on_residue.extend (residueSubfield_mono (s.le_completedField D))
  have he := hL.trans (hT.on_residue.extend ((residueSubfield_mono
      (s.completedField_mono hCD)).trans hL.le))
  rw [fullResidueRank_iff, ← he.pRank] at h
  rw [fullResidueRank_iff, ← hT.on_residue.pRank]
  refine h.trans (pRank_le_of_generates le_sup_right fun P hp ht ↦ ?_)
  have hd : residueSubfield D' ≤ P := gD _ (fun z hz ↦ hp z
    (SetLike.le_def.mp (le_sup_right.trans le_sup_left) hz)) (hT.on_residue.le.trans ht)
  have hl := gL _ (fun z hz ↦ hp z (he.le hz)) hd ht
  exact sup_le (sup_le hl hd) ht

end DefectField
end OAI.AlgebraicGeometry.Resolution.Arcs
end
-- <<< OAI.AlgebraicGeometry.Resolution.Arcs.DefectField


-- >>> OAI.RingTheory.Frobenius.SeparatingBasis
section
/-!
# p-rank versus transcendence degree

For a finitely generated field extension, the p-rank increases by the
transcendence degree (`pRank_eq_add_enatTrdeg`). In general the right-hand
side gives an upper bound.

In particular, for a finitely generated extension of a perfect field
the p-rank is the transcendence degree (`pRank_eq_enatTrdeg`), and a p-basis
is the same as a separating transcendence basis
(`isPBasis_iff_isTranscendenceBasis_and_isSeparable`).
-/

noncomputable section

namespace OAI.RingTheory.Frobenius

open OAI.RingTheory.Dimension

open IntermediateField

variable {p : ℕ} [Fact p.Prime] {k K : Type*} [Field k] [CharP k p] [Field K] [Algebra k K]
variable {ι σ : Type*} [Finite ι] [Finite σ] {x : ι → k} {y : σ → K}

/-! ## p-rank -/

section
variable (p k K)

theorem pRank_eq_zero_iff : pRank p k = 0 ↔ PerfectRing k p := by
  rw [← isPBasis_iff_perfectRing (x := (Fin.elim0 : Fin 0 → k))]
  refine ⟨fun h => (isPIndependent_field_empty p _).isPBasis (h.le.trans bot_le),
    fun h => ?_⟩
  rw [h.pRank_eq, Nat.card_fin, Nat.cast_zero]

theorem pRank_eq_zero [PerfectRing k p] : pRank p k = 0 :=
  (pRank_eq_zero_iff p k).mpr inferInstance

variable (σ) in
theorem pRank_fractionRing_mvPolynomial :
    pRank p (FractionRing (MvPolynomial σ k)) = pRank p k + Nat.card σ := by
  let R := MvPolynomial σ k
  let F := FractionRing R
  have := charP_of_injective_algebraMap (algebraMap k F).injective p
  change pRank p F = _
  by_cases hf : pRank p k = ⊤
  · have hle : pRank p k ≤ pRank p F := by
      rw [pRank_le_iff]
      intro n x hx
      have h := ((hx.mvPolynomial σ).localization (nonZeroDivisors R) F).card_le_pRank
      rw [Nat.card_sum, Nat.card_fin, Nat.cast_add] at h
      exact le_self_add.trans h
    rw [hf] at hle ⊢
    rw [top_unique hle, top_add]
  obtain ⟨n, x, hx⟩ := exists_isPBasis_of_finite_pRank hf
  have h := (hx.mvPolynomial σ).localization (nonZeroDivisors R) F
  rw [h.pRank_eq, hx.pRank_eq, Nat.card_sum, Nat.cast_add]

variable {k K} in
theorem pRank_adjoin (hy : AlgebraicIndependent k y) :
    pRank p (adjoin k (Set.range y)) = pRank p k + Nat.card σ :=
  (pRank_ringEquiv p hy.aevalEquivField.symm.toRingEquiv).trans
    (pRank_fractionRing_mvPolynomial p k σ)

theorem pRank_le_add_enatTrdeg : pRank p K ≤ pRank p k + enatTrdeg k K := by
  by_cases hf : enatTrdeg k K = ⊤
  · rw [hf, add_top]; exact le_top
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hf
  obtain ⟨y, hy⟩ := exists_isTranscendenceBasis_fin hn.symm
  let E := adjoin k (Set.range y)
  have := charP_of_injective_algebraMap (algebraMap k E).injective p
  have : Algebra.IsAlgebraic E K := hy.isAlgebraic_field
  rw [enatTrdeg_eq_card hy, ENat.card_eq_coe_natCard, ← pRank_adjoin p hy.1]
  exact pRank_le_of_isAlgebraic p E K

theorem pRank_le_enatTrdeg [PerfectRing k p] : pRank p K ≤ enatTrdeg k K := by
  simpa only [pRank_eq_zero p k, zero_add] using pRank_le_add_enatTrdeg p k K

variable [Algebra.EssFiniteType k K]

theorem pRank_eq_add_enatTrdeg : pRank p K = pRank p k + enatTrdeg k K := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (enatTrdeg_lt_top k K).ne
  obtain ⟨y, hy⟩ := exists_isTranscendenceBasis_fin hn.symm
  let E := adjoin k (Set.range y)
  have := charP_of_injective_algebraMap (algebraMap k E).injective p
  have : Module.Finite E K := finite_of_isTranscendenceBasis hy
  rw [enatTrdeg_eq_card hy, ENat.card_eq_coe_natCard, ← pRank_adjoin p hy.1]
  exact pRank_eq_of_finite p E K

theorem pRank_eq_enatTrdeg [PerfectRing k p] : pRank p K = enatTrdeg k K := by
  rw [pRank_eq_add_enatTrdeg p k K, pRank_eq_zero p k, zero_add]

theorem pRank_lt_top [PerfectRing k p] : pRank p K < ⊤ := by
  rw [pRank_eq_enatTrdeg p k K]
  exact enatTrdeg_lt_top k K

end

/-! ## Separating transcendence bases -/

theorem IsPSpanning.isSeparable_intermediateField
    (hy : IsPSpanning p y) (E : IntermediateField k K)
    [Algebra.EssFiniteType E K]
    (hm : ∀ i, y i ∈ E) :
    Algebra.IsSeparable E K := by
  have := charP_of_injective_algebraMap (algebraMap k E).injective p
  let z (i : σ) : E := ⟨y i, hm i⟩
  exact IsPSpanning.isSeparable (x := z) hy

variable (k) in
theorem IsPSpanning.isSeparable_adjoin [Algebra.EssFiniteType k K]
    (hy : IsPSpanning p y) :
    Algebra.IsSeparable (adjoin k (Set.range y)) K := by
  have := Algebra.EssFiniteType.of_comp k (adjoin k (Set.range y)) K
  exact hy.isSeparable_intermediateField _ fun i => subset_adjoin _ _ ⟨i, rfl⟩

open MvPolynomial in
/-- Extend a p-basis along a separating transcendence basis. -/
theorem IsPBasis.of_isSeparable_adjoin
    (hx : IsPBasis p x) (hy : AlgebraicIndependent k y)
    (hs : Algebra.IsSeparable (adjoin k (Set.range y)) K) :
    IsPBasis p (Sum.elim (fun i => algebraMap k K (x i)) y) := by
  let R := MvPolynomial σ k
  let F := FractionRing R
  let E := adjoin k (Set.range y)
  have : Algebra.IsSeparable E K := hs
  have := charP_of_injective_algebraMap (algebraMap k E).injective p
  let e : F ≃ₐ[k] E := hy.aevalEquivField
  have he (P : R) : algebraMap E K (e (algebraMap R F P)) = aeval y P :=
    hy.aevalEquivField_algebraMap_apply_coe P
  have hz := ((hx.mvPolynomial σ).localization (nonZeroDivisors R) F).map e e.bijective
  have heq : Sum.elim (fun i => algebraMap k K (x i)) y =
      fun i => algebraMap E K (e (algebraMap R F
        (Sum.elim (fun j => C (x j)) X i))) := by
    funext i
    rw [he]
    cases i with
    | inl j => exact (aeval_C y (x j)).symm
    | inr j => exact (aeval_X (R := k) y j).symm
  rw [heq]
  exact hz.of_isSeparable K

theorem IsPBasis.sum_iff [Algebra.EssFiniteType k K]
    (hx : IsPBasis p x) :
    IsPBasis p (Sum.elim (fun i => algebraMap k K (x i)) y) ↔
      IsTranscendenceBasis k y ∧ Algebra.IsSeparable (adjoin k (Set.range y)) K := by
  refine ⟨fun h => ?_, fun hy => hx.of_isSeparable_adjoin hy.1.1 hy.2⟩
  have hi := h.independent.algebraicIndependent_of_sum hx.spanning
  let E := adjoin k (Set.range y)
  have := Algebra.EssFiniteType.of_comp k E K
  have : Algebra.IsSeparable E K := by
    apply h.spanning.isSeparable_intermediateField
    rintro (i | j)
    · exact E.algebraMap_mem (x i)
    · exact subset_adjoin _ _ ⟨j, rfl⟩
  rw [hi.isTranscendenceBasis_iff_isAlgebraic, isAlgebraic_adjoin_iff_fieldAdjoin]
  exact ⟨inferInstanceAs (Algebra.IsAlgebraic E K), this⟩

variable [PerfectRing k p]

variable (p) in
theorem isPBasis_of_isSeparable_adjoin (hy : AlgebraicIndependent k y)
    (hs : Algebra.IsSeparable (adjoin k (Set.range y)) K) :
    IsPBasis p y :=
  ((isPBasis_of_perfectRing p (Fin.elim0 : Fin 0 → k)).of_isSeparable_adjoin hy hs).reindex
    (Equiv.emptySum (Fin 0) σ).symm

variable [Algebra.EssFiniteType k K]

variable (k) in
theorem IsPBasis.isTranscendenceBasis (hy : IsPBasis p y) :
    IsTranscendenceBasis k y := by
  have := hy.spanning.isSeparable_adjoin k
  rw [(hy.independent.algebraicIndependent k).isTranscendenceBasis_iff_isAlgebraic,
      isAlgebraic_adjoin_iff_fieldAdjoin]
  infer_instance

variable (p k) in
theorem isPBasis_iff_isTranscendenceBasis_and_isSeparable :
    IsPBasis p y ↔
      IsTranscendenceBasis k y ∧ Algebra.IsSeparable (adjoin k (Set.range y)) K :=
  ⟨fun h => ⟨h.isTranscendenceBasis k, h.spanning.isSeparable_adjoin k⟩,
    fun h => isPBasis_of_isSeparable_adjoin p h.1.1 h.2⟩

end OAI.RingTheory.Frobenius
end
-- <<< OAI.RingTheory.Frobenius.SeparatingBasis


-- >>> OAI.RingTheory.Grading.Coaction
section
/-!
# Explicit gradings

`G : Grading Γ A` grades the commutative ring `A` by an additive commutative monoid `Γ`.
It is explicit data (several gradings or actions can be used on a single ring).

* `G.coaction : A →+* AddMonoidAlgebra A Γ`, the character action
* `G.proj d : A →+ A` the degree-`d` projection
* `G.HasDegree d x`, homogeneous of degree `d`
* `G.IsHomogeneous x`, homogeneous
* `G.degreeSupport x`, degrees occurring
* `G.induction`, additive induction using `HasDegree`
* `G.DegreeZeroScalars k`, class saying `k` maps to degree zero
* `G.Respects H f`, map preserving degree

The coaction comes with an induction principle expressing that homogeneous elements
span the ring additively. This permits direct calculations in the ring and leaves the
choice of base field open.
-/

noncomputable section

namespace OAI.RingTheory

open AddMonoidAlgebra

/-- A grading on `A` by `Γ`, expressed via a toric coaction. -/
structure Grading (Γ A : Type*) [AddCommMonoid Γ] [CommRing A] where
  /-- The coaction; its coefficients are the homogeneous components. -/
  coaction : A →+* AddMonoidAlgebra A Γ
  /-- Homogeneous elements generate the underlying additive monoid. -/
  homogeneous_induction : ∀ P : A → Prop,
    (∀ d x, coaction x = single d x → P x) →
    (∀ x y, P x → P y → P (x + y)) → ∀ x, P x

namespace Grading

variable {Γ A B : Type*} [AddCommMonoid Γ] [CommRing A] [CommRing B]
  (G : Grading Γ A) (H : Grading Γ B)
  {d e : Γ} {x y : A}

/-- Homogeneous of degree `d`. Zero has every degree. -/
structure HasDegree (d : Γ) (x : A) : Prop where
  coaction : G.coaction x = single d x

/-- Homogeneous of some degree. -/
def IsHomogeneous (x : A) : Prop := ∃ d, G.HasDegree d x

/-- The homogeneous projection. -/

def proj (d : Γ) : A →+ A where
  toFun x := (G.coaction x).coeff d
  map_zero' := by simp
  map_add' _ _ := by simp

/-- The degrees occurring with nonzero projection. -/

def degreeSupport (x : A) : Finset Γ := (G.coaction x).coeff.support

theorem hasDegree_iff_coaction : G.HasDegree d x ↔ G.coaction x = single d x :=
  ⟨HasDegree.coaction, fun h => ⟨h⟩⟩

@[simp] theorem coeff_coaction (x : A) (d : Γ) :
    (G.coaction x).coeff d = G.proj d x := by rfl

@[simp] theorem support_coaction (x : A) : (G.coaction x).coeff.support = G.degreeSupport x := by rfl

@[simp] theorem mem_degreeSupport : d ∈ G.degreeSupport x ↔ G.proj d x ≠ 0 :=
  Finsupp.mem_support_iff

/-- Additive induction on elements by homogeneous generators. -/

theorem induction {motive : A → Prop} (x : A)
    (deg : ∀ d x, G.HasDegree d x → motive x)
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x :=
  G.homogeneous_induction motive (fun d x h => deg d x ⟨h⟩) add x

@[simp] theorem hasDegree_zero (d : Γ) : G.HasDegree d 0 := ⟨by simp⟩
@[simp] theorem hasDegree_one : G.HasDegree 0 1 := ⟨by rw [map_one, one_def]⟩

@[simp] theorem hasDegree_natCast (n : ℕ) : G.HasDegree 0 n :=
  ⟨by rw [map_natCast, natCast_def]⟩

@[simp] theorem hasDegree_ofNat (n : ℕ) [n.AtLeastTwo] : G.HasDegree 0 ofNat(n) := G.hasDegree_natCast n

@[simp] theorem hasDegree_intCast (n : ℤ) : G.HasDegree 0 n :=
  ⟨by rw [map_intCast, intCast_def]⟩

section
variable {G}

theorem HasDegree.isHomogeneous (h : G.HasDegree d x) : G.IsHomogeneous x := ⟨d, h⟩

theorem HasDegree.unique (h : G.HasDegree d x) (h' : G.HasDegree e x) (hne : x ≠ 0) : d = e :=
  (single_left_inj hne).mp (h.coaction.symm.trans h'.coaction)

theorem HasDegree.proj (h : G.HasDegree d x) [Decidable (d = e)] :
    G.proj e x = if d = e then x else 0 := by
  rw [← coeff_coaction, h.coaction, coeff_single, Finsupp.single_apply]

theorem HasDegree.proj_eq (h : G.HasDegree d x) : G.proj d x = x := by
  classical rw [h.proj, ite_eq_left rfl]

theorem HasDegree.proj_eq_zero (h : G.HasDegree d x) (hne : d ≠ e) : G.proj e x = 0 := by
  classical rw [h.proj, ite_eq_right hne]

theorem HasDegree.add (hx : G.HasDegree d x) (hy : G.HasDegree d y) : G.HasDegree d (x + y) :=
  ⟨by rw [map_add, hx.coaction, hy.coaction, single_add]⟩

theorem HasDegree.neg (hx : G.HasDegree d x) : G.HasDegree d (-x) :=
  ⟨by rw [map_neg, hx.coaction, single_neg]⟩

theorem HasDegree.sub (hx : G.HasDegree d x) (hy : G.HasDegree d y) : G.HasDegree d (x - y) :=
  ⟨by rw [map_sub, hx.coaction, hy.coaction, single_sub]⟩

theorem HasDegree.mul (hx : G.HasDegree d x) (hy : G.HasDegree e y) : G.HasDegree (d + e) (x * y) :=
  ⟨by rw [map_mul, hx.coaction, hy.coaction, single_mul_single]⟩

theorem HasDegree.pow (hx : G.HasDegree d x) (n : ℕ) : G.HasDegree (n • d) (x ^ n) :=
  ⟨by rw [map_pow, hx.coaction, single_pow]⟩

end

/-- The degree-`d` piece. -/
def homogeneousSubgroup (d : Γ) : AddSubgroup A := {
  carrier := {x | G.HasDegree d x}
, add_mem' := HasDegree.add
  zero_mem' := G.hasDegree_zero d
  neg_mem' := HasDegree.neg
}

@[simp] theorem mem_homogeneousSubgroup : x ∈ G.homogeneousSubgroup d ↔ G.HasDegree d x := Iff.rfl

@[simp] theorem hasDegree_neg : G.HasDegree d (-x) ↔ G.HasDegree d x :=
  ⟨fun h => neg_neg x ▸ h.neg, HasDegree.neg⟩

theorem hasDegree_sum {ι : Type*} {s : Finset ι} {f : ι → A}
    (h : ∀ i ∈ s, G.HasDegree d (f i)) : G.HasDegree d (∑ i ∈ s, f i) :=
  Finset.sum_induction f (G.HasDegree d) (fun _ _ => HasDegree.add) (G.hasDegree_zero d) h

theorem hasDegree_prod {ι : Type*} {s : Finset ι} {w : ι → Γ} {f : ι → A}
    (h : ∀ i ∈ s, G.HasDegree (w i) (f i)) : G.HasDegree (∑ i ∈ s, w i) (∏ i ∈ s, f i) :=
  ⟨by
    rw [map_prod, ← prod_single]
    exact Finset.prod_congr rfl fun i hi => (h i hi).coaction⟩

@[simp] theorem isHomogeneous_zero : G.IsHomogeneous 0 := (G.hasDegree_zero 0).isHomogeneous
@[simp] theorem isHomogeneous_one : G.IsHomogeneous 1 := G.hasDegree_one.isHomogeneous

section
variable {G}

theorem IsHomogeneous.mul (hx : G.IsHomogeneous x) (hy : G.IsHomogeneous y) : G.IsHomogeneous (x * y) := by
  obtain ⟨_, hx⟩ := hx
  obtain ⟨_, hy⟩ := hy
  exact (hx.mul hy).isHomogeneous

theorem IsHomogeneous.pow (hx : G.IsHomogeneous x) (n : ℕ) : G.IsHomogeneous (x ^ n) := by
  obtain ⟨_, hx⟩ := hx
  exact (hx.pow n).isHomogeneous

end

@[simp] theorem isHomogeneous_neg : G.IsHomogeneous (-x) ↔ G.IsHomogeneous x := by
  simp [IsHomogeneous]

theorem isHomogeneous_prod {ι : Type*} {s : Finset ι} {f : ι → A}
    (h : ∀ i ∈ s, G.IsHomogeneous (f i)) : G.IsHomogeneous (∏ i ∈ s, f i) :=
  Finset.prod_induction f G.IsHomogeneous (fun _ _ => IsHomogeneous.mul) G.isHomogeneous_one h

/-! ## Projection decomposition -/

@[simp] theorem hasDegree_proj (d : Γ) (x : A) : G.HasDegree d (G.proj d x) := by
  induction x using G.induction with
  | deg e x hx =>
    obtain rfl | h := eq_or_ne e d
    · rwa [hx.proj_eq]
    · rw [hx.proj_eq_zero h]; exact G.hasDegree_zero _
  | add _ _ hx hy => rw [map_add]; exact hx.add hy

@[simp] theorem isHomogeneous_proj (d : Γ) (x : A) : G.IsHomogeneous (G.proj d x) :=
  (G.hasDegree_proj d x).isHomogeneous

@[simp] theorem proj_eq_self : G.proj d x = x ↔ G.HasDegree d x :=
  ⟨fun h => h ▸ G.hasDegree_proj d x, HasDegree.proj_eq⟩

@[simp] theorem sum_proj (x : A) : ∑ i ∈ G.degreeSupport x, G.proj i x = x := by
  change (G.coaction x).coeff.sum (fun _ y => y) = x
  induction x using G.induction with
  | deg _ _ hx =>
    rw [hx.coaction, coeff_single, Finsupp.sum_single_index rfl]
  | add _ _ hx hy =>
    rw [map_add, coeff_add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hx, hy]

theorem coaction_injective : Function.Injective G.coaction := by
  have h (x) : (G.coaction x).coeff.sum (fun _ y => y) = x := G.sum_proj x
  intro x y hxy
  exact (h x).symm.trans <| by rw [hxy, h]

theorem proj_ext (h : ∀ d, G.proj d x = G.proj d y) : x = y :=
  G.coaction_injective (AddMonoidAlgebra.ext (Finsupp.ext h))

theorem sum_proj_of_subset {s : Finset Γ} (hs : G.degreeSupport x ⊆ s) :
    ∑ d ∈ s, G.proj d x = x := by
  refine (Finset.sum_subset hs ?_).symm.trans (G.sum_proj x)
  intro d _ hd
  simpa using hd

@[simp] theorem degreeSupport_zero : G.degreeSupport 0 = ∅ := by ext; simp

@[simp] theorem degreeSupport_nonempty : (G.degreeSupport x).Nonempty ↔ x ≠ 0 := by
  constructor
  · rintro h rfl; simp at h
  · contrapose!
    intro h
    have he : G.degreeSupport x = ∅ := by simpa using h
    rw [← G.sum_proj x, he, Finset.sum_empty]

variable {G} in
theorem HasDegree.degreeSupport_eq (hx : G.HasDegree d x) (hne : x ≠ 0) : G.degreeSupport x = {d} := by
  ext e
  obtain rfl | h := eq_or_ne d e
  · simp [hx.proj_eq, hne]
  · simp [hx.proj_eq_zero h, Ne.symm h]

theorem proj_mul [DecidableEq Γ] (d : Γ) (x y : A) :
    G.proj d (x * y) =
      ∑ i ∈ G.degreeSupport x, ∑ j ∈ G.degreeSupport y, if i + j = d then G.proj i x * G.proj j y else 0 := by
  rw [← coeff_coaction, map_mul]
  exact coeff_mul ..

section
variable {G}

theorem HasDegree.proj_mul [IsCancelAdd Γ] (hx : G.HasDegree d x) (e : Γ) (y : A) :
    G.proj (d + e) (x * y) = x * G.proj e y := by
  rw [← coeff_coaction, map_mul, hx.coaction, coeff_single_mul_add, coeff_coaction]

theorem HasDegree.proj_mul_right [IsCancelAdd Γ] (hy : G.HasDegree e y) (d : Γ) (x : A) :
    G.proj (d + e) (x * y) = G.proj d x * y := by
  rw [← coeff_coaction, map_mul, hy.coaction, coeff_mul_single_add, coeff_coaction]

theorem HasDegree.proj_mul_of_zero (hx : G.HasDegree 0 x) (e : Γ) (y : A) :
    G.proj e (x * y) = x * G.proj e y := by
  rw [← coeff_coaction, map_mul, hx.coaction, coeff_single_zero_mul, coeff_coaction]

end

/-! ## Degree-zero scalars -/

section
variable (R : Type*) [CommRing R] [Algebra R A]

/-- Degree-zero scalars. -/
class DegreeZeroScalars : Prop where
  hasDegree (c : R) : G.HasDegree 0 (algebraMap R A c)

variable [G.DegreeZeroScalars R]

variable {R} in
@[simp] theorem hasDegree_algebraMap (c : R) : G.HasDegree 0 (algebraMap R A c) :=
  DegreeZeroScalars.hasDegree c

variable {G R} in
theorem HasDegree.smul (hx : G.HasDegree d x) (c : R) : G.HasDegree d (c • x) := by
  rw [Algebra.smul_def]
  simpa only [zero_add] using (G.hasDegree_algebraMap c).mul hx

/-- The degree-`d` space. -/
def homogeneousSubmodule (d : Γ) : Submodule R A where
  __ := G.homogeneousSubgroup d
  smul_mem' c _ h := HasDegree.smul h c

@[simp] theorem mem_homogeneousSubmodule : x ∈ G.homogeneousSubmodule R d ↔ G.HasDegree d x := Iff.rfl

variable {R} in
theorem proj_smul (d : Γ) (c : R) (x : A) :
    G.proj d (c • x) = c • G.proj d x := by
  rw [Algebra.smul_def, Algebra.smul_def, (G.hasDegree_algebraMap c).proj_mul_of_zero]

/-- Projection linear map. -/
def projLinear (d : Γ) : A →ₗ[R] A where
  __ := G.proj d
  map_smul' := G.proj_smul d

@[simp] theorem projLinear_apply (d : Γ) (x : A) :
    G.projLinear R d x = G.proj d x := rfl

end

instance : G.DegreeZeroScalars ℤ where
  hasDegree := G.hasDegree_intCast

/-! ## Degree-preserving maps -/

/-- A degree-preserving map. Usually applied to additive maps. -/
def Respects (f : A → B) : Prop := ∀ ⦃d x⦄, G.HasDegree d x → H.HasDegree d (f x)

namespace Respects
variable {G H}

/-- A degree-preserving map takes homogeneous elements to homogeneous elements. -/
theorem isHomogeneous {f : A → B} (hf : G.Respects H f) : G.IsHomogeneous x → H.IsHomogeneous (f x) := by
  rintro ⟨d, hx⟩
  exact (hf hx).isHomogeneous

variable {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B] {f : F}

theorem map_proj (hf : G.Respects H f) (d : Γ) (x : A) :
    f (G.proj d x) = H.proj d (f x) := by
  induction x using G.induction with
  | deg _ _ hx =>
    classical
    rw [hx.proj, (hf hx).proj]
    split
    · rfl
    · exact map_zero f
  | add _ _ ih jh => rw [map_add, map_add, map_add, map_add, ih, jh]

theorem hasDegree_iff (hf : G.Respects H f) (h : Function.Injective f) :
    H.HasDegree d (f x) ↔ G.HasDegree d x := by
  rw [← H.proj_eq_self, ← hf.map_proj, h.eq_iff, G.proj_eq_self]

theorem exists_of_surjective (hf : G.Respects H f) (h : Function.Surjective f)
    {z : B} (hz : H.HasDegree d z) : ∃ x, G.HasDegree d x ∧ f x = z := by
  obtain ⟨x, rfl⟩ := h z
  exact ⟨G.proj d x, G.hasDegree_proj .., (hf.map_proj d x).trans hz.proj_eq⟩

theorem injective (hf : G.Respects H f) (h : ∀ x, G.IsHomogeneous x → f x = 0 → x = 0) :
    Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine G.proj_ext fun d => ?_
  rw [map_zero]
  apply h _ (G.isHomogeneous_proj ..)
  rw [hf.map_proj, hx, map_zero]

end Respects

/-- A grading is determined by which elements are homogeneous, with their degrees. -/
theorem ext (G' : Grading Γ A)
    (h : ∀ d x, G.HasDegree d x → G'.HasDegree d x) : G = G' := by
  have h' : G.coaction = G'.coaction := by
    apply DFunLike.ext
    intro x
    induction x using G.induction with
    | deg d x hx => rw [hx.coaction, (h d x hx).coaction]
    | add _ _ ih jh => rw [map_add, map_add, ih, jh]
  cases G; cases G'; cases h'; rfl

section
variable [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ]

theorem proj_mul_max (hd : d ∈ G.degreeSupport x) (hd' : ∀ a ∈ G.degreeSupport x, a ≤ d)
    (he : e ∈ G.degreeSupport y) (he' : ∀ b ∈ G.degreeSupport y, b ≤ e) :
    G.proj (d + e) (x * y) = G.proj d x * G.proj e y := by
  rw [G.proj_mul, Finset.sum_eq_single_of_mem d hd]
  · rw [Finset.sum_eq_single_of_mem e he]
    · exact ite_eq_left rfl
    · intro b hb hbe
      exact ite_eq_right (add_lt_add_right (lt_of_le_of_ne (he' b hb) hbe) d).ne
  · intro a ha had
    apply Finset.sum_eq_zero
    intro b hb
    exact ite_eq_right (add_lt_add_of_lt_of_le (lt_of_le_of_ne (hd' a ha) had) (he' b hb)).ne

/-- To test for zero divisors it suffices to test homogeneous elements. -/
theorem noZeroDivisors (h : ∀ x y, G.IsHomogeneous x → G.IsHomogeneous y → x ≠ 0 → y ≠ 0 → x * y ≠ 0) :
    NoZeroDivisors A := by
  rw [noZeroDivisors_iff]
  intro x y hxy
  by_contra! hh
  obtain ⟨d, hd, hd'⟩ := Finset.exists_max_image _ id (G.degreeSupport_nonempty.mpr hh.1)
  obtain ⟨e, he, he'⟩ := Finset.exists_max_image _ id (G.degreeSupport_nonempty.mpr hh.2)
  exact h _ _ (G.isHomogeneous_proj ..) (G.isHomogeneous_proj ..)
    (G.mem_degreeSupport.mp hd) (G.mem_degreeSupport.mp he) (by rw [← G.proj_mul_max hd hd' he he', hxy, map_zero])

end
end Grading
end OAI.RingTheory
end
-- <<< OAI.RingTheory.Grading.Coaction


-- >>> OAI.RingTheory.Grading.Independence
section
/-!
# Independence of homogeneous elements

Nonzero homogeneous elements of distinct degrees are linearly independent
over the degree-zero scalars. Independence of the degrees over the integers
gives algebraic independence of the elements. Conversely, when each
homogeneous piece has dimension at most one, algebraic independence forces
independence of the degrees.
-/

section

open Function Set

open OAI.RingTheory.Dimension

namespace OAI.RingTheory.Grading

variable {Γ A k ι : Type*} [CommRing A] [CommRing k]

section Monoid

variable [AddCommMonoid Γ]

variable (G : Grading Γ A) {d : ι → Γ} {x : ι → A}

lemma hasDegree_monomialProduct (hx : ∀ i, G.HasDegree (d i) (x i)) (a : ι →₀ ℕ) :
    G.HasDegree (Finsupp.linearCombination ℕ d a) (monomialProduct x a) := by
  rw [Finsupp.linearCombination_apply, monomialProduct_def]
  exact G.hasDegree_prod (fun i _ => (hx i).pow _)

variable (k) [Algebra k A] [G.DegreeZeroScalars k]

lemma degreeZeroScalars_adjoin {s : Set A} (h : ∀ x ∈ s, G.HasDegree 0 x) : G.DegreeZeroScalars (Algebra.adjoin k s) where
  hasDegree := by
    rintro ⟨a, ha⟩
    change G.HasDegree 0 a
    induction ha using Algebra.adjoin_induction with
    | mem => exact h _ ‹_›
    | algebraMap => exact G.hasDegree_algebraMap _
    | add _ _ _ _ a b => exact a.add b
    | mul _ _ _ _ a b => simpa only [add_zero] using a.mul b

variable [IsDomain A] [FaithfulSMul k A]

lemma linearIndependent_of_injective (hx : ∀ i, G.HasDegree (d i) (x i))
    (hn : ∀ i, x i ≠ 0) (hd : Injective d) : LinearIndependent k x := by
  rw [linearIndependent_iff']
  intro s c h i hi
  replace h := congrArg (G.proj (d i)) h
  rw [map_zero, map_sum, Finset.sum_eq_single_of_mem i hi,
    ((hx i).smul _).proj_eq, Algebra.smul_def, mul_eq_zero] at h
  · exact (FaithfulSMul.algebraMap_injective k A)
      (by rw [h.resolve_right (hn i), map_zero])
  · exact fun j _ hji => ((hx j).smul _).proj_eq_zero (hd.ne hji)

lemma algebraicIndependent_of_nat (hx : ∀ i, G.HasDegree (d i) (x i))
    (hn : ∀ i, x i ≠ 0) (hd : LinearIndependent ℕ d) :
    AlgebraicIndependent k x := by
  rw [algebraicIndependent_iff_linearIndependent_monomialProduct]
  exact G.linearIndependent_of_injective k (G.hasDegree_monomialProduct hx) (monomialProduct_ne_zero hn) hd

lemma transcendental_of_injective {a : A} {g : Γ} (ha : G.HasDegree g a)
    (hn : a ≠ 0) (hg : Injective (fun n : ℕ => n • g)) :
    Transcendental k a := by
  rw [transcendental_iff_linearIndependent_pow]
  exact G.linearIndependent_of_injective k (fun _ => ha.pow _) (fun _ => pow_ne_zero _ hn) hg

end Monoid

section Group

variable [AddCommGroup Γ] (G : Grading Γ A) {d : ι → Γ} {x : ι → A}
variable (k) [Algebra k A] [G.DegreeZeroScalars k] [IsDomain A] [FaithfulSMul k A]

lemma algebraicIndependent (hx : ∀ i, G.HasDegree (d i) (x i))
    (hn : ∀ i, x i ≠ 0) (hd : LinearIndependent ℤ d) :
    AlgebraicIndependent k x :=
  G.algebraicIndependent_of_nat k hx hn (hd.restrict_scalars' _)

lemma transcendental_of_forall_nsmul_ne_zero {a : A} {g : Γ} (ha : G.HasDegree g a)
    (hn : a ≠ 0) (hg : ∀ n : ℕ, 0 < n → n • g ≠ 0) :
    Transcendental k a := by
  refine G.transcendental_of_injective k ha hn fun n m h => ?_
  change n • g = m • g at h
  rcases lt_trichotomy n m with he|he|he
  · exact (hg _ (Nat.sub_pos_of_lt he) (by rw [sub_nsmul _ he.le, ← h, add_neg_cancel])).elim
  · exact he
  · exact (hg _ (Nat.sub_pos_of_lt he) (by rw [sub_nsmul _ he.le, ← h, add_neg_cancel])).elim

variable {k} in
lemma exists_nsmul_eq_zero {a : A} {g : Γ} (ha : G.HasDegree g a)
    (hn : a ≠ 0) (halg : IsAlgebraic k a) :
    ∃ n : ℕ, 0 < n ∧ n • g = 0 := by
  by_contra! h
  exact G.transcendental_of_forall_nsmul_ne_zero k ha hn h halg

end Group

section

variable [AddCommMonoid Γ] (G : Grading Γ A) {d : ι → Γ} {x : ι → A}
variable [Algebra k A] [Nontrivial k]
variable (prop : ∀ {g a b}, G.HasDegree g a → G.HasDegree g b → b ≠ 0 → ∃ c : k, a = c • b)
include prop

lemma injective_of_linearIndependent (hx : ∀ i, G.HasDegree (d i) (x i))
    (hli : LinearIndependent k x) : Injective d := by
  intro i j hij
  obtain ⟨c, hc⟩ := prop (hij ▸ hx i) (hx j) (hli.ne_zero j)
  exact hli.eq_of_smul_apply_eq_smul_apply 1 c i j one_ne_zero (by rwa [one_smul])

lemma linearIndependent_nat_of_algebraicIndependent (hx : ∀ i, G.HasDegree (d i) (x i))
    (hai : AlgebraicIndependent k x) : LinearIndependent ℕ d :=
  G.injective_of_linearIndependent prop (G.hasDegree_monomialProduct hx)
    (AlgebraicIndependent.linearIndependent_monomialProduct hai)

end

end OAI.RingTheory.Grading
end
-- <<< OAI.RingTheory.Grading.Independence


-- >>> OAI.RingTheory.Grading.Regrading
section
/-!
# Regrading

`G.regrade φ` is pushforward along an additive monoid homomorphism `φ`.
The projection at `e` sums projections over the preimage;
the support maps onto the regraded support.
-/

noncomputable section

namespace OAI.RingTheory.Grading

open AddMonoidAlgebra

variable {Γ Δ Ω A B : Type*}
  [AddCommMonoid Γ] [AddCommMonoid Δ] [AddCommMonoid Ω]
  [CommRing A] [CommRing B]
  (G : Grading Γ A) (φ : Γ →+ Δ) {d : Γ} {e : Δ} {x : A}

/-- Pushforward of gradings. -/
def regrade : Grading Δ A where
  coaction := (mapDomainRingHom A φ).comp G.coaction
  homogeneous_induction _ hom add x := by
    refine G.induction x ?_ add
    intro d x hx
    apply hom (φ d)
    change mapDomain φ (G.coaction x) = _
    rw [hx.coaction, mapDomain_single]

theorem coaction_regrade (x : A) :
    (G.regrade φ).coaction x = mapDomain φ (G.coaction x) := by rfl

variable {G} in
theorem HasDegree.regrade (hx : G.HasDegree d x) :
    (G.regrade φ).HasDegree (φ d) x :=
  ⟨by rw [coaction_regrade, hx.coaction, mapDomain_single]⟩

variable {G} in
theorem IsHomogeneous.regrade (hx : G.IsHomogeneous x) : (G.regrade φ).IsHomogeneous x := by
  obtain ⟨_, hx⟩ := hx
  exact (hx.regrade φ).isHomogeneous

instance {R : Type*} [CommRing R] [Algebra R A] [G.DegreeZeroScalars R] :
    (G.regrade φ).DegreeZeroScalars R where
  hasDegree c := by simpa only [map_zero] using (G.hasDegree_algebraMap c).regrade φ

theorem proj_regrade [DecidableEq Δ] (e : Δ) (x : A) :
    (G.regrade φ).proj e x = ∑ d ∈ G.degreeSupport x with φ d = e, G.proj d x := by
  rw [Finset.sum_filter]
  conv_lhs => rw [← G.sum_proj x, map_sum]
  exact Finset.sum_congr rfl fun d _ => ((G.hasDegree_proj d x).regrade φ).proj

theorem proj_proj_regrade [DecidableEq Δ] (d : Γ) (e : Δ) (x : A) :
    G.proj d ((G.regrade φ).proj e x) = if φ d = e then G.proj d x else 0 := by
  induction x using G.induction with
  | deg i x hx =>
    rw [(hx.regrade φ).proj]
    obtain rfl | h := eq_or_ne i d
    · split <;> simp_all
    · rw [hx.proj_eq_zero h, ite_self]
      split
      · exact hx.proj_eq_zero h
      · exact map_zero _
  | add _ _ hx hy =>
    rw [map_add, map_add, hx, hy, map_add]
    split
    · rfl
    · rw [add_zero]

theorem hasDegree_regrade_iff :
    (G.regrade φ).HasDegree e x ↔ ∀ d ∈ G.degreeSupport x, φ d = e := by
  classical
  rw [← proj_eq_self]
  constructor
  · intro he d hd
    by_contra hn
    exact G.mem_degreeSupport.mp hd (by rw [← he, proj_proj_regrade, ite_eq_right hn])
  · intro h
    rw [proj_regrade, Finset.filter_true_of_mem h, sum_proj]

theorem mem_degreeSupport_regrade :
    e ∈ (G.regrade φ).degreeSupport x ↔ ∃ d ∈ G.degreeSupport x, φ d = e := by
  classical
  rw [mem_degreeSupport]
  constructor
  · intro h
    by_contra! hn
    apply h
    rw [proj_regrade, Finset.sum_filter]
    exact Finset.sum_eq_zero fun d hd => ite_eq_right (hn d hd)
  · rintro ⟨d, hd, rfl⟩ h0
    have h := G.proj_proj_regrade φ d (φ d) x
    rw [ite_eq_left rfl, h0, map_zero] at h
    exact G.mem_degreeSupport.mp hd h.symm

theorem degreeSupport_regrade [DecidableEq Δ] (x : A) :
    (G.regrade φ).degreeSupport x = (G.degreeSupport x).image φ := by
  ext
  rw [mem_degreeSupport_regrade, Finset.mem_image]

theorem respects_regrade_iff (H : Grading Δ B)
    {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B] (f : F) :
    (G.regrade φ).Respects H f ↔ ∀ d x, G.HasDegree d x → H.HasDegree (φ d) (f x) := by
  refine ⟨fun h _ _ hx => h (hx.regrade φ), ?_⟩
  intro h e x hx
  rw [← G.sum_proj x, map_sum]
  refine H.hasDegree_sum fun d hd => ?_
  rw [← (G.hasDegree_regrade_iff φ).mp hx d hd]
  exact h d _ (G.hasDegree_proj ..)

theorem regrade_eq (H : Grading Δ A)
    (h : ∀ d x, G.HasDegree d x → H.HasDegree (φ d) x) : G.regrade φ = H :=
  (G.regrade φ).ext H fun _ _ hx =>
    (G.respects_regrade_iff φ H (AddMonoidHom.id A)).mpr h hx

@[simp] theorem regrade_id : G.regrade (.id Γ) = G :=
  G.regrade_eq _ _ fun _ _ hx => hx

theorem regrade_comp (ψ : Δ →+ Ω) :
    G.regrade (ψ.comp φ) = (G.regrade φ).regrade ψ :=
  G.regrade_eq _ _ fun _ _ hx => (hx.regrade φ).regrade ψ

variable {G} in
theorem Respects.regrade {H : Grading Γ B}
    {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B] {f : F}
    (hf : G.Respects H f) :
    (G.regrade φ).Respects (H.regrade φ) f :=
  (G.respects_regrade_iff ..).mpr fun _ _ hx => (hf hx).regrade φ

section
variable {φ} (hinj : Function.Injective φ)
include hinj

theorem proj_regrade_of_injective (d : Γ) (x : A) :
    (G.regrade φ).proj (φ d) x = G.proj d x := by
  rw [← coeff_coaction, coaction_regrade, ← G.coeff_coaction]
  exact Finsupp.mapDomain_apply_of_injective hinj _ _

theorem hasDegree_regrade_of_injective :
    (G.regrade φ).HasDegree (φ d) x ↔ G.HasDegree d x := by
  rw [← proj_eq_self, proj_regrade_of_injective _ hinj, proj_eq_self]

theorem isHomogeneous_regrade_of_injective :
    (G.regrade φ).IsHomogeneous x ↔ G.IsHomogeneous x := by
  refine ⟨?_, IsHomogeneous.regrade φ⟩
  rintro ⟨e, hx⟩
  obtain rfl | h := eq_or_ne x 0
  · exact G.isHomogeneous_zero
  obtain ⟨d, hd⟩ := G.degreeSupport_nonempty.mpr h
  obtain rfl := (G.hasDegree_regrade_iff φ).mp hx d hd
  exact ((G.hasDegree_regrade_of_injective hinj).mp hx).isHomogeneous

end

end OAI.RingTheory.Grading
end
-- <<< OAI.RingTheory.Grading.Regrading


-- >>> OAI.RingTheory.IdealClosure
section
/-!
# Integral closure of ideals and eventual saturation

Nonzero principal ideals of a normal domain are integrally closed.
Integral closedness is preserved under localization. In a noetherian
domain, membership in high powers can be tested after multiplication
by powers of individual generators.
-/

namespace OAI.RingTheory

section
variable {R : Type*} [CommRing R]

/-- `x` is integral over `I` if it satisfies a monic equation of some degree `n`,
with coefficient of degree `i` in `I^(n-i)`. -/
def IntegralOverIdeal (I : Ideal R) (x : R) : Prop :=
  ∃ (n : ℕ) (c : ℕ → R), 0 < n ∧ (∀ i < n, c i ∈ I ^ (n - i)) ∧
    x ^ n + ∑ i ∈ Finset.range n, c i * x ^ i = 0

/-- `I` is integrally closed in `R`. -/
def IsIntegrallyClosedIdeal (I : Ideal R) : Prop :=
  ∀ x, IntegralOverIdeal I x → x ∈ I

end

open Ideal Finset

variable {R S : Type*} [CommRing R] [CommRing S]

-- Homogeneity of the integral equation.
private lemma scale {n : ℕ} {x : R} {c : ℕ → R}
    (hx : x ^ n + ∑ i ∈ range n, c i * x ^ i = 0)
    (u : R) (d : ℕ → R) (hd : ∀ i < n, d i = u ^ (n - i) * c i) :
    (u * x) ^ n + ∑ i ∈ range n, d i * (u * x) ^ i = 0 := by
  rw [mul_pow]
  convert congrArg (u ^ n * ·) hx using 1
  · rw [mul_add, mul_sum]
    refine congrArg (_ + ·) (sum_congr rfl fun i hi => ?_)
    rw [mem_range] at hi
    rw [mul_pow, hd _ hi, mul_mul_mul_comm, ← pow_add, Nat.sub_add_cancel hi.le]
  · rw [mul_zero]

lemma IntegralOverIdeal.map_le {x : R} {I : Ideal R} {J : Ideal S}
    (hx : IntegralOverIdeal I x) (f : R →+* S) (h : I.map f ≤ J) :
    IntegralOverIdeal J (f x) := by
  obtain ⟨n, c, hn, hc, e⟩ := hx
  refine ⟨n, fun i => f (c i), hn, ?_, ?_⟩
  · intro i hi
    have h' := Ideal.mem_map_of_mem f (hc i hi)
    rw [Ideal.map_pow] at h'
    exact pow_le_pow_left' h _ h'
  · simpa only [map_add, map_pow, map_sum, map_mul, map_zero] using congrArg f e

lemma IsIntegrallyClosedIdeal.map_equiv {I : Ideal R}
    (hI : IsIntegrallyClosedIdeal I) (e : R ≃+* S) :
    IsIntegrallyClosedIdeal (I.map e) := by
  intro y hy
  rw [← Ideal.symm_apply_mem_of_equiv_iff]
  exact hI _ (hy.map_le e.symm.toRingHom (Ideal.map_of_equiv e).le)

open Polynomial in
private lemma isIntegral_of_eq [Algebra R S] (x : S) (n : ℕ) (c : ℕ → R)
    (e : x ^ n + ∑ i ∈ range n, algebraMap R S (c i) * x ^ i = 0) :
    IsIntegral R x := by
  refine ⟨X ^ n + ∑ i ∈ range n, C (c i) * X ^ i, monic_X_pow_add ?_, ?_⟩
  · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff ?_).mpr ?_)
    · simp
    · intro i hi
      exact (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr (mem_range.mp hi))
  · simpa [← aeval_def] using e

/-- Nonzero principal ideals in a normal domain are integrally closed. -/
lemma integrallyClosed_principal [IsDomain R] [IsIntegrallyClosed R] {a : R} (ha : a ≠ 0) :
    IsIntegrallyClosedIdeal (span {a}) := by
  rintro x ⟨n, c, _, hc, e⟩
  have (i : ℕ) : ∃ d, i < n → c i = a ^ (n - i) * d := by
    by_cases hi : i < n
    · obtain h := hc i hi
      rw [span_singleton_pow, mem_span_singleton] at h
      exact ⟨_, fun _ => h.choose_spec⟩
    exact ⟨0, fun hi' => (hi hi').elim⟩
  choose d hd using this
  -- Divide the equation by `a ^ n` in the fraction field; the monic equation shows
  -- `x/a` is integral over the ring, hence belongs to it.
  let f := algebraMap R (FractionRing R)
  have hf : Function.Injective f := IsFractionRing.injective ..
  have hfa : f a ≠ 0 := (map_ne_zero_iff f hf).mpr ha
  have ht : IsIntegral R ((f a)⁻¹ * f x) := by
    refine isIntegral_of_eq _ n d (scale (c := fun i => f (c i)) ?_ _ _ ?_)
    · simpa only [map_add, map_pow, map_sum, map_mul, map_zero] using congrArg f e
    · intro i hi
      change f (d i) = ((f a)⁻¹) ^ (n - i) * f (c i)
      rw [hd i hi, map_mul, map_pow, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ hfa)]
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp ht
  change f b = _ at hb
  exact mem_span_singleton.mpr ⟨b, hf (by rw [map_mul, hb, mul_inv_cancel_left₀ hfa])⟩

/-- Integral closedness of an ideal in a domain localizes. -/
lemma IsIntegrallyClosedIdeal.localization [IsDomain R] [Nontrivial S] [Algebra R S]
    {I : Ideal R} (hI : IsIntegrallyClosedIdeal I) (M : Submonoid R) [IsLocalization M S] :
    IsIntegrallyClosedIdeal (I.map (algebraMap R S)) := by
  rintro x ⟨n, c, hn, hc, e⟩
  have hinj : Function.Injective (algebraMap R S) := by
    apply IsLocalization.injective S (M := M)
    apply le_nonZeroDivisors_of_noZeroDivisors
    intro h
    exact (IsLocalization.map_units S ⟨0, h⟩).ne_zero (map_zero _)
  -- Pick clearing denominators for all coefficients and for the root.
  have hcoeff (i : ℕ) :
      ∃ t : M, ∀ u : R, (t : R) ∣ u → i < n →
        ∃ y ∈ I ^ (n - i), algebraMap R S y = algebraMap R S u * c i := by
    by_cases hi : i < n
    · obtain h := hc i hi
      rw [← Ideal.map_pow, IsLocalization.mem_map_algebraMap_iff M] at h
      obtain ⟨⟨y, t⟩, h⟩ := h
      refine ⟨t, ?_⟩
      rintro _ ⟨v, rfl⟩ -
      refine ⟨v * y, mul_mem_left _ _ y.2, ?_⟩
      change c i * algebraMap R S (t : R) = algebraMap R S y at h
      rw [map_mul, ← h, map_mul]
      rw [mul_comm (c i), ← mul_assoc, mul_comm (algebraMap R S v) (algebraMap R S t)]
    · exact ⟨1, fun _ _ hi' => (hi hi').elim⟩
  choose t ht using hcoeff
  obtain ⟨⟨y₀, u₀⟩, h₀⟩ := IsLocalization.surj M x
  let v := ∏ i ∈ range n, t i
  let u := v * u₀
  let y := (v : R) * y₀
  have hy : algebraMap R S y = algebraMap R S u * x := by
    change x * algebraMap R S u₀ = algebraMap R S y₀ at h₀
    rw [show y = (v : R) * y₀ from rfl, show (u : R) = (v : R) * u₀ from rfl]
    rw [map_mul, ← h₀, map_mul]
    rw [mul_comm x, ← mul_assoc]
  have (i : ℕ) : ∃ d, i < n → d ∈ I ^ (n - i) ∧
      algebraMap R S d = (algebraMap R S u) ^ (n - i) * c i := by
    rw [← map_pow]
    by_cases hi : i < n
    · have h : t i ∣ u := dvd_mul_of_dvd_left (dvd_prod_of_mem _ (mem_range.mpr hi)) _
      have h' : (t i : R) ∣ (u : R) ^ (n - i) :=
        (map_dvd M.subtype h).trans (dvd_pow_self _ (by omega))
      exact (ht i _ h' hi).imp fun _ hd _ => hd
    · exact ⟨0, fun hi' => (hi hi').elim⟩
  choose d hd using this
  -- Thus `y = u * x` is integral over `I`.
  have ymem : y ∈ I := by
    apply hI
    refine ⟨n, d, hn, fun i hi => (hd i hi).1, hinj ?_⟩
    simp only [map_add, map_pow, map_sum, map_mul, map_zero, hy]
    exact scale e _ _ (fun i hi => (hd i hi).2)
  exact (IsLocalization.mem_map_algebraMap_iff M _).mpr
    ⟨(⟨y, ymem⟩, u), by rw [mul_comm]; exact hy.symm⟩

private lemma le_colon_iff {I J K : Ideal R} : J ≤ K.colon I ↔ J * I ≤ K := by
  rw [mul_le]
  exact ⟨fun h _ hr => Submodule.mem_colon.mp (h hr),
    fun h _ hr => Submodule.mem_colon.mpr (h _ hr)⟩

/-- Sections of a high twist on the blowup agree with power-filtration pieces,
in pure ideal form. Namely, if `x * g ^ n ∈ I ^ (d + n)` for each `g` of some generating
set of `I` and some `n` depending on `g`, then `x ∈ I ^ d`.

First we prove `K d := (I ^ (d + 1) : I) ≤ I ^ d` by stabilizing the filtration `K`
after multiplication by a nonzero element of `I`. Then we remove the exponents on
the `g` by Noetherian induction on the ideal `(I ^ (d + 1) : x)`. -/
theorem eventually_mem_pow_of_generators [IsNoetherianRing R] [IsDomain R]
    (I : Ideal R) (hI : I ≠ ⊥) :
    ∃ N, ∀ (S : Set R), span S = I → ∀ d ≥ N, ∀ x : R,
      (∀ g ∈ S, ∃ n : ℕ, g ^ n * x ∈ I ^ (d + n)) → x ∈ I ^ d := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  let K (d : ℕ) := (I ^ (d + 1)).colon I
  have colon (d : ℕ) : K d * I ≤ I ^ (d + 1) := le_colon_iff.mp le_rfl
  let F : I.Filtration R :=
    { N := fun d => K d * span {a}
      mono := fun _ => mul_le_mul_left
        (Submodule.colon_mono (pow_le_pow_right (Nat.le_succ _)) Set.Subset.rfl) _
      smul_le := fun d => by
        change I * (_ * _) ≤ _ * _
        rw [← mul_assoc]
        refine mul_le_mul_left (le_colon_iff.mpr ?_) _
        rw [mul_assoc, pow_succ' I (d + 1)]
        exact mul_le_mul_right (colon _) _ }
  have st : F.Stable := by
    apply (I.stableFiltration_stable I).of_le
    intro d
    change K d * span {a} ≤ I ^ d * I
    rw [← pow_succ]
    exact (mul_le_mul_right (I.span_singleton_le_iff_mem.mpr ha) _).trans (colon d)
  obtain ⟨d₀, hd₀⟩ := st
  have le (d : ℕ) (hd : d₀ + 1 ≤ d) : K d ≤ I ^ d := by
    cases d with
    | zero => omega
    | succ d =>
      have eq := hd₀ d (by omega)
      change I * (K d * span {a}) = K (d + 1) * span {a} at eq
      rw [← mul_assoc, span_singleton_mul_left_inj ha0] at eq
      rw [← eq, mul_comm]
      exact colon d
  refine ⟨d₀ + 1, fun S hS d hd x hx => ?_⟩
  induction hJ : (I ^ (d + 1)).colon {x} using WellFoundedGT.induction generalizing d x with
  | ind J ih =>
    subst J
    apply le d hd
    apply Submodule.mem_colon.mpr
    suffices I ≤ (I ^ (d + 1)).colon {x} from fun s hs => by
      rw [smul_eq_mul, mul_comm]
      exact Submodule.mem_colon_singleton.mp (this hs)
    apply hS.ge.trans
    rw [span_le]
    intro g hg
    have hgI := span_le.mp hS.le hg
    by_contra h
    obtain ⟨n, hn⟩ := hx g hg
    induction n with
    | zero =>
      rw [pow_zero, one_mul, add_zero] at hn
      apply h
      rw [SetLike.mem_coe, Submodule.mem_colon_singleton, pow_succ']
      exact mul_mem_mul hgI hn
    | succ n hrec =>
      -- Strip one power of `g` using the outer induction hypothesis for `g ^ n * x`.
      -- Its colon ideal in (shifted) degree `d + n` now contains `g`.
      apply hrec
      refine ih _ ?_ _ (by omega) _ ?_ rfl
      · apply lt_of_le_not_ge
        · intro y hy
          rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_left_comm, add_comm d n, add_assoc, pow_add]
          exact mul_mem_mul (pow_mem_pow hgI _) (Submodule.mem_colon_singleton.mp hy)
        · intro hle
          apply h
          apply hle
          rw [Submodule.mem_colon_singleton, smul_eq_mul, ← mul_assoc, ← pow_succ']
          exact hn
      · intro f hf
        obtain ⟨k, hk⟩ := hx f hf
        refine ⟨k, ?_⟩
        rw [mul_left_comm, add_comm d n, add_assoc, pow_add]
        exact mul_mem_mul (pow_mem_pow hgI _) hk

end OAI.RingTheory
end
-- <<< OAI.RingTheory.IdealClosure


-- >>> OAI.AlgebraicGeometry.Resolution.Statement
section
open AlgebraicGeometry AlgebraicGeometry.Scheme.IdealSheafData
section

universe u

namespace OAI.AlgebraicGeometry.Resolution
open CategoryTheory TopologicalSpace

variable {X Y : Scheme.{u}}

/-- In a regular local ring of dimension `d`, these elements extend to a
family of `d` generators of the maximal ideal. -/
def ExtendsToParameters {R : Type*} [CommRing R] [IsLocalRing R]
    {r : ℕ} (t : Fin r → R) : Prop :=
  ∃ (d : ℕ) (z : Fin d → R) (j : Fin r ↪ Fin d),
    ringKrullDim R = d ∧
    Ideal.span (Set.range z) = IsLocalRing.maximalIdeal R ∧
    ∀ i, z (j i) = t i

/-- An irreducible component of a closed set is a maximal irreducible
closed subset. -/
def IsComponentOf (C D : Closeds Y) : Prop :=
  C ≤ D ∧ IsIrreducible (C : Set Y) ∧
    ∀ E : Closeds Y, C ≤ E → E ≤ D → IsIrreducible (E : Set Y) → C = E

/-- A regular scheme. -/
def RegularScheme (Y : Scheme.{u}) : Prop :=
  IsLocallyNoetherian Y ∧ ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)

/-- The reduced closed set `D` is a simple normal crossings divisor, and the
ideals in `M` are locally generated by boundary monomials.

Each irreducible component is regular in its reduced structure. At every point
there is a common affine neighborhood with one equation for each distinct
component through the point. The germs of these equations extend to a regular
system of parameters. Their product is a nonzerodivisor cutting out the reduced
boundary, and each marked ideal is generated by a monomial in these equations
on that neighborhood. -/
structure SimpleNormalCrossingsWithMonomials (D : Closeds Y) (M : Set Y.IdealSheafData) : Prop where
  ambient : RegularScheme Y
  components : ∀ C, IsComponentOf C D →
    RegularScheme (vanishingIdeal C).subscheme
  equations : ∀ y : Y, ∃ (U : Y.affineOpens) (hy : y ∈ U.val)
    (r : ℕ) (C : Fin r → Closeds Y) (t : Fin r → Γ(Y, U)),
    Function.Injective C ∧
    Set.range C = {Z | IsComponentOf Z D ∧ y ∈ Z} ∧
    (∀ i, (vanishingIdeal (C i)).ideal U = Ideal.span {t i}) ∧
    ExtendsToParameters (fun i => Y.presheaf.germ U.val y hy (t i)) ∧
    (∏ i, t i) ∈ nonZeroDivisors _ ∧
    (vanishingIdeal D).ideal U = Ideal.span {∏ i, t i} ∧
    (∀ J ∈ M, ∃ e : Fin r → ℕ, J.ideal U = Ideal.span {∏ i, t i ^ e i})

/-- A log resolution `f` making the specified ideals monomial. Its restriction
`f ⁻¹ᵁ U ⟶ U` is an isomorphism of dense opens, giving birationality. The
boundary is the complement of this copy of `U` in `Y`. -/
structure LogResolutionWithMonomials {k : Type u} [Field k] (π : X ⟶ Spec (.of k))
    (U : X.Opens) (marks : Set X.IdealSheafData) (f : Y ⟶ X) : Prop where
  dense : Dense (U : Set X)
  smoothOpen : Smooth (U.ι ≫ π)
  proper : IsProper f
  integral : IsIntegral Y
  densePreimage : Dense ((f ⁻¹ᵁ U) : Set Y)
  iso : IsIso (f ∣_ U)
  separated : IsSeparated (f ≫ π)
  quasiCompact : QuasiCompact (f ≫ π)
  smooth : Smooth (f ≫ π)
  boundary : SimpleNormalCrossingsWithMonomials (f ⁻¹ᵁ U).compl
    ((fun J : X.IdealSheafData => J.comap f) '' marks)

/-- Integral closedness in the structure sheaf.
We specify it both on affine opens and in the stalks. -/
def IntegrallyClosed (I : X.IdealSheafData) : Prop :=
  ∀ U : X.affineOpens, OAI.RingTheory.IsIntegrallyClosedIdeal (I.ideal U) ∧
    ∀ (x : X) (hx : x ∈ U.val),
      OAI.RingTheory.IsIntegrallyClosedIdeal ((I.ideal U).map (X.presheaf.germ U.val x hx).hom)

/-- On an integral variety over a perfect field of positive characteristic, a
nonzero ideal whose zero set contains the singular locus admits a log resolution
by a blowup centered on exactly that zero set. Any finite family of additional
ideals supported there becomes monomial along the same boundary. All positive
powers of the center are integrally closed. -/
def SupportedLogResolution : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k], 0 < ringChar k →
  ∀ (X : Scheme.{u}) [IsIntegral X] (π : X ⟶ Spec (.of k))
    [IsSeparated π] [LocallyOfFiniteType π] [QuasiCompact π],
  ∀ (a : X.IdealSheafData), a ≠ ⊥ →
    (∀ x : X, x ∉ a.support → IsRegularLocalRing (X.presheaf.stalk x)) →
  ∀ (B : Set X.IdealSheafData), B.Finite → (∀ b ∈ B, b.support ≤ a.support) →
  ∃ (I : X.IdealSheafData) (Y : Scheme.{u}) (f : Y ⟶ X),
    I.support = a.support ∧
    IsBlowup I f ∧
    LogResolutionWithMonomials π a.support.compl (insert a B) f ∧
    ∀ n : ℕ, 0 < n → IntegrallyClosed (I ^ n)

end OAI.AlgebraicGeometry.Resolution
end
-- <<< OAI.AlgebraicGeometry.Resolution.Statement

-- >>> OAI.RingTheory.LocalAlgebra.Parameters
section
/-!
# Partial regular parameters

A family in the maximal ideal `m` satisfies `PartialParameters` when its
images in `m/m²` are linearly independent over the residue field. In a
regular local ring such a family extends to a regular system of parameters.

The coefficient criterion `PartialParameters.of_coeff_mem` detects independence
by testing finite relations modulo `m²`. It also shows that independence descends
along local homomorphisms and is preserved by replacing elements by associates.
-/

section

open IsLocalRing

namespace OAI.RingTheory.LocalAlgebra

variable {ι κ R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]

/-- The family consists of maximal ideal members independent modulo the square. -/
def PartialParameters (x : ι → R) : Prop :=
  ∃ h : ∀ i, x i ∈ maximalIdeal R, LinearIndependent (ResidueField R)
    (fun i => (maximalIdeal R).toCotangent ⟨x i, h i⟩)

namespace PartialParameters

variable {x : ι → R}

lemma mem (hx : PartialParameters x) : ∀ i, x i ∈ maximalIdeal R := hx.choose

lemma linearIndependent (hx : PartialParameters x) : LinearIndependent (ResidueField R)
    (fun i => (maximalIdeal R).toCotangent ⟨x i, hx.mem i⟩) :=
  hx.choose_spec

lemma comp (hx : PartialParameters x) (f : κ → ι) (hf : Function.Injective f) :
    PartialParameters (fun i => x (f i)) :=
  ⟨fun _ => hx.mem _, hx.linearIndependent.comp f hf⟩

lemma notMem_sq (hx : PartialParameters x) (i : ι) : x i ∉ maximalIdeal R ^ 2 :=
  fun h => hx.linearIndependent.ne_zero i (((maximalIdeal R).toCotangent_eq_zero _).mpr h)

lemma ne_zero (hx : PartialParameters x) (i : ι) : x i ≠ 0 := by
  intro h
  apply hx.notMem_sq i
  rw [h]
  exact zero_mem _

lemma finite [IsNoetherianRing R] (hx : PartialParameters x) : Finite ι :=
  hx.linearIndependent.finite

lemma empty [IsEmpty ι] (x : ι → R) : PartialParameters x :=
  ⟨isEmptyElim, linearIndependent_empty_type⟩

lemma singleton [Unique ι] {a : R} (ha : a ∈ maximalIdeal R) (ha' : a ∉ maximalIdeal R ^ 2) :
    PartialParameters (fun _ : ι => a) :=
  ⟨fun _ => ha, linearIndependent_unique_iff.mpr fun h =>
    ha' (((maximalIdeal R).toCotangent_eq_zero _).mp h)⟩

lemma span_le (hx : PartialParameters x) : Ideal.span (Set.range x) ≤ maximalIdeal R :=
  Ideal.span_le.mpr <| Set.range_subset_iff.mpr hx.mem

lemma span_ne_top (hx : PartialParameters x) : Ideal.span (Set.range x) ≠ ⊤ :=
  ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hx.span_le

private lemma sum_criterion (hx : ∀ i, x i ∈ maximalIdeal R) (s : Finset ι) (g : ι → R) :
    (∑ i ∈ s, residue R (g i) • (maximalIdeal R).toCotangent ⟨x i, hx i⟩) = 0 ↔
      (∑ i ∈ s, g i * x i) ∈ maximalIdeal R ^ 2 := by
  have hr (a : R) (v : CotangentSpace R) : residue R a • v = a • v :=
    IsScalarTower.algebraMap_smul (ResidueField R) _ _
  simp_rw [hr, ← map_smul, ← map_sum, Ideal.toCotangent_eq_zero, Submodule.coe_sum]
  rfl

/-- Coordinate criterion: in a relation mod the square, all coefficients are nonunits. -/
lemma coeff_mem (hx : PartialParameters x) (s : Finset ι) (g : ι → R)
    (h : (∑ i ∈ s, g i * x i) ∈ maximalIdeal R ^ 2) : ∀ i ∈ s, g i ∈ maximalIdeal R :=
  fun i hi => (residue_eq_zero_iff _).mp ((linearIndependent_iff'.mp hx.linearIndependent)
    s (fun i => residue R (g i)) ((sum_criterion hx.mem s g).mpr h) i hi)

/-- Converse coordinate criterion. -/
lemma of_coeff_mem (hx : ∀ i, x i ∈ maximalIdeal R)
    (h : ∀ (s : Finset ι) (g : ι → R),
      (∑ i ∈ s, g i * x i) ∈ maximalIdeal R ^ 2 → ∀ i ∈ s, g i ∈ maximalIdeal R) :
    PartialParameters x := by
  refine ⟨hx, linearIndependent_iff'.mpr ?_⟩
  intro s g
  choose g' eqn using fun i => residue_surjective (g i)
  simp_rw [← eqn, sum_criterion, residue_eq_zero_iff]
  exact h s g'

lemma coeff_mem_univ [Fintype ι] (hx : PartialParameters x) (g : ι → R)
    (h : (∑ i, g i * x i) ∈ maximalIdeal R ^ 2) : ∀ i, g i ∈ maximalIdeal R :=
  fun i => hx.coeff_mem _ g h i (Finset.mem_univ _)

lemma of_coeff_mem_univ [Fintype ι] (hx : ∀ i, x i ∈ maximalIdeal R)
    (h : ∀ g : ι → R, (∑ i, g i * x i) ∈ maximalIdeal R ^ 2 → ∀ i, g i ∈ maximalIdeal R) :
    PartialParameters x := by
  refine ⟨hx, Fintype.linearIndependent_iff.mpr ?_⟩
  intro g
  choose g' eqn using fun i => residue_surjective (g i)
  simp_rw [← eqn, sum_criterion, residue_eq_zero_iff]
  exact h g'

lemma of_map (f : R →+* S) [IsLocalHom f] (hx : PartialParameters (fun i => f (x i))) :
    PartialParameters x := by
  refine of_coeff_mem (fun i => ?_) ?_
  · rw [← maximalIdeal_comap f]
    exact hx.mem i
  intro s g h i hi
  have m := Ideal.mem_map_of_mem f h
  rw [Ideal.map_pow, map_sum] at m
  simp_rw [map_mul] at m
  rw [← maximalIdeal_comap f]
  exact hx.coeff_mem s (fun i => f (g i)) (Ideal.pow_right_mono (map_maximalIdeal_le f) 2 m) i hi

lemma map_equiv (hx : PartialParameters x) (e : R ≃+* S) : PartialParameters (fun i => e (x i)) := by
  apply of_map (e.symm : S →+* R)
  simpa using hx

lemma of_associated (hx : PartialParameters x) {y : ι → R} (h : ∀ i, Associated (x i) (y i)) :
    PartialParameters y := by
  refine of_coeff_mem (fun i => Ideal.mem_of_dvd _ (h i).dvd (hx.mem i)) ?_
  choose u hu using h
  intro s g h' i hi
  have hsum : ∀ j, g j * (u j : R) * x j = g j * y j := fun j => by
    rw [mul_assoc, mul_comm (u j : R), hu]
  have := hx.coeff_mem s (fun j => g j * (u j : R)) (by simpa only [hsum] using h') i hi
  simpa using (maximalIdeal R).mul_mem_right (↑(u i)⁻¹) this

lemma not_dvd (hx : PartialParameters x) {i j : ι} (hne : i ≠ j) : ¬ (x i ∣ x j) := by
  classical
  rintro ⟨a, ha⟩
  have := hx.coeff_mem {i, j} (fun k => if k = i then -a else 1)
    (by simp [hne, Ne.symm hne, ha, mul_comm (x i) a]) j (by simp)
  simp [Ne.symm hne] at this

lemma not_associated (hx : PartialParameters x) {i j : ι} (hne : i ≠ j) :
    ¬ Associated (x i) (x j) :=
  fun h => hx.not_dvd hne h.dvd

lemma injective (hx : PartialParameters x) : Function.Injective x :=
  fun _ _ h => by_contra fun h' => hx.not_dvd h' (dvd_of_eq h)

lemma of_sub_mem_sq (hx : PartialParameters x) {y : ι → R}
    (h : ∀ i, y i - x i ∈ maximalIdeal R ^ 2) : PartialParameters y := by
  have hy (i) : y i ∈ maximalIdeal R :=
    sub_add_cancel (y i) (x i) ▸ add_mem (Ideal.pow_le_self two_ne_zero (h i)) (hx.mem i)
  refine ⟨hy, ?_⟩
  have e : ∀ i, (maximalIdeal R).toCotangent ⟨y i, hy i⟩ =
      (maximalIdeal R).toCotangent ⟨x i, hx.mem i⟩ :=
    fun i => (maximalIdeal R).toCotangent_eq.mpr (h i)
  rw [funext e]
  exact hx.linearIndependent

end PartialParameters
end OAI.RingTheory.LocalAlgebra
end
-- <<< OAI.RingTheory.LocalAlgebra.Parameters

