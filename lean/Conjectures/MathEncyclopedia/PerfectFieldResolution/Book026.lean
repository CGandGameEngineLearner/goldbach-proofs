import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Module.Rat
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Basic.Real.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.Perfect
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.RingTheory.Adjoin.FG
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Filtration
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book002
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book005
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book006
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book007
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book008
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book009
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book011
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book012
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book013
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book016
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book017
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book019
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book020
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book021
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book022
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book023
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book024
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book025

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math (https://github.com/openai/math).
-- Modules combined and updated for version 4.36.0 and Mathlib.


-- >>> OAI.AlgebraicGeometry.Resolution.Arcs.RankDescent
section
/-!
# Descent of full residue p-rank

Algebraic descent of a Cartier frame lets us transfer full residue p-rank
through an elimination step. When no coordinates remain, it transfers the same
rank to the rational field, contradicting the residue rank defect.
-/

open OAI.RingTheory.Frobenius OAI.RingTheory

namespace OAI.AlgebraicGeometry.Resolution.Arcs.DefectField

open OAI.LinearAlgebra

open OAI.Analysis.Nonarchimedean Reduction
open scoped OAI.Analysis.Nonarchimedean.Unramified

universe u

variable {p n : ℕ} [Fact p.Prime]
  {Z : Type u} [NormedField Z] [IsUltrametricDist Z] [CharP Z p]
  {ι : Type} [Finite ι] {s : DefectField p n Z} {X : ι → Z} {C D : Subfield Z}

/-- Let the new frame have integral ratio with the original frame and entries
in a finite extension `D'` of `D` algebraic over `s.completedField C`.
If the residue p-generators of `D'` come from `s.completedField C` as well,
then `C` has full residue p-rank. -/
private theorem fullResidueRank_of_frame (P : CartierFrame s X D)
    (h : s.CompleteCoordinateBasis X D) (hk : s.ground ≤ C) (hCD : C ≤ D)
    (D' : Subfield Z) (hD : FiniteSubfieldExtension D D')
    (hgen : ∀ Q : Subfield (ResidueRing Z), (∀ z ∈ residueSubfield D', z ^ p ∈ Q) →
      residueSubfield (s.completedField C) ≤ Q → residueSubfield D' ≤ Q)
    (f : Unitriangular P.size Z)
    (hfg : ‖f / Unitriangular.map D.subtype P.basisChange‖ ≤ 1)
    (hf : ∀ i j, f i j ∈ D')
    (ha : ∀ i j, IsAlgebraic (s.completedField C) (f i j)) :
    s.FullResidueRank C := by
  let A := Set.range (fun ij : Fin P.size × Fin P.size ↦ f ij.1 ij.2)
  let T := s.completedField C ⊔ Subfield.closure A
  have hT : FiniteSubfieldExtension (s.completedField C) T :=
    .adjoin (Set.finite_range _) (Set.forall_mem_range.mpr fun _ ↦ ha _ _)
  refine DefectField.descend_fullResidueRank h.full hCD D' T hD hT hgen fun Q hp hD' hT' ↦ ?_

  -- Reframing, integrality, and fields of definition.
  let y := (s.completedField D).subtype ∘ P.original
  let Y := (s.completedField D).subtype ∘ P.vectors
  let g := Unitriangular.map D.subtype P.basisChange
  let Y' := (f / g).actVec Y
  have hY i : ‖Y i‖ ≤ 1 := (P.orthonormal.norm_eq_one i).le
  have hY' : ‖Y'‖ ≤ 1 :=
    Unitriangular.norm_actVec_le_one hfg ((pi_norm_le_iff_of_nonneg zero_le_one).mpr hY)
  have hYg : Y = g.actVec y := by
    unfold Y
    rw [P.frame, ← Unitriangular.actVec_map]; rfl
  have hY'T i : Y' i ∈ T := by
    unfold Y'
    rw [hYg, ← Unitriangular.actVec_mul, div_mul_cancel, Unitriangular.actVec_apply]
    refine sum_mem fun j _ ↦ mul_mem ?_ (hT.le (s.rational_le_completedField C hk (s.allCoordinateRing_le
        (P.original_mem j))))
    exact SetLike.le_def.mp le_sup_right (Subfield.subset_closure ⟨(i, j), rfl⟩)
  have hm i j : ((f / g)⁻¹) i j ∈ D' := by
    obtain ⟨f', hf'⟩ := Unitriangular.exists_map D'.subtype (g := f) (fun i j ↦ ⟨⟨_, hf i j⟩, rfl⟩)
    rw [← hf', show g = Unitriangular.map D'.subtype (Unitriangular.map
        (Subfield.inclusion hD.le) P.basisChange) from rfl,
      ← map_div, ← map_inv, Unitriangular.map_apply]
    exact Subtype.property _

  -- Therefore residues of Y lie in the residue compositum, as do residues
  -- of the elements in the orthonormal p-basis of the completed field over D.
  have hYQ i : residue (Y i) ∈ Q := by
    have he : Y = ((f / g)⁻¹).actVec Y' := by
      unfold Y'
      rw [← Unitriangular.actVec_mul, inv_mul_cancel, Unitriangular.actVec_one]
    change (residue ∘ Y) i ∈ Q
    rw [he, Unitriangular.residue_actVec (by rw [Unitriangular.norm_inv]; exact hfg) hY',
      Unitriangular.actVec_apply]
    exact sum_mem fun j _ ↦ mul_mem (hD' (residue_mem_residueSubfield (hm i j)))
      (hT' (residue_mem_residueSubfield (hY'T j)))
  refine P.pBasis.residueSubfield_le hp fun k ↦ ?_
  obtain ⟨c, he, hc⟩ := P.exists_integral_coordinates _ (P.axis_mem_span k) (P.pBasis.unit k).le
  have hc' i : ‖(c i : Z)‖ ≤ 1 := hc i
  change residue ((s.completedField D).subtype (P.axis k)) ∈ Q
  rw [← he, map_sum]
  simp only [map_mul]
  change residue (∑ i, (c i : Z) * Y i) ∈ Q
  rw [residue_sum (fun i _ ↦ by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc' i)).trans (hY i))]
  refine sum_mem fun i _ ↦ ?_
  rw [residue_mul (hc' i) (hY i)]
  exact mul_mem (hD' (residue_mem_residueSubfield (hD.le (c i).property))) (hYQ i)

/-- Full residue rank descends from `D` to a smaller base `C` when an
orthonormal p-basis `y` for `D` lies in `s.completedField C`, extends a
p-basis of `C`, and generates a field over `C` containing the coordinates. -/
theorem CompleteCoordinateBasis.fullResidueRank_of_extension
    [CompleteSpace Z] [IsAlgClosed Z] {κ η : Type} [Finite κ] [Finite η]
    (h : s.CompleteCoordinateBasis X D) (C : Subfield Z) (hCD : C ≤ D) (hk : s.ground ≤ C)
    [SphericallyComplete C] [Infinite (ResidueRing C)]
    (b : κ → C) (hb : IsPBasis p b) (y : η → D) (hy : IsOrthonormalPBasis p y)
    (hby : ∀ i, Subfield.inclusion hCD (b i) ∈ Set.range y)
    (hmem : ∀ i, (y i : Z) ∈ s.completedField C)
    (hx : ∀ i, X i ∈ Subfield.closure (C ∪ Set.range (D.subtype ∘ y))) :
    s.FullResidueRank C := by
  let i :ContractiveHom C D := ⟨Subfield.inclusion hCD, fun _ ↦ le_rfl⟩
  let H := Subfield.closure (Set.range i ∪ Set.range y)
  have he : H.map D.subtype = Subfield.closure (C ∪ Set.range (D.subtype ∘ y)) := by
    unfold H
    rw [RingHom.map_field_closure, Set.image_union, ← Set.range_comp, ← Set.range_comp,
      show Set.range (D.subtype ∘ i) = (C : Set Z) from Subtype.range_val]
  have hraw : s.coordinateRing X ≤ (H.map D.subtype).toSubring := by
    rw [he]
    exact Subring.closure_le.mpr (Set.union_subset
      (fun z hz ↦ Subfield.subset_closure (Or.inl (hk hz))) (Set.range_subset_iff.mpr hx))
  have hL : H.map D.subtype ≤ s.completedField C := by
    rw [he]
    exact Subfield.closure_le.mpr (Set.union_subset (s.le_completedField _) (Set.range_subset_iff.mpr hmem))

  -- A good frame over data in H admits a replacement algebraic over H.
  obtain ⟨P⟩ := CartierFrame.nonempty h
  have hu j : P.originalData j ∈ H := by
    obtain ⟨z, hz, heq⟩ := hraw (P.originalData_mem j)
    exact (show z = P.originalData j from Subtype.ext heq) ▸ hz
  have := h.sphericallyComplete
  have := s.radii_of_le C hk
  obtain ⟨f, hfg, ha⟩ := exists_algebraic_frame i hb.spanning hy (Set.range_subset_iff.mpr hby)
    rfl hu (P.woundReduction h)
  refine fullResidueRank_of_frame P h hk hCD D (.refl D) ?_ (Unitriangular.map D.subtype f) ?_
    (fun j k ↦ (f j k).property) ?_
  · intro Q hp hL
    exact hy.residueSubfield_le hp fun j ↦ hL (residue_mem_residueSubfield (hmem j))
  · rw [← map_div]
    exact (Unitriangular.norm_map_le ⟨D.subtype, fun _ ↦ le_rfl⟩ _).trans hfg
  · intro j k
    let φ := (D.subtype.comp H.subtype).codRestrict (s.completedField C)
      (fun z ↦ hL ⟨_, z.property, rfl⟩)
    exact ((ha j k).isIntegral.map_of_comp_eq φ D.subtype rfl).isAlgebraic

variable [CompleteSpace Z] [IsAlgClosed Z]

/-- An empty coordinate basis would force full residue p-rank over the
ground field by algebraic descent. This contradicts the original defect. -/
theorem not_completeCoordinateBasis_empty {x : Fin 0 → Z} :
    ¬ s.CompleteCoordinateBasis x D := by
  intro h
  obtain ⟨P⟩ := CartierFrame.nonempty h
  have := h.sphericallyComplete
  have := h.infinite
  have := h.toCoordinateBasis.radii
  have : Fact (s.ground ≤ D) := ⟨h.ground_le⟩
  have hraw : s.coordinateRing x ≤ s.ground.toSubring :=
    Subring.closure_le.mpr (Set.union_subset le_rfl (Set.range_subset_iff.mpr fun i ↦ i.elim0))
  have hd : pRank p (ResidueRing D) = (↑(0 : ℕ) : ℕ∞) := by
    rw [pRank_residue_eq, h.pBasis.pRank_eq, Nat.card_fin]

  -- Perfection preserves wound reduction in the ambient field, where we can reframe.
  have hgood : P.action.WoundReduction (P.action.act (Unitriangular.map D.subtype P.basisChange)
      (D.subtype ∘ P.originalData)) := by
    obtain ⟨a, ha⟩ := exists_isPBasis hd
    rw [← P.action.map_act]
    exact (P.woundReduction h).map ⟨D.subtype, fun _ ↦ le_rfl⟩ ha (isPIndependent_field_empty p _)
  obtain ⟨f, hfg, ha⟩ := exists_algebraic_frame_of_isAlgClosed p
    (H := s.ground) (fun i ↦ hraw (P.originalData_mem i)) hgood
  let D' := D ⊔ Subfield.closure (Set.range (fun ij : Fin P.size × Fin P.size ↦ f ij.1 ij.2))
  have hD : FiniteSubfieldExtension D D' :=
    .adjoin (Set.finite_range _) (Set.forall_mem_range.mpr fun _ ↦ (ha ..).tower_top D)

  -- Perfection supplies the residue generation condition for rank descent.
  suffices hf : s.FullResidueRank s.ground by
    rw [DefectField.fullResidueRank_iff, s.completedField_ground, ← pRank_residueSubfield] at hf
    exact s.defect (exists_isPIndependent hf)
  refine fullResidueRank_of_frame P h le_rfl h.ground_le D' hD ?_ f hfg ?_ (fun i j ↦ (ha i j).tower_top _)
  · intro Q hp _
    rw [pRank_residueSubfield, ← hD.on_residue.pRank] at hd
    obtain ⟨a, ha⟩ := exists_isPBasis hd
    intro z hz
    exact ha.spanning.map_mem (residueSubfield D').subtype Q
      (fun y ↦ hp _ y.property) (fun i ↦ i.elim0) ⟨z, hz⟩
  · intro i j
    exact SetLike.le_def.mp le_sup_right (Subfield.subset_closure ⟨(i, j), rfl⟩)

end OAI.AlgebraicGeometry.Resolution.Arcs.DefectField
end
-- <<< OAI.AlgebraicGeometry.Resolution.Arcs.RankDescent


-- >>> OAI.AlgebraicGeometry.Resolution.Arcs.RigidBasis
section
/-!
# Descent to a rigid admissible basis

Suppose the marked embeddings are separated on a distinguished element.
Interpolation bounds the order of groups compatible with a Cartier frame
covering the corresponding center. All compatible embeddings can therefore
be realized on a common extension.

We descend to the fixed field and construct a frame for which only the
inclusion is compatible. Its ratios possess a uniform gap from one for all
other marked embeddings. The gap persists for pairs of embeddings over
smaller fixed fields, ruling out a strictly descending chain.
`MarkedEmbedding.exists_rigid_basis` gives an admissible basis over a field
where the inclusion is the only marked embedding.
-/

namespace OAI.AlgebraicGeometry.Resolution.Arcs

open OAI.RingTheory.Frobenius OAI.RingTheory OAI.LinearAlgebra
open OAI.Analysis.Nonarchimedean Unramified

universe u

/-!
## Separation of pairs of embeddings

Assume every nontrivial marked embedding moves a frame by a ratio of norm
larger than Δ. Over a subfield that reflects closeness, the same bound
holds for each pair of distinct embeddings agreeing on the subfield.
-/

namespace MarkedEmbedding

variable {Z W : Type*} [NormedField Z] [IsUltrametricDist Z] [IsAlgClosed Z]
  [NormedField W] {C D : Subfield Z} [h : Fact (C ≤ D)]
  [FiniteDimensional C D] [CompleteSpace D] {n : ℕ} {Δ : ℝ} {g : Unitriangular n D}

/-- Nonidentity conjugates over `C` with frame ratio of norm at most `Δ`. -/
private def boundedConjugates (C : Subfield Z) [Fact (C ≤ D)] (g : Unitriangular n D) (Δ : ℝ) :
    Set (D →ₐ[C] Z) :=
  {u | u.toRingHom ≠ D.subtype ∧
    ‖Unitriangular.map u.toRingHom g / Unitriangular.map D.subtype g‖ ≤ Δ}

omit [IsUltrametricDist Z] [IsAlgClosed Z] [CompleteSpace D] in
private theorem ratio_exchange {M : Subfield W} (a b : D →+* M)
    (r : M →+* Z) (hi : Isometry r)
    {f k : D →+* W} (ha : ∀ x, (a x : W) = k x) (hb : ∀ x, (b x : W) = f x)
    (he : ∀ x, r (a x) = x) :
    ‖Unitriangular.map (r.comp b) g / Unitriangular.map D.subtype g‖ =
      ‖Unitriangular.map f g / Unitriangular.map k g‖ := by
  rw [← show r.comp a = D.subtype from RingHom.ext he,
      ← show M.subtype.comp a = k from RingHom.ext ha,
      ← show M.subtype.comp b = f from RingHom.ext hb]
  exact (norm_map_ratio r hi (Unitriangular.map b g) (Unitriangular.map a g)).trans
    (norm_map_ratio M.subtype isometry_subtype_coe _ _).symm

/-- Transport a failure of pair rigidity to one bad embedding. -/
private theorem boundedConjugates_nonempty {f k : D →+* W} (hk : Isometry k) (hn : f ≠ k)
    (he : ∀ x : C, f (algebraMap C D x) = k (algebraMap C D x))
    (hb : ‖Unitriangular.map f g / Unitriangular.map k g‖ ≤ Δ) :
    ∃ u ∈ boundedConjugates C g Δ, ∀ x, ‖u x - x‖ = ‖f x - k x‖ := by
  obtain ⟨M, a, b, r, hi, ha, hb', hr⟩ :=
    transport_pair C k f D.subtype hk isometry_subtype_coe (fun x => (he x).symm)
  let u : D →ₐ[C] Z := ⟨r.comp b, fun x =>
    (congrArg r (Subtype.ext ((hb' _).trans ((he x).trans (ha _).symm)))).trans (hr _)⟩
  have e (x) : ‖u x - x‖ = ‖f x - k x‖ := by
    change ‖r (b x) - D.subtype x‖ = _
    rw [← hr, ← dist_eq_norm_sub, hi.dist_eq, Subtype.dist_eq, hb', ha, dist_eq_norm_sub]
  refine ⟨u, ⟨fun hu => hn (RingHom.ext fun x => sub_eq_zero.mp (norm_eq_zero.mp ?_)), ?_⟩, e⟩
  · rw [← e, show u x = x from DFunLike.congr_fun hu x, sub_self, norm_zero]
  · exact (ratio_exchange a b r hi ha hb' hr).trans_le hb

/--
Over a close quotient, a gap for marked embeddings implies the same gap for *all*
embedding pairs.
-/
theorem ReflectsCloseness.eq_of_ratio_le [Algebra.IsSeparable C D] [AllRadii C]
    {Y : Set Z} (hq : ReflectsCloseness h.out) (hY : Y ⊆ C)
    (hr : ∀ σ : D →+* Z, MarkedEmbedding Y σ →
      ‖Unitriangular.map σ g / Unitriangular.map D.subtype g‖ ≤ Δ → σ = D.subtype)
    {f k :ContractiveHom D W} (he : ∀ x : C, f (algebraMap C D x) = k (algebraMap C D x))
    (hb : ‖Unitriangular.map f.toRingHom g / Unitriangular.map k.toRingHom g‖ ≤ Δ) : f = k := by
  by_contra hn
  have ne : (boundedConjugates C g Δ).Nonempty :=
    (boundedConjugates_nonempty k.isometry (fun e => hn (ContractiveHom.ext (fun x =>
      DFunLike.congr_fun e x))) he hb).imp
      (fun _ => And.left)
  -- Minimize distance pointwise.
  obtain ⟨σ, ⟨hs, hg⟩, hmin⟩ :=
    (boundedConjugates C g Δ).toFinite.exists_minimalFor (fun u (x : D) => ‖u x - (x : Z)‖) _ ne
  have hqσ := hq.of_fixed σ.commutes
  apply hs
  refine hr _ ⟨hqσ, fun x hx => σ.commutes ⟨x, hY hx⟩, ?_⟩ hg
  have hl : InLevel D C.subtype := InLevel.of_mem (fun x => h.out x.prop)
  refine hl.extend σ.commutes ?_
  -- A conjugate satisfies the same bounds.
  rintro u hu ⟨M, _, t, r, hi, ht, he⟩ hn
  have hb' : ‖Unitriangular.map u g / Unitriangular.map σ.toRingHom g‖ ≤ Δ := by
    refine Unitriangular.norm_div_le_trans ?_ ((Unitriangular.norm_div_symm ..).trans_le hg)
    rw [← show r.toRingHom.comp t = u from RingHom.ext he]
    exact (ratio_exchange (algebraMap D M) t _ hi (fun _ => rfl) ht r.commutes).trans_le hg
  have bound (x) : ‖u x - σ.toRingHom x‖ ≤ ‖σ.toRingHom x - (x : Z)‖ := by
    refine Ultrametric.trans ?_ (norm_sub_rev ..).le
    rw [← he, ← ht, ← dist_eq_norm_sub]
    change dist _ (algebraMap D Z x) ≤ _
    rw [← r.commutes, hi.dist_eq, dist_eq_norm_sub]
    exact le_rfl
  -- Transporting the pair gives equality by minimality.
  obtain ⟨v, hv, ev⟩ := boundedConjugates_nonempty hqσ.isometry hn
    (fun x : C => (hu x).trans (σ.commutes x).symm) hb'
  have rev := hmin hv (fun x => (ev x).trans_le (bound x))
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hv.1
  have hx' : 0 < ‖v x - (x : Z)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  obtain ⟨c, hc⟩ := AllRadii.exists_norm_eq (R := C) _ (inv_pos.mpr hx')
  let y := algebraMap C D c * x
  have hy : ‖v y - (y : Z)‖ = 1 := by
    rw [map_mul, v.commutes]
    change ‖(c : Z) * v x - (c : Z) * (x : Z)‖ = 1
    rw [← mul_sub, norm_mul, show ‖(c : Z)‖ = _ from hc, inv_mul_cancel₀ hx'.ne']
  exact ⟨y, y, (ev y).symm.trans hy, (rev y).trans_eq hy⟩

end MarkedEmbedding

/-!
## Cartier frames over fixed fields

A quotient by the marked embeddings compatible with a given frame admits
a frame with no nonidentity compatible marked embedding. The proof lifts
compatible embeddings by transferring bounds through the trace. It uses
a distinguished coordinate whose conjugates are at pairwise distance one.
-/

namespace CartierFrame

open MarkedEmbedding OAI.Analysis.Nonarchimedean.NormedSpace

variable {p n : ℕ} {Z : Type u} [NormedField Z] [IsUltrametricDist Z]
  {s : DefectField p n Z} {ι : Type} {X : ι → Z} {C D : Subfield Z}
  (P : CartierFrame s X D)

/-- The original frame vectors in the ambient algebraically closed field. -/
private abbrev ambientVectors := (s.completedField D).subtype ∘ P.original

private theorem orthonormal_ambientVectors : OrthonormalFamily D
    ((Unitriangular.map D.subtype P.basisChange).actVec P.ambientVectors) := by
  change OrthonormalFamily D ((Unitriangular.map (s.completedField D).subtype (Unitriangular.map
    (s.inclusion D) P.basisChange)).actVec
    ((s.completedField D).subtype ∘ P.original))
  rw [Unitriangular.actVec_map, ← P.frame]
  exact P.orthonormal.map (IsScalarTower.toAlgHom D (s.completedField D) Z) (fun _ => rfl)

private theorem spans {x : Z} (hx : P.Covers x) :
    x ∈ Submodule.span (s.coordinateRing X) (Set.range P.ambientVectors) := by
  obtain ⟨c, hc, rfl⟩ := hx
  change (s.completedField D).subtype (∑ i, _) ∈ _
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  exact Submodule.smul_mem _ (⟨_, hc i⟩ : s.coordinateRing X)
    (Submodule.subset_span (Set.mem_range_self i))

/-- Compatibility bounds the displacement on an element near one covered by
the Cartier frame. -/
theorem norm_sub_le_one_of_compatible [Finite ι] (hD : s.CoordinateBasis X D)
    {x : Z} (hx : P.Covers x)
    {a : D} (ha : ‖x - a‖ ≤ 1) (σ : D →+* Z) (hσ : MarkedEmbedding (s.coordinateRing X) σ)
    (hr : ‖Unitriangular.map σ P.basisChange / Unitriangular.map D.subtype P.basisChange‖ ≤ 1) :
    ‖σ a - a‖ ≤ 1 := by
  refine Ultrametric.trans ?_ ha
  rw [norm_sub_rev]
  have hp := PreservesUnitBall.of_frame P.orthonormal_ambientVectors hσ.close.isometry hr
  exact hp.norm_sub_center_le_one
    hD.coordinateRing_le hσ.fixed
    (Set.pair_subset (P.spans P.one_cover) (P.spans hx)) ha

/-- Compatibility and marked embedding conditions *without* landing in an unramified level. -/
private structure CompatibleEmbedding (σ : D →+* Z) : Prop where
  close : IsClose σ
  fixed : ∀ x : D, (x : Z) ∈ s.coordinateRing X → σ x = x
  bound : ‖Unitriangular.map σ P.basisChange / Unitriangular.map D.subtype P.basisChange‖ ≤ 1

private theorem CompatibleEmbedding.post {M : Subfield Z} [Fact (D ≤ M)] (σ : D →+* M)
    (h : P.CompatibleEmbedding (M.subtype.comp σ)) (f : M →+* Z) (hi : Isometry f)
    (hf : ∀ x, f (algebraMap D M x) = (x : Z)) : P.CompatibleEmbedding (f.comp σ) := by
  have hn (x : D) : ‖(f.comp σ) x - x‖ = ‖(M.subtype.comp σ) x - x‖ := by
    conv_lhs =>
      rw [RingHom.comp_apply, ← hf, ← map_sub, hi.norm_map_of_map_zero (map_zero f)]
    rfl
  constructor
  · obtain ⟨c, hc, e⟩ := h.close
    exact ⟨c, hc, fun x => (hn x).trans_le (e x)⟩
  · intro x hx
    rw [← sub_eq_zero, ← norm_eq_zero, hn, h.fixed x hx, sub_self, norm_zero]
  have bound := h.bound
  rw [show D.subtype = M.subtype.comp (algebraMap D M) from rfl,
    Unitriangular.map_comp, Unitriangular.map_comp, ← map_div] at bound
  rw [← show f.comp (algebraMap D M) = D.subtype from RingHom.ext hf,
    Unitriangular.map_comp, Unitriangular.map_comp, ← map_div]
  let m := Unitriangular.map σ P.basisChange / Unitriangular.map (algebraMap D M) P.basisChange
  have eq (g : M →+* Z) (hg : Isometry g) : ‖Unitriangular.map g m‖ = ‖m‖ :=
    Unitriangular.norm_map (ContractiveHom.ofIsometry g hg) hg m
  exact ((eq f hi).trans (eq _ isometry_subtype_coe).symm).trans_le bound

/-- To prove compatibility for a lift landing at unramified level, it
suffices to prove the ball test for all lifts compatible over the base. This uses
conjugates by the Galois group of that level. -/
private theorem bound_of_transfer [CompleteSpace D] [h : Fact (C ≤ D)]
    (Q : CartierFrame s X C)
    (htrans : ∀ τ : D →+* Z, Q.CompatibleEmbedding (τ.comp (algebraMap C D)) →
      PreservesUnitBall τ P.ambientVectors)
    (τ : D →+* Z) (hg : Q.CompatibleEmbedding (τ.comp (algebraMap C D)))
    (hl : InLevel D τ) :
    ‖Unitriangular.map τ P.basisChange / Unitriangular.map D.subtype P.basisChange‖ ≤ 1 := by
  obtain ⟨M, hm, hM, hin⟩ := hl
  have := hM.finite
  have := hM.galois
  have : Fact (C ≤ M) := ⟨h.out.trans hm.out⟩
  let t := τ.codRestrict M hin
  refine PreservesUnitBall.frame_of_conjugates P.orthonormal_ambientVectors hM.isometry
    hM.exists_sum_one t ?_
  intro γ
  refine htrans _ (CompatibleEmbedding.post Q (t.comp (algebraMap C D)) hg
    (M.subtype.comp γ.toAlgHom.toRingHom)
    (isometry_subtype_coe.comp (hM.isometry γ)) ?_)
  intro x
  exact congrArg Subtype.val (γ.commutes (algebraMap C D x))

private theorem pair_gap [IsAlgClosed Z] [CompleteSpace D]
    [Fact (C ≤ D)] [FiniteDimensional C D]
    (a : D)
    (hgap : ∀ τ : D →+* Z, (∀ x : C, τ (algebraMap C D x) = x) →
      τ ≠ D.subtype → ‖τ a - a‖ = 1)
    (e f : D →+* Z) (hi : Isometry f)
    (heq : e.comp (algebraMap C D) = f.comp (algebraMap C D))
    (hne : e ≠ f) : ‖e a - f a‖ = 1 := by
  have h := DFunLike.congr_fun heq.symm
  obtain ⟨M, f', e', r, hr, hf, he, heq⟩ :=
    transport_pair C f e D.subtype hi isometry_subtype_coe h
  rw [← he, ← hf, ← dist_eq_norm_sub, ← Subtype.dist_eq, ← hr.dist_eq, heq,
    dist_eq_norm_sub]
  refine hgap (r.comp e') ?_ ?_
  · intro x
    have he' : e' (algebraMap C D x) = f' (algebraMap C D x) :=
      Subtype.ext (by rw [he, hf]; exact (h x).symm)
    rw [RingHom.comp_apply, he', heq]
    rfl
  · intro he'
    refine hne (RingHom.ext fun x => ?_)
    rw [← he, ← hf]
    exact congrArg Subtype.val (r.injective ((DFunLike.congr_fun he' x).trans (heq x).symm))

private theorem lift {C D Z : Type*} [Field C] [Field D] [Field Z]
    [Algebra C D] [FiniteDimensional C D] [IsAlgClosed Z] (σ : C →+* Z) :
    ∃ τ : D →+* Z, τ.comp (algebraMap C D) = σ := by
  let := σ.toAlgebra
  let φ : D →ₐ[C] Z := IsAlgClosed.lift
  exact ⟨φ.toRingHom, RingHom.ext φ.commutes⟩

/-- If embeddings over `C` are precisely the compatible marked embeddings for `P`, and all
nonidentity such marked embeddings displace `a` by norm one, the smaller field `C` admits
a Cartier frame with no nonidentity compatible marked embedding. -/
theorem exists_with_trivial_compatible_embeddings
    [Fact p.Prime] [CharP Z p] [IsAlgClosed Z] [CompleteSpace Z]
    [Finite ι] [h : Fact (C ≤ D)] [FiniteDimensional C D]
    [Algebra.IsSeparable C D] [CompleteSpace D]
    (hC : s.CompleteCoordinateBasis X C) (hq : ReflectsCloseness h.out)
    (hquot : ∀ τ : D →+* Z, (∀ x : C, τ (algebraMap C D x) = x) ↔
      MarkedEmbedding (s.coordinateRing X) τ ∧
        ‖Unitriangular.map τ P.basisChange / Unitriangular.map D.subtype P.basisChange‖ ≤ 1)
    {x : Z} (hx : x ∈ s.allCoordinateRing) {a : D} (ha : ‖x - a‖ ≤ 1)
    (hgap : ∀ τ : D →+* Z, MarkedEmbedding (s.coordinateRing X) τ → ‖Unitriangular.map τ
      P.basisChange / Unitriangular.map D.subtype P.basisChange‖ ≤ 1 →
      τ ≠ D.subtype → ‖τ a - a‖ = 1) :
    ∃ Q : CartierFrame s X C, ∀ σ : C →+* Z, MarkedEmbedding (s.coordinateRing X) σ →
      ‖Unitriangular.map σ Q.basisChange / Unitriangular.map C.subtype Q.basisChange‖ ≤ 1 →
        σ = C.subtype := by
  obtain ⟨Q, hQ⟩ := CartierFrame.exists_cover_of_finite hC (PreservesUnitBall.momentSet P.ambientVectors x
      (Module.finrank C D))
    (PreservesUnitBall.momentSet_finite ..) (PreservesUnitBall.momentSet_subset P.original_mem hx)
  have sep {σ : C →+* Z} (hσ : Q.CompatibleEmbedding σ)
      (e f : D →+* Z) (he : e.comp (algebraMap C D) = σ)
      (hf : f.comp (algebraMap C D) = σ) (hne : e ≠ f) : ‖e a - f a‖ = 1 := by
    refine pair_gap a ?_ e f (hq f (hf.symm ▸ hσ.close)).isometry (he.trans hf.symm) hne
    intro τ hτ
    obtain ⟨hd, hb⟩ := (hquot τ).mp hτ
    exact hgap τ hd hb
  -- Trace transfer.
  have transfer (τ : D →+* Z) (hg : Q.CompatibleEmbedding (τ.comp (algebraMap C D))) :
      ‖x - τ a‖ ≤ 1 ∧ PreservesUnitBall τ P.ambientVectors := by
    refine (PreservesUnitBall.of_frame Q.orthonormal_ambientVectors hg.close.isometry
      hg.bound).lift ?_ (sep hg)
      hC.coordinateRing_le hg.fixed (fun _ hx => Q.spans (hQ _ hx)) τ rfl
    intro e he
    obtain ⟨hd, hb⟩ := (hquot e).mp (DFunLike.congr_fun he)
    refine ⟨?_, PreservesUnitBall.of_frame P.orthonormal_ambientVectors hd.close.isometry hb⟩
    by_cases hn : e = D.subtype
    · exact hn.symm ▸ ha
    exact Ultrametric.trans ha ((norm_sub_rev ..).trans (hgap e hd hb hn)).le
  -- Lift a compatible marked embedding from downstairs. It fixes C, so we are done.
  refine ⟨Q, ?_⟩
  intro σ hd hb
  obtain ⟨τ, rfl⟩ := lift (D := D) σ
  have hg : Q.CompatibleEmbedding (τ.comp (algebraMap C D)) := ⟨hd.close, hd.fixed, hb⟩
  have hl : InLevel D τ := by
    refine (hd.level.mono h.out).extend (fun _ => rfl) ?_
    intro u hu _ hne
    exact ⟨a, a, sep hg u τ (RingHom.ext hu) rfl hne,
      Ultrametric.trans ((norm_sub_rev ..).trans_le (transfer τ hg).1) ha⟩
  refine RingHom.ext ((hquot τ).mpr ⟨⟨hq τ hd.close, ?_, hl⟩,
    P.bound_of_transfer Q (fun u hu => (transfer u hu).2) τ hg hl⟩)
  intro z hz
  exact hd.fixed ⟨_, hC.coordinateRing_le hz⟩ hz

end CartierFrame

/-! ## Excluding an infinite chain of fixed fields -/

namespace MarkedEmbedding

open Reduction Filter

variable {p n : ℕ} [Fact p.Prime] {Z : Type u}
  [NormedField Z] [IsUltrametricDist Z] [CharP Z p] [CompleteSpace Z] [IsAlgClosed Z]
  {s : DefectField p n Z} {ι : Type} [Finite ι] {X : ι → Z} {D : Subfield Z}

/-- Quotient by all compatible marked embeddings at once, producing a smaller Cartier frame
with no nontrivial compatible marked embedding. -/
private theorem exists_frame_with_trivial_compatible_embeddings
    (h : s.AdmissibleBasis X D) (a : D) (u : Z) (hu : u ∈ s.allCoordinateRing) (hn : ‖u - a‖ ≤ 1)
    (hs : ∀ σ : D →+* Z, MarkedEmbedding (s.coordinateRing X) σ → σ ≠ D.subtype →
      1 ≤ ‖σ a - (a : Z)‖) :
    ∃ (C : Subfield Z) (Q : CartierFrame s X C), s.AdmissibleBasis X C ∧
      ∀ σ : C →+* Z, MarkedEmbedding (s.coordinateRing X) σ →
        ‖Unitriangular.map σ Q.basisChange / Unitriangular.map C.subtype Q.basisChange‖ ≤ 1 →
          σ = C.subtype := by
  obtain ⟨P, hP⟩ :=
    CartierFrame.exists_cover_of_finite h.toCompleteCoordinateBasis {u} (Set.finite_singleton _)
      (Set.singleton_subset_iff.mpr hu)
  have := h.sphericallyComplete
  let S := {σ : D →+* Z | MarkedEmbedding (s.coordinateRing X) σ ∧
    ‖Unitriangular.map σ P.basisChange / Unitriangular.map D.subtype P.basisChange‖ ≤ 1}
  have gap (σ) (hσ : σ ∈ S) (hne : σ ≠ D.subtype) : ‖σ a - (a : Z)‖ = 1 :=
    le_antisymm (P.norm_sub_le_one_of_compatible h.toCoordinateBasis (hP u rfl) hn σ hσ.1 hσ.2)
      (hs σ hσ.1 hne)
  have finite : S.Finite := by
    by_contra hi
    let N := Decimation.degreeBound p P.action (ResidueRing D) P.action.degree
    obtain ⟨T, sub, card⟩ := Set.Infinite.exists_subset_card_eq hi (N + 1)
    obtain ⟨M, _, H, lev, _, gal, markedEmbedding, bd, inclusion⟩ :=
      h.exists_realizing_group P.basisChange T.finite_toSet (fun _ e => sub e)
    have bd' : Nat.card H ≤ N :=
      card_le_degreeBound h.toCompleteCoordinateBasis P M lev H gal markedEmbedding (fun f hf =>
        (norm_restrict_ratio f P.basisChange).symm.trans_le (bd f hf)) a
        (fun f hf ne => gap _ ⟨automorphisms.restrict (markedEmbedding hf) lev, bd f hf⟩
          (fun e => ne (automorphisms.eq_one (markedEmbedding hf) lev e)))
    have : T.card ≤ Nat.card H := by
      rw [show Nat.card H = _ from Nat.card_coe_set_eq (H : Set (M ≃+* M))]
      simpa using (Set.ncard_le_ncard inclusion).trans Set.ncard_image_le
    omega
  obtain ⟨M, _, H, lev, _, gal, markedEmbedding, bd, inclusion⟩ :=
    h.exists_realizing_group P.basisChange finite (fun _ e => e)
  obtain ⟨C, _, _, _, q, hC, emb⟩ := h.exists_fixed_field lev gal markedEmbedding
  have hquot (σ : D →+* Z) : (∀ x : C, σ (algebraMap C D x) = (x : Z)) ↔ σ ∈ S := by
    rw [emb]
    refine ⟨?_, fun e => inclusion e⟩
    rintro ⟨f, hf, rfl⟩
    exact ⟨automorphisms.restrict (markedEmbedding hf) lev, bd f hf⟩
  obtain ⟨Q, hQ⟩ :=
    P.exists_with_trivial_compatible_embeddings hC.toCompleteCoordinateBasis q hquot hu hn
      (fun τ d b => gap τ ⟨d, b⟩)
  exact ⟨C, Q, hC, hQ⟩

omit [CompleteSpace Z] [IsAlgClosed Z] in
/-- No compatibility implies a gap for all marked embeddings, by isolation. -/
private theorem exists_uniform_gap (h : s.AdmissibleBasis X D) (P : CartierFrame s X D)
    (hg : P.action.WoundReduction P.data)
    (hno : ∀ σ : D →+* Z, MarkedEmbedding (s.coordinateRing X) σ →
      ‖Unitriangular.map σ P.basisChange / Unitriangular.map D.subtype P.basisChange‖ ≤ 1 →
        σ = D.subtype) :
    ∃ Δ : ℝ, 1 < Δ ∧ ∀ σ : D →+* Z, MarkedEmbedding (s.coordinateRing X) σ →
      ‖Unitriangular.map σ P.basisChange / Unitriangular.map D.subtype P.basisChange‖ ≤ Δ →
        σ = D.subtype := by
  have := h.sphericallyComplete
  have := h.infinite
  obtain ⟨z, hz⟩ := h.exists_orthonormalPBasis
  obtain ⟨Δ, hΔ, iso⟩ := hg.exists_norm_gap hz
  refine ⟨Δ, hΔ, fun σ markedEmbedding bd => hno σ markedEmbedding ?_⟩
  obtain ⟨M, _, lev, hM⟩ := markedEmbedding.level
  let t := σ.codRestrict M hM
  have e : t ∘ P.originalData = algebraMap D M ∘ P.originalData :=
    funext fun i => Subtype.ext (markedEmbedding.fixed _ (P.originalData_mem i))
  have r : ‖Unitriangular.map σ P.basisChange / Unitriangular.map D.subtype P.basisChange‖ =
      ‖Unitriangular.map t P.basisChange / Unitriangular.map (algebraMap D M) P.basisChange‖ :=
    norm_map_ratio M.subtype isometry_subtype_coe (Unitriangular.map t P.basisChange)
      (Unitriangular.map (algebraMap D M) P.basisChange)
  rw [r] at bd ⊢
  apply iso (ContractiveHom.algebraMap D M) (lev.pMonomialBound hz.bound) _ bd
  change ‖P.action.act _ (algebraMap D M ∘ P.action.act P.basisChange P.originalData)‖ ≤ 1
  rw [P.action.map_act, P.action.div_act_act, ← e, ← P.action.map_act]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    (fun i => (markedEmbedding.close.norm _).trans_le
      ((norm_le_pi_norm P.data i).trans P.norm_data))

/-- Use the gap to rule out an infinite chain. -/
private theorem trivial_embeddings
    (h : s.AdmissibleBasis X D) (P : CartierFrame s X D)
    (hno : ∀ σ : D →+* Z, MarkedEmbedding (s.coordinateRing X) σ →
      ‖Unitriangular.map σ P.basisChange / Unitriangular.map D.subtype P.basisChange‖ ≤ 1 →
        σ = D.subtype) :
    ∃ C, s.AdmissibleBasis X C ∧ IsRigid (s.coordinateRing X) C := by
  have := h.sphericallyComplete
  have := h.radii
  have := h.infinite
  obtain ⟨z, hz⟩ := h.exists_orthonormalPBasis
  have good := P.woundReduction h.toCompleteCoordinateBasis
  obtain ⟨Δ, hΔ, rig⟩ := exists_uniform_gap h P good hno
  by_contra! hn
  obtain ⟨C, strict, cand, quot⟩ := h.exists_descending_chain hn
  choose le fin sep close using quot
  have cs (i) := (cand i).sphericallyComplete
  have cr (i) := (cand i).radii
  let H := ⨅ i, C i
  have le' (i) : Fact (H ≤ C i) := ⟨iInf_le C i⟩
  have base : s.CoordinateBasis X H := .iInf (fun i => (cand i).toCoordinateBasis) strict.antitone
  have allow (i) := (cand i).diagonalStable
  have : SphericallyComplete H := (Saturation.DiagonalStable.iInf allow).sphericallyComplete
  obtain ⟨b, hb⟩ := base.exists_orthonormalPBasis
  refine not_strictAnti_of_frame_gap C hz hb.pBasis.spanning ?_
    (fun i => base.coordinateRing_le (P.originalData_mem i)) good hΔ
    (fun i _ _ _ _ _ e bd => (close i).eq_of_ratio_le (cand i).coordinateRing_le rig e bd.le) strict
  intro a ha
  filter_upwards [Saturation.DiagonalStable.iInf_pMonomialBound allow strict.antitone hb ha]
    with i hi
  have nz j := (map_ne_zero (algebraMap H (C i))).mpr (hb.pBasis.ne_zero j)
  refine ⟨(hi.independent nz).isPBasis ?_, hi⟩
  rw [(cand i).pBasis.pRank_eq, Nat.card_fin]

/-- Suppose a center approximated by a coordinate polynomial separates the
nonidentity marked embeddings from the inclusion. Then the same coordinates
give an admissible basis over a field with no nonidentity marked embeddings. -/
theorem exists_rigid_basis (h : s.AdmissibleBasis X D) (a : D)
    (u : Z) (hu : u ∈ s.allCoordinateRing) (hn : ‖u - a‖ ≤ 1)
    (hs : ∀ σ : D →+* Z, MarkedEmbedding (s.coordinateRing X) σ → σ ≠ D.subtype →
      1 ≤ ‖σ a - (a : Z)‖) :
    ∃ C, s.AdmissibleBasis X C ∧ IsRigid (s.coordinateRing X) C := by
  obtain ⟨_, P, h', hno⟩ := exists_frame_with_trivial_compatible_embeddings h a u hu hn hs
  exact trivial_embeddings h' P hno

end MarkedEmbedding

end OAI.AlgebraicGeometry.Resolution.Arcs
end
-- <<< OAI.AlgebraicGeometry.Resolution.Arcs.RigidBasis


-- >>> OAI.RingTheory.PowerSeries.PolynomialReduction
section
/-!
# Polynomial reduction along a Frobenius recursion

In characteristic `p`, let `B` be a domain with an ideal `I`, working in
power series over a larger domain `R` obtained by allowing denominators.
Suppose `y` is over `B`, polynomial mod `I`, and (separable recursion)
`y ∈ B[X,y^p]`. Then every `z ∈ R[X,y]` which is over `B` is polynomial mod `I`.

After clearing a denominator `d`, we track `y` and `d*z` in a finitely
generated subring of `B`, bootstrap polynomiality mod every power of
the contracted ideal, and use Artin–Rees to divide back by `d`.
-/

section
noncomputable section
open Filter PowerSeries
namespace OAI.RingTheory.PowerSeries

variable {R : Type*} [CommRing R]

/-- Power series defined over `B` whose image modulo `I` is polynomial. -/
def polynomialMod (B : Subring R) (I : Ideal B) : Subring R⟦X⟧ :=
  (polynomialSubring.comap (PowerSeries.map (Ideal.Quotient.mk I))).map (PowerSeries.map B.subtype)

theorem mem_polynomialMod {B : Subring R} {I : Ideal B} {f : R⟦X⟧} :
    f ∈ polynomialMod B I ↔ ∃ h : ∀ n, coeff n f ∈ B, ∀ᶠ n in atTop, (⟨_, h n⟩ : B) ∈ I := by
  simp only [polynomialMod, Subring.mem_map, Subring.mem_comap, mem_polynomialSubring,
    isPolynomial_iff_eventually, coeff_map, Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · rintro ⟨g, hg, rfl⟩
    simp [hg]
  · rintro ⟨h, he⟩
    refine ⟨mk (fun n => ⟨_, h n⟩), ?_, ?_⟩
    · simpa only [coeff_mk]
    · ext; simp

private theorem X_mem_polynomialMod (B : Subring R) (I : Ideal B) : X ∈ polynomialMod B I :=
  Subring.mem_map.mpr ⟨X, Subring.mem_comap.mpr (by rw [map_X]; exact isPolynomial_X), map_X _⟩

private theorem C_mem_polynomialMod (B : Subring R) (I : Ideal B) (a : R) (ha : a ∈ B) :
    C a ∈ polynomialMod B I :=
  Subring.mem_map.mpr ⟨C ⟨a, ha⟩, Subring.mem_comap.mpr (by rw [map_C]; exact isPolynomial_C _), by simp⟩

private def jetSubring (B : Subring R) (n : ℕ) : Subring R⟦X⟧ := {
  carrier := {f | ∀ k, k ≤ n → coeff k f ∈ B}
  zero_mem' := by intro k _; simp
  one_mem' := by intro k _; simp [coeff_one, apply_ite]
, add_mem' hf hg := by intro k hk; rw [map_add]; exact add_mem (hf k hk) (hg k hk)
  neg_mem' hf := by intro k hk; rw [map_neg]; exact neg_mem (hf k hk)
  mul_mem' hf hg := by
    intro k hk; rw [coeff_mul]
    refine sum_mem fun ij hij => ?_
    have := Finset.mem_antidiagonal.mp hij
    exact mul_mem (hf _ (by omega)) (hg _ (by omega))
}

/-- `f ∈ B[X,a]`. -/
def GeneratedOver (B : Subring R) (a f : R⟦X⟧) : Prop :=
  ∀ T : Subring R⟦X⟧, X ∈ T → (∀ b ∈ B, C b ∈ T) → a ∈ T → f ∈ T

variable {B : Subring R} {y z : R⟦X⟧}

private theorem coeff_pow_char (p : ℕ) [Fact p.Prime] [CharP R p] (m : ℕ) :
    coeff m (y ^ p) = if p ∣ m then coeff (m / p) y ^ p else 0 := by
  simpa only [pow_one] using coeff_char_pow_iterate p 1 m y

private theorem coeffs_over (p : ℕ) [Fact p.Prime] [CharP R p]
    (he : GeneratedOver B (y ^ p) y) (h0 : coeff 0 y ∈ B) : ∀ n, coeff n y ∈ B := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n.eq_zero_or_pos with rfl | hn
    · exact h0
    suffices y ∈ jetSubring B n from this n le_rfl
    apply he
    · intro k _; simp [coeff_X, apply_ite]
    · intro b hb k _; simp [coeff_C, apply_ite, hb]
    · intro k hk
      rw [coeff_pow_char]
      split
      · exact pow_mem (ih _ ((Nat.div_le_div_right hk).trans_lt
          (Nat.div_lt_self hn (Fact.out : p.Prime).one_lt))) _
      · exact zero_mem _

private theorem mem_polynomialMod_pow (p : ℕ) [Fact p.Prime] [CharP R p]
    (he : GeneratedOver B (y ^ p) y) {I : Ideal B} (hy : y ∈ polynomialMod B I) (n : ℕ) :
    y ∈ polynomialMod B (I ^ (n + 1)) := by
  induction n with
  | zero => simpa using hy
  | succ n ih =>
    refine he _ (X_mem_polynomialMod ..) (C_mem_polynomialMod _ _) ?_
    obtain ⟨hc, hc'⟩ := mem_polynomialMod.mp ih
    obtain ⟨hp, _⟩ := mem_polynomialMod.mp (pow_mem ih p)
    refine mem_polynomialMod.mpr ⟨hp, ?_⟩
    have pp := (Fact.out : p.Prime)
    obtain ⟨m, hm⟩ := eventually_atTop.mp hc'
    refine eventually_atTop.mpr ⟨m * p, fun k hk => ?_⟩
    have : (⟨_, hp k⟩ : B) = if p ∣ k then (⟨_, hc (k / p)⟩ : B) ^ p else 0 :=
      Subtype.ext (by by_cases h : p ∣ k <;> simp [coeff_pow_char, h])
    rw [this]
    split
    · have hk' := Ideal.pow_mem_pow (hm _ ((Nat.le_div_iff_mul_le pp.pos).mpr hk)) p
      rw [← pow_mul] at hk'
      exact Ideal.pow_le_pow_right
        ((show n + 1 + 1 ≤ (n + 1) * 2 by omega).trans (Nat.mul_le_mul_left _ pp.two_le)) hk'
    · exact zero_mem _

private theorem eventually_generatedOver {ι : Type*} {l : Filter ι} (hz : GeneratedOver B y z)
    (S : ι → Subring R) (hS : ∀ b ∈ B, ∀ᶠ i in l, b ∈ S i) :
    ∀ᶠ i in l, GeneratedOver (S i) y z := by
  let T : Subring R⟦X⟧ :=
    { carrier := {f | ∀ᶠ i in l, GeneratedOver (S i) y f}
      zero_mem' := Eventually.of_forall (fun _ _ _ _ _ => zero_mem _)
      one_mem' := Eventually.of_forall (fun _ _ _ _ _ => one_mem _)
    , add_mem' hf hg := (hf.and hg).mono fun _ ⟨a, b⟩ _ x c h => add_mem (a _ x c h) (b _ x c h)
      neg_mem' hf := hf.mono fun _ a _ x c h => neg_mem (a _ x c h)
      mul_mem' hf hg := (hf.and hg).mono fun _ ⟨a, b⟩ _ x c h => mul_mem (a _ x c h) (b _ x c h) }
  exact hz T (Eventually.of_forall fun _ _ x _ _ => x)
    (fun b hb => (hS b hb).mono fun _ h _ _ c _ => c _ h)
    (Eventually.of_forall fun _ _ _ _ h => h)

variable [IsDomain R]

private theorem clear_denoms (hz : GeneratedOver ⊤ y z)
    (hd : ∀ a, ∃ d ∈ B, d ≠ 0 ∧ d * a ∈ B) :
    ∃ d ∈ B, d ≠ 0 ∧ GeneratedOver B y (C d * z) := by
  let T : Subring R⟦X⟧ :=
    { carrier := {f | ∃ d ∈ B, d ≠ 0 ∧ GeneratedOver B y (C d * f)}
      zero_mem' := ⟨1, one_mem _, one_ne_zero, by simp [GeneratedOver]⟩
      one_mem' := ⟨1, one_mem _, one_ne_zero, by simp [GeneratedOver]⟩
    , add_mem' := by
        rintro f g ⟨d, dB, d0, hf⟩ ⟨e, eB, e0, hg⟩
        refine ⟨d * e, mul_mem dB eB, mul_ne_zero d0 e0, fun _ x c h => ?_⟩
        rw [map_mul, mul_add, mul_assoc, mul_assoc, mul_left_comm _ _ f]
        exact add_mem (mul_mem (c _ eB) (hf _ x c h)) (mul_mem (c _ dB) (hg _ x c h))
      neg_mem' := by
        rintro f ⟨d, dB, d0, hf⟩
        exact ⟨d, dB, d0, fun _ x c h => by rw [mul_neg]; exact neg_mem (hf _ x c h)⟩
      mul_mem' := by
        rintro f g ⟨d, dB, d0, hf⟩ ⟨e, eB, e0, hg⟩
        refine ⟨d * e, mul_mem dB eB, mul_ne_zero d0 e0, fun _ x c h => ?_⟩
        rw [map_mul, mul_mul_mul_comm]
        exact mul_mem (hf _ x c h) (hg _ x c h) }
  apply hz T
  · exact ⟨1, one_mem _, one_ne_zero, fun _ x _ _ => by simpa⟩
  · intro a _
    obtain ⟨d, dB, d0, h⟩ := hd a
    exact ⟨d, dB, d0, fun _ _ c _ => by rw [← map_mul]; exact c _ h⟩
  · exact ⟨1, one_mem _, one_ne_zero, fun _ _ _ h => by simpa⟩

/-- Division by a fixed denominator: Artin–Rees over the smaller ring. -/
private theorem cancel {S T : Type*} [CommRing S] [IsNoetherianRing S] [CommRing T] [IsDomain T]
    (i : S →+* T) (I : Ideal T) (d : T) (hd : d ≠ 0) :
    ∃ n : ℕ, ∀ a ∈ (I.comap i) ^ (n + 1), ∀ b, i a = d * b → b ∈ I := by
  let P := I.comap i
  let J := (Ideal.span {d}).comap i
  obtain ⟨n, hn⟩ := P.exists_pow_inf_eq_pow_smul J
  have h : P ^ (n + 1) ⊓ J ≤ (Ideal.span {d} * I).comap i := by
    specialize hn (n + 1) (Nat.le_succ _)
    simp only [smul_eq_mul, Ideal.mul_top, Nat.add_sub_cancel_left, pow_one] at hn
    rw [hn, mul_comm]
    refine Ideal.mul_le.mpr (fun a ha b hb => ?_)
    rw [Ideal.mem_comap, map_mul]
    exact Ideal.mul_mem_mul ha.2 hb
  refine ⟨n, fun a ha b hab => ?_⟩
  obtain ⟨b', hb', hb⟩ := Ideal.mem_span_singleton_mul.mp
    (h ⟨ha, Ideal.mem_span_singleton.mpr ⟨b, hab⟩⟩)
  rwa [mul_left_cancel₀ hd (hb.trans hab)] at hb'

/-- Polynomiality modulo `I` passes from `y` to series in `R[X, y]` defined over `B`,
provided `y ∈ B[X, y^p]` and every element of `R` admits a denominator in `B`. -/
theorem mem_polynomialMod_of_generatedOver (p : ℕ) [Fact p.Prime] [CharP R p]
    (hd : ∀ a, ∃ d ∈ B, d ≠ 0 ∧ d * a ∈ B)
    {I : Ideal B} (hy : y ∈ polynomialMod B I) (he : GeneratedOver B (y ^ p) y)
    (hz : GeneratedOver ⊤ y z) (hz' : ∀ n, coeff n z ∈ B) : z ∈ polynomialMod B I := by
  classical
  obtain ⟨d, dB, d0, hw⟩ := clear_denoms hz hd
  obtain ⟨hc, ht⟩ := mem_polynomialMod.mp hy

  -- Pass to a suitable finitely generated subring.
  let subs := fun s : Finset B => Subring.closure (B.subtype '' (s : Set B))
  have hs : ∀ b ∈ B, ∀ᶠ s in atTop, b ∈ subs s := by
    intro b hb
    filter_upwards [eventually_ge_atTop ({⟨b, hb⟩} : Finset B)] with s hs
    exact Subring.subset_closure ⟨_, hs (Finset.mem_singleton_self _), rfl⟩
  obtain ⟨s, h0, he, hw⟩ := ((hs _ (hc 0)).and
    ((eventually_generatedOver he subs hs).and (eventually_generatedOver hw subs hs))).exists
  have : IsNoetherianRing (subs s) :=
    is_noetherian_subring_closure _ ((Finset.finite_toSet _).image _)
  have hsub : subs s ≤ B := Subring.closure_le.mpr (by rintro _ ⟨b, _, rfl⟩; exact b.property)
  let i := Subring.inclusion hsub
  let J := I.comap i

  obtain ⟨n, hcancel⟩ := cancel i I ⟨d, dB⟩ (fun h => d0 (congrArg Subtype.val h))
  have hbase : y ∈ polynomialMod (subs s) J := mem_polynomialMod.mpr ⟨coeffs_over p he h0, ht⟩
  have htail : C d * z ∈ polynomialMod (subs s) (J ^ (n + 1)) :=
    hw _ (X_mem_polynomialMod ..) (C_mem_polynomialMod _ _) (mem_polynomialMod_pow p he hbase n)
  obtain ⟨_, ht'⟩ := mem_polynomialMod.mp htail
  refine mem_polynomialMod.mpr ⟨hz', ht'.mono fun m hm => hcancel _ hm _ ?_⟩
  exact Subtype.ext (coeff_C_mul ..)

end OAI.RingTheory.PowerSeries
end
-- <<< OAI.RingTheory.PowerSeries.PolynomialReduction

-- >>> OAI.AlgebraicGeometry.Resolution.Arcs.FrameFactorization
section
/-!
# Factoring a frame under an arc with trivial reduction

Let `g` be a unitriangular frame taking a tuple `l` to wound reduction. Suppose
`τ` translates the p-generators, has trivial reduction and sends `l` to polynomials.
Then `exists_frame_factorization` factors `τ g` into an integral matrix and a
matrix polynomial after an additive substitution.

The proof works up the superdiagonals. Algebraic descent in the completed
fraction field of bounded series gives an approximate additive relation for
each new entry of the quotient. Comparing two shifts controls the reduction
after rescaling. Thus a polynomial in an extended substitution ring approximates
the entry to within one. The same comparison proves that the translation ratio
of the final reduced quotient is polynomial.
-/

section

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs

open OAI.LinearAlgebra OAI.RingTheory OAI.RingTheory.Frobenius
open OAI.Analysis.Nonarchimedean BoundedSeries Decimation

universe u

/-! ## Algebraic descent on the next superdiagonal -/

section Descent

variable {p n : ℕ} {D : Type u} [NormedField D] [IsUltrametricDist D]

lemma algebraic_of_mem_polynomialSubring [Fact p.Prime] [CharP D p]
    (A : AdditiveSubstitution.Integral p D)
    {M : Type u} [Field M] (f : BoundedSeries D →+* M)
    {H : Subfield M} (hc : ∀ a, f (C a) ∈ H) (hx : f X ∈ H) :
    Set.MapsTo f A.polynomialSubring (Subalgebra.algebraicClosure H M) := by
  let S := Subalgebra.algebraicClosure H M
  have sub {x : M} (h : x ∈ H) : x ∈ S := S.algebraMap_mem ⟨x, h⟩
  change A.polynomialSubring ≤ S.toSubring.comap f
  refine A.polynomialSubring_le (fun a => sub (hc a)) (sub hx) ?_
  suffices IsAlgebraic H (f A.coordinate) from (Subalgebra.mem_algebraicClosure H M).mpr this
  let r := (f.comp C.toRingHom).codRestrict H hc
  let b : H := ⟨f (X ^ (p ^ A.twist)), by rw [map_pow]; exact H.pow_mem hx _⟩
  refine ⟨A.cover.map r - Polynomial.C b, ?_, ?_⟩
  · rw [sub_ne_zero]
    intro he
    have h : r (A.cover.coeff 1) = 0 := by rw [← Polynomial.coeff_map, he]; simp
    exact A.linear_ne_zero (r.injective (h.trans (map_zero r).symm))
  · rw [map_sub, Polynomial.aeval_C, sub_eq_zero, Polynomial.aeval_def, Polynomial.eval₂_map]
    change A.cover.eval₂ (f.comp C.toRingHom) (f A.coordinate) = f (X ^ (p ^ A.twist))
    rw [← Polynomial.hom_eval₂, A.eval₂_coordinate_cover]

lemma norm_div_sub_le_one_of_integralThrough {M : Type u} [NormedField M] [IsUltrametricDist M]
    {g g' h : Unitriangular n M} (hg : ‖g' / g‖ ≤ 1)
    {i j : Fin n} (hlow : (g / h).IntegralThrough (j.val - i.val)) :
    ‖(g / h) i j - (g' / h) i j‖ ≤ 1 := by
  have h := (Unitriangular.integralThrough_of_norm_le_one hg _).norm_mul_sub hlow rfl
  rw [div_mul_div_cancel, sub_right_comm] at h
  rw [norm_sub_rev]
  simpa only [sub_add_cancel] using Ultrametric.add h (Unitriangular.norm_le_one_iff.mp hg i j)

variable [Fact p.Prime] [CharP D p]
  [SphericallyComplete D] [AllRadii D] [Infinite (ResidueRing D)]
  {ι σ : Type} [Fintype ι] [Finite σ]

/-- If the lower superdiagonals of the frame quotient are integral, each entry
on the next superdiagonal satisfies an approximate additive relation. -/
theorem approximateAdditiveRelation_of_integralThrough
    {x : σ → D} (hx : IsOrthonormalPBasis p x)
    (τ :ContractiveHom D (BoundedSeries D)) (hb : ∀ a, constantCoeff (τ a) = a)
    {U : FrameAction.{u} n ι} {l : ι → D} (hl : ∀ i, (τ (l i)).IsPolynomial)
    {g : Unitriangular n D} (hg : U.WoundReduction (U.act g l))
    (A : AdditiveSubstitution.Integral p D) (h : Unitriangular n (BoundedSeries D))
    (hh : h.EntriesIn A.polynomialSubring) (i j : Fin n)
    (hlow : (Unitriangular.map τ.toRingHom g / h).IntegralThrough (j.val - i.val)) :
    ApproximateAdditiveRelation p ((Unitriangular.map τ.toRingHom g / h) i j) := by
  obtain ⟨M, _, _, _, _, f, hf, hy, hτx⟩ := exists_complete_extension_with_pBasis hx τ hb
  let τ' := f.comp τ
  let g₀ := Unitriangular.map τ'.toRingHom g
  have good₀ : U.WoundReduction (U.act g₀ (τ' ∘ l)) := by
    change U.WoundReduction (U.act (Unitriangular.map τ'.toRingHom g) (τ'.toRingHom ∘ l))
    rw [← U.map_act]
    exact hg.map_of_orthonormalPBasis hx τ' hτx
  -- Field of rational functions.
  let c := f.comp C
  let y (k) := f (Option.elim' X (fun i => C (x i)) k)
  let H := Subfield.closure (Set.range c ∪ Set.range y)
  have hc (a) : f (C a) ∈ H := Subfield.subset_closure (Or.inl ⟨a, rfl⟩)
  have hX : f X ∈ H := Subfield.subset_closure (Or.inr ⟨none, rfl⟩)
  have hl' (i) : τ' (l i) ∈ H :=
    polynomialSubring_le (A := H.toSubring.comap f.toRingHom) hc hX (hl i)
  have hxy : Set.range (c ∘ x) ⊆ Set.range y := by
    rintro _ ⟨i, rfl⟩
    exact ⟨some i, rfl⟩
  -- Descend. g' is algebraic over H, close to g₀ up to left multiplication.
  obtain ⟨g', hd, ha⟩ :=
    exists_algebraic_frame c hx.pBasis.spanning hy hxy (H := H) rfl hl' good₀
  -- Apply the approximate relation lemma to the (i,j) discrepancy.
  let h₀ := Unitriangular.map f.toRingHom h
  refine approximateAdditiveRelation_of_algebraic f hf (H := H) ?_ (w := (g' / h₀) i j) ?_ ?_
  · refine Subfield.closure_le.mpr fun v hv => Subfield.subset_closure ?_
    rcases hv with ⟨a, rfl⟩ | ⟨_ | k, rfl⟩
    · exact ⟨⟨C a, isPolynomial_C a⟩, rfl⟩
    · exact ⟨⟨X, isPolynomial_X⟩, rfl⟩
    · exact ⟨⟨C (x k), isPolynomial_C _⟩, rfl⟩
  · have ha' : g'.EntriesIn (Subalgebra.algebraicClosure H M) :=
      fun i j => (Subalgebra.mem_algebraicClosure H M).mpr (ha i j)
    have hh' := hh.map f.toRingHom (algebraic_of_mem_polynomialSubring A f.toRingHom hc hX)
    exact (Subalgebra.mem_algebraicClosure H M).mp (ha'.div hh' i j)
  · have hlow' := hlow.map f.toRingHom (fun z hz => (hf z).trans_le hz)
    change ‖Unitriangular.map f.toRingHom (Unitriangular.map τ.toRingHom g / h) i j - _‖ ≤ 1
    rw [map_div] at hlow' ⊢
    exact norm_div_sub_le_one_of_integralThrough hd hlow'

end Descent

/-!
## Comparing two shifts into two-variable series

Fix an integral substitution `A`, writing `α` for its series endomorphism, `c` for
its substitution polynomial. We compare two maps into series in the outer
variable `X` and inner variable `Y`.

* `shiftVar` translates `X` to `X+Y` after applying `α`.
* `shiftCoeffs` maps the coefficients into the inner series ring using `τ`
  followed by `α` and maps `X` to `c(X)`.

They agree on the image of `τ`. After reduction of integral series, both
perform the substitution, and the first then translates.

Both maps send the polynomial subring of the substitution into `shiftRing`.
Integral elements there reduce to polynomials in `X` by the Frobenius
recursion and Artin–Rees argument of `PowerSeries.PolynomialReduction`.
-/

section Shifts

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
  {p : ℕ} [Fact p.Prime] [CharP K p] (A : AdditiveSubstitution.Integral p K) (τ :ContractiveHom K (BoundedSeries K))

/-- Apply the twisted substitution and translate the resulting series in a new variable. -/
def shiftVar : BoundedSeries K →+* BoundedSeries (BoundedSeries K) :=
  translate.toRingHom.comp A.twistedMap

theorem norm_twistedMap_apply_le (x : K) :
    ‖(A.twistedMap.comp τ.toRingHom) x‖ ≤ ‖x‖ ^ p ^ A.twist := by
  rw [RingHom.comp_apply, A.norm_twistedMap]
  exact pow_le_pow_left₀ (norm_nonneg _) (τ.norm_le x) _

/-- Apply the motion to the coefficients and use the covering polynomial for `X`. -/
def shiftCoeffs : BoundedSeries K →+* BoundedSeries (BoundedSeries K) :=
  (reparam (map C (ofPolynomial A.cover))).toRingHom.comp (mapHolder _ (norm_twistedMap_apply_le A τ))

variable {f : BoundedSeries K}

theorem norm_shiftVar (hf : ‖f‖ ≤ 1) : ‖shiftVar A f‖ ≤ 1 :=
  (translate.norm_le _).trans (A.norm_twistedMap_le_one hf)

theorem norm_shiftCoeffs (hf : ‖f‖ ≤ 1) : ‖shiftCoeffs A τ f‖ ≤ 1 :=
  ((reparam _).norm_le _).trans (norm_mapHolder_le_one _ _ hf)

theorem reduceCoeff₂_shiftVar (hf : ‖f‖ ≤ 1) :
    reduceCoeff₂ (shiftVar A f) = PowerSeries.translate (reduceCoeff (A.twistedMap f)) :=
  reduceCoeff₂_translate (A.norm_twistedMap_le_one hf)

theorem shiftVar_C (x : K) : shiftVar A (C x) = C (C (x ^ p ^ A.twist)) := by simp [shiftVar]

theorem shiftCoeffs_C (x : K) : shiftCoeffs A τ (C x) = C (A.twistedMap (τ x)) := by simp [shiftCoeffs]

omit [CharP K p] in
private theorem c_zero : constantCoeff (map C (ofPolynomial A.cover)) = 0 := by
  rw [constantCoeff_map, A.constantCoeff_cover, map_zero]

omit [Fact p.Prime] [CharP K p] in
private theorem norm_c : ‖map C (ofPolynomial A.cover)‖ ≤ 1 := ((map C).norm_le _).trans A.integral

theorem shiftCoeffs_X : shiftCoeffs A τ X = map C (ofPolynomial A.cover) := by
  simp [shiftCoeffs, reparam_X (c_zero A) (norm_c A), -map_ofPolynomial]

theorem reduceCoeff₂_shiftCoeffs (hg : HasTrivialReduction τ) (hf : ‖f‖ ≤ 1) :
    reduceCoeff₂ (shiftCoeffs A τ f) = PowerSeries.map PowerSeries.C (reduceCoeff (A.twistedMap f)) := by
  rw [← reduceCoeff₂_map_C (A.norm_twistedMap_le_one hf), A.twistedMap_apply,
    map_reparam C A.constantCoeff_cover A.integral]
  change reduceCoeff₂ (reparam _ (mapHolder _ (norm_twistedMap_apply_le A τ) f)) = _
  have h1 := norm_mapHolder_le_one _ (norm_twistedMap_apply_le A τ) hf
  have h2 := ((map C).norm_le _).trans (norm_mapFrobenius_le_one p A.twist hf)
  rw [reduceCoeff₂_reparam (c_zero A) (norm_c A) h1, reduceCoeff₂_reparam (c_zero A) (norm_c A) h2]
  apply congrArg (PowerSeries.reparam _)
  ext i : 1
  rw [coeff_reduceCoeff₂ h1, coeff_reduceCoeff₂ h2, coeff_mapHolder, coeff_map, coeff_mapFrobenius,
    ← A.twistedMap_C, RingHom.comp_apply, A.reduceCoeff_twistedMap, A.reduceCoeff_twistedMap,
    reduceCoeff_C]
  exact congrArg A.reduction.twistedMap (hg _ ((norm_coeff_le f i).trans hf))

theorem translate_additive {P : Polynomial K} (hP : IsAdditivePolynomial p P) :
    translate (ofPolynomial P) = map C (ofPolynomial P) + C (ofPolynomial P) := by
  refine hP.induction (P := fun P => translate (ofPolynomial P) = map C (ofPolynomial P) + C (ofPolynomial P)) ?_ ?_ ?_
  · simp
  · intro _ _ h h'; simp only [map_add, h, h']; exact add_add_add_comm ..
  · intro a i
    simp only [map_mul, ofPolynomial_C, map_pow, ofPolynomial_X, translate_C, translate_X, add_pow_char_pow, map_C, map_X, mul_add]

/-- The two shifts agree on the image of a motion translating p-generators. -/
theorem shiftVar_eq_shiftCoeffs {κ : Type} [Finite κ] {y : κ → K} (hy : IsPSpanning p y)
    (hb : ∀ a, constantCoeff (τ a) = a)
    (hshift : ∀ i, ∃ c : K, τ c = C c ∧ τ (y i) = C (y i) + C c * X) :
    ∀ a, shiftVar A (τ a) = shiftCoeffs A τ (τ a) := by
  suffices (shiftVar A).comp τ.toRingHom = (shiftCoeffs A τ).comp τ.toRingHom from DFunLike.congr_fun this
  apply hy.boundedSeries_ext'
  · intro a; simp [shiftVar, shiftCoeffs, hb]
  intro i
  obtain ⟨c, hc, hi⟩ := hshift i
  change shiftVar A (τ (y i)) = shiftCoeffs A τ (τ (y i))
  have hx : shiftVar A X = map C (ofPolynomial A.cover) + C (ofPolynomial A.cover) := by
    simpa [shiftVar] using translate_additive A.isAdditive
  rw [hi, map_add, map_mul, map_add, map_mul, shiftVar_C, shiftVar_C, hx,
    shiftCoeffs_C, shiftCoeffs_C, shiftCoeffs_X, hc, hi, map_add,
      map_mul, A.twistedMap_X, A.twistedMap_C, A.twistedMap_C,
    map_add, map_mul, mul_add]
  abel

/-! ### The common subring -/

/-- Subring generated by the outer polynomials and the shifted substitution coordinate. -/
def shiftRing : Subring (BoundedSeries (BoundedSeries K)) :=
  Subring.closure (insert (shiftCoeffs A τ A.coordinate) {f | IsPolynomial f})

theorem polynomial_mem_shiftRing {z : BoundedSeries (BoundedSeries K)}
    (h : IsPolynomial z) : z ∈ shiftRing A τ :=
  Subring.subset_closure (Set.mem_insert_of_mem _ h)

theorem shiftVar_mem_shiftRing (h : f ∈ A.polynomialSubring) : shiftVar A f ∈ shiftRing A τ :=
  polynomial_mem_shiftRing _ _ (IsPolynomial.translate h)

theorem shiftCoeffs_mem_shiftRing (h : f ∈ A.polynomialSubring) : shiftCoeffs A τ f ∈ shiftRing A τ := by
  apply A.polynomialSubring_le (S := (shiftRing A τ).comap (shiftCoeffs A τ)) _ _ _ h
  · intro x
    rw [Subring.mem_comap, shiftCoeffs_C]
    exact polynomial_mem_shiftRing _ _ (isPolynomial_C _)
  · rw [Subring.mem_comap, shiftCoeffs_X]
    exact polynomial_mem_shiftRing _ _ ((isPolynomial_ofPolynomial _).map C)
  · exact Subring.subset_closure (Set.mem_insert _ _)

private def reduction_hom : UnitBall.subring (BoundedSeries K) →+* PowerSeries (ResidueRing K) where
  toFun x := reduceCoeff x
  map_one' := reduceCoeff_one
  map_zero' := reduceCoeff_zero
  map_add' x y := reduceCoeff_add x.property y.property
  map_mul' x y := reduceCoeff_mul x.property y.property

private theorem tail_iff {z : BoundedSeries (BoundedSeries K)} (hz : ‖z‖ ≤ 1) :
    toPowerSeries z ∈ PowerSeries.polynomialMod (UnitBall.subring _) (RingHom.ker reduction_hom) ↔
      PowerSeries.IsPolynomial (reduceCoeff₂ z) := by
  simp only [PowerSeries.mem_polynomialMod, coeff_toPowerSeries, RingHom.mem_ker,
    PowerSeries.isPolynomial_iff_eventually, coeff_reduceCoeff₂ hz]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun i => (norm_coeff_le _ i).trans hz, h⟩⟩

private theorem recursion :
    let y := toPowerSeries (shiftCoeffs A τ A.coordinate)
    PowerSeries.GeneratedOver (UnitBall.subring _) (y ^ p) y := by
  intro y T hx hc hy
  apply A.coordinate_p_induction (T.comap (toPowerSeries.comp (shiftCoeffs A τ)))
  · rw [Subring.mem_comap, RingHom.comp_apply, shiftCoeffs_X]
    let F := toPowerSeries.comp (map (R := K) C).toRingHom
    change F (ofPolynomial A.cover) ∈ T
    rw [hom_ofPolynomial, Polynomial.eval₂_eq_sum_range]
    apply sum_mem
    intro i _
    apply mul_mem
    · have h : C (A.cover.coeff i) ∈ UnitBall.subring _ :=
        (C.norm_le _).trans (A.norm_coeff_le_one _)
      simpa [F] using hc _ h
    · exact pow_mem (by simpa [F]) _
  · intro a ha
    rw [Subring.mem_comap, RingHom.comp_apply, shiftCoeffs_C, toPowerSeries_C]
    exact hc _ (A.norm_twistedMap_le_one ((τ.norm_le _).trans ha))
  · rw [Subring.mem_comap, map_pow]; exact hy

variable [AllRadii K]

/-- Reduction in both variables sends integral elements of the common subring to
polynomials in the outer variable. -/
theorem polynomialReduction_of_mem_shiftRing
    (hg : HasTrivialReduction τ) {z : BoundedSeries (BoundedSeries K)}
    (hm : z ∈ shiftRing A τ) (hz : ‖z‖ ≤ 1) : PowerSeries.IsPolynomial (reduceCoeff₂ z) := by
  rw [← tail_iff hz]
  have := NoZeroDivisors.to_isDomain (BoundedSeries K)
  refine PowerSeries.mem_polynomialMod_of_generatedOver p ?_ ?_ (recursion A τ) ?_
    (fun i => (norm_coeff_le z i).trans hz)
  · -- Clear a scalar denominator.
    intro b
    obtain ⟨a, ha⟩ : ∃ a : K, ‖a‖ = (max 1 ‖b‖)⁻¹ :=
      AllRadii.exists_norm_eq _ (by positivity)
    have hc := (norm_C a).trans ha
    refine ⟨C a, UnitBall.mem_subring.mpr ?_, norm_pos_iff.mp ?_, UnitBall.mem_subring.mpr ?_⟩
    · exact hc.trans_le (inv_le_one_of_one_le₀ (le_max_left ..))
    · rw [hc]; positivity
    · rw [norm_mul, hc, inv_mul_le_iff₀ (by positivity), mul_one]
      exact le_max_right ..
  · rw [tail_iff (norm_shiftCoeffs A τ A.norm_coordinate_le),
      reduceCoeff₂_shiftCoeffs A τ hg A.norm_coordinate_le, A.twistedMap_coordinate,
      reduceCoeff_pow norm_X_le, reduceCoeff_X, map_pow, PowerSeries.map_X]
    exact PowerSeries.isPolynomial_X.pow _
  · intro T hx hc hy
    suffices shiftRing A τ ≤ T.comap toPowerSeries from this hm
    apply Subring.closure_le.mpr
    rintro _ (rfl | hf)
    · exact hy
    · apply PowerSeries.polynomialSubring_le (fun a => hc a trivial) hx
      exact isPolynomial_toPowerSeries.mpr hf

/-! ### Comparing on matrices -/

variable {n : ℕ} {e : Unitriangular n (BoundedSeries K)}

/-- The ratio comparing the two maps on `e` is defined over the common subring. -/
def RatioOverShiftRing (e : Unitriangular n (BoundedSeries K)) : Prop :=
  ((Unitriangular.map (shiftCoeffs A τ) e)⁻¹ * Unitriangular.map (shiftVar A) e).EntriesIn (shiftRing A τ)

omit [AllRadii K] in
/-- Dividing a transported frame by a substitution-polynomial frame gives a
quotient whose two shifts differ by a matrix over the common subring. -/
theorem ratioOverShiftRing (ha : ∀ x, shiftVar A (τ x) = shiftCoeffs A τ (τ x)) (g : Unitriangular n K)
    {f : Unitriangular n (BoundedSeries K)} (hf : f.EntriesIn A.polynomialSubring) :
    RatioOverShiftRing A τ (Unitriangular.map τ.toRingHom g / f) := by
  let G := Unitriangular.map τ.toRingHom g
  have he : Unitriangular.map (shiftVar A) G = Unitriangular.map (shiftCoeffs A τ) G :=
    Unitriangular.ext fun i j => ha (g i j)
  rw [RatioOverShiftRing, map_div, map_div, he, div_eq_mul_inv, div_eq_mul_inv,
    mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  exact (hf.map _ (fun _ => shiftCoeffs_mem_shiftRing A τ)).mul
    (hf.map _ (fun _ => shiftVar_mem_shiftRing A τ)).inv

/-- For an integral quotient, the reduced matrix has polynomial translation ratio
after applying the reduced substitution. -/
theorem polynomialTranslationRatio_of_norm_le_one (hg : HasTrivialReduction τ)
    (he : RatioOverShiftRing A τ e) (hle : ‖e‖ ≤ 1) :
    PolynomialTranslationRatio (Unitriangular.map A.reduction.twistedMap e.reduceCoeff) := by
  have hl := Unitriangular.integralThrough_of_norm_le_one hle n
  have hx := (hl.map _ (fun _ => norm_shiftVar A)).norm_le_one
  have hs := hl.map _ (fun _ => norm_shiftCoeffs A τ)
  have hsi := hs.inv.norm_le_one
  let e' := Unitriangular.map A.reduction.twistedMap e.reduceCoeff
  have eξ : (Unitriangular.map (shiftVar A) e).reduceCoeff₂ = Unitriangular.map PowerSeries.translate e' :=
    Unitriangular.ext fun i j => (reduceCoeff₂_shiftVar A (Unitriangular.norm_le_one_iff.mp hle i j)).trans
      (congrArg PowerSeries.translate (A.reduceCoeff_twistedMap _))
  have eσ : (Unitriangular.map (shiftCoeffs A τ) e).reduceCoeff₂ =
      Unitriangular.map (PowerSeries.map PowerSeries.C) e' :=
    Unitriangular.ext fun i j => (reduceCoeff₂_shiftCoeffs A τ hg
      (Unitriangular.norm_le_one_iff.mp hle i j)).trans
      (congrArg (PowerSeries.map PowerSeries.C) (A.reduceCoeff_twistedMap _))
  intro i j
  rw [← eσ, ← eξ, ← Unitriangular.reduceCoeff₂_inv hs.norm_le_one,
    ← Unitriangular.reduceCoeff₂_mul hsi hx, Unitriangular.reduceCoeff₂_apply]
  exact polynomialReduction_of_mem_shiftRing A τ hg (he i j) (Unitriangular.norm_le_one_iff.mp
    ((Unitriangular.norm_mul_le_max ..).trans (max_le hsi hx)) i j)

/-- Integrality on the lower superdiagonals gives sparse rescalings on the next one.
After multiplying an entry by a scalar of norm less than one, the difference
of its two shifts lies in the common subring up to an error of norm less than one. -/
theorem sparseRescaling_of_integralThrough (hg : HasTrivialReduction τ) (he : RatioOverShiftRing A τ e)
    {i j : Fin n} (hl : e.IntegralThrough (j.val - i.val)) :
    SparseRescaling A τ (e i j) := by
  let H := (Unitriangular.map (shiftCoeffs A τ) e)⁻¹ * Unitriangular.map (shiftVar A) e
  have hs := hl.map _ (fun _ => norm_shiftCoeffs A τ)
  have hH := hs.inv.mul (hl.map _ (fun _ => norm_shiftVar A))
  have herr : ‖shiftVar A (e i j) - shiftCoeffs A τ (e i j) - H i j‖ ≤ 1 := by
    have := hs.norm_mul_sub (i := i) (j := j) hH rfl
    rw [mul_inv_cancel_left] at this
    exact this
  intro a ha hfix d hd hle
  rw [PolynomialTranslationDifference, ← reduceCoeff₂_shiftCoeffs A τ hg hle,
    ← reduceCoeff₂_shiftVar A hle,
    ← reduceCoeff₂_sub (norm_shiftVar A hle) (norm_shiftCoeffs A τ hle)]
  let v := C a * e i j - d
  let Δ := shiftVar A v - shiftCoeffs A τ v
  let b := C (C (a ^ p ^ A.twist))
  let w := b * H i j - (shiftVar A d - shiftCoeffs A τ d)
  have hw : w ∈ shiftRing A τ :=
    sub_mem (mul_mem (polynomial_mem_shiftRing _ _ (isPolynomial_C _)) (he i j))
      (sub_mem (shiftVar_mem_shiftRing _ _ hd) (shiftCoeffs_mem_shiftRing _ _ hd))
  have hΔ : ‖Δ‖ ≤ 1 := Ultrametric.sub (norm_shiftVar A hle) (norm_shiftCoeffs A τ hle)
  have hlt : ‖Δ - w‖ < 1 := by
    have E : Δ - w = b * (shiftVar A (e i j) - shiftCoeffs A τ (e i j) - H i j) := by
      unfold Δ v w b
      rw [map_sub, map_sub, map_mul, map_mul, shiftVar_C,
        shiftCoeffs_C, hfix, A.twistedMap_C, mul_sub, mul_sub]
      abel
    rw [E, norm_mul, norm_C, norm_C, norm_pow]
    have := pow_lt_one₀ (norm_nonneg a) ha A.q_ne_zero
    exact (mul_le_of_le_one_right (by positivity) herr).trans_lt this
  have E : reduceCoeff₂ Δ = reduceCoeff₂ w := by rw [reduceCoeff₂,
      reduceCoeff₂, reduceCoeff_eq_of_norm_sub_lt hlt]
  rw [E]
  exact polynomialReduction_of_mem_shiftRing _ _ hg hw
    (Ultrametric.norm_le (by rw [norm_sub_rev]; exact hlt.le) hΔ)

end Shifts

/-! ## Factorization by induction on the superdiagonals -/

/-- Under trivial reduction, factor `τ g` as `e * f` with `e` integral, `f` based at
`g` and polynomial after substitution, and the transformed reduction of `e` having
polynomial translation ratio. -/
theorem exists_frame_factorization {p n : ℕ} [Fact p.Prime] {D : Type u}
    [NormedField D] [IsUltrametricDist D] [CharP D p]
    [SphericallyComplete D] [AllRadii D] [Infinite (ResidueRing D)]
    {ι σ κ : Type} [Fintype ι] [Finite σ] [Finite κ]
    {x : σ → D} (hx : IsOrthonormalPBasis p x)
    (τ :ContractiveHom D (BoundedSeries D)) (htrivial : HasTrivialReduction τ)
    (hb : ∀ a, constantCoeff (τ a) = a)
    (hscale : ∀ r : ℝ, 0 < r → ∃ c : D, ‖c‖ = r ∧ τ c = C c)
    {X : κ → D} (hX : IsPSpanning p X)
    (hshift : ∀ i, ∃ c : D, τ c = C c ∧ τ (X i) = C (X i) + C c * BoundedSeries.X)
    {U : FrameAction.{u} n ι}
    {l : ι → D} (hl : ∀ i, (τ (l i)).IsPolynomial)
    {g : Unitriangular n D} (hg : U.WoundReduction (U.act g l)) :
    ∃ (A : AdditiveSubstitution.Integral p D) (f : Unitriangular n (BoundedSeries D)),
      Unitriangular.map constantCoeff.toRingHom f = g ∧ f.EntriesIn A.polynomialSubring ∧
      ‖Unitriangular.map τ.toRingHom g / f‖ ≤ 1 ∧
      PolynomialTranslationRatio (Unitriangular.map A.reduction.twistedMap
        (Unitriangular.map τ.toRingHom g / f).reduceCoeff) := by
  let G := Unitriangular.map τ.toRingHom g
  have hratio {A : AdditiveSubstitution.Integral p D} {f : Unitriangular n (BoundedSeries D)}
      (hf : f.EntriesIn A.polynomialSubring) : RatioOverShiftRing A τ (G / f) :=
    ratioOverShiftRing A τ (shiftVar_eq_shiftCoeffs A τ hX hb hshift) g hf
  have hfactor : ∃ (A : AdditiveSubstitution.Integral p D) (f : Unitriangular n (BoundedSeries D)),
      f.EntriesIn A.polynomialSubring ∧ ‖G / f‖ ≤ 1 := by
    apply Unitriangular.exists_integral_ratio_of_entries _ (AdditiveSubstitution.Integral.id p D) G
    intro A f hf i j _ hlower
    apply exists_polynomial_approximation_in_extension hx hscale
    · exact approximateAdditiveRelation_of_integralThrough hx τ hb hl hg A f hf i j hlower
    · intro A' hA'
      exact sparseRescaling_of_integralThrough A' τ htrivial
        (hratio (fun i j => hA' (hf i j))) hlower
  obtain ⟨A, f, hf, hle⟩ := hfactor
  -- Adjust the constant term.
  let π : Unitriangular n (BoundedSeries D) →* Unitriangular n D :=
    Unitriangular.map constantCoeff.toRingHom
  let b := Unitriangular.map C.toRingHom (π (G / f))
  have hb0 : π b = π (G / f) := Unitriangular.ext (fun _ _ => constantCoeff_C _)
  have hG0 : π G = g := Unitriangular.ext (fun _ _ => hb _)
  have hbn : ‖b‖ ≤ 1 :=
    (Unitriangular.norm_map_le C _).trans ((Unitriangular.norm_map_le constantCoeff _).trans hle)
  have hb' : (b * f).EntriesIn A.polynomialSubring :=
    Unitriangular.EntriesIn.mul (fun _ _ => A.C_mem_polynomialSubring _) hf
  have hn : ‖G / (b * f)‖ ≤ 1 := by
    rw [div_eq_mul_inv, mul_inv_rev, ← mul_assoc]
    exact (Unitriangular.norm_mul_le_max ..).trans (max_le hle (by rwa [Unitriangular.norm_inv]))
  refine ⟨A, b * f, ?_, hb', hn,
    polynomialTranslationRatio_of_norm_le_one A τ htrivial (hratio hb') hn⟩
  change π (b * f) = _
  rw [map_mul, hb0, ← map_mul, div_mul_cancel, hG0]

end OAI.AlgebraicGeometry.Resolution.Arcs
end
-- <<< OAI.AlgebraicGeometry.Resolution.Arcs.FrameFactorization


-- >>> OAI.AlgebraicGeometry.Resolution.Arcs.NontrivialShift
section
/-!
# Tate descent and translations with nontrivial reduction

Suppose a strict motion becomes Tate after an integral substitution and is polynomial
on the marked coordinates. Translate by a root of the substitution and take constant
terms. The resulting map is a Frobenius iterate of a marked embedding.

When all such embeddings are trivial, translation preserves the constant terms.
Uniqueness for a p-basis implies that the translated series are unchanged. Tate descent
then shows that the original motion was already Tate.

A motion at the maximal contractive radius cannot be both strict and Tate. Trivial
reduction would imply both properties by frame preparation, the frame ratio criterion and
Tate descent.
-/

open OAI.RingTheory.Frobenius OAI.RingTheory

namespace OAI.AlgebraicGeometry.Resolution.Arcs

open MarkedEmbedding
open OAI.Analysis.Nonarchimedean Unramified Reduction

universe u

/-! ### Roots on an unramified level -/

section

open Polynomial

variable {p : ℕ} [Fact p.Prime]

theorem split_level {Z : Type*} [NormedField Z] [IsUltrametricDist Z] [IsAlgClosed Z]
    [CharP Z p] {D : Subfield Z} (A : AdditiveSubstitution.Integral p D) :
    ∃ M : Subfield Z, ∃ _ : Fact (D ≤ M), IsLevel D M ∧
      (A.map (ContractiveHom.algebraMap D M)).cover.Splits := by
  let B := A.map (ContractiveHom.algebraMap D Z)
  have hr (x : Z) (hx : x ∈ A.cover.rootSet Z) : B.cover.eval x = 0 :=
    (eval_map_algebraMap _ _).trans (mem_rootSet.mp hx).2
  obtain ⟨M, h, hM, -, hs⟩ := exists_level_split A.separable
    (fun x hx => B.norm_root_le (hr x hx)) (fun x hx y hy => B.root_gap (hr x hx) (hr y hy))
  exact ⟨M, h, hM, hs⟩

end

/-! ### Invariance under translation by the roots -/

section

variable {p : ℕ} [Fact p.Prime] {Z : Type*} [NormedField Z] [CharP Z p]
    {D M : Subfield Z} {Y : Set Z}
    {ι : Type*} [Finite ι] {x : ι → D}

/-- Membership from membership on a p-spanning family and high powers. -/
theorem mem_of_pow_mem (hx : IsPSpanning p x) {σ : D →+* Z}
    (hx' : ∀ i, σ (x i) ∈ M)
    {n : ℕ} (h : ∀ z, σ z ^ p ^ n ∈ M) : ∀ z, σ z ∈ M := by
  classical
  let := Fintype.ofFinite ι
  induction n with
  | zero => simpa using h
  | succ n ih =>
    apply ih
    intro z
    obtain ⟨c, rfl⟩ := hx.surjective_pSum z
    rw [map_pSum, pSum_eq, sum_pow_char_pow]
    refine M.sum_mem fun i _ => ?_
    rw [mul_pow, ← pow_mul, ← pow_succ', pMonomial_eq]
    exact M.mul_mem (h _) (M.pow_mem (M.prod_mem (fun j _ => M.pow_mem (hx' j) _)) _)

variable [IsAlgClosed Z]

theorem eq_iterateFrobenius_of_rigid [Fact (D ≤ M)]
    (hd : IsRigid Y D) (hx : IsPSpanning p x) (hy : ∀ i,
      (x i : Z) ∈ Y) (hM : IsLevel D M)
    (n : ℕ) (σ : D →+* M)
    (fix : ∀ z : D, (z : Z) ∈ Y → σ z = algebraMap D M z ^ p ^ n)
    (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (bd : ∀ z, ‖σ z - algebraMap D M z ^ p ^ n‖ ≤ (r * ‖z‖) ^ p ^ n)
    (z : D) :
    σ z = algebraMap D M z ^ p ^ n := by
  let e := iterateFrobeniusEquiv Z p n
  let g := e.symm.toRingHom.comp (M.subtype.comp σ)
  have hg (w) : g w ^ p ^ n = σ w := e.apply_symm_apply _
  have fixed (w : D) (hw : (w : Z) ∈ Y) : g w = w := by
    apply e.injective
    change g w ^ p ^ n = (w : Z) ^ p ^ n
    rw [hg, fix _ hw]; rfl
  have close : IsClose g := by
    refine ⟨r, hr, fun w =>
      (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hr.1.le (norm_nonneg _))
        (pow_ne_zero n (NeZero.ne p))).mp ?_⟩
    rw [← norm_pow, sub_pow_char_pow, hg]
    exact bd w
  have level : InLevel D g := by
    refine ⟨M, inferInstance, hM, mem_of_pow_mem hx (fun i => ?_) (n := n) (fun w => ?_)⟩
    · rw [fixed _ (hy i)]
      exact (algebraMap D M (x i)).property
    · rw [hg]; exact (σ w).property
  apply Subtype.ext
  rw [← hg, hd g ⟨close, fixed, level⟩]
  rfl

open BoundedSeries
variable [IsUltrametricDist Z]

/-- Eliminate the substitution when every marked embedding is trivial. -/
theorem isTate_of_rigid [CompleteSpace D] [Infinite D]
    (hd : IsRigid Y D) (hx : IsPSpanning p x) (hy : ∀ i, (x i : Z) ∈ Y)
    (τ :ContractiveHom D (BoundedSeries D))
    (base : ∀ z, constantCoeff (τ z) = z) (strict : dist τ C < 1)
    (hp : ∀ z : D, (z : Z) ∈ Y → IsPolynomial (τ z))
    (A : AdditiveSubstitution.Integral p D) (ht : ∀ z, τ z ∈ A.tateSubring)
    (y : D) : IsTate (τ y) := by
  -- Lift τ to a splitting field and apply the substitution there.
  obtain ⟨L, _, hL, hs⟩ := split_level A
  let i := ContractiveHom.algebraMap D L
  have := hL.complete
  have := Infinite.of_injective i i.isometry.injective
  obtain ⟨κ, _, N, hN⟩ := AdditiveSubstitution.RootEnumeration.exists_of_splits (A.map i) hs
  let f := (map i).comp τ
  have hf (z) : f z = map i (τ z) := rfl
  let u := liftTateHom (N.substitution.twistedMap.comp f.toRingHom) (fun z => by
    change f z ∈ N.substitution.tateSubring
    rw [hN, hf, A.map_mem_tateSubring_iff]
    exact ht z)
  have hu (z) : ofTate (u z) = N.substitution.twistedMap (f z) := rfl
  have hu0 (z) : constantCoeff (ofTate (u z)) = i z ^ p ^ N.substitution.twist := by
    rw [hu, N.substitution.constantCoeff_twistedMap, hf, constantCoeff_map, base]
  suffices inv : ∀ j, N.translate j (u y) = u y by
    have d := N.isTate_weighted_trace (u y)
    simp_rw [inv, ← Finset.sum_mul] at d
    rw [N.sum_tateWeight, one_mul, hu, N.substitution.twistedMap_apply,
      reparam_compInverse_leftInverse N.substitution.isReversible, isTate_mapFrobenius_iff, hf,
        isTate_map_iff i.isometry] at d
    exact d
  intro j
  -- On the marked coordinates, τ is polynomial and translation fixes u.
  have fixed (z : D) (hz : (z : Z) ∈ Y) : N.translate j (u z) = u z := by
    obtain ⟨g, hg⟩ : IsPolynomial (f z) := (hp z hz).map i
    have eq := hu z
    rw [← hg, N.substitution.twistedMap_ofPolynomial, ofPolynomial_eq] at eq
    have hc := N.translate_cover j
    rw [N.translate_ofPolynomial] at hc
    rw [isometry_ofTate.injective eq, N.translate_ofPolynomial, Polynomial.comp_assoc,
      Tate.ofPolynomial_injective hc]
  -- Translation fixes constant terms because marked embeddings are trivial.
  let π := (constantCoeff.comp ofTate).comp (N.translate j)
  have hπ (z : L) : π (Tate.C z) = z := by simp [π, N.translate_C]
  have based (z) : π (u z) = constantCoeff (ofTate (u z)) := by
    obtain ⟨r, hr, hr'⟩ := exists_between strict
    rw [hu0]
    refine eq_iterateFrobenius_of_rigid hd hx hy hL N.substitution.twist (π.toRingHom.comp u) ?_ r
      ⟨dist_nonneg.trans_lt hr, hr'⟩ ?_ z
    · intro w hw
      change constantCoeff (ofTate (N.translate j (u w))) = _
      rw [fixed w hw, hu0]; rfl
    · intro w
      change ‖π (u w) - i w ^ p ^ N.substitution.twist‖ ≤ _
      rw [← hπ (i w ^ p ^ N.substitution.twist), ← map_sub]
      apply (π.norm_le _).trans
      rw [← norm_ofTate, map_sub, ofTate_C, hu, ← N.substitution.twistedMap_C, ← map_sub,
        N.substitution.norm_twistedMap, hf, ← map_C, ← map_sub]
      exact pow_le_pow_left₀ (norm_nonneg _) (((map i).norm_le _).trans
        ((τ.norm_sub_le C w).trans (mul_le_mul_of_nonneg_right hr.le (norm_nonneg _)))) _
  -- The translated and original maps agree by p-spanning.
  have e : (ofTate.comp (N.translate j)).toRingHom.comp u = ofTate.toRingHom.comp u :=
    hx.boundedSeries_ext' based (fun k => congrArg ofTate (fixed _ (hy k)))
  exact isometry_ofTate.injective (DFunLike.congr_fun e y)

end

open BoundedSeries

/-! ### At the boundary -/

/-- If the coordinate ring admits only the inclusion as a marked embedding, a
shift of the first coordinate at the maximal radius has nontrivial reduction. -/
theorem exists_shift_nontrivial_reduction {p n : ℕ} [Fact p.Prime]
    {Z : Type u} [NormedField Z] [IsUltrametricDist Z]
    [CharP Z p] [IsAlgClosed Z] [CompleteSpace Z]
    {s : DefectField p n Z} {m : ℕ} {X : Fin (m+1) → Z} {D : Subfield Z}
    (h : s.CompleteCoordinateBasis X D) (hd : IsRigid (s.coordinateRing X) D) :
    ∃ (c : D) (τ :ContractiveHom D (BoundedSeries D)), (c : Z) ∈ s.ground ∧ c ≠ 0 ∧
      (∀ a, constantCoeff (τ a) = a) ∧
      (∀ j, τ ⟨X j, h.mem j⟩ = C ⟨X j, h.mem j⟩ + C (if j = 0 then c else 0) * BoundedSeries.X) ∧
      ¬ HasTrivialReduction τ := by
  have := h.sphericallyComplete
  have := h.radii
  have := h.infinite
  have := s.perfect
  have : Infinite D := Infinite.of_surjective residue (fun x => by
    obtain ⟨y, -, rfl⟩ := exists_residue x
    exact ⟨y, rfl⟩)
  let i := Subfield.inclusion h.ground_le
  have radii (r) (hr : 0 < r) : ∃ c : D, (c : Z) ∈ s.ground ∧ ‖c‖ = r := by
    obtain ⟨x, hx⟩ := AllRadii.exists_norm_eq (R := s.ground) r hr
    exact ⟨i x, x.property, hx⟩
  obtain ⟨c, τ, hc, hc0, base, shift, boundary⟩ := ContractiveRadius.exists_maximal_shift h.pBasis
    (fun j => if j = 0 then 1 else 0) ⟨0, by simp⟩ _ radii
  simp only [mul_ite, mul_one, mul_zero] at shift
  refine ⟨c, τ, hc, hc0, base, shift, fun trivialReduction => ?_⟩
  have fixed (z : D) (hz : (z : Z) ∈ s.ground) : τ z = C z := by
    apply toPowerSeries_injective
    have e := powerSeries_apply_of_perfect p i (toPowerSeries.comp τ.toRingHom) ⟨_, hz⟩
    change toPowerSeries (τ z) = PowerSeries.C (constantCoeff (τ z)) at e
    rw [e, base, toPowerSeries_C]
  have coordinateRing : ∀ z : D, (z : Z) ∈ s.coordinateRing X → IsPolynomial (τ z) := by
    refine h.coordinateRing_ind (BoundedSeries.polynomialSubring.comap τ.toRingHom) ?_ ?_
    · intro z hz
      change IsPolynomial (τ z)
      rw [fixed z hz]; exact isPolynomial_C _
    · rintro ⟨_, _⟩ ⟨j, rfl⟩
      change IsPolynomial (τ _)
      rw [shift]
      exact (isPolynomial_C _).add ((isPolynomial_C _).mul isPolynomial_X)
  -- Factor the transported frame and apply the displacement criterion.
  obtain ⟨P⟩ := CartierFrame.nonempty h
  obtain ⟨b, hb⟩ := h.exists_orthonormalPBasis
  have scales (r) (hr : 0 < r) : ∃ z, ‖z‖ = r ∧ τ z = C z :=
    let ⟨z, hz, hn⟩ := radii r hr
    ⟨z, hn, fixed z hz⟩
  obtain ⟨A, f, eq, poly, bd, delta⟩ :=
    exists_frame_factorization hb τ trivialReduction base scales h.pBasis.spanning
      (fun j => ⟨_, by split <;> simp [fixed c hc], shift j⟩)
      (fun i => coordinateRing _ (P.originalData_mem i)) (P.woundReduction h)
  obtain ⟨strict, B, htate, -⟩ :=
    (P.dist_lt_one_and_exists_tate_substitution h τ base trivialReduction
      (fun j => (coordinateRing _ (s.mem_coordinateRing X j)).isTate)
      A f eq (fun i j => A.polynomialSubring_le_tateSubring (poly i j)) bd).2 delta
  -- Remove the substitution, contradicting maximality.
  exact boundary strict
    (isTate_of_rigid hd h.pBasis.spanning (s.mem_coordinateRing X) τ base strict coordinateRing B htate)

end OAI.AlgebraicGeometry.Resolution.Arcs
end
-- <<< OAI.AlgebraicGeometry.Resolution.Arcs.NontrivialShift


-- >>> OAI.AlgebraicGeometry.Resolution.Arcs.BasisDescent
section
/-!
# Descent on the size of an admissible p-basis

`DefectField.exists_admissibleBasis_tail` removes one coordinate from a rigid
admissible basis. Iterating it proves `DefectField.isEmpty`, which rules out
residue p-rank defect in the absence of a potent arc.

## Separation of centers by marked embeddings
-/

open OAI.RingTheory.Frobenius OAI.RingTheory OAI.Analysis.Nonarchimedean Reduction
open scoped OAI.Analysis.Nonarchimedean.Unramified

namespace OAI.AlgebraicGeometry.Resolution.Arcs

universe u

section Separation

variable {Z : Type*} [NormedField Z] [IsUltrametricDist Z] [IsAlgClosed Z]
variable {p : ℕ} [Fact p.Prime] [CharP Z p]
variable {D E : Subfield Z} [CompleteSpace D]
variable {ι : Type*} [Finite ι] {R S : Set Z}

/-- Rigidity descends along a power of Frobenius if the new marks contain
the corresponding powers of all the original marks. -/
private theorem isRigid_of_frobenius (he : E ≤ D) (m : ℕ) (h : MarkedEmbedding.IsRigid R D)
    (hp : ∀ x ∈ D, x ^ p ^ m ∈ E)
    {y : ι → D} (hy : IsPBasis p y) (hyR : ∀ i, (y i : Z) ∈ R)
    (hs : ∀ x ∈ R, x ^ p ^ m ∈ S) : MarkedEmbedding.IsRigid S E := by
  intro σ hσ
  let i := (iterateFrobenius Z p m).comp D.subtype
  let j := i.codRestrict E (fun x => hp _ x.property)
  let e := iterateFrobeniusEquiv Z p m
  let τ := e.symm.toRingHom.comp (σ.comp j)
  have eq (x) : τ x ^ p ^ m = σ (j x) := e.apply_symm_apply _
  have fixed (x : D) (hx : (x : Z) ∈ R) : τ x = x :=
    e.injective ((eq x).trans (hσ.fixed _ (hs _ hx)))
  have level : Unramified.InLevel D τ := by
    obtain ⟨M, inst, hM, hσM⟩ := hσ.level.mono he
    have hmem : pSpan (p ^ m) y ≤ M.toSubring.comap τ :=
      pSpan_le.mpr ⟨fun x => by
        change τ _ ∈ M
        rw [map_pow, eq]
        exact hσM _, fun k => by
        change τ _ ∈ M
        rw [fixed _ (hyR k)]
        exact inst.out (y k).property⟩
    exact ⟨M, inst, hM, fun x => hmem (mem_pSpan.mpr ((hy.pow m).spanning x))⟩
  have q : MarkedEmbedding.IsClose τ := by
    obtain ⟨c, ⟨hc, hc'⟩, hb⟩ := hσ.close
    have hp := Nat.pos_of_ne_zero (NeZero.ne (p ^ m))
    have ht : 0 < c ^ ((p ^ m : ℕ) : ℝ)⁻¹ := Real.rpow_pos_of_pos hc _
    refine ⟨_, ⟨ht, Real.rpow_lt_one hc.le hc' (by positivity)⟩, fun x =>
      le_of_pow_le_pow_left₀ hp.ne' (mul_nonneg ht.le (norm_nonneg _)) ?_⟩
    rw [← norm_pow, sub_pow_char_pow, eq, mul_pow,
      Real.rpow_inv_natCast_pow hc.le hp.ne', ← norm_pow]
    exact hb (j x)
  have heq := h τ ⟨q, fixed, level⟩
  refine RingHom.ext fun x => e.injective ?_
  have h' := eq (Subfield.inclusion he x)
  rw [heq, show j _ = x ^ p ^ m from Subtype.ext rfl, map_pow] at h'
  exact h'.symm

/-- Every nontrivial marked embedding displaces the center `a` by at least one.
Otherwise it would lift to an embedding fixing the marked element `z + a`. -/
private theorem one_le_norm_displacement (he : E ≤ D) (hR : R ⊆ E)
    {b : ι → E} (hb : IsOrthonormalPBasis p b) (z : D)
    (hz : IsOrthonormalPBasis p (Option.elim' z (Subfield.inclusion he ∘ b)))
    (a : E) (h : MarkedEmbedding.IsRigid (Subring.closure (insert ((z : Z) + (a : Z)) R)) D)
    (σ : E →+* Z) (hσ : MarkedEmbedding R σ) (hne : σ ≠ E.subtype) : 1 ≤ ‖σ a - (a : Z)‖ := by
  by_contra! hlt
  obtain ⟨M, hm, hM, hσM⟩ := hσ.level.mono he
  let i := Subfield.inclusion he
  let j := Subfield.inclusion hm.out
  let σ' := σ.codRestrict M hσM
  let y := Option.elim' (j z - (σ' a - j (i a))) (σ' ∘ b)
  obtain ⟨c, hc, hc'⟩ := hσ.close
  let u := max c ‖σ a - (a : Z)‖
  have hu : 0 < u := lt_max_of_lt_left hc.1
  have hu' : u < 1 := max_lt hc.2 hlt
  have := hM.complete
  obtain ⟨g, hg, eg⟩ := hz.pBasis.exists_perturbation hz.bound hu.le (by simpa using hu')
    (f := j) (fun _ => le_rfl) (Y := y) (by
      rintro (_ | k)
      · rw [hz.unit, mul_one, norm_sub_rev]
        change ‖j z - (j z - _)‖ ≤ _
        rw [sub_sub_cancel]
        exact le_max_right c ‖σ a - (a : Z)‖
      · exact (hc' (b k)).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)))
  rw [one_mul] at hg
  let τ := M.subtype.comp g
  have q : MarkedEmbedding.IsClose τ := ⟨u, ⟨hu, hu'⟩, hg⟩
  have eq (x : E) : τ (i x) = σ x :=
    DFunLike.congr_fun ((q.restrict he).ext hσ.close hb.pBasis hb.bound
      (fun k => congrArg Subtype.val (eg (some k)))) x
  have fixz : τ (z + i a) = (z : Z) + a := by
    rw [map_add, eq,
      show τ z = (z : Z) - (σ a - a) from congrArg Subtype.val (eg none)]
    rw [sub_sub_eq_add_sub, sub_add_cancel]
  have incl : Subring.closure (insert ((z : Z) + (a : Z)) R) ≤
      (τ.eqLocus D.subtype).map D.subtype := by
    refine Subring.closure_le.mpr ?_
    rintro _ (rfl | hx)
    · exact ⟨z + i a, fixz, rfl⟩
    · exact ⟨i ⟨_, hR hx⟩, (eq _).trans (hσ.fixed _ hx), rfl⟩
  have et : τ = D.subtype := by
    refine h τ ⟨q, ?_, M, hm, hM, fun x => (g x).property⟩
    intro x hx
    obtain ⟨y, hy, e⟩ := incl hx
    rw [← (Subtype.ext e : y = x)]
    exact hy
  rw [et] at eq
  exact hne (RingHom.ext (fun x => (eq x).symm))

end Separation

namespace DefectField

/-!
## Eliminating one coordinate

Given an admissible basis `(x, Y)` with trivial marked embeddings, form the
Frobenius tower in `x`. Oscillation of a translation with nontrivial reduction
provides an element at some stage whose residue is missing at the next one.
It is a scaled power of `x` minus a center in the intersection field.

Adjoining this element to an orthonormal p-basis of the intersection gives a
basis at that stage. Full residue rank therefore descends to the intersection.
Separation of the center allows descent to a field over which `Y` is admissible
and the marked embeddings are again trivial.
-/

section Tower

variable {p n d : ℕ} [Fact p.Prime] {Z : Type u} [NormedField Z]
    [IsUltrametricDist Z] [CharP Z p]
    {s : DefectField p n Z} {X : Fin (d+1) → Z} {A : ℕ → Subfield Z}
    (h : s.AdmissibleBasis X (A 0)) (l : FrobeniusTower p (Fin.tail X) A)

include h l

private theorem diagonalStable_stage (j) : s.saturation.DiagonalStable (A j) := by
  induction j with
  | zero => exact h.diagonalStable
  | succ j ih =>
    let F := (A j).map (frobenius Z p)
    have : Fact (F ≤ A (j+1)) := by
      constructor; rintro _ ⟨x, hx, rfl⟩; exact (l.step j).pow_mem hx
    have := (l.step (j+1)).finiteDimensional_of_pow_mem (E := F) fun x hx => ⟨x, (l.step j).le hx, rfl⟩
    exact (ih.pow_image F p fun _ => Iff.rfl).of_finite_extension _

private theorem coordinateBasis_iInf : s.CoordinateBasis (Fin.tail X) (⨅ j, A j) where
  powered := by
    obtain ⟨e, b, hb⟩ := h.powered
    exact ⟨⟨e ∘ Fin.succ, e.injective.comp (Fin.succ_injective _)⟩, Fin.tail b, fun i => hb i.succ⟩
  mem := l.mem
  pBasis := l.pBasis_iInf
  le := (iInf_le A 0).trans h.le
  ground_le := le_iInf fun j x hx => by
    have := s.perfect
    obtain ⟨y, hy⟩ := (iterateFrobeniusEquiv s.ground p j).surjective ⟨x, hx⟩
    rw [← show (y : Z) ^ p ^ j = x from congrArg Subtype.val hy]
    exact l.pow_mem (h.ground_le y.property) j

private theorem infinite_residueRing (j : ℕ) : Infinite (ResidueRing (A j)) := by
  have : Fact (A j ≤ A 0) := ⟨l.antitone (Nat.zero_le _)⟩
  have := l.finiteDimensional j
  exact (FiniteSubfieldExtension.mk _ _).reduction_infinite h.infinite

variable [CompleteSpace Z]

private theorem basis_at_stage {j : ℕ} (hx : X 0 ^ p ^ j ∉ A (j+1)) :
    s.CompleteCoordinateBasis (Option.elim' (X 0 ^ p ^ j) (Fin.tail X)) (A j) where
  powered := by
    obtain ⟨e, b, hb⟩ := h.powered
    let f := finSuccEquiv d
    refine ⟨⟨e ∘ f.symm, e.injective.comp f.symm.injective⟩,
      Option.elim' (b 0 + j) (Fin.tail b), ?_⟩
    rintro (_ | i)
    · change X 0 ^ p ^ j = s.coordinates (e 0) ^ p ^ (b 0 + j)
      rw [hb, pow_add, pow_mul]
    · exact hb i.succ
  mem := by
    rintro (_ | i)
    exacts [l.pow_mem (h.mem 0) j, (l.step j).mem i]
  pBasis := by
    convert (l.step j).pBasis ⟨_, l.pow_mem (h.mem 0) j⟩ hx using 1
    funext i; cases i <;> rfl
  ground_le := (coordinateBasis_iInf h l).ground_le.trans (iInf_le A j)
  le := (l.antitone (Nat.zero_le _)).trans h.le
  full := by
    have : Fact (A j ≤ A 0) := ⟨l.antitone (Nat.zero_le _)⟩
    have := l.finiteDimensional j
    exact h.full.of_finite_extension
  sphericallyComplete := (diagonalStable_stage h l j).sphericallyComplete
  infinite := infinite_residueRing h l j

variable [IsAlgClosed Z]

open BoundedSeries in
private theorem exists_center (hd : MarkedEmbedding.IsRigid (s.coordinateRing X) (A 0)) :
    ∃ m : ℕ,
      (∀ j ≥ m, ∃ z, ResidueWitness (A j) (A (j + 1)) z ∧ ResidueWitness (A (j + 1)) (A (j + 2)) (z ^ p)) ∧
      ∃ c ∈ s.ground, c ≠ 0 ∧ ∃ a ∈ ⨅ j, A j, ResidueWitness (A m) (A (m + 1)) (X 0 ^ p ^ m / c - a) := by
  obtain ⟨c, τ, -, hc, hb, he, hg⟩ := exists_shift_nontrivial_reduction h.toCompleteCoordinateBasis hd
  obtain ⟨o, lower, eq⟩ := exists_oscillation (p := p) τ
  refine o.exists_residueWitness l ?_ ?_ (diagonalStable_stage h l) (coordinateBasis_iInf h l).ground_le
    (h.mem 0) (norm_pos_iff.mpr hc)
    (by simpa using eq _ _ _ (he 0))
  · rintro (_|k) i
    · exact o.base _
    · simpa [Fin.tail] using eq _ _ _ (he i.succ) k
  · by_contra! fail
    refine hg fun x hx => PowerSeries.ext fun i => ?_
    rw [coeff_reduceCoeff, PowerSeries.coeff_C]
    split
    next hi => subst i; rw [coeff_zero_eq, hb]
    next hi =>
      obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt i (Fact.out : p.Prime).one_lt
      have hs := (lower m x _ (Nat.pos_of_ne_zero hi) hm).trans_lt (fail m _ x.property hx)
      exact (residue_eq_zero hs.le).mpr hs
    exact (τ.norm_le x).trans hx

omit [CompleteSpace Z] in
private theorem powered (hd : MarkedEmbedding.IsRigid (s.coordinateRing X) (A 0)) (m : ℕ)
    {c : Z} (hc : c ∈ s.ground) (hne : c ≠ 0) :
    MarkedEmbedding.IsRigid (Subring.closure (insert (X 0 ^ p ^ m / c) (s.coordinateRing (Fin.tail X) :
        Set Z))) (A m) := by
  have := h.sphericallyComplete
  refine isRigid_of_frobenius (l.antitone (Nat.zero_le _)) m hd (fun x hx => l.pow_mem hx m)
    h.pBasis (s.mem_coordinateRing X) ?_
  let S := Subring.closure (insert (X 0 ^ p ^ m / c) (s.coordinateRing (Fin.tail X) : Set Z))
  have hS : s.coordinateRing (Fin.tail X) ≤ S := fun _ hx => Subring.subset_closure (Or.inr hx)
  have hk := (s.ground_le_coordinateRing _).trans hS
  suffices s.coordinateRing X ≤ S.comap (iterateFrobenius Z p m) from fun _ hx => this hx
  refine Subring.closure_le.mpr (Set.union_subset (fun _ hx => S.pow_mem (hk hx) _)
    (Set.range_subset_iff.mpr ?_))
  intro i
  change X i ^ p ^ m ∈ S
  cases i using Fin.cases with
  | zero =>
    rw [← div_mul_cancel₀ (X 0 ^ p ^ m) hne]
    exact S.mul_mem (Subring.subset_closure (Or.inl rfl)) (hk hc)
  | succ i => exact S.pow_mem (hS (s.mem_coordinateRing _ i)) _

private theorem step
    (hd : MarkedEmbedding.IsRigid (s.coordinateRing X) (A 0)) :
    ∃ B, s.AdmissibleBasis (Fin.tail X) B ∧ MarkedEmbedding.IsRigid (s.coordinateRing (Fin.tail X)) B := by
  let B := ⨅ j, A j
  have hB := coordinateBasis_iInf h l
  have haB := Saturation.DiagonalStable.iInf (diagonalStable_stage h l)
  have := haB.sphericallyComplete
  have := Saturation.DiagonalStable.infinite_residue_iInf (diagonalStable_stage h l) l.antitone (infinite_residueRing h l)
  have := hB.radii
  obtain ⟨m, ht, c, hc, hne, a, ha, hz⟩ := exists_center h l hd
  let u := X 0 ^ p ^ m / c
  have hu : u ∈ s.allCoordinateRing := by
    rw [show u = _ from div_eq_mul_inv ..]
    exact s.allCoordinateRing.mul_mem (s.allCoordinateRing.pow_mem (h.powered.mem_allCoordinateRing _) _)
      (s.ground_le_coordinateRing _ (s.ground.inv_mem hc))
  let z : A m := ⟨u - a, hz.mem⟩
  have ez : (z : Z) + a = X 0 ^ p ^ m / c := sub_add_cancel ..
  have hcB := hB.ground_le hc
  have hm := basis_at_stage h l (j := m) (fun hx => hz.notMem
    ((A _).sub_mem ((A _).div_mem hx (iInf_le A _ hcB)) (iInf_le A _ ha)))
  have := hm.sphericallyComplete
  have : Fact (B ≤ A m) := ⟨iInf_le A m⟩
  obtain ⟨b, hb⟩ := exists_isOrthonormalPBasis_spherical
    (show pRank p B = d by simpa using hB.pBasis.pRank_eq)
  let y := Option.elim' z (Subfield.inclusion (iInf_le A m) ∘ b)
  have hy : IsOrthonormalPBasis p y :=
    l.orthonormalPBasis (a := z) (g := Subfield.inclusion (iInf_le A m) ∘ b)
      hz ht hb.unit (fun j i => iInf_le A j (b i).property) fun r hr =>
      (Saturation.DiagonalStable.iInf_pMonomialBound (diagonalStable_stage h l) l.antitone hb hr).mono fun j hj =>
        (monomialNormBound_iff (g := Subfield.inclusion (iInf_le A j) ∘ b) hb.unit r).mpr hj
  have hfull : s.FullResidueRank B := by
    refine hm.fullResidueRank_of_extension B (iInf_le A m) hB.ground_le b hb.pBasis y hy
      (fun i => ⟨some i, rfl⟩) ?_ ?_
    · rintro (_|i)
      · exact (s.completedField B).sub_mem (hB.allCoordinateRing_le hu) (s.le_completedField B ha)
      · exact s.le_completedField B (b i).property
    let C := Subfield.closure (B ∪ Set.range ((A m).subtype ∘ y))
    have hC : B ≤ C := fun _ hx => Subfield.subset_closure (Or.inl hx)
    rintro (_|i)
    · change X 0 ^ p ^ m ∈ C
      rw [← div_mul_cancel₀ (X 0 ^ p ^ m) hne, ← ez]
      exact C.mul_mem (C.add_mem (Subfield.subset_closure (Or.inr ⟨none, rfl⟩)) (hC ha)) (hC hcB)
    · exact hC (hB.mem i)
  have cand : s.AdmissibleBasis (Fin.tail X) B :=
    ⟨⟨hB, hfull, inferInstance, inferInstance⟩, haB⟩
  refine MarkedEmbedding.exists_rigid_basis cand ⟨a, ha⟩ u hu hz.norm_le_one
    (one_le_norm_displacement (iInf_le A m) hB.coordinateRing_le hb z hy _ ?_)
  rw [ez]
  exact powered h l hd m hc hne

end Tower

/-- A rigid admissible basis over an intermediate field gives a rigid admissible
basis on the remaining coordinates over a possibly different intermediate field. -/
theorem exists_admissibleBasis_tail
    {p n : ℕ} [Fact p.Prime] {Z : Type u} [NormedField Z] [CharP Z p]
    [IsUltrametricDist Z] [CompleteSpace Z] [IsAlgClosed Z]
    (s : DefectField p n Z) (d : ℕ) (X : Fin (d + 1) → Z)
    (h : ∃ D, s.AdmissibleBasis X D ∧ MarkedEmbedding.IsRigid (s.coordinateRing X) D) :
    ∃ B, s.AdmissibleBasis (Fin.tail X) B ∧ MarkedEmbedding.IsRigid (s.coordinateRing (Fin.tail X)) B := by
  obtain ⟨D, h, hd⟩ := h
  have stage : CodimensionOneBasis p (Fin.tail X) D := {
    mem := fun i => h.mem i.succ
    independent := h.pBasis.independent.subfamily Fin.succ (Fin.succ_injective _)
    rank := by simp [h.pBasis.pRank_eq]
  }
  obtain ⟨A, l, rfl⟩ := stage.exists_tower
  exact step h l hd

/-!
## Descent on the number of coordinates

The full coordinate family gives an admissible basis of the metric ultrapower.
Its close embeddings fixing the coordinate ring are trivial. Removing the first
coordinate preserves both properties over a smaller base. An empty basis would
force full residue p-rank over the original ground field, contradicting the defect.
-/

variable {Z : Type u} [NormedField Z] [IsUltrametricDist Z]
    {p n : ℕ} [Fact p.Prime] [CharP Z p] [CompleteSpace Z]
    (s : DefectField p n Z)

private theorem admissibleBasis_ultrapower : s.AdmissibleBasis s.coordinates s.ultrapower := by
  have pBasis := s.isMetricUltrapower.pBasis s.pBasis
  have full : pRank p (ResidueRing s.ultrapower) = n := by
    rw [pRank_residue_eq, pBasis.pRank_eq, Nat.card_fin]
  exact {
    powered := s.poweredCoordinates_self
    mem i := s.rational_le (s.coordinates_mem i)
    pBasis := pBasis
    ground_le := s.ground_le.trans s.rational_le
    le := le_rfl
    full := by
      rw [fullResidueRank_iff, (s.completedField_le_ultrapower _ le_rfl).antisymm (s.le_completedField _),
          ← pRank_residueSubfield, full]
    sphericallyComplete := inferInstance
    infinite := by
      -- A finite extension of residue fields preserves p-rank.
      refine ⟨fun hf ↦ s.defect (exists_isPIndependent ?_)⟩
      have : Finite (residueSubfield s.ultrapower) :=
        Finite.of_injective (residueSubfieldEquiv s.ultrapower).symm
          (residueSubfieldEquiv s.ultrapower).symm.injective
      have : Fact (residueSubfield s.rational ≤ residueSubfield s.ultrapower) := ⟨residueSubfield_mono s.rational_le⟩
      rw [pRank_residueSubfield, ← (FiniteSubfieldExtension.mk (residueSubfield s.rational)
          (residueSubfield s.ultrapower)).pRank, ← pRank_residueSubfield, full]
    diagonalStable := s.diagonalStable
  }

private theorem rigid_ultrapower : MarkedEmbedding.IsRigid (s.coordinateRing s.coordinates) s.ultrapower := by
  intro σ h
  -- A marked embedding fixes the rational field by continuity.
  let F := s.ultrapower.subtype.eqLocusField σ
  have hE : s.rational ≤ F.map s.ultrapower.subtype := by
    have hc : IsClosed (s.ultrapower : Set Z) := (completeSpace_coe_iff_isComplete.mp
      (inferInstanceAs (CompleteSpace s.ultrapower))).isClosed
    have hp (x : Z) (hx : x ∈ s.allCoordinateRing) : x ∈ F.map s.ultrapower.subtype :=
      ⟨⟨x, s.rational_le (s.allCoordinateRing_le hx)⟩, (h.fixed ⟨_,
          s.rational_le (s.allCoordinateRing_le hx)⟩ hx).symm, rfl⟩
    rw [← s.completedField_ground]
    exact s.completedField_le _ (fun x hx ↦ hp x (s.ground_le_coordinateRing _ hx))
      (fun i ↦ hp _ (s.coordinates_mem_allCoordinateRing i))
      (hc.isClosedEmbedding_subtypeVal.isClosedMap (F : Set s.ultrapower)
        (isClosed_eq continuous_subtype_val h.close.isometry.continuous))
  -- Uniqueness on a nearly orthogonal p-basis extends the equality to the ultrapower.
  obtain ⟨c, hc, hd⟩ := h.close
  obtain ⟨a, ha, hac⟩ := exists_between ((one_lt_div hc.1).mpr hc.2)
  obtain ⟨x, hx, hb⟩ := exists_isPBasis_pMonomialBound s.pBasis.pRank_eq ha
  symm
  refine (s.isMetricUltrapower.pBasis hx).perturb_unique (s.isMetricUltrapower.hasNormApproximation.monomialBound hb)
    ((lt_div_iff₀ hc.1).mp hac) (fun _ ↦ le_rfl) hd fun i ↦ ?_
  obtain ⟨y, hy, he⟩ := hE (x i).property
  exact (show y = (Subfield.inclusion s.rational_le ∘ x) i from Subtype.ext he) ▸ hy

/-- No residue rank defect without a potent arc survives in a complete,
algebraically closed ambient field. -/
theorem isEmpty [IsAlgClosed Z] : IsEmpty (DefectField p n Z) := by
  constructor
  intro s
  suffices ∀ m (X : Fin m → Z), (∃ D, s.AdmissibleBasis X D ∧ MarkedEmbedding.IsRigid
      (s.coordinateRing X) D) → False
    from this n s.coordinates ⟨_, s.admissibleBasis_ultrapower, s.rigid_ultrapower⟩
  intro m
  induction m with
  | zero =>
    rintro X ⟨D, h, _⟩
    exact not_completeCoordinateBasis_empty h.toCompleteCoordinateBasis
  | succ m ih =>
    intro X h
    exact ih _ (exists_admissibleBasis_tail s m X h)

end DefectField
end OAI.AlgebraicGeometry.Resolution.Arcs
end
-- <<< OAI.AlgebraicGeometry.Resolution.Arcs.BasisDescent


-- >>> OAI.AlgebraicGeometry.Resolution.Arcs.RationalPotency
section
/-!
# Potent arcs on rational fields

If there were no potent arc, an isometric embedding in a metric ultrapower
would supply a `DefectField`. Its residue p-basis can be lifted to the ring
generated by the original coordinates. The induction starts with the original p-basis.
At each stage the remaining powered coordinates form an admissible basis of a
subfield with trivial marked embeddings. Adjoining all original coordinates
and taking the closure gives a field of full residue p-rank.

* `CartierFrame` encodes a finite family in Plücker coordinates.
  `StrictDisplacement` and `FrameRatioCriterion` constrain changes of frame
  when no potent arc exists.
* `AlgebraicFrames` replaces a frame by an algebraic one.
  This lets `RankDescent` transfer full residue rank to a smaller base.
* `NontrivialShift` supplies a motion detected in the residue
  field. `BasisDescent` uses its oscillation along a
  Frobenius tower to eliminate one coordinate. `RigidBasis`
  restores triviality of the marked embeddings.

At rank zero, full residue rank descends to the original rational field,
contradicting its residue rank defect.
-/

open OAI.RingTheory.Frobenius OAI.RingTheory OAI.Analysis.Nonarchimedean Reduction

namespace OAI.AlgebraicGeometry.Resolution.Arcs

universe u

private theorem exists_potent_arc_of_isometry {F E : Type*} [NormedField F] [NormedField E]
    (e :IsometricRingEquiv F E)
    (h : ∃ f : E →+* PowerSeries E, IsPotentArc 1 f) :
    ∃ g : F →+* PowerSeries F, IsPotentArc 1 g := by
  obtain ⟨f, hf⟩ := h
  let g := (PowerSeries.map e.symm.hom.toRingHom).comp (f.comp e.hom.toRingHom)
  have coeff x n : PowerSeries.coeff n (g x) =
      e.symm (PowerSeries.coeff n (f (e x))) :=
    PowerSeries.coeff_map e.symm.hom.toRingHom _ _
  refine ⟨g, hf.radius_pos, fun x => ?_, fun x n => ?_, fun x => ?_, fun c hc => ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff,
      PowerSeries.coeff_zero_eq_constantCoeff, hf.constantCoeff_eq]
    exact e.symm_apply_apply x
  · rw [coeff, e.symm.norm_map, ← e.norm_map x]
    exact hf.weight_le _ _
  · simp only [coeff, e.symm.norm_map]
    exact hf.weight_tendsto _
  · obtain ⟨x, n, hn, h⟩ := hf.exists_displacement_gt c hc
    refine ⟨e.symm x, n, hn, ?_⟩
    rwa [coeff, e.symm.norm_map, e.symm.norm_map, e.apply_symm_apply]

/-- Let a complete ultrametric field of positive characteristic have a finite
absolute p-basis, and suppose it is topologically generated by these elements
over a perfect field containing all scales. If the residue field has strictly
smaller p-rank, there is a potent arc on this field itself. -/
theorem exists_potent_arc_of_residue_rank_lt {p n : ℕ} [Fact p.Prime]
    {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharP F p]
    (k : Subfield F) (x : Fin n → F) (hk : PerfectRing k p) (hrad : AllRadii k)
    (hx : IsPBasis p x) (hd : Dense (IntermediateField.adjoin k (Set.range x) : Set F))
    (hdefect : ¬ ∃ a : Fin n → ResidueRing F, IsPIndependent p a) :
    ∃ f : F →+* PowerSeries F, IsPotentArc 1 f := by
  have hn : ∃ z : F, 1 < ‖z‖ := by
    obtain ⟨z, hz⟩ := hrad.exists_norm_eq 2 (by positivity)
    exact ⟨z, one_lt_two.trans_eq hz.symm⟩
  let : NontriviallyNormedField F := ⟨hn⟩
  obtain ⟨Z, _, _, _, _, E, Ω, hE, sat, ⟨e⟩, ultra, diagonalStable⟩ := Saturation.exists_metricUltrapower F
  let f := E.subtype.comp e.hom.toRingHom
  have := charP_of_injective_ringHom f.injective p
  have hf (a) : ‖f a‖ = ‖a‖ := e.norm_map a
  let K := k.map f
  let r := f ∘ x

  have hdense : (Subfield.closure (K ∪ Set.range r)).topologicalClosure = E := by
    have hcl : closure (Subfield.closure (k ∪ Set.range x) : Set F) = Set.univ := by
      rw [← show Set.range (algebraMap k F) = (k : Set F) from Subtype.range_val,
        ← IntermediateField.adjoin_toSubfield]
      exact hd.closure_eq
    have hc := (AddMonoidHomClass.isometry_of_norm f hf).isClosedEmbedding
    apply SetLike.coe_injective
    change closure (Subfield.closure ((k.map f : Set Z) ∪ Set.range (f ∘ x)) : Set Z) = _
    rw [Subfield.coe_map, Set.range_comp, ← Set.image_union, ← RingHom.map_field_closure,
      Subfield.coe_map, hc.closure_image_eq, hcl, Set.image_univ]
    exact (e.surjective.range_comp E.subtype).trans Subtype.range_val

  have hradii : AllRadii K := by
    refine ⟨fun a ha => ?_⟩
    obtain ⟨z, hz⟩ := hrad.exists_norm_eq a ha
    exact ⟨⟨f z, z, z.property, rfl⟩, (hf _).trans hz⟩
  have hperfect : PerfectRing K p := by
    apply PerfectRing.ofSurjective
    rintro ⟨_, z, hz, rfl⟩
    obtain ⟨a, ha⟩ := surjective_frobenius k p ⟨z, hz⟩
    have hpow : (a : F) ^ p = z := congrArg Subtype.val ha
    exact ⟨⟨f a, a, a.property, rfl⟩,
      Subtype.ext ((map_pow f (a : F) p).symm.trans (congrArg f hpow))⟩
  have hpb := hx.map e ⟨e.injective, e.surjective⟩
  have hmarkers : ∃ (m : ℕ) (μ : Fin m → UnitBall E),
      (∀ i, ((μ i : E) : Z) ∈ Subring.closure (K ∪ Set.range r)) ∧
      IsPBasis p (fun i => ResidueRing.mk (μ i)) := by
    exact exists_residue_pBasis_in_closure hdense hradii hpb.spanning.pRank_ne_top
  obtain ⟨m, μ, hμ, hμpb⟩ := hmarkers

  apply exists_potent_arc_of_isometry e
  by_contra no_potent_arc
  exact (DefectField.isEmpty (p := p) (n := n) (Z := Z)).false {
    ground := K
    rational := E
    ultrapower := Ω
    coordinates := r
    saturation := sat
    residueRank := m
    markers := μ
    ground_le := by rintro _ ⟨z, _, rfl⟩; exact (e z).property
    coordinates_mem := fun i => (e (x i)).property
    perfect := hperfect
    radii := hradii
    dense_eq := hdense
    pBasis := hpb
    defect := by
      rintro ⟨a, ha⟩
      let g : ResidueRing E ≃+* ResidueRing F := Reduction.mapEquiv 1 e.symm
      exact hdefect ⟨_, ha.map g g.bijective⟩
    no_potent_arc := no_potent_arc
    rational_le := hE
    diagonalStable := diagonalStable
    isMetricUltrapower := ultra
    markers_mem := hμ
    markers_pBasis := hμpb
  }

end OAI.AlgebraicGeometry.Resolution.Arcs
end
-- <<< OAI.AlgebraicGeometry.Resolution.Arcs.RationalPotency


-- >>> OAI.AlgebraicGeometry.Resolution.Approximation.RankOne
section
/-!
# Rank-one potency via a Gauss cylinder

Let a valued function field of p-rank `n` have positive transcendence defect
and a p-basis of bounded distortion. Its value group is dense. Pass to a complete
Gauss cylinder with perfect scales of every norm and one variable of norm one.

* Approximation of polynomial norms preserves p-independence. Orthogonality
  shows that the extra variable raises the p-rank to at least `n + 1`.
* A separating transcendence basis and a primitive element perturbed by a small
  multiple of the variable generate topologically. Newton approximation recovers
  the primitive element. These `n + 1` generators form a p-basis.
* After clearing denominators, reductions are generated by the variable and
  scale-normalized field elements. Transcendence defect therefore bounds the
  p-rank of the residue field strictly below `n + 1`.

Rational potency now gives an arc on the cylinder. It fixes the perfect scales
and moves the variable by less than one. A uniform displacement bound strictly
below one on the original field would extend to the cylinder, so the restricted
arc is potent.
-/

open OAI.RingTheory OAI.RingTheory.Frobenius OAI.RingTheory.Dimension
open OAI.RingTheory.LogValuation OAI.Analysis.Nonarchimedean

namespace OAI.AlgebraicGeometry.Resolution.Approximation

universe u

/-! ## Density of the norm image -/

section

variable {p : ℕ} [Fact p.Prime]
    {K : Type*} [NormedField K] [IsUltrametricDist K] [CharP K p]
    {n : ℕ} {x : Fin n → K}
    (hx : IsPBasis p x) (hb : ∃ c, PMonomialBound p x c)

include hx hb

open UniformSpace in
private theorem near_orthogonal {r : ℝ} (hr : 1 < r) :
    ∃ y : Fin n → K, (∀ i, y i ≠ 0) ∧ PMonomialBound p y r := by
  -- Apply near orthogonality in the completion (without losing rank).
  let f := algebraMap K (Completion K)
  have : IsUltrametricDist (Completion K) := .of_normedAlgebra K
  have : CharP (Completion K) p := charP_of_injective_ringHom f.injective _
  have hd : DenseRange f := Completion.denseRange_coe
  have hf (z : K) : ‖f z‖ = ‖z‖ := norm_algebraMap' _ _
  obtain ⟨_, hb⟩ := hb
  have hn : pRank p (Completion K) = n := by
    simpa using (hx.map_of_pMonomialBound f hd (hb.map f hf hd)).pRank_eq
  obtain ⟨y, hy, hb, hm⟩ := exists_isPBasis_pMonomialBound_mem hn hr hd
  choose z hz using hm
  cases show y = fun i => f (z i) from (funext hz).symm
  exact ⟨z, fun i => (map_ne_zero f).mp (hy.ne_zero i), hb.of_map f hf⟩

variable {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
    [Algebra k K] [(logNorm K).Trivial k]
    (hd : enatTrdeg k (logNorm K).AssociatedGraded < n)

include hd

private theorem exists_norm_near_one {r : ℝ} (hr : 1 < r) : ∃ z : K, 1 < ‖z‖ ∧ ‖z‖ ≤ r := by
  obtain ⟨y, hy, hb⟩ := near_orthogonal hx hb hr
  have hn : ¬ PMonomialBound p y 1 := by
    intro hb₁
    apply hd.not_ge
    simpa using
      card_le_enatTrdeg ((orthogonalPMonomials_logNorm_iff.mpr hb₁).algebraicIndependent k hy)
  -- Select a sum with norm strictly smaller than that of one of its terms.
  simp only [PMonomialBound, one_mul, not_forall, not_le] at hn
  obtain ⟨c, i, hlt⟩ := hn
  have hle := hb c i
  have hpos : 0 < ‖pSum p y c‖ :=
    pos_of_mul_pos_right
      (((norm_nonneg _).trans_lt hlt).trans_le hle) (zero_le_one.trans hr.le)
  refine ⟨(c i ^ p * pMonomial y i) / pSum p y c, ?_⟩
  rw [norm_div]
  exact ⟨(one_lt_div hpos).mpr hlt, (div_le_iff₀ hpos).mpr hle⟩

/-- If the graded transcendence degree is less than the size of a p-basis
with bounded distortion, then the norm has dense image in the nonnegative reals. -/
theorem exists_norm_between_of_graded_trdeg_lt (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    ∃ z : K, a < ‖z‖ ∧ ‖z‖ < b := by
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  have hc := ha.trans_lt hac
  obtain ⟨z, hz, hle⟩ := exists_norm_near_one hx hb hd ((one_lt_div hc).mpr hcb)
  -- The last power of norm less than b has norm at least c.
  obtain ⟨m, hlo, hhi⟩ := exists_mem_Ioc_zpow (ha.trans_lt hab) hz
  have hp := zero_lt_one.trans hz
  have hbound : c * ‖z‖ ≤ ‖z‖ ^ m * ‖z‖ := calc
    _ = ‖z‖ * c := mul_comm _ _
    _ ≤ b := (le_div_iff₀ hc).mp hle
    _ ≤ ‖z‖ ^ (m + 1) := hhi
    _ = _ := zpow_add_one₀ hp.ne' _
  refine ⟨z ^ m, ?_⟩
  rw [norm_zpow]
  exact ⟨hac.trans_le (le_of_mul_le_mul_right hbound hp), hlo⟩

end

/-! ## Potency -/

/-- A rank-one function field with bounded p-basis distortion and positive
transcendence defect admits a potent arc into an extension whose polynomial norms
specialize to those of the original field. -/
theorem hasPotentExtension_of_graded_trdeg_lt
    (k : Type u) [Field k] [PerfectField k] [Fact (ringChar k).Prime]
    (K : Type u) [NormedField K] [IsUltrametricDist K]
    [Algebra k K] [(logNorm K).Trivial k]
    [CharP K (ringChar k)] [Algebra.EssFiniteType k K]
    {n : ℕ} {x : Fin n → K}
    (hx : IsPBasis (ringChar k) x)
    (hb : ∃ c, PMonomialBound (ringChar k) x c)
    (hd : enatTrdeg k (logNorm K).AssociatedGraded < n) : HasPotentExtension K := by
  let : DenselyNormedField K := { lt_norm_lt := exists_norm_between_of_graded_trdeg_lt hx hb hd }
  obtain ⟨F, _, _, _, _, τ, h⟩ := GaussCylinder.exists_of_denselyNormedField K
  have := charP_of_injective_algebraMap (algebraMap K F).injective (ringChar k)
  obtain ⟨C, hc, hs, _, hr⟩ := h.exists_perfect_subfield k (ringChar k)
  obtain ⟨y, hy, dense⟩ := h.exists_dense_pBasis k hx hb C hc hs
  obtain ⟨a, ha⟩ := Arcs.exists_potent_arc_of_residue_rank_lt C y inferInstance hr hy dense
    (h.not_isPIndependent_residue hd)
  refine ⟨F, _, inferInstance, _, h.specializes, _, _, h.isPotentArc_comp ha fun d ↦ ?_⟩
  have fix := powerSeries_apply_of_perfect (ringChar k) (algebraMap C F) a ⟨_, hs d⟩
  rw [ha.constantCoeff_eq] at fix
  exact fix

end OAI.AlgebraicGeometry.Resolution.Approximation
end
-- <<< OAI.AlgebraicGeometry.Resolution.Approximation.RankOne


-- >>> OAI.RingTheory.ValueField.Ultrapower
section
/-!
# A common ordered group for values

We use a fixed ultrapower of the reals. This file installs the ordered field
and the sequence map. For performance and robustness the germ
implementation is hidden behind data chosen with the required properties.
-/

noncomputable section

open Filter

namespace OAI.RingTheory

namespace ValueField

/-- Data representing an ordered field ultrapower. -/
structure UltrapowerSpec where
  carrier : Type
  [field : Field carrier]
  [order : LinearOrder carrier]
  [ordered : IsStrictOrderedRing carrier]
  project : (ℕ → ℝ) →+* carrier
  project_surjective : Function.Surjective project
  project_le (f g : ℕ → ℝ) :
    project f ≤ project g ↔ ∀ᶠ n in hyperfilter ℕ, f n ≤ g n

private theorem exists_ultrapowerSpec : Nonempty UltrapowerSpec :=
  ⟨{ carrier := Germ (hyperfilter ℕ : Filter ℕ) ℝ
     project := {
       toFun := fun f => f
       map_one' := rfl
       map_mul' := fun _ _ => rfl
       map_zero' := rfl
       map_add' := fun _ _ => rfl }
     project_surjective := Quot.exists_rep
     project_le := fun _ _ => Germ.coe_le }⟩

def ultrapowerSpec : UltrapowerSpec := Classical.choice exists_ultrapowerSpec

end ValueField

/-- A fixed ultrapower of the reals for comparing values. -/
def ValueField : Type := ValueField.ultrapowerSpec.carrier

namespace ValueField

section

instance : Field ValueField := ultrapowerSpec.field
instance : LinearOrder ValueField := ultrapowerSpec.order
instance : IsStrictOrderedRing ValueField := ultrapowerSpec.ordered

instance : Algebra ℝ ValueField :=
  (show ℝ →+* ValueField from ultrapowerSpec.project.comp (algebraMap ℝ (ℕ → ℝ))).toAlgebra

/-- Project a real sequence to `ValueField`. -/
def ofSeq : (ℕ → ℝ) →ₐ[ℝ] ValueField where
  toRingHom := ultrapowerSpec.project
  commutes' := fun _ => rfl

theorem ofSeq_surjective : Function.Surjective ofSeq :=
  ultrapowerSpec.project_surjective

theorem ofSeq_const (r : ℝ) : ofSeq (fun _ => r) = algebraMap ℝ ValueField r :=
  ofSeq.commutes r

variable {f g : ℕ → ℝ}

theorem ofSeq_le :
    ofSeq f ≤ ofSeq g ↔ ∀ᶠ n in hyperfilter ℕ, f n ≤ g n :=
  ultrapowerSpec.project_le f g

theorem ofSeq_lt :
    ofSeq f < ofSeq g ↔ ∀ᶠ n in hyperfilter ℕ, f n < g n := by
  simp only [← not_le, ofSeq_le, Ultrafilter.eventually_not]

theorem ofSeq_eq :
    ofSeq f = ofSeq g ↔ ∀ᶠ n in hyperfilter ℕ, f n = g n := by
  simp only [le_antisymm_iff, ofSeq_le, eventually_and]

instance : IsStrictOrderedModule ℝ ValueField := by
  have h : StrictMono (algebraMap ℝ ValueField) := by
    intro a b hab
    rw [← ofSeq_const, ← ofSeq_const, ofSeq_lt]
    exact Eventually.of_forall fun _ => hab
  exact {
    smul_lt_smul_of_pos_left := by
      intro r hr x y hxy
      rw [Algebra.smul_def, Algebra.smul_def]
      exact mul_lt_mul_of_pos_left hxy (by simpa using h hr)
    smul_lt_smul_of_pos_right := by
      intro x hx r s hrs
      rw [Algebra.smul_def, Algebra.smul_def]
      exact mul_lt_mul_of_pos_right (h hrs) hx
  }

instance : IsStrictOrderedModule ℚ ValueField where
  smul_lt_smul_of_pos_right := by
    intro x hx r s hrs
    rw [Rat.smul_def, Rat.smul_def]
    exact mul_lt_mul_of_pos_right (Rat.cast_lt.mpr hrs) hx

end

end ValueField

end OAI.RingTheory
end
-- <<< OAI.RingTheory.ValueField.Ultrapower

