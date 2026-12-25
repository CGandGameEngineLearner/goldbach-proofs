import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Multiplicity
import Conjectures.Collatz.BasinUnitDensity.Density27

/- Copyright 2026 Lech Mazur, licensed under Apache-2.0.
Adapted for version 4.36. Imports, grouping and proofs have changed.
See Density01 for the source, license and attribution notices. -/

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricReferenceMarkedPhysicalIncidence
section
namespace Erdos1135.ND.PositiveDensity

open scoped BigOperators

noncomputable section

theorem ndNatCast_eq_referencePrefixParent_source_of_affine
    {d N M : ℕ} (t : ℕ) {word : List ℕ+}
    (hlen : word.length = d)
    (hAff : Tao.taoAffList word.reverse (N : ℚ) = (M : ℚ)) :
    (M : ZMod (3 ^ (t + d))) =
      ndReferencePrefixParent d t word (N : ZMod (3 ^ t)) := by
  let R := ZMod (3 ^ (t + d))
  have hhead : Tao.taoSection7OffsetPrefix (t + d) d word =
      Tao.taoAffineOffsetZModAt (t + d) word.reverse := by
    rw [Tao.taoAffineOffsetZModAt_reverse_eq_offsetPrefix, hlen]
  have hprojection := Tao.taoZModThreeProjection_natCast
    (show t ≤ t + d by omega) N
  have hscaled :=
    Tao.taoSection6_three_pow_mul_val_eq_three_pow_mul_of_projection_eq
      t d (N : ZMod (3 ^ (t + d))) (N : ZMod (3 ^ t)) hprojection
  have htail : Tao.taoSection6AmbientTailEmbed d t (Tao.taoTupleWeight word)
      (N : ZMod (3 ^ t)) =
        (3 : R) ^ d * (((2 : R) ^ Tao.taoTupleWeight word)⁻¹) * (N : R) := by
    unfold Tao.taoSection6AmbientTailEmbed
    rw [← ZMod.inv_coe_unit, Tao.taoCor63TwoPowUnit_coe]
    calc
      (3 : R) ^ d * (((2 : R) ^ Tao.taoTupleWeight word)⁻¹) *
          (((N : ZMod (3 ^ t)).val : ℕ) : R) =
        (((2 : R) ^ Tao.taoTupleWeight word)⁻¹) *
          ((3 : R) ^ d * (((N : ZMod (3 ^ t)).val : ℕ) : R)) := by ring
      _ = (((2 : R) ^ Tao.taoTupleWeight word)⁻¹) *
          ((3 : R) ^ d * (N : R)) := by rw [hscaled]
      _ = _ := by ring
  have hclear := (Tao.taoAffList_eq_nat_iff_cleared word.reverse N M).mp hAff
  have hcast := congrArg (fun x : ℕ => (x : R)) hclear
  have hcast' : (3 : R) ^ d * (N : R) + (Tao.taoOffsetNum word.reverse : R) =
      (2 : R) ^ Tao.taoTupleWeight word * (M : R) := by
    dsimp only [R] at hcast ⊢
    norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcast ⊢
    simpa only [List.length_reverse, hlen, Tao.taoTupleWeight_reverse] using hcast
  have hinv := Tao.taoZModThreePow_inv_two_pow_mul (t + d) (Tao.taoTupleWeight word)
  unfold ndReferencePrefixParent ndCommonZAmbientTailFiberPoint
  rw [hhead, htail]
  unfold Tao.taoAffineOffsetZModAt
  calc
    (M : R) = 1 * (M : R) := by ring
    _ = ((((2 : R) ^ Tao.taoTupleWeight word)⁻¹) *
          ((2 : R) ^ Tao.taoTupleWeight word)) * (M : R) := by rw [hinv]
    _ = (((2 : R) ^ Tao.taoTupleWeight word)⁻¹) *
          (((2 : R) ^ Tao.taoTupleWeight word) * (M : R)) := by ring
    _ = (((2 : R) ^ Tao.taoTupleWeight word)⁻¹) *
          ((3 : R) ^ d * (N : R) + (Tao.taoOffsetNum word.reverse : R)) := by
      rw [hcast']
    _ = (Tao.taoOffsetNum word.reverse : R) *
          (((2 : R) ^ Tao.taoTupleWeight word.reverse)⁻¹) +
        (3 : R) ^ d * (((2 : R) ^ Tao.taoTupleWeight word)⁻¹) * (N : R) := by
      rw [Tao.taoTupleWeight_reverse]
      ring

theorem referenceWordTransport_apply_parent
    (d t : ℕ) (word : List ℕ+) (g : ZMod (3 ^ t) → ℝ) (z : ZMod (3 ^ t)) :
    ndReferenceWordTransport d t word g (ndReferencePrefixParent d t word z) =
      (3 : ℝ) ^ d * (2 : ℝ) ^ (-(Tao.taoTupleWeight word : ℤ)) * g z := by
  classical
  rw [referenceWordTransport_eq_sum]
  simp [(ndReferencePrefixParent_injective d t word).eq_iff]

theorem referenceWordTransport_apply_physical_source
    {d N M : ℕ} (t : ℕ) {word : List ℕ+}
    (hlen : word.length = d)
    (hAff : Tao.taoAffList word.reverse (N : ℚ) = (M : ℚ))
    (g : ZMod (3 ^ t) → ℝ) :
    ndReferenceWordTransport d t word g (M : ZMod (3 ^ (t + d))) =
      (3 : ℝ) ^ d * (Tao.geom2PNatListPMF d word).toReal *
        g (N : ZMod (3 ^ t)) := by
  rw [ndNatCast_eq_referencePrefixParent_source_of_affine t hlen hAff,
    referenceWordTransport_apply_parent]
  rw [show (Tao.geom2PNatListPMF d word).toReal =
      (2 : ℝ) ^ (-(Tao.taoTupleWeight word : ℤ)) by
    simpa only [hlen] using referencePrefix_atom_eq word]

theorem referencePrefixTransportAt_apply_physical_source
    {N M : ℕ} (q k : ℕ) (word : List ℕ+)
    (hlen : word.length ≤ q) (hk : k ≤ q - word.length)
    (hAff : Tao.taoAffList word.reverse (N : ℚ) = (M : ℚ))
    (g : ZMod (3 ^ k) → ℝ) :
    ndReferencePrefixTransportAt q word hlen
        (fun z => g (Tao.taoZModThreeProjection hk z)) (M : ZMod (3 ^ q)) =
      (3 : ℝ) ^ word.length * (Tao.geom2PNatListPMF word.length word).toReal *
        g (N : ZMod (3 ^ k)) := by
  rw [referencePrefixTransportAt_apply_natCast,
    referenceWordTransport_apply_physical_source _ rfl hAff,
    Tao.taoZModThreeProjection_natCast]

theorem referencePrefixTransportAt_apply_unitIncidence
    {Label : Type*} {Labels : Finset Label} {root : Label → ℕ} {b a K : ℕ}
    (hrootOdd : ∀ i, Odd (root i)) (hb : 9 ≤ b)
    (hrootLower : ∀ i, 16 ^ b ≤ root i)
    (z : NDGeom2PredictableRootSideUnitChildIncidence Labels root b a K)
    (q k : ℕ)
    (hlen : (ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord z).length ≤ q)
    (hk : k ≤ q - (ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord z).length)
    (g : ZMod (3 ^ k) → ℝ) :
    ndReferencePrefixTransportAt q
        (ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord z) hlen
        (fun v => g (Tao.taoZModThreeProjection hk v))
        (root (ndGeom2PredictableRootSideUnitChildIncidenceLabel z) : ZMod (3 ^ q)) =
      ndGeom2PredictableRootSideUnitChildIncidenceAtom z *
        g (ndGeom2PredictableRootSideUnitChildIncidenceSource z : ZMod (3 ^ k)) := by
  have ha := (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource_odd_and_affine
    hrootOdd (fun _ => hb) hrootLower
    (ndGeom2PredictableRootSideUnitChildIncidence.toPhysical z)).2
  change Tao.taoAffList (ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord z).reverse
    (ndGeom2PredictableRootSideUnitChildIncidenceSource z : ℚ) =
      (root (ndGeom2PredictableRootSideUnitChildIncidenceLabel z) : ℚ) at ha
  rw [referencePrefixTransportAt_apply_physical_source _ _ _ _ _ ha]
  unfold ndGeom2PredictableRootSideUnitChildIncidenceAtom
  rw [ndGeom2PredictableRootSideUnitChildIncidence_rootSideWord_length]

def unitIncidenceSelectedWord
    {Label : Type*} {Labels : Finset Label} {root : Label → ℕ} {b a K : ℕ}
    (z : NDGeom2PredictableRootSideUnitChildIncidence Labels root b a K) :
    {i : Label // i ∈ Labels} × ndShiftedReferenceSelectedWords b a K := by
  refine ⟨z.1, ⟨ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord z, ?_⟩⟩
  rw [mem_shiftedReferenceSelectedWords_iff,
    ndGeom2PredictableRootSideUnitChildIncidence_rootSideWord_length]
  exact (mem_ndGeom2ShiftedWideSymmetricRootSideUnitChildWordFinset_iff.mp z.2.2.2.2).2.1

theorem unitIncidenceSelectedWord_injective
    {Label : Type*} {Labels : Finset Label} {root : Label → ℕ} {b a K : ℕ}
    (hrootOdd : ∀ i, Odd (root i)) (hb : 9 ≤ b)
    (hrootLower : ∀ i, 16 ^ b ≤ root i) :
    Function.Injective
      (unitIncidenceSelectedWord (Labels := Labels) (root := root) (b := b) (a := a) (K := K)) := by
  intro z w heq
  have hl : ndGeom2PredictableRootSideUnitChildIncidenceLabel z =
      ndGeom2PredictableRootSideUnitChildIncidenceLabel w :=
    congrArg (fun p => p.1.val) heq
  have hw : ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord z =
      ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord w :=
    congrArg (fun p => p.2.val) heq
  have hz := ndGeom2PredictableRootSideUnitChildIncidence_rootSideWord_length z
  have hwlen := ndGeom2PredictableRootSideUnitChildIncidence_rootSideWord_length w
  apply ndGeom2PredictableRootSideUnitChildIncidence_eq_of_label_eq_of_commonPrefix
    hrootOdd hb hrootLower hl (fullRootSide := ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord z)
  · rw [← hz, List.take_length]
  · rw [hw, ← hwlen, List.take_length]

theorem referencePrefixParent_projection (d t : ℕ) (word : List ℕ+)
    (v : ZMod (3 ^ t)) :
    Tao.taoZModThreeProjection (show d ≤ t + d by omega)
        (ndReferencePrefixParent d t word v) = Tao.taoSection7OffsetZMod d word := by
  unfold ndReferencePrefixParent
  rw [ndCommonZAmbientTailFiberPoint_projection, ndCommonZHeadPrefix_projection_eq_offset]

theorem exists_unitIncidence_of_referencePrefixTransportAt_ne_zero
    {Label : Type*} {Labels : Finset Label} {root : Label → ℕ} {b a K : ℕ}
    (hrootOdd : ∀ i, Odd (root i)) (hb : 9 ≤ b)
    (hrootLower : ∀ i, 16 ^ b ≤ root i)
    (q k : ℕ) (g : ZMod (3 ^ k) → ℝ)
    (hunit : ∀ N : ℕ, ¬ IsUnit (N : ZMod (3 ^ 1)) → g (N : ZMod (3 ^ k)) = 0)
    (x : {i : Label // i ∈ Labels} × ndShiftedReferenceSelectedWords b a K)
    (hlen : x.2.val.length ≤ q) (hk : k ≤ q - x.2.val.length)
    (hne : ndReferencePrefixTransportAt q x.2.val hlen
      (fun v => g (Tao.taoZModThreeProjection hk v)) (root x.1.val : ZMod (3 ^ q)) ≠ 0) :
    ∃ z : NDGeom2PredictableRootSideUnitChildIncidence Labels root b a K,
      unitIncidenceSelectedWord z = x := by
  classical
  let w := x.2.val
  let d := w.length
  let t := q - d
  have hevent := (mem_shiftedReferenceSelectedWords_iff b a K w).mp x.2.property
  have hsum : (∑ v : ZMod (3 ^ t),
      if ndReferencePrefixParent d t w v = (root x.1.val : ZMod (3 ^ (t + d)))
      then g (Tao.taoZModThreeProjection hk v) else 0) ≠ 0 := by
    intro hh
    apply hne
    rw [referencePrefixTransportAt_apply_natCast, referenceWordTransport_eq_sum]
    change (3 : ℝ) ^ d * (2 : ℝ) ^ (-(Tao.taoTupleWeight w : ℤ)) * _ = 0
    rw [hh, mul_zero]
  obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hp : ndReferencePrefixParent d t w v =
      (root x.1.val : ZMod (3 ^ (t + d))) := by
    by_contra hh
    simp [hh] at hv
  have hoffset : Tao.taoSection7OffsetZMod d w = (root x.1.val : ZMod (3 ^ d)) := by
    have hh := referencePrefixParent_projection d t w v
    rw [hp, Tao.taoZModThreeProjection_natCast] at hh
    exact hh.symm
  let s : NDGeom2ShiftedWideSymmetricBoundedOvershootDepth b := ⟨d, hevent.1.1⟩
  let p : NDGeom2PredictableRootSideBoundedOvershootIncidence Label root
      (fun _ => b) (fun _ => a) K :=
    ⟨x.1.val, s, ⟨w, mem_ndGeom2ShiftedWideSymmetricRootSideBoundedOvershootWordFinset_iff.mpr
      ⟨rfl, hevent, hoffset⟩⟩⟩
  let N := ndGeom2PredictableRootSideBoundedOvershootIncidenceSource p
  have ha := (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource_odd_and_affine
    hrootOdd (fun _ => hb) hrootLower p).2
  change Tao.taoAffList w.reverse (N : ℚ) = (root x.1.val : ℚ) at ha
  have hu : IsUnit (N : ZMod (3 ^ 1)) := by
    by_contra hh
    apply hne
    rw [referencePrefixTransportAt_apply_physical_source _ _ _ _ _ ha, hunit N hh, mul_zero]
  have hc : ndReversedPrefixAmbientChild d w (N : ZMod (3 ^ 1)) =
      (root x.1.val : ZMod (3 ^ (1 + d))) :=
    (ndNatCast_eq_reversedPrefixAmbientChild_sourceDigit_of_affine rfl ha).symm
  let z : NDGeom2PredictableRootSideUnitChildIncidence Labels root b a K :=
    ⟨x.1, s, ⟨N, hu⟩, ⟨w,
      mem_ndGeom2ShiftedWideSymmetricRootSideUnitChildWordFinset_iff.mpr ⟨rfl, hevent, hc⟩⟩⟩
  exact ⟨z, by apply Prod.ext <;> rfl⟩

private def shiftedReferenceWordMark (b a K k : ℕ)
    (g : ZMod (3 ^ k) → ℝ) (w : ndShiftedReferenceSelectedWords b a K) (M : ℕ) : ℝ :=
  ndReferencePrefixTransportAt (ndGeom2ShiftedWideSymmetricHorizon b + k) w.val
    (by have h := shiftedReferenceSelectedWords_length_le_horizon b a K w; omega)
    (fun v => g (Tao.taoZModThreeProjection
      (by have h := shiftedReferenceSelectedWords_length_le_horizon b a K w; omega) v))
    (M : ZMod (3 ^ (ndGeom2ShiftedWideSymmetricHorizon b + k)))

theorem sum_unitIncidence_mark_eq_selectedWordTransport
    {Label : Type*} (Labels : Finset Label) (root : Label → ℕ)
    (outerWeight : Label → ℝ) (b a K k : ℕ)
    (hrootOdd : ∀ i, Odd (root i)) (hb : 9 ≤ b)
    (hrootLower : ∀ i, 16 ^ b ≤ root i)
    (g : ZMod (3 ^ k) → ℝ)
    (hunit : ∀ N : ℕ, ¬ IsUnit (N : ZMod (3 ^ 1)) → g (N : ZMod (3 ^ k)) = 0) :
    (∑ z : NDGeom2PredictableRootSideUnitChildIncidence Labels root b a K,
      ndGeom2PredictableRootSideUnitChildIncidenceWeight outerWeight z *
        g (ndGeom2PredictableRootSideUnitChildIncidenceSource z : ZMod (3 ^ k))) =
      ∑ i : {i : Label // i ∈ Labels}, outerWeight i.val *
        ∑ w : ndShiftedReferenceSelectedWords b a K,
          shiftedReferenceWordMark b a K k g w (root i.val) := by
  classical
  let I := NDGeom2PredictableRootSideUnitChildIncidence Labels root b a K
  let J := {i : Label // i ∈ Labels} × ndShiftedReferenceSelectedWords b a K
  let e : I → J := unitIncidenceSelectedWord
  let f (z : I) := ndGeom2PredictableRootSideUnitChildIncidenceWeight outerWeight z *
    g (ndGeom2PredictableRootSideUnitChildIncidenceSource z : ZMod (3 ^ k))
  let h (x : J) := outerWeight x.1.val * shiftedReferenceWordMark b a K k g x.2 (root x.1.val)
  have hzero : ∀ x ∉ Set.range e, h x = 0 := by
    intro x hx
    have hz : shiftedReferenceWordMark b a K k g x.2 (root x.1.val) = 0 := by
      by_contra hn
      have hh := exists_unitIncidence_of_referencePrefixTransportAt_ne_zero
        hrootOdd hb hrootLower (ndGeom2ShiftedWideSymmetricHorizon b + k) k g hunit x
        (by have h := shiftedReferenceSelectedWords_length_le_horizon b a K x.2; omega)
        (by have h := shiftedReferenceSelectedWords_length_le_horizon b a K x.2; omega) hn
      exact hx hh
    simp only [h, hz, mul_zero]
  have hmatch : ∀ z, f z = h (e z) := by
    intro z
    have hw := shiftedReferenceSelectedWords_length_le_horizon b a K (e z).2
    change (ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord z).length ≤
      ndGeom2ShiftedWideSymmetricHorizon b at hw
    have heval := referencePrefixTransportAt_apply_unitIncidence hrootOdd hb hrootLower z
      (ndGeom2ShiftedWideSymmetricHorizon b + k) k (by omega) (by omega) g
    change _ = outerWeight (ndGeom2PredictableRootSideUnitChildIncidenceLabel z) * _
    exact (mul_assoc _ _ _).trans
      (congrArg (fun v => outerWeight (ndGeom2PredictableRootSideUnitChildIncidenceLabel z) * v)
        heval.symm)
  calc
    (∑ z : I, f z) = ∑ x : J, h x :=
      Fintype.sum_of_injective e
        (unitIncidenceSelectedWord_injective hrootOdd hb hrootLower) f h hzero hmatch
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [h, Finset.mul_sum]

theorem unitReferenceDensity_natCast_eq_zero_of_not_unit
    {k : ℕ} (hk : 1 ≤ k) (N : ℕ) (hN : ¬ IsUnit (N : ZMod (3 ^ 1))) :
    ndSyracuseUnitReferenceDensity k (N : ZMod (3 ^ k)) = 0 := by
  have hnot : ¬ ndThreeUnitResidue (N : ZMod (3 ^ k)) := by
    intro hh
    have hlow := (ndThreeUnitResidue_projection_iff (by omega : 0 < 1) hk _).mp hh
    rw [Tao.taoZModThreeProjection_natCast] at hlow
    exact hN ((ndThreeUnitResidue_iff_isUnit (by omega : 0 < 1) _).mp hlow)
  unfold ndSyracuseUnitReferenceDensity ndSyracuseUniformDensity Tao.syracPMFMassVector
  rw [syracPMF_toReal_eq_zero_of_not_unit (by omega) _ hnot]
  simp

theorem sum_unitIncidence_referenceMark_eq_original_parent_kernel
    {Label : Type*} (Labels : Finset Label) (root : Label → ℕ)
    (outerWeight : Label → ℝ) (b a K k : ℕ)
    (hrootOdd : ∀ i, Odd (root i)) (hb : 9 ≤ b)
    (hrootLower : ∀ i, 16 ^ b ≤ root i) (hk : 1 ≤ k) :
    (∑ z : NDGeom2PredictableRootSideUnitChildIncidence Labels root b a K,
      ndGeom2PredictableRootSideUnitChildIncidenceWeight outerWeight z *
        ndSyracuseUnitReferenceDensity k
          (ndGeom2PredictableRootSideUnitChildIncidenceSource z : ZMod (3 ^ k))) =
      ∑ i : {i : Label // i ∈ Labels}, outerWeight i.val *
        ndShiftedReferenceMarkedKernel b a K k
          (root i.val : ZMod (3 ^ (ndGeom2ShiftedWideSymmetricHorizon b + k))) := by
  exact sum_unitIncidence_mark_eq_selectedWordTransport Labels root outerWeight b a K k
    hrootOdd hb hrootLower (ndSyracuseUnitReferenceDensity k)
    (unitReferenceDensity_natCast_eq_zero_of_not_unit hk)

namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

theorem forwardIterate_succ_eq_next
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ) :
    U.forwardIterate cap (n + 1) = (U.forwardIterate cap n).next (cap n) := by
  rw [forwardIterate_eq_iterate, forwardIterate_eq_iterate]
  rfl

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricRootUniformGroupedCapacity
section
namespace Erdos1135.ND.PositiveDensity

open scoped BigOperators

noncomputable section

def ndRootUniformWordAtom (w : List ℕ+) : ℝ :=
  (3 : ℝ) ^ w.length / (2 : ℝ) ^ Tao.taoTupleWeight w

def ndRootUniformWordOffset (w : List ℕ+) : ℝ :=
  (Tao.taoOffsetList w.reverse : ℝ)

theorem rootUniformWordAtom_pos (w : List ℕ+) : 0 < ndRootUniformWordAtom w := by
  unfold ndRootUniformWordAtom
  positivity

theorem rootUniformWordAtom_append (v w : List ℕ+) :
    ndRootUniformWordAtom (v ++ w) = ndRootUniformWordAtom v * ndRootUniformWordAtom w := by
  simp only [ndRootUniformWordAtom, List.length_append, Tao.taoTupleWeight_append, pow_add]
  ring

theorem rootUniformWordOffset_nonneg (w : List ℕ+) : 0 ≤ ndRootUniformWordOffset w := by
  unfold ndRootUniformWordOffset
  exact_mod_cast Tao.taoOffsetList_nonneg w.reverse

theorem rootUniformWordOffset_append (v w : List ℕ+) :
    ndRootUniformWordOffset (v ++ w) =
      ndRootUniformWordOffset v + ndRootUniformWordAtom v * ndRootUniformWordOffset w := by
  unfold ndRootUniformWordOffset ndRootUniformWordAtom
  rw [List.reverse_append, Tao.taoOffsetList_append]
  simp only [List.length_reverse, Tao.taoTupleWeight_reverse,
    Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
  ring

theorem rootUniformWordOffset_le_threeHalves (w : List ℕ+) :
    ndRootUniformWordOffset w ≤ (3 / 2 : ℝ) ^ w.length - 1 := by
  induction w with
  | nil => norm_num [ndRootUniformWordOffset, Tao.taoOffsetList]
  | cons a w ih =>
      have hden : (2 : ℝ) ≤ 2 ^ (a : ℕ) := by
        simpa using! pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) a.property
      have hnum : 0 ≤ 1 + 3 * ndRootUniformWordOffset w := by
        have := rootUniformWordOffset_nonneg w
        positivity
      have hrec : ndRootUniformWordOffset (a :: w) =
          (1 + 3 * ndRootUniformWordOffset w) / (2 : ℝ) ^ (a : ℕ) := by
        unfold ndRootUniformWordOffset
        rw [Tao.taoOffsetList_reverse_cons]
        push_cast
        rfl
      rw [hrec]
      calc
        _ ≤ (1 + 3 * ndRootUniformWordOffset w) / 2 :=
          div_le_div_of_nonneg_left hnum (by norm_num) hden
        _ ≤ (3 / 2 : ℝ) ^ (a :: w).length - 1 := by
          simp only [List.length_cons, pow_succ]
          linarith

private theorem rootUniform_threeHalves_pow_le_twoPow {d b : ℕ}
    (hd : 5 * d ≤ 8 * b) : (3 / 2 : ℝ) ^ d ≤ 2 ^ b := by
  have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) hd
  have hsmall : (3 / 2 : ℝ) ^ 8 ≤ 2 ^ 5 := by norm_num
  have hlarge := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (3 / 2) ^ 8) hsmall b
  have hpow : ((3 / 2 : ℝ) ^ d) ^ 5 ≤ ((2 : ℝ) ^ b) ^ 5 := by
    calc
      _ = (3 / 2 : ℝ) ^ (5 * d) := by rw [← pow_mul]; congr 1; omega
      _ ≤ (3 / 2 : ℝ) ^ (8 * b) := h
      _ ≤ (2 : ℝ) ^ (5 * b) := by simpa only [pow_mul] using hlarge
      _ = ((2 : ℝ) ^ b) ^ 5 := by rw [← pow_mul]; congr 1; omega
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 5 ≠ 0)).mp hpow

theorem rootUniformWordOffset_le_twoPow_of_length_le_horizon
    {w : List ℕ+} {b : ℕ} (h : w.length ≤ ndGeom2ShiftedWideSymmetricHorizon b) :
    ndRootUniformWordOffset w ≤ (2 : ℝ) ^ b := by
  have hd : 5 * w.length ≤ 8 * b := by
    simp only [ndGeom2ShiftedWideSymmetricHorizon, ndGeom2ShiftedWideSymmetricWidth] at h
    omega
  have hp := rootUniform_threeHalves_pow_le_twoPow hd
  exact (rootUniformWordOffset_le_threeHalves w).trans (by linarith)

theorem rootUniformWord_affine_of_path {N M : ℕ}
    (p : NDGeom2RootSideSyracusePath N M) :
    ndRootUniformWordAtom p.word.reverse * (N : ℝ) +
      ndRootUniformWordOffset p.word.reverse = (M : ℝ) := by
  have ha := Tao.syracuse_iterate_eq_taoAffList p.depth N p.sourceOdd
  rw [p.valuation_eq, p.terminal_eq, Tao.taoAffList_closed] at ha
  have hr := congrArg (fun x : ℚ => (x : ℝ)) ha.symm
  simpa only [ndRootUniformWordAtom, ndRootUniformWordOffset, List.reverse_reverse,
    List.length_reverse, Tao.taoTupleWeight_reverse, Rat.cast_add, Rat.cast_mul,
    Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast] using hr

theorem unitIncidenceAtom_eq_rootUniformWordAtom
    {Label : Type*} {Labels : Finset Label} {root : Label → ℕ} {b a K : ℕ}
    (z : NDGeom2PredictableRootSideUnitChildIncidence Labels root b a K) :
    ndGeom2PredictableRootSideUnitChildIncidenceAtom z =
      ndRootUniformWordAtom (ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord z) := by
  unfold ndGeom2PredictableRootSideUnitChildIncidenceAtom ndRootUniformWordAtom
  rw [← ndGeom2PredictableRootSideUnitChildIncidence_rootSideWord_length z,
    referencePrefix_atom_eq]
  simp only [zpow_neg, zpow_natCast, div_eq_mul_inv]

theorem rootUniform_sameResidue_weighted_card_le
    (S : Finset ℕ) {Q : ℕ} (hQ : 0 < Q) (y : ZMod Q) {W C : ℝ}
    (hW : 0 ≤ W) (hC : 0 ≤ C)
    (hres : ∀ N ∈ S, (N : ZMod Q) = y)
    (hdiam : ∀ N ∈ S, ∀ M ∈ S, W * (N : ℝ) ≤ W * (M : ℝ) + C) :
    (Q : ℝ) * W * S.card ≤ C + (Q : ℝ) * W := by
  classical
  by_cases hS : S.Nonempty
  · let lo := S.min' hS
    let hi := S.max' hS
    have hlo : lo ∈ S := S.min'_mem hS
    have hhi : hi ∈ S := S.max'_mem hS
    have hbounds : ∀ N ∈ S, lo ≤ N ∧ N ≤ hi := fun N hN =>
      ⟨S.min'_le N hN, S.le_max' N hN⟩
    have hmod : ∀ N ∈ S, N % Q = lo % Q := fun N hN =>
      (ZMod.natCast_eq_natCast_iff' N lo Q).mp ((hres N hN).trans (hres lo hlo).symm)
    have hinj : (S : Set ℕ).InjOn (fun N => N / Q) := by
      intro N hN M hM heq
      change N / Q = M / Q at heq
      have hN' := Nat.mod_add_div N Q
      have hM' := Nat.mod_add_div M Q
      rw [hmod N hN] at hN'
      rw [hmod M hM, ← heq] at hM'
      omega
    have hc : S.card ≤ hi / Q + 1 - lo / Q := by
      have hmap : Set.MapsTo (fun N => N / Q) (S : Set ℕ)
          (Finset.Icc (lo / Q) (hi / Q) : Set ℕ) := by
        intro N hN
        exact Finset.mem_Icc.mpr ⟨Nat.div_le_div_right (hbounds N hN).1,
          Nat.div_le_div_right (hbounds N hN).2⟩
      simpa only [Nat.card_Icc] using Finset.card_le_card_of_injOn _ hmap hinj
    have hquot : lo / Q ≤ hi / Q := Nat.div_le_div_right (hbounds lo hlo).2
    have hcR : (S.card : ℝ) ≤ (hi / Q : ℕ) + 1 - (lo / Q : ℕ) := by
      have hcadd : S.card + lo / Q ≤ hi / Q + 1 := by omega
      have hcaddR : (S.card : ℝ) + (lo / Q : ℕ) ≤ (hi / Q : ℕ) + 1 := by
        exact_mod_cast hcadd
      linarith
    have heqN : lo + Q * (hi / Q) = hi + Q * (lo / Q) := by
      have hl := Nat.mod_add_div lo Q
      have hh := Nat.mod_add_div hi Q
      rw [hmod hi hhi] at hh
      omega
    have heq : (lo : ℝ) + (Q : ℝ) * (hi / Q : ℕ) =
        (hi : ℝ) + (Q : ℝ) * (lo / Q : ℕ) := by exact_mod_cast heqN
    have hbound := mul_le_mul_of_nonneg_left hcR
      (mul_nonneg (Nat.cast_nonneg Q) hW)
    have hspread := hdiam hi hhi lo hlo
    have hWeq := congrArg (fun x : ℝ => W * x) heq
    nlinarith only [hbound, hspread, hWeq]
  · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    simp only [hempty, Finset.card_empty, Nat.cast_zero, mul_zero]
    positivity

namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

private theorem rootUniform_packetLower
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState) :
    ∀ i, 16 ^ U.floor ≤ U.state.root i := fun i =>
  (Nat.pow_le_pow_right (by norm_num) (U.floor_le_base i)).trans (U.state.rootLower i)

theorem forwardLabel_eq_of_ancestor_root_depth_eq
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ) {z w : (U.forwardIterate cap n).state.Label}
    (ha : U.forwardAncestor cap n z = U.forwardAncestor cap n w)
    (hr : (U.forwardIterate cap n).state.root z = (U.forwardIterate cap n).state.root w)
    (hd : (U.forwardWord cap n z).length = (U.forwardWord cap n w).length) : z = w := by
  let p := U.forwardRootPath cap n z
  let q := U.forwardRootPath cap n w
  have hdepth : p.depth = q.depth := by
    rw [← p.word_length, ← q.word_length]
    simpa only [p, q, forwardRootPath_word_eq_reverse, List.length_reverse] using hd
  have hw := NDGeom2RootSideSyracusePath.word_eq_of_source_depth_eq p q hr hdepth
  have hword : U.forwardWord cap n z = U.forwardWord cap n w := by
    apply List.reverse_injective
    exact (U.forwardRootPath_word_eq_reverse cap n z).symm.trans
      (hw.trans (U.forwardRootPath_word_eq_reverse cap n w))
  exact (U.forwardLabel_tail_eq_of_append cap n z w [] [] ha (by simpa using hword)).1

theorem forwardWord_affine
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ) (z : (U.forwardIterate cap n).state.Label) :
    ndRootUniformWordAtom (U.forwardWord cap n z) *
        ((U.forwardIterate cap n).state.root z : ℝ) +
      ndRootUniformWordOffset (U.forwardWord cap n z) =
        (U.state.root (U.forwardAncestor cap n z) : ℝ) := by
  have h := rootUniformWord_affine_of_path (U.forwardRootPath cap n z)
  simpa only [forwardRootPath_word_eq_reverse, List.reverse_reverse] using h

theorem forwardWeight_eq_ownerWeight_mul_wordAtom
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ) (z : (U.forwardIterate cap n).state.Label) :
    (U.forwardIterate cap n).state.outerWeight z =
      U.state.outerWeight (U.forwardAncestor cap n z) *
        ndRootUniformWordAtom (U.forwardWord cap n z) := by
  induction n generalizing U cap with
  | zero => simp [forwardIterate, forwardAncestor, forwardWord, ndRootUniformWordAtom]
  | succ n ih =>
      rw [forwardWord, rootUniformWordAtom_append]
      have h := ih (U := U.next (cap 0)) (cap := ndGeom2RootSideCapTail cap) z
      change _ = (U.state.outerWeight (U.forwardAncestor cap (n + 1) z) *
        ndGeom2PredictableRootSideUnitChildIncidenceAtom
          (U.forwardFirstIncidence cap n z)) * _ at h
      erw [unitIncidenceAtom_eq_rootUniformWordAtom] at h
      exact h.trans (by ring)

theorem next_root_ge_sixteenPow_mul_parent
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState) (K : ℕ)
    (z : (U.next K).state.Label) :
    16 ^ (U.floor / 100) * U.state.root
        (ndGeom2PredictableRootSideUnitChildIncidenceLabel z) ≤ (U.next K).state.root z := by
  let b := U.floor
  let r := ndGeom2ShiftedWideSymmetricShiftRadius b
  let M := U.state.root (ndGeom2PredictableRootSideUnitChildIncidenceLabel z)
  let N := (U.next K).state.root z
  have hs := ndGeom2PredictableRootSideBoundedOvershootIncidenceSource_shell
    U.state.root_odd (fun _ => by have := U.floor_twoHundred; omega)
    U.rootUniform_packetLower (ndGeom2PredictableRootSideUnitChildIncidence.toPhysical z)
  have hl : 4 * 2 ^ r * 3 ^ b * (16 ^ (b / 100) * M) ≤
      2 ^ r * 4 ^ b * M := by
    calc
      _ = 2 ^ r * M * (4 * 3 ^ b * 16 ^ (b / 100)) := by ring
      _ ≤ 2 ^ r * M * 4 ^ b := by
        gcongr
        exact four_mul_threePow_mul_sixteenPow_oneHundredth_le_fourPow U.floor_twoHundred
      _ = _ := by ring
  have hs' : 2 ^ r * 4 ^ b * M ≤ 4 * 2 ^ r * 3 ^ b * N := hs.1
  exact Nat.le_of_mul_le_mul_left (hl.trans hs') (by positivity)

theorem next_wordAtom_mul_sixteenPow_le_one
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState) (K : ℕ)
    (z : (U.next K).state.Label) :
    ndRootUniformWordAtom (ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord z) *
      (16 : ℝ) ^ (U.floor / 100) ≤ 1 := by
  let W := ndRootUniformWordAtom (ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord z)
  let M := U.state.root (ndGeom2PredictableRootSideUnitChildIncidenceLabel z)
  let N := (U.next K).state.root z
  have ha := U.forwardWord_affine (fun _ => K) 1 z
  have ha' : W * (N : ℝ) +
      ndRootUniformWordOffset (ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord z) =
      (M : ℝ) := by simpa [forwardWord, forwardAncestor, forwardFirstIncidence] using! ha
  have hg : (16 : ℝ) ^ (U.floor / 100) * (M : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast U.next_root_ge_sixteenPow_mul_parent K z
  have hW : 0 ≤ W := (rootUniformWordAtom_pos _).le
  have hF := rootUniformWordOffset_nonneg
    (ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord z)
  have hM : (0 : ℝ) < M := by exact_mod_cast (U.state.root_odd _).pos
  have hmul := mul_le_mul_of_nonneg_left hg hW
  apply (mul_le_mul_iff_left₀ hM).mp
  nlinarith only [hmul, ha', hF]

theorem forwardWordOffset_le_rootUniform
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ) (z : (U.forwardIterate cap n).state.Label) :
    ndRootUniformWordOffset (U.forwardWord cap n z) ≤ (2 : ℝ) ^ (U.floor + 1) := by
  induction n generalizing U cap with
  | zero => simp [forwardWord, ndRootUniformWordOffset, Tao.taoOffsetList]
  | succ n ih =>
      let iz := U.forwardFirstIncidence cap n z
      let w := ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord iz
      let b := U.floor
      let d := b / 100
      have hd : 1 ≤ d := by have := U.floor_twoHundred; dsimp [d, b]; omega
      have hlen : w.length ≤ ndGeom2ShiftedWideSymmetricHorizon b := by
        erw [ndGeom2PredictableRootSideUnitChildIncidence_rootSideWord_length]
        exact (Finset.mem_Icc.mp iz.2.1.2).2
      have hF := rootUniformWordOffset_le_twoPow_of_length_le_horizon hlen
      have hW := U.next_wordAtom_mul_sixteenPow_le_one (cap 0) iz
      have htail := ih (U := U.next (cap 0)) (cap := ndGeom2RootSideCapTail cap) z
      have hp : (2 : ℝ) ^ ((U.next (cap 0)).floor + 1) ≤ (2 : ℝ) ^ b * 16 ^ d := by
        change (2 : ℝ) ^ (b + d + 1) ≤ _
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hm := mul_le_mul_of_nonneg_left (htail.trans hp)
        (rootUniformWordAtom_pos w).le
      have hbW := mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ (2 : ℝ) ^ b)
      rw [forwardWord, rootUniformWordOffset_append]
      change ndRootUniformWordOffset w + _ ≤ _
      rw [pow_succ]
      nlinarith only [hF, hm, hbW]

theorem forwardWord_weighted_source_band
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ) (z : (U.forwardIterate cap n).state.Label) :
    (U.state.root (U.forwardAncestor cap n z) : ℝ) - (2 : ℝ) ^ (U.floor + 1) ≤
        ndRootUniformWordAtom (U.forwardWord cap n z) *
          ((U.forwardIterate cap n).state.root z : ℝ) ∧
      ndRootUniformWordAtom (U.forwardWord cap n z) *
          ((U.forwardIterate cap n).state.root z : ℝ) ≤
        (U.state.root (U.forwardAncestor cap n z) : ℝ) := by
  have ha := U.forwardWord_affine cap n z
  have hF := U.forwardWordOffset_le_rootUniform cap n z
  have hF0 := rootUniformWordOffset_nonneg (U.forwardWord cap n z)
  constructor <;> linarith only [ha, hF, hF0]

theorem forwardWordAtom_mul_sixteenPow_floor_le
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ) (z : (U.forwardIterate cap n).state.Label) :
    ndRootUniformWordAtom (U.forwardWord cap n z) *
      (16 : ℝ) ^ (U.forwardIterate cap n).floor ≤ (16 : ℝ) ^ U.floor := by
  induction n generalizing U cap with
  | zero => simp [forwardWord, forwardIterate, ndRootUniformWordAtom]
  | succ n ih =>
      let w := ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord
        (U.forwardFirstIncidence cap n z)
      have ht := ih (U := U.next (cap 0)) (cap := ndGeom2RootSideCapTail cap) z
      have hm := mul_le_mul_of_nonneg_left ht (rootUniformWordAtom_pos w).le
      have he := mul_le_mul_of_nonneg_left
        (U.next_wordAtom_mul_sixteenPow_le_one (cap 0) (U.forwardFirstIncidence cap n z))
        (by positivity : 0 ≤ (16 : ℝ) ^ U.floor)
      rw [forwardWord, rootUniformWordAtom_append]
      change _ ≤ (16 : ℝ) ^ U.floor
      have hp : (16 : ℝ) ^ (U.next (cap 0)).floor =
          (16 : ℝ) ^ U.floor * (16 : ℝ) ^ (U.floor / 100) := pow_add _ _ _
      rw [hp] at hm
      dsimp only [forwardIterate, w] at hm he ⊢
      nlinarith only [hm, he]

theorem threePow_mul_forwardWordAtom_le_rootUniform_edge
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n q : ℕ) (hq : q ≤ 2 * (U.forwardIterate cap n).floor)
    (z : (U.forwardIterate cap n).state.Label) :
    (3 : ℝ) ^ q * ndRootUniformWordAtom (U.forwardWord cap n z) ≤
      (16 : ℝ) ^ U.floor * (9 / 16 : ℝ) ^ (U.forwardIterate cap n).floor := by
  let b := (U.forwardIterate cap n).floor
  let W := ndRootUniformWordAtom (U.forwardWord cap n z)
  have hqR : (3 : ℝ) ^ q ≤ 9 ^ b := by
    calc
      _ ≤ (3 : ℝ) ^ (2 * b) := pow_le_pow_right₀ (by norm_num) hq
      _ = _ := by rw [pow_mul]; norm_num
  have ht := U.forwardWordAtom_mul_sixteenPow_floor_le cap n z
  calc
    _ ≤ (9 : ℝ) ^ b * W := mul_le_mul_of_nonneg_right hqR (rootUniformWordAtom_pos _).le
    _ ≤ (16 : ℝ) ^ U.floor * ((9 : ℝ) ^ b / 16 ^ b) := by
      have h := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (9 : ℝ) ^ b)
      rw [← mul_div_assoc]
      apply (le_div_iff₀ (by positivity : 0 < (16 : ℝ) ^ b)).2
      simpa only [W, b, mul_assoc, mul_left_comm, mul_comm] using h
    _ = _ := by rw [div_pow]

def forwardRootGroup
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ) (i : U.state.Label) (D A : ℕ) :
    Finset (U.forwardIterate cap n).state.Label := by
  classical
  letI := (U.forwardIterate cap n).state.labelFintype
  exact Finset.univ.filter fun z => U.forwardAncestor cap n z = i ∧
    (U.forwardWord cap n z).length = D ∧ Tao.taoTupleWeight (U.forwardWord cap n z) = A

def forwardRootGroupHistogram
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ) (i : U.state.Label) (D A q : ℕ) (y : ZMod (3 ^ q)) : ℝ := by
  classical
  exact ∑ z ∈ (U.forwardRootGroup cap n i D A).filter
    (fun z => ((U.forwardIterate cap n).state.root z : ZMod (3 ^ q)) = y),
      (U.forwardIterate cap n).state.outerWeight z

theorem threePow_mul_forwardRootGroupHistogram_le_rootUniform
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ) (i : U.state.Label) (D A q : ℕ) (y : ZMod (3 ^ q)) :
    (3 : ℝ) ^ q * U.forwardRootGroupHistogram cap n i D A q y ≤
      U.state.outerWeight i * ((2 : ℝ) ^ (U.floor + 1) +
        (3 : ℝ) ^ q * ((3 : ℝ) ^ D / (2 : ℝ) ^ A)) := by
  classical
  let V := U.forwardIterate cap n
  let Z := (U.forwardRootGroup cap n i D A).filter
    (fun z => (V.state.root z : ZMod (3 ^ q)) = y)
  let S := Z.image V.state.root
  let W : ℝ := (3 : ℝ) ^ D / (2 : ℝ) ^ A
  have hmem : ∀ z ∈ Z, U.forwardAncestor cap n z = i ∧
      (U.forwardWord cap n z).length = D ∧ Tao.taoTupleWeight (U.forwardWord cap n z) = A := by
    intro z hz
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
  have hword : ∀ z ∈ Z, ndRootUniformWordAtom (U.forwardWord cap n z) = W := by
    intro z hz
    simp only [ndRootUniformWordAtom, (hmem z hz).2.1, (hmem z hz).2.2, W]
  have hinj : (Z : Set V.state.Label).InjOn V.state.root := by
    intro z hz w hw hr
    exact U.forwardLabel_eq_of_ancestor_root_depth_eq cap n
      ((hmem z hz).1.trans (hmem w hw).1.symm) hr
      ((hmem z hz).2.1.trans (hmem w hw).2.1.symm)
  have hcard : S.card = Z.card := Finset.card_image_of_injOn hinj
  have hdiam : ∀ N ∈ S, ∀ M ∈ S, W * (N : ℝ) ≤ W * (M : ℝ) + (2 : ℝ) ^ (U.floor + 1) := by
    intro N hN M hM
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hN
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hM
    have hzB := U.forwardWord_weighted_source_band cap n z
    have hwB := U.forwardWord_weighted_source_band cap n w
    rw [(hmem z hz).1, hword z hz] at hzB
    rw [(hmem w hw).1, hword w hw] at hwB
    linarith only [hzB.2, hwB.1]
  have hres : ∀ N ∈ S, (N : ZMod (3 ^ q)) = y := by
    intro N hN
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hN
    exact (Finset.mem_filter.mp hz).2
  have hc := rootUniform_sameResidue_weighted_card_le S (by positivity : 0 < 3 ^ q) y
    (by positivity : 0 ≤ W) (by positivity : 0 ≤ (2 : ℝ) ^ (U.floor + 1)) hres hdiam
  rw [hcard] at hc
  have hsum : U.forwardRootGroupHistogram cap n i D A q y =
      U.state.outerWeight i * W * Z.card := by
    change (∑ z ∈ Z, V.state.outerWeight z) = _
    calc
      _ = ∑ _z ∈ Z, U.state.outerWeight i * W := by
        apply Finset.sum_congr rfl
        intro z hz
        rw [U.forwardWeight_eq_ownerWeight_mul_wordAtom cap n z, (hmem z hz).1, hword z hz]
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  rw [hsum]
  have h := mul_le_mul_of_nonneg_left hc (U.state.weight_nonneg i)
  simpa only [Nat.cast_pow, Nat.cast_ofNat, W, mul_assoc, mul_left_comm] using h

theorem threePow_mul_forwardRootGroupHistogram_le_rootUniform_edge
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ) (i : U.state.Label) (D A q : ℕ)
    (hq : q ≤ 2 * (U.forwardIterate cap n).floor) (y : ZMod (3 ^ q)) :
    (3 : ℝ) ^ q * U.forwardRootGroupHistogram cap n i D A q y ≤
      U.state.outerWeight i * ((2 : ℝ) ^ (U.floor + 1) +
        (16 : ℝ) ^ U.floor * (9 / 16 : ℝ) ^ (U.forwardIterate cap n).floor) := by
  classical
  by_cases hne : (U.forwardRootGroup cap n i D A).Nonempty
  · obtain ⟨z, hz⟩ := hne
    have hd := (Finset.mem_filter.mp hz).2
    have he := U.threePow_mul_forwardWordAtom_le_rootUniform_edge cap n q hq z
    simp only [ndRootUniformWordAtom, hd.2.1, hd.2.2] at he
    exact (U.threePow_mul_forwardRootGroupHistogram_le_rootUniform cap n i D A q y).trans
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) he) (U.state.weight_nonneg i))
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hne
    simp only [forwardRootGroupHistogram, hempty, Finset.filter_empty, Finset.sum_empty, mul_zero]
    exact mul_nonneg (U.state.weight_nonneg i) (by positivity)

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricRootUniformCoreCapacity
section
namespace Erdos1135.ND.PositiveDensity

open scoped BigOperators

noncomputable section

private theorem rootCore_twoPow_balanced_lt (a : ℕ) :
    2 ^ ndBalancedTotal a < 2 * 3 ^ a := by
  rcases a with _ | a
  · norm_num
  · have hthree : 1 < 3 ^ (a + 1) := Nat.one_lt_pow (by omega) (by norm_num)
    have hc : 0 < ndBalancedTotal (a + 1) := Nat.clog_pos (by norm_num) hthree
    have h := Nat.pow_pred_clog_lt_self 2 hthree
    change 2 ^ (ndBalancedTotal (a + 1)).pred < 3 ^ (a + 1) at h
    have hp : ndBalancedTotal (a + 1) = (ndBalancedTotal (a + 1)).pred + 1 :=
      (Nat.succ_pred_eq_of_pos hc).symm
    rw [hp, pow_succ]
    omega

theorem rootCore_balanced_add_reverse_le (a b : ℕ) :
    ndBalancedTotal a + ndBalancedTotal b ≤ ndBalancedTotal (a + b) + 1 := by
  have hpow : 2 ^ (ndBalancedTotal a + ndBalancedTotal b) <
      2 ^ (ndBalancedTotal (a + b) + 2) := by
    calc
      _ = 2 ^ ndBalancedTotal a * 2 ^ ndBalancedTotal b := pow_add _ _ _
      _ < (2 * 3 ^ a) * (2 * 3 ^ b) := by
        gcongr <;> exact rootCore_twoPow_balanced_lt _
      _ = 4 * 3 ^ (a + b) := by rw [pow_add]; ring
      _ ≤ 4 * 2 ^ ndBalancedTotal (a + b) :=
        Nat.mul_le_mul_left 4 (three_pow_le_two_pow_ndBalancedTotal _)
      _ = _ := by rw [pow_add]; ring
  have h := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow
  omega

theorem rootCore_selectedWord_total_band {b K : ℕ} {w : List ℕ+}
    (hw : w ∈ ndShiftedReferenceSelectedWords b (ndGeom2ShiftedWideSymmetricShiftRadius b) K) :
    2 * b + ndBalancedTotal w.length ≤ Tao.taoTupleWeight w + ndBalancedTotal b + 1 ∧
      Tao.taoTupleWeight w + ndBalancedTotal b ≤ 2 * b + ndBalancedTotal w.length + K + 1 := by
  have he := (mem_shiftedReferenceSelectedWords_iff b _ K w).mp hw
  have hh := he.1.2.1.2
  have ho := he.2
  simp only [ndGeom2ShiftedWideSymmetricHit, List.take_length,
    ndGeom2ShiftedWideSymmetricBoundedOvershoot] at hh ho
  rcases le_total b w.length with hd | hd
  · have ha := ndBalancedTotal_add_le b (w.length - b)
    have hr := rootCore_balanced_add_reverse_le b (w.length - b)
    rw [Nat.add_sub_of_le hd] at ha hr
    have hz : b - w.length = 0 := by omega
    simp only [hz, ndBalancedTotal_zero] at hh ho
    constructor <;> omega
  · have ha := ndBalancedTotal_add_le w.length (b - w.length)
    have hr := rootCore_balanced_add_reverse_le w.length (b - w.length)
    rw [Nat.add_sub_of_le hd] at ha hr
    have hz : w.length - b = 0 := by omega
    simp only [hz, ndBalancedTotal_zero] at hh ho
    constructor <;> omega

def ndRootCoreCapSum (cap : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => cap 0 + ndRootCoreCapSum (ndGeom2RootSideCapTail cap) n

def ndRootCorePairs (B M K n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc (B - M) (B + M)).biUnion fun D =>
    (Finset.Icc (2 * B + ndBalancedTotal D - (ndBalancedTotal B + 2 * n))
      (2 * B + ndBalancedTotal D + K + 2 * n - ndBalancedTotal B)).image fun A => (D, A)

theorem rootCorePairs_mem {B M K n D A : ℕ}
    (hdlo : B ≤ D + M) (hdhi : D ≤ B + M)
    (halo : 2 * B + ndBalancedTotal D ≤ A + ndBalancedTotal B + 2 * n)
    (hahi : A + ndBalancedTotal B ≤ 2 * B + ndBalancedTotal D + K + 2 * n) :
    (D, A) ∈ ndRootCorePairs B M K n := by
  apply Finset.mem_biUnion.mpr
  refine ⟨D, Finset.mem_Icc.mpr ⟨by omega, hdhi⟩, ?_⟩
  apply Finset.mem_image.mpr
  exact ⟨A, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩

theorem rootCorePairs_card_le (B M K n : ℕ) :
    (ndRootCorePairs B M K n).card ≤ (2 * M + 1) * (K + 4 * n + 1) := by
  have hB := ndBalancedTotal_le_two_mul B
  unfold ndRootCorePairs
  calc
    _ ≤ ∑ D ∈ Finset.Icc (B - M) (B + M),
        ((Finset.Icc (2 * B + ndBalancedTotal D - (ndBalancedTotal B + 2 * n))
          (2 * B + ndBalancedTotal D + K + 2 * n - ndBalancedTotal B)).image
            fun A => (D, A)).card := Finset.card_biUnion_le
    _ ≤ ∑ _D ∈ Finset.Icc (B - M) (B + M), (K + 4 * n + 1) := by
      apply Finset.sum_le_sum
      intro D _
      have h := Finset.card_image_le (s := Finset.Icc
        (2 * B + ndBalancedTotal D - (ndBalancedTotal B + 2 * n))
        (2 * B + ndBalancedTotal D + K + 2 * n - ndBalancedTotal B)) (f := fun A => (D, A))
      rw [Nat.card_Icc] at h
      omega
    _ = (Finset.Icc (B - M) (B + M)).card * (K + 4 * n + 1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by rw [Nat.card_Icc]; omega)

namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

def coreBaseSum (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => U.floor + (U.next (cap 0)).coreBaseSum (ndGeom2RootSideCapTail cap) n

def coreWidthSum (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (width : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => width U.floor + (U.next (cap 0)).coreWidthSum (ndGeom2RootSideCapTail cap) width n

def forwardCore (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (width : ℕ → ℕ) : (n : ℕ) → (U.forwardIterate cap n).state.Label → Prop
  | 0, _ => True
  | n + 1, z =>
      let d := ndGeom2PredictableRootSideUnitChildIncidenceDepth (U.forwardFirstIncidence cap n z)
      U.floor ≤ d + width U.floor ∧ d ≤ U.floor + width U.floor ∧
        (U.next (cap 0)).forwardCore (ndGeom2RootSideCapTail cap) width n z

theorem forwardCore_depth_band
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n : ℕ) (z : (U.forwardIterate cap n).state.Label)
    (hz : U.forwardCore cap width n z) :
    U.coreBaseSum cap n ≤ (U.forwardWord cap n z).length + U.coreWidthSum cap width n ∧
      (U.forwardWord cap n z).length ≤ U.coreBaseSum cap n + U.coreWidthSum cap width n := by
  induction n generalizing U cap with
  | zero => simp [coreBaseSum, coreWidthSum, forwardWord]
  | succ n ih =>
      have h := ih (U := U.next (cap 0)) (cap := ndGeom2RootSideCapTail cap) z hz.2.2
      simp only [forwardWord, List.length_append,
        coreBaseSum, coreWidthSum]
      erw [ndGeom2PredictableRootSideUnitChildIncidence_rootSideWord_length]
      have hl := hz.1
      have hu := hz.2.1
      constructor <;> omega

theorem forwardWord_total_band
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ) (z : (U.forwardIterate cap n).state.Label) :
    2 * U.coreBaseSum cap n + ndBalancedTotal (U.forwardWord cap n z).length ≤
        Tao.taoTupleWeight (U.forwardWord cap n z) + ndBalancedTotal (U.coreBaseSum cap n) + 2 * n ∧
      Tao.taoTupleWeight (U.forwardWord cap n z) + ndBalancedTotal (U.coreBaseSum cap n) ≤
        2 * U.coreBaseSum cap n + ndBalancedTotal (U.forwardWord cap n z).length +
          ndRootCoreCapSum cap n + 2 * n := by
  induction n generalizing U cap with
  | zero => simp [coreBaseSum, forwardWord, ndRootCoreCapSum]
  | succ n ih =>
      let iz := U.forwardFirstIncidence cap n z
      let w := ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord iz
      let v := (U.next (cap 0)).forwardWord (ndGeom2RootSideCapTail cap) n z
      let B := (U.next (cap 0)).coreBaseSum (ndGeom2RootSideCapTail cap) n
      have hw := rootCore_selectedWord_total_band (unitIncidenceSelectedWord iz).2.property
      have ht := ih (U := U.next (cap 0)) (cap := ndGeom2RootSideCapTail cap) z
      have hdlo := ndBalancedTotal_add_le w.length v.length
      have hdhi := rootCore_balanced_add_reverse_le w.length v.length
      have hblo := ndBalancedTotal_add_le U.floor B
      have hbhi := rootCore_balanced_add_reverse_le U.floor B
      change 2 * U.floor + ndBalancedTotal w.length ≤ Tao.taoTupleWeight w + ndBalancedTotal U.floor + 1 ∧
        Tao.taoTupleWeight w + ndBalancedTotal U.floor ≤ 2 * U.floor + ndBalancedTotal w.length + cap 0 + 1 at hw
      change 2 * B + ndBalancedTotal v.length ≤ Tao.taoTupleWeight v + ndBalancedTotal B + 2 * n ∧
        Tao.taoTupleWeight v + ndBalancedTotal B ≤ 2 * B + ndBalancedTotal v.length +
          ndRootCoreCapSum (ndGeom2RootSideCapTail cap) n + 2 * n at ht
      simp only [forwardWord, List.length_append, Tao.taoTupleWeight_append, coreBaseSum, ndRootCoreCapSum]
      change 2 * (U.floor + B) + ndBalancedTotal (w.length + v.length) ≤
          Tao.taoTupleWeight w + Tao.taoTupleWeight v + ndBalancedTotal (U.floor + B) + 2 * (n + 1) ∧
        Tao.taoTupleWeight w + Tao.taoTupleWeight v + ndBalancedTotal (U.floor + B) ≤
          2 * (U.floor + B) + ndBalancedTotal (w.length + v.length) +
            (cap 0 + ndRootCoreCapSum (ndGeom2RootSideCapTail cap) n) + 2 * (n + 1)
      constructor <;> omega

theorem forwardCore_pair_mem
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n : ℕ) (z : (U.forwardIterate cap n).state.Label)
    (hz : U.forwardCore cap width n z) :
    ((U.forwardWord cap n z).length, Tao.taoTupleWeight (U.forwardWord cap n z)) ∈
      ndRootCorePairs (U.coreBaseSum cap n) (U.coreWidthSum cap width n) (ndRootCoreCapSum cap n) n := by
  have hd := U.forwardCore_depth_band cap width n z hz
  have ha := U.forwardWord_total_band cap n z
  exact rootCorePairs_mem hd.1 hd.2 ha.1 ha.2

def forwardCoreHistogram
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n q : ℕ) (y : ZMod (3 ^ q)) : ℝ := by
  classical
  letI := (U.forwardIterate cap n).state.labelFintype
  exact ∑ z ∈ Finset.univ.filter (fun z => U.forwardCore cap width n z ∧
      ((U.forwardIterate cap n).state.root z : ZMod (3 ^ q)) = y),
    (U.forwardIterate cap n).state.outerWeight z

theorem forwardCoreHistogram_le_sum_groups
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n q : ℕ) (y : ZMod (3 ^ q)) :
    U.forwardCoreHistogram cap width n q y ≤
      letI := U.state.labelFintype;
      ∑ i, ∑ p ∈ ndRootCorePairs (U.coreBaseSum cap n)
        (U.coreWidthSum cap width n) (ndRootCoreCapSum cap n) n,
          U.forwardRootGroupHistogram cap n i p.1 p.2 q y := by
  classical
  let V := U.forwardIterate cap n
  let := V.state.labelFintype
  let := U.state.labelFintype
  let G := ndRootCorePairs (U.coreBaseSum cap n) (U.coreWidthSum cap width n) (ndRootCoreCapSum cap n) n
  let P := (Finset.univ : Finset U.state.Label).product G
  let S := Finset.univ.filter (fun z : V.state.Label => U.forwardCore cap width n z ∧
    (V.state.root z : ZMod (3 ^ q)) = y)
  let key := fun z : V.state.Label => (U.forwardAncestor cap n z,
    ((U.forwardWord cap n z).length, Tao.taoTupleWeight (U.forwardWord cap n z)))
  have hcover : ∀ z ∈ S, key z ∈ P := by
    intro z hz
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
      U.forwardCore_pair_mem cap width n z (Finset.mem_filter.mp hz).2.1⟩
  calc
    U.forwardCoreHistogram cap width n q y = ∑ z ∈ S, ∑ p ∈ P,
        if key z = p then V.state.outerWeight z else 0 := by
      apply Finset.sum_congr rfl
      intro z hz
      simp only [Finset.sum_ite_eq, hcover z hz, ite_true]
      rfl
    _ = ∑ p ∈ P, ∑ z ∈ S, if key z = p then V.state.outerWeight z else 0 :=
      Finset.sum_comm
    _ ≤ ∑ p ∈ P, U.forwardRootGroupHistogram cap n p.1 p.2.1 p.2.2 q y := by
      apply Finset.sum_le_sum
      intro p _
      rw [← Finset.sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro z hz
        obtain ⟨hzS, hk⟩ := Finset.mem_filter.mp hz
        have ha : U.forwardAncestor cap n z = p.1 := congrArg Prod.fst hk
        have hd : (U.forwardWord cap n z).length = p.2.1 := congrArg (fun x => x.2.1) hk
        have hA : Tao.taoTupleWeight (U.forwardWord cap n z) = p.2.2 := congrArg (fun x => x.2.2) hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hd, hA⟩,
          (Finset.mem_filter.mp hzS).2.2⟩
      · intro z _ _
        exact V.state.weight_nonneg z
    _ = _ := Finset.sum_product _ _ _

theorem threePow_mul_forwardCoreHistogram_le_rootUniform
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n q : ℕ) (hq : q ≤ 2 * (U.forwardIterate cap n).floor)
    (y : ZMod (3 ^ q)) :
    (3 : ℝ) ^ q * U.forwardCoreHistogram cap width n q y ≤
      U.denominator *
        (((2 * U.coreWidthSum cap width n + 1) * (ndRootCoreCapSum cap n + 4 * n + 1) : ℕ) : ℝ) *
          ((2 : ℝ) ^ (U.floor + 1) + (16 : ℝ) ^ U.floor *
            (9 / 16 : ℝ) ^ (U.forwardIterate cap n).floor) := by
  classical
  let := U.state.labelFintype
  let G := ndRootCorePairs (U.coreBaseSum cap n) (U.coreWidthSum cap width n) (ndRootCoreCapSum cap n) n
  let C := (2 : ℝ) ^ (U.floor + 1) + (16 : ℝ) ^ U.floor *
    (9 / 16 : ℝ) ^ (U.forwardIterate cap n).floor
  have hC : 0 ≤ C := by positivity
  have hD : 0 ≤ U.denominator := by
    change 0 ≤ ∑ i : U.state.Label, U.state.outerWeight i
    exact Finset.sum_nonneg fun i _ => U.state.weight_nonneg i
  calc
    _ ≤ ∑ i : U.state.Label, ∑ p ∈ G,
        (3 : ℝ) ^ q * U.forwardRootGroupHistogram cap n i p.1 p.2 q y := by
      simpa only [Finset.mul_sum] using mul_le_mul_of_nonneg_left
        (U.forwardCoreHistogram_le_sum_groups cap width n q y) (by positivity : 0 ≤ (3 : ℝ) ^ q)
    _ ≤ ∑ i : U.state.Label, ∑ _p ∈ G, U.state.outerWeight i * C := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro p _
      exact U.threePow_mul_forwardRootGroupHistogram_le_rootUniform_edge cap n i p.1 p.2 q hq y
    _ = U.denominator * (G.card : ℝ) * C := by
      change _ = (∑ i : U.state.Label, U.state.outerWeight i) * (G.card : ℝ) * C
      simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hC
      apply mul_le_mul_of_nonneg_left _ hD
      exact_mod_cast rootCorePairs_card_le (U.coreBaseSum cap n) (U.coreWidthSum cap width n)
        (ndRootCoreCapSum cap n) n

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricCoreStripRate
section
namespace Erdos1135.ND.PositiveDensity

open scoped BigOperators

noncomputable section

def ndRootCoreStripDepths (b m : ℕ) : Finset ℕ :=
  (ndGeom2ShiftedWideSymmetricCrossingSelectedDepths b).filter
    (fun s => b ≤ s + m ∧ s ≤ b + m)

def ndRootCoreStripCrossingProbability (b m : ℕ) : ℝ :=
  ∑ s ∈ ndRootCoreStripDepths b m,
    ndGeom2ShiftedWideSymmetricFirstCrossingAtMass b
      (ndGeom2ShiftedWideSymmetricShiftRadius b) s

def ndRootCoreStripBoundedCrossingProbability (b m K : ℕ) : ℝ :=
  ∑ s ∈ ndRootCoreStripDepths b m,
    ndGeom2ShiftedWideSymmetricFirstCrossingBoundedOvershootAtMass b
      (ndGeom2ShiftedWideSymmetricShiftRadius b) s K

theorem rootCore_early_hit_implies_abs_tail
    {b m s : ℕ} (hm : 16 ≤ m) (hsm : s + m ≤ b)
    {full : List ℕ+} (hlen : s ≤ full.length)
    (hh : ndGeom2ShiftedWideSymmetricHit b (ndGeom2ShiftedWideSymmetricShiftRadius b) s full) :
    (m : ℝ) / 3 < |Tao.taoGeom2CenteredListWeight (full.take s)| := by
  have hc := five_mul_ndBalancedTotal_le_eight_mul_add_five (b - s)
  have hs : s - b = 0 := by omega
  simp only [ndGeom2ShiftedWideSymmetricHit, hs, ndBalancedTotal_zero] at hh
  have hi : m + 6 * s < 3 * Tao.taoTupleWeight (full.take s) := by omega
  have hr : (m : ℝ) + 6 * (s : ℝ) < 3 * (Tao.taoTupleWeight (full.take s) : ℝ) := by
    exact_mod_cast hi
  have htake : (full.take s).length = s := by simp [List.length_take, Nat.min_eq_left hlen]
  apply lt_of_lt_of_le _ (le_abs_self _)
  unfold Tao.taoGeom2CenteredListWeight
  rw [htake]
  linarith only [hr]

theorem rootCore_late_miss_implies_abs_tail
    {b m : ℕ} (hm : 16 ≤ m) {full : List ℕ+} (hlen : b + m ≤ full.length)
    (hh : ¬ ndGeom2ShiftedWideSymmetricHit b (ndGeom2ShiftedWideSymmetricShiftRadius b) (b + m) full) :
    (m : ℝ) / 3 < |Tao.taoGeom2CenteredListWeight (full.take (b + m))| := by
  have hc := five_mul_ndBalancedTotal_le_eight_mul_add_five m
  simp only [ndGeom2ShiftedWideSymmetricHit, Nat.add_sub_cancel_left,
    Nat.sub_add_eq, Nat.sub_self, Nat.zero_sub, ndBalancedTotal_zero] at hh
  have hi : 3 * Tao.taoTupleWeight (full.take (b + m)) + m < 6 * (b + m) := by omega
  have hr : 3 * (Tao.taoTupleWeight (full.take (b + m)) : ℝ) + (m : ℝ) < 6 * ((b + m : ℕ) : ℝ) := by
    exact_mod_cast hi
  have htake : (full.take (b + m)).length = b + m := by simp [List.length_take, Nat.min_eq_left hlen]
  apply lt_of_lt_of_le _ (neg_le_abs _)
  unfold Tao.taoGeom2CenteredListWeight
  rw [htake]
  linarith only [hr]

private theorem rootCore_commonExponent_le
    {b m s : ℕ} (hb : 0 < b) (hm : 0 < m) (hmb : m ≤ b)
    (hs : 0 < s) (hsb : s ≤ 2 * b) :
    (m : ℝ) ^ 2 / (576 * (b : ℝ)) ≤
      min (((m : ℝ) / 3) ^ 2 / (32 * (s : ℝ))) (((m : ℝ) / 3) / 8) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmbR : (m : ℝ) ≤ b := by exact_mod_cast hmb
  have hsbR : (s : ℝ) ≤ 2 * b := by exact_mod_cast hsb
  apply le_min
  · apply (div_le_div_iff₀ (by positivity : 0 < 576 * (b : ℝ))
      (by positivity : 0 < 32 * (s : ℝ))).2
    have h := mul_le_mul_of_nonneg_left hsbR (sq_nonneg (m : ℝ))
    nlinarith only [h]
  · apply (div_le_iff₀ (by positivity : 0 < 576 * (b : ℝ))).2
    have h := mul_le_mul_of_nonneg_left hmbR hmR.le
    nlinarith only [h, mul_nonneg hmR.le hbR.le]

theorem rootCore_prefix_absTailMass_le
    {b m s : ℕ} (hb : 0 < b) (hm : 0 < m) (hmb : m ≤ b)
    (hs : 0 < s) (hsH : s ≤ ndGeom2ShiftedWideSymmetricHorizon b) :
    ((Tao.geom2PNatListPMF (ndGeom2ShiftedWideSymmetricHorizon b)).toOuterMeasure
      {full | (m : ℝ) / 3 < |Tao.taoGeom2CenteredListWeight (full.take s)|}).toReal ≤
      2 * Real.exp (-((m : ℝ) ^ 2 / (576 * (b : ℝ)))) := by
  change ((Tao.geom2PNatListPMF (ndGeom2ShiftedWideSymmetricHorizon b)).toOuterMeasure
    ((fun full => full.take s) ⁻¹' {w | (m : ℝ) / 3 < |Tao.taoGeom2CenteredListWeight w|})).toReal ≤ _
  rw [geom2PNatListPMF_take_event_outerMeasure_toReal hsH]
  have ht := Tao.geom2PNatListPMF_centeredWeight_absTail_le_min hs
    (by positivity : (0 : ℝ) < (m : ℝ) / 3)
  have hs2 : s ≤ 2 * b := by
    simp only [ndGeom2ShiftedWideSymmetricHorizon, ndGeom2ShiftedWideSymmetricWidth] at hsH
    omega
  exact ht.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (rootCore_commonExponent_le hb hm hmb hs hs2))) (by norm_num))

private def rootCoreTestDepths (b m : ℕ) : Finset ℕ :=
  insert (b + m) (Finset.Icc (ndGeom2ShiftedWideSymmetricLower b) (b - m))

private theorem rootCore_testDepth_bounds {b m s : ℕ}
    (hb : 200 ≤ b) (hm : m ≤ ndGeom2ShiftedWideSymmetricWidth b)
    (hs : s ∈ rootCoreTestDepths b m) : 0 < s ∧ s ≤ ndGeom2ShiftedWideSymmetricHorizon b := by
  rcases Finset.mem_insert.mp hs with rfl | hs
  · unfold ndGeom2ShiftedWideSymmetricHorizon
    constructor <;> omega
  · have hsB := Finset.mem_Icc.mp hs
    simp only [ndGeom2ShiftedWideSymmetricLower, ndGeom2ShiftedWideSymmetricHorizon,
      ndGeom2ShiftedWideSymmetricWidth] at hsB ⊢
    constructor <;> omega

private theorem rootCore_testDepth_card_le (b m : ℕ) :
    (rootCoreTestDepths b m).card ≤ 2 * b + 2 := by
  have h := Finset.card_insert_le (b + m) (Finset.Icc (ndGeom2ShiftedWideSymmetricLower b) (b - m))
  rw [Nat.card_Icc] at h
  dsimp [rootCoreTestDepths]
  omega

theorem rootCore_good_tests_imply_strip_firstCrossing
    {b m : ℕ} (hb : 200 ≤ b) (hm : 16 ≤ m) (hmw : m ≤ ndGeom2ShiftedWideSymmetricWidth b)
    {full : List ℕ+} (hlen : full.length = ndGeom2ShiftedWideSymmetricHorizon b)
    (hgood : ∀ s ∈ rootCoreTestDepths b m,
      |Tao.taoGeom2CenteredListWeight (full.take s)| ≤ (m : ℝ) / 3) :
    ∃ s ∈ ndRootCoreStripDepths b m,
      ndGeom2ShiftedWideSymmetricFirstCrossingAt b (ndGeom2ShiftedWideSymmetricShiftRadius b) s full := by
  classical
  let I := ndGeom2ShiftedWideSymmetricCrossingSelectedDepths b
  let Hit := ndGeom2ShiftedWideSymmetricCrossingEligibleHit b (ndGeom2ShiftedWideSymmetricShiftRadius b)
  have hmb : m ≤ b := hmw.trans (ndGeom2ShiftedWideSymmetricWidth_le_base b)
  have hnoEarly : ∀ s ∈ Finset.Icc (ndGeom2ShiftedWideSymmetricLower b) (b - m),
      ¬ndGeom2ShiftedWideSymmetricHit b (ndGeom2ShiftedWideSymmetricShiftRadius b) s full := by
    intro s hs hh
    have hsT : s ∈ rootCoreTestDepths b m := Finset.mem_insert_of_mem hs
    have hsH := (rootCore_testDepth_bounds hb hmw hsT).2
    have htail := rootCore_early_hit_implies_abs_tail hm (by have := (Finset.mem_Icc.mp hs).2; omega)
      (by omega : s ≤ full.length) hh
    exact (not_lt_of_ge (hgood s hsT)) htail
  have hlow : ¬ndGeom2ShiftedWideSymmetricHit b (ndGeom2ShiftedWideSymmetricShiftRadius b)
      (ndGeom2ShiftedWideSymmetricLower b) full := by
    apply hnoEarly
    apply Finset.mem_Icc.mpr
    unfold ndGeom2ShiftedWideSymmetricLower
    constructor <;> omega
  have hlate : ndGeom2ShiftedWideSymmetricHit b (ndGeom2ShiftedWideSymmetricShiftRadius b) (b + m) full := by
    by_contra hh
    have hsT : b + m ∈ rootCoreTestDepths b m := Finset.mem_insert_self _ _
    have hsH := (rootCore_testDepth_bounds hb hmw hsT).2
    have htail := rootCore_late_miss_implies_abs_tail hm (by omega : b + m ≤ full.length) hh
    exact (not_lt_of_ge (hgood (b + m) hsT)) htail
  have hlateI : b + m ∈ I := by
    apply Finset.mem_Icc.mpr
    unfold ndGeom2ShiftedWideSymmetricLower ndGeom2ShiftedWideSymmetricHorizon
    constructor <;> omega
  have hex : ∃ s, s ∈ I ∧ Hit s full := ⟨b + m, hlateI, hlow, hlate⟩
  let s := Nat.find hex
  have hs : s ∈ I ∧ Hit s full := Nat.find_spec hex
  have hsle : s ≤ b + m := Nat.find_min' hex ⟨hlateI, hlow, hlate⟩
  have hfirst : ndGeom2ShiftedWideSymmetricFirstCrossingAt b
      (ndGeom2ShiftedWideSymmetricShiftRadius b) s full := by
    refine ⟨hs.1, hs.2, ?_⟩
    intro j hj hjs hh
    exact Nat.find_min hex hjs ⟨hj, hh⟩
  have hsge : b ≤ s + m := by
    by_contra hh
    have hsB := Finset.mem_Icc.mp hs.1
    have he := hnoEarly s (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    exact he hs.2.2
  exact ⟨s, Finset.mem_filter.mpr ⟨hs.1, hsge, hsle⟩, hfirst⟩

private theorem rootCore_pmf_finite {Ω : Type*} (p : PMF Ω) (E : Set Ω) :
    p.toOuterMeasure E ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (by
    calc
      _ ≤ p.toOuterMeasure Set.univ := p.toOuterMeasure.mono (Set.subset_univ _)
      _ = 1 := (p.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _))

private theorem rootCore_mass_mono_support {Ω : Type*} (p : PMF Ω) {E F : Set Ω}
    (h : E ∩ p.support ⊆ F) : (p.toOuterMeasure E).toReal ≤ (p.toOuterMeasure F).toReal := by
  have heq : p.toOuterMeasure E = p.toOuterMeasure (E ∩ p.support) := by
    apply p.toOuterMeasure_apply_eq_of_inter_support_eq
    simp only [Set.inter_assoc, Set.inter_self]
  rw [heq]
  exact ENNReal.toReal_mono (rootCore_pmf_finite p F) (p.toOuterMeasure.mono h)

private theorem rootCore_mass_biUnion_le {Ω : Type*} (p : PMF Ω)
    (I : Finset ℕ) (E : ℕ → Set Ω) :
    (p.toOuterMeasure (⋃ s ∈ I, E s)).toReal ≤ ∑ s ∈ I, (p.toOuterMeasure (E s)).toReal := by
  have h := MeasureTheory.measure_biUnion_finset_le (μ := p.toOuterMeasure) I E
  have hfin : (∑ s ∈ I, p.toOuterMeasure (E s)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun s _ => rootCore_pmf_finite p (E s)
  have hr := ENNReal.toReal_mono hfin h
  simpa only [ENNReal.toReal_sum (fun s _ => rootCore_pmf_finite p (E s))] using hr

private theorem rootCore_one_sub_mass_le_compl {Ω : Type*} (p : PMF Ω) (E : Set Ω) :
    1 - (p.toOuterMeasure E).toReal ≤ (p.toOuterMeasure Eᶜ).toReal := by
  have h := MeasureTheory.measure_union_le (μ := p.toOuterMeasure) E Eᶜ
  have hr := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨rootCore_pmf_finite p E, rootCore_pmf_finite p Eᶜ⟩) h
  rw [Set.union_compl_self,
    (p.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _), ENNReal.toReal_one,
    ENNReal.toReal_add (rootCore_pmf_finite p E) (rootCore_pmf_finite p Eᶜ)] at hr
  linarith only [hr]

theorem one_sub_exp_le_rootCoreStripCrossingProbability
    {b m : ℕ} (hb : 200 ≤ b) (hm : 16 ≤ m) (hmw : m ≤ ndGeom2ShiftedWideSymmetricWidth b) :
    1 - (4 * (b : ℝ) + 4) * Real.exp (-((m : ℝ) ^ 2 / (576 * (b : ℝ)))) ≤
      ndRootCoreStripCrossingProbability b m := by
  classical
  let p := Tao.geom2PNatListPMF (ndGeom2ShiftedWideSymmetricHorizon b)
  let E := fun s => {full : List ℕ+ | (m : ℝ) / 3 < |Tao.taoGeom2CenteredListWeight (full.take s)|}
  let bad := ⋃ s ∈ rootCoreTestDepths b m, E s
  let F := fun s => {full : List ℕ+ | ndGeom2ShiftedWideSymmetricFirstCrossingAt b
    (ndGeom2ShiftedWideSymmetricShiftRadius b) s full}
  let e := Real.exp (-((m : ℝ) ^ 2 / (576 * (b : ℝ))))
  have hmb : m ≤ b := hmw.trans (ndGeom2ShiftedWideSymmetricWidth_le_base b)
  have hbad : (p.toOuterMeasure bad).toReal ≤ (4 * (b : ℝ) + 4) * e := by
    calc
      _ ≤ ∑ s ∈ rootCoreTestDepths b m, (p.toOuterMeasure (E s)).toReal :=
        rootCore_mass_biUnion_le p _ E
      _ ≤ ∑ _s ∈ rootCoreTestDepths b m, 2 * e := by
        apply Finset.sum_le_sum
        intro s hs
        have hsB := rootCore_testDepth_bounds hb hmw hs
        exact rootCore_prefix_absTailMass_le (by omega) (by omega) hmb hsB.1 hsB.2
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        have hc : ((rootCoreTestDepths b m).card : ℝ) ≤ 2 * (b : ℝ) + 2 := by
          exact_mod_cast rootCore_testDepth_card_le b m
        have h := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2 * e)
        nlinarith only [h]
  have hgood : (p.toOuterMeasure badᶜ).toReal ≤ ndRootCoreStripCrossingProbability b m := by
    have hsub : badᶜ ∩ p.support ⊆ ⋃ s ∈ ndRootCoreStripDepths b m, F s := by
      intro full hf
      have hlen := Tao.geom2PNatListPMF_support_length_eq hf.2
      have ht : ∀ s ∈ rootCoreTestDepths b m,
          |Tao.taoGeom2CenteredListWeight (full.take s)| ≤ (m : ℝ) / 3 := by
        intro s hs
        apply le_of_not_gt
        intro hbad
        exact hf.1 (Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hs, hbad⟩⟩)
      obtain ⟨s, hs, hfirst⟩ := rootCore_good_tests_imply_strip_firstCrossing hb hm hmw hlen ht
      exact Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hs, hfirst⟩⟩
    calc
      _ ≤ (p.toOuterMeasure (⋃ s ∈ ndRootCoreStripDepths b m, F s)).toReal :=
        rootCore_mass_mono_support p hsub
      _ ≤ ∑ s ∈ ndRootCoreStripDepths b m, (p.toOuterMeasure (F s)).toReal :=
        rootCore_mass_biUnion_le p _ F
      _ = ndRootCoreStripCrossingProbability b m := by
        apply Finset.sum_congr rfl
        intro s hs
        exact (ndGeom2ShiftedWideSymmetricFirstCrossingAtMass_eq_horizonMass
          (a := ndGeom2ShiftedWideSymmetricShiftRadius b) (Finset.mem_filter.mp hs).1).symm
  have hcompl := rootCore_one_sub_mass_le_compl p bad
  dsimp only [e] at hbad
  linarith only [hbad, hcompl, hgood]

theorem rootCoreStripCrossingProbability_le_one (b m : ℕ) :
    ndRootCoreStripCrossingProbability b m ≤ 1 := by
  have hs : ndRootCoreStripCrossingProbability b m ≤
      ndGeom2ShiftedWideSymmetricCrossingProbability b (ndGeom2ShiftedWideSymmetricShiftRadius b) := by
    rw [← sum_firstCrossingAtMass_eq_shiftedWideSymmetricCrossingProbability]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => ENNReal.toReal_nonneg)
  have hp : ndGeom2ShiftedWideSymmetricCrossingProbability b (ndGeom2ShiftedWideSymmetricShiftRadius b) ≤ 1 := by
    let p := Tao.geom2PNatListPMF (ndGeom2ShiftedWideSymmetricHorizon b)
    have h : p.toOuterMeasure Set.univ = 1 :=
      (p.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _)
    rw [← ENNReal.toReal_one, ← h]
    exact ENNReal.toReal_mono (rootCore_pmf_finite p Set.univ)
      (p.toOuterMeasure.mono (Set.subset_univ _))
  exact hs.trans hp

theorem rootCoreStripBoundedCrossingProbability_eq (b m K : ℕ) :
    ndRootCoreStripBoundedCrossingProbability b m K =
      (1 - (1 / 2 : ℝ) ^ (K + 1)) * ndRootCoreStripCrossingProbability b m := by
  unfold ndRootCoreStripBoundedCrossingProbability ndRootCoreStripCrossingProbability
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  exact ndGeom2ShiftedWideSymmetricFirstCrossingBoundedOvershootAtMass_eq
    (Finset.mem_filter.mp hs).1

theorem one_sub_exp_sub_tail_le_rootCoreStripBoundedCrossingProbability
    {b m K : ℕ} (hb : 200 ≤ b) (hm : 16 ≤ m) (hmw : m ≤ ndGeom2ShiftedWideSymmetricWidth b) :
    1 - (4 * (b : ℝ) + 4) * Real.exp (-((m : ℝ) ^ 2 / (576 * (b : ℝ)))) -
        (1 / 2 : ℝ) ^ (K + 1) ≤ ndRootCoreStripBoundedCrossingProbability b m K := by
  rw [rootCoreStripBoundedCrossingProbability_eq]
  have hr := one_sub_exp_le_rootCoreStripCrossingProbability hb hm hmw
  have ht := mul_le_mul_of_nonneg_left (rootCoreStripCrossingProbability_le_one b m)
    (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (K + 1))
  nlinarith only [hr, ht]

private theorem rootCore_balanced_lt_twice {t : ℕ} (ht : 3 ≤ t) :
    ndBalancedTotal t < 2 * t := by
  have hpow : 2 * 3 ^ t ≤ 4 ^ t := by
    induction t, ht using Nat.le_induction with
    | base => norm_num
    | succ t _ ih =>
        rw [pow_succ, pow_succ]
        calc
          _ = 3 * (2 * 3 ^ t) := by ring
          _ ≤ 3 * 4 ^ t := Nat.mul_le_mul_left 3 ih
          _ ≤ _ := by omega
  have hx : 3 ^ t ≤ 2 ^ (2 * t - 1) := by
    have he : 4 ^ t = 2 * 2 ^ (2 * t - 1) := by
      have he : 2 * t = (2 * t - 1) + 1 := by omega
      calc
        _ = 2 ^ (2 * t) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, pow_mul]
        _ = 2 ^ ((2 * t - 1) + 1) := congrArg (fun n : ℕ => 2 ^ n) he
        _ = _ := by rw [pow_succ]; ring
    rw [he] at hpow
    omega
  have hc : ndBalancedTotal t ≤ 2 * t - 1 := Nat.clog_le_of_le_pow hx
  omega

private theorem rootCore_replicate_two_weight (n : ℕ) :
    Tao.taoTupleWeight (List.replicate n (2 : ℕ+)) = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.replicate_succ, Tao.taoTupleWeight_cons, ih]
      norm_num
      omega

theorem rootCore_allTwo_firstCrossing {b : ℕ} (hb : 9 ≤ b) :
    ndGeom2ShiftedWideSymmetricFirstCrossingAt b (ndGeom2ShiftedWideSymmetricShiftRadius b)
      (b - 2) (List.replicate (b - 2) (2 : ℕ+)) := by
  let w := List.replicate (b - 2) (2 : ℕ+)
  have hwidth : 3 ≤ ndGeom2ShiftedWideSymmetricWidth b := by
    unfold ndGeom2ShiftedWideSymmetricWidth
    omega
  have hmiss : ∀ s < b - 2,
      ¬ndGeom2ShiftedWideSymmetricHit b (ndGeom2ShiftedWideSymmetricShiftRadius b) s w := by
    intro s hs hh
    have ht : 3 ≤ b - s := by omega
    have hc := rootCore_balanced_lt_twice ht
    have hw : Tao.taoTupleWeight (w.take s) = 2 * s := by
      dsimp only [w]
      rw [List.take_replicate, Nat.min_eq_left (by omega : s ≤ b - 2), rootCore_replicate_two_weight]
    simp only [ndGeom2ShiftedWideSymmetricHit, Nat.sub_eq_zero_of_le (by omega : s ≤ b),
      ndBalancedTotal_zero, hw] at hh
    omega
  have hlow : ¬ndGeom2ShiftedWideSymmetricHit b (ndGeom2ShiftedWideSymmetricShiftRadius b)
      (ndGeom2ShiftedWideSymmetricLower b) w := by
    apply hmiss
    unfold ndGeom2ShiftedWideSymmetricLower
    have := ndGeom2ShiftedWideSymmetricWidth_le_base b
    omega
  have hhit : ndGeom2ShiftedWideSymmetricHit b (ndGeom2ShiftedWideSymmetricShiftRadius b) (b - 2) w := by
    have hbsub : b - (b - 2) = 2 := by omega
    have hw : Tao.taoTupleWeight (w.take (b - 2)) = 2 * (b - 2) := by
      dsimp only [w]
      rw [List.take_replicate, Nat.min_self, rootCore_replicate_two_weight]
    simp only [ndGeom2ShiftedWideSymmetricHit, Nat.sub_eq_zero_of_le (Nat.sub_le b 2),
      ndBalancedTotal_zero, hw, hbsub]
    have hc : ndBalancedTotal 2 = 4 := by norm_num [ndBalancedTotal, Nat.clog]
    rw [hc]
    omega
  refine ⟨?_, ⟨hlow, hhit⟩, ?_⟩
  · apply Finset.mem_Icc.mpr
    unfold ndGeom2ShiftedWideSymmetricLower ndGeom2ShiftedWideSymmetricHorizon
    have := ndGeom2ShiftedWideSymmetricWidth_le_base b
    constructor <;> omega
  · intro s _ hs hhit
    exact hmiss s hs hhit.2

theorem rootCoreStripCrossingProbability_pos {b m : ℕ} (hb : 9 ≤ b) (hm : 2 ≤ m) :
    0 < ndRootCoreStripCrossingProbability b m := by
  let w := List.replicate (b - 2) (2 : ℕ+)
  let p := Tao.geom2PNatListPMF (b - 2)
  have he := rootCore_allTwo_firstCrossing hb
  have hs : b - 2 ∈ ndRootCoreStripDepths b m :=
    Finset.mem_filter.mpr ⟨he.1, by omega, by omega⟩
  have hmass : 0 < ndGeom2ShiftedWideSymmetricFirstCrossingAtMass b
      (ndGeom2ShiftedWideSymmetricShiftRadius b) (b - 2) := by
    have ha : 0 < (p w).toReal := by
      have h := referencePrefix_atom_eq w
      have hw : w.length = b - 2 := List.length_replicate ..
      rw [hw] at h
      change 0 < (Tao.geom2PNatListPMF (b - 2) w).toReal
      rw [h]
      positivity
    have hm : (p.toOuterMeasure {w}).toReal ≤
        ndGeom2ShiftedWideSymmetricFirstCrossingAtMass b
          (ndGeom2ShiftedWideSymmetricShiftRadius b) (b - 2) := by
      apply rootCore_mass_mono_support p
      intro v hv
      have hvw : v = w := Set.mem_singleton_iff.mp hv.1
      simpa only [hvw] using! he
    rw [p.toOuterMeasure_apply_singleton] at hm
    exact ha.trans_le hm
  exact hmass.trans_le (Finset.single_le_sum
    (f := fun s => ndGeom2ShiftedWideSymmetricFirstCrossingAtMass b
      (ndGeom2ShiftedWideSymmetricShiftRadius b) s) (fun _ _ => ENNReal.toReal_nonneg) hs)

theorem rootCoreStripBoundedCrossingProbability_pos {b m K : ℕ} (hb : 9 ≤ b) (hm : 2 ≤ m) :
    0 < ndRootCoreStripBoundedCrossingProbability b m K := by
  rw [rootCoreStripBoundedCrossingProbability_eq]
  apply mul_pos _ (rootCoreStripCrossingProbability_pos hb hm)
  apply sub_pos.mpr
  exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)

def ndRootCoreSelectedWords (b m K : ℕ) : Finset (List ℕ+) :=
  (ndShiftedReferenceSelectedWords b (ndGeom2ShiftedWideSymmetricShiftRadius b) K).filter
    fun w => b ≤ w.length + m ∧ w.length ≤ b + m

theorem mem_rootCoreSelectedWords_iff (b m K : ℕ) (w : List ℕ+) :
    w ∈ ndRootCoreSelectedWords b m K ↔
      ndGeom2ShiftedWideSymmetricFirstCrossingBoundedOvershootAt b
        (ndGeom2ShiftedWideSymmetricShiftRadius b) w.length K w ∧
      b ≤ w.length + m ∧ w.length ≤ b + m := by
  simp only [ndRootCoreSelectedWords, Finset.mem_filter, mem_shiftedReferenceSelectedWords_iff]

theorem rootCore_rejectedMass_eq_one_sub_probability
    (b m K q : ℕ) (hq : ndGeom2ShiftedWideSymmetricHorizon b ≤ q) :
    Tao.taoGatedRejectedMass (Tao.geom2PNatListPMF q)
        (fun full => ∃ i : ndRootCoreSelectedWords b m K,
          full.take i.val.length = i.val) (Tao.taoSection7OffsetZMod q) =
      1 - ndRootCoreStripBoundedCrossingProbability b m K := by
  classical
  let p := Tao.geom2PNatListPMF q
  let I := ndRootCoreStripDepths b m
  let a := ndGeom2ShiftedWideSymmetricShiftRadius b
  let E : List ℕ+ → Prop := fun full => ∃ i : ndRootCoreSelectedWords b m K,
    full.take i.val.length = i.val
  let G : ℕ → List ℕ+ → Prop := fun s full => (full.take s).length = s ∧
    ndGeom2ShiftedWideSymmetricFirstCrossingBoundedOvershootAt b a s K (full.take s)
  have hgate : {full | E full} = ⋃ s ∈ I, {full | G s full} := by
    ext full
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      have he := (mem_rootCoreSelectedWords_iff b m K i.val).mp i.property
      refine ⟨i.val.length, Finset.mem_filter.mpr ⟨he.1.1.1, he.2⟩, ?_⟩
      change (full.take i.val.length).length = i.val.length ∧ _
      rw [hi]
      exact ⟨rfl, he.1⟩
    · rintro ⟨s, hs, hl, he⟩
      have hstrip := (Finset.mem_filter.mp hs).2
      have hw : full.take s ∈ ndRootCoreSelectedWords b m K := by
        rw [mem_rootCoreSelectedWords_iff, hl]
        exact ⟨he, hstrip⟩
      exact ⟨⟨full.take s, hw⟩, by simp only [hl]⟩
  have hdis : Set.PairwiseDisjoint (I : Set ℕ) (fun s => {full | G s full}) := by
    intro s _ t _ hne
    change Disjoint {full | G s full} {full | G t full}
    rw [Set.disjoint_left]
    intro full hs ht
    have hs' := (ndFiniteFirstShiftedWideSymmetricCrossing_take_iff b a s full).mp hs.2.1
    have ht' := (ndFiniteFirstShiftedWideSymmetricCrossing_take_iff b a t full).mp ht.2.1
    rcases lt_or_gt_of_ne hne with hst | hts
    · exact ht'.2.2 _ hs'.1 hst hs'.2.1
    · exact hs'.2.2 _ ht'.1 hts ht'.2.1
  have hmass (s : ℕ) (hs : s ∈ I) :
      (p.toOuterMeasure {full | G s full}).toReal =
        ndGeom2ShiftedWideSymmetricFirstCrossingBoundedOvershootAtMass b a s K := by
    have hsq : s ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2.trans hq
    let J : Set (List ℕ+) := {w | w.length = s ∧
      ndGeom2ShiftedWideSymmetricFirstCrossingBoundedOvershootAt b a s K w}
    change (p.toOuterMeasure ((fun full => full.take s) ⁻¹' J)).toReal = _
    rw [geom2PNatListPMF_take_event_outerMeasure_toReal hsq J]
    unfold ndGeom2ShiftedWideSymmetricFirstCrossingBoundedOvershootAtMass
    congr 1
    apply (Tao.geom2PNatListPMF s).toOuterMeasure_apply_eq_of_inter_support_eq
    ext w
    constructor
    · rintro ⟨⟨_, he⟩, hp⟩
      exact ⟨he, hp⟩
    · rintro ⟨he, hp⟩
      exact ⟨⟨Tao.geom2PNatListPMF_support_length_eq hp, he⟩, hp⟩
  have hprob : (p.toOuterMeasure {full | E full}).toReal =
      ndRootCoreStripBoundedCrossingProbability b m K := by
    rw [hgate, Tao.taoPMFToOuterMeasure_biUnion_finset_eq_sum p I _ hdis,
      ENNReal.toReal_sum (fun s _ => rootCore_pmf_finite p {full | G s full})]
    exact Finset.sum_congr rfl hmass
  have htotal := Tao.taoGatedSubmass_sum_add_rejected_eq_one p E (Tao.taoSection7OffsetZMod q)
  rw [sum_taoGatedSubmass_eq_sourceEventProbability p E (Tao.taoSection7OffsetZMod q), hprob] at htotal
  change Tao.taoGatedRejectedMass p E (Tao.taoSection7OffsetZMod q) = _
  linarith only [htotal]

theorem rootCore_rejectedMass_le_exp_add_tail
    {b m K q : ℕ} (hb : 200 ≤ b) (hm : 16 ≤ m) (hmw : m ≤ ndGeom2ShiftedWideSymmetricWidth b)
    (hq : ndGeom2ShiftedWideSymmetricHorizon b ≤ q) :
    Tao.taoGatedRejectedMass (Tao.geom2PNatListPMF q)
        (fun full => ∃ i : ndRootCoreSelectedWords b m K,
          full.take i.val.length = i.val) (Tao.taoSection7OffsetZMod q) ≤
      (4 * (b : ℝ) + 4) * Real.exp (-((m : ℝ) ^ 2 / (576 * (b : ℝ)))) +
        (1 / 2 : ℝ) ^ (K + 1) := by
  rw [rootCore_rejectedMass_eq_one_sub_probability b m K q hq]
  have h := one_sub_exp_sub_tail_le_rootCoreStripBoundedCrossingProbability (K := K) hb hm hmw
  linarith only [h]

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.SuccessfulRootTernaryResidueCoverage
section
namespace Erdos1135.ND.PositiveDensity

theorem ndCollapseSource_add (m n : ℕ) :
    ndA5PreviousPhysicalCollapseSource (m + n) =
      ndA5PreviousPhysicalCollapseSource m + 4 ^ m * ndA5PreviousPhysicalCollapseSource n := by
  have ha := three_mul_ndA5PreviousPhysicalCollapseSource_add_one (m + n)
  have hm := three_mul_ndA5PreviousPhysicalCollapseSource_add_one m
  have hn := three_mul_ndA5PreviousPhysicalCollapseSource_add_one n
  rw [pow_add, ← hm, ← hn] at ha
  nlinarith

theorem threePow_succ_dvd_fourPow_sub_one_iff (q n : ℕ) :
    3 ^ (q + 1) ∣ 4 ^ n - 1 ↔ 3 ^ q ∣ n := by
  rw [pow_dvd_iff_le_emultiplicity, pow_dvd_iff_le_emultiplicity]
  have h := Nat.emultiplicity_pow_sub_pow
    (p := 3) (x := 4) (y := 1)
    (by norm_num : Nat.Prime 3) (by norm_num : Odd 3)
    (by norm_num : 3 ∣ 4 - 1) (by norm_num : ¬ 3 ∣ 4) n
  simp only [one_pow] at h
  rw [h]
  norm_num [Nat.Prime.emultiplicity_self (by norm_num : Nat.Prime 3)]
  rw [add_comm (1 : ENat), ENat.add_le_add_iff_right (by simp)]

theorem threePow_dvd_collapseSource_iff (q n : ℕ) :
    3 ^ q ∣ ndA5PreviousPhysicalCollapseSource n ↔ 3 ^ q ∣ n := by
  have h := three_mul_ndA5PreviousPhysicalCollapseSource_add_one n
  have he : 4 ^ n - 1 = 3 * ndA5PreviousPhysicalCollapseSource n := by omega
  have hl := threePow_succ_dvd_fourPow_sub_one_iff q n
  rw [he, pow_succ, Nat.mul_comm (3 ^ q) 3,
    Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 3)] at hl
  exact hl

theorem ndCollapseSource_modEq_of_add_iff (q m n : ℕ) :
    Nat.ModEq (3 ^ q) (ndA5PreviousPhysicalCollapseSource m)
      (ndA5PreviousPhysicalCollapseSource (m + n)) ↔ 3 ^ q ∣ n := by
  rw [ndCollapseSource_add, Nat.left_modEq_add_iff]
  have hc : Nat.Coprime (3 ^ q) (4 ^ m) := by
    exact (show Nat.Coprime 3 4 by norm_num).pow q m
  rw [hc.dvd_mul_left, threePow_dvd_collapseSource_iff]

theorem ndCollapseSource_residue_injective (q : ℕ) :
    Function.Injective (fun m : Fin (3 ^ q) =>
      (⟨ndA5PreviousPhysicalCollapseSource m % 3 ^ q,
        Nat.mod_lt _ (by positivity)⟩ : Fin (3 ^ q))) := by
  intro m n he
  apply Fin.ext
  have heq : Nat.ModEq (3 ^ q) (ndA5PreviousPhysicalCollapseSource m)
      (ndA5PreviousPhysicalCollapseSource n) := congrArg Fin.val he
  suffices h : ∀ (a b : Fin (3 ^ q)), a ≤ b →
      Nat.ModEq (3 ^ q) (ndA5PreviousPhysicalCollapseSource a)
        (ndA5PreviousPhysicalCollapseSource b) → (a : ℕ) = b by
    rcases le_total m n with hmn | hnm
    · exact h m n hmn heq
    · exact (h n m hnm heq.symm).symm
  intro a b hab hmod
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show (a : ℕ) ≤ b from hab)
  rw [hd] at hmod
  have hdiv := (ndCollapseSource_modEq_of_add_iff q a d).mp hmod
  have hdlt : d < 3 ^ q := by have h := b.isLt; omega
  have hz : d = 0 := Nat.eq_zero_of_dvd_of_lt hdiv hdlt
  omega

theorem ndCollapseSource_residue_surjective (q : ℕ) :
    Function.Surjective (fun m : Fin (3 ^ q) =>
      (⟨ndA5PreviousPhysicalCollapseSource m % 3 ^ q,
        Nat.mod_lt _ (by positivity)⟩ : Fin (3 ^ q))) :=
  Finite.surjective_of_injective (ndCollapseSource_residue_injective q)

end Erdos1135.ND.PositiveDensity
end
