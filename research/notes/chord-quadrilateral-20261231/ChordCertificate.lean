import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# A finite family of supporting half-planes for the chord problem

This file proves reductions only. The sharp area inequality is a proposition
here. No upstream proof is assumed in the equivalences.
-/

noncomputable section
open MeasureTheory
open scoped Classical EuclideanSpace ENNReal
namespace ChordCertificate

abbrev Plane := EuclideanSpace ℝ (Fin 2)

-- Exact prepare payload for L-arxiv-problems-chord-quadrilateral.
def Frozen : Prop := by
  classical
  exact
    let P := EuclideanSpace ℝ (Fin 2)
    ∀ S : Finset P, 3 ≤ S.card → (∀ p ∈ S, p ∉ convexHull ℝ (↑(S.erase p) : Set P)) →
    ∃ (n : Fin 4 → P) (b : Fin 4 → ℝ),
    (∀ i, n i ≠ 0 ∧ ∃ p ∈ S, ∃ r ∈ S, p ≠ r ∧ inner ℝ (n i) (p-r) = 0) ∧
    convexHull ℝ (↑S : Set P) ⊆ {x | ∀ i, inner ℝ (n i) x ≤ b i} ∧
    MeasureTheory.volume {x : P | ∀ i, inner ℝ (n i) x ≤ b i} ≤ ENNReal.ofReal (3 / Real.sqrt 5) * MeasureTheory.volume (convexHull ℝ (↑S : Set P))

-- Universal closure of the signature of Chris Heddon's chord_conjecture
-- (VighChord/R0Final/Resolution.lean, revision linked in the accompanying note).
def Polygon (S : Finset Plane) : Prop :=
  ∀ p ∈ S, p ∉ convexHull ℝ (↑(S.erase p) : Set Plane)

def Bound (S : Finset Plane) (c : ℝ≥0∞) : Prop :=
  ∃ (n : Fin 4 → Plane) (b : Fin 4 → ℝ),
    (∀ i, n i ≠ 0 ∧ ∃ p ∈ S, ∃ r ∈ S, p ≠ r ∧ inner ℝ (n i) (p - r) = 0) ∧
    convexHull ℝ (↑S : Set Plane) ⊆ {x | ∀ i, inner ℝ (n i) x ≤ b i} ∧
    volume {x : Plane | ∀ i, inner ℝ (n i) x ≤ b i} ≤
      c * volume (convexHull ℝ (↑S : Set Plane))

def sharp : ℝ≥0∞ := ENNReal.ofReal (3 / Real.sqrt 5)

theorem signature :
    Frozen ↔ ∀ S : Finset Plane, 3 ≤ S.card → Polygon S → Bound S sharp := Iff.rfl

def orient : Orientation ℝ Plane (Fin 2) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation

variable {S : Finset Plane}

abbrev Dir (S : Finset Plane) := {z : ↥S × ↥S // z.1 ≠ z.2}

def edge (d : Dir S) : Plane := d.val.1.val - d.val.2.val

def normal (d : Dir S) : Plane := orient.rightAngleRotation (edge d)

theorem edge_ne (d : Dir S) : edge d ≠ 0 :=
  sub_ne_zero.mpr fun h => d.property (Subtype.ext h)

theorem normal_ne (d : Dir S) : normal d ≠ 0 := by
  intro h
  apply edge_ne d
  apply orient.rightAngleRotation.injective
  rw [map_zero]
  exact h

theorem normal_chord (d : Dir S) :
    ∃ p ∈ S, ∃ r ∈ S, p ≠ r ∧ inner ℝ (normal d) (p - r) = 0 :=
  ⟨_, d.val.1.property, _, d.val.2.property, sub_ne_zero.mp (edge_ne d),
    orient.inner_rightAngleRotation_self (edge d)⟩

/-- Reverse the endpoints if necessary. This also deals with negative
multiples of the original normal without adding a sign to the certificate. -/
theorem directed (n : Plane) (hn : n ≠ 0)
    (h : ∃ p ∈ S, ∃ r ∈ S, p ≠ r ∧ inner ℝ n (p - r) = 0) :
    ∃ d : Dir S, ∀ x y : Plane,
      inner ℝ (normal d) x ≤ inner ℝ (normal d) y ↔ inner ℝ n x ≤ inner ℝ n y := by
  obtain ⟨p, hp, r, hr, hpr, ho⟩ := h
  rw [real_inner_comm] at ho
  have hpos : 0 < ‖p - r‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hpr)) _
  have hnz : orient.areaForm (p - r) n ≠ 0 := by
    intro hz
    have he := orient.inner_mul_inner_add_areaForm_mul_areaForm (p - r) n n
    rw [ho, hz, zero_mul, add_zero] at he
    exact (mul_ne_zero hpos.ne' (mt inner_self_eq_zero.mp hn)) he.symm
  have ex : ∃ d : Dir S, inner ℝ (edge d) n = 0 ∧ 0 < orient.areaForm (edge d) n := by
    rcases lt_or_gt_of_ne hnz with ht | ht
    · refine ⟨⟨(⟨r, hr⟩, ⟨p, hp⟩), fun e => hpr (congrArg Subtype.val e.symm)⟩, ?_⟩
      change inner ℝ (r - p) n = 0 ∧ 0 < orient.areaForm (r - p) n
      rw [← neg_sub, inner_neg_left, ho, neg_zero, map_neg, LinearMap.neg_apply]
      exact ⟨rfl, neg_pos.mpr ht⟩
    · exact ⟨⟨(⟨p, hp⟩, ⟨r, hr⟩), fun e => hpr (congrArg Subtype.val e)⟩, ho, ht⟩
  obtain ⟨d, hdn, hd⟩ := ex
  refine ⟨d, fun x y => ?_⟩
  have scale (z : Plane) :
      orient.areaForm (edge d) n * inner ℝ (normal d) z =
        ‖edge d‖ ^ 2 * inner ℝ n z := by
    rw [normal, orient.inner_rightAngleRotation_left]
    simpa only [hdn, zero_mul, zero_add] using
      orient.inner_mul_inner_add_areaForm_mul_areaForm (edge d) n z
  have hsq : 0 < ‖edge d‖ ^ 2 := pow_pos (norm_pos_iff.mpr (edge_ne d)) _
  rw [← mul_le_mul_iff_right₀ hd, scale, scale, mul_le_mul_iff_right₀ hsq]

/-- Choose a contact point, with no general-position assumption or tie rule. -/
theorem has_contact (d : Dir S) :
    ∃ p ∈ S, ∀ x ∈ S, inner ℝ (normal d) x ≤ inner ℝ (normal d) p :=
  S.exists_max_image (fun x => inner ℝ (normal d) x) ⟨_, d.val.1.property⟩

def contact (d : Dir S) : Plane := (has_contact d).choose

theorem contact_mem (d : Dir S) : contact d ∈ S := (has_contact d).choose_spec.1

def offset (d : Dir S) : ℝ := inner ℝ (normal d) (contact d)

theorem supports (d : Dir S) :
    convexHull ℝ (↑S : Set Plane) ⊆ {x | inner ℝ (normal d) x ≤ offset d} :=
  convexHull_min (fun x hx => (has_contact d).choose_spec.2 x hx)
    (convex_halfSpace_le ((innerₗ Plane) (normal d)).isLinear (offset d))

abbrev Certificate (S : Finset Plane) := Fin 4 → Dir S

def region (D : Certificate S) : Set Plane :=
  {x | ∀ i, inner ℝ (normal (D i)) x ≤ offset (D i)}

theorem contains (D : Certificate S) : convexHull ℝ (↑S : Set Plane) ⊆ region D :=
  fun _ hx i => supports (D i) hx

/-- A pointwise refinement: each new half-plane is inside its original one. -/
theorem tighten (n : Fin 4 → Plane) (b : Fin 4 → ℝ)
    (hn : ∀ i, n i ≠ 0 ∧ ∃ p ∈ S, ∃ r ∈ S, p ≠ r ∧ inner ℝ (n i) (p - r) = 0)
    (hs : convexHull ℝ (↑S : Set Plane) ⊆ {x | ∀ i, inner ℝ (n i) x ≤ b i}) :
    ∃ D : Certificate S, ∀ i,
      {x | inner ℝ (normal (D i)) x ≤ offset (D i)} ⊆ {x | inner ℝ (n i) x ≤ b i} := by
  choose D hD using fun i => directed (n i) (hn i).1 (hn i).2
  refine ⟨D, fun i x hx => ?_⟩
  have hc : contact (D i) ∈ convexHull ℝ (↑S : Set Plane) :=
    subset_convexHull ℝ _ (contact_mem (D i))
  exact ((hD i x (contact (D i))).mp hx).trans (hs hc i)

/-- No free real normal or offset remains. The factor can be arbitrary. -/
theorem finite_iff (c : ℝ≥0∞) :
    Bound S c ↔ ∃ D : Certificate S,
      volume (region D) ≤ c * volume (convexHull ℝ (↑S : Set Plane)) := by
  constructor
  · rintro ⟨n, b, hn, hs, ha⟩
    obtain ⟨D, hd⟩ := tighten n b hn hs
    refine ⟨D, (measure_mono ?_).trans ha⟩
    exact fun _ hx i => hd i (hx i)
  · rintro ⟨D, ha⟩
    exact ⟨fun i => normal (D i), fun i => offset (D i),
      fun i => ⟨normal_ne (D i), normal_chord (D i)⟩, contains D, ha⟩

/-- Each of the four ordered chords has exactly s(s-1) encodings.
Parallel chords and repeated choices are harmless. -/
theorem count (S : Finset Plane) :
    Fintype.card (Certificate S) = (S.card * (S.card - 1)) ^ 4 := by
  let e : {z : ↥S × ↥S // z.1 = z.2} ≃ ↥S :=
    ⟨fun z => z.val.1, fun x => ⟨(x, x), rfl⟩,
     fun z => Subtype.ext (Prod.ext rfl z.property), fun _ => rfl⟩
  have h : Fintype.card (Dir S) = S.card * (S.card - 1) := by
    unfold Dir
    rw [Fintype.card_subtype_compl (fun z : ↥S × ↥S => z.1 = z.2), Fintype.card_congr e,
      Fintype.card_prod, Fintype.card_coe, Nat.mul_sub, Nat.mul_one]
  unfold Certificate
  rw [Fintype.card_fun, Fintype.card_fin, h]

/-- The minimum is attained, even if some candidates have infinite area. -/
theorem optimal (S : Finset Plane) (hs : 2 ≤ S.card) :
    ∃ D : Certificate S, ∀ c : ℝ≥0∞,
      Bound S c ↔ volume (region D) ≤ c * volume (convexHull ℝ (↑S : Set Plane)) := by
  obtain ⟨p, hp, r, hr, hpr⟩ := Finset.one_lt_card.mp hs
  let d : Dir S := ⟨(⟨p, hp⟩, ⟨r, hr⟩), fun e => hpr (congrArg Subtype.val e)⟩
  obtain ⟨D, _, hm⟩ := (Finset.univ : Finset (Certificate S)).exists_min_image
    (fun D => volume (region D)) ⟨fun _ => d, Finset.mem_univ _⟩
  refine ⟨D, fun c => ?_⟩
  rw [finite_iff]
  exact ⟨fun ⟨D', h⟩ => (hm D' (Finset.mem_univ _)).trans h, fun h => ⟨D, h⟩⟩

theorem finite_statement :
    Frozen ↔ ∀ S : Finset Plane, 3 ≤ S.card → Polygon S →
      ∃ D : Certificate S,
        volume (region D) ≤ sharp * volume (convexHull ℝ (↑S : Set Plane)) := by
  simp_rw [signature, finite_iff]

end ChordCertificate

#print axioms ChordCertificate.count
#print axioms ChordCertificate.optimal
#print axioms ChordCertificate.finite_statement
