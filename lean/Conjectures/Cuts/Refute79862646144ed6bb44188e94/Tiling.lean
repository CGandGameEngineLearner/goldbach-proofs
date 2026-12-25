import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Annular
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Deformation
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Deterministic tiling inside an open domain

Starting from a single long horizontal rectangle and a compact set
bounding the whole source configuration, we arrange finitely many direct
similarities. Their copies of the bounding set lie in the prescribed open
domain. Each similarity may be realized by a different compact witness.
The construction works for every interior rectangle and every round
annular band, including arbitrarily thin bands.

The conclusions describe a deterministic implication among crossing
events. They do not assert a probability of realizing all the copies.
-/

open Set Metric

namespace Peres

/-- A direct similarity of scale less than `ε`, carrying the whole compact
source configuration `E` inside the open domain `Ω`. -/
def Fits (E Ω : Set ℂ) (ε : ℝ) (φ : ℂ → ℂ) : Prop :=
  (∃ α β : ℂ, 0 < ‖α‖ ∧ ‖α‖ < ε ∧ ∀ z, φ z = α * z + β) ∧ φ '' E ⊆ Ω

/-- The target set contains a transformed copy of some crossing. -/
def Provides (R : RationalRectangle) (S : Set ℂ) (φ : ℂ → ℂ) : Prop :=
  ∃ K : Set ℂ, HasCrossing R K ∧ φ '' K ⊆ S

/-- A finite collection of placed copies that forces `Goal`. -/
def CanTile (R : RationalRectangle) (E Ω : Set ℂ) (ε : ℝ) (Goal : Set ℂ → Prop) : Prop :=
  ∃ P : Set (ℂ → ℂ), P.Finite ∧ (∀ φ ∈ P, Fits E Ω ε φ) ∧
    ∀ S : Set ℂ, (∀ φ ∈ P, Provides R S φ) → Goal S

variable {R : RationalRectangle} {E Ω : Set ℂ} {ε : ℝ}

namespace CanTile

theorem mono {P Q : Set ℂ → Prop} (h : CanTile R E Ω ε P) (hp : ∀ S, P S → Q S) :
    CanTile R E Ω ε Q := by
  obtain ⟨A, hA, ha, h⟩ := h
  exact ⟨A, hA, ha, fun S hs => hp S (h S hs)⟩

theorem and {P Q : Set ℂ → Prop} (h : CanTile R E Ω ε P) (k : CanTile R E Ω ε Q) :
    CanTile R E Ω ε (fun S => P S ∧ Q S) := by
  obtain ⟨A, hA, ha, h⟩ := h
  obtain ⟨B, hB, hb, k⟩ := k
  exact ⟨A ∪ B, hA.union hB, fun φ hφ => hφ.elim (ha φ) (hb φ),
    fun S hs => ⟨h S (fun φ hφ => hs φ (.inl hφ)), k S (fun φ hφ => hs φ (.inr hφ))⟩⟩

theorem forall_finite {ι : Type*} {I : Set ι} (hi : I.Finite) (P : ι → Set ℂ → Prop)
    (h : ∀ i ∈ I, CanTile R E Ω ε (P i)) :
    CanTile R E Ω ε (fun S => ∀ i ∈ I, P i S) := by
  unfold CanTile at h
  choose! A hf ha hP using h
  refine ⟨⋃ i ∈ I, A i, hi.biUnion hf, ?_, ?_⟩
  · intro φ hφ
    obtain ⟨i, hi, hφ⟩ := mem_iUnion₂.mp hφ
    exact ha i hi φ hφ
  · intro S hs i hi
    exact hP i hi S (fun φ hφ => hs φ (mem_iUnion₂.mpr ⟨i, hi, hφ⟩))

end CanTile

private theorem compact_box (v : Bool) (a b c d : ℝ) :
    IsCompact {z : ℂ | projection v z ∈ Icc a b ∧ projection (!v) z ∈ Icc c d} := by
  cases v
  · exact isCompact_Icc.reProdIm isCompact_Icc
  · simp only [projection, Bool.not_true, Bool.false_eq_true, ite_true, ite_false]
    simp_rw [and_comm (a := _ ∈ Icc a b)]
    exact isCompact_Icc.reProdIm isCompact_Icc

/-- Bound all copied configurations relative to their placement anchors
with one constant chosen before selecting the scale. -/
private theorem copy_bound (hE : IsCompact E) (a c d : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (p : Placement) (r : ℝ) (z : ℂ), z ∈ E →
      dist (p.copy a c d r z) p.anchor ≤ |r| * M := by
  let corner := fun v : Bool => (a : ℂ) + ((if v then d else c : ℝ) : ℂ) * Complex.I
  have hcorner : ∀ (p : Placement) (r : ℝ), p.copy a c d r (corner p.direction) = p.anchor := by
    rintro ⟨_ | _, A, B⟩ r <;> simp [Placement.copy, Placement.anchor, corner]
  obtain ⟨M, hM⟩ := hE.exists_bound_of_continuousOn
    (f := fun z => z - corner false) (by fun_prop)
  obtain ⟨N, hN⟩ := hE.exists_bound_of_continuousOn
    (f := fun z => z - corner true) (by fun_prop)
  refine ⟨max M (max N 1), lt_max_of_lt_right (lt_max_of_lt_right zero_lt_one), ?_⟩
  intro p r z hz
  rw [← hcorner p r, Placement.copy_dist]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [Complex.dist_eq]
  cases p.direction
  · exact (hM z hz).trans (le_max_left _ _)
  · exact (hN z hz).trans (le_max_of_le_right (le_max_left _ _))

/-- A rectangle can be tiled at any smaller scale, with a uniform buffer
for the complete compact configuration carried by every copy. -/
theorem canTile_strip (hR : R.IsLongHorizontal) (hE : IsCompact E) (hΩ : IsOpen Ω)
    (hε : 0 < ε) {v : Bool} {A B C D : ℝ} (hab : A < B) (hcd : C < D)
    (hbox : ∀ z, projection v z ∈ Icc A B → projection (!v) z ∈ Icc C D → z ∈ Ω) :
    CanTile R E Ω ε (HasStrip v A B C D) := by
  obtain ⟨δ, hδ, hsub⟩ := (compact_box v A B C D).exists_thickening_subset_open hΩ
    (fun z hz => hbox z hz.1 hz.2)
  obtain ⟨M, hM, hbound⟩ := copy_bound hE R.a R.c R.d
  have hw : (R.d : ℝ) - R.c < (R.b : ℝ) - R.a := by
    rw [← Rat.cast_sub, ← Rat.cast_sub]
    exact Rat.cast_lt.mpr hR.2
  have hh : (R.c : ℝ) < R.d := Rat.cast_lt.mpr R.hcd
  obtain ⟨r, P, hr, hr', hf, ha, hd⟩ :=
    exists_finite_placements v hh hw hab hcd (lt_min hε (div_pos hδ hM))
  let Φ := fun p : Placement => p.copy R.a R.c R.d r
  refine ⟨Φ '' P, hf.image Φ, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨α, β, he, hφ⟩ := p.copy_affine R.a R.c R.d r
    rw [abs_of_pos hr] at he
    refine ⟨⟨α, β, he.symm ▸ hr, he.trans_lt (hr'.trans_le (min_le_left _ _)), hφ⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    apply hsub
    refine mem_thickening_iff.mpr ⟨p.anchor, ha p hp, ?_⟩
    have hb := hbound p r z hz
    rw [abs_of_pos hr] at hb
    exact hb.trans_lt ((lt_div_iff₀ hM).mp (hr'.trans_le (min_le_right _ _)))
  · intro S hs
    apply hd S
    intro p hp
    obtain ⟨K, hk, hK⟩ := hs _ (mem_image_of_mem Φ hp)
    rw [hasCrossing_iff_hasStrip, hR.1] at hk
    exact ⟨K, hk, hK⟩

private theorem canTile_localCrossings (hR : R.IsLongHorizontal) (hE : IsCompact E)
    (hΩ : IsOpen Ω) (hε : 0 < ε) {p : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hbox : ∀ z, squareRadius p z ≤ 3 * δ → z ∈ Ω) :
    CanTile R E Ω ε (LocalCrossings p δ) := by
  have tile : ∀ (v : Bool) (A B C D : ℝ), A < B → C < D →
      projection v p - 3 * δ ≤ A → B ≤ projection v p + 3 * δ →
      projection (!v) p - 3 * δ ≤ C → D ≤ projection (!v) p + 3 * δ →
      CanTile R E Ω ε (HasStrip v A B C D) := by
    intro v A B C D ha hc ha' hb' hc' hd'
    apply canTile_strip hR hE hΩ hε ha hc
    intro z hx hy
    have hx' : |projection v z - projection v p| ≤ 3 * δ := by
      rw [abs_le]
      constructor <;> linarith only [hx.1, hx.2, ha', hb']
    have hy' : |projection (!v) z - projection (!v) p| ≤ 3 * δ := by
      rw [abs_le]
      constructor <;> linarith only [hy.1, hy.2, hc', hd']
    apply hbox z
    cases v
    · exact max_le hx' hy'
    · exact max_le hy' hx'
  unfold LocalCrossings SquareSides
  refine CanTile.and (CanTile.and ?_ (CanTile.and ?_ (CanTile.and ?_ ?_))) ?_ <;>
    apply tile <;> simp -failIfUnchanged only [projection, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ite_true, ite_false] <;> linarith only [hδ]

/-- The copies can all fit in the open annulus itself. This includes the
case of a target band strictly inside a larger domain. -/
theorem canTile_round_frame (hR : R.IsLongHorizontal) (hE : IsCompact E) (hΩ : IsOpen Ω)
    (hε : 0 < ε) (o : ℂ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hband : ∀ z : ℂ, a < dist z o → dist z o < b → z ∈ Ω) :
    CanTile R E Ω ε (HasFrame (fun z => dist z o) a b) := by
  obtain ⟨δ, P, hδ, hf, _, hbound, hdone⟩ := exists_round_frame_layout o ha hab
  refine (CanTile.forall_finite hf (fun p => LocalCrossings p δ) ?_).mono hdone
  intro p hp
  apply canTile_localCrossings hR hE hΩ hε hδ
  intro z hz
  exact hband z (hbound p hp z hz).1 (hbound p hp z hz).2

namespace LongCrossingData

/-- The entire source pair on the event lies in this compact set after
the fixed univalent polynomial is applied. -/
noncomputable def source (d : LongCrossingData) : Set ℂ := d.map '' d.inner

theorem compact_source (d : LongCrossingData) : IsCompact d.source :=
  (isCompact_closedBall _ _).image d.continuous_map

theorem Occurs.provides {d : LongCrossingData} {S T U V : Set ℂ} {φ : ℂ → ℂ}
    (h : d.Occurs S T) (hu : φ '' (d.map '' S) ⊆ U) (hv : φ '' (d.map '' T) ⊆ V) :
    Provides d.rect (U ∩ V) φ := by
  refine ⟨d.map '' S ∩ d.map '' T, h.2.2, ?_⟩
  exact subset_inter ((image_mono inter_subset_left).trans hu)
    ((image_mono inter_subset_right).trans hv)

theorem Valid.canTile_strip {d : LongCrossingData} (h : d.Valid) (hΩ : IsOpen Ω) (hε : 0 < ε)
    {v : Bool} {A B C D : ℝ} (hab : A < B) (hcd : C < D)
    (hbox : ∀ z, projection v z ∈ Icc A B → projection (!v) z ∈ Icc C D → z ∈ Ω) :
    CanTile d.rect d.source Ω ε (HasStrip v A B C D) :=
  Peres.canTile_strip h.2 d.compact_source hΩ hε hab hcd hbox

theorem Valid.canTile_round_frame {d : LongCrossingData} (h : d.Valid) (hΩ : IsOpen Ω)
    (hε : 0 < ε) (o : ℂ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hband : ∀ z : ℂ, a < dist z o → dist z o < b → z ∈ Ω) :
    CanTile d.rect d.source Ω ε (HasFrame (fun z => dist z o) a b) :=
  Peres.canTile_round_frame h.2 d.compact_source hΩ hε o ha hab hband

end LongCrossingData

end Peres
