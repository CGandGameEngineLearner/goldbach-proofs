import Mathlib
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.CharacterFourier
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.SmallTargetCochains
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.UniformTupleCupProduct
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.WordTensor

/-
Adapted from Pablo Soberón's formalization of A. Lopez and P. Soberón,
Asymptotically sharp bounds for the number of Tverberg partitions, arXiv:2612.22686.
SPDX-License-Identifier: Apache-2.0
License: https://www.apache.org/licenses/LICENSE-2.0
Source and license at the exact revision:
https://github.com/psoberon-math/asymptotic-sierksma-lean/tree/1709524d166daa31cb7108233faaafb819f62c0e
Each named section corresponds to the source file of that name in AsymptoticSierksma.
Changed module boundaries, library interfaces, selected proofs and instances for
the 4.36 environment. The quantitative prime input is furnished separately by
the public SubfishMediumPnt theorem. Only the affine lower bounds are targeted.
-/

/-! ### CharacterComponentCover -/
section PortCharacterComponentCover
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- The actual linear character associated with a vector over the prime field. -/
def vectorLinearCharacter (p k : ℕ) (c : Fin k→ ZMod p) : (Fin k→ ZMod p)→+ZMod p where
  toFun x := ∑i,c i*x i
  map_zero' := by simp
  map_add' x y := by simp [mul_add,Finset.sum_add_distrib]

/-- The chosen geometric projection is the negative Fourier coordinate,
matching the specified rotation sign. -/
theorem characterProjection_eq_fourier (p k : ℕ) [NeZero p]
    (c : Fin k→ ZMod p) (g : (Fin k→ ZMod p)→ℝ) :
    characterProjection p (vectorLinearCharacter p k c) g=characterFourier p k (-c) g := by
  simp only [characterProjection,characterFourier,vectorLinearCharacter,AddMonoidHom.coe_mk,
    ZeroHom.coe_mk,vectorCharacter,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]

/-- Every block of the actual reduced coordinate test map has sum zero. -/
theorem geometricTestMap_sum_zero (I G D : Type*) [Fintype I] [Nonempty I]
    [Fintype G] [Nonempty G] (f : RealSimplex I→ D→ℝ) (z : DeletedJoin I G) (j : Option D) :
    ∑x : G,geometricTestMap I G D f z x j=0 := by
  have hn : (Fintype.card G : ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [geometricTestMap,centerValues,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hn,sub_self]

/-- A nonzero actual test map has a nonzero coordinate block. -/
theorem exists_nonzero_testMap_block (I G D : Type*) [Fintype I] [Nonempty I]
    [Fintype G] [Nonempty G] (f : RealSimplex I→ D→ℝ) (z : DeletedJoin I G)
    (hz : geometricTestMap I G D f z≠0) :
    ∃j : Option D,(fun x=>geometricTestMap I G D f z x j)≠0 := by
  by_contra h
  push Not at h
  apply hz
  funext x j
  exact congrFun (h j) x

section Odd
variable (a k : ℕ) [Fact (2*a+1).Prime] (I D : Type*)
    [Fintype I] [Nonempty I]

/-- Exactly one plane from each opposite-character pair detects some block
of every nonzero reduced real test-map vector. -/
theorem exists_odd_geometricCharacterComponent_ne_zero
    (f : RealSimplex I→ D→ℝ) (z : DeletedJoin I (Fin k→ ZMod (2*a+1)))
    (hz : geometricTestMap I (Fin k→ ZMod (2*a+1)) D f z≠0) :
    ∃j : Option D,∃u : CharacterIndex (2*a+1) k a,
      geometricCharacterComponent (2*a+1) I (Fin k→ ZMod (2*a+1)) D f
        (vectorLinearCharacter (2*a+1) k (characterVector (2*a+1) k a u)) j z≠0 := by
  obtain ⟨j,hj⟩ := exists_nonzero_testMap_block I (Fin k→ ZMod (2*a+1)) D f z hz
  obtain ⟨u,hu⟩ := exists_half_characterFourier_ne_zero a k
    (fun x=>geometricTestMap I (Fin k→ ZMod (2*a+1)) D f z x j)
    (geometricTestMap_sum_zero I (Fin k→ ZMod (2*a+1)) D f z j) hj
  refine ⟨j,u,?_⟩
  unfold geometricCharacterComponent
  rw [characterProjection_eq_fourier,characterFourier_neg]
  exact star_ne_zero.mpr hu

/-- The local nonzero-character opens on the actual closed zero-free
realization, indexed by the same selected character factors as the cochain product. -/
def oddCharacterOpen (f : RealSimplex I→ D→ℝ)
    (j : Option D×CharacterIndex (2*a+1) k a) :
    Set {z : DeletedJoin I (Fin k→ ZMod (2*a+1)) //
      InZeroFreeRealization I (Fin k→ ZMod (2*a+1)) f z} :=
  Subtype.val ⁻¹' characterComponentOpen (2*a+1) I (Fin k→ ZMod (2*a+1)) D f
    (vectorLinearCharacter (2*a+1) k (characterVector (2*a+1) k a j.2)) j.1

theorem isOpen_oddCharacterOpen (f : RealSimplex I→ D→ℝ) (hf : Continuous f)
    (j : Option D×CharacterIndex (2*a+1) k a) : IsOpen (oddCharacterOpen a k I D f j) :=
  (isOpen_characterComponentOpen (2*a+1) I (Fin k→ ZMod (2*a+1)) D f hf _ _).preimage continuous_subtype_val

/-- These concrete invariant opens cover the whole zero-free realization.
Fourier injectivity is proved, not assumed as a decomposition hypothesis. -/
theorem oddCharacterOpens_cover (f : RealSimplex I→ D→ℝ) :
    (⋃j,oddCharacterOpen a k I D f j)=Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  obtain ⟨j,u,hu⟩ := exists_odd_geometricCharacterComponent_ne_zero a k I D f z.val
    (testMap_ne_zero_on_zeroFreeRealization I (Fin k→ ZMod (2*a+1)) f z.property)
  exact Set.mem_iUnion.mpr ⟨(j,u),hu⟩

theorem oddCharacterOpen_translate_iff (f : RealSimplex I→ D→ℝ)
    (j : Option D×CharacterIndex (2*a+1) k a) (t : Fin k→ ZMod (2*a+1))
    (z : {z : DeletedJoin I (Fin k→ ZMod (2*a+1)) //
      InZeroFreeRealization I (Fin k→ ZMod (2*a+1)) f z}) :
    permuteZeroFreePoint I (Fin k→ ZMod (2*a+1)) D f (Equiv.addRight t) z∈
      oddCharacterOpen a k I D f j ↔ z∈oddCharacterOpen a k I D f j :=
  characterComponentOpen_translate_iff (2*a+1) I (Fin k→ ZMod (2*a+1)) D f _ _ t z.val

/-- Every selected local open carries the genuine normalized map to the
character circle; this is the geometric input for the local degree-two comparison. -/
def oddLocalCharacterCircleMap (f : RealSimplex I→ D→ℝ)
    (j : Option D×CharacterIndex (2*a+1) k a) : oddCharacterOpen a k I D f j→ Circle :=
  fun z=>localCharacterCircleMap (2*a+1) I (Fin k→ ZMod (2*a+1)) D f
    (vectorLinearCharacter (2*a+1) k (characterVector (2*a+1) k a j.2)) j.1 ⟨z.val.val,z.property⟩

theorem continuous_oddLocalCharacterCircleMap (f : RealSimplex I→ D→ℝ) (hf : Continuous f)
    (j : Option D×CharacterIndex (2*a+1) k a) :
    Continuous (oddLocalCharacterCircleMap a k I D f j) :=
  (continuous_localCharacterCircleMap (2*a+1) I (Fin k→ ZMod (2*a+1)) D f hf _ _).comp
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk (fun z=>z.property))

/-- One uniform mesh threshold makes every small closed simplex lie wholly
in a selected local-character open, as required by the relative cup argument. -/
theorem exists_oddCharacter_mesh [Fintype D]
    (f : RealSimplex I→ D→ℝ) (hf : Continuous f) :
    ∃ε : ℝ,0<ε ∧ ∀S : Set {z : DeletedJoin I (Fin k→ ZMod (2*a+1)) //
      InZeroFreeRealization I (Fin k→ ZMod (2*a+1)) f z},
      S.Nonempty → Metric.diam S≤ε →
        ∃j : Option D×CharacterIndex (2*a+1) k a,S⊆oddCharacterOpen a k I D f j :=
  CompactSpace.lebesgue_number_lemma (oddCharacterOpen a k I D f)
    (isOpen_oddCharacterOpen a k I D f hf) (oddCharacterOpens_cover a k I D f)

end Odd
end AsymptoticSierksma
end
end PortCharacterComponentCover

/-! ### AffineDiskCharacterCover -/
section PortAffineDiskCharacterCover
/-! A concrete finite character/sign cover of the actual partially moving
reduced color target. The cyclic affine construction is the specialization
`k=1`; no Fourier decomposition or nonvanishing cover is assumed. -/


noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

abbrev AffinePartialColors (p k : ℕ) (F : Type*) := (Fin k → ZMod p) ⊕ F

/-- Actual nonzero reduced arrays: moving regular colors together with fixed
colors, with one zero-sum equation per real coordinate block. -/
abbrev AffinePartialTarget (p k : ℕ) [NeZero p] (F J : Type*) [Fintype F] :=
  {v : AffinePartialColors p k F → J → ℝ // (∀ j, ∑ c, v c j = 0) ∧ v ≠ 0}

section
variable (a k : ℕ) [Fact (2*a+1).Prime] (F J : Type*) [Fintype F]

def affineMovingProjection (j : J × CharacterIndex (2*a+1) k a)
    (v : AffinePartialTarget (2*a+1) k F J) : ℂ :=
  characterProjection (2*a+1)
    (vectorLinearCharacter (2*a+1) k (characterVector (2*a+1) k a j.2))
    (fun c => v.val (Sum.inl c) j.1)

theorem continuous_affineMovingProjection (j : J × CharacterIndex (2*a+1) k a) :
    Continuous (affineMovingProjection a k F J j) := by
  apply (continuous_characterProjection (2*a+1) _).comp
  apply continuous_pi
  intro c
  exact (continuous_apply j.1).comp ((continuous_apply (Sum.inl c)).comp continuous_subtype_val)

/-- Fixed coordinates and exactly one plane from each inverse-character pair
detect every point of the actual reduced target. -/
theorem affinePartialTarget_detect (v : AffinePartialTarget (2*a+1) k F J) :
    (∃ j : J × F, v.val (Sum.inr j.2) j.1 ≠ 0) ∨
      ∃ j : J × CharacterIndex (2*a+1) k a, affineMovingProjection a k F J j v ≠ 0 := by
  classical
  by_cases hfixed : ∃ j : J × F, v.val (Sum.inr j.2) j.1 ≠ 0
  · exact Or.inl hfixed
  right
  have hfix (f : F) (j : J) : v.val (Sum.inr f) j = 0 := by
    by_contra h
    exact hfixed ⟨(j,f),h⟩
  have hmean (j : J) : ∑ c : Fin k → ZMod (2*a+1), v.val (Sum.inl c) j = 0 := by
    have h := v.property.1 j
    simpa only [Fintype.sum_sum_type,hfix,Finset.sum_const_zero,add_zero] using h
  obtain ⟨j,hj⟩ : ∃ j : J, (fun c : Fin k → ZMod (2*a+1) => v.val (Sum.inl c) j) ≠ 0 := by
    by_contra hn
    push_neg at hn
    apply v.property.2
    funext c j
    cases c with
    | inl c => exact congrFun (hn j) c
    | inr f => exact hfix f j
  obtain ⟨u,hu⟩ := exists_half_characterFourier_ne_zero a k
    (fun c => v.val (Sum.inl c) j) (hmean j) hj
  refine ⟨(j,u),?_⟩
  unfold affineMovingProjection
  rw [characterProjection_eq_fourier,characterFourier_neg]
  exact star_ne_zero.mpr hu

def affineMovingOpen (j : J × CharacterIndex (2*a+1) k a) :
    Set (AffinePartialTarget (2*a+1) k F J) :=
  {v | affineMovingProjection a k F J j v ≠ 0}

theorem isOpen_affineMovingOpen (j : J × CharacterIndex (2*a+1) k a) :
    IsOpen (affineMovingOpen a k F J j) :=
  isOpen_ne_fun (continuous_affineMovingProjection a k F J j) continuous_const

def affineMovingCircle (j : J × CharacterIndex (2*a+1) k a) :
    affineMovingOpen a k F J j → Circle := fun v =>
  normalizeComplex (affineMovingProjection a k F J j v.val) v.property

theorem continuous_affineMovingCircle (j : J × CharacterIndex (2*a+1) k a) :
    Continuous (affineMovingCircle a k F J j) := by
  have h : Continuous (fun v : affineMovingOpen a k F J j =>
      (⟨affineMovingProjection a k F J j v.val, v.property⟩ : {z : ℂ // z ≠ 0})) :=
    ((continuous_affineMovingProjection a k F J j).comp continuous_subtype_val).subtype_mk _
  unfold affineMovingCircle
  simpa only [Function.comp_def] using continuous_normalizeComplex.comp h

/-- The inverse polygon-star convention matches the positive character labels
of the rooted carry cocycle. -/
def affineMovingPolygonOpen (j : J × CharacterIndex (2*a+1) k a) (c : ZMod (2*a+1)) :
    Set (AffinePartialTarget (2*a+1) k F J) :=
  Subtype.val '' ((affineMovingCircle a k F J j) ⁻¹' polygonStar (2*a+1) (-c))

theorem isOpen_affineMovingPolygonOpen (j : J × CharacterIndex (2*a+1) k a)
    (c : ZMod (2*a+1)) : IsOpen (affineMovingPolygonOpen a k F J j c) :=
  (isOpen_affineMovingOpen a k F J j).isOpenMap_subtype_val _
    ((isOpen_polygonStar (2*a+1) (-c)).preimage (continuous_affineMovingCircle a k F J j))

/-- Fixed-coordinate side labels: one means negative, zero means positive.
Thus the inward vector on a cube face has exactly that face's zero/one label. -/
def affineFixedSignOpen (j : J × F) (s : Bool) :
    Set (AffinePartialTarget (2*a+1) k F J) :=
  if s then {v | v.val (Sum.inr j.2) j.1 < 0} else {v | 0 < v.val (Sum.inr j.2) j.1}

theorem isOpen_affineFixedSignOpen (j : J × F) (s : Bool) :
    IsOpen (affineFixedSignOpen a k F J j s) := by
  have hc : Continuous (fun v : AffinePartialTarget (2*a+1) k F J =>
      v.val (Sum.inr j.2) j.1) :=
    (continuous_apply j.1).comp ((continuous_apply (Sum.inr j.2)).comp continuous_subtype_val)
  cases s
  · exact isOpen_lt continuous_const hc
  · exact isOpen_lt hc continuous_const

abbrev AffinePartialChartIndex :=
  ((J × CharacterIndex (2*a+1) k a) × ZMod (2*a+1)) ⊕ ((J × F) × Bool)

def affinePartialChart (s : AffinePartialChartIndex a k F J) :
    Set (AffinePartialTarget (2*a+1) k F J) :=
  match s with
  | Sum.inl (j,c) => affineMovingPolygonOpen a k F J j c
  | Sum.inr (j,s) => affineFixedSignOpen a k F J j s

theorem isOpen_affinePartialChart (s : AffinePartialChartIndex a k F J) :
    IsOpen (affinePartialChart a k F J s) := by
  cases s with
  | inl s => exact isOpen_affineMovingPolygonOpen a k F J s.1 s.2
  | inr s => exact isOpen_affineFixedSignOpen a k F J s.1 s.2

/-- The concrete moving-circle and fixed-sign opens cover the entire nonzero
target, without any hypothesis about a chosen section or its zero set. -/
theorem affinePartialCharts_cover :
    (⋃ s, affinePartialChart a k F J s) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro v
  rcases affinePartialTarget_detect a k F J v with ⟨j,hj⟩ | ⟨j,hj⟩
  · rcases lt_or_gt_of_ne hj with h | h
    · exact Set.mem_iUnion.mpr ⟨.inr (j,true),h⟩
    · exact Set.mem_iUnion.mpr ⟨.inr (j,false),h⟩
  · obtain ⟨c,hc⟩ := polygonStar_covers (2*a+1) (affineMovingCircle a k F J j ⟨v,hj⟩)
    refine Set.mem_iUnion.mpr ⟨.inl (j,-c),⟨⟨v,hj⟩,?_,rfl⟩⟩
    change affineMovingCircle a k F J j ⟨v,hj⟩ ∈ polygonStar (2*a+1) (-(-c))
    simpa only [neg_neg] using hc

end
end AsymptoticSierksma
end
end PortAffineDiskCharacterCover

/-! ### AffineDiskCharacterTransport -/
section PortAffineDiskCharacterTransport
/-! Exact transport, common-star criteria, and one simultaneous mesh threshold
for the moving-character and fixed-sign cover. -/


noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

def affinePartialTranslate (p k : ℕ) [NeZero p] (F J : Type*) [Fintype F]
    (t : Fin k → ZMod p) (v : AffinePartialTarget p k F J) : AffinePartialTarget p k F J :=
  ⟨fun c j => match c with
    | Sum.inl c => v.val (Sum.inl (c-t)) j
    | Sum.inr f => v.val (Sum.inr f) j, by
    constructor
    · intro j
      have hs := Equiv.sum_comp (Equiv.addRight (-t)) (fun c => v.val (Sum.inl c) j)
      have hv := v.property.1 j
      simp only [Fintype.sum_sum_type] at hv ⊢
      rw [show (∑ c, v.val (Sum.inl (c-t)) j) = ∑ c, v.val (Sum.inl c) j from
        (by simpa only [Equiv.coe_addRight,sub_eq_add_neg] using hs)]
      exact hv
    · intro hz
      apply v.property.2
      funext c j
      cases c with
      | inl c =>
        have he := congrFun (congrFun hz (Sum.inl (c+t))) j
        simpa only [add_sub_cancel_right,Pi.zero_apply] using he
      | inr f => exact congrFun (congrFun hz (Sum.inr f)) j⟩

section
variable (a k : ℕ) [Fact (2*a+1).Prime] (F J : Type*) [Fintype F]

def affineMovingCharacter (j : J × CharacterIndex (2*a+1) k a) :
    (Fin k → ZMod (2*a+1)) →+ ZMod (2*a+1) :=
  vectorLinearCharacter (2*a+1) k (characterVector (2*a+1) k a j.2)

theorem affineMovingProjection_translate (j : J × CharacterIndex (2*a+1) k a)
    (t : Fin k → ZMod (2*a+1)) (v : AffinePartialTarget (2*a+1) k F J) :
    affineMovingProjection a k F J j (affinePartialTranslate (2*a+1) k F J t v) =
      ZMod.stdAddChar (-(affineMovingCharacter a k J j t)) * affineMovingProjection a k F J j v := by
  simpa only [affineMovingProjection,affinePartialTranslate,affineMovingCharacter] using
    characterProjection_translate (2*a+1) (affineMovingCharacter a k J j)
      (fun c => v.val (Sum.inl c) j.1) t

theorem affineMovingOpen_translate_iff (j : J × CharacterIndex (2*a+1) k a)
    (t : Fin k → ZMod (2*a+1)) (v : AffinePartialTarget (2*a+1) k F J) :
    affinePartialTranslate (2*a+1) k F J t v ∈ affineMovingOpen a k F J j ↔
      v ∈ affineMovingOpen a k F J j := by
  change affineMovingProjection a k F J j _ ≠ 0 ↔ _
  rw [affineMovingProjection_translate,mul_ne_zero_iff]
  exact and_iff_right (stdAddChar_ne_zero (2*a+1) _)

theorem affineMovingCircle_translate (j : J × CharacterIndex (2*a+1) k a)
    (t : Fin k → ZMod (2*a+1)) (v : affineMovingOpen a k F J j) :
    affineMovingCircle a k F J j
      ⟨affinePartialTranslate (2*a+1) k F J t v.val,
        (affineMovingOpen_translate_iff a k F J j t v.val).mpr v.property⟩ =
      ZMod.toCircle (-(affineMovingCharacter a k J j t)) * affineMovingCircle a k F J j v := by
  apply Circle.ext
  change affineMovingProjection a k F J j (affinePartialTranslate (2*a+1) k F J t v.val) /
    (‖affineMovingProjection a k F J j (affinePartialTranslate (2*a+1) k F J t v.val)‖ : ℂ) = _
  rw [affineMovingProjection_translate]
  exact congrArg (fun z : Circle => (z : ℂ))
    (normalizeComplex_mul (ZMod.toCircle (-(affineMovingCharacter a k J j t))) _ v.property
      (mul_ne_zero (stdAddChar_ne_zero (2*a+1) _) v.property))

theorem affineMovingPolygonOpen_translate (j : J × CharacterIndex (2*a+1) k a)
    (c : ZMod (2*a+1)) (t : Fin k → ZMod (2*a+1))
    (v : AffinePartialTarget (2*a+1) k F J) (hv : v ∈ affineMovingPolygonOpen a k F J j c) :
    affinePartialTranslate (2*a+1) k F J t v ∈
      affineMovingPolygonOpen a k F J j (c+affineMovingCharacter a k J j t) := by
  obtain ⟨w,hw,rfl⟩ := hv
  refine ⟨⟨affinePartialTranslate (2*a+1) k F J t w.val,
    (affineMovingOpen_translate_iff a k F J j t w.val).mpr w.property⟩,?_,rfl⟩
  change affineMovingCircle a k F J j _ ∈
    polygonStar (2*a+1) (-(c+affineMovingCharacter a k J j t))
  rw [affineMovingCircle_translate]
  have h := polygonStar_rotate (2*a+1) (-(affineMovingCharacter a k J j t)) (-c)
    (affineMovingCircle a k F J j w) hw
  simpa only [neg_add_rev] using h

@[simp]
theorem affineFixedSignOpen_translate_iff (j : J × F) (s : Bool)
    (t : Fin k → ZMod (2*a+1)) (v : AffinePartialTarget (2*a+1) k F J) :
    affinePartialTranslate (2*a+1) k F J t v ∈ affineFixedSignOpen a k F J j s ↔
      v ∈ affineFixedSignOpen a k F J j s := by
  cases s <;> rfl

/-- Every set of moving labels sharing one target point is an actual polygon
face, so the local degree-two cochain vanishes after the usual subdivision. -/
theorem affineMovingPolygonOpen_common_face (j : J × CharacterIndex (2*a+1) k a)
    (s : Finset (ZMod (2*a+1))) (hs : s.Nonempty)
    (v : AffinePartialTarget (2*a+1) k F J)
    (hv : ∀ c ∈ s, v ∈ affineMovingPolygonOpen a k F J j c) :
    s ∈ polygonComplex (2*a+1) := by
  obtain ⟨c,hc⟩ := hs
  obtain ⟨w,_,hw⟩ := hv c hc
  have hnonzero : v ∈ affineMovingOpen a k F J j := hw ▸ w.property
  apply polygonComplex_face_of_common_neg_star (2*a+1) s ⟨c,hc⟩
    (affineMovingCircle a k F J j ⟨v,hnonzero⟩)
  intro e he
  obtain ⟨u,hu,huv⟩ := hv e he
  have hueq : u = ⟨v,hnonzero⟩ := Subtype.ext huv
  simpa only [Set.mem_preimage,hueq] using hu

/-- Opposite fixed signs are disjoint; their common-star target is a point. -/
theorem affineFixedSignOpen_common_eq (j : J × F) (b c : Bool)
    (v : AffinePartialTarget (2*a+1) k F J)
    (hb : v ∈ affineFixedSignOpen a k F J j b)
    (hc : v ∈ affineFixedSignOpen a k F J j c) : b = c := by
  cases b <;> cases c <;> try rfl
  all_goals simp only [affineFixedSignOpen,Set.mem_setOf_eq,Bool.false_eq_true,ite_false,ite_true] at hb hc
  all_goals linarith

/-- Every continuous nonzero section, including each shifted or collared test
section, inherits the proved finite open cover of the actual target. -/
theorem affinePartialCharts_pullback_cover {X : Type*}
    (A : X → AffinePartialTarget (2*a+1) k F J) :
    (⋃ s, A ⁻¹' affinePartialChart a k F J s) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  have h : A x ∈ ⋃ s, affinePartialChart a k F J s := by
    rw [affinePartialCharts_cover]
    trivial
  obtain ⟨s,hs⟩ := Set.mem_iUnion.mp h
  exact Set.mem_iUnion.mpr ⟨s,hs⟩

/-- A single threshold controls all moving and fixed charts simultaneously. -/
theorem exists_affinePartialChart_mesh {X : Type*} [MetricSpace X] [CompactSpace X]
    [Fintype J] (A : X → AffinePartialTarget (2*a+1) k F J) (hA : Continuous A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ S : Set X, S.Nonempty → Metric.diam S ≤ ε →
      ∃ s : AffinePartialChartIndex a k F J, S ⊆ A ⁻¹' affinePartialChart a k F J s :=
  CompactSpace.lebesgue_number_lemma _
    (fun s => (isOpen_affinePartialChart a k F J s).preimage hA)
    (affinePartialCharts_pullback_cover a k F J A)

/-- The inward coordinate on a cube side receives the same literal zero/one
label as that side; any positive radial scaling preserves it. -/
theorem affineFixedSignOpen_of_inward_coordinate (j : J × F) (b : Bool)
    (v : AffinePartialTarget (2*a+1) k F J) (κ : ℝ) (hκ : 0 < κ)
    (hv : v.val (Sum.inr j.2) j.1 = if b then -κ else κ) :
    v ∈ affineFixedSignOpen a k F J j b := by
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hv
  · change 0 < v.val (Sum.inr j.2) j.1
    rwa [hv]
  · change v.val (Sum.inr j.2) j.1 < 0
    rw [hv]
    linarith

/-- Every selected moving component vanishes on the fixed subspace itself. -/
theorem affineMovingProjection_zero_of_fixed (j : J × CharacterIndex (2*a+1) k a)
    (v : AffinePartialTarget (2*a+1) k F J)
    (hv : ∀ c e : Fin k → ZMod (2*a+1), v.val (Sum.inl c) j.1 = v.val (Sum.inl e) j.1) :
    affineMovingProjection a k F J j v = 0 := by
  have hc : -(characterVector (2*a+1) k a j.2) ≠ 0 :=
    neg_ne_zero.mpr (characterVector_ne_zero (2*a+1) k a (by omega) j.2)
  unfold affineMovingProjection
  rw [characterProjection_eq_fourier]
  unfold characterFourier
  simp_rw [hv _ 0]
  rw [← Finset.mul_sum,sum_vectorCharacter,if_neg hc,mul_zero]

end
end AsymptoticSierksma
end
end PortAffineDiskCharacterTransport

/-! ### MixedRelativeCup -/
section PortMixedRelativeCup
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma
variable {F V : Type*} [Field F]

/-- Extend the genuine local primitive, retaining only injective simplices. -/
def orderedLocalPrimitive {r : ℕ} (K : PreAbstractSimplicialComplex V)
    (a : TupleCochain F V r) := extendTupleCochain K (normalizeTuplePrimitive a)

theorem orderedLocalPrimitive_boundary {r : ℕ} (K : PreAbstractSimplicialComplex V)
    (a : TupleCochain F V r) (c : Fin (r+2)→ V)
    (hc : Function.Injective c) (hK : tupleCarrier c∈K) :
    tupleCoboundary F V r (orderedLocalPrimitive K a) c=tupleCoboundary F V r a c := by
  rw [orderedLocalPrimitive,extendTupleCochain_coboundary K _ c hK,
    normalizeTuplePrimitive_coboundary a c hc]

/-- The two relative factors may have different degrees: moving carry
products and fixed coordinate products fit without artificial equalization. -/
def mixedRelativeTuplePrimitive {r s : ℕ} (K L : PreAbstractSimplicialComplex V)
    (u : TupleCochain F V (r+1)) (v : TupleCochain F V (s+1))
    (a : TupleCochain F V r) (b : TupleCochain F V s) : TupleCochain F V (r+s+1) :=
  tupleCupPrimitive (orderedLocalPrimitive K a)
    (relativeTupleCocycle K u (normalizeTuplePrimitive a)) (orderedLocalPrimitive L b) v

/-- Actual alternating boundary on every genuine simplex covered by either
local subcomplex. Local equations are needed only on genuine simplices. -/
theorem mixedRelativeTuplePrimitive_boundary {r s : ℕ}
    (K L : PreAbstractSimplicialComplex V)
    (u : TupleCochain F V (r+1)) (v : TupleCochain F V (s+1))
    (a : TupleCochain F V r) (b : TupleCochain F V s)
    (hu : tupleCoboundary F V (r+1) u=0) (hv : tupleCoboundary F V (s+1) v=0)
    (ha : ∀ c,Function.Injective c → tupleCarrier c∈K → tupleCoboundary F V r a c=u c)
    (hb : ∀ c,Function.Injective c → tupleCarrier c∈L → tupleCoboundary F V s b c=v c)
    (c : Fin (r+s+3)→ V) (hc : Function.Injective c)
    (hcover : tupleCarrier c∈K ∨ tupleCarrier c∈L) :
    tupleCoboundary F V (r+s+1) (mixedRelativeTuplePrimitive K L u v a b) c=
      u (tupleSegment c 0 (r+1) (by omega))*v (tupleSegment c (r+1) (s+1) (by omega)) := by
  rw [mixedRelativeTuplePrimitive,tupleCupPrimitive_coboundary
    (orderedLocalPrimitive K a) u (relativeTupleCocycle K u (normalizeTuplePrimitive a))
    (orderedLocalPrimitive L b) v (relativeTupleCocycle L v (normalizeTuplePrimitive b))
    (by simp [relativeTupleCocycle,orderedLocalPrimitive])
    (by simp [relativeTupleCocycle,orderedLocalPrimitive])
    (relativeTupleCocycle_closed K u _ hu) hv]
  suffices hz : relativeTupleCocycle K u (normalizeTuplePrimitive a)
      (tupleSegment c 0 (r+1) (by omega))*
      relativeTupleCocycle L v (normalizeTuplePrimitive b)
        (tupleSegment c (r+1) (s+1) (by omega))=0 by rw [hz,sub_zero]
  rcases hcover with hK | hL
  · apply mul_eq_zero.mpr;left
    change u _-tupleCoboundary F V r (orderedLocalPrimitive K a) _=0
    rw [orderedLocalPrimitive_boundary K a _ (tupleSegment_injective c hc _ _ _)
      (tupleCarrier_restriction_mem K c hK _),
      ha _ (tupleSegment_injective c hc _ _ _) (tupleCarrier_restriction_mem K c hK _),sub_self]
  · apply mul_eq_zero.mpr;right
    change v _-tupleCoboundary F V s (orderedLocalPrimitive L b) _=0
    rw [orderedLocalPrimitive_boundary L b _ (tupleSegment_injective c hc _ _ _)
      (tupleCarrier_restriction_mem L c hL _),
      hb _ (tupleSegment_injective c hc _ _ _) (tupleCarrier_restriction_mem L c hL _),sub_self]

/-- The mixed primitive keeps the required relative boundary normalization:
if the fixed product and its local primitive vanish there, so does the
whole moving/fixed transgression. -/
theorem mixedRelativeTuplePrimitive_zero_on {r s : ℕ}
    (K L : PreAbstractSimplicialComplex V)
    (u : TupleCochain F V (r+1)) (v : TupleCochain F V (s+1))
    (a : TupleCochain F V r) (b : TupleCochain F V s) (B : Set V)
    (hv : ∀c,(∀i,c i∈B) → v c=0) (hb : ∀c,(∀i,c i∈B) → b c=0)
    (c : Fin (r+s+2)→ V) (hc : ∀i,c i∈B) :
    mixedRelativeTuplePrimitive K L u v a b c=0 := by
  classical
  have hv' := hv (tupleSegment c r (s+1) (by omega)) (fun i=>hc _)
  have hb' := hb (tupleSegment c (r+1) s (by omega)) (fun i=>hc _)
  simp [mixedRelativeTuplePrimitive,tupleCupPrimitive,hv',orderedLocalPrimitive,
    extendTupleCochain,normalizeTuplePrimitive,hb']

/-- Equivariance survives extension by zero and the mixed-degree formula;
local primitives are only required invariant on their genuine local cells. -/
theorem mixedRelativeTuplePrimitive_invariant {G : Type*} [Group G] [MulAction G V]
    [DecidableEq V] {r s : ℕ} (K L : PreAbstractSimplicialComplex V)
    (hK : ∀(g:G) t,t∈K→ g • t∈K) (hL : ∀(g:G) t,t∈L→ g • t∈L)
    (u : TupleCochain F V (r+1)) (v : TupleCochain F V (s+1))
    (a : TupleCochain F V r) (b : TupleCochain F V s)
    (hu : TupleInvariant G u) (hv : TupleInvariant G v)
    (ha : ∀(g:G) c,Function.Injective c → tupleCarrier c∈K → a (fun i=>g • c i)=a c)
    (hb : ∀(g:G) c,Function.Injective c → tupleCarrier c∈L → b (fun i=>g • c i)=b c) :
    TupleInvariant G (mixedRelativeTuplePrimitive K L u v a b) := by
  have ha' := normalizeTuplePrimitive_local_invariant K a ha
  have hb' := normalizeTuplePrimitive_local_invariant L b hb
  have hea := extendTupleCochain_invariant K hK (normalizeTuplePrimitive a) ha'
  have heb := extendTupleCochain_invariant L hL (normalizeTuplePrimitive b) hb'
  have heu := relativeTupleCocycle_invariant K hK u (normalizeTuplePrimitive a) hu ha'
  intro g c
  simp only [mixedRelativeTuplePrimitive,tupleCupPrimitive,orderedLocalPrimitive]
  apply congrArg₂ (·+·)
  · exact congrArg₂ (·*·) (hea g (tupleSegment c 0 r (by omega)))
      (hv g (tupleSegment c r (s+1) (by omega)))
  · exact congrArg₂ (·*·)
      (congrArg ((-1:F)^(r+1)*·) (heu g (tupleSegment c 0 (r+1) (by omega))))
      (heb g (tupleSegment c (r+1) s (by omega)))

end AsymptoticSierksma
end
end PortMixedRelativeCup

/-! ### AffineDiskFixedCochains -/
section PortAffineDiskFixedCochains
noncomputable section
namespace AsymptoticSierksma
variable {𝕜 V : Type*} [Field 𝕜]

/-- Degree transport uses the identical ordinal vertices. -/
def affineTupleDegreeTransport {q r : ℕ} (h : q=r)
    (u : TupleCochain 𝕜 V q) : TupleCochain 𝕜 V r :=
  fun c=>u (fun i=>c ⟨i.val,by omega⟩)

theorem affineTupleDegreeTransport_boundary {q r : ℕ} (h : q=r)
    (u : TupleCochain 𝕜 V q) (c : Fin (r+2)→ V) :
    tupleCoboundary 𝕜 V r (affineTupleDegreeTransport h u) c=
      tupleCoboundary 𝕜 V q u (fun i=>c ⟨i.val,by omega⟩) := by
  subst r
  rfl

/-- The same explicit coordinate transgression with its degree simplified. -/
def affineFixedPrimitive (n : ℕ) (b b' : Fin (n+1)→ V→𝕜) : TupleCochain 𝕜 V n :=
  affineTupleDegreeTransport (by omega) (affineCoordinateTransgression n b b')

theorem affineFixedPrimitive_boundary (n : ℕ) (b b' : Fin (n+1)→ V→𝕜) :
    tupleCoboundary 𝕜 V n (affineFixedPrimitive n b b')=
      affineCoordinateCup (n+1) b-affineCoordinateCup (n+1) b' := by
  funext c
  rw [affineFixedPrimitive,affineTupleDegreeTransport_boundary,
    affineCoordinateTransgression_boundary,
    uniformTupleCup_affineCoordinates,uniformTupleCup_affineCoordinates]
  simp only [Pi.sub_apply]
  congr 2 <;> funext i <;> apply congrArg c <;> apply Fin.ext <;> simp [tupleSegment]

theorem affineFixedPrimitive_relative_face (n : ℕ) (b b' : Fin (n+1)→ V→𝕜)
    (j : Fin (n+1)) (S : Set V) (value : 𝕜)
    (hb : ∀v∈S,b j v=value) (hb' : ∀v∈S,b' j v=value)
    (c : Fin (n+1)→ V) (hc : ∀i,c i∈S) : affineFixedPrimitive n b b' c=0 :=
  affineCoordinateTransgression_relative_face n b b' j S value hb hb'
    (fun i=>c ⟨i.val,by omega⟩) (fun i=>hc _)

/-- Literal zero/one value of a fixed target-sign label. -/
def affineFixedSignValue (s : Bool) : 𝕜 := if s then 1 else 0

/-- A common point in the actual fixed-sign stars forces the corrected
edge to vanish. This is the concrete local degree-one geometric primitive. -/
theorem affineFixedSign_edge_zero (a k : ℕ) [Fact (2*a+1).Prime]
    (F J : Type*) [Fintype F] (j : J×F)
    (label : V→ Bool) (z : AffinePartialTarget (2*a+1) k F J)
    (c : Fin 2→ V)
    (hc : ∀i,z∈affineFixedSignOpen a k F J j (label (c i))) :
    affineCoordinateEdge (fun v=>affineFixedSignValue (𝕜:=𝕜) (label v)) c=0 := by
  have h := affineFixedSignOpen_common_eq a k F J j (label (c 1)) (label (c 0)) z (hc 1) (hc 0)
  simp only [affineCoordinateEdge,h,sub_self]

/-- Any one fixed chart annihilates the full corrected coordinate product.
The common target point is actual chart data, not a vanishing assumption. -/
theorem affineFixedSign_cup_zero (a k : ℕ) [Fact (2*a+1).Prime]
    (F J : Type*) [Fintype F] (n : ℕ) (index : Fin (n+1)→ J×F)
    (label : Fin (n+1)→ V→ Bool) (j : Fin (n+1))
    (z : AffinePartialTarget (2*a+1) k F J) (c : Fin (n+2)→ V)
    (hc : ∀i,z∈affineFixedSignOpen a k F J (index j) (label j (c i))) :
    affineCoordinateCup (n+1) (fun i v=>affineFixedSignValue (𝕜:=𝕜) (label i v)) c=0 := by
  have hlabel : ∀i,label j (c i)=label j (c 0) := fun i=>
    affineFixedSignOpen_common_eq a k F J (index j) _ _ z (hc i) (hc 0)
  unfold affineCoordinateCup
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  dsimp only
  rw [hlabel j.succ,hlabel j.castSucc,sub_self]

/-- The concrete fixed-sign primitive has the reference coordinate product
as its boundary on every simplex lying in an actual fixed chart. -/
theorem affineFixedPrimitive_boundary_on_chart (a k : ℕ) [Fact (2*a+1).Prime]
    (F J : Type*) [Fintype F] (n : ℕ) (index : Fin (n+1)→ J×F)
    (b : Fin (n+1)→ V→𝕜) (label : Fin (n+1)→ V→ Bool) (j : Fin (n+1))
    (z : AffinePartialTarget (2*a+1) k F J) (c : Fin (n+2)→ V)
    (hc : ∀i,z∈affineFixedSignOpen a k F J (index j) (label j (c i))) :
    tupleCoboundary 𝕜 V n
      (affineFixedPrimitive n b (fun i v=>affineFixedSignValue (label i v))) c=
      affineCoordinateCup (n+1) b c := by
  rw [affineFixedPrimitive_boundary,Pi.sub_apply,
    affineFixedSign_cup_zero a k F J n index label j z c hc,sub_zero]

/-- The fixed part of the actual chart cover: a simplex belongs when all
its selected sign stars in some fixed direction share a target point. -/
def affineFixedChartComplex (a k : ℕ) [Fact (2*a+1).Prime]
    (F J : Type*) [Fintype F] (n : ℕ) (index : Fin (n+1)→ J×F)
    (label : Fin (n+1)→ V→ Bool) : PreAbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ ∃ j : Fin (n+1), ∃ z : AffinePartialTarget (2*a+1) k F J, ∀v∈s,
    z∈affineFixedSignOpen a k F J (index j) (label j v)}
  isRelLowerSet_faces := by
    rintro s ⟨hs,j,z,hz⟩
    refine ⟨hs,?_⟩
    intro t hts ht
    exact ⟨ht,j,z,fun v hv=>hz v (hts hv)⟩

/-- The constructed primitive solves the local equation on the full fixed
chart subcomplex, with no injectivity or local-boundary premise. -/
theorem affineFixedPrimitive_boundary_on_complex (a k : ℕ) [Fact (2*a+1).Prime]
    (F J : Type*) [Fintype F] (n : ℕ) (index : Fin (n+1)→ J×F)
    (b : Fin (n+1)→ V→𝕜) (label : Fin (n+1)→ V→ Bool) (c : Fin (n+2)→ V)
    (hc : tupleCarrier c∈affineFixedChartComplex a k F J n index label) :
    tupleCoboundary 𝕜 V n
      (affineFixedPrimitive n b (fun i v=>affineFixedSignValue (label i v))) c=
      affineCoordinateCup (n+1) b c := by
  obtain ⟨_,j,z,hz⟩ := hc
  exact affineFixedPrimitive_boundary_on_chart a k F J n index b label j z c
    (fun i=>hz (c i) ((mem_tupleCarrier c _).mpr ⟨i,rfl⟩))

/-- The coordinate reference is an actual cocycle. -/
theorem affineCoordinateCup_closed (q : ℕ) (b : Fin q→ V→𝕜) :
    tupleCoboundary 𝕜 V q (affineCoordinateCup q b)=0 := by
  have he : affineCoordinateCup q b=affineTupleDegreeTransport (by omega)
      (uniformTupleCup 0 q (fun i=>affineCoordinateEdge (b i))) := by
    funext c
    unfold affineTupleDegreeTransport
    rw [uniformTupleCup_affineCoordinates]
  rw [he]
  funext c
  rw [affineTupleDegreeTransport_boundary,
    uniformTupleCup_closed 0 q _ (fun i=>affineCoordinateEdge_closed (b i))]
  rfl

end AsymptoticSierksma
end
end PortAffineDiskFixedCochains

/-! ### AffineDiskFixedLabels -/
section PortAffineDiskFixedLabels
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma
variable (a k : ℕ) [Fact (2*a+1).Prime] (F J : Type*) [Fintype F]

/-- The actual fixed-coordinate label: negative is one and nonnegative is
zero. No local or equivariant choice is used. -/
def affineFixedTargetLabel (j : J×F) (z : AffinePartialTarget (2*a+1) k F J) : Bool :=
  decide (z.val (Sum.inr j.2) j.1<0)

theorem affineFixedTargetLabel_of_mem (j : J×F) (z : AffinePartialTarget (2*a+1) k F J)
    (s : Bool) (hs : z∈affineFixedSignOpen a k F J j s) :
    affineFixedTargetLabel a k F J j z=s := by
  cases s
  · have h : 0<z.val (Sum.inr j.2) j.1 := hs
    simp [affineFixedTargetLabel,not_lt_of_ge h.le]
  · have h : z.val (Sum.inr j.2) j.1<0 := hs
    simp [affineFixedTargetLabel,h]

/-- Fixed labels are exactly invariant under the actual single-factor group action. -/
@[simp] theorem affineFixedTargetLabel_translate (j : J×F)
    (t : Fin k→ ZMod (2*a+1)) (z : AffinePartialTarget (2*a+1) k F J) :
    affineFixedTargetLabel a k F J j (affinePartialTranslate (2*a+1) k F J t z)=
      affineFixedTargetLabel a k F J j z := rfl

/-- At the outer inward cube face, the actual target label equals the
literal endpoint value, with no cohomological or relative premise. -/
theorem affineFixedTargetLabel_of_inward (j : J×F) (s : Bool)
    (z : AffinePartialTarget (2*a+1) k F J) (κ : ℝ) (hκ : 0<κ)
    (hz : z.val (Sum.inr j.2) j.1=if s then -κ else κ) :
    affineFixedTargetLabel a k F J j z=s :=
  affineFixedTargetLabel_of_mem a k F J j z s
    (affineFixedSignOpen_of_inward_coordinate a k F J j s z κ hκ hz)

variable {𝕜 V : Type*} [Field 𝕜]

theorem affineCoordinateCup_invariant {G : Type*} [Group G] [MulAction G V]
    (q : ℕ) (b : Fin q→ V→𝕜) (hb : ∀(g:G) i v,b i (g • v)=b i v) :
    TupleInvariant G (affineCoordinateCup q b) := by
  intro g c
  simp only [affineCoordinateCup,hb]

theorem affineFixedPrimitive_invariant {G : Type*} [Group G] [MulAction G V]
    (n : ℕ) (b b' : Fin (n+1)→ V→𝕜)
    (hb : ∀(g:G) i v,b i (g • v)=b i v) (hb' : ∀(g:G) i v,b' i (g • v)=b' i v) :
    TupleInvariant G (affineFixedPrimitive n b b') := by
  have h := uniformTupleCupPrimitive_invariant (G:=G) 0 n
    (fun i=>affineCoordinateEdge (b i)) (fun i=>affineCoordinateEdge (b' i))
    (fun i=>affineCoordinateCorrection (b i) (b' i))
    (by intro i g c; simp only [affineCoordinateEdge,hb])
    (by intro i g c; simp only [affineCoordinateEdge,hb'])
    (by intro i g c; simp [affineCoordinateCorrection,affineCoordinateVertex,hb,hb'])
  intro g c
  exact h g (fun i=>c ⟨i.val,by omega⟩)

/-- Fixed local primitives built from the actual target map. -/
def affineFixedTargetPrimitive (n : ℕ) (index : Fin (n+1)→ J×F)
    (b : Fin (n+1)→ V→𝕜) (A : V→ AffinePartialTarget (2*a+1) k F J) :
    TupleCochain 𝕜 V n :=
  affineFixedPrimitive n b (fun i v=>affineFixedSignValue
    (affineFixedTargetLabel a k F J (index i) (A v)))

/-- A whole simplex in a literal fixed-sign target chart satisfies the
local primitive equation. These are exactly the fixed cells of the actual
finite open cover. -/
theorem affineFixedTargetPrimitive_boundary_on_chart (n : ℕ) (index : Fin (n+1)→ J×F)
    (b : Fin (n+1)→ V→𝕜) (A : V→ AffinePartialTarget (2*a+1) k F J)
    (j : Fin (n+1)) (s : Bool) (c : Fin (n+2)→ V)
    (hc : ∀i,A (c i)∈affineFixedSignOpen a k F J (index j) s) :
    tupleCoboundary 𝕜 V n (affineFixedTargetPrimitive a k F J n index b A) c=
      affineCoordinateCup (n+1) b c := by
  apply affineFixedPrimitive_boundary_on_chart a k F J n index b
    (fun i v=>affineFixedTargetLabel a k F J (index i) (A v)) j (A (c 0)) c
  intro i
  rw [affineFixedTargetLabel_of_mem a k F J _ _ s (hc i)]
  exact hc 0

/-- The actual fixed-target primitive is relative on each inward cube face.
The hypotheses are only literal reference labels and target coordinates. -/
theorem affineFixedTargetPrimitive_relative_face (n : ℕ) (index : Fin (n+1)→ J×F)
    (b : Fin (n+1)→ V→𝕜) (A : V→ AffinePartialTarget (2*a+1) k F J)
    (j : Fin (n+1)) (S : Set V) (s : Bool)
    (hb : ∀v∈S,b j v=affineFixedSignValue s)
    (hA : ∀v∈S,∃κ:ℝ,0<κ ∧
      (A v).val (Sum.inr (index j).2) (index j).1=if s then -κ else κ)
    (c : Fin (n+1)→ V) (hc : ∀i,c i∈S) :
    affineFixedTargetPrimitive a k F J n index b A c=0 := by
  apply affineFixedPrimitive_relative_face n b _ j S (affineFixedSignValue s) hb _ c hc
  intro v hv
  obtain ⟨κ,hκ,hv⟩ := hA v hv
  rw [affineFixedTargetLabel_of_inward a k F J (index j) s (A v) κ hκ hv]

/-- The equivalent relative condition expressed directly by the strict
target sign, allowing arbitrary nonzero magnitudes on a boundary face. -/
theorem affineFixedTargetPrimitive_relative_face_of_chart (n : ℕ)
    (index : Fin (n+1)→ J×F) (b : Fin (n+1)→ V→𝕜)
    (A : V→ AffinePartialTarget (2*a+1) k F J) (j : Fin (n+1)) (S : Set V) (s : Bool)
    (hb : ∀v∈S,b j v=affineFixedSignValue s)
    (hA : ∀v∈S,A v∈affineFixedSignOpen a k F J (index j) s)
    (c : Fin (n+1)→ V) (hc : ∀i,c i∈S) :
    affineFixedTargetPrimitive a k F J n index b A c=0 := by
  apply affineFixedPrimitive_relative_face n b _ j S (affineFixedSignValue s) hb _ c hc
  intro v hv
  rw [affineFixedTargetLabel_of_mem a k F J (index j) (A v) s (hA v hv)]

/-- Equivariance of the actual target map yields a genuinely invariant
fixed primitive, because every fixed coordinate is unchanged by the action. -/
theorem affineFixedTargetPrimitive_invariant {G : Type*} [Group G] [MulAction G V]
    (n : ℕ) (index : Fin (n+1)→ J×F) (b : Fin (n+1)→ V→𝕜)
    (A : V→ AffinePartialTarget (2*a+1) k F J) (shift : G→ Fin k→ ZMod (2*a+1))
    (hb : ∀(g:G) i v,b i (g • v)=b i v)
    (hA : ∀(g:G) v,A (g • v)=affinePartialTranslate (2*a+1) k F J (shift g) (A v)) :
    TupleInvariant G (affineFixedTargetPrimitive a k F J n index b A) := by
  apply affineFixedPrimitive_invariant n b _ hb
  intro g i v
  rw [hA,affineFixedTargetLabel_translate]

theorem affineFixedChartComplex_smul {G : Type*} [Group G] [MulAction G V]
    [DecidableEq V] (n : ℕ) (index : Fin (n+1)→ J×F) (label : Fin (n+1)→ V→ Bool)
    (hlabel : ∀(g:G) i v,label i (g • v)=label i v)
    (g : G) (s : Finset V) (hs : s∈affineFixedChartComplex a k F J n index label) :
    g • s∈affineFixedChartComplex a k F J n index label := by
  obtain ⟨hs,j,z,hz⟩ := hs
  refine ⟨?_,j,z,?_⟩
  · simpa only [Finset.smul_finset_def] using hs.image (fun v=>g • v)
  · intro v hv
    rw [Finset.smul_finset_def,Finset.mem_image] at hv
    obtain ⟨w,hw,rfl⟩ := hv
    rw [hlabel]
    exact hz w hw

end AsymptoticSierksma
end
end PortAffineDiskFixedLabels

/-! ### AffineDiskMovingChartPrimitive -/
section PortAffineDiskMovingChartPrimitive
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma

/-- The actual union of the moving chart subcomplexes. -/
def finiteChartUnion {V Q : Type*} (K : Q→ PreAbstractSimplicialComplex V) :
    PreAbstractSimplicialComplex V where
  faces := {s | ∃j,s∈K j}
  isRelLowerSet_faces := by
    rintro s ⟨j,hj⟩
    exact ⟨((K j).isRelLowerSet_faces hj).1,
      fun t hts ht=>⟨j,((K j).isRelLowerSet_faces hj).2 hts ht⟩⟩

theorem finiteChartUnion_stable {G V Q : Type*} [Group G] [MulAction G V] [DecidableEq V]
    (K : Q→ PreAbstractSimplicialComplex V)
    (hK : ∀j (g:G) s,s∈K j → g • s∈K j) (g:G) (s:Finset V)
    (hs:s∈finiteChartUnion K) : g • s∈finiteChartUnion K := by
  obtain ⟨j,hj⟩:=hs
  exact ⟨j,hK j g s hj⟩

/-- The actual ordered family of moving-character factors, with simplified
cohomological degree for its product with the fixed-coordinate factors. -/
def affineMovingTupleProduct {V : Type*} (p n : ℕ) [Fact p.Prime]
    (label : Fin (n+1)→ V→ ZMod p) : TupleCochain (ZMod p) V (2*n+2) :=
  affineTupleDegreeTransport (by omega)
    (uniformTupleCup 1 (n+1) (fun j=>carryTupleFactor p (label j)))

theorem affineMovingTupleProduct_closed {V : Type*} (p n : ℕ) [Fact p.Prime]
    (label : Fin (n+1)→ V→ ZMod p) :
    tupleCoboundary (ZMod p) V (2*n+2) (affineMovingTupleProduct p n label)=0 := by
  funext c
  rw [affineMovingTupleProduct,affineTupleDegreeTransport_boundary,
    uniformTupleCup_closed 1 (n+1) _ (fun j=>carryTupleFactor_closed p (label j))]
  rfl

theorem affineMovingTupleProduct_invariant {G V : Type*} [Group G] [MulAction G V]
    (p n : ℕ) [Fact p.Prime] (χ : Fin (n+1)→ G→ ZMod p)
    (label : Fin (n+1)→ V→ ZMod p)
    (hlabel : ∀j g v,label j (g • v)=label j v+χ j g) :
    TupleInvariant G (affineMovingTupleProduct p n label) := by
  intro g c
  exact uniformTupleCup_invariant 1 (n+1) _
    (fun j=>carryTupleFactor_invariant p (χ j) (label j) (hlabel j)) g
    (fun i=>c ⟨i.val,by omega⟩)

theorem affineMovingTupleProduct_ofFn {V : Type*} (p n : ℕ) [Fact p.Prime]
    (label : Fin (n+1)→ V→ ZMod p) (c : Fin (2*n+3)→ V) :
    uniformListCup 1 (n+1) (fun j=>carryTupleFactor p (label j)) (List.ofFn c)=
      affineMovingTupleProduct p n label c := by
  rw [uniformListCup,tupleListCochain_ofFn_full_segment _ _ _ (by omega)]
  unfold affineMovingTupleProduct affineTupleDegreeTransport
  congr 1
  funext i
  apply congrArg c
  apply Fin.ext
  simp [tupleSegment]

/-- Actual equivariant polygon maps on the moving charts construct the
moving-product primitive. No local primitive or cohomology premise is assumed. -/
theorem exists_affine_moving_chart_tuple_primitive {G V : Type*}
    [Group G] [MulAction G V] [Fintype V] [Nonempty V] [DecidableEq V]
    (p n : ℕ) [Fact p.Prime] (hp:2<p)
    (K : Fin (n+1)→ PreAbstractSimplicialComplex V)
    (hK : ∀j (g:G) s,s∈K j → g • s∈K j)
    (hfree : ∀j (g:G) s,s∈K j → g • s=s → g=1)
    (χ : Fin (n+1)→ G→ ZMod p) (label q : Fin (n+1)→ V→ ZMod p)
    (hlabel : ∀j g v,label j (g • v)=label j v+χ j g)
    (hq : ∀j s,s∈K j → s.image (q j)∈polygonComplex p)
    (hqeq : ∀j g v,q j (g • v)=q j v+χ j g) :
    ∃a : TupleCochain (ZMod p) V (2*n+1), TupleInvariant G a ∧
      ∀c,Function.Injective c → tupleCarrier c∈finiteChartUnion K →
        tupleCoboundary (ZMod p) V (2*n+1) a c=affineMovingTupleProduct p n label c := by
  classical
  have hlocal := fun j=>exists_local_polygon_list_primitive p hp (χ j) (K j)
    (hK j) (hfree j) (label j) (hlabel j) (q j) (hq j) (hqeq j)
  choose φ hφinv hφ using hlocal
  obtain ⟨P,hPinv,hP⟩:=exists_relative_carry_product_primitive p n (finiteChartUnion K) K
    hK (fun _ h=>h) χ label hlabel φ
    (fun j l hl hcell=>(hφ j l hl hcell).symm) hφinv
  refine ⟨tupleFromList (2*n+1) P,?_,?_⟩
  · intro g c
    change P (List.ofFn (fun i=>g • c i))=P (List.ofFn c)
    simpa only [List.map_ofFn,Function.comp_def] using hPinv g (List.ofFn c)
  · intro c hci hcK
    rw [tupleFromList_coboundary,hP _ (by simp),affineMovingTupleProduct_ofFn]
    refine ⟨List.nodup_ofFn.mpr hci,Or.inr ?_⟩
    convert hcK using 1
    ext v
    letI : DecidableEq V := Classical.decEq V
    rw [List.mem_toFinset,List.mem_ofFn,mem_tupleCarrier]

end AsymptoticSierksma
end
end PortAffineDiskMovingChartPrimitive

/-! ### MixedRelativeList -/
section PortMixedRelativeList
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma
variable {F V : Type*} [Field F]

/-- The genuine mixed-degree relative primitive on integral ordered chains. -/
def mixedRelativeListPrimitive {r s : ℕ} (K L : PreAbstractSimplicialComplex V)
    (u : TupleCochain F V (r+1)) (v : TupleCochain F V (s+1))
    (a : TupleCochain F V r) (b : TupleCochain F V s) : List V→ F :=
  tupleListCochain (r+s+2) (mixedRelativeTuplePrimitive K L u v a b)

/-- The actual signed boundary equation on every covered genuine simplex. -/
theorem mixedRelativeListPrimitive_boundary [DecidableEq V] {r s : ℕ}
    (K L : PreAbstractSimplicialComplex V)
    (u : TupleCochain F V (r+1)) (v : TupleCochain F V (s+1))
    (a : TupleCochain F V r) (b : TupleCochain F V s)
    (hu : tupleCoboundary F V (r+1) u=0) (hv : tupleCoboundary F V (s+1) v=0)
    (ha : ∀c,Function.Injective c → tupleCarrier c∈K → tupleCoboundary F V r a c=u c)
    (hb : ∀c,Function.Injective c → tupleCarrier c∈L → tupleCoboundary F V s b c=v c)
    (l : List V) (hl : l.length=r+s+3) (hnd : l.Nodup)
    (hcover : l.toFinset∈K ∨ l.toFinset∈L) :
    evalListCochain (mixedRelativeListPrimitive K L u v a b) (orderedListBoundaryWord l)=
      tupleListCochain ((r+1)+(s+1)+1) (tupleCup u v) l := by
  obtain ⟨c,rfl⟩ := exists_ofFn_of_length l hl
  rw [toFinset_ofFn_eq_tupleCarrier] at hcover
  rw [List.nodup_ofFn] at hnd
  rw [mixedRelativeListPrimitive,tupleListCochain_boundary_ofFn,
    mixedRelativeTuplePrimitive_boundary K L u v a b hu hv ha hb c hnd hcover,
    tupleListCochain_ofFn_full_segment (r+s+2) ((r+1)+(s+1)) (tupleCup u v) (by omega)]
  unfold tupleCup
  congr 1 <;> apply congrArg <;> funext i <;> apply congrArg c <;> apply Fin.ext <;>
    simp [tupleSegment]

/-- Relative zero holds on all lists carried by an individual side,
including degenerate lists and lengths other than the cochain degree. -/
theorem mixedRelativeListPrimitive_zero_on {r s : ℕ}
    (K L : PreAbstractSimplicialComplex V)
    (u : TupleCochain F V (r+1)) (v : TupleCochain F V (s+1))
    (a : TupleCochain F V r) (b : TupleCochain F V s) (B : Set V)
    (hv : ∀c,(∀i,c i∈B) → v c=0) (hb : ∀c,(∀i,c i∈B) → b c=0)
    (l : List V) (hl : ∀w∈l,w∈B) :
    mixedRelativeListPrimitive K L u v a b l=0 :=
  tupleListCochain_zero_on_set _ B
    (mixedRelativeTuplePrimitive_zero_on K L u v a b B hv hb) l hl

/-- Exact invariance of the mixed relative primitive on all ordered lists. -/
theorem mixedRelativeListPrimitive_invariant {G : Type*} [Group G] [MulAction G V]
    [DecidableEq V] {r s : ℕ} (K L : PreAbstractSimplicialComplex V)
    (hK : ∀(g:G) t,t∈K→ g • t∈K) (hL : ∀(g:G) t,t∈L→ g • t∈L)
    (u : TupleCochain F V (r+1)) (v : TupleCochain F V (s+1))
    (a : TupleCochain F V r) (b : TupleCochain F V s)
    (hu : TupleInvariant G u) (hv : TupleInvariant G v)
    (ha : ∀(g:G) c,Function.Injective c → tupleCarrier c∈K → a (fun i=>g • c i)=a c)
    (hb : ∀(g:G) c,Function.Injective c → tupleCarrier c∈L → b (fun i=>g • c i)=b c)
    (g:G) (l:List V) :
    mixedRelativeListPrimitive K L u v a b (l.map (fun w=>g • w))=
      mixedRelativeListPrimitive K L u v a b l :=
  tupleListCochain_map _ _ _ _
    (mixedRelativeTuplePrimitive_invariant K L hK hL u v a b hu hv ha hb g) l

/-- The mixed reference is closed against the actual integral boundary. -/
theorem mixedListReference_comp_boundary {r s : ℕ}
    (u : TupleCochain F V (r+1)) (v : TupleCochain F V (s+1))
    (hu : tupleCoboundary F V (r+1) u=0) (hv : tupleCoboundary F V (s+1) v=0) :
    (evalListCochain (tupleListCochain ((r+1)+(s+1)+1) (tupleCup u v))).comp
      (orderedListBoundary V)=0 :=
  tupleListCochain_comp_boundary _ _ (tupleCup_closed u v hu hv)

end AsymptoticSierksma
end
end PortMixedRelativeList

/-! ### AffineDiskMixedChartPrimitive -/
section PortAffineDiskMixedChartPrimitive
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma

/-- The fixed reference vanishes on each literal cube side. -/
theorem affineCoordinateCup_zero_on_face {F V : Type*} [Field F]
    (q:ℕ) (b:Fin (q+1)→ V→ F) (j:Fin (q+1)) (B:Set V) (value:F)
    (hb:∀v∈B,b j v=value) (c:Fin (q+2)→ V) (hc:∀i,c i∈B) :
    affineCoordinateCup (q+1) b c=0 := by
  unfold affineCoordinateCup
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  rw [hb _ (hc j.succ),hb _ (hc j.castSucc),sub_self]

/-- The actual moving-polygon and fixed-sign charts construct a single
invariant primitive for the mixed product. The boundary condition is literal
inward target coordinates, not an assumed relative cohomology class. -/
theorem exists_affine_mixed_chart_primitive {G V : Type*}
    [Group G] [MulAction G V] [Fintype V] [Nonempty V] [DecidableEq V]
    (a k n q:ℕ) [Fact (2*a+1).Prime] (ha:0<a)
    (F J:Type*) [Fintype F]
    (K:Fin (n+1)→ PreAbstractSimplicialComplex V)
    (hK:∀j (g:G) s,s∈K j → g • s∈K j)
    (hfree:∀j (g:G) s,s∈K j → g • s=s → g=1)
    (χ:Fin (n+1)→ G→ ZMod (2*a+1)) (label sel:Fin (n+1)→ V→ ZMod (2*a+1))
    (hlabel:∀j g v,label j (g • v)=label j v+χ j g)
    (hsel:∀j s,s∈K j → s.image (sel j)∈polygonComplex (2*a+1))
    (hseleq:∀j g v,sel j (g • v)=sel j v+χ j g)
    (index:Fin (q+1)→ J×F) (b:Fin (q+1)→ V→ ZMod (2*a+1))
    (A:V→ AffinePartialTarget (2*a+1) k F J) (shift:G→ Fin k→ ZMod (2*a+1))
    (hb:∀(g:G) i v,b i (g • v)=b i v)
    (hA:∀(g:G) v,A (g • v)=affinePartialTranslate (2*a+1) k F J (shift g) (A v)) :
    let L:=affineFixedChartComplex a k F J q index
      (fun i v=>affineFixedTargetLabel a k F J (index i) (A v))
    ∃P:List V→ ZMod (2*a+1),
      (∀(g:G) l,P (l.map (g • ·))=P l) ∧
      (∀l,l.length=(2*n+1)+q+3 → l.Nodup →
        (l.toFinset∈finiteChartUnion K ∨ l.toFinset∈L) →
        evalListCochain P (orderedListBoundaryWord l)=
          tupleListCochain ((2*n+2)+(q+1)+1)
            (tupleCup (affineMovingTupleProduct (2*a+1) n label) (affineCoordinateCup (q+1) b)) l) ∧
      ∀(j:Fin (q+1)) (B:Set V) (s:Bool),
        (∀v∈B,b j v=affineFixedSignValue s) →
        (∀v∈B,∃κ:ℝ,0<κ ∧
          (A v).val (Sum.inr (index j).2) (index j).1=if s then -κ else κ) →
        ∀l,(∀v∈l,v∈B) → P l=0 := by
  intro L
  obtain ⟨α,hαinv,hα⟩:=exists_affine_moving_chart_tuple_primitive (2*a+1) n (by omega)
    K hK hfree χ label sel hlabel hsel hseleq
  let β:=affineFixedTargetPrimitive a k F J q index b A
  let u:=affineMovingTupleProduct (2*a+1) n label
  let v:=affineCoordinateCup (q+1) b
  have hL : ∀(g:G) s,s∈L → g • s∈L := by
    apply affineFixedChartComplex_smul a k F J q index _
    intro g i w
    rw [hA,affineFixedTargetLabel_translate]
  have hβ : ∀c,Function.Injective c → tupleCarrier c∈L →
      tupleCoboundary (ZMod (2*a+1)) V q β c=v c := by
    intro c _ hc
    exact affineFixedPrimitive_boundary_on_complex a k F J q index b
      (fun i w=>affineFixedTargetLabel a k F J (index i) (A w)) c hc
  have hβinv:=affineFixedTargetPrimitive_invariant a k F J q index b A shift hb hA
  refine ⟨mixedRelativeListPrimitive (finiteChartUnion K) L u v α β,?_,?_,?_⟩
  · exact mixedRelativeListPrimitive_invariant (finiteChartUnion K) L
      (finiteChartUnion_stable K hK) hL u v α β
      (affineMovingTupleProduct_invariant (2*a+1) n χ label hlabel)
      (affineCoordinateCup_invariant (q+1) b hb)
      (fun g c _ _=>hαinv g c) (fun g c _ _=>hβinv g c)
  · intro l hl hnd hcover
    exact mixedRelativeListPrimitive_boundary (finiteChartUnion K) L u v α β
      (affineMovingTupleProduct_closed (2*a+1) n label) (affineCoordinateCup_closed (q+1) b)
      hα hβ l hl hnd hcover
  · intro j B s hbB hAB l hl
    exact mixedRelativeListPrimitive_zero_on (finiteChartUnion K) L u v α β B
      (affineCoordinateCup_zero_on_face q b j B (affineFixedSignValue s) hbB)
      (affineFixedTargetPrimitive_relative_face a k F J q index b A j B s hbB hAB) l hl

end AsymptoticSierksma
end
end PortAffineDiskMixedChartPrimitive

/-! ### AffineMixedNaturality -/
section PortAffineMixedNaturality
noncomputable section
namespace AsymptoticSierksma

/-- Exact naturality of the actual ordered moving-character product. -/
theorem affineMovingTupleProduct_map {V W : Type*} (p n : ℕ) [Fact p.Prime]
    (label : Fin (n+1)→ W→ ZMod p) (f : V→ W) (c : Fin (2*n+3)→ V) :
    affineMovingTupleProduct p n label (f∘c)=
      affineMovingTupleProduct p n (fun i=>label i∘f) c := by
  unfold affineMovingTupleProduct affineTupleDegreeTransport
  rw [uniformTupleCup_eq_prod,uniformTupleCup_eq_prod]
  rfl

/-- The concrete mixed moving-carry and fixed-coordinate reference. -/
def affineMixedListReference {V : Type*} (p n q : ℕ) [Fact p.Prime]
    (label : Fin (n+1)→ V→ ZMod p) (b : Fin (q+1)→ V→ ZMod p) : List V→ ZMod p :=
  tupleListCochain ((2*n+2)+(q+1)+1)
    (tupleCup (affineMovingTupleProduct p n label) (affineCoordinateCup (q+1) b))

/-- Pulling back the actual list reference is exactly composition of all labels. -/
theorem affineMixedListReference_map {V W : Type*} (p n q : ℕ) [Fact p.Prime]
    (label : Fin (n+1)→ W→ ZMod p) (b : Fin (q+1)→ W→ ZMod p)
    (f : V→ W) (l : List V) :
    affineMixedListReference p n q label b (l.map f)=
      affineMixedListReference p n q (fun i=>label i∘f) (fun i=>b i∘f) l := by
  apply tupleListCochain_map
  intro c
  unfold tupleCup
  change affineMovingTupleProduct p n label (f∘tupleSegment c 0 (2*n+2) (by omega)) * _ = _
  rw [affineMovingTupleProduct_map]
  rfl

/-- The exact mixed reference is invariant on every list, including degenerate
lists, under character-equivariant moving labels and invariant fixed labels. -/
theorem affineMixedListReference_invariant {G V : Type*} [Group G] [MulAction G V]
    (p n q : ℕ) [Fact p.Prime] (χ : Fin (n+1)→ G→ ZMod p)
    (label : Fin (n+1)→ V→ ZMod p) (b : Fin (q+1)→ V→ ZMod p)
    (hlabel : ∀j g v,label j (g • v)=label j v+χ j g)
    (hb : ∀(g:G) i v,b i (g • v)=b i v) (g : G) (l : List V) :
    affineMixedListReference p n q label b (l.map (fun v=>g • v))=
      affineMixedListReference p n q label b l := by
  apply tupleListCochain_map
  intro c
  unfold tupleCup
  change affineMovingTupleProduct p n label (fun i=>g • tupleSegment c 0 (2*n+2) (by omega) i) * _ = _
  rw [affineMovingTupleProduct_invariant p n χ label hlabel g]
  congr 1
  exact affineCoordinateCup_invariant (q+1) b hb g _

/-- The mixed reference is closed on the entire actual signed list complex. -/
theorem affineMixedListReference_comp_boundary {V : Type*} (p n q : ℕ) [Fact p.Prime]
    (label : Fin (n+1)→ V→ ZMod p) (b : Fin (q+1)→ V→ ZMod p) :
    (evalListCochain (affineMixedListReference p n q label b)).comp (orderedListBoundary V)=0 :=
  tupleListCochain_comp_boundary _ _
    (tupleCup_closed _ _ (affineMovingTupleProduct_closed p n label)
      (affineCoordinateCup_closed (q+1) b))

end AsymptoticSierksma
end
end PortAffineMixedNaturality
