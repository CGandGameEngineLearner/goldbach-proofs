import Conjectures.LanglandsBridges.V28Part4UnitaryWeightFiltration
import Conjectures.Liuxiv.UnipotentGroupExtension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Group.Units

/-!
# Topological groups from a unitary weight filtration

Liu, 2612.0205v1, pp. 141 and 145, proofs of Theorems 6.10 and 6.11.
For the full positive-weight pattern of a paired flag, pass from the
algebraic weight calculation to actual subgroups of the matrix units.
Successive projections have continuous polynomial sections. The additive
compact exhaustion of the coefficient ring then gives compact open
subgroups containing any prescribed compact subset of the filtered group.
For a fixed subgroup of matrix units, compactness of its projected
quotients in the skew layers implies compactness of the filtered quotient.
-/

noncomputable section
open Topology Set
open scoped Classical
namespace Liuxiv.UnitaryWeightQuotient
open UnipotentPeriodAverage UnipotentGroupExtension

structure Pattern (F K I : Type) [Field F] [CommRing K] [Algebra F K] where
  bar : K ≃ₐ[F] K
  t : K
  eps : K
  p : I ≃ I
  e : I → K
  w : I → ℤ
  d : ℕ
  invol : ∀ x, bar (bar x) = x
  trace_one : t + bar t = 1
  sign : eps * eps = 1
  paired : ∀ i, p (p i) = i ∧ e i * e i = 1 ∧ bar (e i) = e i ∧ e (p i) = eps * e i
  weight : ∀ i j, w i + w (p i) = w j + w (p j)
  bound : ∀ i j, w i - w j ≤ (d : ℤ)

namespace Pattern

variable {F K I : Type} [Field F] [CommRing K] [Algebra F K] (P : Pattern F K I)

def adj (a : Matrix I I K) : Matrix I I K :=
  Matrix.of fun i j => P.e i * P.e j * P.bar (a (P.p j) (P.p i))

def skew (r : ℕ) : Set (Matrix I I K) :=
  {a | P.adj a + a = 0 ∧ ∀ i j, P.w i - P.w j ≠ (r : ℤ) → a i j = 0}

def part (r : ℕ) (g : Matrix I I K) : Matrix I I K :=
  Matrix.of fun i j => if P.w i - P.w j = (r : ℤ) then g i j else 0

variable [Fintype I] {r : ℕ} (hr : 0 < r)

def level (r : ℕ) : Set (Matrix I I K) :=
  {g | (∀ i j, P.w i - P.w j < (r : ℤ) → (g - 1) i j = 0) ∧ P.adj g * g = 1}

def correct (g : Matrix I I K) : Matrix I I K :=
  g * (1 - P.t • (P.adj g * g - 1))

def liftMatrix (a : Matrix I I K) : Matrix I I K := (P.correct^[P.d+1]) (1+a)

include hr in
theorem level_laws :
    (1 : Matrix I I K) ∈ P.level r ∧
    (∀ g ∈ P.level r, P.adj g ∈ P.level r ∧ g * P.adj g = 1 ∧ (g-1)^(P.d+1) = 0) ∧
    (∀ g ∈ P.level r, ∀ h ∈ P.level r, g*h ∈ P.level r) ∧
    (∃ V : Submodule F (Matrix I I K), (V : Set _) = P.skew r) ∧
    (∀ g ∈ P.level r, P.part r g ∈ P.skew r ∧
      (P.part r g = 0 ↔ g ∈ P.level (r+1)) ∧
      ∀ h ∈ P.level r, P.part r (g*h) = P.part r g + P.part r h) ∧
    (∀ a ∈ P.skew r, P.liftMatrix a ∈ P.level r ∧ P.part r (P.liftMatrix a) = a) ∧
    (P.d < r → P.level r = {(1 : Matrix I I K)}) := by
  have h := Conjectures.LanglandsBridges.V28Part4UnitaryWeightFiltration F K I
    P.bar P.t P.eps P.p P.e P.w P.d P.invol P.trace_one P.sign P.paired P.weight P.bound
  obtain ⟨h1,hi,hm,_,hv,hq,hs,_,hd⟩ := h.2.2 r hr
  exact ⟨h1,hi,hm,hv,hq,hs,hd⟩

def group (hr : 0 < r) : Subgroup (Matrix I I K)ˣ where
  carrier := {u | u.val ∈ P.level r}
  one_mem' := (P.level_laws hr).1
  mul_mem' := fun {a b} ha hb => (P.level_laws hr).2.2.1 a.val ha b.val hb
  inv_mem' := by
    intro u hu
    have h := (P.level_laws hr).2.1 u.val hu
    change (↑u⁻¹ : Matrix I I K) ∈ P.level r
    rw [Units.inv_eq_of_mul_eq_one_right h.2.1]
    exact h.1

theorem mem_group (u : (Matrix I I K)ˣ) : u ∈ P.group hr ↔ u.val ∈ P.level r := Iff.rfl

def space (hr : 0 < r) : Submodule F (Matrix I I K) :=
  (P.level_laws hr).2.2.2.1.choose

theorem mem_space (a : Matrix I I K) : a ∈ P.space hr ↔ a ∈ P.skew r :=
  Set.ext_iff.mp (P.level_laws hr).2.2.2.1.choose_spec a

def leading (g : P.group hr) : P.space hr :=
  ⟨P.part r g.val.val, (P.mem_space hr _).mpr
    ((P.level_laws hr).2.2.2.2.1 g.val.val g.property).1⟩

def projection : P.group hr →* Multiplicative (P.space hr) :=
  MonoidHom.mk' (fun g => Multiplicative.ofAdd (P.leading hr g)) (by
    intro g h
    apply congrArg Multiplicative.ofAdd
    apply Subtype.ext
    exact ((P.level_laws hr).2.2.2.2.1 g.val.val g.property).2.2 h.val.val h.property)

theorem projection_apply (g : P.group hr) :
    (P.projection hr g).toAdd.val = P.part r g.val.val := rfl

theorem kernel_iff (g : P.group hr) :
    g ∈ (P.projection hr).ker ↔ g.val ∈ P.group (Nat.succ_pos r) := by
  rw [MonoidHom.mem_ker]
  exact (Multiplicative.toAdd.injective.eq_iff.symm.trans
    (Subtype.val_injective.eq_iff.symm.trans
      ((P.level_laws hr).2.2.2.2.1 g.val.val g.property).2.1))

def sectionMap (x : Multiplicative (P.space hr)) : P.group hr :=
  let a := x.toAdd.val
  let g := P.liftMatrix a
  have hg : g ∈ P.level r :=
    ((P.level_laws hr).2.2.2.2.2.1 a ((P.mem_space hr _).mp x.toAdd.property)).1
  ⟨⟨g,P.adj g,((P.level_laws hr).2.1 g hg).2.1,hg.2⟩,hg⟩

theorem split : Function.RightInverse (P.sectionMap hr) (P.projection hr) := by
  intro x
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  exact ((P.level_laws hr).2.2.2.2.2.1 _ ((P.mem_space hr _).mp x.toAdd.property)).2

def intoNext : (P.projection hr).ker →* P.group (Nat.succ_pos r) :=
  MonoidHom.mk' (fun u => ⟨u.val.val,(P.kernel_iff hr u.val).mp u.property⟩) (by
    intro x y
    rfl)

theorem intoNext_bijective : Function.Bijective (P.intoNext hr) := by
  constructor
  · intro x y h
    have he := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext he)
  · intro y
    have h : y.val ∈ P.group hr := by
      have a := (P.mem_group (Nat.succ_pos r) y.val).mp y.property
      exact ⟨fun i j hij => a.1 i j (by omega), a.2⟩
    exact ⟨⟨⟨y.val,h⟩,(P.kernel_iff hr _).mpr y.property⟩, rfl⟩

theorem trivial_above (hd : P.d < r) (g : P.group hr) : g = 1 := by
  apply Subtype.ext
  apply Units.ext
  have h := (P.mem_group hr g.val).mp g.property
  rw [(P.level_laws hr).2.2.2.2.2.2 hd] at h
  exact h

theorem exponent (p : ℕ) [CharP K p] (n : ℕ) (hd : P.d < r + n)
    (g : P.group hr) : g ^ (p ^ n) = 1 := by
  induction n generalizing r with
  | zero =>
    rw [P.trivial_above hr (by omega) g, one_pow]
  | succ n ih =>
    rw [pow_succ']
    apply exponent_extension (P.projection hr) _ _ g
    · intro x
      apply Multiplicative.toAdd.injective
      apply Subtype.ext
      change (p • x.toAdd.val) = 0
      ext i j
      rw [Matrix.smul_apply, nsmul_eq_mul, CharP.cast_eq_zero K p, zero_mul, Matrix.zero_apply]
    · intro x
      apply (P.intoNext_bijective hr).1
      rw [map_pow,map_one]
      exact ih (Nat.succ_pos r) (by omega) _

variable [TopologicalSpace K] [IsTopologicalRing K] (hb : Continuous P.bar)

omit [Fintype I] in
include hb in
theorem continuous_adj : Continuous P.adj := by
  apply continuous_matrix
  intro i j
  exact continuous_const.mul (hb.comp (continuous_id.matrix_elem (P.p j) (P.p i)))

include hb in
theorem continuous_lift : Continuous P.liftMatrix := by
  have h : Continuous P.correct :=
    continuous_id.mul (continuous_const.sub ((continuous_const (y := P.t)).smul
      (((P.continuous_adj hb).mul continuous_id).sub continuous_const)))
  exact (h.iterate (P.d+1)).comp (continuous_const.add continuous_id)

omit [IsTopologicalRing K] in
theorem continuous_projection : Continuous (P.projection hr) := by
  apply continuous_ofAdd.comp
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  exact ((Units.continuous_val.comp continuous_subtype_val).matrix_elem i j).if_const
    _ continuous_const

include hb in
theorem continuous_section : Continuous (P.sectionMap hr) := by
  have hc : Continuous (fun x : Multiplicative (P.space hr) => P.liftMatrix x.toAdd.val) :=
    (P.continuous_lift hb).comp (continuous_subtype_val.comp continuous_toAdd)
  apply Continuous.subtype_mk
  exact Units.continuous_iff.mpr ⟨hc, (P.continuous_adj hb).comp hc⟩

include hb in
theorem quotient_map : IsQuotientMap (P.projection hr) := by
  refine isQuotientMap_iff_isClosed.mpr ⟨(P.split hr).surjective, fun S => ⟨fun h =>
    h.preimage (P.continuous_projection hr), fun h => ?_⟩⟩
  have h' := h.preimage (P.continuous_section hr hb)
  change IsClosed (((P.projection hr) ∘ P.sectionMap hr) ⁻¹' S) at h'
  rwa [(P.split hr).comp_eq_id, Set.preimage_id] at h'

include hb in
theorem open_projection : IsOpenMap (P.projection hr) :=
  projection_open _ (P.quotient_map hr hb)

omit [IsTopologicalRing K] in
theorem locally_constant (p : ℕ) [CharP K p] (hp : 0 < p)
    (χ : P.group hr →* ℂ) (hc : Continuous χ) : IsLocallyConstant χ :=
  character_lc χ hc (pow_pos hp (P.d+1)) (P.exponent hr p _ (by omega))

variable [T2Space K]

include hb in
theorem closed_group : IsClosed (P.group hr : Set (Matrix I I K)ˣ) := by
  have h : IsClosed (P.level r) := by
    unfold level
    rw [Set.ofPred_and]
    apply IsClosed.inter
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_eq ((continuous_id.sub continuous_const).matrix_elem i j) continuous_const
    · exact isClosed_eq ((P.continuous_adj hb).mul continuous_id) continuous_const
  exact h.preimage Units.continuous_val

include hb in
theorem closed_space : IsClosed (P.space hr : Set (Matrix I I K)) := by
  rw [show (P.space hr : Set _) = P.skew r from Set.ext (P.mem_space hr)]
  unfold skew
  rw [Set.ofPred_and]
  apply IsClosed.inter
  · exact isClosed_eq ((P.continuous_adj hb).add continuous_id) continuous_const
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (continuous_id.matrix_elem i j) continuous_const

include hb in
theorem intoNext_closed : IsClosedEmbedding (P.intoNext hr) := by
  have : T1Space (Multiplicative (P.space hr)) := (Homeomorph.ofAdd (X := P.space hr)).t1Space
  have hk : IsClosed ((P.projection hr).ker : Set (P.group hr)) :=
    isClosed_singleton.preimage (P.continuous_projection hr)
  exact IsClosedEmbedding.of_comp IsEmbedding.subtypeVal
    ((P.closed_group hr hb).isClosedEmbedding_subtypeVal.comp hk.isClosedEmbedding_subtypeVal)

def entries : Multiplicative (P.space hr) →* (I → I → Multiplicative K) :=
  MonoidHom.mk' (fun x i j => Multiplicative.ofAdd (x.toAdd.val i j)) (by
    intro x y
    rfl)

include hb in
theorem entries_closed : IsClosedEmbedding (P.entries hr) :=
  (P.closed_space hr hb).isClosedEmbedding_subtypeVal

theorem pullback_exhaustion {A B : Type*} [Group A] [Group B] [TopologicalSpace A]
    [TopologicalSpace B] (f : A →* B) (hf : IsClosedEmbedding f) (h : UnipotentPeriodAverage.CompactExhaustion B) :
    UnipotentPeriodAverage.CompactExhaustion A := by
  intro C hc
  obtain ⟨U,ho,hu,hs⟩ := h _ (hc.image hf.continuous)
  exact ⟨U.comap f, ho.preimage hf.continuous, hf.isCompact_preimage hu,
    Set.image_subset_iff.mp hs⟩

variable (hK : UnipotentPeriodAverage.CompactExhaustion (Multiplicative K))

include hb hK in
theorem space_exhaustion : UnipotentPeriodAverage.CompactExhaustion (Multiplicative (P.space hr)) :=
  pullback_exhaustion _ (P.entries_closed hr hb) (pi_exhaustion I (pi_exhaustion I hK))

include hb hK in
theorem exhaustion : UnipotentPeriodAverage.CompactExhaustion (P.group hr) := by
  have : WeaklyLocallyCompactSpace K := by
    constructor
    intro x
    obtain ⟨U,ho,hu,hs⟩ := hK _ (isCompact_singleton (x := Multiplicative.ofAdd x))
    exact ⟨_,hu,ho.mem_nhds (hs (Set.mem_singleton _))⟩
  have : WeaklyLocallyCompactSpace (Matrix I I K) :=
    inferInstanceAs (WeaklyLocallyCompactSpace (I → I → K))
  suffices ∀ n : ℕ, P.d < r + n → UnipotentPeriodAverage.CompactExhaustion (P.group hr) from this (P.d+1) (by omega)
  intro n
  induction n generalizing r with
  | zero =>
    intro hd C _
    have hs : (⊤ : Subgroup (P.group hr)) = ({1} : Set (P.group hr)) := by
      ext x
      simp [P.trivial_above hr (by omega) x]
    refine ⟨⊤,isOpen_univ,?_,Set.subset_univ C⟩
    rw [hs]
    exact isCompact_singleton
  | succ n ih =>
    intro hd
    have : WeaklyLocallyCompactSpace (P.group hr) :=
      (P.closed_group hr hb).isClosedEmbedding_subtypeVal.weaklyLocallyCompactSpace
    have : T1Space (Multiplicative (P.space hr)) := (Homeomorph.ofAdd (X := P.space hr)).t1Space
    exact UnipotentGroupExtension.extension (P.projection hr) (P.quotient_map hr hb)
      (pullback_exhaustion _ (P.intoNext_closed hr hb) (ih (Nat.succ_pos r) (by omega)))
      (P.space_exhaustion hr hb hK)

theorem compact_comap {A B : Type*} [Group A] [Group B] [TopologicalSpace A]
    [TopologicalSpace B] [IsTopologicalGroup B] (j : A →* B) (hj : IsClosedEmbedding j)
    (hs : Function.Surjective j) (Δ : Subgroup B) [CompactSpace (B ⧸ Δ)]
    (he : UnipotentPeriodAverage.CompactExhaustion B) :
    CompactSpace (A ⧸ Δ.comap j) := by
  obtain ⟨U,hu,h⟩ := UnipotentPeriodAverage.compact_representatives Δ he
  let p : A → A ⧸ Δ.comap j := QuotientGroup.mk
  have hp : p '' (j ⁻¹' (U : Set B)) = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨γ,hγ,b,hb'⟩ := h (j x⁻¹)
    obtain ⟨a,ha⟩ := hs b.val
    refine ⟨a⁻¹, ?_, ?_⟩
    · change j a⁻¹ ∈ U
      rw [map_inv, ha]
      exact U.inv_mem b.property
    apply QuotientGroup.eq.mpr
    change j ((a⁻¹)⁻¹ * x) ∈ Δ
    rw [inv_inv, map_mul, ha]
    have e : γ * (b.val * j x) = 1 := by
      rw [← mul_assoc, ← hb', ← map_mul, inv_mul_cancel, map_one]
    rw [eq_inv_of_mul_eq_one_right e]
    exact Δ.inv_mem hγ
  apply isCompact_univ_iff.mp
  rw [← hp]
  exact (hj.isCompact_preimage hu).image QuotientGroup.continuous_mk

include hb hK in
theorem compact_quotient (Γ : Subgroup (Matrix I I K)ˣ)
    (hΓ : ∀ s : ℕ, ∀ hs : 0 < s, r ≤ s → s ≤ P.d →
      CompactSpace (Multiplicative (P.space hs) ⧸ (Γ.subgroupOf (P.group hs)).map (P.projection hs))) :
    CompactSpace (P.group hr ⧸ Γ.subgroupOf (P.group hr)) := by
  suffices ∀ n : ℕ, P.d < r + n →
      CompactSpace (P.group hr ⧸ Γ.subgroupOf (P.group hr)) from this (P.d+1) (by omega)
  intro n
  induction n generalizing r with
  | zero =>
    intro hd
    have : Subsingleton (P.group hr) :=
      ⟨fun x y => (P.trivial_above hr (by omega) x).trans (P.trivial_above hr (by omega) y).symm⟩
    infer_instance
  | succ n ih =>
    intro hd
    by_cases hrd : r ≤ P.d
    · have : WeaklyLocallyCompactSpace (P.group hr) := by
        constructor
        intro x
        obtain ⟨U,ho,hu,hs⟩ := P.exhaustion hr hb hK _ (isCompact_singleton (x := x))
        exact ⟨_,hu,ho.mem_nhds (hs (Set.mem_singleton _))⟩
      have eh := P.exhaustion (Nat.succ_pos r) hb hK
      have : CompactSpace (P.group (Nat.succ_pos r) ⧸ Γ.subgroupOf (P.group (Nat.succ_pos r))) :=
        ih (Nat.succ_pos r) (fun s hs hsd => hΓ s hs (by omega)) (by omega)
      have : CompactSpace ((P.projection hr).ker ⧸
          (Γ.subgroupOf (P.group hr)).subgroupOf (P.projection hr).ker) :=
        compact_comap _ (P.intoNext_closed hr hb) (P.intoNext_bijective hr).surjective
          (Γ.subgroupOf (P.group (Nat.succ_pos r))) eh
      have := hΓ r hr le_rfl hrd
      exact UnipotentGroupExtension.quotient_compact (P.projection hr) (P.quotient_map hr hb)
        (pullback_exhaustion _ (P.intoNext_closed hr hb) eh) (P.space_exhaustion hr hb hK)
        (Γ.subgroupOf (P.group hr))
    · exact ih hr hΓ (by omega)

end Pattern
end Liuxiv.UnitaryWeightQuotient
