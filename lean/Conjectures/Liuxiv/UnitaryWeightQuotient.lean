import Conjectures.LanglandsBridges.V28Part4UnitaryWeightFiltration
import Conjectures.Liuxiv.UnipotentGroupExtension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Group.Units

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
  obtain ⟨h1, h2, h3, _, h4, h5, h6, _, h7⟩ :=
    (Conjectures.LanglandsBridges.V28Part4UnitaryWeightFiltration F K I P.bar P.t P.eps
      P.p P.e P.w P.d P.invol P.trace_one P.sign P.paired P.weight P.bound).2.2 r hr
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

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

theorem mem_space (a : Matrix I I K) : a ∈ P.space hr ↔ a ∈ P.skew r := by
  change a ∈ (P.space hr : Set _) ↔ _
  rw [show (P.space hr : Set _) = P.skew r from (P.level_laws hr).2.2.2.1.choose_spec]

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
  rw [MonoidHom.mem_ker, ← Multiplicative.toAdd.injective.eq_iff, Subtype.ext_iff]
  exact ((P.level_laws hr).2.2.2.2.1 g.val.val g.property).2.1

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
  refine ⟨fun x y he => Subtype.ext (Subtype.ext (congrArg (fun z : P.group (Nat.succ_pos r) => z.val) he)), ?_⟩
  intro y
  have hy : y.val.val ∈ P.level (r+1) := y.property
  let g : P.group hr := ⟨y.val, ⟨fun i j hij => hy.1 i j (by omega), hy.2⟩⟩
  exact ⟨⟨g, (P.kernel_iff hr g).mpr y.property⟩, rfl⟩

theorem trivial_above (hd : P.d < r) (g : P.group hr) : g = 1 := by
  have hg : g.val.val ∈ P.level r := g.property
  rw [(P.level_laws hr).2.2.2.2.2.2 hd] at hg
  exact Subtype.ext (Units.ext (show g.val.val = 1 from hg))

theorem exponent (p : ℕ) [CharP K p] (n : ℕ) (hd : P.d < r + n)
    (g : P.group hr) : g ^ (p ^ n) = 1 := by
  induction n generalizing r with
  | zero =>
    rw [pow_zero, pow_one]
    exact P.trivial_above hr hd g
  | succ n ih =>
    rw [pow_succ', pow_mul]
    have hk : g ^ p ∈ (P.projection hr).ker := by
      rw [MonoidHom.mem_ker, map_pow]
      apply Multiplicative.toAdd.injective
      change p • (P.projection hr g).toAdd = 0
      apply Subtype.ext
      change p • (P.projection hr g).toAdd.val = (0 : Matrix I I K)
      ext i j
      simp [Matrix.smul_apply, nsmul_eq_mul]
    let y : P.group (Nat.succ_pos r) := ⟨(g ^ p).val, (P.kernel_iff hr _).mp hk⟩
    have he := ih (Nat.succ_pos r) (by omega) y
    apply Subtype.ext
    exact congrArg (fun z : P.group (Nat.succ_pos r) => z.val) he

variable [TopologicalSpace K] [IsTopologicalRing K] (hb : Continuous P.bar)

omit [Fintype I] in
include hb in
theorem continuous_adj : Continuous P.adj := by
  apply continuous_matrix
  intro i j
  exact continuous_const.mul (hb.comp (continuous_id.matrix_elem (P.p j) (P.p i)))

include hb in
theorem continuous_lift : Continuous P.liftMatrix := by
  have hm : Continuous (fun g => P.adj g * g - 1) :=
    ((P.continuous_adj hb).mul continuous_id).sub continuous_const
  have ht : Continuous (fun g => P.t • (P.adj g * g - 1)) := by
    apply continuous_matrix
    intro i j
    exact continuous_const.mul (hm.matrix_elem i j)
  have hc : Continuous P.correct := continuous_id.mul (continuous_const.sub ht)
  exact (hc.iterate _).comp (continuous_const.add continuous_id)

omit [IsTopologicalRing K] in
theorem continuous_projection : Continuous (P.projection hr) := by
  change Continuous (P.leading hr)
  apply continuous_induced_rng.mpr
  change Continuous (fun g : P.group hr => P.part r g.val.val)
  apply continuous_matrix
  intro i j
  simp only [part, Matrix.of_apply]
  split_ifs
  · exact (Units.continuous_val.comp continuous_subtype_val).matrix_elem i j
  · exact continuous_const

include hb in
theorem continuous_section : Continuous (P.sectionMap hr) := by
  have hv : Continuous (fun x : Multiplicative (P.space hr) => P.liftMatrix x.toAdd.val) :=
    (P.continuous_lift hb).comp (show Continuous (fun x : Multiplicative (P.space hr) =>
      x.toAdd.val) from continuous_subtype_val)
  apply continuous_induced_rng.mpr
  exact Units.continuous_iff.mpr ⟨hv, (P.continuous_adj hb).comp hv⟩

include hb in
theorem quotient_map : IsQuotientMap (P.projection hr) :=
  IsQuotientMap.of_inverse (P.continuous_section hr hb) (P.continuous_projection hr) (P.split hr)

include hb in
theorem open_projection : IsOpenMap (P.projection hr) :=
  projection_open _ (P.quotient_map hr hb)

omit [IsTopologicalRing K] in
theorem locally_constant (p : ℕ) [CharP K p] (hp : 0 < p)
    (χ : P.group hr →* ℂ) (hc : Continuous χ) : IsLocallyConstant χ :=
  character_lc χ hc (pow_pos hp (P.d + 1)) (P.exponent hr p _ (by omega))

variable [T2Space K]

include hb in
theorem closed_group : IsClosed (P.group hr : Set (Matrix I I K)ˣ) := by
  have h : IsClosed (P.level r) := by
    unfold level
    rw [Set.ofPred_and]
    apply IsClosed.inter
    · simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_eq ((continuous_id.sub continuous_const).matrix_elem i j) continuous_const
    · exact isClosed_eq ((P.continuous_adj hb).mul continuous_id) continuous_const
  exact h.preimage Units.continuous_val

include hb in
theorem closed_space : IsClosed (P.space hr : Set (Matrix I I K)) := by
  rw [show (P.space hr : Set _) = P.skew r from (P.level_laws hr).2.2.2.1.choose_spec]
  unfold skew
  rw [Set.ofPred_and]
  apply IsClosed.inter
  · exact isClosed_eq ((P.continuous_adj hb).add continuous_id) continuous_const
  · simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (continuous_id.matrix_elem i j) continuous_const

include hb in
theorem intoNext_closed : IsClosedEmbedding (P.intoNext hr) := by
  have : T1Space (Multiplicative (P.space hr)) := inferInstanceAs (T1Space (P.space hr))
  have hk : IsClosed ((P.projection hr).ker : Set (P.group hr)) :=
    isClosed_singleton.preimage (P.continuous_projection hr)
  exact IsClosedEmbedding.of_comp (g := (Subtype.val : P.group (Nat.succ_pos r) → _))
    IsEmbedding.subtypeVal ((P.closed_group hr hb).isClosedEmbedding_subtypeVal.comp
      hk.isClosedEmbedding_subtypeVal)

def entries : Multiplicative (P.space hr) →* (I → I → Multiplicative K) :=
  MonoidHom.mk' (fun x i j => Multiplicative.ofAdd (x.toAdd.val i j)) (by
    intro x y
    rfl)

include hb in
theorem entries_closed : IsClosedEmbedding (P.entries hr) := by
  exact (P.closed_space hr hb).isClosedEmbedding_subtypeVal

theorem pullback_exhaustion {A B : Type*} [Group A] [Group B] [TopologicalSpace A]
    [TopologicalSpace B] (f : A →* B) (hf : IsClosedEmbedding f) (h : UnipotentPeriodAverage.CompactExhaustion B) :
    UnipotentPeriodAverage.CompactExhaustion A := by
  intro C hc
  obtain ⟨L, ho, hl, hs⟩ := h _ (hc.image hf.continuous)
  exact ⟨L.comap f, ho.preimage hf.continuous, hf.isCompact_preimage hl,
    fun _ hx => hs (Set.mem_image_of_mem _ hx)⟩

variable (hK : UnipotentPeriodAverage.CompactExhaustion (Multiplicative K))

include hb hK in
theorem space_exhaustion : UnipotentPeriodAverage.CompactExhaustion (Multiplicative (P.space hr)) :=
  pullback_exhaustion _ (P.entries_closed hr hb) (pi_exhaustion I (pi_exhaustion I hK))

include hb hK in
private theorem localCompact : WeaklyLocallyCompactSpace (P.group hr) := by
  obtain ⟨L, ho, hl, _⟩ := hK ∅ isCompact_empty
  have : LocallyCompactSpace (Multiplicative K) :=
    hl.locallyCompactSpace_of_mem_nhds_of_group (ho.mem_nhds L.one_mem)
  have : LocallyCompactSpace K := inferInstanceAs (LocallyCompactSpace (Multiplicative K))
  have : LocallyCompactSpace (Matrix I I K) := inferInstanceAs (LocallyCompactSpace (I → I → K))
  have : LocallyCompactSpace (Matrix I I K)ˣ :=
    Units.isClosedEmbedding_embedProduct.locallyCompactSpace
  exact (P.closed_group hr hb).isClosedEmbedding_subtypeVal.weaklyLocallyCompactSpace

include hb hK in
theorem exhaustion : UnipotentPeriodAverage.CompactExhaustion (P.group hr) := by
  suffices ∀ n, P.d < r + n → UnipotentPeriodAverage.CompactExhaustion (P.group hr) from
    this (P.d + 1) (by omega)
  intro n
  induction n generalizing r with
  | zero =>
    intro hd C _
    have : Subsingleton (P.group hr) := ⟨fun g h => (P.trivial_above hr hd g).trans
      (P.trivial_above hr hd h).symm⟩
    exact ⟨⊤, isOpen_univ, isCompact_univ, Set.subset_univ C⟩
  | succ n ih =>
    intro hd
    have := P.localCompact hr hb hK
    have : T1Space (Multiplicative (P.space hr)) := inferInstanceAs (T1Space (P.space hr))
    exact extension _ (P.quotient_map hr hb) (pullback_exhaustion _ (P.intoNext_closed hr hb)
      (ih (Nat.succ_pos r) (by omega))) (P.space_exhaustion hr hb hK)

theorem compact_comap {A B : Type*} [Group A] [Group B] [TopologicalSpace A]
    [TopologicalSpace B] [IsTopologicalGroup B] (j : A →* B) (hj : IsClosedEmbedding j)
    (hs : Function.Surjective j) (Δ : Subgroup B) [CompactSpace (B ⧸ Δ)]
    (he : UnipotentPeriodAverage.CompactExhaustion B) :
    CompactSpace (A ⧸ Δ.comap j) := by
  obtain ⟨L, hl, hL⟩ := compact_representatives Δ he
  let q : A → A ⧸ Δ.comap j := QuotientGroup.mk
  have hcov : q '' (j ⁻¹' (L : Set B)) = univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨δ, hδ, l, heq⟩ := hL (j a)⁻¹
    obtain ⟨x, hx⟩ := hs l.val⁻¹
    refine ⟨x, show j x ∈ L by rw [hx]; exact L.inv_mem l.property, QuotientGroup.eq.mpr ?_⟩
    change j (x⁻¹ * a) ∈ Δ
    rw [map_mul, map_inv, hx, inv_inv, show j a = l.val⁻¹ * δ⁻¹ from by
      simpa only [inv_inv, mul_inv_rev] using congrArg Inv.inv heq, mul_inv_cancel_left]
    exact Δ.inv_mem hδ
  apply isCompact_univ_iff.mp
  rw [← hcov]
  exact (hj.isCompact_preimage hl).image QuotientGroup.continuous_mk

include hb hK in
theorem compact_quotient (Γ : Subgroup (Matrix I I K)ˣ)
    (hΓ : ∀ s : ℕ, ∀ hs : 0 < s, r ≤ s → s ≤ P.d →
      CompactSpace (Multiplicative (P.space hs) ⧸ (Γ.subgroupOf (P.group hs)).map (P.projection hs))) :
    CompactSpace (P.group hr ⧸ Γ.subgroupOf (P.group hr)) := by
  suffices ∀ n, P.d < r + n → CompactSpace (P.group hr ⧸ Γ.subgroupOf (P.group hr)) from
    this (P.d + 1) (by omega)
  intro n
  induction n generalizing r with
  | zero =>
    intro hd
    have : Subsingleton (P.group hr) := ⟨fun g h => (P.trivial_above hr hd g).trans
      (P.trivial_above hr hd h).symm⟩
    infer_instance
  | succ n ih =>
    intro hd
    by_cases hle : r ≤ P.d
    · have := P.localCompact hr hb hK
      have := hΓ r hr le_rfl hle
      have hi := ih (Nat.succ_pos r) (fun s hs h => hΓ s hs (by omega)) (by omega)
      have hk : CompactSpace ((P.projection hr).ker ⧸
          (Γ.subgroupOf (P.group hr)).subgroupOf (P.projection hr).ker) :=
        compact_comap _ (P.intoNext_closed hr hb) (P.intoNext_bijective hr).2
          (Γ.subgroupOf (P.group (Nat.succ_pos r))) (P.exhaustion (Nat.succ_pos r) hb hK)
      exact quotient_compact _ (P.quotient_map hr hb)
        (pullback_exhaustion _ (P.intoNext_closed hr hb) (P.exhaustion (Nat.succ_pos r) hb hK))
        (P.space_exhaustion hr hb hK) _
    · have : Subsingleton (P.group hr) := ⟨fun g h => (P.trivial_above hr (by omega) g).trans
        (P.trivial_above hr (by omega) h).symm⟩
      infer_instance

end Pattern
end Liuxiv.UnitaryWeightQuotient
