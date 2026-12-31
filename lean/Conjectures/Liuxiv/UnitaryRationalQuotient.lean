import Conjectures.Liuxiv.PeriodIntegrationStages
import Conjectures.Liuxiv.UnipotentQuotientMeasure
import Conjectures.Liuxiv.UnitaryWeightQuotient

/-!
# Rational points in the full positive-weight filtration

Liu, 2612.0205v1, p. 145, proof of Theorem 6.11. A trace-one element
gives an additive retraction to the skew layer even in characteristic two.
The polynomial lifts preserve a stable subring. We identify the image
of its matrix subgroup exactly, obtain compact representatives, and
specialize to the principal subring of the function-field adeles.
Integration along the successive vector quotients is a normalized average.
A kernel coordinate is multiplied on the left of the polynomial lift.
In the twisted period the character remains inside the integral.
-/

noncomputable section

open Topology Set
open scoped Classical
namespace Liuxiv.UnitaryRationalQuotient
open UnitaryWeightQuotient UnipotentPeriodAverage UnipotentGroupExtension
  PrincipalAdeleDiscreteness

variable {F K I : Type} [Field F] [CommRing K] [Algebra F K]
    (P : Pattern F K I) (S : Subring K)

structure DefinedOver : Prop where
  scalar : P.t ∈ S
  signs : ∀ i, P.e i ∈ S
  stable : ∀ a ∈ S, P.bar a ∈ S

theorem adj_adj (x : Matrix I I K) : P.adj (P.adj x) = x := by
  ext i j
  have hi := P.paired i
  have hj := P.paired j
  simp only [Pattern.adj, Matrix.of_apply, map_mul, P.invol, hi.1, hj.1, hi.2.2.2,
    hj.2.2.2, hi.2.2.1, hj.2.2.1]
  have he : P.bar P.eps * P.bar P.eps = 1 := by rw [← map_mul, P.sign, map_one]
  calc
    _ = (P.bar P.eps * P.bar P.eps) * (P.e i * P.e i) * (P.e j * P.e j) * x i j := by ring
    _ = x i j := by rw [he, hi.2.1, hj.2.1, one_mul, one_mul, one_mul]

theorem adj_sub (x y : Matrix I I K) :
    P.adj (x-y) = P.adj x - P.adj y := by
  ext i j
  simp only [Pattern.adj, Matrix.of_apply, Matrix.sub_apply, map_sub, mul_sub]

theorem adj_smul (a : K) (x : Matrix I I K) :
    P.adj (a • x) = P.bar a • P.adj x := by
  ext i j
  simp only [Pattern.adj, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  ring

def retract (r : ℕ) (x : Matrix I I K) : Matrix I I K :=
  let a := P.t • P.part r x
  a - P.adj a

theorem retract_mem (r : ℕ) (x : Matrix I I K) :
    retract P r x ∈ P.skew r := by
  constructor
  · unfold retract
    dsimp only
    rw [adj_sub, adj_adj, sub_add_sub_cancel, sub_self]
  · intro i j h
    have h' : P.w (P.p j) - P.w (P.p i) ≠ (r : ℤ) := by
      have := P.weight i j
      omega
    simp [retract, Pattern.adj, Pattern.part, h, h']

theorem retract_fixed (r : ℕ) (x : Matrix I I K) (hx : x ∈ P.skew r) :
    retract P r x = x := by
  have hp : P.part r x = x := by
    ext i j
    simp only [Pattern.part, Matrix.of_apply]
    split
    · rfl
    · exact (hx.2 i j ‹_›).symm
  have ha : P.adj x = -x := eq_neg_of_add_eq_zero_left hx.1
  unfold retract
  dsimp only
  rw [hp, adj_smul, ha, smul_neg, sub_neg_eq_add, ← add_smul, P.trace_one, one_smul]

variable [Fintype I] {r : ℕ} (hr : 0 < r) (h : DefinedOver P S)

def arithmetic (I : Type) [Fintype I] : Subgroup (Matrix I I K)ˣ :=
  S.matrix.toSubmonoid.units

theorem part_mem (r : ℕ) (x : Matrix I I K) (hx : x ∈ S.matrix) :
    P.part r x ∈ S.matrix := by
  intro i j
  simp only [Pattern.part, Matrix.of_apply]
  split
  · exact hx i j
  · exact S.zero_mem

include h in
theorem adj_mem (x : Matrix I I K) (hx : x ∈ S.matrix) :
    P.adj x ∈ S.matrix := by
  intro i j
  exact S.mul_mem (S.mul_mem (h.signs i) (h.signs j)) (h.stable _ (hx _ _))

include h in
theorem scale_mem (x : Matrix I I K) (hx : x ∈ S.matrix) :
    P.t • x ∈ S.matrix := by
  intro i j
  exact S.mul_mem h.scalar (hx i j)

include h in
theorem retract_matrix (r : ℕ) (x : Matrix I I K) (hx : x ∈ S.matrix) :
    retract P r x ∈ S.matrix := by
  have ht := scale_mem P S h _ (part_mem P S r x hx)
  exact S.matrix.sub_mem ht (adj_mem P S h _ ht)

include h in
theorem lift_mem (x : Matrix I I K) (hx : x ∈ S.matrix) :
    P.liftMatrix x ∈ S.matrix := by
  suffices ∀ n : ℕ, (P.correct^[n]) (1+x) ∈ S.matrix from this _
  intro n
  induction n with
  | zero => exact S.matrix.add_mem S.matrix.one_mem hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact S.matrix.mul_mem ih (S.matrix.sub_mem S.matrix.one_mem
      (scale_mem P S h _ (S.matrix.sub_mem (S.matrix.mul_mem (adj_mem P S h _ ih) ih)
        S.matrix.one_mem)))

include h in
theorem section_mem (x : Multiplicative (P.space hr)) (hx : x.toAdd.val ∈ S.matrix) :
    (P.sectionMap hr x).val ∈ arithmetic S I :=
  ⟨lift_mem P S h _ hx, adj_mem P S h _ (lift_mem P S h _ hx)⟩

include h in
theorem image_iff (x : Multiplicative (P.space hr)) :
    x ∈ ((arithmetic S I).subgroupOf (P.group hr)).map (P.projection hr) ↔
      x.toAdd.val ∈ S.matrix := by
  constructor
  · rintro ⟨g,hg,rfl⟩
    rw [P.projection_apply hr]
    exact part_mem P S r _ hg.1
  · intro hx
    exact ⟨P.sectionMap hr x,section_mem P S hr h x hx,P.split hr x⟩

def coords (K I : Type) [CommRing K] :
    (I → I → Multiplicative K) → Matrix I I K :=
  fun x => Matrix.of fun i j => (x i j).toAdd

omit [Fintype I] in
theorem part_add (r : ℕ) (x y : Matrix I I K) :
    P.part r (x + y) = P.part r x + P.part r y := by
  ext i j
  by_cases e : P.w i - P.w j = (r : ℤ) <;> simp [Pattern.part,e]

omit [Fintype I] in
theorem retract_add (r : ℕ) (x y : Matrix I I K) :
    retract P r (x + y) = retract P r x + retract P r y := by
  have ha (a b : Matrix I I K) : P.adj (a+b) = P.adj a + P.adj b := by
    ext i j
    simp only [Pattern.adj, Matrix.of_apply, Matrix.add_apply, map_add, mul_add]
  unfold retract
  dsimp only
  rw [part_add, smul_add, ha]
  abel

def project : (I → I → Multiplicative K) →* Multiplicative (P.space hr) :=
  MonoidHom.mk' (fun a => Multiplicative.ofAdd ⟨retract P r (coords K I a),
    (P.mem_space hr _).mpr (retract_mem P r _)⟩) (by
      intro a b
      apply Multiplicative.toAdd.injective
      apply Subtype.ext
      exact retract_add P r (coords K I a) (coords K I b))

theorem project_entries (x : Multiplicative (P.space hr)) :
    project P hr (P.entries hr x) = x := by
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  exact retract_fixed P r x.toAdd.val ((P.mem_space hr _).mp x.toAdd.property)

variable [TopologicalSpace K] [IsTopologicalRing K] (hb : Continuous P.bar)

include hb in
theorem continuous_project : Continuous (project P hr) := by
  have ha : Continuous (fun x : I → I → Multiplicative K => P.part r (coords K I x)) := by
    apply continuous_matrix
    intro i j
    exact (continuous_toAdd.comp ((continuous_apply j).comp
      (continuous_apply i))).if_const _ continuous_const
  have ht := (continuous_const (y := P.t)).smul ha
  exact continuous_ofAdd.comp ((ht.sub ((P.continuous_adj hb).comp ht)).subtype_mk _)

omit [IsTopologicalRing K] in
theorem discrete [DiscreteTopology S] :
    DiscreteTopology ((arithmetic S I).subgroupOf (P.group hr)) := by
  let f : (arithmetic S I).subgroupOf (P.group hr) → I → I → S :=
    fun g i j => ⟨g.val.val.val i j,g.property.1 i j⟩
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact ((Units.continuous_val.comp
      (continuous_subtype_val.comp continuous_subtype_val)).matrix_elem i j).subtype_mk _
  apply DiscreteTopology.of_continuous_injective hf
  intro a b e
  apply Subtype.ext
  apply Subtype.ext
  apply Units.ext
  ext i j
  exact congrArg Subtype.val (congrFun (congrFun e i) j)

variable (hK : UnipotentPeriodAverage.CompactExhaustion (Multiplicative K))
  [CompactSpace (Multiplicative K ⧸ S.toAddSubgroup.toSubgroup)]

include h hb hK in
theorem layer_compact :
    CompactSpace (Multiplicative (P.space hr) ⧸
      ((arithmetic S I).subgroupOf (P.group hr)).map (P.projection hr)) := by
  let D : Subgroup (I → Multiplicative K) :=
    Subgroup.pi Set.univ (fun _ => S.toAddSubgroup.toSubgroup)
  let E : Subgroup (I → I → Multiplicative K) :=
    Subgroup.pi Set.univ (fun _ => D)
  have : CompactSpace ((I → Multiplicative K) ⧸ D) :=
    pi_quotient I S.toAddSubgroup.toSubgroup hK
  have : CompactSpace ((I → I → Multiplicative K) ⧸ E) :=
    pi_quotient I D (pi_exhaustion I hK)
  obtain ⟨U,hu,hs⟩ := compact_representatives E (pi_exhaustion I (pi_exhaustion I hK))
  let q := QuotientGroup.mk (s := ((arithmetic S I).subgroupOf (P.group hr)).map (P.projection hr))
  have hc : (q ∘ project P hr) '' (U : Set (I → I → Multiplicative K)) = univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨a,ha,b,he⟩ := hs (P.entries hr x)
    refine ⟨b.val,b.property,QuotientGroup.eq.mpr ?_⟩
    have eq : x = project P hr a * project P hr b.val := by
      simpa only [project_entries, map_mul] using congrArg (project P hr) he
    change (project P hr b.val)⁻¹ * x ∈ _
    rw [eq, mul_comm (project P hr a), inv_mul_cancel_left, image_iff P S hr h]
    exact retract_matrix P S h r (coords K I a) (fun i j => ha i trivial j trivial)
  apply isCompact_univ_iff.mp
  rw [← hc]
  exact hu.image (QuotientGroup.continuous_mk.comp (continuous_project P hr hb))

include h hb hK in
theorem quotient_compact [T2Space K] :
    CompactSpace (P.group hr ⧸ (arithmetic S I).subgroupOf (P.group hr)) :=
  P.compact_quotient hr hb hK (arithmetic S I)
    (fun _ hs _ _ => layer_compact P S hs h hb hK)

open MeasureTheory

include h hb hK in
theorem representatives [T2Space K] :
    ∃ U : Subgroup (P.group hr), IsCompact (U : Set (P.group hr)) ∧
      ∀ x : P.group hr, ∃ γ ∈ (arithmetic S I).subgroupOf (P.group hr),
        ∃ u : U, x = γ * u.val := by
  have := quotient_compact P S hr h hb hK
  exact compact_representatives _ (P.exhaustion hr hb hK)

def nextEquiv : (P.projection hr).ker ≃* P.group (Nat.succ_pos r) :=
  MulEquiv.ofBijective (P.intoNext hr) (P.intoNext_bijective hr)

omit [TopologicalSpace K] [IsTopologicalRing K] in
theorem next_inv_val (x : P.group (Nat.succ_pos r)) :
    ((nextEquiv P hr).symm x).val.val = x.val :=
  congrArg Subtype.val ((nextEquiv P hr).apply_symm_apply x)

theorem transport {A B : Type*} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    (Γ : Subgroup A) (Δ : Subgroup B) (e : A ≃* B) (he : Continuous e)
    (hle : ∀ x ∈ Γ, e x ∈ Δ) {M : (A → ℂ) → ℂ} (hM : Normalized Γ M) :
    Normalized Δ (fun f => M (f ∘ e)) := by
  have hsm (f : B → ℂ) (hf : Smooth Δ f) : Smooth Γ (f ∘ e) :=
    ⟨hf.1.comp_continuous he, fun γ hγ x => by
      simp only [Function.comp_apply, map_mul, hf.2 _ (hle γ hγ)]⟩
  constructor
  · exact hM.const
  · intro f g hf hg
    exact hM.add _ _ (hsm f hf) (hsm g hg)
  · intro f hf a
    obtain ⟨b,rfl⟩ := e.surjective a
    simpa only [Function.comp_def, map_mul] using hM.shift _ (hsm f hf) b

omit [CompactSpace (Multiplicative K ⧸ S.toAddSubgroup.toSubgroup)] in
include hb in
theorem next_normalized [T2Space K] {M : (P.group (Nat.succ_pos r) → ℂ) → ℂ}
    (hM : Normalized ((arithmetic S I).subgroupOf (P.group (Nat.succ_pos r))) M) :
    Normalized (((arithmetic S I).subgroupOf (P.group hr)).subgroupOf (P.projection hr).ker)
      (fun f => M (f ∘ (nextEquiv P hr).symm)) := by
  refine transport _ _ _ ?_ ?_ hM
  · apply (P.intoNext_closed hr hb).isEmbedding.isInducing.continuous_iff.mpr
    exact continuous_id.congr fun x => ((nextEquiv P hr).apply_symm_apply x).symm
  · intro x hx
    change ((nextEquiv P hr).symm x).val.val ∈ arithmetic S I
    rwa [next_inv_val]

def layerLattice : Subgroup (Multiplicative (P.space hr)) :=
  ((arithmetic S I).subgroupOf (P.group hr)).map (P.projection hr)

omit [IsTopologicalRing K] [CompactSpace (Multiplicative K ⧸ S.toAddSubgroup.toSubgroup)] in
include h in
theorem layer_closed (hs : IsClosed (S : Set K)) :
    IsClosed (layerLattice P S hr : Set (Multiplicative (P.space hr))) := by
  have e : (layerLattice P S hr : Set (Multiplicative (P.space hr))) =
      ⋂ i, ⋂ j, {x | x.toAdd.val i j ∈ S} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact image_iff P S hr h x
  rw [e]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    hs.preimage ((continuous_subtype_val.comp continuous_toAdd).matrix_elem i j)

include h hb hK in
theorem layer_normalized [T2Space K] (hs : IsClosed (S : Set K)) :
    ∃ M, Normalized (layerLattice P S hr) M := by
  let D := layerLattice P S hr
  let _ : MeasurableSpace (Multiplicative (P.space hr) ⧸ D) := borel _
  have : BorelSpace (Multiplicative (P.space hr) ⧸ D) := ⟨rfl⟩
  have : IsClosed (D : Set (Multiplicative (P.space hr))) := layer_closed P S hr h hs
  have : CompactSpace (Multiplicative (P.space hr) ⧸ D) := layer_compact P S hr h hb hK
  exact ⟨_, UnipotentQuotientMeasure.canonical_normalized D (P.space_exhaustion hr hb hK)⟩

variable (J : ∀ (s : ℕ) (hs : 0 < s), (Multiplicative (P.space hs) → ℂ) → ℂ)

def triangular (n : ℕ) : ∀ (s : ℕ) (hs : 0 < s), (P.group hs → ℂ) → ℂ :=
  Nat.rec (motive := fun _ => ∀ (s : ℕ) (hs : 0 < s), (P.group hs → ℂ) → ℂ)
    (fun _ _ f => f 1)
    (fun _ rest s hs f => J s hs (fun a => rest (s+1) (Nat.succ_pos s)
      (fun x => f (((nextEquiv P hs).symm x).val * P.sectionMap hs a)))) n

omit [TopologicalSpace K] [IsTopologicalRing K]
    [CompactSpace (Multiplicative K ⧸ S.toAddSubgroup.toSubgroup)] in
theorem triangular_zero (f : P.group hr → ℂ) :
    triangular P J 0 r hr f = f 1 := rfl

omit [TopologicalSpace K] [IsTopologicalRing K]
    [CompactSpace (Multiplicative K ⧸ S.toAddSubgroup.toSubgroup)] in
theorem triangular_succ (n : ℕ) (f : P.group hr → ℂ) :
    triangular P J (n+1) r hr f =
      J r hr (fun a => triangular P J n (r+1) (Nat.succ_pos r)
        (fun x => f (((nextEquiv P hr).symm x).val * P.sectionMap hr a))) := rfl

include h hb hK in
theorem triangular_normalized [T2Space K]
    (hJ : ∀ s hs, Normalized (layerLattice P S hs) (J s hs))
    (n : ℕ) (hd : P.d < r + n) :
    Normalized ((arithmetic S I).subgroupOf (P.group hr)) (triangular P J n r hr) := by
  induction n generalizing r with
  | zero =>
    constructor
    · intro c
      rfl
    · intros
      rfl
    · intro f _ a
      change f (1 * a) = f 1
      rw [P.trivial_above hr (by omega) a, mul_one]
  | succ n ih =>
    let Γ := (arithmetic S I).subgroupOf (P.group hr)
    have : CompactSpace (P.group hr ⧸ Γ) := quotient_compact P S hr h hb hK
    have eh := P.exhaustion (Nat.succ_pos r) hb hK
    have : CompactSpace (P.group (Nat.succ_pos r) ⧸
        (arithmetic S I).subgroupOf (P.group (Nat.succ_pos r))) :=
      quotient_compact P S (Nat.succ_pos r) h hb hK
    have : CompactSpace ((P.projection hr).ker ⧸ Γ.subgroupOf (P.projection hr).ker) :=
      Pattern.compact_comap _ (P.intoNext_closed hr hb) (P.intoNext_bijective hr).surjective
        ((arithmetic S I).subgroupOf (P.group (Nat.succ_pos r))) eh
    exact PeriodIntegrationStages.iterated_normalized Γ (P.projection hr)
      (P.sectionMap hr) (P.split hr) (P.quotient_map hr hb)
      (Pattern.pullback_exhaustion _ (P.intoNext_closed hr hb) eh)
      (next_normalized P S hr hb (ih (Nat.succ_pos r) (by omega))) (hJ r hr)

variable {k L : Type} [Field k] [Field L] [Algebra k L] [Algebra (RatFunc k) L]
  (H : IsGlobalFunctionField k L)
  [Algebra F (FunctionFieldAdeleRing k L)]
  (Q : Pattern F (FunctionFieldAdeleRing k L) I)
  (hQ : DefinedOver Q (diagonalEmbedding H).range)
  (hc : Continuous Q.bar)

def principal : Subgroup (Q.group hr) :=
  (arithmetic (diagonalEmbedding H).range I).subgroupOf (Q.group hr)

theorem principal_discrete :
    DiscreteTopology (principal hr H Q) := by
  have : DiscreteTopology (diagonalEmbedding H).range := principalAdeles_discrete H
  exact discrete Q (diagonalEmbedding H).range hr

theorem principal_closed :
    IsClosed (principal hr H Q : Set (Q.group hr)) := by
  have := principal_discrete hr H Q
  exact Subgroup.isClosed_of_discreteTopology

include hQ hc in
theorem principal_compact :
    CompactSpace (Q.group hr ⧸ principal hr H Q) := by
  have : CompactSpace (AdeleAdd k L ⧸ (diagonalEmbedding H).range.toAddSubgroup.toSubgroup) :=
    adele_quotient H
  exact quotient_compact Q (diagonalEmbedding H).range hr hQ hc (adele_exhaustion H)

theorem separated : T2Space (Q.group hr ⧸ principal hr H Q) := by
  have := principal_closed hr H Q
  infer_instance

include hQ hc in
theorem layer_averages :
    ∃ A : ∀ (s : ℕ) (hs : 0 < s), (Multiplicative (Q.space hs) → ℂ) → ℂ,
      ∀ s hs, Normalized (layerLattice Q (diagonalEmbedding H).range hs) (A s hs) := by
  have : CompactSpace (AdeleAdd k L ⧸ (diagonalEmbedding H).range.toAddSubgroup.toSubgroup) :=
    adele_quotient H
  have hex (s : ℕ) (hs : 0 < s) :
      ∃ M, Normalized (layerLattice Q (diagonalEmbedding H).range hs) M :=
    layer_normalized Q (diagonalEmbedding H).range hs hQ hc (adele_exhaustion H)
      (principalAdeles_closed H)
  choose A hA using hex
  exact ⟨A,hA⟩

variable [MeasurableSpace (Q.group hr ⧸ principal hr H Q)]
  [BorelSpace (Q.group hr ⧸ principal hr H Q)]

include hQ hc in
theorem principal_probability :
    ∃! μ : Measure (Q.group hr ⧸ principal hr H Q),
      IsProbabilityMeasure μ ∧ μ.Regular ∧
      SMulInvariantMeasure (Q.group hr) (Q.group hr ⧸ principal hr H Q) μ := by
  have := principal_compact hr H Q hQ hc
  have := separated hr H Q
  exact UnipotentQuotientMeasure.quotient_probability _
    (Q.exhaustion hr hc (adele_exhaustion H))

include hQ hc in
theorem adelic_average :
    ∃ μ : Measure (Q.group hr ⧸ principal hr H Q),
      IsProbabilityMeasure μ ∧ μ.Regular ∧
      SMulInvariantMeasure (Q.group hr) (Q.group hr ⧸ principal hr H Q) μ ∧
      μ.support = Set.univ ∧
      Normalized (principal hr H Q) (UnipotentPeriodAverage.average (principal hr H Q) μ) ∧
      ∀ M : (Q.group hr → ℂ) → ℂ, Normalized (principal hr H Q) M →
        ∀ f, Smooth (principal hr H Q) f →
          M f = UnipotentPeriodAverage.average (principal hr H Q) μ f := by
  have := principal_compact hr H Q hQ hc
  have := separated hr H Q
  have he := Q.exhaustion hr hc (adele_exhaustion H)
  obtain ⟨hm,hrg,hsm⟩ := UnipotentQuotientMeasure.probability_spec (principal hr H Q) he
  exact ⟨_,hm,hrg,hsm,UnipotentQuotientMeasure.full_support _ he,
    UnipotentQuotientMeasure.canonical_normalized _ he,
    UnipotentQuotientMeasure.average_unique _ he⟩

variable (A : ∀ (s : ℕ) (hs : 0 < s), (Multiplicative (Q.space hs) → ℂ) → ℂ)
  (hA : ∀ s hs, Normalized (layerLattice Q (diagonalEmbedding H).range hs) (A s hs))
  (μ : Measure (Q.group hr ⧸ principal hr H Q)) [IsProbabilityMeasure μ]
  [SMulInvariantMeasure (Q.group hr) (Q.group hr ⧸ principal hr H Q) μ]

include hQ hc hA in
theorem product_rule (n : ℕ) (hd : Q.d < r + n) (f : Q.group hr → ℂ)
    (hf : Smooth (principal hr H Q) f) :
    UnipotentPeriodAverage.average (principal hr H Q) μ f = triangular Q A n r hr f := by
  have : CompactSpace (AdeleAdd k L ⧸ (diagonalEmbedding H).range.toAddSubgroup.toSubgroup) :=
    adele_quotient H
  have := principal_compact hr H Q hQ hc
  exact Normalized.unique _ f (Q.exhaustion hr hc (adele_exhaustion H)) hf
    (average_normalized _ μ)
    (triangular_normalized Q (diagonalEmbedding H).range hr hQ hc (adele_exhaustion H) A hA n hd)

include hQ hc hA in
theorem period_rule {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    (ι : Q.group hr →* D) (χ : Q.group hr →* ℂ) (φ : D → ℂ)
    (hi : Continuous ι) (hχ : IsLocallyConstant χ) (hf : IsLocallyConstant φ)
    (ht : ∀ γ ∈ principal hr H Q, χ γ = 1)
    (hl : ∀ γ ∈ principal hr H Q, ∀ x, φ (ι γ * x) = φ x) (z : D) :
    UnipotentPeriodAverage.period (principal hr H Q) ι χ φ μ z =
      triangular Q A Q.d r hr (fun g => (χ g)⁻¹ * φ (ι g * z)) :=
  product_rule hr H Q hQ hc A hA μ Q.d (by omega) _
    (integrand_smooth _ ι χ φ hi hχ hf ht hl z)

end Liuxiv.UnitaryRationalQuotient
