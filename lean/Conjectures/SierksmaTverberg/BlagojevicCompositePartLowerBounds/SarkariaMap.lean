import Mathlib
import Conjectures.SierksmaTverberg.BlagojevicCompositePartLowerBounds.Common
import Conjectures.SierksmaTverberg.BlagojevicCompositePartLowerBounds.DifferenceComplex
import Conjectures.SierksmaTverberg.BlagojevicCompositePartLowerBounds.DoubleCounting
import Conjectures.SierksmaTverberg.BlagojevicCompositePartLowerBounds.SphereSpace
import Conjectures.SierksmaTverberg.BlagojevicCompositePartLowerBounds.EquivCarrier

/-!
# Sarkaria equivariant test map, G-box carrier, and spherical-cap geometry

Builds the `ElemAb p alpha`-equivariant Sarkaria test map `sarkariaMap : JoinVertex -> TargetE`,
bridges any zero in a face convex hull to `HasTverbergDiffFace`, derives a uniform positive norm
lower bound `delta > 0` by compactness when no Tverberg face exists, defines the equivariant chain
map `sarkariaChainMap : OrdChain -> SingChain TargetSphere`, and proves that both `sarkariaRealize`
on `gboxCarrier F` and normalized affine simplices on `F` land inside the monotone contractible
`G`-invariant cap union `capCarrier F`.
-/

noncomputable section
open scoped BigOperators Classical

namespace BlagojevicTverberg

/-! ### 1. Inner-product invariance on `TargetE` and antipodal sphere map -/

lemma inner_ambientShift {p α k s d : ℕ} [NeZero p] (g : ElemAb p α)
    (x y : AmbientVec p α k s d) :
    @inner ℝ _ _ (ambientShift g x) (ambientShift g y) = @inner ℝ _ _ x y := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  let e : (((ElemAb p α × Fin k) ⊕ Fin s) × Fin (d + 1)) ≃
      (((ElemAb p α × Fin k) ⊕ Fin s) × Fin (d + 1)) :=
    Equiv.prodCongr (sphereLabelEquiv (p := p) (α := α) (k := k) (s := s) (-g))
      (Equiv.refl (Fin (d + 1)))
  change ∑ p', y (e p') * x (e p') = ∑ p', y p' * x p'
  exact Equiv.sum_comp e (fun p' => y p' * x p')

lemma inner_targetE_vadd {p α k s d : ℕ} [NeZero p] (g : ElemAb p α)
    (x y : TargetE p α k s d) :
    @inner ℝ (TargetE p α k s d) _ (g +ᵥ x) (g +ᵥ y) = @inner ℝ (TargetE p α k s d) _ x y :=
  inner_ambientShift g x.val y.val

lemma inner_fixed_vadd {p α k s d : ℕ} [NeZero p] {y : TargetE p α k s d}
    (hy : y ∈ FixedSubspace p α k s d) (g : ElemAb p α) (z : TargetE p α k s d) :
    @inner ℝ (TargetE p α k s d) _ y (g +ᵥ z) = @inner ℝ (TargetE p α k s d) _ y z := by
  have hfix : g +ᵥ y = y := (fixedSubspace_iff_vadd y).mp hy g
  conv_lhs => rw [← hfix]
  exact inner_targetE_vadd g y z

/-- Antipodal point `-y` on `TargetSphere`. -/
def negSpherePt {p α k s d : ℕ} [NeZero p] (y : TargetSphere p α k s d) :
    TargetSphere p α k s d :=
  ⟨-y.val, by change ‖-y.val.val‖ = 1; rw [norm_neg]; exact y.property⟩

lemma negSpherePt_fixed {p α k s d : ℕ} [NeZero p] {y : TargetSphere p α k s d}
    (hy : y.val ∈ FixedSubspace p α k s d) :
    (negSpherePt y).val ∈ FixedSubspace p α k s d :=
  (FixedSubspace p α k s d).neg_mem hy

lemma dist_negSpherePt {p α k s d : ℕ} [NeZero p] (u v : TargetSphere p α k s d) :
    dist (negSpherePt u) (negSpherePt v) = dist u v := by
  simp only [negSpherePt, Subtype.dist_eq, dist_eq_norm]
  rw [show -u.val - -v.val = -(u.val - v.val) by abel, norm_neg]

private lemma targetE_sum_apply {p α k s d : ℕ} [NeZero p] {ι : Type*} (S : Finset ι)
    (f : ι → TargetE p α k s d) (q : ((ElemAb p α × Fin k) ⊕ Fin s) × Fin (d + 1)) :
    (∑ i ∈ S, f i).val q = ∑ i ∈ S, (f i).val q := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg ((f a).val q + ·) ih

lemma targetE_vadd_sum {p α k s d : ℕ} [NeZero p] {ι : Type*} (S : Finset ι)
    (g : ElemAb p α) (f : ι → TargetE p α k s d) :
    g +ᵥ (∑ i ∈ S, f i) = ∑ i ∈ S, (g +ᵥ f i) := by
  apply Subtype.ext; ext ⟨c, κ⟩
  change (∑ i ∈ S, f i).val (sphereLabelShift (-g) c, κ) = (∑ i ∈ S, (g +ᵥ f i)).val (c, κ)
  rw [targetE_sum_apply, targetE_sum_apply]
  rfl

lemma targetE_inner_smul_right {p α k s d : ℕ} [NeZero p]
    (y z : TargetE p α k s d) (r : ℝ) :
    @inner ℝ (TargetE p α k s d) _ y (r • z) = r * @inner ℝ (TargetE p α k s d) _ y z :=
  real_inner_smul_right y.val z.val r

lemma targetE_inner_sum {p α k s d : ℕ} [NeZero p] {ι : Type*} (S : Finset ι)
    (y : TargetE p α k s d) (f : ι → TargetE p α k s d) :
    @inner ℝ (TargetE p α k s d) _ y (∑ i ∈ S, f i) =
      ∑ i ∈ S, @inner ℝ (TargetE p α k s d) _ y (f i) := by
  change @inner ℝ (AmbientVec p α k s d) _ y.val (∑ i ∈ S, f i).val = _
  rw [Submodule.coe_sum, inner_sum]
  rfl

lemma targetE_vadd_smul {p α k s d : ℕ} [NeZero p] (g : ElemAb p α) (a : ℝ)
    (x : TargetE p α k s d) : g +ᵥ (a • x) = a • (g +ᵥ x) := by
  apply Subtype.ext; ext ⟨c, κ⟩
  change a * x.val (sphereLabelShift (-g) c, κ) = a * ambientShift g x.val (c, κ)
  rfl

/-! ### 2. Sarkaria test map `sarkariaMap` and zero-to-`HasTverbergDiffFace` bridge -/

/-- Homogeneous lift `(P j, 1) ∈ R^(d + 1)`. -/
def liftPt {n d : ℕ} (P : Fin n → Fin d → ℝ) (j : Fin n) (κ : Fin (d + 1)) : ℝ :=
  if hκ : κ.val < d then P j ⟨κ.val, hκ⟩ else 1

/-- Ambient Sarkaria test vector `u_c tensor (P j, 1)`. -/
def sarkariaVec {n p α k s d : ℕ} [NeZero p] (P : Fin n → Fin d → ℝ)
    (v : JoinVertex n p α k s) : AmbientVec p α k s d :=
  WithLp.toLp 2 fun p' =>
    ((if p'.1 = v.2 then (1 : ℝ) else 0) - ((Fintype.card (DiffLabel p α k s) : ℝ)⁻¹)) *
      liftPt P v.1 p'.2

lemma card_diffLabel_pos (p α k s : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    0 < Fintype.card (DiffLabel p α k s) := by
  rw [card_diffLabel]
  have hp : 0 < p ^ α := pow_pos (Fact.out : p.Prime).pos α
  nlinarith

lemma sarkariaVec_mem_targetE {n p α k s d : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (P : Fin n → Fin d → ℝ) (v : JoinVertex n p α k s) :
    sarkariaVec P v ∈ TargetE p α k s d := by
  intro κ
  have hcard : (Fintype.card (DiffLabel p α k s) : ℝ) ≠ 0 := by
    exact_mod_cast (card_diffLabel_pos p α k s hk).ne'
  simp only [sarkariaVec, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp [hcard]
  ring

/-- `ElemAb p alpha`-equivariant Sarkaria test map `JoinVertex -> TargetE`. -/
def sarkariaMap {n p α k s d : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (P : Fin n → Fin d → ℝ) (v : JoinVertex n p α k s) : TargetE p α k s d :=
  ⟨sarkariaVec P v, sarkariaVec_mem_targetE hk P v⟩

lemma sphereLabelShift_eq_vadd {p α k s : ℕ} (g : ElemAb p α) (c : DiffLabel p α k s) :
    sphereLabelShift g c = g +ᵥ c := by
  cases c <;> rfl

lemma sarkariaMap_vadd {n p α k s d : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (P : Fin n → Fin d → ℝ) (g : ElemAb p α) (v : JoinVertex n p α k s) :
    sarkariaMap hk P (g +ᵥ v) = g +ᵥ sarkariaMap hk P v := by
  apply Subtype.ext; ext ⟨c, κ⟩
  change ((if c = g +ᵥ v.2 then (1 : ℝ) else 0) - _) * liftPt P v.1 κ =
    ((if sphereLabelShift (-g) c = v.2 then (1 : ℝ) else 0) - _) * liftPt P v.1 κ
  have hiff : c = g +ᵥ v.2 ↔ sphereLabelShift (-g) c = v.2 := by
    rw [sphereLabelShift_eq_vadd]
    constructor
    · intro h; rw [h, ← add_vadd, neg_add_cancel, zero_vadd]
    · intro h; rw [← h, ← add_vadd, add_neg_cancel, zero_vadd]
  simp only [hiff]

lemma sum_sarkariaMap_col {n p α k s d : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (P : Fin n → Fin d → ℝ) (j : Fin n) :
    (∑ c : DiffLabel p α k s, sarkariaMap hk P (j, c)) = 0 := by
  have hcard : (Fintype.card (DiffLabel p α k s) : ℝ) ≠ 0 := by
    exact_mod_cast (card_diffLabel_pos p α k s hk).ne'
  apply Subtype.ext; ext ⟨c', κ⟩
  change (∑ c : DiffLabel p α k s, sarkariaMap hk P (j, c)).val (c', κ) = 0
  rw [targetE_sum_apply]
  simp only [sarkariaMap, sarkariaVec, WithLp.ofLp_toLp, sub_mul, Finset.sum_sub_distrib, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard]
  ring

/-- Any zero convex combination of `sarkariaMap P` on a face of `L_h` yields `HasTverbergDiffFace`. -/
lemma hasTverbergDiffFace_of_sarkaria_zero {d r k p α s : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (P : Fin ((r - 1) * (d + 1) + 1) → Fin d → ℝ)
    (h : MatchIdx ((r - 1) * (d + 1) + 1) → ElemAb p α)
    (F : Finset (JoinVertex ((r - 1) * (d + 1) + 1) p α k s))
    (hF : (diffComplex (stdGenSet p α) h).IsFace F)
    (w : F → ℝ) (hw0 : ∀ v, 0 ≤ w v) (hw1 : ∑ v : F, w v = 1)
    (hzero : (∑ v : F, w v • sarkariaMap hk P v.val) = 0) :
    HasTverbergDiffFace (d := d) (r := r) (k := k) (p := p) (α := α) (s := s) P h := by
  let Nlab : ℝ := (Fintype.card (DiffLabel p α k s) : ℝ)
  have hNpos : 0 < Nlab := Nat.cast_pos.mpr (card_diffLabel_pos p α k s hk)
  have hcoord : ∀ (c : DiffLabel p α k s) (κ : Fin (d + 1)),
      (∑ v ∈ (Finset.univ : Finset F).filter (fun v => v.val.2 = c),
        w v * liftPt P v.val.1 κ) =
      Nlab⁻¹ * ∑ v : F, w v * liftPt P v.val.1 κ := by
    intro c κ
    have h0 : (∑ v : F, w v • (sarkariaMap hk P v.val).val) (c, κ) = 0 := by
      have hz := congrArg (fun z : TargetE p α k s d => z.val (c, κ)) hzero
      simpa using hz
    have hexp : (∑ v : F, w v * (((if c = v.val.2 then (1 : ℝ) else 0) - Nlab⁻¹) *
        liftPt P v.val.1 κ)) = 0 := by
      simpa [sarkariaMap, sarkariaVec, Nlab] using h0
    have hsplit : (∑ v : F, if v.val.2 = c then w v * liftPt P v.val.1 κ else 0) -
        Nlab⁻¹ * ∑ v : F, w v * liftPt P v.val.1 κ =
        ∑ v : F, w v * (((if c = v.val.2 then (1 : ℝ) else 0) - Nlab⁻¹) *
          liftPt P v.val.1 κ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hvc : v.val.2 = c
      · simp [hvc]; ring
      · have hcv : c ≠ v.val.2 := fun e => hvc e.symm
        simp [hvc, hcv]; ring
    rw [hexp, ← Finset.sum_filter] at hsplit
    linarith
  let y : Fin d → ℝ := fun ι => ∑ v : F, w v * P v.val.1 ι
  refine ⟨F, hF, y, fun c => ?_⟩
  let Sc : Finset F := Finset.univ.filter fun v => v.val.2 = c
  have hmass : ∑ v ∈ Sc, Nlab * w v = 1 := by
    have hlast := hcoord c (Fin.last d)
    have hlift : ∀ j, liftPt P j (Fin.last d) = 1 := fun j => by
      simp [liftPt]
    simp only [hlift, mul_one, hw1] at hlast
    rw [← Finset.mul_sum, hlast, mul_inv_cancel₀ hNpos.ne']
  have hcomb : ∑ v ∈ Sc, (Nlab * w v) • P v.val.1 = y := by
    funext ι
    have hi := hcoord c ι.castSucc
    have hlift : ∀ j, liftPt P j ι.castSucc = P j ι := fun j => by
      simp [liftPt, ι.isLt]
    simp only [hlift] at hi
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, y]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    change Nlab * (∑ v ∈ (Finset.univ : Finset F).filter (fun v => v.val.2 = c),
      w v * P v.val.1 ι) = _
    rw [hi, ← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul]
  rw [← hcomb]
  refine (convex_convexHull ℝ _).sum_mem (fun v _ => mul_nonneg hNpos.le (hw0 v)) hmass fun v hv => ?_
  have hvc : v.val.2 = c := (Finset.mem_filter.mp hv).2
  apply subset_convexHull ℝ
  refine ⟨v.val.1, ?_, rfl⟩
  change (v.val.1, c) ∈ F
  rw [← hvc]
  exact v.property

/-! ### 3. Uniform positive lower bound `delta > 0` and equivariant `sarkariaChainMap` -/

/-- Under `¬ HasTverbergDiffFace P h`, `sarkariaMap P` is uniformly bounded away from `0` on
    convex combinations of every ordered simplex of `L_h`. -/
lemma exists_sarkaria_pos_lower_bound {d r k p α s : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (P : Fin ((r - 1) * (d + 1) + 1) → Fin d → ℝ)
    (h : MatchIdx ((r - 1) * (d + 1) + 1) → ElemAb p α)
    (hno : ¬ HasTverbergDiffFace (d := d) (r := r) (k := k) (p := p) (α := α) (s := s) P h) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (m : ℕ) (t : OrdTuple (JoinVertex ((r - 1) * (d + 1) + 1) p α k s) m),
        OrdTupleIn (diffComplex (stdGenSet p α) h) t →
        ∀ w : StdSimplex m,
          δ ≤ ‖∑ i : Fin (m + 1), w.val i • sarkariaMap hk P (t i)‖ := by
  let n := (r - 1) * (d + 1) + 1
  let Lh := diffComplex (n := n) (p := p) (α := α) (k := k) (s := s) (stdGenSet p α) h
  have hface_min : ∀ F : Finset (JoinVertex n p α k s), Lh.IsFace F →
      ∃ δF : ℝ, 0 < δF ∧
        ∀ (w : F → ℝ), (∀ v, 0 ≤ w v) → (∑ v : F, w v = 1) →
          δF ≤ ‖∑ v : F, w v • sarkariaMap hk P v.val‖ := by
    intro F hF
    let Ssimp : Set (F → ℝ) := { w | (∀ v, 0 ≤ w v) ∧ ∑ v : F, w v = 1 }
    have hScomp : IsCompact Ssimp := by
      have hsub : Ssimp ⊆ Set.univ.pi fun _ : F => Set.Icc (0 : ℝ) 1 := by
        intro w hw v _
        refine ⟨hw.1 v, ?_⟩
        calc w v ≤ ∑ u : F, w u :=
              Finset.single_le_sum (fun u _ => hw.1 u) (Finset.mem_univ v)
          _ = 1 := hw.2
      have hcl : IsClosed Ssimp := by
        have h1 : IsClosed { w : F → ℝ | ∀ v, 0 ≤ w v } := by
          simp only [Set.ofPred_forall]
          exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
        have h2 : IsClosed { w : F → ℝ | ∑ v : F, w v = 1 } :=
          isClosed_eq (continuous_finsetSum _ fun v _ => continuous_apply v) continuous_const
        exact h1.inter h2
      exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hcl hsub
    let fF : (F → ℝ) → ℝ := fun w => ‖∑ v : F, w v • sarkariaMap hk P v.val‖
    have hcont : Continuous fF :=
      continuous_norm.comp (continuous_finsetSum _ fun v _ =>
        (continuous_apply v).smul continuous_const)
    obtain ⟨v0, hv0⟩ := hF.1
    have hne : Ssimp.Nonempty :=
      ⟨Pi.single ⟨v0, hv0⟩ (1 : ℝ),
        fun v => by by_cases h' : v = ⟨v0, hv0⟩ <;> simp [h'],
        by simp⟩
    obtain ⟨wmin, hwmin, hmin⟩ := hScomp.exists_isMinOn hne hcont.continuousOn
    have hpos : 0 < fF wmin := by
      refine norm_pos_iff.mpr fun h0 => hno ?_
      exact hasTverbergDiffFace_of_sarkaria_zero hk P h F hF wmin hwmin.1 hwmin.2 h0
    exact ⟨fF wmin, hpos, fun w hw0 hw1 => hmin ⟨hw0, hw1⟩⟩
  let Faces : Finset (Finset (JoinVertex n p α k s)) := Finset.univ.filter Lh.IsFace
  have hFaces_ne : Faces.Nonempty := by
    obtain ⟨v0, hv0⟩ := diffComplex_box_hasVertex (n := n) (p := p) (α := α) (k := k) (s := s)
      (by omega) (stdGenSet p α) h (GBox.full n p α k s hk)
    exact ⟨{v0}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0.1⟩⟩
  let δF : Finset (JoinVertex n p α k s) → ℝ := fun F =>
    if hF : Lh.IsFace F then Classical.choose (hface_min F hF) else 1
  let δ : ℝ := Faces.inf' hFaces_ne δF
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro F hFmem
    have hF : Lh.IsFace F := (Finset.mem_filter.mp hFmem).2
    simp only [δF, hF, ↓reduceDIte]
    exact (Classical.choose_spec (hface_min F hF)).1
  refine ⟨δ, hδ_pos, fun m t ht w => ?_⟩
  let F := tupleVerts t
  have hF : Lh.IsFace F := ht
  have hFmem : F ∈ Faces := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF⟩
  have hδ_le : δ ≤ δF F := Finset.inf'_le δF hFmem
  let w' : F → ℝ := fun u => ∑ i ∈ Finset.univ.filter (fun i => t i = u.val), w.val i
  have hw'0 : ∀ u : F, 0 ≤ w' u := fun u => Finset.sum_nonneg fun i _ => w.property.1 i
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin (m + 1))), t i ∈ F := fun i _ =>
    (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hw'1 : ∑ u : F, w' u = 1 := by
    calc
      ∑ u : F, w' u = ∑ u ∈ F, ∑ i ∈ Finset.univ.filter (fun i => t i = u), w.val i :=
        Finset.sum_attach F (fun u => ∑ i ∈ Finset.univ.filter (fun i => t i = u), w.val i)
      _ = ∑ i : Fin (m + 1), w.val i :=
        Finset.sum_fiberwise_of_maps_to (t := F) (g := t) hmaps (fun i => w.val i)
      _ = 1 := w.property.2
  have hsum_eq : (∑ u : F, w' u • sarkariaMap hk P u.val) =
      ∑ i : Fin (m + 1), w.val i • sarkariaMap hk P (t i) := by
    calc
      ∑ u : F, w' u • sarkariaMap hk P u.val
          = ∑ u ∈ F, (∑ i ∈ Finset.univ.filter (fun i => t i = u), w.val i) • sarkariaMap hk P u :=
            Finset.sum_attach F (fun u => (∑ i ∈ Finset.univ.filter (fun i => t i = u), w.val i) •
              sarkariaMap hk P u)
      _ = ∑ u ∈ F, ∑ i ∈ Finset.univ.filter (fun i => t i = u), w.val i • sarkariaMap hk P (t i) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [(Finset.mem_filter.mp hi).2]
      _ = ∑ i : Fin (m + 1), w.val i • sarkariaMap hk P (t i) :=
            Finset.sum_fiberwise_of_maps_to (t := F) (g := t) hmaps
              (fun i => w.val i • sarkariaMap hk P (t i))
  rw [← hsum_eq]
  refine hδ_le.trans ?_
  simp only [δF, hF, ↓reduceDIte]
  exact (Classical.choose_spec (hface_min F hF)).2 w' hw'0 hw'1

/-- Canonical `G`-fixed fallback point on `TargetSphere` for `2 <= k + s`. -/
def fixedFallbackSphere {p α k s d : ℕ} [Fact p.Prime] (hks : 2 ≤ k + s) :
    TargetSphere p α k s d :=
  fixedSphereEmbed p α k s d hks (fun _ => 1) fun h0 => by
    have h1 := congrFun h0 ⟨0, fixedDim_pos hks⟩
    norm_num at h1

lemma fixedFallbackSphere_vadd {p α k s d : ℕ} [Fact p.Prime] (hks : 2 ≤ k + s)
    (g : ElemAb p α) :
    g +ᵥ fixedFallbackSphere (p := p) (α := α) (k := k) (s := s) (d := d) hks =
      fixedFallbackSphere (p := p) (α := α) (k := k) (s := s) (d := d) hks :=
  fixedSubspace_vadd_sphere (fixedSphereEmbed_mem_fixed hks _ _) g

/-- Normalized Sarkaria singular simplex on `TargetSphere`, globally `G`-equivariant. -/
def sarkariaRealize {n p α k s d m : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hks : 2 ≤ k + s)
    (P : Fin n → Fin d → ℝ) (t : OrdTuple (JoinVertex n p α k s) m) :
    SingSimplex m (TargetSphere p α k s d) :=
  if hnd : ∀ w : StdSimplex m, (∑ i : Fin (m + 1), w.val i • sarkariaMap hk P (t i)) ≠ 0 then
    { toFun := fun w =>
        let v := ∑ i : Fin (m + 1), w.val i • sarkariaMap hk P (t i)
        ⟨‖v‖⁻¹ • v, by
          change ‖‖v‖⁻¹ • v.val‖ = 1
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
          exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hnd w))⟩
      continuous_toFun := by
        have hv : Continuous (fun w : StdSimplex m =>
            ∑ i : Fin (m + 1), w.val i • sarkariaMap hk P (t i)) :=
          continuous_finsetSum _ fun i _ =>
            ((continuous_apply i).comp continuous_subtype_val).smul continuous_const
        refine Continuous.subtype_mk ?_ _
        exact (Continuous.inv₀ (continuous_norm.comp hv) fun w =>
          norm_ne_zero_iff.mpr (hnd w)).smul hv }
  else
    ContinuousMap.const _ (fixedFallbackSphere hks)

private lemma sarkariaRealize_apply_of_ne {n p α k s d m : ℕ} [Fact p.Prime]
    (hk : 1 ≤ k) (hks : 2 ≤ k + s) (P : Fin n → Fin d → ℝ)
    (t : OrdTuple (JoinVertex n p α k s) m)
    (hnd : ∀ w : StdSimplex m, (∑ i : Fin (m + 1), w.val i • sarkariaMap hk P (t i)) ≠ 0)
    (w : StdSimplex m) :
    (sarkariaRealize hk hks P t w).val =
      ‖∑ i : Fin (m + 1), w.val i • sarkariaMap hk P (t i)‖⁻¹ •
        (∑ i : Fin (m + 1), w.val i • sarkariaMap hk P (t i)) := by
  unfold sarkariaRealize
  split_ifs with h
  · rfl
  · exact absurd hnd h

private lemma sarkariaRealize_apply_of_not {n p α k s d m : ℕ} [Fact p.Prime]
    (hk : 1 ≤ k) (hks : 2 ≤ k + s) (P : Fin n → Fin d → ℝ)
    (t : OrdTuple (JoinVertex n p α k s) m)
    (hnd : ¬ ∀ w : StdSimplex m, (∑ i : Fin (m + 1), w.val i • sarkariaMap hk P (t i)) ≠ 0)
    (w : StdSimplex m) :
    (sarkariaRealize hk hks P t w).val = (fixedFallbackSphere (p := p) (α := α) (k := k) (s := s) (d := d) hks).val := by
  unfold sarkariaRealize
  split_ifs with h
  · exact absurd h hnd
  · rfl

lemma sarkariaRealize_vadd {n p α k s d m : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hks : 2 ≤ k + s)
    (P : Fin n → Fin d → ℝ) (g : ElemAb p α) (t : OrdTuple (JoinVertex n p α k s) m) :
    singSimplexShift g (sarkariaRealize hk hks P t) =
      sarkariaRealize hk hks P (fun i => g +ᵥ t i) := by
  have hsum_vadd : ∀ w : StdSimplex m,
      (∑ i : Fin (m + 1), w.val i • sarkariaMap hk P (g +ᵥ t i)) =
      g +ᵥ (∑ i : Fin (m + 1), w.val i • sarkariaMap hk P (t i)) := by
    intro w
    rw [targetE_vadd_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [targetE_vadd_smul, ← sarkariaMap_vadd]
  have hnorm_vadd : ∀ x : TargetE p α k s d, ‖g +ᵥ x‖ = ‖x‖ := fun x => norm_ambientShift g x.val
  have hnd_iff : (∀ w : StdSimplex m, (∑ i : Fin (m + 1), w.val i • sarkariaMap hk P (t i)) ≠ 0) ↔
      (∀ w : StdSimplex m, (∑ i : Fin (m + 1), w.val i • sarkariaMap hk P (g +ᵥ t i)) ≠ 0) := by
    constructor <;> intro h w h0
    · apply h w
      rw [hsum_vadd] at h0
      have hnv : ‖∑ i : Fin (m + 1), w.val i • sarkariaMap hk P (t i)‖ = 0 := by
        rw [← hnorm_vadd, h0, norm_zero]
      exact norm_eq_zero.mp hnv
    · apply h w
      rw [hsum_vadd, h0]
      exact norm_eq_zero.mp (by rw [hnorm_vadd, norm_zero])
  apply ContinuousMap.ext; intro w; apply Subtype.ext
  by_cases hnd : ∀ w' : StdSimplex m, (∑ i : Fin (m + 1), w'.val i • sarkariaMap hk P (t i)) ≠ 0
  · have hnd' := hnd_iff.mp hnd
    change g +ᵥ (sarkariaRealize hk hks P t w).val = (sarkariaRealize hk hks P (fun i => g +ᵥ t i) w).val
    rw [sarkariaRealize_apply_of_ne hk hks P t hnd w,
      sarkariaRealize_apply_of_ne hk hks P (fun i => g +ᵥ t i) hnd' w,
      hsum_vadd, hnorm_vadd, targetE_vadd_smul]
  · have hnd' : ¬ ∀ w' : StdSimplex m,
        (∑ i : Fin (m + 1), w'.val i • sarkariaMap hk P (g +ᵥ t i)) ≠ 0 :=
      fun h' => hnd (hnd_iff.mpr h')
    change g +ᵥ (sarkariaRealize hk hks P t w).val = (sarkariaRealize hk hks P (fun i => g +ᵥ t i) w).val
    rw [sarkariaRealize_apply_of_not hk hks P t hnd w,
      sarkariaRealize_apply_of_not hk hks P (fun i => g +ᵥ t i) hnd' w]
    exact congrArg Subtype.val (fixedFallbackSphere_vadd hks g)

lemma sarkariaRealize_face {n p α k s d m : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hks : 2 ≤ k + s)
    (P : Fin n → Fin d → ℝ) (t : OrdTuple (JoinVertex n p α k s) (m + 1))
    (hnd : ∀ w : StdSimplex (m + 1),
      (∑ i : Fin (m + 2), w.val i • sarkariaMap hk P (t i)) ≠ 0) (j : Fin (m + 2)) :
    singFace j (sarkariaRealize hk hks P t) = sarkariaRealize hk hks P (ordFace j t) := by
  have hsum : ∀ w : StdSimplex m,
      (∑ i : Fin (m + 2), (stdFaceMap j w).val i • sarkariaMap hk P (t i)) =
      ∑ i : Fin (m + 1), w.val i • sarkariaMap hk P (ordFace j t i) := by
    intro w
    rw [Fin.sum_univ_succAbove _ j]
    simp [stdFaceMap, ordFace, faceTuple]
  have hnd' : ∀ w : StdSimplex m,
      (∑ i : Fin (m + 1), w.val i • sarkariaMap hk P (ordFace j t i)) ≠ 0 := fun w => by
    rw [← hsum w]; exact hnd (stdFaceMap j w)
  apply ContinuousMap.ext; intro w; apply Subtype.ext
  change (sarkariaRealize hk hks P t (stdFaceMap j w)).val =
    (sarkariaRealize hk hks P (ordFace j t) w).val
  rw [sarkariaRealize_apply_of_ne hk hks P t hnd (stdFaceMap j w),
    sarkariaRealize_apply_of_ne hk hks P (ordFace j t) hnd' w, hsum w]

/-- Globally `G`-equivariant chain map `OrdChain -> SingChain TargetSphere` induced by `sarkariaRealize`. -/
def sarkariaChainMap {n p α k s d : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hks : 2 ≤ k + s)
    (P : Fin n → Fin d → ℝ) (m : ℕ) :
    OrdChain p (JoinVertex n p α k s) m →ₗ[ZMod p] SingChain p (TargetSphere p α k s d) m :=
  Finsupp.lmapDomain (ZMod p) (ZMod p) (sarkariaRealize hk hks P)

lemma sarkariaChainMap_equiv {n p α k s d : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hks : 2 ≤ k + s)
    (P : Fin n → Fin d → ℝ) (m : ℕ) (g : ElemAb p α) :
    (sarkariaChainMap hk hks P m).comp (ordAction (V := JoinVertex n p α k s) p m g) =
      (singAction p m g).comp (sarkariaChainMap hk hks P m) := by
  apply Finsupp.lhom_ext'; intro t; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, sarkariaChainMap, ordAction, singAction,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  exact congrArg (fun s' => Finsupp.single s' (1 : ZMod p)) (sarkariaRealize_vadd hk hks P g t).symm

lemma sarkariaChainMap_aug {n p α k s d : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hks : 2 ≤ k + s)
    (P : Fin n → Fin d → ℝ) :
    (singAug p (TargetSphere p α k s d)).comp (sarkariaChainMap hk hks P 0) =
      ordAug p (JoinVertex n p α k s) := by
  apply Finsupp.lhom_ext'; intro t; apply LinearMap.ext_ring
  simp [sarkariaChainMap, singAug, ordAug, simpAug_single]

lemma sarkariaChainMap_diff {n p α k s d : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hks : 2 ≤ k + s)
    (P : Fin n → Fin d → ℝ) (L : SimpComplex (JoinVertex n p α k s))
    (hndL : ∀ (m : ℕ) (t : OrdTuple (JoinVertex n p α k s) m), OrdTupleIn L t →
      ∀ w : StdSimplex m, (∑ i : Fin (m + 1), w.val i • sarkariaMap hk P (t i)) ≠ 0)
    (m : ℕ) (c : OrdChain p (JoinVertex n p α k s) (m + 1)) (hc : OrdChainIn L c) :
    singDiff p (TargetSphere p α k s d) m (sarkariaChainMap hk hks P (m + 1) c) =
      sarkariaChainMap hk hks P m (ordDiff p (JoinVertex n p α k s) m c) := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [← mul_one (c t), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, map_smul, map_smul]
  congr 1
  simp only [sarkariaChainMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    singDiff, ordDiff, simpDiff_single, map_sum, map_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sarkariaRealize_face hk hks P t (hndL (m + 1) t (hc t ht)) j]

/-! ### 4. `G`-box carrier `gboxCarrier` and contractible cap union `capCarrier` -/

/-- `G`-box associated to a fixed sphere point `y ∈ S(E^G)`: labels `c` with `⟨-y, A(j, c)⟩ ≤ 0`. -/
def gboxOfFixed {n p α k s d : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (P : Fin n → Fin d → ℝ) (y : TargetSphere p α k s d)
    (hy : y.val ∈ FixedSubspace p α k s d) : GBox n p α k s where
  col j := { c | @inner ℝ (TargetE p α k s d) _ (negSpherePt y).val (sarkariaMap hk P (j, c)) ≤ 0 }
  nonempty j := by
    by_contra hnone
    have hpos : ∀ c : DiffLabel p α k s,
        0 < @inner ℝ (TargetE p α k s d) _ (negSpherePt y).val (sarkariaMap hk P (j, c)) := by
      intro c; exact lt_of_not_ge fun hle => hnone ⟨c, hle⟩
    have hne : (Finset.univ : Finset (DiffLabel p α k s)).Nonempty :=
      ⟨Sum.inl (0, ⟨0, hk⟩), Finset.mem_univ _⟩
    have hsum_pos : 0 < ∑ c : DiffLabel p α k s,
        @inner ℝ (TargetE p α k s d) _ (negSpherePt y).val (sarkariaMap hk P (j, c)) :=
      Finset.sum_pos (fun c _ => hpos c) hne
    rw [← inner_sum, sum_sarkariaMap_col hk P j, inner_zero_right] at hsum_pos
    exact lt_irrefl 0 hsum_pos
  inv j g c hc := by
    change @inner ℝ (TargetE p α k s d) _ (negSpherePt y).val (sarkariaMap hk P (g +ᵥ (j, c))) ≤ 0
    rw [sarkariaMap_vadd hk P g (j, c), inner_fixed_vadd (negSpherePt_fixed hy) g]
    exact hc

/-- Monotone `G`-box carrier `C(F) = L_h[⋃_{u ∈ F} U_{P, emb u}]`. -/
def gboxCarrier {n p α k s d : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (P : Fin n → Fin d → ℝ) (h : MatchIdx n → ElemAb p α)
    {V : Type*} (emb : V → TargetSphere p α k s d) (F : Finset V) :
    SimpComplex (JoinVertex n p α k s) :=
  (diffComplex (stdGenSet p α) h).induced
    { v | ∃ u ∈ F, @inner ℝ (TargetE p α k s d) _ (negSpherePt (emb u)).val
        (sarkariaMap hk P v) ≤ 0 }

lemma gboxCarrier_mono {n p α k s d : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (P : Fin n → Fin d → ℝ) (h : MatchIdx n → ElemAb p α)
    {V : Type*} (emb : V → TargetSphere p α k s d) {F1 F2 : Finset V} (h12 : F1 ⊆ F2) :
    ∀ σ, (gboxCarrier hk P h emb F1).IsFace σ → (gboxCarrier hk P h emb F2).IsFace σ :=
  fun _ hσ => ⟨hσ.1, fun _ hv => let ⟨u, hu, hle⟩ := hσ.2 hv; ⟨u, h12 hu, hle⟩⟩

lemma gboxCarrier_eq_gboxUnion {n p α k s d : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (P : Fin n → Fin d → ℝ) (h : MatchIdx n → ElemAb p α)
    {V : Type*} (emb : V → TargetSphere p α k s d)
    (hemb : ∀ v, (emb v).val ∈ FixedSubspace p α k s d)
    (F : Finset V) (hF : F.Nonempty) :
    let _ : Nonempty F := ⟨⟨hF.choose, hF.choose_spec⟩⟩
    gboxCarrier hk P h emb F =
      (diffComplex (stdGenSet p α) h).induced
        (GBox.union fun u : F => gboxOfFixed hk P (emb u.val) (hemb u.val)).toSet := by
  have : Nonempty F := ⟨⟨hF.choose, hF.choose_spec⟩⟩
  unfold gboxCarrier
  congr 1
  ext v
  simp only [GBox.toSet, GBox.union, gboxOfFixed, Set.mem_ofPred_eq, Set.mem_iUnion]
  exact ⟨fun ⟨u, hu, hle⟩ => ⟨⟨u, hu⟩, hle⟩, fun ⟨u, hle⟩ => ⟨u.val, u.property, hle⟩⟩

/-- Monotone spherical-cap union carrier `D(F) = ⋃_{u ∈ F} cap(-emb u)` on `TargetSphere`. -/
def capCarrier {p α k s d : ℕ} [NeZero p] {V : Type*}
    (emb : V → TargetSphere p α k s d) (F : Finset V) : Set (TargetSphere p α k s d) :=
  sphericalCapUnion (E := TargetE p α k s d) ((fun u => negSpherePt (emb u)) '' (F : Set V))

lemma capCarrier_mono {p α k s d : ℕ} [NeZero p] {V : Type*}
    (emb : V → TargetSphere p α k s d) {F1 F2 : Finset V} (h12 : F1 ⊆ F2) :
    capCarrier emb F1 ⊆ capCarrier emb F2 :=
  sphericalCapUnion_mono (Set.image_mono (Finset.coe_subset.mpr h12))

lemma capCarrier_inv {p α k s d : ℕ} [NeZero p] {V : Type*}
    (emb : V → TargetSphere p α k s d)
    (hemb : ∀ v, (emb v).val ∈ FixedSubspace p α k s d)
    (F : Finset V) (g : ElemAb p α) (x : TargetSphere p α k s d) (hx : x ∈ capCarrier emb F) :
    g +ᵥ x ∈ capCarrier emb F := by
  obtain ⟨y, ⟨u, hu, rfl⟩, hle⟩ := hx
  refine ⟨negSpherePt (emb u), ⟨u, hu, rfl⟩, ?_⟩
  change @inner ℝ (TargetE p α k s d) _ (negSpherePt (emb u)).val (g +ᵥ x.val) ≤ 1 / 2
  rw [inner_fixed_vadd (negSpherePt_fixed (hemb u)) g]
  exact hle

def capCarrier_contractible {p α k s d : ℕ} [NeZero p] {V : Type*}
    (emb : V → TargetSphere p α k s d) (F : Finset V) (hF : F.Nonempty)
    (hdist : ∀ u ∈ F, ∀ v ∈ F, dist (emb u) (emb v) ≤ (1 : ℝ) / 4) :
    SingContractible p (capCarrier emb F) :=
  let u0 := hF.choose
  let hu0 : u0 ∈ F := hF.choose_spec
  sphericalCapUnion_singContractible (E := TargetE p α k s d) p
    ((fun u => negSpherePt (emb u)) '' (F : Set V))
    (negSpherePt (emb u0)) ⟨u0, hu0, rfl⟩ (by
      rintro _ ⟨u, hu, rfl⟩
      have hd := hdist u hu u0 hu0
      rw [← dist_negSpherePt] at hd
      simpa [Subtype.dist_eq, dist_eq_norm] using hd)

/-- Main geometric cap estimate: `sarkariaRealize` sends every simplex of `gboxCarrier F` into
    `capCarrier F` when `diam(emb '' F) <= delta / (2 * M_A)`. -/
lemma sarkariaRealize_in_capCarrier {n p α k s d m : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hks : 2 ≤ k + s)
    (P : Fin n → Fin d → ℝ) (h : MatchIdx n → ElemAb p α)
    {V : Type*} (emb : V → TargetSphere p α k s d)
    {δ MA : ℝ} (hδ : 0 < δ) (hMA : 0 < MA)
    (hbound : ∀ v : JoinVertex n p α k s, ‖sarkariaMap hk P v‖ ≤ MA)
    (F : Finset V) (hF : F.Nonempty)
    (hdist : ∀ u ∈ F, ∀ v ∈ F, dist (emb u) (emb v) ≤ δ / (2 * MA))
    (t : OrdTuple (JoinVertex n p α k s) m)
    (ht : OrdTupleIn (gboxCarrier hk P h emb F) t)
    (hnorm : ∀ w : StdSimplex m, δ ≤ ‖∑ i : Fin (m + 1), w.val i • sarkariaMap hk P (t i)‖) :
    SingSimplexIn (capCarrier emb F) (sarkariaRealize hk hks P t) := by
  have hnd : ∀ w : StdSimplex m, (∑ i : Fin (m + 1), w.val i • sarkariaMap hk P (t i)) ≠ 0 :=
    fun w => norm_ne_zero_iff.mp (by linarith [hnorm w])
  obtain ⟨u0, hu0⟩ := hF
  rintro _ ⟨w, rfl⟩
  refine ⟨negSpherePt (emb u0), ⟨u0, hu0, rfl⟩, ?_⟩
  let x : TargetE p α k s d := ∑ i : Fin (m + 1), w.val i • sarkariaMap hk P (t i)
  have hx_ge : δ ≤ ‖x‖ := hnorm w
  have hx_pos : 0 < ‖x‖ := by linarith
  change @inner ℝ (TargetE p α k s d) _ (negSpherePt (emb u0)).val
    (sarkariaRealize hk hks P t w).val ≤ 1 / 2
  rw [sarkariaRealize_apply_of_ne hk hks P t hnd w]
  change @inner ℝ (TargetE p α k s d) _ (negSpherePt (emb u0)).val (‖x‖⁻¹ • x) ≤ 1 / 2
  rw [targetE_inner_smul_right, inv_mul_le_iff₀ hx_pos]
  have hterm : ∀ i : Fin (m + 1),
      @inner ℝ (TargetE p α k s d) _ (negSpherePt (emb u0)).val (sarkariaMap hk P (t i)) ≤
        δ / 2 := by
    intro i
    obtain ⟨ui, hui, hle⟩ := ht.2 (Finset.mem_coe.mpr
      ((@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mpr ⟨i, Finset.mem_univ i, rfl⟩))
    have hcs : @inner ℝ (TargetE p α k s d) _
        ((negSpherePt (emb u0)).val - (negSpherePt (emb ui)).val) (sarkariaMap hk P (t i)) ≤
        ‖(negSpherePt (emb u0)).val - (negSpherePt (emb ui)).val‖ * ‖sarkariaMap hk P (t i)‖ :=
      real_inner_le_norm _ _
    have hsplit : @inner ℝ (TargetE p α k s d) _ (negSpherePt (emb u0)).val (sarkariaMap hk P (t i)) =
        @inner ℝ (TargetE p α k s d) _ (negSpherePt (emb ui)).val (sarkariaMap hk P (t i)) +
        @inner ℝ (TargetE p α k s d) _
          ((negSpherePt (emb u0)).val - (negSpherePt (emb ui)).val) (sarkariaMap hk P (t i)) := by
      rw [inner_sub_left]; ring
    have hd_le : ‖(negSpherePt (emb u0)).val - (negSpherePt (emb ui)).val‖ ≤ δ / (2 * MA) := by
      have hd := hdist u0 hu0 ui hui
      rw [← dist_negSpherePt] at hd
      simpa [Subtype.dist_eq, dist_eq_norm] using hd
    have hprod : ‖(negSpherePt (emb u0)).val - (negSpherePt (emb ui)).val‖ *
        ‖sarkariaMap hk P (t i)‖ ≤ δ / 2 := by
      calc ‖(negSpherePt (emb u0)).val - (negSpherePt (emb ui)).val‖ * ‖sarkariaMap hk P (t i)‖
          ≤ (δ / (2 * MA)) * MA := mul_le_mul hd_le (hbound (t i)) (norm_nonneg _) (by positivity)
        _ = δ / 2 := by field_simp [hMA.ne']
    linarith
  have hsum : @inner ℝ (TargetE p α k s d) _ (negSpherePt (emb u0)).val x ≤ δ / 2 := by
    simp only [x, targetE_inner_sum, targetE_inner_smul_right]
    calc ∑ i : Fin (m + 1), w.val i *
            @inner ℝ (TargetE p α k s d) _ (negSpherePt (emb u0)).val (sarkariaMap hk P (t i))
        ≤ ∑ i : Fin (m + 1), w.val i * (δ / 2) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hterm i) (w.property.1 i)
      _ = δ / 2 := by rw [← Finset.sum_mul, w.property.2, one_mul]
  linarith

end BlagojevicTverberg
end
