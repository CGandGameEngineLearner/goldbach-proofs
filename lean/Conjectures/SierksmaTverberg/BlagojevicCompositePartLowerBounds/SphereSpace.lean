import Mathlib
import Conjectures.SierksmaTverberg.BlagojevicCompositePartLowerBounds.Common
import Conjectures.SierksmaTverberg.BlagojevicCompositePartLowerBounds.BarCocycle

noncomputable section
open scoped BigOperators Classical

namespace BlagojevicTverberg

/-! ### Section 1: Target space `TargetE`, `TargetSphere`, `G`-action, and `FixedSubspace` -/

/-- Ambient Euclidean space `R^(Lambda x (d + 1))` where `Lambda = (ElemAb p alpha x Fin k) + Fin s`. -/
abbrev AmbientVec (p α k s d : ℕ) :=
  EuclideanSpace ℝ (((ElemAb p α × Fin k) ⊕ Fin s) × Fin (d + 1))

/-- Translation of labels by `g : ElemAb p alpha` (kept local to avoid `AddAction` instance clashes). -/
def sphereLabelShift {p α k s : ℕ} (g : ElemAb p α) :
    (ElemAb p α × Fin k) ⊕ Fin s → (ElemAb p α × Fin k) ⊕ Fin s
  | Sum.inl (u, ι) => Sum.inl (g + u, ι)
  | Sum.inr ℓ => Sum.inr ℓ

lemma sphereLabelShift_zero {p α k s : ℕ} (c : (ElemAb p α × Fin k) ⊕ Fin s) :
    sphereLabelShift (0 : ElemAb p α) c = c := by
  cases c with
  | inl x => simp [sphereLabelShift]
  | inr ℓ => rfl

lemma sphereLabelShift_add {p α k s : ℕ} (g1 g2 : ElemAb p α)
    (c : (ElemAb p α × Fin k) ⊕ Fin s) :
    sphereLabelShift (g1 + g2) c = sphereLabelShift g1 (sphereLabelShift g2 c) := by
  cases c with
  | inl x => simp [sphereLabelShift, add_assoc]
  | inr ℓ => rfl

/-- Bijection induced by `sphereLabelShift g`. -/
def sphereLabelEquiv {p α k s : ℕ} (g : ElemAb p α) :
    ((ElemAb p α × Fin k) ⊕ Fin s) ≃ ((ElemAb p α × Fin k) ⊕ Fin s) where
  toFun := sphereLabelShift g
  invFun := sphereLabelShift (-g)
  left_inv c := by rw [← sphereLabelShift_add, neg_add_cancel, sphereLabelShift_zero]
  right_inv c := by rw [← sphereLabelShift_add, add_neg_cancel, sphereLabelShift_zero]

/-- Zero-column-sum test subspace `E = W_r^(d+1)`. -/
def TargetE (p α k s d : ℕ) [NeZero p] : Submodule ℝ (AmbientVec p α k s d) :=
  { carrier := { y | ∀ κ : Fin (d + 1), ∑ c : (ElemAb p α × Fin k) ⊕ Fin s, y (c, κ) = 0 }, add_mem' := fun {x y} hx hy κ => by
      simp only [PiLp.add_apply, Finset.sum_add_distrib, hx κ, hy κ, add_zero]
    zero_mem' := fun κ => by simp
    smul_mem' := fun a {x} hx κ => by
      simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx κ, mul_zero] }

/-- Ambient left action `(g +v y)(c, k) = y((-g) + c, k)`. -/
def ambientShift {p α k s d : ℕ} (g : ElemAb p α) (y : AmbientVec p α k s d) :
    AmbientVec p α k s d :=
  WithLp.toLp 2 (fun p' => y (sphereLabelShift (-g) p'.1, p'.2))

lemma ambientShift_apply {p α k s d : ℕ} (g : ElemAb p α) (y : AmbientVec p α k s d)
    (c : (ElemAb p α × Fin k) ⊕ Fin s) (κ : Fin (d + 1)) :
    ambientShift g y (c, κ) = y (sphereLabelShift (-g) c, κ) := rfl

lemma ambientShift_zero {p α k s d : ℕ} (y : AmbientVec p α k s d) :
    ambientShift (0 : ElemAb p α) y = y := by
  ext ⟨c, κ⟩
  simp [ambientShift, sphereLabelShift_zero]

lemma ambientShift_add {p α k s d : ℕ} (g1 g2 : ElemAb p α) (y : AmbientVec p α k s d) :
    ambientShift (g1 + g2) y = ambientShift g1 (ambientShift g2 y) := by
  ext ⟨c, κ⟩
  simp only [ambientShift_apply, neg_add, sphereLabelShift_add]
  cases c with
  | inl x =>
    simp only [sphereLabelShift]
    exact congrArg (fun u => y (Sum.inl (u, x.2), κ))
      (funext fun i => by simp [add_comm, add_left_comm, add_assoc])
  | inr ℓ => rfl

lemma ambientShift_mem_targetE {p α k s d : ℕ} [NeZero p] (g : ElemAb p α) {y : AmbientVec p α k s d}
    (hy : y ∈ TargetE p α k s d) : ambientShift g y ∈ TargetE p α k s d := by
  intro κ
  change ∑ c, y (sphereLabelEquiv (p := p) (α := α) (k := k) (s := s) (-g) c, κ) = 0
  rw [Equiv.sum_comp (sphereLabelEquiv (p := p) (α := α) (k := k) (s := s) (-g)) (fun c => y (c, κ))]
  exact hy κ

lemma norm_ambientShift {p α k s d : ℕ} [NeZero p] (g : ElemAb p α) (y : AmbientVec p α k s d) :
    ‖ambientShift g y‖ = ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  let e : (((ElemAb p α × Fin k) ⊕ Fin s) × Fin (d + 1)) ≃
      (((ElemAb p α × Fin k) ⊕ Fin s) × Fin (d + 1)) :=
    Equiv.prodCongr (sphereLabelEquiv (p := p) (α := α) (k := k) (s := s) (-g)) (Equiv.refl (Fin (d + 1)))
  change ∑ x, ‖y (e x)‖ ^ 2 = ∑ x, ‖y x‖ ^ 2
  exact Equiv.sum_comp e (fun x => ‖y x‖ ^ 2)

lemma continuous_ambientShift {p α k s d : ℕ} [NeZero p] (g : ElemAb p α) :
    Continuous (ambientShift (p := p) (α := α) (k := k) (s := s) (d := d) g) := by
  have hlin : Continuous (fun y : AmbientVec p α k s d =>
      (fun p' : ((ElemAb p α × Fin k) ⊕ Fin s) × Fin (d + 1) =>
        y (sphereLabelShift (-g) p'.1, p'.2))) :=
    continuous_pi fun p' => (EuclideanSpace.proj _).continuous
  exact (PiLp.continuous_toLp 2 _).comp hlin

instance instAddActionTargetE (p α k s d : ℕ) [NeZero p] :
    AddAction (ElemAb p α) (TargetE p α k s d) :=
  { vadd := fun g y => ⟨ambientShift g y.val, ambientShift_mem_targetE g y.property⟩
    zero_vadd := fun y => Subtype.ext (ambientShift_zero y.val), add_vadd := fun g1 g2 y => Subtype.ext (ambientShift_add g1 g2 y.val) }

/-- Unit sphere `S(E)` inside `TargetE`. -/
abbrev TargetSphere (p α k s d : ℕ) [NeZero p] := { y : TargetE p α k s d // ‖y.val‖ = 1 }

instance instAddActionTargetSphere (p α k s d : ℕ) [NeZero p] :
    AddAction (ElemAb p α) (TargetSphere p α k s d) :=
  { vadd := fun g y => ⟨g +ᵥ y.val, by
      change ‖ambientShift g y.val.val‖ = 1
      rw [norm_ambientShift, y.property]⟩
    zero_vadd := fun y => Subtype.ext (zero_vadd _ y.val), add_vadd := fun g1 g2 y => Subtype.ext (add_vadd g1 g2 y.val) }

instance instContinuousConstVAddTargetSphere (p α k s d : ℕ) [NeZero p] :
    ContinuousConstVAdd (ElemAb p α) (TargetSphere p α k s d) where
  continuous_const_vadd g := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (continuous_ambientShift g).comp (continuous_subtype_val.comp continuous_subtype_val)

instance instCompactSpaceTargetSphere (p α k s d : ℕ) [NeZero p] :
    CompactSpace (TargetSphere p α k s d) := by
  have hc : IsCompact ({ y : TargetE p α k s d | ‖y.val‖ = 1 }) := by
    simpa [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : TargetE p α k s d) 1
  exact isCompact_iff_compactSpace.mp hc

lemma targetSphere_vadd_coord {p α k s d : ℕ} [NeZero p] (g : ElemAb p α)
    (y : TargetSphere p α k s d) (c : (ElemAb p α × Fin k) ⊕ Fin s) (κ : Fin (d + 1)) :
    (g +ᵥ y).val.val (c, κ) = y.val.val (sphereLabelShift (-g) c, κ) := rfl

/-- Dimension `Q = (k + s - 1) * (d + 1)` of the fixed subspace `E^G`. -/
def fixedDim (k s d : ℕ) : ℕ := (k + s - 1) * (d + 1)

/-- Fixed subspace `E^G`: constant on every `G`-orbit. -/
def FixedSubspace (p α k s d : ℕ) [NeZero p] : Submodule ℝ (TargetE p α k s d) :=
  { carrier := { y | ∀ (g : ElemAb p α) (c : (ElemAb p α × Fin k) ⊕ Fin s) (κ : Fin (d + 1)),
        y.val (sphereLabelShift g c, κ) = y.val (c, κ) }, add_mem' := fun {x y} hx hy g c κ => by
      change x.val (sphereLabelShift g c, κ) + y.val (sphereLabelShift g c, κ) =
        x.val (c, κ) + y.val (c, κ)
      rw [hx g c κ, hy g c κ]
    zero_mem' := fun g c κ => rfl
    smul_mem' := fun a {x} hx g c κ => by
      change a * x.val (sphereLabelShift g c, κ) = a * x.val (c, κ)
      rw [hx g c κ] }

lemma fixedSubspace_iff_vadd {p α k s d : ℕ} [NeZero p] (y : TargetE p α k s d) :
    y ∈ FixedSubspace p α k s d ↔ ∀ g : ElemAb p α, g +ᵥ y = y := by
  constructor
  · intro hy g
    apply Subtype.ext; ext ⟨c, κ⟩
    exact hy (-g) c κ
  · intro hy g c κ
    have h := congrArg (fun z : TargetE p α k s d => z.val (c, κ)) (hy (-g))
    change y.val (sphereLabelShift (-(-g)) c, κ) = y.val (c, κ) at h
    rwa [neg_neg] at h

lemma fixedSubspace_vadd_sphere {p α k s d : ℕ} [NeZero p] {y : TargetSphere p α k s d}
    (hy : y.val ∈ FixedSubspace p α k s d) (g : ElemAb p α) :
    g +ᵥ y = y :=
  Subtype.ext ((fixedSubspace_iff_vadd y.val).mp hy g)

/-! Orbit-index parameterization of `FixedSubspace` and `fixedCoordEquiv`. -/

/-- Orbit index `Fin (k + s)` corresponding to `Fin k + Fin s`. -/
private def orbitOfLabel {p α k s : ℕ} : ((ElemAb p α × Fin k) ⊕ Fin s) → Fin (k + s)
  | Sum.inl (_, ι) => ⟨ι.val, by omega⟩
  | Sum.inr ℓ => ⟨k + ℓ.val, by omega⟩

/-- Canonical representative of orbit `o : Fin (k + s)`. -/
private def repOfOrbit {p α k s : ℕ} (o : Fin (k + s)) : (ElemAb p α × Fin k) ⊕ Fin s :=
  if h : o.val < k then Sum.inl (0, ⟨o.val, h⟩) else Sum.inr ⟨o.val - k, by omega⟩

private lemma orbitOfLabel_rep {p α k s : ℕ} (o : Fin (k + s)) :
    orbitOfLabel (p := p) (α := α) (repOfOrbit o) = o := by
  unfold repOfOrbit
  split_ifs with h
  · ext; simp [orbitOfLabel]
  · ext; simp [orbitOfLabel]; omega

/-- Orbit cardinality weight (`p^alpha` on free orbits, `1` on fixed orbits). -/
private def orbitWeight (p α k s : ℕ) (o : Fin (k + s)) : ℝ :=
  if o.val < k then ((p ^ α : ℕ) : ℝ) else 1

private lemma orbitWeight_pos {p α k s : ℕ} [Fact p.Prime] (o : Fin (k + s)) :
    0 < orbitWeight p α k s o := by
  unfold orbitWeight
  split_ifs
  · exact_mod_cast pow_pos (Fact.out : p.Prime).pos α
  · exact zero_lt_one

private lemma sum_over_labels_eq_sum_orbits {p α k s : ℕ} [NeZero p]
    (f : Fin (k + s) → ℝ) :
    (∑ c : (ElemAb p α × Fin k) ⊕ Fin s, f (orbitOfLabel (p := p) (α := α) c)) =
      ∑ o : Fin (k + s), orbitWeight p α k s o * f o := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hL : (∑ u : ElemAb p α, ∑ ι : Fin k, f ⟨ι.val, by omega⟩) =
      ∑ ι : Fin k, ((p ^ α : ℕ) : ℝ) * f ⟨ι.val, by omega⟩ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      nsmul_eq_mul]
  change (∑ u : ElemAb p α, ∑ ι : Fin k, f ⟨ι.val, by omega⟩) +
      (∑ ℓ : Fin s, f ⟨k + ℓ.val, by omega⟩) = _
  rw [hL, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun ι _ => ?_
    simp only [orbitWeight, Fin.val_castAdd, ι.isLt, ↓reduceIte]
    congr 1
  · refine Finset.sum_congr rfl fun ℓ _ => ?_
    have hnot : ¬ (k + ℓ.val < k) := by omega
    simp only [orbitWeight, Fin.val_natAdd, hnot, ↓reduceIte, one_mul]
    rfl

private lemma fixed_apply_eq_rep {p α k s d : ℕ} [NeZero p] (y : FixedSubspace p α k s d)
    (c : (ElemAb p α × Fin k) ⊕ Fin s) (κ : Fin (d + 1)) :
    y.val.val (c, κ) = y.val.val (repOfOrbit (p := p) (α := α) (s := s) (orbitOfLabel (p := p) (α := α) (s := s) c), κ) := by
  cases c with
  | inl x =>
    rcases x with ⟨u, ι⟩
    have hrep : repOfOrbit (p := p) (α := α) (k := k) (s := s)
        (orbitOfLabel (p := p) (α := α) (k := k) (s := s) (Sum.inl (u, ι))) = Sum.inl (0, ι) := by
      simp [orbitOfLabel, repOfOrbit, ι.isLt]
    rw [hrep]
    have hsh := y.property u (Sum.inl (0, ι)) κ
    simpa [sphereLabelShift] using hsh
  | inr ℓ =>
    have hrep : repOfOrbit (p := p) (α := α) (k := k) (s := s)
        (orbitOfLabel (p := p) (α := α) (k := k) (s := s) (Sum.inr ℓ)) = Sum.inr ℓ := by
      simp [orbitOfLabel, repOfOrbit, show ¬ (k + ℓ.val < k) by omega]
    rw [hrep]

/-- Decode `Fin ((k + s - 1) * (d + 1))` into `Fin (k + s - 1) x Fin (d + 1)`. -/
private def fixedIdxEquiv (k s d : ℕ) :
    Fin (fixedDim k s d) ≃ Fin (k + s - 1) × Fin (d + 1) :=
  finProdFinEquiv.symm

/-- Reconstruct orbit values from the first `k + s - 1` orbit coordinates. -/
private def fixedOrbitVal (p α k s d : ℕ) (hks : 2 ≤ k + s)
    (v : Fin (fixedDim k s d) → ℝ) (o : Fin (k + s)) (κ : Fin (d + 1)) : ℝ :=
  if h : o.val < k + s - 1 then
    v ((fixedIdxEquiv k s d).symm (⟨o.val, h⟩, κ))
  else
    -(orbitWeight p α k s ⟨k + s - 1, by omega⟩)⁻¹ *
      ∑ j : Fin (k + s - 1),
        orbitWeight p α k s ⟨j.val, by omega⟩ * v ((fixedIdxEquiv k s d).symm (j, κ))

private lemma fixedOrbitVal_sum {p α k s d : ℕ} [Fact p.Prime] (hks : 2 ≤ k + s)
    (v : Fin (fixedDim k s d) → ℝ) (κ : Fin (d + 1)) :
    (∑ o : Fin (k + s), orbitWeight p α k s o * fixedOrbitVal p α k s d hks v o κ) = 0 := by
  let e : Fin (k + s) ≃ Fin ((k + s - 1) + 1) := finCongr (by omega)
  rw [← Equiv.sum_comp e.symm]
  rw [Fin.sum_univ_castSucc]
  have hcast : ∀ j : Fin (k + s - 1), e.symm j.castSucc = ⟨j.val, by omega⟩ := fun j => rfl
  have hlast : e.symm (Fin.last (k + s - 1)) = ⟨k + s - 1, by omega⟩ := rfl
  simp only [hcast, hlast]
  have h1 : ∀ j : Fin (k + s - 1),
      fixedOrbitVal p α k s d hks v ⟨j.val, by omega⟩ κ =
        v ((fixedIdxEquiv k s d).symm (j, κ)) := fun j => by
    simp [fixedOrbitVal, j.isLt]
  have h2 : fixedOrbitVal p α k s d hks v ⟨k + s - 1, by omega⟩ κ =
      -(orbitWeight p α k s ⟨k + s - 1, by omega⟩)⁻¹ *
        ∑ j : Fin (k + s - 1),
          orbitWeight p α k s ⟨j.val, by omega⟩ * v ((fixedIdxEquiv k s d).symm (j, κ)) := by
    simp [fixedOrbitVal]
  simp_rw [h1]
  rw [h2]
  have hw : orbitWeight p α k s ⟨k + s - 1, by omega⟩ ≠ 0 :=
    (orbitWeight_pos (p := p) (α := α) ⟨k + s - 1, by omega⟩).ne'
  field_simp [hw]
  ring

/-- Explicit linear equivalence `(Fin (fixedDim k s d) -> R) ~= FixedSubspace p alpha k s d`. -/
def fixedCoordEquiv (p α k s d : ℕ) [Fact p.Prime] (hks : 2 ≤ k + s) :
    (Fin (fixedDim k s d) → ℝ) ≃ₗ[ℝ] FixedSubspace p α k s d where
  toFun v :=
    ⟨⟨WithLp.toLp 2 (fun p' => fixedOrbitVal p α k s d hks v (orbitOfLabel p'.1) p'.2), by
      intro κ
      exact (sum_over_labels_eq_sum_orbits (p := p) (α := α) (k := k) (s := s)
        (fun o => fixedOrbitVal p α k s d hks v o κ)).trans (fixedOrbitVal_sum hks v κ)⟩, by
      intro g c κ
      change fixedOrbitVal p α k s d hks v (orbitOfLabel (sphereLabelShift g c)) κ =
        fixedOrbitVal p α k s d hks v (orbitOfLabel c) κ
      cases c with
      | inl x => rfl
      | inr ℓ => rfl⟩
  map_add' v w := by
    apply Subtype.ext; apply Subtype.ext; ext ⟨c, κ⟩
    change fixedOrbitVal p α k s d hks (v + w) (orbitOfLabel c) κ =
      fixedOrbitVal p α k s d hks v (orbitOfLabel c) κ +
      fixedOrbitVal p α k s d hks w (orbitOfLabel c) κ
    unfold fixedOrbitVal
    split_ifs
    · rfl
    · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a v := by
    apply Subtype.ext; apply Subtype.ext; ext ⟨c, κ⟩
    change fixedOrbitVal p α k s d hks (a • v) (orbitOfLabel c) κ =
      a * fixedOrbitVal p α k s d hks v (orbitOfLabel c) κ
    unfold fixedOrbitVal
    split_ifs
    · rfl
    · simp only [Pi.smul_apply, smul_eq_mul]
      have hmul : ∑ j : Fin (k + s - 1),
          orbitWeight p α k s ⟨j.val, by omega⟩ * (a * v ((fixedIdxEquiv k s d).symm (j, κ))) =
          a * ∑ j : Fin (k + s - 1),
            orbitWeight p α k s ⟨j.val, by omega⟩ * v ((fixedIdxEquiv k s d).symm (j, κ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hmul]; ring
  invFun y idx :=
    let p' := fixedIdxEquiv k s d idx
    y.val.val (repOfOrbit ⟨p'.1.val, by omega⟩, p'.2)
  left_inv v := by
    funext idx
    change fixedOrbitVal p α k s d hks v
      (orbitOfLabel (repOfOrbit ⟨(fixedIdxEquiv k s d idx).1.val, by omega⟩))
      (fixedIdxEquiv k s d idx).2 = v idx
    rw [orbitOfLabel_rep]
    simp [fixedOrbitVal, (fixedIdxEquiv k s d idx).1.isLt]
  right_inv y := by
    apply Subtype.ext; apply Subtype.ext; ext ⟨c, κ⟩
    change fixedOrbitVal p α k s d hks
      (fun idx => y.val.val (repOfOrbit ⟨(fixedIdxEquiv k s d idx).1.val, by omega⟩,
        (fixedIdxEquiv k s d idx).2)) (orbitOfLabel c) κ = y.val.val (c, κ)
    rw [fixed_apply_eq_rep y c κ]
    generalize orbitOfLabel (p := p) (α := α) (k := k) (s := s) c = o
    unfold fixedOrbitVal
    by_cases h : o.val < k + s - 1
    · rw [dif_pos h]
      simp
    · rw [dif_neg h]
      have hlast : o = ⟨k + s - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ :=
        Fin.ext (by dsimp only; have hlt := o.isLt; omega)
      conv_rhs => rw [hlast]
      have hsum0 : ∑ o : Fin (k + s), orbitWeight p α k s o * y.val.val (repOfOrbit o, κ) = 0 := by
        rw [← sum_over_labels_eq_sum_orbits (p := p) (α := α) (k := k) (s := s)]
        have heq : (∑ c' : (ElemAb p α × Fin k) ⊕ Fin s,
            y.val.val (repOfOrbit (orbitOfLabel c'), κ)) =
            ∑ c' : (ElemAb p α × Fin k) ⊕ Fin s, y.val.val (c', κ) :=
          Finset.sum_congr rfl fun c' _ => (fixed_apply_eq_rep y c' κ).symm
        rw [heq]
        exact y.val.property κ
      let e : Fin (k + s) ≃ Fin ((k + s - 1) + 1) := finCongr (by omega)
      rw [← Equiv.sum_comp e.symm, Fin.sum_univ_castSucc] at hsum0
      have hcast : ∀ j : Fin (k + s - 1), e.symm j.castSucc = ⟨j.val, by omega⟩ := fun j => rfl
      have hlast' : e.symm (Fin.last (k + s - 1)) = ⟨k + s - 1, by omega⟩ := rfl
      simp only [hcast, hlast'] at hsum0
      have hw : orbitWeight p α k s ⟨k + s - 1, by omega⟩ ≠ 0 :=
        (orbitWeight_pos (p := p) (α := α) ⟨k + s - 1, by omega⟩).ne'
      simp only [Equiv.apply_symm_apply]
      have hsol : orbitWeight p α k s ⟨k + s - 1, by omega⟩ *
          y.val.val (repOfOrbit ⟨k + s - 1, by omega⟩, κ) =
          -(∑ j : Fin (k + s - 1),
            orbitWeight p α k s ⟨j.val, by omega⟩ *
              y.val.val (repOfOrbit ⟨j.val, by omega⟩, κ)) := by linarith
      calc
        -(orbitWeight p α k s ⟨k + s - 1, by omega⟩)⁻¹ *
            ∑ j : Fin (k + s - 1),
              orbitWeight p α k s ⟨j.val, by omega⟩ *
                y.val.val (repOfOrbit ⟨j.val, by omega⟩, κ)
          = (orbitWeight p α k s ⟨k + s - 1, by omega⟩)⁻¹ *
              -(∑ j : Fin (k + s - 1),
                orbitWeight p α k s ⟨j.val, by omega⟩ *
                  y.val.val (repOfOrbit ⟨j.val, by omega⟩, κ)) := by ring
        _ = (orbitWeight p α k s ⟨k + s - 1, by omega⟩)⁻¹ *
              (orbitWeight p α k s ⟨k + s - 1, by omega⟩ *
                y.val.val (repOfOrbit ⟨k + s - 1, by omega⟩, κ)) := by rw [← hsol]
        _ = y.val.val (repOfOrbit ⟨k + s - 1, by omega⟩, κ) := by field_simp [hw]

/-- `G`-invariant orbit-average linear projection `TargetE -> FixedSubspace`. -/
def fixedProj (p α k s d : ℕ) [Fact p.Prime] :
    TargetE p α k s d →ₗ[ℝ] FixedSubspace p α k s d where
  toFun y :=
    ⟨⟨WithLp.toLp 2 (fun p' =>
      match p'.1 with
      | Sum.inl (_, ι) => ((p ^ α : ℕ) : ℝ)⁻¹ * ∑ u : ElemAb p α, y.val (Sum.inl (u, ι), p'.2)
      | Sum.inr ℓ => y.val (Sum.inr ℓ, p'.2)), by
      intro κ
      have hsplit : (∑ c : (ElemAb p α × Fin k) ⊕ Fin s,
          (match c with
          | Sum.inl (_, ι) => ((p ^ α : ℕ) : ℝ)⁻¹ * ∑ u : ElemAb p α, y.val (Sum.inl (u, ι), κ)
          | Sum.inr ℓ => y.val (Sum.inr ℓ, κ))) =
          (∑ u : ElemAb p α, ∑ ι : Fin k,
            ((p ^ α : ℕ) : ℝ)⁻¹ * ∑ u' : ElemAb p α, y.val (Sum.inl (u', ι), κ)) +
          ∑ ℓ : Fin s, y.val (Sum.inr ℓ, κ) := by
        rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      change (∑ c : (ElemAb p α × Fin k) ⊕ Fin s,
          (match c with
          | Sum.inl (_, ι) => ((p ^ α : ℕ) : ℝ)⁻¹ * ∑ u : ElemAb p α, y.val (Sum.inl (u, ι), κ)
          | Sum.inr ℓ => y.val (Sum.inr ℓ, κ))) = 0
      rw [hsplit]
      have hcard : ((p ^ α : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (pow_pos (Fact.out : p.Prime).pos α).ne'
      have hL : (∑ _u : ElemAb p α, ∑ ι : Fin k,
          ((p ^ α : ℕ) : ℝ)⁻¹ * ∑ u' : ElemAb p α, y.val (Sum.inl (u', ι), κ)) =
          ∑ u : ElemAb p α, ∑ ι : Fin k, y.val (Sum.inl (u, ι), κ) := by
        rw [Finset.sum_comm]
        refine Eq.trans ?_ (Finset.sum_comm)
        refine Finset.sum_congr rfl fun ι _ => ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
          nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hcard, one_mul]
      rw [hL]
      have hy0 := y.property κ
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hy0
      exact hy0⟩, by
      intro g c κ
      cases c with
      | inl x => rfl
      | inr ℓ => rfl⟩
  map_add' x y := by
    apply Subtype.ext; apply Subtype.ext; ext ⟨c, κ⟩
    cases c with
    | inl p' =>
      change ((p ^ α : ℕ) : ℝ)⁻¹ * ∑ u, (x.val (Sum.inl (u, p'.2), κ) + y.val (Sum.inl (u, p'.2), κ)) = _
      simp [Finset.sum_add_distrib, mul_add]
    | inr ℓ => rfl
  map_smul' a x := by
    apply Subtype.ext; apply Subtype.ext; ext ⟨c, κ⟩
    cases c with
    | inl p' =>
      change ((p ^ α : ℕ) : ℝ)⁻¹ * ∑ u, a * x.val (Sum.inl (u, p'.2), κ) =
        a * (((p ^ α : ℕ) : ℝ)⁻¹ * ∑ u, x.val (Sum.inl (u, p'.2), κ))
      rw [← Finset.mul_sum]; ring
    | inr ℓ => rfl

lemma fixedProj_eq_self {p α k s d : ℕ} [Fact p.Prime]
    {y : TargetE p α k s d} (hy : y ∈ FixedSubspace p α k s d) :
    (fixedProj p α k s d y).val = y := by
  apply Subtype.ext; ext ⟨c, κ⟩
  cases c with
  | inl x =>
    rcases x with ⟨u0, ι⟩
    change ((p ^ α : ℕ) : ℝ)⁻¹ * ∑ u : ElemAb p α, y.val (Sum.inl (u, ι), κ) =
      y.val (Sum.inl (u0, ι), κ)
    have hconst : ∀ u : ElemAb p α, y.val (Sum.inl (u, ι), κ) = y.val (Sum.inl (u0, ι), κ) := by
      intro u
      have h := hy (u - u0) (Sum.inl (u0, ι)) κ
      simpa [sphereLabelShift, sub_add_cancel] using h
    simp_rw [hconst]
    have hcard : ((p ^ α : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (pow_pos (Fact.out : p.Prime).pos α).ne'
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
  | inr ℓ => rfl

lemma fixedProj_vadd {p α k s d : ℕ} [Fact p.Prime] (g : ElemAb p α)
    (y : TargetE p α k s d) :
    fixedProj p α k s d (g +ᵥ y) = fixedProj p α k s d y := by
  apply Subtype.ext; apply Subtype.ext; ext ⟨c, κ⟩
  cases c with
  | inl x =>
    rcases x with ⟨u0, ι⟩
    change ((p ^ α : ℕ) : ℝ)⁻¹ * ∑ u : ElemAb p α, y.val (Sum.inl (-g + u, ι), κ) =
      ((p ^ α : ℕ) : ℝ)⁻¹ * ∑ u : ElemAb p α, y.val (Sum.inl (u, ι), κ)
    congr 1
    exact Equiv.sum_comp (Equiv.addLeft (-g)) (fun u => y.val (Sum.inl (u, ι), κ))
  | inr ℓ => rfl

/-- Global `G`-invariant fixed coordinate map `TargetSphere -> (Fin Q -> R)`. -/
def fixedCoord (p α k s d : ℕ) [Fact p.Prime] (hks : 2 ≤ k + s)
    (y : TargetSphere p α k s d) : Fin (fixedDim k s d) → ℝ :=
  (fixedCoordEquiv p α k s d hks).symm (fixedProj p α k s d y.val)

lemma fixedCoord_vadd {p α k s d : ℕ} [Fact p.Prime] (hks : 2 ≤ k + s)
    (g : ElemAb p α) (y : TargetSphere p α k s d) :
    fixedCoord p α k s d hks (g +ᵥ y) = fixedCoord p α k s d hks y := by
  unfold fixedCoord
  change (fixedCoordEquiv p α k s d hks).symm (fixedProj p α k s d (g +ᵥ y.val)) = _
  rw [fixedProj_vadd]

lemma continuous_fixedCoord (p α k s d : ℕ) [Fact p.Prime] (hks : 2 ≤ k + s) :
    Continuous (fixedCoord p α k s d hks) := by
  let L : TargetE p α k s d →ₗ[ℝ] (Fin (fixedDim k s d) → ℝ) :=
    (fixedCoordEquiv p α k s d hks).symm.toLinearMap.comp (fixedProj p α k s d)
  exact L.continuous_of_finiteDimensional.comp continuous_subtype_val

lemma fixedCoord_eq_zero_iff {p α k s d : ℕ} [Fact p.Prime] (hks : 2 ≤ k + s)
    (y : TargetSphere p α k s d) :
    fixedCoord p α k s d hks y = 0 ↔ fixedProj p α k s d y.val = 0 :=
  (fixedCoordEquiv p α k s d hks).symm.map_eq_zero_iff

/-- Normalized embedding `S(E^G) -> TargetSphere` from nonzero `v : Fin Q -> R`. -/
def fixedSphereEmbed (p α k s d : ℕ) [Fact p.Prime] (hks : 2 ≤ k + s)
    (v : Fin (fixedDim k s d) → ℝ) (hv : v ≠ 0) : TargetSphere p α k s d :=
  let w : TargetE p α k s d := (fixedCoordEquiv p α k s d hks v).val
  have hw : w ≠ 0 := by
    intro h0
    apply hv
    have hsub : fixedCoordEquiv p α k s d hks v = 0 := Subtype.ext h0
    exact (fixedCoordEquiv p α k s d hks).map_eq_zero_iff.mp hsub
  ⟨‖w‖⁻¹ • w, by
    change ‖‖w‖⁻¹ • w.val‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    have hpos : ‖w.val‖ ≠ 0 := norm_ne_zero_iff.mpr (fun h => hw (Subtype.ext h))
    exact inv_mul_cancel₀ hpos⟩

lemma fixedSphereEmbed_mem_fixed {p α k s d : ℕ} [Fact p.Prime] (hks : 2 ≤ k + s)
    (v : Fin (fixedDim k s d) → ℝ) (hv : v ≠ 0) :
    (fixedSphereEmbed p α k s d hks v hv).val ∈ FixedSubspace p α k s d :=
  (FixedSubspace p α k s d).smul_mem _ (fixedCoordEquiv p α k s d hks v).property

lemma fixedCoord_fixedSphereEmbed {p α k s d : ℕ} [Fact p.Prime] (hks : 2 ≤ k + s)
    (v : Fin (fixedDim k s d) → ℝ) (hv : v ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ fixedCoord p α k s d hks (fixedSphereEmbed p α k s d hks v hv) = t • v := by
  let w : FixedSubspace p α k s d := fixedCoordEquiv p α k s d hks v
  have hw : w.val ≠ 0 := fun h0 => hv ((fixedCoordEquiv p α k s d hks).map_eq_zero_iff.mp (Subtype.ext h0))
  refine ⟨‖w.val‖⁻¹, inv_pos.mpr (norm_pos_iff.mpr hw), ?_⟩
  unfold fixedCoord fixedSphereEmbed
  dsimp only
  rw [map_smul, map_smul]
  have hfix : fixedProj p α k s d w.val = w := Subtype.ext (fixedProj_eq_self w.property)
  rw [hfix]
  simp [w]

/-! ### Section 2: Finite Fourier projections via `ZMod.stdAddChar` and `p = 2` local primitive -/

/-- Additive character `g |-> ZMod.stdAddChar (linChar c g)`. -/
def elemChar (p α : ℕ) [NeZero p] (c : ElemAb p α) : AddChar (ElemAb p α) ℂ where
  toFun g := ZMod.stdAddChar (linChar c g)
  map_zero_eq_one' := by simp [linChar_zero_right]
  map_add_eq_mul' g1 g2 := by simp [linChar_add, AddChar.map_add_eq_mul]

lemma elemChar_ne_one {p α : ℕ} [NeZero p] {c : ElemAb p α} (hc : c ≠ 0) :
    elemChar p α c ≠ 1 := by
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hc (funext h)
  intro he
  have hx := congrArg (fun ψ : AddChar (ElemAb p α) ℂ => ψ (Pi.single i (1 : ZMod p))) he
  have hval : elemChar p α c (Pi.single i (1 : ZMod p)) = ZMod.stdAddChar (c i) := by
    simp [elemChar, linChar, Pi.single_apply]
  rw [hval] at hx
  change ZMod.stdAddChar (c i) = 1 at hx
  exact hi (ZMod.injective_stdAddChar (hx.trans (AddChar.map_zero_eq_one _).symm))

lemma sum_elemChar {p α : ℕ} [NeZero p] (c : ElemAb p α) :
    (∑ u : ElemAb p α, elemChar p α c u) = if c = 0 then ((p ^ α : ℕ) : ℂ) else 0 := by
  by_cases hc : c = 0
  · subst hc
    have h1 : ∀ u : ElemAb p α, elemChar p α 0 u = 1 := fun u => by simp [elemChar, linChar]
    simp_rw [h1]
    simp [ZMod.card]
  · rw [if_neg hc]
    exact AddChar.sum_eq_zero_of_ne_one (elemChar_ne_one hc)

/-- Complex Fourier projection of block `b`, coordinate `kappa` along character `c`. -/
def sphereCharProj {p α k s d : ℕ} [NeZero p]
    (c : ElemAb p α) (b : Fin k) (κ : Fin (d + 1)) (y : TargetSphere p α k s d) : ℂ :=
  ∑ u : ElemAb p α, (y.val.val (Sum.inl (u, b), κ) : ℂ) * ZMod.stdAddChar (linChar c u)

lemma continuous_sphereCharProj {p α k s d : ℕ} [NeZero p]
    (c : ElemAb p α) (b : Fin k) (κ : Fin (d + 1)) :
    Continuous (sphereCharProj (p := p) (α := α) (k := k) (s := s) (d := d) c b κ) := by
  unfold sphereCharProj
  refine continuous_finsetSum _ fun u _ => ?_
  have hc : Continuous (fun y : TargetSphere p α k s d => y.val.val (Sum.inl (u, b), κ)) :=
    (EuclideanSpace.proj _).continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
  exact (Complex.continuous_ofReal.comp hc).mul continuous_const

lemma sphereCharProj_vadd {p α k s d : ℕ} [NeZero p]
    (c : ElemAb p α) (b : Fin k) (κ : Fin (d + 1))
    (g : ElemAb p α) (y : TargetSphere p α k s d) :
    sphereCharProj c b κ (g +ᵥ y) =
      ZMod.stdAddChar (linChar c g) * sphereCharProj c b κ y := by
  unfold sphereCharProj
  simp only [targetSphere_vadd_coord, sphereLabelShift]
  rw [← Equiv.sum_comp (Equiv.addLeft g) (fun u =>
      (y.val.val (Sum.inl (-g + u, b), κ) : ℂ) * ZMod.stdAddChar (linChar c u))]
  simp only [Equiv.coe_addLeft, neg_add_cancel_left, linChar_add, AddChar.map_add_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => by ring

lemma sphereCharProj_neg {p α k s d : ℕ} [NeZero p]
    (c : ElemAb p α) (b : Fin k) (κ : Fin (d + 1)) (y : TargetSphere p α k s d) :
    sphereCharProj (-c) b κ y = star (sphereCharProj c b κ y) := by
  unfold sphereCharProj
  rw [star_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [star_mul, Complex.star_def, Complex.conj_ofReal, linChar_neg_left]
  have hu : ZMod.stdAddChar (linChar c u) * starRingEnd ℂ (ZMod.stdAddChar (linChar c u)) = 1 := by
    have hn : ‖ZMod.stdAddChar (linChar c u)‖ = 1 := by rw [ZMod.stdAddChar_apply, Circle.norm_coe]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
  have hneg : ZMod.stdAddChar (linChar c u) * ZMod.stdAddChar (-linChar c u) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hne0 : ZMod.stdAddChar (linChar c u) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hneg; exact zero_ne_one hneg
  have hst : ZMod.stdAddChar (-linChar c u) = starRingEnd ℂ (ZMod.stdAddChar (linChar c u)) :=
    mul_left_cancel₀ hne0 (hneg.trans hu.symm)
  rw [hst, mul_comm]

lemma sphereCharProj_fixed_eq_zero {p α k s d : ℕ} [NeZero p]
    {c : ElemAb p α} (hc : c ≠ 0) (b : Fin k) (κ : Fin (d + 1))
    {y : TargetSphere p α k s d} (hy : y.val ∈ FixedSubspace p α k s d) :
    sphereCharProj c b κ y = 0 := by
  unfold sphereCharProj
  have hconst : ∀ u : ElemAb p α, y.val.val (Sum.inl (u, b), κ) = y.val.val (Sum.inl (0, b), κ) := by
    intro u
    have h := hy u (Sum.inl (0, b)) κ
    simpa [sphereLabelShift] using h
  simp_rw [hconst]
  rw [← Finset.mul_sum]
  have hsum : (∑ u : ElemAb p α, ZMod.stdAddChar (linChar c u)) = 0 := by
    simpa [elemChar, hc] using sum_elemChar c
  rw [hsum, mul_zero]

/-- If `y` is not in `FixedSubspace`, some moving factor `(b, kappa, chi)` has nonzero Fourier projection. -/
lemma exists_movingFactor_proj_ne_zero {p α k s d : ℕ} [Fact p.Prime]
    {y : TargetSphere p α k s d} (hnot : y.val ∉ FixedSubspace p α k s d) :
    ∃ x : MovingFactorIdx p α k d,
      sphereCharProj (halfCharVec x.2.2) x.1 x.2.1 y ≠ 0 := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hex : ∃ (b : Fin k) (κ : Fin (d + 1)) (u1 u2 : ElemAb p α),
      y.val.val (Sum.inl (u1, b), κ) ≠ y.val.val (Sum.inl (u2, b), κ) := by
    by_contra hall
    push_neg at hall
    apply hnot
    intro g c κ
    cases c with
    | inl p' => exact hall p'.2 κ (g + p'.1) p'.1
    | inr ℓ => rfl
  obtain ⟨b, κ, u1, u2, hne⟩ := hex
  let g : ElemAb p α → ℝ := fun u => y.val.val (Sum.inl (u, b), κ)
  have hexC : ∃ c : ElemAb p α, c ≠ 0 ∧ sphereCharProj c b κ y ≠ 0 := by
    by_contra h0
    push_neg at h0
    have hinv : ∀ u : ElemAb p α,
        (∑ c : ElemAb p α, sphereCharProj c b κ y * ZMod.stdAddChar (linChar c (-u))) =
          ((p ^ α : ℕ) : ℂ) * (g u : ℂ) := by
      intro u
      unfold sphereCharProj
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hre : ∀ v : ElemAb p α,
          (∑ c : ElemAb p α, (g v : ℂ) * ZMod.stdAddChar (linChar c v) *
              ZMod.stdAddChar (linChar c (-u))) =
            (g v : ℂ) * ∑ c : ElemAb p α, elemChar p α (v - u) c := by
        intro v
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [mul_assoc, ← AddChar.map_add_eq_mul]
        change (g v : ℂ) * ZMod.stdAddChar (linChar c v + linChar c (-u)) =
          (g v : ℂ) * ZMod.stdAddChar (linChar (v - u) c)
        congr 2
        simp only [linChar, sub_eq_add_neg, Pi.add_apply, Pi.neg_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      change (∑ v : ElemAb p α, ∑ c : ElemAb p α,
          (g v : ℂ) * ZMod.stdAddChar (linChar c v) * ZMod.stdAddChar (linChar c (-u))) = _
      simp_rw [hre, sum_elemChar]
      have hsub : ∀ v : ElemAb p α, v - u = 0 ↔ v = u := fun v => sub_eq_zero
      simp only [hsub, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    have hEq1 : (∑ c : ElemAb p α, sphereCharProj c b κ y * ZMod.stdAddChar (linChar c (-u1))) =
        sphereCharProj 0 b κ y := by
      rw [Finset.sum_eq_single (0 : ElemAb p α)]
      · rw [show linChar (0 : ElemAb p α) (-u1) = 0 by simp [linChar], AddChar.map_zero_eq_one, mul_one]
      · intro c _ hc0; rw [h0 c hc0, zero_mul]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    have hEq2 : (∑ c : ElemAb p α, sphereCharProj c b κ y * ZMod.stdAddChar (linChar c (-u2))) =
        sphereCharProj 0 b κ y := by
      rw [Finset.sum_eq_single (0 : ElemAb p α)]
      · rw [show linChar (0 : ElemAb p α) (-u2) = 0 by simp [linChar], AddChar.map_zero_eq_one, mul_one]
      · intro c _ hc0; rw [h0 c hc0, zero_mul]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    have hmul : ((p ^ α : ℕ) : ℂ) * (g u1 : ℂ) = ((p ^ α : ℕ) : ℂ) * (g u2 : ℂ) := by
      rw [← hinv u1, ← hinv u2, hEq1, hEq2]
    have hcard : ((p ^ α : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos (Fact.out : p.Prime).pos α).ne'
    have hg : (g u1 : ℂ) = (g u2 : ℂ) := mul_left_cancel₀ hcard hmul
    exact hne (Complex.ofReal_injective hg)
  obtain ⟨c, hc0, hproj⟩ := hexC
  obtain ⟨χ, hχ | hχ⟩ := exists_halfChar_eq_or_neg hc0
  · exact ⟨(b, κ, χ), hχ ▸ hproj⟩
  · refine ⟨(b, κ, χ), ?_⟩
    intro h0
    apply hproj
    rw [hχ, sphereCharProj_neg, h0, star_zero]

/-! Binary (`p = 2`) sign open cover and `0`-cochain local primitive. -/

private lemma stdAddChar_two_val (x : ZMod 2) :
    ZMod.stdAddChar x = if x = 0 then (1 : ℂ) else -1 := by
  have hone : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
    have hsq : ZMod.stdAddChar (1 : ZMod 2) * ZMod.stdAddChar (1 : ZMod 2) = 1 := by
      rw [← AddChar.map_add_eq_mul]
      change ZMod.stdAddChar (0 : ZMod 2) = 1
      exact AddChar.map_zero_eq_one _
    rcases mul_self_eq_one_iff.mp hsq with h | h
    · exfalso
      have h0 : (1 : ZMod 2) = 0 :=
        ZMod.injective_stdAddChar (h.trans (AddChar.map_zero_eq_one _).symm)
      norm_num at h0
    · exact h
  fin_cases x
  · change ZMod.stdAddChar (0 : ZMod 2) = if (0 : ZMod 2) = 0 then 1 else -1
    simp [AddChar.map_zero_eq_one]
  · change ZMod.stdAddChar (1 : ZMod 2) = if (1 : ZMod 2) = 0 then 1 else -1
    rw [hone, if_neg one_ne_zero]

lemma sphereCharProj_two_im {α k s d : ℕ}
    (c : ElemAb 2 α) (b : Fin k) (κ : Fin (d + 1)) (y : TargetSphere 2 α k s d) :
    (sphereCharProj c b κ y).im = 0 := by
  unfold sphereCharProj
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [stdAddChar_two_val]
  split_ifs <;> simp

lemma sphereCharProj_two_re_vadd {α k s d : ℕ}
    (c : ElemAb 2 α) (b : Fin k) (κ : Fin (d + 1))
    (g : ElemAb 2 α) (y : TargetSphere 2 α k s d) :
    (sphereCharProj c b κ (g +ᵥ y)).re =
      if linChar c g = 0 then (sphereCharProj c b κ y).re else -(sphereCharProj c b κ y).re := by
  rw [sphereCharProj_vadd, stdAddChar_two_val]
  split_ifs <;> simp

/-- Standard vertex `i` of `StdSimplex k`. -/
def stdVertex {k : ℕ} (i : Fin (k + 1)) : StdSimplex k :=
  ⟨Pi.single i 1, by
    refine ⟨fun j => ?_, ?_⟩
    · by_cases hj : j = i <;> simp [Pi.single_apply, hj]
    · simp [Pi.single_apply]⟩

/-- Local `0`-cochain primitive for `p = 2` on `U_2 = { y | sphereCharProj c b k y != 0 }`. -/
def betaTwo {α k s d : ℕ} (c : ElemAb 2 α) (b : Fin k) (κ : Fin (d + 1)) :
    DCochain 2 (ElemAb 2 α) (TargetSphere 2 α k s d) 0 :=
  fun σ =>
    let y := σ.2 (stdVertex 0)
    if sphereCharProj c b κ y = 0 then 0
    else (if 0 < (sphereCharProj c b κ y).re then (0 : ZMod 2) else 1) - linChar c (σ.1 0)

lemma betaTwo_inv {α k s d : ℕ} (c : ElemAb 2 α) (b : Fin k) (κ : Fin (d + 1)) :
    DCochainInv (betaTwo (α := α) (k := k) (s := s) (d := d) c b κ) := by
  intro g σ
  dsimp only [betaTwo, dSimplexShift, singSimplexShift, barTupleShift, ContinuousMap.coe_mk]
  have hne : sphereCharProj c b κ (g +ᵥ σ.2 (stdVertex 0)) = 0 ↔
      sphereCharProj c b κ (σ.2 (stdVertex 0)) = 0 := by
    rw [sphereCharProj_vadd, mul_eq_zero]
    have h0 : ZMod.stdAddChar (linChar c g) ≠ 0 := by
      rw [stdAddChar_two_val]; split_ifs <;> norm_num
    simp [h0]
  by_cases hz : sphereCharProj c b κ (σ.2 (stdVertex 0)) = 0
  · rw [if_pos (hne.mpr hz), if_pos hz]
  · rw [if_neg (mt hne.mp hz), if_neg hz]
    have hrev := sphereCharProj_two_re_vadd c b κ g (σ.2 (stdVertex 0))
    simp only [hrev, linChar_add]
    have hre0 : (sphereCharProj c b κ (σ.2 (stdVertex 0))).re ≠ 0 := by
      intro hre
      apply hz
      exact Complex.ext hre (sphereCharProj_two_im c b κ _)
    by_cases hcg : linChar c g = 0
    · simp [hcg]
    · have hcg1 : linChar c g = 1 := by
        generalize hx : linChar c g = x at hcg ⊢
        fin_cases x
        · exact (hcg rfl).elim
        · rfl
      rw [if_neg hcg, hcg1]
      by_cases hpos : 0 < (sphereCharProj c b κ (σ.2 (stdVertex 0))).re
      · have hneg : ¬ (0 < -(sphereCharProj c b κ (σ.2 (stdVertex 0))).re) := by linarith
        rw [if_pos hpos, if_neg hneg]
        have h1 : (1 : ZMod 2) - (1 + linChar c (σ.1 0)) = 0 - linChar c (σ.1 0) := by ring
        exact h1
      · have hneg : 0 < -(sphereCharProj c b κ (σ.2 (stdVertex 0))).re := by
          have hlt : (sphereCharProj c b κ (σ.2 (stdVertex 0))).re < 0 :=
            lt_of_le_of_ne (not_lt.mp hpos) hre0
          linarith
        rw [if_neg hpos, if_pos hneg]
        have h1 : (0 : ZMod 2) - (1 + linChar c (σ.1 0)) = 1 - linChar c (σ.1 0) := by
          have : (2 : ZMod 2) = 0 := by decide
          linear_combination -this
        exact h1

lemma betaTwo_cobdry_on_sign {α k s d : ℕ} (c : ElemAb 2 α) (b : Fin k) (κ : Fin (d + 1))
    (sgn : Bool) (σ : DSimplex (ElemAb 2 α) (TargetSphere 2 α k s d) 1)
    (hS : ∀ w : StdSimplex 1,
      if sgn then 0 < (sphereCharProj c b κ (σ.2 w)).re
      else (sphereCharProj c b κ (σ.2 w)).re < 0) :
    dCobdry (betaTwo c b κ) σ =
      linChar c (σ.1 1 - σ.1 0) := by
  have hv0 : dFace (0 : Fin 2) σ = (fun _ => σ.1 1, singFace 0 σ.2) := by
    apply Prod.ext
    · funext i; fin_cases i; rfl
    · rfl
  have hv1 : dFace (1 : Fin 2) σ = (fun _ => σ.1 0, singFace 1 σ.2) := by
    apply Prod.ext
    · funext i; fin_cases i; rfl
    · rfl
  have hw0 : (singFace 0 σ.2) (stdVertex 0) = σ.2 (stdVertex 1) := by
    refine congrArg σ.2 (Subtype.ext (funext fun i => ?_))
    change Fin.insertNth (α := fun _ => ℝ) 0 0 (Pi.single (M := fun _ : Fin 1 => ℝ) 0 1) i =
      Pi.single (M := fun _ : Fin 2 => ℝ) 1 1 i
    fin_cases i
    · change Fin.insertNth (α := fun _ => ℝ) 0 0 (Pi.single (M := fun _ : Fin 1 => ℝ) 0 1) 0 =
        Pi.single (M := fun _ : Fin 2 => ℝ) 1 1 0
      rw [Fin.insertNth_apply_same]; simp
    · change Fin.insertNth (α := fun _ => ℝ) 0 0 (Pi.single (M := fun _ : Fin 1 => ℝ) 0 1)
          ((0 : Fin 2).succAbove 0) = _
      rw [Fin.insertNth_apply_succAbove]; simp
  have hw1 : (singFace 1 σ.2) (stdVertex 0) = σ.2 (stdVertex 0) := by
    refine congrArg σ.2 (Subtype.ext (funext fun i => ?_))
    change Fin.insertNth (α := fun _ => ℝ) 1 0 (Pi.single (M := fun _ : Fin 1 => ℝ) 0 1) i =
      Pi.single (M := fun _ : Fin 2 => ℝ) 0 1 i
    fin_cases i
    · change Fin.insertNth (α := fun _ => ℝ) 1 0 (Pi.single (M := fun _ : Fin 1 => ℝ) 0 1)
          ((1 : Fin 2).succAbove 0) = _
      rw [Fin.insertNth_apply_succAbove]; simp
    · change Fin.insertNth (α := fun _ => ℝ) 1 0 (Pi.single (M := fun _ : Fin 1 => ℝ) 0 1) 1 =
        Pi.single (M := fun _ : Fin 2 => ℝ) 0 1 1
      rw [Fin.insertNth_apply_same]; simp
  change (∑ i : Fin 2, ((-1 : ZMod 2) ^ i.val) * betaTwo c b κ (dFace i σ)) = _
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, hv0, hv1, betaTwo, hw0, hw1]
  have h0 := hS (stdVertex 0)
  have h1 := hS (stdVertex 1)
  cases sgn
  · simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1
    have hne0 : sphereCharProj c b κ (σ.2 (stdVertex 0)) ≠ 0 := fun h => by
      rw [h, Complex.zero_re] at h0; exact lt_irrefl 0 h0
    have hne1 : sphereCharProj c b κ (σ.2 (stdVertex 1)) ≠ 0 := fun h => by
      rw [h, Complex.zero_re] at h1; exact lt_irrefl 0 h1
    rw [if_neg hne1, if_neg hne0, if_neg (not_lt.mpr h1.le), if_neg (not_lt.mpr h0.le)]
    rw [linChar_sub]
    have htwo : (2 : ZMod 2) = 0 := by decide
    linear_combination (linChar c (σ.1 0) - linChar c (σ.1 1)) * htwo
  · simp only [↓reduceIte] at h0 h1
    have hne0 : sphereCharProj c b κ (σ.2 (stdVertex 0)) ≠ 0 := fun h => by
      rw [h, Complex.zero_re] at h0; exact lt_irrefl 0 h0
    have hne1 : sphereCharProj c b κ (σ.2 (stdVertex 1)) ≠ 0 := fun h => by
      rw [h, Complex.zero_re] at h1; exact lt_irrefl 0 h1
    rw [if_neg hne1, if_neg hne0, if_pos h1, if_pos h0]
    rw [linChar_sub]
    have htwo : (2 : ZMod 2) = 0 := by decide
    linear_combination (linChar c (σ.1 0) - linChar c (σ.1 1)) * htwo

/-! ### Section 3: Odd-`p` `2p`-arc sector cover (`A_k`, `B_k`) and local `1`-cochain primitive `betaOdd` -/

/-- Real dot product of `z` with root of unity `ZMod.stdAddChar j`. -/
private def rootDot (p : ℕ) [NeZero p] (z : ℂ) (j : ZMod p) : ℝ :=
  (z * star (ZMod.stdAddChar j)).re

private lemma rootDot_mul_stdAddChar (p : ℕ) [NeZero p] (z : ℂ) (a j : ZMod p) :
    rootDot p (ZMod.stdAddChar a * z) (j + a) = rootDot p z j := by
  unfold rootDot
  have hu : ZMod.stdAddChar a * star (ZMod.stdAddChar a) = 1 := by
    have hn : ‖ZMod.stdAddChar a‖ = 1 := by rw [ZMod.stdAddChar_apply, Circle.norm_coe]
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
    simp
  have hstar : ZMod.stdAddChar a * star (ZMod.stdAddChar (j + a)) = star (ZMod.stdAddChar j) := by
    rw [AddChar.map_add_eq_mul, star_mul, ← mul_assoc, hu, one_mul]
  refine congrArg Complex.re ?_
  calc
    ZMod.stdAddChar a * z * star (ZMod.stdAddChar (j + a))
      = z * (ZMod.stdAddChar a * star (ZMod.stdAddChar (j + a))) := by
        rw [mul_comm (ZMod.stdAddChar a) z, mul_assoc]
    _ = z * star (ZMod.stdAddChar j) := by rw [hstar]

/-- Half-open sector predicate: `k` maximizes `rootDot p z` and strictly beats `k - 1`. -/
def InHalfOpenSector (p : ℕ) [NeZero p] (z : ℂ) (k : ZMod p) : Prop :=
  (∀ j : ZMod p, rootDot p z j ≤ rootDot p z k) ∧ rootDot p z (k - 1) < rootDot p z k

lemma inHalfOpenSector_mul_stdAddChar (p : ℕ) [NeZero p] (z : ℂ) (a k : ZMod p) :
    InHalfOpenSector p (ZMod.stdAddChar a * z) (k + a) ↔ InHalfOpenSector p z k := by
  constructor
  · rintro ⟨hmax, hlt⟩
    refine ⟨fun j => ?_, ?_⟩
    · have h := hmax (j + a)
      rwa [rootDot_mul_stdAddChar, rootDot_mul_stdAddChar] at h
    · have h : k + a - 1 = (k - 1) + a := by ring
      rw [h, rootDot_mul_stdAddChar, rootDot_mul_stdAddChar] at hlt
      exact hlt
  · rintro ⟨hmax, hlt⟩
    refine ⟨fun j => ?_, ?_⟩
    · have h := hmax (j - a)
      have hj : j = (j - a) + a := by ring
      rw [hj, rootDot_mul_stdAddChar, rootDot_mul_stdAddChar]
      exact h
    · have h : k + a - 1 = (k - 1) + a := by ring
      rw [h, rootDot_mul_stdAddChar, rootDot_mul_stdAddChar]
      exact hlt

/-- Open arc `A_k`: `k` is the strict global maximizer of `rootDot`. -/
def sectorOpenA (p : ℕ) [NeZero p] (k : ZMod p) : Set ℂ :=
  { z : ℂ | ∀ j : ZMod p, j ≠ k → rootDot p z j < rootDot p z k }

/-- Open arc `B_k`: `k` and `k + 1` both strictly beat every other `j`. -/
def sectorOpenB (p : ℕ) [NeZero p] (k : ZMod p) : Set ℂ :=
  { z : ℂ | ∀ j : ZMod p, j ≠ k → j ≠ k + 1 →
      rootDot p z j < rootDot p z k ∧ rootDot p z j < rootDot p z (k + 1) }

private lemma continuous_rootDot (p : ℕ) [NeZero p] (j : ZMod p) :
    Continuous (fun z : ℂ => rootDot p z j) :=
  Complex.continuous_re.comp (continuous_id.mul continuous_const)

lemma isOpen_sectorOpenA (p : ℕ) [NeZero p] (k : ZMod p) : IsOpen (sectorOpenA p k) := by
  have heq : sectorOpenA p k = ⋂ j : { j : ZMod p // j ≠ k },
      { z : ℂ | rootDot p z j.val < rootDot p z k } := by
    ext z; simp [sectorOpenA]
  rw [heq]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt (continuous_rootDot p j.val) (continuous_rootDot p k)

lemma isOpen_sectorOpenB (p : ℕ) [NeZero p] (k : ZMod p) : IsOpen (sectorOpenB p k) := by
  have heq : sectorOpenB p k = ⋂ j : { j : ZMod p // j ≠ k ∧ j ≠ k + 1 },
      ({ z : ℂ | rootDot p z j.val < rootDot p z k } ∩
       { z : ℂ | rootDot p z j.val < rootDot p z (k + 1) }) := by
    ext z; simp [sectorOpenB]
  rw [heq]
  exact isOpen_iInter_of_finite fun j =>
    (isOpen_lt (continuous_rootDot p j.val) (continuous_rootDot p k)).inter
      (isOpen_lt (continuous_rootDot p j.val) (continuous_rootDot p (k + 1)))

lemma sectorOpenA_ne_zero {p : ℕ} [Fact p.Prime] {k : ZMod p} {z : ℂ}
    (hz : z ∈ sectorOpenA p k) : z ≠ 0 := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  intro h0
  have h1 : (k + 1 : ZMod p) ≠ k := by
    intro h
    have h10 : (1 : ZMod p) = 0 := by linear_combination h
    exact one_ne_zero h10
  have hlt := hz (k + 1) h1
  simp [h0, rootDot] at hlt

lemma sectorOpenB_ne_zero {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {k : ZMod p} {z : ℂ}
    (hz : z ∈ sectorOpenB p k) : z ≠ 0 := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  intro h0
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have h1 : (k + 2 : ZMod p) ≠ k := fun h => h2ne0 (by linear_combination h)
  have h2 : (k + 2 : ZMod p) ≠ k + 1 := fun h =>
    one_ne_zero (show (1 : ZMod p) = 0 by linear_combination h)
  have hlt := (hz (k + 2) h1 h2).1
  simp [h0, rootDot] at hlt

private lemma rootDot_exp_eq_cos (p : ℕ) [NeZero p] (r α : ℝ) (j : ZMod p) :
    rootDot p ((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) j =
      r * Real.cos (α - 2 * Real.pi * (j.val : ℝ) / p) := by
  unfold rootDot
  have hst : ZMod.stdAddChar j = Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) / p) := by
    have h := ZMod.stdAddChar_coe (N := p) (j.val : ℤ)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at h
    simpa only [Int.cast_natCast] using h
  rw [hst, Complex.star_def, ← Complex.exp_conj]
  have hconj : starRingEnd ℂ (2 * Real.pi * Complex.I * (j.val : ℂ) / (p : ℂ)) =
      ((-(2 * Real.pi * (j.val : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I := by
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
    push_cast; ring
  rw [hconj, mul_assoc, ← Complex.exp_add]
  set θ : ℝ := α - 2 * Real.pi * (j.val : ℝ) / (p : ℝ)
  have hexp : (α : ℂ) * Complex.I + ((-(2 * Real.pi * (j.val : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I =
      (θ : ℂ) * Complex.I := by
    dsimp only [θ]; push_cast; ring
  rw [hexp, Complex.exp_mul_I]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.cos_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
    Complex.mul_im, Complex.add_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  ring

private lemma cos_lt_cos_of_bounds {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ Real.pi) :
    Real.cos y < Real.cos x :=
  Real.strictAntiOn_cos ⟨hx, hxy.le.trans hy⟩ ⟨hx.trans hxy.le, hy⟩ hxy

private lemma cos_arc_wrap {p : ℕ} [Fact p.Prime] {α : ℝ} {j : ZMod p}
    (hmid : Real.pi < 2 * Real.pi * (j.val : ℝ) / p - α) :
    letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    Real.cos (α - 2 * Real.pi * (j.val : ℝ) / p) =
      Real.cos (α + 2 * Real.pi * ((p - j.val : ℕ) : ℝ) / p) ∧
    α + 2 * Real.pi * ((p - j.val : ℕ) : ℝ) / p ≤ Real.pi := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hjlt : j.val < p := ZMod.val_lt j
  have hcast : ((p - j.val : ℕ) : ℝ) = (p : ℝ) - (j.val : ℝ) := by
    exact_mod_cast Nat.cast_sub hjlt.le
  have heq : α + 2 * Real.pi * ((p - j.val : ℕ) : ℝ) / p =
      (α - 2 * Real.pi * (j.val : ℝ) / p) + 2 * Real.pi := by
    rw [hcast]; field_simp [hp_pos.ne']; ring
  exact ⟨by rw [heq, Real.cos_add_two_pi], by linarith⟩

private lemma cos_zero_strict_max {p : ℕ} [Fact p.Prime] {j : ZMod p} (hj0 : j ≠ 0) :
    letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    Real.cos (0 - 2 * Real.pi * (j.val : ℝ) / p) < Real.cos 0 := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpi : 0 < Real.pi := Real.pi_pos
  have hjlt : j.val < p := ZMod.val_lt j
  have hjpos : 1 ≤ j.val := by
    have h0' : j.val ≠ 0 := fun h => hj0 (by rw [← ZMod.natCast_zmod_val j, h]; simp)
    omega
  by_cases hmid : 2 * Real.pi * (j.val : ℝ) / p ≤ Real.pi
  · have hcosj : Real.cos (0 - 2 * Real.pi * (j.val : ℝ) / p) =
        Real.cos (2 * Real.pi * (j.val : ℝ) / p) := by
      rw [← Real.cos_neg]; ring_nf
    rw [hcosj]
    have hpos : 0 < 2 * Real.pi * (j.val : ℝ) / p := by
      have : (1 : ℝ) ≤ j.val := by exact_mod_cast hjpos
      positivity
    exact cos_lt_cos_of_bounds le_rfl hpos hmid
  · push_neg at hmid
    have hmid' : Real.pi < 2 * Real.pi * (j.val : ℝ) / p - 0 := by linarith
    obtain ⟨hwrap, hle⟩ := cos_arc_wrap hmid'
    rw [hwrap, zero_add]
    have hpos : 0 < 2 * Real.pi * ((p - j.val : ℕ) : ℝ) / p := by
      have : (1 : ℝ) ≤ ((p - j.val : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ p - j.val by omega)
      positivity
    exact cos_lt_cos_of_bounds le_rfl hpos (by linarith)

private lemma cos_open_arc_beats_other {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {α : ℝ} (h0 : 0 < α) (h1 : α < 2 * Real.pi / p) {j : ZMod p} (hj0 : j ≠ 0) (hj1 : j ≠ 1) :
    letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    Real.cos (α - 2 * Real.pi * (j.val : ℝ) / p) < Real.cos α ∧
    Real.cos (α - 2 * Real.pi * (j.val : ℝ) / p) < Real.cos (α - 2 * Real.pi / p) := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpi : 0 < Real.pi := Real.pi_pos
  have hjlt : j.val < p := ZMod.val_lt j
  have hj2 : 2 ≤ j.val := by
    have h0' : j.val ≠ 0 := fun h => hj0 (by rw [← ZMod.natCast_zmod_val j, h]; simp)
    have h1' : j.val ≠ 1 := fun h => hj1 (by rw [← ZMod.natCast_zmod_val j, h]; simp)
    omega
  have h2pi_le : 2 * Real.pi * (2 : ℝ) / p ≤ 2 * Real.pi * (j.val : ℝ) / p := by
    gcongr; exact_mod_cast hj2
  have h1α_pos : 0 < 2 * Real.pi / p - α := by linarith
  have hcos1 : Real.cos (α - 2 * Real.pi / p) = Real.cos (2 * Real.pi / p - α) := by
    rw [← Real.cos_neg]; ring_nf
  rw [hcos1]
  by_cases hmid : 2 * Real.pi * (j.val : ℝ) / p - α ≤ Real.pi
  · have hcosj : Real.cos (α - 2 * Real.pi * (j.val : ℝ) / p) =
        Real.cos (2 * Real.pi * (j.val : ℝ) / p - α) := by
      rw [← Real.cos_neg]; ring_nf
    rw [hcosj]
    have hgt0 : α < 2 * Real.pi * (j.val : ℝ) / p - α := by
      have heq : 2 * Real.pi * (2 : ℝ) / p = 2 * (2 * Real.pi / p) := by ring
      linarith
    have hgt1 : 2 * Real.pi / p - α < 2 * Real.pi * (j.val : ℝ) / p - α := by
      have heq : 2 * Real.pi * (2 : ℝ) / p = 2 * (2 * Real.pi / p) := by ring
      have : 0 < 2 * Real.pi / p := by positivity
      linarith
    exact ⟨cos_lt_cos_of_bounds h0.le hgt0 hmid, cos_lt_cos_of_bounds h1α_pos.le hgt1 hmid⟩
  · push_neg at hmid
    obtain ⟨hwrap, hle⟩ := cos_arc_wrap hmid
    rw [hwrap]
    have hpj1 : (1 : ℝ) ≤ ((p - j.val : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ p - j.val by omega)
    have hge_step : 2 * Real.pi / p ≤ 2 * Real.pi * ((p - j.val : ℕ) : ℝ) / p := by
      have : 2 * Real.pi * 1 / p ≤ 2 * Real.pi * ((p - j.val : ℕ) : ℝ) / p := by gcongr
      simpa using this
    have hstep_pos : 0 < 2 * Real.pi / p := by positivity
    exact ⟨cos_lt_cos_of_bounds h0.le (by linarith) hle,
      cos_lt_cos_of_bounds h1α_pos.le (by linarith) hle⟩

/-- Core trigonometric inequality on the fundamental arc `[0, 2*pi/p)`. -/
private lemma fundamental_arc_sector {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {r α : ℝ} (hr : 0 < r) (h0 : 0 ≤ α) (h1 : α < 2 * Real.pi / p) :
    letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    let z : ℂ := (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)
    (∃! k : ZMod p, InHalfOpenSector p z k) ∧
    (z ∈ sectorOpenA p 0 ∨ z ∈ sectorOpenB p 0) := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have h1val : (1 : ZMod p).val = 1 := ZMod.val_one p
  have h0val : (0 : ZMod p).val = 0 := ZMod.val_zero
  have hneg1_ne_zero : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hneg1_ne_one : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod p) = 0 := by linear_combination -h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  by_cases hα0 : α = 0
  · subst hα0
    have hA0 : ((r : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) ∈ sectorOpenA p 0 := by
      intro j hj0
      rw [rootDot_exp_eq_cos p r 0 j, rootDot_exp_eq_cos p r 0 0, h0val]
      simp only [Nat.cast_zero, mul_zero, zero_div, sub_zero]
      exact mul_lt_mul_of_pos_left (cos_zero_strict_max hj0) hr
    refine ⟨⟨0, ⟨fun j => ?_, ?_⟩, fun k hk => ?_⟩, Or.inl hA0⟩
    · by_cases hj : j = 0
      · subst hj; exact le_rfl
      · exact (hA0 j hj).le
    · simpa using hA0 (-1) hneg1_ne_zero
    · by_contra hk0
      exact not_lt.mpr (hk.1 0) (hA0 k hk0)
  · have hα_pos : 0 < α := lt_of_le_of_ne h0 (Ne.symm hα0)
    have hB0 : ((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) ∈ sectorOpenB p 0 := by
      intro j hj0 hj1
      have hj1' : j ≠ 1 := by simpa using hj1
      rw [rootDot_exp_eq_cos, rootDot_exp_eq_cos, rootDot_exp_eq_cos, h0val, zero_add, h1val]
      simp only [Nat.cast_zero, mul_zero, zero_div, sub_zero, Nat.cast_one, mul_one]
      obtain ⟨h_lt0, h_lt1⟩ := cos_open_arc_beats_other hp hα_pos h1 hj0 hj1'
      exact ⟨mul_lt_mul_of_pos_left h_lt0 hr, mul_lt_mul_of_pos_left h_lt1 hr⟩
    refine ⟨?_, Or.inr hB0⟩
    let z : ℂ := (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)
    by_cases hle : rootDot p z 1 ≤ rootDot p z 0
    · refine ⟨0, ⟨fun j => ?_, ?_⟩, fun k hk => ?_⟩
      · by_cases hj0 : j = 0
        · subst hj0; exact le_rfl
        · by_cases hj1 : j = 1
          · subst hj1; exact hle
          · exact (hB0 j hj0 (by simpa using hj1)).1.le
      · have hlt := (hB0 (-1) hneg1_ne_zero (by simpa using hneg1_ne_one)).1
        simpa using hlt
      · by_cases hk0 : k = 0
        · exact hk0
        · by_cases hk1 : k = 1
          · subst hk1
            have hlt := hk.2
            simp only [sub_self] at hlt
            linarith
          · exfalso
            exact not_lt.mpr (hk.1 0) (hB0 k hk0 (by simpa using hk1)).1
    · push_neg at hle
      refine ⟨1, ⟨fun j => ?_, ?_⟩, fun k hk => ?_⟩
      · by_cases hj0 : j = 0
        · subst hj0; exact hle.le
        · by_cases hj1 : j = 1
          · subst hj1; exact le_rfl
          · have hlt := (hB0 j hj0 (by simpa using hj1)).2
            rw [zero_add] at hlt
            exact hlt.le
      · simpa using hle
      · by_cases hk1 : k = 1
        · exact hk1
        · by_cases hk0 : k = 0
          · subst hk0
            have hge := hk.1 1
            linarith
          · exfalso
            have hlt := (hB0 k hk0 (by simpa using hk1)).2
            rw [zero_add] at hlt
            exact not_lt.mpr (hk.1 1) hlt

lemma existsUnique_inHalfOpenSector {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {z : ℂ} (hz : z ≠ 0) :
    letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    (∃! k : ZMod p, InHalfOpenSector p z k) ∧
    ((∃ k : ZMod p, z ∈ sectorOpenA p k) ∨ (∃ k : ZMod p, z ∈ sectorOpenB p k)) := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpi : 0 < Real.pi := Real.pi_pos
  let t : ℝ := z.arg * p / (2 * Real.pi)
  let m : ℤ := ⌊t⌋
  let α : ℝ := z.arg - 2 * Real.pi * (m : ℝ) / p
  have hα0 : 0 ≤ α := by
    have hm : (m : ℝ) ≤ t := Int.floor_le t
    have hmul : 2 * Real.pi * (m : ℝ) ≤ z.arg * p := by
      have := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      have hcancel : 2 * Real.pi * t = z.arg * p := by
        unfold t; field_simp [hpi.ne']
      linarith
    have hdiv : 2 * Real.pi * (m : ℝ) / p ≤ z.arg := by
      rw [div_le_iff₀ hp_pos]; exact hmul
    unfold α; linarith
  have hα1 : α < 2 * Real.pi / p := by
    have hm : t < (m : ℝ) + 1 := Int.lt_floor_add_one t
    have hmul : z.arg * p < 2 * Real.pi * ((m : ℝ) + 1) := by
      have := mul_lt_mul_of_pos_left hm (by positivity : (0 : ℝ) < 2 * Real.pi)
      have hcancel : 2 * Real.pi * t = z.arg * p := by
        unfold t; field_simp [hpi.ne']
      linarith
    have hdiv : z.arg < 2 * Real.pi * ((m : ℝ) + 1) / p := by
      rw [lt_div_iff₀ hp_pos]; exact hmul
    unfold α
    have heq : 2 * Real.pi * ((m : ℝ) + 1) / p = 2 * Real.pi * (m : ℝ) / p + 2 * Real.pi / p := by
      ring
    linarith
  let z' : ℂ := (‖z‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I)
  have hz_eq : z = ZMod.stdAddChar (m : ZMod p) * z' := by
    have hstd : ZMod.stdAddChar (m : ZMod p) =
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / p) := ZMod.stdAddChar_coe m
    rw [hstd]
    have hpol := Complex.norm_mul_exp_arg_mul_I z
    rw [← hpol]
    dsimp only [z']
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    dsimp only [α]
    push_cast
    ring
  obtain ⟨⟨k0, hk0, huniq⟩, hcov⟩ := fundamental_arc_sector hp (norm_pos_iff.mpr hz) hα0 hα1
  constructor
  · refine ⟨k0 + (m : ZMod p), ?_, ?_⟩
    · rw [hz_eq]
      exact (inHalfOpenSector_mul_stdAddChar p z' (m : ZMod p) k0).mpr hk0
    · intro k hk
      rw [hz_eq] at hk
      have hk' : InHalfOpenSector p z' (k - (m : ZMod p)) := by
        have h : k = (k - (m : ZMod p)) + (m : ZMod p) := by ring
        rw [h] at hk
        exact (inHalfOpenSector_mul_stdAddChar p z' (m : ZMod p) (k - (m : ZMod p))).mp hk
      have heq := huniq (k - (m : ZMod p)) hk'
      linear_combination heq
  · rcases hcov with hA | hB
    · left
      refine ⟨(m : ZMod p), ?_⟩
      intro j hj
      rw [hz_eq]
      have hj' : j - (m : ZMod p) ≠ 0 := sub_ne_zero.mpr hj
      have hlt := hA (j - (m : ZMod p)) hj'
      have hL : rootDot p (ZMod.stdAddChar (m : ZMod p) * z') j =
          rootDot p z' (j - (m : ZMod p)) := by
        simpa [sub_add_cancel] using rootDot_mul_stdAddChar p z' (m : ZMod p) (j - (m : ZMod p))
      have hR : rootDot p (ZMod.stdAddChar (m : ZMod p) * z') (m : ZMod p) =
          rootDot p z' 0 := by
        simpa using rootDot_mul_stdAddChar p z' (m : ZMod p) 0
      rw [hL, hR]
      exact hlt
    · right
      refine ⟨(m : ZMod p), ?_⟩
      intro j hj0 hj1
      rw [hz_eq]
      have hj0' : j - (m : ZMod p) ≠ 0 := sub_ne_zero.mpr hj0
      have hj1' : j - (m : ZMod p) ≠ 0 + 1 := by
        intro h; apply hj1; linear_combination h
      have hlt := hB (j - (m : ZMod p)) hj0' hj1'
      have hL : rootDot p (ZMod.stdAddChar (m : ZMod p) * z') j =
          rootDot p z' (j - (m : ZMod p)) := by
        simpa [sub_add_cancel] using rootDot_mul_stdAddChar p z' (m : ZMod p) (j - (m : ZMod p))
      have hR0 : rootDot p (ZMod.stdAddChar (m : ZMod p) * z') (m : ZMod p) =
          rootDot p z' 0 := by
        simpa using rootDot_mul_stdAddChar p z' (m : ZMod p) 0
      have hR1 : rootDot p (ZMod.stdAddChar (m : ZMod p) * z') ((m : ZMod p) + 1) =
          rootDot p z' (0 + 1) := by
        have h := rootDot_mul_stdAddChar p z' (m : ZMod p) (0 + 1)
        have hidx : (0 + 1 : ZMod p) + (m : ZMod p) = (m : ZMod p) + 1 := by ring
        rwa [hidx] at h
      rw [hL, hR0, hR1]
      exact hlt

/-- Equivariant sector index `secIdx p z : ZMod p` for `z != 0` (odd prime `p`). -/
def secIdx (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (z : ℂ) : ZMod p :=
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  if hz : z ≠ 0 then
    Classical.choose (existsUnique_inHalfOpenSector hp hz).1
  else 0

lemma secIdx_spec {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {z : ℂ} (hz : z ≠ 0) :
    letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    InHalfOpenSector p z (secIdx p hp z) := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  unfold secIdx
  rw [dif_pos hz]
  exact (Classical.choose_spec (existsUnique_inHalfOpenSector hp hz).1).1

lemma secIdx_eq_of_inHalfOpenSector {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {z : ℂ} (hz : z ≠ 0) {k : ZMod p}
    (hk : letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩; InHalfOpenSector p z k) :
    secIdx p hp z = k := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  unfold secIdx
  rw [dif_pos hz]
  exact ((Classical.choose_spec (existsUnique_inHalfOpenSector hp hz).1).2 k hk).symm

lemma secIdx_mul_stdAddChar {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {z : ℂ} (hz : z ≠ 0) (a : ZMod p) :
    letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    secIdx p hp (ZMod.stdAddChar a * z) = secIdx p hp z + a := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hstd_ne : ZMod.stdAddChar a ≠ 0 := by
    intro h0
    have hn : ‖ZMod.stdAddChar a‖ = 1 := by rw [ZMod.stdAddChar_apply, Circle.norm_coe]
    rw [h0, norm_zero] at hn; norm_num at hn
  have hmul_ne : ZMod.stdAddChar a * z ≠ 0 := mul_ne_zero hstd_ne hz
  exact secIdx_eq_of_inHalfOpenSector hp hmul_ne
    ((inHalfOpenSector_mul_stdAddChar p z a (secIdx p hp z)).mpr (secIdx_spec hp hz))

lemma secIdx_mem_sectorOpenA {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {k : ZMod p} {z : ℂ}
    (hz : letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩; z ∈ sectorOpenA p k) :
    secIdx p hp z = k := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hne : z ≠ 0 := sectorOpenA_ne_zero hz
  refine secIdx_eq_of_inHalfOpenSector hp hne ⟨fun j => ?_, ?_⟩
  · by_cases hj : j = k
    · subst hj; exact le_rfl
    · exact (hz j hj).le
  · apply hz (k - 1)
    intro h
    exact one_ne_zero (show (1 : ZMod p) = 0 by linear_combination -h)

lemma secIdx_mem_sectorOpenB {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {k : ZMod p} {z : ℂ}
    (hz : letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩; z ∈ sectorOpenB p k) :
    secIdx p hp z = k ∨ secIdx p hp z = k + 1 := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hne : z ≠ 0 := sectorOpenB_ne_zero hp hz
  have hspec := secIdx_spec hp hne
  by_contra hnot
  push_neg at hnot
  exact not_lt.mpr (hspec.1 k) (hz (secIdx p hp z) hnot.1 hnot.2).1

/-! Signed adjacent step `stepD` and odd-`p` local `1`-cochain primitive `betaOdd`. -/

/-- Signed step in `{-1, 0, 1}` between adjacent residues mod `p`. -/
def stepD (p : ℕ) (r0 r1 : ZMod p) : ℤ :=
  if r1 = r0 then 0 else if r1 = r0 + 1 then 1 else if r0 = r1 + 1 then -1 else 0

lemma stepD_translate (p : ℕ) (r0 r1 t : ZMod p) :
    stepD p (r0 + t) (r1 + t) = stepD p r0 r1 := by
  unfold stepD
  have h1 : r1 + t = r0 + t ↔ r1 = r0 := add_left_inj t
  have h2 : r1 + t = r0 + t + 1 ↔ r1 = r0 + 1 := by
    rw [add_right_comm]; exact add_left_inj t
  have h3 : r0 + t = r1 + t + 1 ↔ r0 = r1 + 1 := by
    rw [add_right_comm]; exact add_left_inj t
  simp only [h1, h2, h3]

lemma stepD_cast_adj {p : ℕ} (r0 r1 : ZMod p)
    (hadj : r1 = r0 ∨ r1 = r0 + 1 ∨ r0 = r1 + 1) :
    (stepD p r0 r1 : ZMod p) = r1 - r0 := by
  unfold stepD
  rcases hadj with h | h | h
  · rw [if_pos h]; subst h; simp
  · by_cases h0 : r1 = r0
    · rw [if_pos h0]; subst h0; simp
    · rw [if_neg h0, if_pos h]; subst h; simp
  · by_cases h0 : r1 = r0
    · rw [if_pos h0]; subst h0; simp
    · by_cases h1 : r1 = r0 + 1
      · rw [if_neg h0, if_pos h1]; subst h1; simp
      · rw [if_neg h0, if_neg h1, if_pos h]; subst h; simp

lemma stepD_cocycle_pair {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (k r0 r1 r2 : ZMod p)
    (h0 : r0 = k ∨ r0 = k + 1) (h1 : r1 = k ∨ r1 = k + 1) (h2 : r2 = k ∨ r2 = k + 1) :
    stepD p r0 r1 + stepD p r1 r2 = stepD p r0 r2 := by
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have h1ne0 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hk_ne : k + 1 ≠ k := fun h => h1ne0 (by linear_combination h)
  have hk_ne2 : k ≠ k + 1 + 1 := fun h => h2ne0 (by linear_combination -h)
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    simp [stepD, hk_ne, hk_ne.symm, hk_ne2]

/-- Integer numerator of the odd-`p` local primitive `betaOdd`. -/
def betaNum (p : ℕ) (g0 g1 r0 r1 : ZMod p) : ℤ :=
  ((r1 - g1).val : ℤ) - ((r0 - g0).val : ℤ) + ((g1 - g0).val : ℤ) - stepD p r0 r1

/-- Integer quotient `betaNum / p`. -/
def betaInt (p : ℕ) (g0 g1 r0 r1 : ZMod p) : ℤ :=
  betaNum p g0 g1 r0 r1 / (p : ℤ)

/-- Odd-`p` algebraic primitive value in `ZMod p`. -/
def betaOddVal (p : ℕ) (g0 g1 r0 r1 : ZMod p) : ZMod p :=
  (betaInt p g0 g1 r0 r1 : ZMod p)

lemma betaOddVal_translate (p : ℕ) (g0 g1 r0 r1 t : ZMod p) :
    betaOddVal p (g0 + t) (g1 + t) (r0 + t) (r1 + t) = betaOddVal p g0 g1 r0 r1 := by
  simp only [betaOddVal, betaInt, betaNum, add_sub_add_right_eq_sub, stepD_translate]

lemma mul_betaInt_adj {p : ℕ} [NeZero p] (g0 g1 r0 r1 : ZMod p)
    (hadj : r1 = r0 ∨ r1 = r0 + 1 ∨ r0 = r1 + 1) :
    (p : ℤ) * betaInt p g0 g1 r0 r1 = betaNum p g0 g1 r0 r1 := by
  have hdvd : (p : ℤ) ∣ betaNum p g0 g1 r0 r1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [betaNum, Int.cast_sub, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val,
      stepD_cast_adj r0 r1 hadj]
    ring
  exact Int.mul_ediv_cancel' hdvd

lemma betaOddVal_cobdry_pair {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (k g0 g1 g2 r0 r1 r2 : ZMod p)
    (h0 : r0 = k ∨ r0 = k + 1) (h1 : r1 = k ∨ r1 = k + 1) (h2 : r2 = k ∨ r2 = k + 1) :
    letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    betaOddVal p g1 g2 r1 r2 - betaOddVal p g0 g2 r0 r2 + betaOddVal p g0 g1 r0 r1 =
      carry2 g0 g1 g2 := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hadj : ∀ a b : ZMod p, (a = k ∨ a = k + 1) → (b = k ∨ b = k + 1) →
      b = a ∨ b = a + 1 ∨ a = b + 1 := by
    intro a b ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  have hmul : (p : ℤ) * (betaInt p g1 g2 r1 r2 - betaInt p g0 g2 r0 r2 +
      betaInt p g0 g1 r0 r1 - carryInt p g0 g1 g2) = 0 := by
    simp only [mul_sub, mul_add, mul_betaInt_adj _ _ _ _ (hadj _ _ h1 h2),
      mul_betaInt_adj _ _ _ _ (hadj _ _ h0 h2), mul_betaInt_adj _ _ _ _ (hadj _ _ h0 h1),
      mul_carryInt, betaNum, carryNum]
    have hst := stepD_cocycle_pair hp k r0 r1 r2 h0 h1 h2
    linarith
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hint : betaInt p g1 g2 r1 r2 - betaInt p g0 g2 r0 r2 +
      betaInt p g0 g1 r0 r1 = carryInt p g0 g1 g2 := by
    have h0' := (mul_eq_zero.mp hmul).resolve_left hp0
    linarith
  have hcast := congrArg (fun n : ℤ => (n : ZMod p)) hint
  simpa only [Int.cast_sub, Int.cast_add, betaOddVal, carry2] using hcast

/-- Local `1`-cochain primitive for odd prime `p` on `U = { y | sphereCharProj c b k y != 0 }`. -/
def betaOdd {p α k s d : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (c : ElemAb p α) (b : Fin k) (κ : Fin (d + 1)) :
    DCochain p (ElemAb p α) (TargetSphere p α k s d) 1 :=
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  fun σ =>
    let z0 := sphereCharProj c b κ (σ.2 (stdVertex 0))
    let z1 := sphereCharProj c b κ (σ.2 (stdVertex 1))
    if z0 = 0 ∨ z1 = 0 then 0
    else betaOddVal p (linChar c (σ.1 0)) (linChar c (σ.1 1)) (secIdx p hp z0) (secIdx p hp z1)

lemma betaOdd_inv {p α k s d : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (c : ElemAb p α) (b : Fin k) (κ : Fin (d + 1)) :
    DCochainInv (betaOdd (p := p) (α := α) (k := k) (s := s) (d := d) hp c b κ) := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  intro g σ
  dsimp only [betaOdd, dSimplexShift, singSimplexShift, barTupleShift, ContinuousMap.coe_mk]
  have hstd_ne : ZMod.stdAddChar (linChar c g) ≠ 0 := by
    intro h0
    have hn : ‖ZMod.stdAddChar (linChar c g)‖ = 1 := by rw [ZMod.stdAddChar_apply, Circle.norm_coe]
    rw [h0, norm_zero] at hn; norm_num at hn
  have h0iff : sphereCharProj c b κ (g +ᵥ σ.2 (stdVertex 0)) = 0 ↔
      sphereCharProj c b κ (σ.2 (stdVertex 0)) = 0 := by
    rw [sphereCharProj_vadd, mul_eq_zero]; simp [hstd_ne]
  have h1iff : sphereCharProj c b κ (g +ᵥ σ.2 (stdVertex 1)) = 0 ↔
      sphereCharProj c b κ (σ.2 (stdVertex 1)) = 0 := by
    rw [sphereCharProj_vadd, mul_eq_zero]; simp [hstd_ne]
  by_cases hz : sphereCharProj c b κ (σ.2 (stdVertex 0)) = 0 ∨
      sphereCharProj c b κ (σ.2 (stdVertex 1)) = 0
  · have hzg : sphereCharProj c b κ (g +ᵥ σ.2 (stdVertex 0)) = 0 ∨
        sphereCharProj c b κ (g +ᵥ σ.2 (stdVertex 1)) = 0 := by
      rcases hz with h | h
      · exact Or.inl (h0iff.mpr h)
      · exact Or.inr (h1iff.mpr h)
    rw [if_pos hzg, if_pos hz]
  · have hzg : ¬ (sphereCharProj c b κ (g +ᵥ σ.2 (stdVertex 0)) = 0 ∨
        sphereCharProj c b κ (g +ᵥ σ.2 (stdVertex 1)) = 0) := by
      rintro (h | h)
      · exact hz (Or.inl (h0iff.mp h))
      · exact hz (Or.inr (h1iff.mp h))
    push_neg at hz
    rw [if_neg hzg, if_neg (by push_neg; exact hz)]
    simp only [sphereCharProj_vadd, secIdx_mul_stdAddChar hp hz.1,
      secIdx_mul_stdAddChar hp hz.2, linChar_add]
    rw [add_comm (linChar c g), add_comm (linChar c g)]
    exact betaOddVal_translate p _ _ _ _ (linChar c g)

lemma betaOdd_cobdry_on_arc {p α k s d : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (c : ElemAb p α) (b : Fin k) (κ : Fin (d + 1)) (sec : ZMod p)
    (σ : DSimplex (ElemAb p α) (TargetSphere p α k s d) 2)
    (hS : letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
      (∀ w : StdSimplex 2, sphereCharProj c b κ (σ.2 w) ∈ sectorOpenA p sec) ∨
      (∀ w : StdSimplex 2, sphereCharProj c b κ (σ.2 w) ∈ sectorOpenB p sec)) :
    letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    dCobdry (betaOdd hp c b κ) σ =
      carry2 (linChar c (σ.1 0)) (linChar c (σ.1 1)) (linChar c (σ.1 2)) := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hne_w : ∀ i : Fin 3, sphereCharProj c b κ (σ.2 (stdVertex i)) ≠ 0 := by
    intro i
    rcases hS with hA | hB
    · exact sectorOpenA_ne_zero (hA (stdVertex i))
    · exact sectorOpenB_ne_zero hp (hB (stdVertex i))
  have hsec_w : ∀ i : Fin 3,
      secIdx p hp (sphereCharProj c b κ (σ.2 (stdVertex i))) = sec ∨
      secIdx p hp (sphereCharProj c b κ (σ.2 (stdVertex i))) = sec + 1 := by
    intro i
    rcases hS with hA | hB
    · exact Or.inl (secIdx_mem_sectorOpenA hp (hA (stdVertex i)))
    · exact secIdx_mem_sectorOpenB hp (hB (stdVertex i))
  have hface_v : ∀ (i : Fin 3) (j : Fin 2),
      (singFace i σ.2) (stdVertex j) = σ.2 (stdVertex (i.succAbove j)) := by
    intro i j
    refine congrArg σ.2 (Subtype.ext (funext fun m => ?_))
    change Fin.insertNth (α := fun _ => ℝ) i 0 (Pi.single (M := fun _ : Fin 2 => ℝ) j (1 : ℝ)) m =
      Pi.single (M := fun _ : Fin 3 => ℝ) (i.succAbove j) (1 : ℝ) m
    by_cases hmi : m = i
    · rw [hmi, Fin.insertNth_apply_same, Pi.single_eq_of_ne (Fin.succAbove_ne i j).symm]
    · obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hmi
      rw [Fin.insertNth_apply_succAbove]
      by_cases hxj : x = j
      · subst hxj; simp
      · have hne : i.succAbove x ≠ i.succAbove j := fun h => hxj (Fin.succAbove_right_injective h)
        simp [Pi.single_apply, hxj, hne]
  have h00 : (0 : Fin 3).succAbove (0 : Fin 2) = 1 := by decide
  have h01 : (0 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
  have h10 : (1 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
  have h11 : (1 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
  have h20 : (2 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
  have h21 : (2 : Fin 3).succAbove (1 : Fin 2) = 1 := by decide
  change (∑ i : Fin 3, ((-1 : ZMod p) ^ i.val) * betaOdd hp c b κ (dFace i σ)) = _
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul, neg_one_sq]
  simp only [betaOdd, dFace, barFace, faceTuple, Function.comp_apply, hface_v,
    h00, h01, h10, h11, h20, h21]
  have hnot01 : ¬ (sphereCharProj c b κ (σ.2 (stdVertex 0)) = 0 ∨
      sphereCharProj c b κ (σ.2 (stdVertex 1)) = 0) := by
    push_neg; exact ⟨hne_w 0, hne_w 1⟩
  have hnot02 : ¬ (sphereCharProj c b κ (σ.2 (stdVertex 0)) = 0 ∨
      sphereCharProj c b κ (σ.2 (stdVertex 2)) = 0) := by
    push_neg; exact ⟨hne_w 0, hne_w 2⟩
  have hnot12 : ¬ (sphereCharProj c b κ (σ.2 (stdVertex 1)) = 0 ∨
      sphereCharProj c b κ (σ.2 (stdVertex 2)) = 0) := by
    push_neg; exact ⟨hne_w 1, hne_w 2⟩
  rw [if_neg hnot12, if_neg hnot02, if_neg hnot01]
  have hcob := betaOddVal_cobdry_pair hp sec
    (linChar c (σ.1 0)) (linChar c (σ.1 1)) (linChar c (σ.1 2))
    (secIdx p hp (sphereCharProj c b κ (σ.2 (stdVertex 0))))
    (secIdx p hp (sphereCharProj c b κ (σ.2 (stdVertex 1))))
    (secIdx p hp (sphereCharProj c b κ (σ.2 (stdVertex 2))))
    (hsec_w 0) (hsec_w 1) (hsec_w 2)
  linear_combination hcob

/-! Global unextended fixed cocycle `fixedDCochain` (`v_fix = s_0 cup ds_1 cup ... cup ds_{Q-1}`). -/

/-- Sign indicator `0`-cochain on coordinate `i : Fin (fixedDim k s d)`. -/
def fixedSign0 {p α k s d : ℕ} [Fact p.Prime] (hks : 2 ≤ k + s) (i : Fin (fixedDim k s d)) :
    DCochain p (ElemAb p α) (TargetSphere p α k s d) 0 :=
  fun σ => if 0 < fixedCoord p α k s d hks (σ.2 (stdVertex 0)) i then 1 else 0

lemma fixedSign0_inv {p α k s d : ℕ} [Fact p.Prime] (hks : 2 ≤ k + s)
    (i : Fin (fixedDim k s d)) :
    DCochainInv (fixedSign0 (p := p) (α := α) hks i) := by
  intro g σ
  simp only [fixedSign0, dSimplexShift, singSimplexShift, ContinuousMap.coe_mk, fixedCoord_vadd]

/-- Iterated `dCup` of degree-`1` cochains. -/
def cupDeg1 {p : ℕ} {G X : Type*} [TopologicalSpace X] :
    (m : ℕ) → (Fin m → DCochain p G X 1) → DCochain p G X m
  | 0, _ => fun _ => 1
  | m + 1, f => dCup (by omega : 1 + m = m + 1) (f 0) (cupDeg1 m (fun i => f i.succ))

lemma cupDeg1_inv {p : ℕ} {G X : Type*} [TopologicalSpace X] [AddMonoid G] [AddAction G X]
    [ContinuousConstVAdd G X] :
    ∀ (m : ℕ) (f : Fin m → DCochain p G X 1),
      (∀ i, DCochainInv (f i)) → DCochainInv (cupDeg1 m f)
  | 0, _, _ => fun _ _ => rfl
  | m + 1, f, hf => dCup_inv _ (hf 0) (cupDeg1_inv m (fun i => f i.succ) (fun i => hf i.succ))

lemma cupDeg1_closed {p : ℕ} {G X : Type*} [TopologicalSpace X] :
    ∀ (m : ℕ) (f : Fin m → DCochain p G X 1),
      (∀ i, dCobdry (f i) = 0) → dCobdry (cupDeg1 m f) = 0
  | 0, _, _ => by
      funext σ; simp [dCobdry, cupDeg1, Fin.sum_univ_two]
  | m + 1, f, hf => by
      simp only [cupDeg1]
      rw [dCobdry_dCup, hf 0, cupDeg1_closed m (fun i => f i.succ) (fun i => hf i.succ)]
      funext σ; simp [dCup]

lemma cupDeg1_eval_prod {p : ℕ} {G X : Type*} [TopologicalSpace X]
    (m : ℕ) (f : Fin m → X → ZMod p) (σ : DSimplex G X m) :
    cupDeg1 m (fun i => dCobdry (fun τ : DSimplex G X 0 => f i (τ.2 (stdVertex 0)))) σ =
      ∏ i : Fin m, (f i (σ.2 (stdVertex i.succ)) - f i (σ.2 (stdVertex i.castSucc))) := by
  induction m with
  | zero => simp [cupDeg1]
  | succ m ih =>
    simp only [cupDeg1, dCup]
    rw [Fin.prod_univ_succ]
    congr 1
    · change (∑ i : Fin 2, ((-1 : ZMod p) ^ i.val) *
          f 0 ((dFace i (dFront 1 (by omega) σ)).2 (stdVertex 0))) = _
      rw [Fin.sum_univ_two]
      have h0 : (dFace (0 : Fin 2) (dFront 1 (by omega) σ)).2 (stdVertex 0) =
          σ.2 (stdVertex (0 : Fin (m + 1)).succ) := by
        refine congrArg σ.2 (Subtype.ext (funext fun j => ?_))
        change (stdFrontMap 1 (by omega) (stdFaceMap (0 : Fin 2) (stdVertex 0))).val j =
          (stdVertex (1 : Fin (m + 2))).val j
        simp only [stdFrontMap, stdFaceMap, stdVertex, ContinuousMap.coe_mk, Pi.single_apply]
        by_cases hj : j.val ≤ 1
        · rw [dif_pos hj]
          have hcase : j.val = 0 ∨ j.val = 1 := by omega
          rcases hcase with h0' | h1'
          · have h0'' : (⟨j.val, by omega⟩ : Fin 2) = 0 := Fin.ext h0'
            have hne : j ≠ 1 := fun h => by subst h; simp at h0'
            rw [h0'', Fin.insertNth_apply_same, if_neg hne]
          · have h1'' : (⟨j.val, by omega⟩ : Fin 2) = (0 : Fin 2).succAbove 0 := Fin.ext (by simp [h1'])
            have heq : j = 1 := Fin.ext h1'
            rw [h1'', Fin.insertNth_apply_succAbove]
            simp [Pi.single_apply, heq]
        · rw [dif_neg hj]
          have hne : j ≠ 1 := fun h => hj (by subst h; simp)
          rw [if_neg hne]
      have h1 : (dFace (1 : Fin 2) (dFront 1 (by omega) σ)).2 (stdVertex 0) =
          σ.2 (stdVertex (0 : Fin (m + 1)).castSucc) := by
        refine congrArg σ.2 (Subtype.ext (funext fun j => ?_))
        change (stdFrontMap 1 (by omega) (stdFaceMap (1 : Fin 2) (stdVertex 0))).val j =
          (stdVertex (0 : Fin (m + 2))).val j
        simp only [stdFrontMap, stdFaceMap, stdVertex, ContinuousMap.coe_mk, Pi.single_apply]
        by_cases hj : j.val ≤ 1
        · rw [dif_pos hj]
          have hcase : j.val = 0 ∨ j.val = 1 := by omega
          rcases hcase with h0' | h1'
          · have h0'' : (⟨j.val, by omega⟩ : Fin 2) = (1 : Fin 2).succAbove 0 := Fin.ext (by simp [h0'])
            have heq : j = 0 := Fin.ext h0'
            rw [h0'', Fin.insertNth_apply_succAbove]
            simp [Pi.single_apply, heq]
          · have h1'' : (⟨j.val, by omega⟩ : Fin 2) = 1 := Fin.ext h1'
            have hne : j ≠ 0 := fun h => by subst h; simp at h1'
            rw [h1'', Fin.insertNth_apply_same, if_neg hne]
        · rw [dif_neg hj]
          have hne : j ≠ 0 := fun h => hj (by subst h; simp)
          rw [if_neg hne]
      rw [h0, h1]
      simp [sub_eq_add_neg]
    · rw [ih (fun i => f i.succ) (dBack 1 m (by omega) σ)]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hbk : ∀ t : Fin (m + 1), (dBack 1 m (by omega) σ).2 (stdVertex t) =
          σ.2 (stdVertex t.succ) := by
        intro t
        refine congrArg σ.2 (Subtype.ext (funext fun j => ?_))
        change (stdBackMap 1 m (by omega) (stdVertex t)).val j = (stdVertex t.succ).val j
        simp only [stdBackMap, stdVertex, ContinuousMap.coe_mk, Pi.single_apply]
        by_cases hj : 1 ≤ j.val
        · rw [dif_pos hj]
          have hiff : (⟨j.val - 1, by omega⟩ : Fin (m + 1)) = t ↔ j = t.succ := by
            constructor
            · intro h; ext; have hv := congrArg Fin.val h; dsimp only at hv; simp [Fin.val_succ]; omega
            · intro h; subst h; ext; simp
          simp only [hiff]
        · rw [dif_neg hj]
          have hne : j ≠ t.succ := fun h => hj (by subst h; simp)
          rw [if_neg hne]
      rw [hbk i.succ, hbk i.castSucc]
      rfl

lemma fixedDim_pos {k s d : ℕ} (hks : 2 ≤ k + s) : 0 < fixedDim k s d :=
  Nat.mul_pos (by omega) (Nat.succ_pos d)

/-- Global fixed cocycle `v_fix = s_0 cup ds_1 cup ... cup ds_{Q-1}` (no zero extension!). -/
def fixedDCochain {p α k s d : ℕ} [Fact p.Prime] (hks : 2 ≤ k + s) :
    DCochain p (ElemAb p α) (TargetSphere p α k s d) (fixedDim k s d - 1) :=
  dCup (by omega : 0 + (fixedDim k s d - 1) = fixedDim k s d - 1)
    (fixedSign0 hks ⟨0, fixedDim_pos hks⟩)
    (cupDeg1 (fixedDim k s d - 1) fun j =>
      dCobdry (fixedSign0 hks ⟨j.val + 1, by have := j.isLt; have := fixedDim_pos (d := d) hks; omega⟩))

lemma fixedDCochain_inv {p α k s d : ℕ} [Fact p.Prime] (hks : 2 ≤ k + s) :
    DCochainInv (fixedDCochain (p := p) (α := α) (k := k) (s := s) (d := d) hks) :=
  dCup_inv _ (fixedSign0_inv hks _)
    (cupDeg1_inv _ _ fun _ => dCobdry_inv (fixedSign0_inv hks _))

lemma fixedDCochain_eval_formula {p α k s d : ℕ} [Fact p.Prime] (hks : 2 ≤ k + s)
    (σ : DSimplex (ElemAb p α) (TargetSphere p α k s d) (fixedDim k s d - 1)) :
    fixedDCochain hks σ =
      (if 0 < fixedCoord p α k s d hks (σ.2 (stdVertex 0)) ⟨0, fixedDim_pos hks⟩ then (1 : ZMod p) else 0) *
      ∏ j : Fin (fixedDim k s d - 1),
        ((if 0 < fixedCoord p α k s d hks (σ.2 (stdVertex j.succ))
            ⟨j.val + 1, by have := j.isLt; have := fixedDim_pos (d := d) hks; omega⟩ then (1 : ZMod p) else 0) -
         (if 0 < fixedCoord p α k s d hks (σ.2 (stdVertex j.castSucc))
            ⟨j.val + 1, by have := j.isLt; have := fixedDim_pos (d := d) hks; omega⟩ then (1 : ZMod p) else 0)) := by
  simp only [fixedDCochain, dCup]
  congr 1
  · simp only [fixedSign0]
    have hfr : (dFront 0 (by omega) σ).2 (stdVertex 0) = σ.2 (stdVertex 0) := by
      refine congrArg σ.2 (Subtype.ext (funext fun j => ?_))
      change (stdFrontMap 0 (by omega) (stdVertex 0)).val j = (stdVertex 0).val j
      simp only [stdFrontMap, stdVertex, ContinuousMap.coe_mk, Pi.single_apply]
      by_cases hj : j.val ≤ 0
      · have hj0 : j = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
        subst hj0; simp
      · have hjne : j ≠ 0 := fun h => hj (by subst h; simp)
        rw [dif_neg hj, if_neg hjne]
    rw [hfr]
  · have hbk : dBack 0 (fixedDim k s d - 1) (by omega) σ = σ := by
      apply Prod.ext
      · funext j; simp [dBack, barBack]
      · apply ContinuousMap.ext; intro w
        exact congrArg σ.2 (Subtype.ext (funext fun j => by simp [stdBackMap]))
    rw [hbk]
    exact cupDeg1_eval_prod (fixedDim k s d - 1)
      (fun j y => if 0 < fixedCoord p α k s d hks y
        ⟨j.val + 1, by have := j.isLt; have := fixedDim_pos (d := d) hks; omega⟩ then 1 else 0) σ

lemma fixedDCochain_depends_only_on_sing {p α k s d : ℕ} [Fact p.Prime] (hks : 2 ≤ k + s)
    (t1 t2 : BarTuple (ElemAb p α) (fixedDim k s d - 1))
    (s' : SingSimplex (fixedDim k s d - 1) (TargetSphere p α k s d)) :
    fixedDCochain hks (t1, s') = fixedDCochain hks (t2, s') := by
  rw [fixedDCochain_eval_formula, fixedDCochain_eval_formula]

/-- Open fixed-sign cover sets `V_{i, +}` and `V_{i, -}` on `TargetSphere`. -/
def fixedSignOpen {p α k s d : ℕ} [Fact p.Prime] (hks : 2 ≤ k + s)
    (i : Fin (fixedDim k s d)) (sgn : Bool) : Set (TargetSphere p α k s d) :=
  { y | if sgn then 0 < fixedCoord p α k s d hks y i else fixedCoord p α k s d hks y i < 0 }

lemma isOpen_fixedSignOpen {p α k s d : ℕ} [Fact p.Prime] (hks : 2 ≤ k + s)
    (i : Fin (fixedDim k s d)) (sgn : Bool) :
    IsOpen (fixedSignOpen (p := p) (α := α) hks i sgn) := by
  unfold fixedSignOpen
  have hc : Continuous (fun y => fixedCoord p α k s d hks y i) :=
    (continuous_apply i).comp (continuous_fixedCoord p α k s d hks)
  cases sgn
  · exact isOpen_lt hc continuous_const
  · exact isOpen_lt continuous_const hc

lemma dCobdry_fixedDCochain_on_signOpen {p α k s d : ℕ} [Fact p.Prime] (hks : 2 ≤ k + s)
    (i : Fin (fixedDim k s d)) (sgn : Bool)
    (σ : DSimplex (ElemAb p α) (TargetSphere p α k s d) (fixedDim k s d - 1 + 1))
    (hS : SingSimplexIn (fixedSignOpen hks i sgn) σ.2) :
    dCobdry (fixedDCochain hks) σ = 0 := by
  have hQ : 0 < fixedDim k s d := fixedDim_pos hks
  unfold fixedDCochain
  rw [dCobdry_dCup, cupDeg1_closed _ _ (fun _ => dCobdry_comp _)]
  simp only [Pi.add_apply, Pi.smul_apply, dCup, Pi.zero_apply, mul_zero, smul_zero, add_zero]
  have hprod :
      dCobdry (fixedSign0 hks ⟨0, hQ⟩) (dFront 1 (by omega) σ) *
        cupDeg1 (fixedDim k s d - 1)
          (fun j => dCobdry (fixedSign0 hks ⟨j.val + 1, by omega⟩))
          (dBack 1 (fixedDim k s d - 1) (by omega) σ) =
      cupDeg1 (fixedDim k s d - 1 + 1)
        (fun j => dCobdry (fixedSign0 hks ⟨j.val, by omega⟩)) σ := by
    simp only [cupDeg1, dCup]
    rfl
  rw [hprod]
  have heval := cupDeg1_eval_prod (fixedDim k s d - 1 + 1)
    (fun j y => if 0 < fixedCoord p α k s d hks y ⟨j.val, by omega⟩ then (1 : ZMod p) else 0) σ
  change cupDeg1 (fixedDim k s d - 1 + 1)
    (fun j => dCobdry (fun τ : DSimplex (ElemAb p α) (TargetSphere p α k s d) 0 =>
      if 0 < fixedCoord p α k s d hks (τ.2 (stdVertex 0)) ⟨j.val, by omega⟩ then (1 : ZMod p) else 0)) σ = 0
  rw [heval]
  apply Finset.prod_eq_zero (Finset.mem_univ (⟨i.val, by omega⟩ : Fin (fixedDim k s d - 1 + 1)))
  have h1 := hS ⟨stdVertex (⟨i.val, by omega⟩ : Fin (fixedDim k s d - 1 + 1)).succ, rfl⟩
  have h0 := hS ⟨stdVertex (⟨i.val, by omega⟩ : Fin (fixedDim k s d - 1 + 1)).castSucc, rfl⟩
  cases sgn
  · simp only [fixedSignOpen, Set.mem_setOf_eq, Bool.false_eq_true, ↓reduceIte] at h0 h1
    rw [if_neg (not_lt.mpr h1.le), if_neg (not_lt.mpr h0.le), sub_self]
  · simp only [fixedSignOpen, Set.mem_setOf_eq, ↓reduceIte] at h0 h1
    rw [if_pos h1, if_pos h0, sub_self]


end BlagojevicTverberg
end
