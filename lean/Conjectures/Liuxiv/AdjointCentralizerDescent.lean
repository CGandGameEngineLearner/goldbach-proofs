import Conjectures.Liuxiv.SemisimpleMonodromyTwist
import Conjectures.Liuxiv.SplittingCentralizerReciprocity
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Adjoint descent of parameter centralizers

Liu, 2612.0205v2, pp. 16–18 and 28. The defect is measured on finitely
many elements of the parameter group. Its target is a quotient of a finite
power of the center, with no claim that this quotient is H¹.
-/

namespace Liuxiv.AdjointCentralizerDescent

open SemidirectProduct SimpleFactorOrbitCentralizer
open SplittingCentralizerReciprocity SemisimpleMonodromyTwist

variable {W Δ M A : Type*} [Group W] [Group Δ] [Group M] [Group A]

structure CentralProjection (τ : Δ →* MulAut M) (υ : Δ →* MulAut A) where
  π : M →* A
  onto : Function.Surjective π
  ker : π.ker = Subgroup.center M
  compat : ∀ δ x, π (τ δ x) = υ δ (π x)

variable {τ : Δ →* MulAut M} {υ : Δ →* MulAut A}
    (p : CentralProjection τ υ) (σ : W →* M ⋊[τ] Δ)

def project (p : CentralProjection τ υ) (σ : W →* M ⋊[τ] Δ) : W →* A ⋊[υ] Δ :=
  (SemidirectProduct.map (φ₂ := υ) p.π (MonoidHom.id Δ)
    (fun δ => MonoidHom.ext (p.compat δ))).comp σ

theorem project_apply (w : W) :
    project p σ w = ⟨p.π (σ w).left, (σ w).right⟩ := rfl

def centralMap (p : CentralProjection τ υ) (σ : W →* M ⋊[τ] Δ) :
    ↥(dualCentralizer σ) →* ↥(dualCentralizer (project p σ)) :=
  (p.π.comp (dualCentralizer σ).subtype).codRestrict _ fun x => by
    apply (mem_dualCentralizer_iff _ _).mpr
    intro w
    change p.π x.val * p.π (σ w).left = p.π (σ w).left * υ (σ w).right (p.π x.val)
    rw [← p.compat, ← map_mul, ← map_mul, (mem_dualCentralizer_iff σ _).mp x.property w]

theorem centralMap_apply (x : ↥(dualCentralizer σ)) :
    (centralMap p σ x).val = p.π x.val := rfl

private theorem fixed_le_ker :
    (fixedCenter τ).subgroupOf (dualCentralizer σ) ≤ (centralMap p σ).ker := by
  intro x hx
  apply MonoidHom.mem_ker.mpr
  apply Subtype.ext
  change x.val ∈ p.π.ker
  rw [p.ker]
  exact ((mem_fixedCenter_iff τ _).mp hx).1

theorem centralMap_ker (hr : Function.Surjective (rightHom.comp σ)) :
    (centralMap p σ).ker = (fixedCenter τ).subgroupOf (dualCentralizer σ) := by
  refine le_antisymm ?_ (fixed_le_ker p σ)
  intro x hx
  have hz : x.val ∈ Subgroup.center M := by
    rw [← p.ker]
    exact congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
  apply (mem_fixedCenter_iff τ x.val).mpr
  refine ⟨hz, fun δ => ?_⟩
  obtain ⟨w, rfl⟩ := hr δ
  apply mul_left_cancel (a := (σ w).left)
  exact ((mem_dualCentralizer_iff σ _).mp x.property w).symm.trans
    (Subgroup.mem_center_iff.mp hz _).symm

def IsTest {t : ℕ} (f : Fin t → W) : Prop :=
  ∀ x : M, (∀ j, Commute (σ (f j)) (inl x)) → x ∈ dualCentralizer σ

/-- Matrix commutation is linear. Only the commutator needs to be detected
faithfully, since the two products have equal right coordinates. -/
theorem exists_test {k : Type*} [Field k] {n : ℕ}
    (X : M ⋊[τ] Δ →* Matrix (Fin n) (Fin n) k)
    (hX : Function.Injective (X.comp inl)) :
    ∃ t ≤ n ^ 2, ∃ f : Fin t → W, IsTest σ f := by
  classical
  let v := fun w => X (σ w)
  obtain ⟨ι, a, _, hspan, hlin⟩ := exists_linearIndependent' k v
  let := hlin.finite
  let := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, ?_, a ∘ e.symm, ?_⟩
  · simpa [Module.finrank_matrix, pow_two] using hlin.fintype_card_le_finrank
  intro x hx
  apply (mem_dualCentralizer_commute τ σ _).mpr
  intro w
  have hw : v w ∈ Submodule.span k (Set.range (v ∘ a)) := by
    rw [hspan]
    exact Submodule.subset_span ⟨w, rfl⟩
  have hc : Commute (X (σ w)) (X (inl x)) := by
    refine Submodule.span_induction (p := fun y _ => Commute y (X (inl x)))
      ?_ (Commute.zero_left _) (fun _ _ _ _ h g => h.add_left g)
      (fun c _ _ h => h.smul_left c) hw
    rintro _ ⟨i, rfl⟩
    simpa [v] using (hx (e i)).map X
  let y := σ w * inl x * (σ w)⁻¹
  have hy : inl y.left = y := by
    ext
    · rfl
    · simp [y]
  have he : y.left = x := by
    apply hX
    change X (inl y.left) = X (inl x)
    rw [hy]
    dsimp [y]
    rw [map_mul, map_mul, hc.eq, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  rw [he] at hy
  exact (mul_inv_eq_iff_eq_mul.mp hy.symm)

def defect (x : M) (w : W) : M :=
  (σ w).left * τ (σ w).right x * (σ w).left⁻¹ * x⁻¹

theorem defect_mem (x : M) (hx : p.π x ∈ dualCentralizer (project p σ)) (w : W) :
    defect σ x w ∈ Subgroup.center M := by
  rw [← p.ker, MonoidHom.mem_ker, defect, map_mul, map_mul, map_mul, map_inv, map_inv, p.compat]
  have he := (mem_dualCentralizer_iff _ _).mp hx w
  change p.π x * p.π (σ w).left = p.π (σ w).left * υ (σ w).right (p.π x) at he
  rw [← he, mul_inv_cancel_right, mul_inv_cancel]

private theorem defect_mul (x y : M) (w : W) (hy : defect σ y w ∈ Subgroup.center M) :
    defect σ (x * y) w = defect σ x w * defect σ y w := by
  have h := Subgroup.mem_center_iff.mp hy x
  calc
    _ = defect σ x w * (x * defect σ y w) * x⁻¹ := by
      unfold defect
      rw [map_mul]
      group
    _ = _ := by rw [h]; group

private theorem defect_one (x : M) (w : W) :
    defect σ x w = 1 ↔ x * (σ w).left = (σ w).left * τ (σ w).right x := by
  rw [defect, mul_inv_eq_one, mul_inv_eq_iff_eq_mul, eq_comm]

private theorem center_defect (z : ↥(Subgroup.center M)) (w : W) :
    defect σ z.val w ∈ Subgroup.center M := by
  have ht : τ (σ w).right z.val ∈ Subgroup.center M := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨x, rfl⟩ := (τ (σ w).right).surjective y
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp z.property]
  rw [defect, Subgroup.mem_center_iff.mp ht, mul_inv_cancel_right]
  exact (Subgroup.center M).mul_mem ht ((Subgroup.center M).inv_mem z.property)

variable {t : ℕ} (f : Fin t → W)

def boundary (σ : W →* M ⋊[τ] Δ) (f : Fin t → W) :
    ↥(Subgroup.center M) →* (Fin t → ↥(Subgroup.center M)) where
  toFun z j := ⟨_, center_defect σ z (f j)⟩
  map_one' := by
    funext j
    apply Subtype.ext
    change defect σ 1 (f j) = 1
    simp [defect]
  map_mul' z z' := by
    funext j
    exact Subtype.ext (defect_mul σ z.val z'.val (f j) (center_defect σ z' (f j)))

theorem boundary_apply (z : ↥(Subgroup.center M)) (j : Fin t) :
    (boundary σ f z j).val = defect σ z.val (f j) := rfl

private def coords (x : M) (hx : p.π x ∈ dualCentralizer (project p σ)) :
    Fin t → ↥(Subgroup.center M) :=
  fun j => ⟨_, defect_mem p σ x hx (f j)⟩

private theorem coords_mul {x y : M}
    (hx : p.π x ∈ dualCentralizer (project p σ))
    (hy : p.π y ∈ dualCentralizer (project p σ))
    (h : p.π (x * y) ∈ dualCentralizer (project p σ)) :
    coords p σ f (x * y) h = coords p σ f x hx * coords p σ f y hy := by
  funext j
  exact Subtype.ext (defect_mul σ x y (f j) (defect_mem p σ y hy (f j)))

private theorem lift_eq_mul_center {x y : M} (h : p.π x = p.π y) :
    ∃ z : ↥(Subgroup.center M), x = y * z.val := by
  have hz : y⁻¹ * x ∈ Subgroup.center M := by
    rw [← p.ker, MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
  exact ⟨⟨_, hz⟩, (mul_inv_cancel_left y x).symm⟩

private theorem quotient_coords_eq {x y : M} (h : p.π x = p.π y)
    (hx : p.π x ∈ dualCentralizer (project p σ))
    (hy : p.π y ∈ dualCentralizer (project p σ)) :
    QuotientGroup.mk' (boundary σ f).range (coords p σ f x hx) =
      QuotientGroup.mk' (boundary σ f).range (coords p σ f y hy) := by
  obtain ⟨z, rfl⟩ := lift_eq_mul_center p h
  have hz : p.π z.val ∈ dualCentralizer (project p σ) := by
    have hker : z.val ∈ p.π.ker := by rw [p.ker]; exact z.property
    rw [MonoidHom.mem_ker.mp hker]
    exact (dualCentralizer _).one_mem
  rw [coords_mul p σ f hy hz, map_mul, QuotientGroup.mk'_apply _ (coords p σ f z.val hz), (QuotientGroup.eq_one_iff _).mpr
    (show coords p σ f z.val hz ∈ (boundary σ f).range from ⟨z, rfl⟩), mul_one]

private noncomputable def liftCoords (a : ↥(dualCentralizer (project p σ))) :
    Fin t → ↥(Subgroup.center M) :=
  coords p σ f (p.onto a.val).choose (by rw [(p.onto a.val).choose_spec]; exact a.property)

/-- Lift in M, measure the commutation defect and discard the central coboundary. -/
noncomputable def obstruction (p : CentralProjection τ υ) (σ : W →* M ⋊[τ] Δ)
    (f : Fin t → W) : ↥(dualCentralizer (project p σ)) →*
      ((Fin t → ↥(Subgroup.center M)) ⧸ (boundary σ f).range) where
  toFun a := QuotientGroup.mk' _ (liftCoords p σ f a)
  map_one' := by
    have h1 : p.π 1 ∈ dualCentralizer (project p σ) := by
      rw [map_one]
      exact (dualCentralizer _).one_mem
    unfold liftCoords
    rw [quotient_coords_eq p σ f ((p.onto _).choose_spec.trans (map_one p.π).symm) _ h1]
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨1, rfl⟩
  map_mul' a b := by
    have hm : p.π ((p.onto a.val).choose * (p.onto b.val).choose) = (a * b).val := by
      rw [map_mul, (p.onto a.val).choose_spec, (p.onto b.val).choose_spec]
      rfl
    unfold liftCoords
    rw [quotient_coords_eq p σ f ((p.onto _).choose_spec.trans hm.symm) _
        (by rw [hm]; exact (a * b).property),
      coords_mul p σ f (by rw [(p.onto a.val).choose_spec]; exact a.property)
        (by rw [(p.onto b.val).choose_spec]; exact b.property), map_mul]

theorem obstruction_apply (a : ↥(dualCentralizer (project p σ))) (x : M)
    (hx : p.π x = a.val) (z : Fin t → ↥(Subgroup.center M))
    (hz : ∀ j, (z j).val = defect σ x (f j)) :
    obstruction p σ f a = QuotientGroup.mk z := by
  have h : p.π x ∈ dualCentralizer (project p σ) := by rw [hx]; exact a.property
  have he : z = coords p σ f x h := funext fun j => Subtype.ext (hz j)
  rw [he]
  exact quotient_coords_eq p σ f ((p.onto a.val).choose_spec.trans hx.symm) _ h

theorem exact_obstruction (hf : IsTest σ f) :
    (obstruction p σ f).ker = (centralMap p σ).range := by
  ext a
  obtain ⟨x, hx⟩ := p.onto a.val
  have h : p.π x ∈ dualCentralizer (project p σ) := by rw [hx]; exact a.property
  constructor
  · intro ha
    rw [MonoidHom.mem_ker, obstruction_apply p σ f a x hx (coords p σ f x h)
      (fun _ => rfl), QuotientGroup.eq_one_iff] at ha
    obtain ⟨z, hz⟩ := ha
    have he : boundary σ f z⁻¹ * coords p σ f x h = 1 := by
      rw [map_inv, hz, inv_mul_cancel]
    refine ⟨⟨z.val⁻¹ * x, hf _ ?_⟩, Subtype.ext ?_⟩
    · intro j
      have hj : defect σ (z.val⁻¹ * x) (f j) = 1 := by
        rw [defect_mul σ _ _ _ (defect_mem p σ x h _)]
        exact congrArg Subtype.val (congrFun he j)
      apply SemidirectProduct.ext
      · simpa using ((defect_one σ _ _).mp hj).symm
      · simp
    · have hker : z.val ∈ p.π.ker := by rw [p.ker]; exact z.property
      change p.π (z.val⁻¹ * x) = a.val
      rw [map_mul, map_inv, MonoidHom.mem_ker.mp hker, inv_one, one_mul, hx]
  · rintro ⟨y, rfl⟩
    apply MonoidHom.mem_ker.mpr
    rw [obstruction_apply p σ f _ y.val rfl 1]
    · rfl
    · intro j
      exact ((defect_one σ _ _).mpr ((mem_dualCentralizer_iff σ _).mp y.property _)).symm

variable (D : Subgroup M)

theorem normal_of_cover (ho : Function.Surjective (p.π.comp D.subtype)) :
    D.Normal := by
  constructor
  intro x hx g
  obtain ⟨d, hd⟩ := ho (p.π g)
  obtain ⟨z, rfl⟩ := lift_eq_mul_center p (x := g) (y := d.val) hd.symm
  rw [mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc z.val, ← Subgroup.mem_center_iff.mp z.property]
  simpa [mul_assoc] using D.mul_mem (D.mul_mem d.property hx) (D.inv_mem d.property)

/-- The restriction to D bounds the obstruction by a power of its central kernel. -/
theorem index_dvd (hf : IsTest σ f)
    (hd : ∀ δ x, x ∈ D → τ δ x ∈ D)
    (ho : Function.Surjective (p.π.comp D.subtype))
    : (centralMap p σ).range.index ∣
      Nat.card ↥(D ⊓ Subgroup.center M : Subgroup M) ^ t := by
  have hN := normal_of_cover p D ho
  let K := D ⊓ Subgroup.center M
  let j : ↥K →* ↥(Subgroup.center M) := Subgroup.inclusion inf_le_right
  let J : (Fin t → ↥K) →* (Fin t → ↥(Subgroup.center M)) :=
    { toFun := fun v i => j (v i)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let q := (QuotientGroup.mk' (boundary σ f).range).comp J
  have hr : (obstruction p σ f).range ≤ q.range := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨d, he⟩ := ho a.val
    change p.π d.val = a.val at he
    have hx : p.π d.val ∈ dualCentralizer (project p σ) := by rw [he]; exact a.property
    have hk (w : W) : defect σ d.val w ∈ K :=
      ⟨D.mul_mem (hN.conj_mem _ (hd _ _ d.property) _) (D.inv_mem d.property),
        defect_mem p σ _ hx w⟩
    refine ⟨fun i => ⟨_, hk (f i)⟩, ?_⟩
    exact (obstruction_apply p σ f a d.val he (coords p σ f d.val hx) (fun _ => rfl)).symm
  rw [← exact_obstruction p σ f hf, Subgroup.index_ker]
  apply (Subgroup.card_dvd_of_le hr).trans
  rw [← Subgroup.index_ker]
  simpa [Nat.card_fun, K] using q.ker.index_dvd_card

theorem finite_project_of_finiteModCenter {k : Type*} [Field k] {n : ℕ}
    (X : M ⋊[τ] Δ →* Matrix (Fin n) (Fin n) k)
    (hX : Function.Injective (X.comp inl))
    (hd : ∀ δ x, x ∈ D → τ δ x ∈ D)
    (ho : Function.Surjective (p.π.comp D.subtype))
    (hk : Finite ↥(D ⊓ Subgroup.center M : Subgroup M))
    (h : FiniteModCenter τ σ) :
    Finite ↥(dualCentralizer (project p σ)) ∧
      Nat.card ↥(dualCentralizer (project p σ)) ∣
        ((fixedCenter τ).subgroupOf (dualCentralizer σ)).index *
          Nat.card ↥(D ⊓ Subgroup.center M : Subgroup M) ^ (n ^ 2) := by
  obtain ⟨t, ht, f, hf⟩ := exists_test σ X hX
  have hc : Nat.card ↥(centralMap p σ).range ∣
      ((fixedCenter τ).subgroupOf (dualCentralizer σ)).index := by
    rw [← Subgroup.index_ker]
    exact Subgroup.index_dvd_of_le (fixed_le_ker p σ)
  have hb := Nat.mul_dvd_mul hc ((index_dvd p σ f D hf hd ho).trans
    (pow_dvd_pow _ ht))
  rw [Subgroup.card_mul_index] at hb
  refine ⟨Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero ?_ hb), hb⟩
  exact mul_ne_zero (by unfold FiniteModCenter at h; exact Subgroup.index_ne_zero_of_finite)
    (pow_ne_zero _ Nat.card_pos.ne')

theorem finiteModCenter_of_finite_project
    (hr : Function.Surjective (rightHom.comp σ))
    (h : Finite ↥(dualCentralizer (project p σ))) :
    FiniteModCenter τ σ := by
  unfold FiniteModCenter
  rw [← centralMap_ker p σ hr]
  exact (QuotientGroup.quotientKerEquivRange (centralMap p σ)).toEquiv.finite_iff.mpr
    (by infer_instance)

theorem full_levi (T : Subgroup M) (hT : T ≤ dualCentralizer σ)
    (hd : IsDivisible T) (h : FiniteModCenter τ σ) :
    T ≤ fixedCenter τ ∧
      Subgroup.centralizer ((inl : M →* M ⋊[τ] Δ) '' (T : Set M)) = ⊤ := by
  let j := (Subgroup.subgroupOfEquivOfLe hT).symm
  have hdiv : IsDivisible (T.subgroupOf (dualCentralizer σ)) := by
    intro n hn x hx
    obtain ⟨y, hy, he⟩ := hd n hn x.val hx
    exact ⟨j ⟨y, hy⟩, hy, Subtype.ext he⟩
  have hn : (fixedCenter τ).Normal := by
    unfold fixedCenter
    infer_instance
  let q := QuotientGroup.mk' ((fixedCenter τ).subgroupOf (dualCentralizer σ))
  have : Finite ((dualCentralizer σ) ⧸ (fixedCenter τ).subgroupOf (dualCentralizer σ)) := h
  have hbot := eq_bot_of_isDivisible_of_finite (isDivisible_map q hdiv) (by infer_instance)
  have hle : T ≤ fixedCenter τ := by
    intro x hx
    let y : ↥(dualCentralizer σ) := ⟨x, hT hx⟩
    have hy : q y ∈ (T.subgroupOf (dualCentralizer σ)).map q := ⟨y, hx, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hy
    exact (QuotientGroup.eq_one_iff (N := (fixedCenter τ).subgroupOf (dualCentralizer σ)) y).mp hy
  refine ⟨hle, top_unique ?_⟩
  intro g _
  apply Subgroup.mem_centralizer_iff.mpr
  rintro _ ⟨x, hx, rfl⟩
  exact (Subgroup.mem_center_iff.mp
    (show inl x ∈ Subgroup.center (M ⋊[τ] Δ) from hle hx) g).symm

theorem factor_descent {ι : Type*} {S G : ι → Type*}
    [∀ i, Group (G i)] (acts : ∀ i, FactorPermAction (S i) (G i) Δ)
    (s₀ : ∀ i, S i) (P : CentralProjection τ (globalProductAction acts))
    (ht : ∀ i (s : S i), ∃ w : W, (acts i).σ (σ w).right (s₀ i) = s)
    {k : Type*} [Field k] {n : ℕ} (X : M ⋊[τ] Δ →* Matrix (Fin n) (Fin n) k)
    (hX : Function.Injective (X.comp inl))
    (hd : ∀ δ x, x ∈ D → τ δ x ∈ D)
    (ho : Function.Surjective (P.π.comp D.subtype))
    (hk : Finite ↥(D ⊓ Subgroup.center M : Subgroup M))
    (h : FiniteModCenter τ σ) (i : ι) :
    Finite ↥(dualCentralizer (factorParam (acts i) (rightHom.comp σ) (s₀ i)
      (orbitParam acts (project P σ) i)
      (fun w => congrArg SemidirectProduct.right (project_apply P σ w)))) := by
  exact factorCentralizer_finite_of_global (rightHom.comp σ) acts s₀ (project P σ)
    (fun w => congrArg SemidirectProduct.right (project_apply P σ w)) ht
    (finite_project_of_finiteModCenter P σ D X hX hd ho hk h).1 i

theorem factor_criterion {ι : Type*} [Finite ι] {S G : ι → Type*}
    [∀ i, Group (G i)] (acts : ∀ i, FactorPermAction (S i) (G i) Δ)
    (s₀ : ∀ i, S i) (P : CentralProjection τ (globalProductAction acts))
    (hr : Function.Surjective (rightHom.comp σ))
    (ht : ∀ i (s : S i), ∃ w : W, (acts i).σ (σ w).right (s₀ i) = s)
    {k : Type*} [Field k] {n : ℕ} (X : M ⋊[τ] Δ →* Matrix (Fin n) (Fin n) k)
    (hX : Function.Injective (X.comp inl))
    (hd : ∀ δ x, x ∈ D → τ δ x ∈ D)
    (ho : Function.Surjective (P.π.comp D.subtype))
    (hk : Finite ↥(D ⊓ Subgroup.center M : Subgroup M)) :
    FiniteModCenter τ σ ↔ ∀ i, Finite ↥(dualCentralizer
      (factorParam (acts i) (rightHom.comp σ) (s₀ i)
        (orbitParam acts (project P σ) i)
        (fun w => congrArg SemidirectProduct.right (project_apply P σ w)))) := by
  constructor
  · exact factor_descent σ D acts s₀ P ht X hX hd ho hk
  intro h
  apply finiteModCenter_of_finite_project P σ hr
  exact (globalCentralizerEquiv (rightHom.comp σ) acts s₀ (project P σ)
    (fun w => congrArg SemidirectProduct.right (project_apply P σ w)) ht).toEquiv.finite_iff.mpr
      (by infer_instance)

end Liuxiv.AdjointCentralizerDescent
