import Conjectures.Liuxiv.SimpleFactorOrbitCentralizer
import Conjectures.Liuxiv.SemisimpleMonodromyTwist
import Conjectures.Liuxiv.SplittingCentralizerReciprocity
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Descent of centralizers through the adjoint quotient

Liu, liuxiv:2612.0205v2, Propositions 2.6, 2.7 and 3.8.
We measure the failure to lift a centralizing element by a quotient of
finite tuples of central elements, not by the full cohomology group.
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
  (SemidirectProduct.map p.π (MonoidHom.id Δ)
    (φ₁ := τ) (φ₂ := υ) (fun δ => MonoidHom.ext (p.compat δ))).comp σ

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

private theorem inCenter (x : M) : p.π x = 1 ↔ x ∈ Subgroup.center M := by
  rw [← p.ker, MonoidHom.mem_ker]

private theorem fixed_le_ker :
    (fixedCenter τ).subgroupOf (dualCentralizer σ) ≤ (centralMap p σ).ker := by
  intro x hx
  apply Subtype.ext
  exact (inCenter p x.val).mpr ((mem_fixedCenter_iff τ _).mp hx).1

theorem centralMap_ker (hr : Function.Surjective (rightHom.comp σ)) :
    (centralMap p σ).ker = (fixedCenter τ).subgroupOf (dualCentralizer σ) := by
  refine le_antisymm ?_ (fixed_le_ker p σ)
  intro x hx
  have hc := (inCenter p x.val).mp (congrArg Subtype.val (MonoidHom.mem_ker.mp hx))
  refine (mem_fixedCenter_iff τ x.val).mpr ⟨hc, ?_⟩
  intro δ
  obtain ⟨w, rfl⟩ := hr δ
  apply mul_left_cancel (a := (σ w).left)
  exact ((mem_dualCentralizer_iff σ _).mp x.property w).symm.trans
    (Subgroup.mem_center_iff.mp hc _).symm

def IsTest {t : ℕ} (f : Fin t → W) : Prop :=
  ∀ x : M, (∀ j, Commute (σ (f j)) (inl x)) → x ∈ dualCentralizer σ

-- The two products have the same right component. Cancelling that component
-- before appealing to faithfulness avoids assuming injectivity on all of M ⋊ Δ.
private theorem recover {B : Type*} [Monoid B] (X : M ⋊[τ] Δ →* B)
    (hX : Function.Injective (X.comp inl)) (a b : M ⋊[τ] Δ)
    (hr : a.right = b.right) (he : X a = X b) : a = b := by
  apply SemidirectProduct.ext _ hr
  apply hX
  have h (u : M ⋊[τ] Δ) : X u * X ((inr u.right)⁻¹) = X (inl u.left) := by
    rw [← map_mul, mul_inv_eq_iff_eq_mul.mpr (inl_left_mul_inr_right u).symm]
  change X (inl a.left) = X (inl b.left)
  rw [← h a, ← h b, he, hr]

theorem exists_test {k : Type*} [Field k] {n : ℕ}
    (X : M ⋊[τ] Δ →* Matrix (Fin n) (Fin n) k)
    (hX : Function.Injective (X.comp inl)) :
    ∃ t ≤ n ^ 2, ∃ f : Fin t → W, IsTest σ f := by
  let S := Set.range (fun w => X (σ w))
  obtain ⟨b, hb, hs, _⟩ := Submodule.exists_fun_fin_finrank_span_eq k S
  choose f hf using (show ∀ i, ∃ w, X (σ w) = b i from hb)
  refine ⟨Module.finrank k (Submodule.span k S), ?_, f, ?_⟩
  · simpa [Module.finrank_matrix, pow_two] using (Submodule.span k S).finrank_le
  intro x hx
  apply (mem_dualCentralizer_commute τ σ x).mpr
  intro w
  apply recover X hX _ _ (by simp)
  rw [map_mul, map_mul]
  have hw : X (σ w) ∈ Submodule.span k (Set.range b) := by
    rw [hs]
    exact Submodule.subset_span ⟨w, rfl⟩
  refine Submodule.span_induction (p := fun y _ => Commute y (X (inl x))) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨j, rfl⟩
    rw [← hf]
    exact (hx j).map X
  · exact Commute.zero_left _
  · exact fun _ _ _ _ h₁ h₂ => h₁.add_left h₂
  · exact fun c _ _ h => h.smul_left c

def defect (x : M) (w : W) : M :=
  (σ w).left * τ (σ w).right x * (σ w).left⁻¹ * x⁻¹

theorem defect_mem (x : M) (hx : p.π x ∈ dualCentralizer (project p σ)) (w : W) :
    defect σ x w ∈ Subgroup.center M := by
  have h := (mem_dualCentralizer_iff _ _).mp hx w
  rw [project_apply] at h
  apply (inCenter p _).mp
  simp only [defect, map_mul, map_inv, p.compat]
  rw [← h, mul_inv_cancel_right, mul_inv_cancel]

variable {t : ℕ} (f : Fin t → W)

private theorem defect_mul (x y : M) (w : W) (hy : defect σ y w ∈ Subgroup.center M) :
    defect σ (x * y) w = defect σ x w * defect σ y w := by
  calc
    _ = defect σ x w * (x * defect σ y w * x⁻¹) := by
      unfold defect
      rw [map_mul]
      group
    _ = _ := by rw [Subgroup.mem_center_iff.mp hy, mul_inv_cancel_right]

private theorem center_defect (z : ↥(Subgroup.center M)) (w : W) :
    defect σ z.val w ∈ Subgroup.center M := by
  have h : τ (σ w).right z.val ∈ Subgroup.center M :=
    (Subgroup.centerCongr (τ (σ w).right) z).property
  unfold defect
  rw [Subgroup.mem_center_iff.mp h, mul_inv_cancel_right]
  exact (Subgroup.center M).mul_mem h ((Subgroup.center M).inv_mem z.property)

def boundary (σ : W →* M ⋊[τ] Δ) (f : Fin t → W) :
    ↥(Subgroup.center M) →* (Fin t → ↥(Subgroup.center M)) :=
  MonoidHom.mk' (fun z j => ⟨defect σ z.val (f j), center_defect σ z (f j)⟩)
    fun _ y => funext fun j => Subtype.ext (defect_mul σ _ _ _ (center_defect σ y (f j)))

theorem boundary_apply (z : ↥(Subgroup.center M)) (j : Fin t) :
    (boundary σ f z j).val = defect σ z.val (f j) := rfl

private theorem splitLift (x y : M) (h : p.π x = p.π y) :
    ∃ z : ↥(Subgroup.center M), y = x * z.val := by
  refine ⟨⟨x⁻¹ * y, (inCenter p _).mp ?_⟩, (mul_inv_cancel_left x y).symm⟩
  rw [map_mul, map_inv, h, inv_mul_cancel]

private noncomputable def liftTuple (a : ↥(dualCentralizer (project p σ))) :
    Fin t → ↥(Subgroup.center M) :=
  fun j => ⟨defect σ (p.onto a.val).choose (f j), defect_mem p σ _
    (by rw [(p.onto a.val).choose_spec]; exact a.property) _⟩

private theorem changeLift (a : ↥(dualCentralizer (project p σ))) (x : M)
    (hx : p.π x = a.val) (z : Fin t → ↥(Subgroup.center M))
    (hz : ∀ j, (z j).val = defect σ x (f j)) :
    (QuotientGroup.mk (liftTuple p σ f a) :
      (Fin t → ↥(Subgroup.center M)) ⧸ (boundary σ f).range) = QuotientGroup.mk z := by
  obtain ⟨u, hu⟩ := splitLift p (p.onto a.val).choose x
    ((p.onto a.val).choose_spec.trans hx.symm)
  apply QuotientGroup.eq.mpr
  refine ⟨u, ?_⟩
  apply (eq_inv_mul_iff_mul_eq).mpr
  funext j
  apply Subtype.ext
  rw [hz, hu, defect_mul σ _ _ _ (center_defect σ u (f j))]
  rfl

noncomputable def obstruction (p : CentralProjection τ υ) (σ : W →* M ⋊[τ] Δ)
    (f : Fin t → W) : ↥(dualCentralizer (project p σ)) →*
      ((Fin t → ↥(Subgroup.center M)) ⧸ (boundary σ f).range) :=
  MonoidHom.mk' (fun a => QuotientGroup.mk (liftTuple p σ f a)) fun a b => by
    rw [← QuotientGroup.mk_mul]
    apply changeLift p σ f (a * b) ((p.onto a.val).choose * (p.onto b.val).choose)
    · rw [map_mul, (p.onto a.val).choose_spec, (p.onto b.val).choose_spec]
      rfl
    · intro j
      exact (defect_mul σ _ _ _ (liftTuple p σ f b j).property).symm

theorem obstruction_apply (a : ↥(dualCentralizer (project p σ))) (x : M)
    (hx : p.π x = a.val) (z : Fin t → ↥(Subgroup.center M))
    (hz : ∀ j, (z j).val = defect σ x (f j)) :
    obstruction p σ f a = QuotientGroup.mk z :=
  changeLift p σ f a x hx z hz

private theorem defect_one (x : M) (w : W) : defect σ x w = 1 ↔ Commute (σ w) (inl x) := by
  unfold defect
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
  constructor
  · intro h
    apply SemidirectProduct.ext
    · simpa only [mul_left, left_inl, right_inl, map_one, MulAut.one_apply] using h
    · simp
  · intro h
    simpa only [mul_left, left_inl, right_inl, map_one, MulAut.one_apply] using
      congrArg SemidirectProduct.left h.eq

theorem exact_obstruction (hf : IsTest σ f) :
    (obstruction p σ f).ker = (centralMap p σ).range := by
  ext a
  rw [MonoidHom.mem_ker]
  constructor
  · intro ha
    obtain ⟨x, hx⟩ := p.onto a.val
    let z : Fin t → ↥(Subgroup.center M) := fun j =>
      ⟨defect σ x (f j), defect_mem p σ x (hx.symm ▸ a.property) _⟩
    rw [obstruction_apply p σ f a x hx z (fun _ => rfl), QuotientGroup.eq_one_iff] at ha
    obtain ⟨u, hu⟩ := ha
    have hc : x * u.val⁻¹ ∈ dualCentralizer σ := by
      apply hf
      intro j
      apply (defect_one σ _ _).mp
      rw [defect_mul σ x u.val⁻¹ _ (center_defect σ u⁻¹ (f j))]
      change (z j).val * (boundary σ f u⁻¹ j).val = 1
      rw [map_inv, hu]
      exact mul_inv_cancel _
    refine ⟨⟨_, hc⟩, Subtype.ext ?_⟩
    change p.π (x * u.val⁻¹) = a.val
    rw [map_mul, map_inv, (inCenter p u.val).mpr u.property, inv_one, mul_one, hx]
  · rintro ⟨x, rfl⟩
    rw [obstruction_apply p σ f _ x.val rfl 1, QuotientGroup.mk_one]
    exact fun j => ((defect_one σ x.val (f j)).mpr
      ((mem_dualCentralizer_commute τ σ _).mp x.property _)).symm

variable (D : Subgroup M)

theorem normal_of_cover (ho : Function.Surjective (p.π.comp D.subtype)) :
    D.Normal := by
  constructor
  intro x hx g
  obtain ⟨y, hy⟩ := ho (p.π g)
  obtain ⟨z, rfl⟩ := splitLift p y.val g hy
  rw [mul_assoc y.val z.val x, ← Subgroup.mem_center_iff.mp z.property x,
    ← mul_assoc, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
  exact D.mul_mem (D.mul_mem y.property hx) (D.inv_mem y.property)

theorem index_dvd (hf : IsTest σ f)
    (hd : ∀ δ x, x ∈ D → τ δ x ∈ D)
    (ho : Function.Surjective (p.π.comp D.subtype))
    : (centralMap p σ).range.index ∣
      Nat.card ↥(D ⊓ Subgroup.center M : Subgroup M) ^ t := by
  let K := D ⊓ Subgroup.center M
  let inc : (Fin t → ↥K) →* (Fin t → ↥(Subgroup.center M)) :=
    MonoidHom.mk' (fun u j => ⟨(u j).val, (u j).property.2⟩) (fun _ _ => rfl)
  let q := (QuotientGroup.mk' (boundary σ f).range).comp inc
  have hn := normal_of_cover p D ho
  have him : (obstruction p σ f).range ≤ q.range := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨x, hx⟩ := ho a.val
    change p.π x.val = a.val at hx
    have hm (j : Fin t) : defect σ x.val (f j) ∈ K := by
      refine ⟨?_, defect_mem p σ _ (hx.symm ▸ a.property) _⟩
      exact D.mul_mem (hn.conj_mem _ (hd _ _ x.property) _) (D.inv_mem x.property)
    let u : Fin t → ↥K := fun j => ⟨_, hm j⟩
    exact ⟨u, (obstruction_apply p σ f a x.val hx (inc u) (fun _ => rfl)).symm⟩
  rw [← exact_obstruction p σ f hf, Subgroup.index_ker]
  refine (Subgroup.card_dvd_of_le him).trans ((Subgroup.card_range_dvd q).trans ?_)
  rw [Nat.card_fun, Nat.card_fin]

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
  have h₁ := Subgroup.index_dvd_of_le (fixed_le_ker p σ)
  rw [Subgroup.index_ker] at h₁
  have h₂ := (index_dvd p σ f D hf hd ho).trans (pow_dvd_pow _ ht)
  have hcard := mul_dvd_mul h₁ h₂
  rw [Subgroup.card_mul_index] at hcard
  refine ⟨Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero ?_ hcard), hcard⟩
  exact mul_ne_zero (Subgroup.index_ne_zero_iff_finite.mpr h) (pow_ne_zero _ Nat.card_pos.ne')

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
  let C := dualCentralizer σ
  let Z := (fixedCenter τ).subgroupOf C
  have hZ : Z ≤ Subgroup.center C := by
    intro z hz
    apply Subgroup.mem_center_iff.mpr
    intro x
    exact Subtype.ext (Subgroup.mem_center_iff.mp ((mem_fixedCenter_iff τ z.val).mp hz).1 x.val)
  let : Z.Normal := Subgroup.normal_of_le_center hZ
  let : Finite (C ⧸ Z) := h
  have ht : IsDivisible (T.subgroupOf C) := by
    intro n hn x hx
    obtain ⟨u, hu, he⟩ := hd n hn x.val hx
    exact ⟨⟨u, hT hu⟩, hu, Subtype.ext he⟩
  have hb := eq_bot_of_isDivisible_of_finite
    (isDivisible_map (QuotientGroup.mk' Z) ht) (by infer_instance)
  have hle : T ≤ fixedCenter τ := by
    intro x hx
    let y : C := ⟨x, hT hx⟩
    have hy : QuotientGroup.mk' Z y ∈ (T.subgroupOf C).map (QuotientGroup.mk' Z) :=
      ⟨y, hx, rfl⟩
    rw [hb, Subgroup.mem_bot] at hy
    exact (QuotientGroup.eq_one_iff (N := Z) y).mp hy
  refine ⟨hle, top_unique ?_⟩
  intro g _
  apply Subgroup.mem_centralizer_iff.mpr
  rintro _ ⟨x, hx, rfl⟩
  exact (Subgroup.mem_center_iff.mp (show inl x ∈ Subgroup.center (M ⋊[τ] Δ) from hle hx) g).symm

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
  · intro h
    apply finiteModCenter_of_finite_project P σ hr
    apply (globalCentralizerEquiv (rightHom.comp σ) acts s₀ (project P σ)
      (fun w => congrArg SemidirectProduct.right (project_apply P σ w)) ht).toEquiv.finite_iff.mpr
    infer_instance

end Liuxiv.AdjointCentralizerDescent

