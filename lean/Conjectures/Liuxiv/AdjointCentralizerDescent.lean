import Conjectures.Liuxiv.SplittingCentralizerReciprocity
import Conjectures.Liuxiv.SemisimpleMonodromyTwist
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Centralizers under the adjoint projection

Liu, liuxiv:2612.0205v2, Propositions 2.6, 2.7(2) and 3.8.
A central quotient can enlarge the parameter centralizer. We use a finite
test for commutation and track the obstruction to lifting a centralizing
element. The finite kernel bound only needs a stable subgroup covering
the quotient. Surjectivity of the splitting coordinate is used separately
for the converse.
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

def project (p : CentralProjection τ υ) (σ : W →* M ⋊[τ] Δ) : W →* A ⋊[υ] Δ
    := (SemidirectProduct.map (φ₁ := τ) (φ₂ := υ) p.π (MonoidHom.id Δ)
      (fun δ => MonoidHom.ext (p.compat δ))).comp σ

theorem project_apply (w : W) :
    project p σ w = ⟨p.π (σ w).left, (σ w).right⟩ := rfl

def centralMap (p : CentralProjection τ υ) (σ : W →* M ⋊[τ] Δ) :
    ↥(dualCentralizer σ) →* ↥(dualCentralizer (project p σ)) :=
  (p.π.comp (dualCentralizer σ).subtype).codRestrict _ fun x => by
    rw [mem_dualCentralizer_iff]
    intro w
    change p.π x.val * p.π (σ w).left = p.π (σ w).left * υ (σ w).right (p.π x.val)
    rw [← p.compat, ← map_mul, ← map_mul]
    exact congrArg p.π ((mem_dualCentralizer_iff σ _).mp x.property w)

theorem centralMap_apply (x : ↥(dualCentralizer σ)) :
    (centralMap p σ x).val = p.π x.val := rfl

theorem centralMap_ker (hr : Function.Surjective (rightHom.comp σ)) :
    (centralMap p σ).ker = (fixedCenter τ).subgroupOf (dualCentralizer σ) := by
  ext x
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_fixedCenter_iff]
  have h : (centralMap p σ) x = 1 ↔ x.val ∈ Subgroup.center M := by
    rw [← p.ker, MonoidHom.mem_ker]
    exact ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
  rw [h]
  refine ⟨fun hc => ⟨hc, ?_⟩, And.left⟩
  intro δ
  obtain ⟨w, rfl⟩ := hr δ
  apply mul_left_cancel (a := (σ w).left)
  exact ((mem_dualCentralizer_iff σ _).mp x.property w).symm.trans
    (Subgroup.mem_center_iff.mp hc _).symm

def IsTest {t : ℕ} (f : Fin t → W) : Prop :=
  ∀ x : M, (∀ j, Commute (σ (f j)) (inl x)) → x ∈ dualCentralizer σ

theorem exists_test {k : Type*} [Field k] {n : ℕ}
    (X : M ⋊[τ] Δ →* Matrix (Fin n) (Fin n) k)
    (hX : Function.Injective (X.comp inl)) :
    ∃ t ≤ n ^ 2, ∃ f : Fin t → W, IsTest σ f := by
  let b : W → Matrix (Fin n) (Fin n) k := fun w => X (σ w)
  obtain ⟨u,hb,hspan,_⟩ := Submodule.exists_fun_fin_finrank_span_eq k (Set.range b)
  choose f hf using hb
  refine ⟨_, ?_, f, ?_⟩
  · apply (Submodule.finrank_le _).trans
    rw [Module.finrank_matrix]
    simp [pow_two]
  intro x hx
  rw [mem_dualCentralizer_commute]
  intro w
  have hw : X (σ w) ∈ Submodule.span k (Set.range u) := by
    rw [hspan]
    exact Submodule.subset_span ⟨w, rfl⟩
  have hc : Commute (X (σ w)) (X (inl x)) := by
    generalize X (σ w) = y at hw ⊢
    induction hw using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [← hf i]
      exact (hx i).map X
    | zero => exact Commute.zero_left _
    | add _ _ _ _ h₁ h₂ => exact h₁.add_left h₂
    | smul c _ _ h => exact h.smul_left c
  let v := σ w * inl x * (σ w)⁻¹
  have hv : inl v.left = v := by
    apply SemidirectProduct.ext
    · rfl
    · simp [v]
  have h : v.left = x := by
    apply hX
    change X (inl v.left) = X (inl x)
    rw [hv]
    dsimp only [v]
    rw [map_mul, map_mul, hc.eq, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  exact mul_inv_eq_iff_eq_mul.mp (show v = inl x from hv.symm.trans (congrArg inl h))

def defect (x : M) (w : W) : M :=
  (σ w).left * τ (σ w).right x * (σ w).left⁻¹ * x⁻¹

theorem defect_mem (x : M) (hx : p.π x ∈ dualCentralizer (project p σ)) (w : W) :
    defect σ x w ∈ Subgroup.center M := by
  rw [← p.ker, MonoidHom.mem_ker]
  have h := (mem_dualCentralizer_iff _ _).mp hx w
  rw [project_apply] at h
  simp only [defect, map_mul, map_inv, p.compat]
  rw [← h, mul_inv_cancel_right, mul_inv_cancel]

private theorem defect_mul (x y : M) (w : W) (h : defect σ y w ∈ Subgroup.center M) :
    defect σ (x * y) w = defect σ x w * defect σ y w := by
  calc
    _ = defect σ x w * (x * defect σ y w * x⁻¹) := by
      simp only [defect, map_mul]
      group
    _ = _ := by rw [Subgroup.mem_center_iff.mp h x, mul_inv_cancel_right]

private theorem defect_one (x : M) (w : W) :
    defect σ x w = 1 ↔ Commute (σ w) (inl x) := by
  rw [defect, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
  constructor
  · intro h
    apply SemidirectProduct.ext
    · simpa only [mul_left, left_inl, right_inl, map_one, MulAut.one_apply] using h
    · simp
  · intro h
    simpa only [mul_left, left_inl, right_inl, map_one, MulAut.one_apply] using
      congrArg SemidirectProduct.left h.eq

variable {t : ℕ} (f : Fin t → W)

private theorem defect_center (z : ↥(Subgroup.center M)) (w : W) :
    defect σ z.val w ∈ Subgroup.center M := by
  have h : τ (σ w).right z.val ∈ Subgroup.center M := by
    exact (le_of_eq (Subgroup.map_center_eq (τ (σ w).right))) ⟨_, z.property, rfl⟩
  rw [defect, Subgroup.mem_center_iff.mp h, mul_inv_cancel_right]
  exact (Subgroup.center M).mul_mem h ((Subgroup.center M).inv_mem z.property)

def boundary (σ : W →* M ⋊[τ] Δ) (f : Fin t → W) :
    ↥(Subgroup.center M) →* (Fin t → ↥(Subgroup.center M)) where
  toFun z j := ⟨_, defect_center σ z (f j)⟩
  map_one' := by
    funext j
    apply Subtype.ext
    change defect σ 1 (f j) = 1
    simp [defect]
  map_mul' x y := by
    funext j
    exact Subtype.ext (defect_mul σ x.val y.val _ (defect_center σ y (f j)))

theorem boundary_apply (z : ↥(Subgroup.center M)) (j : Fin t) :
    (boundary σ f z j).val = defect σ z.val (f j) := rfl

private def coords (x : M) (hx : p.π x ∈ dualCentralizer (project p σ)) :
    Fin t → ↥(Subgroup.center M) := fun i => ⟨_, defect_mem p σ x hx (f i)⟩

private def liftClass (x : M) (hx : p.π x ∈ dualCentralizer (project p σ)) :
    (Fin t → ↥(Subgroup.center M)) ⧸ (boundary σ f).range :=
  QuotientGroup.mk' _ (coords p σ f x hx)

private theorem same_liftClass (x y : M)
    (hx : p.π x ∈ dualCentralizer (project p σ))
    (hy : p.π y ∈ dualCentralizer (project p σ)) (he : p.π x = p.π y) :
    liftClass p σ f x hx = liftClass p σ f y hy := by
  have h : x⁻¹ * y ∈ Subgroup.center M := by
    rw [← p.ker, MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
  apply QuotientGroup.eq.mpr
  refine ⟨⟨_, h⟩, ?_⟩
  funext i
  apply Subtype.ext
  change defect σ (x⁻¹ * y) (f i) = (defect σ x (f i))⁻¹ * defect σ y (f i)
  apply eq_inv_mul_iff_mul_eq.mpr
  rw [← defect_mul σ x _ _ (defect_center σ ⟨_, h⟩ (f i)), mul_inv_cancel_left]

private noncomputable def chosen (a : ↥(dualCentralizer (project p σ))) := (p.onto a.val).choose

private theorem chosen_spec (a : ↥(dualCentralizer (project p σ))) :
    p.π (chosen p σ a) = a.val := (p.onto a.val).choose_spec

private theorem chosen_prop (a : ↥(dualCentralizer (project p σ))) :
    p.π (chosen p σ a) ∈ dualCentralizer (project p σ) :=
  (chosen_spec p σ a).symm ▸ a.property

noncomputable def obstruction (p : CentralProjection τ υ) (σ : W →* M ⋊[τ] Δ)
    (f : Fin t → W) : ↥(dualCentralizer (project p σ)) →*
      ((Fin t → ↥(Subgroup.center M)) ⧸ (boundary σ f).range) where
  toFun a := liftClass p σ f _ (chosen_prop p σ a)
  map_one' := by
    have ho : p.π 1 ∈ dualCentralizer (project p σ) := by simp
    refine (same_liftClass p σ f _ 1 _ ho (by rw [chosen_spec, map_one]; rfl)).trans ?_
    have he : coords p σ f 1 ho = 1 := by
      funext j
      apply Subtype.ext
      change defect σ 1 (f j) = 1
      simp [defect]
    rw [liftClass, he, map_one]
  map_mul' a b := by
    have hm : p.π (chosen p σ a * chosen p σ b) ∈ dualCentralizer (project p σ) := by
      rw [map_mul]
      exact (dualCentralizer _).mul_mem (chosen_prop p σ a) (chosen_prop p σ b)
    refine (same_liftClass p σ f _ _ _ hm (by simp only [chosen_spec, map_mul]; rfl)).trans ?_
    rw [liftClass, liftClass, liftClass, ← map_mul]
    apply congrArg
    funext j
    exact Subtype.ext (defect_mul σ _ _ _ (defect_mem p σ _ (chosen_prop p σ b) (f j)))

theorem obstruction_apply (a : ↥(dualCentralizer (project p σ))) (x : M)
    (hx : p.π x = a.val) (z : Fin t → ↥(Subgroup.center M))
    (hz : ∀ j, (z j).val = defect σ x (f j)) :
    obstruction p σ f a = QuotientGroup.mk z := by
  have h : p.π x ∈ dualCentralizer (project p σ) := hx.symm ▸ a.property
  refine (same_liftClass p σ f _ _ (chosen_prop p σ a) h ((chosen_spec p σ a).trans hx.symm)).trans ?_
  have he : coords p σ f x h = z := funext fun j => Subtype.ext (hz j).symm
  rw [liftClass, he]
  rfl

theorem exact_obstruction (hf : IsTest σ f) :
    (obstruction p σ f).ker = (centralMap p σ).range := by
  ext a
  rw [MonoidHom.mem_ker]
  constructor
  · intro ha
    obtain ⟨z, hz⟩ := (QuotientGroup.eq_one_iff _).mp
      (show QuotientGroup.mk (coords p σ f _ (chosen_prop p σ a)) =
        (1 : (Fin t → ↥(Subgroup.center M)) ⧸ (boundary σ f).range) from ha)
    have ht : chosen p σ a * z.val⁻¹ ∈ dualCentralizer σ := by
      apply hf
      intro i
      rw [← defect_one, defect_mul σ _ z.val⁻¹ _ (defect_center σ z⁻¹ (f i))]
      have hzi := congrArg Subtype.val (congrFun hz i)
      change defect σ z.val (f i) = defect σ (chosen p σ a) (f i) at hzi
      rw [← hzi, ← defect_mul σ z.val z.val⁻¹ _ (defect_center σ z⁻¹ (f i)), mul_inv_cancel]
      simp [defect]
    refine ⟨⟨_, ht⟩, Subtype.ext ?_⟩
    change p.π (chosen p σ a * z.val⁻¹) = a.val
    have h : p.π z.val = 1 := MonoidHom.mem_ker.mp (p.ker.symm ▸ z.property)
    rw [map_mul, map_inv, chosen_spec, h, inv_one, mul_one]
  · rintro ⟨x, rfl⟩
    refine (obstruction_apply p σ f _ x.val rfl 1 ?_).trans rfl
    intro i
    exact ((defect_one σ x.val (f i)).mpr
      ((mem_dualCentralizer_commute τ σ x.val).mp x.property (f i))).symm

variable (D : Subgroup M)

theorem normal_of_cover (ho : Function.Surjective (p.π.comp D.subtype)) :
    D.Normal := by
  constructor
  intro x hx g
  obtain ⟨d, hd⟩ := ho (p.π g)
  change p.π d.val = p.π g at hd
  have hz : d.val⁻¹ * g ∈ Subgroup.center M := by
    rw [← p.ker, MonoidHom.mem_ker, map_mul, map_inv, hd, inv_mul_cancel]
  have he := Subgroup.mem_center_iff.mp hz x
  have h : g * x * g⁻¹ = d.val * x * d.val⁻¹ := by
    calc
      _ = d.val * ((d.val⁻¹ * g) * x) * g⁻¹ := by group
      _ = _ := by rw [← he]; group
  rw [h]
  exact D.mul_mem (D.mul_mem d.property hx) (D.inv_mem d.property)

private def kernelWord :
    (Fin t → ↥(D ⊓ Subgroup.center M : Subgroup M)) →* (Fin t → ↥(Subgroup.center M)) where
  toFun x i := ⟨(x i).val, (x i).property.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem index_dvd (hf : IsTest σ f)
    (hd : ∀ δ x, x ∈ D → τ δ x ∈ D)
    (ho : Function.Surjective (p.π.comp D.subtype))
    : (centralMap p σ).range.index ∣
      Nat.card ↥(D ⊓ Subgroup.center M : Subgroup M) ^ t := by
  let q := (QuotientGroup.mk' (boundary σ f).range).comp (kernelWord (t := t) D)
  have he : (obstruction p σ f).range ≤ q.range := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨x,hx⟩ := ho a.val
    change p.π x.val = a.val at hx
    have ha : p.π x.val ∈ dualCentralizer (project p σ) := hx.symm ▸ a.property
    have hm (w : W) : defect σ x.val w ∈ D := by
      exact D.mul_mem ((normal_of_cover p D ho).conj_mem _ (hd _ _ x.property) _) (D.inv_mem x.property)
    let y : Fin t → ↥(D ⊓ Subgroup.center M : Subgroup M) :=
      fun i => ⟨_, hm (f i), defect_mem p σ x.val ha (f i)⟩
    exact ⟨y, (obstruction_apply p σ f a _ hx (kernelWord D y) (fun _ => rfl)).symm⟩
  rw [← exact_obstruction p σ f hf, Subgroup.index_ker]
  refine (Subgroup.card_dvd_of_le he).trans ?_
  rw [← Subgroup.index_ker]
  simpa only [Nat.card_fun, Nat.card_fin] using q.ker.index_dvd_card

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
  have hker : (fixedCenter τ).subgroupOf (dualCentralizer σ) ≤ (centralMap p σ).ker := by
    intro z hz
    rw [MonoidHom.mem_ker]
    apply Subtype.ext
    change p.π z.val = 1
    rw [← MonoidHom.mem_ker, p.ker]
    exact ((mem_fixedCenter_iff τ _).mp hz).1
  have he := Subgroup.index_dvd_of_le hker
  rw [Subgroup.index_ker] at he
  have hm := mul_dvd_mul he ((index_dvd p σ f D hf hd ho).trans (pow_dvd_pow _ ht))
  rw [Subgroup.card_mul_index] at hm
  refine ⟨(Nat.card_pos_iff.mp (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero ?_ hm))).2, hm⟩
  exact mul_ne_zero (Subgroup.index_ne_zero_iff_finite.mpr h)
    (pow_ne_zero _ (Nat.card_pos_iff.mpr ⟨inferInstance, hk⟩).ne')

theorem finiteModCenter_of_finite_project
    (hr : Function.Surjective (rightHom.comp σ))
    (h : Finite ↥(dualCentralizer (project p σ))) :
    FiniteModCenter τ σ := by
  apply Subgroup.index_ne_zero_iff_finite.mp
  rw [← centralMap_ker p σ hr, Subgroup.index_ker]
  exact Nat.card_pos.ne'

theorem full_levi (T : Subgroup M) (hT : T ≤ dualCentralizer σ)
    (hd : IsDivisible T) (h : FiniteModCenter τ σ) :
    T ≤ fixedCenter τ ∧
      Subgroup.centralizer ((inl : M →* M ⋊[τ] Δ) '' (T : Set M)) = ⊤ := by
  let H := (fixedCenter τ).subgroupOf (dualCentralizer σ)
  have hc : H ≤ Subgroup.center ↥(dualCentralizer σ) := by
    intro z hz
    rw [Subgroup.mem_center_iff]
    intro x
    exact Subtype.ext (Subgroup.mem_center_iff.mp ((mem_fixedCenter_iff τ _).mp hz).1 x.val)
  let : H.Normal := Subgroup.normal_of_le_center hc
  let : Finite (↥(dualCentralizer σ) ⧸ H) := h
  have hdiv : IsDivisible (T.subgroupOf (dualCentralizer σ)) := by
    intro n hn t ht
    obtain ⟨u, hu, he⟩ := hd n hn t.val ht
    exact ⟨⟨u, hT hu⟩, hu, Subtype.ext he⟩
  have hle : T ≤ fixedCenter τ := by
    intro x hx
    have hy := (Subgroup.map_eq_bot_iff _).mp (eq_bot_of_isDivisible_of_finite
      (isDivisible_map (QuotientGroup.mk' H) hdiv) (by infer_instance))
    have hz := hy (show (⟨x, hT hx⟩ : ↥(dualCentralizer σ)) ∈
      T.subgroupOf (dualCentralizer σ) from hx)
    exact (QuotientGroup.eq_one_iff (N := H) (⟨x, hT hx⟩ : ↥(dualCentralizer σ))).mp hz
  refine ⟨hle, top_unique ?_⟩
  intro y _
  rw [Subgroup.mem_centralizer_iff]
  rintro _ ⟨x,hx,rfl⟩
  exact (Subgroup.mem_center_iff.mp
    (show (inl x : M ⋊[τ] Δ) ∈ Subgroup.center _ from hle hx) y).symm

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
    (fun w => rfl) ht (finite_project_of_finiteModCenter P σ D X hX hd ho hk h).1 i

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
  refine ⟨factor_descent σ D acts s₀ P ht X hX hd ho hk, ?_⟩
  intro h
  apply finiteModCenter_of_finite_project P σ hr
  apply (globalCentralizerEquiv (rightHom.comp σ) acts s₀ (project P σ)
    (fun _ => rfl) ht).toEquiv.finite_iff.mpr
  exact @Pi.finite _ _ _ h

end Liuxiv.AdjointCentralizerDescent
