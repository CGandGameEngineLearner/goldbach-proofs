import Conjectures.Liuxiv.SemisimpleMonodromyTwist
import Conjectures.Liuxiv.SplittingCentralizerReciprocity
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Descent of centralizers through the adjoint quotient

Liu, 2612.0205v2, pp. 16–18 (Propositions 2.6–2.7), 28–29 and 390–391.
The obstruction lives in a quotient of finite tuples of central elements.
Only commutation is tested on the tuple, not generation of the source group.
-/

namespace Liuxiv.AdjointCentralizerDescent

open SemidirectProduct SimpleFactorOrbitCentralizer
open SplittingCentralizerReciprocity SemisimpleMonodromyTwist

variable {W Δ M A : Type*} [Group W] [Group Δ] [Group M] [Group A]

/-- An equivariant quotient by the full center of the source. -/
structure CentralProjection (τ : Δ →* MulAut M) (υ : Δ →* MulAut A) where
  π : M →* A
  onto : Function.Surjective π
  ker : π.ker = Subgroup.center M
  compat : ∀ δ x, π (τ δ x) = υ δ (π x)

variable {τ : Δ →* MulAut M} {υ : Δ →* MulAut A}
    (p : CentralProjection τ υ) (σ : W →* M ⋊[τ] Δ)

def project (p : CentralProjection τ υ) (σ : W →* M ⋊[τ] Δ) : W →* A ⋊[υ] Δ :=
  (SemidirectProduct.map p.π (MonoidHom.id Δ)
    (fun δ => MonoidHom.ext (p.compat δ))).comp σ

theorem project_apply (w : W) :
    project p σ w = ⟨p.π (σ w).left, (σ w).right⟩ := rfl

def centralMap (p : CentralProjection τ υ) (σ : W →* M ⋊[τ] Δ) :
    ↥(dualCentralizer σ) →* ↥(dualCentralizer (project p σ)) where
  toFun x := ⟨p.π x.val, by
    apply (mem_dualCentralizer_iff _ _).mpr
    intro w
    change p.π x.val * p.π (σ w).left = p.π (σ w).left * υ (σ w).right (p.π x.val)
    rw [← p.compat, ← map_mul, ← map_mul, (mem_dualCentralizer_iff σ x.val).mp x.property w]⟩
  map_one' := Subtype.ext p.π.map_one
  map_mul' x y := Subtype.ext (p.π.map_mul x.val y.val)

theorem centralMap_apply (x : ↥(dualCentralizer σ)) :
    (centralMap p σ x).val = p.π x.val := rfl

theorem centralMap_ker (hr : Function.Surjective (rightHom.comp σ)) :
    (centralMap p σ).ker = (fixedCenter τ).subgroupOf (dualCentralizer σ) := by
  ext x
  rw [MonoidHom.mem_ker, Subtype.ext_iff, centralMap_apply, Subgroup.coe_one,
    ← MonoidHom.mem_ker, p.ker, Subgroup.mem_subgroupOf, mem_fixedCenter_iff]
  refine ⟨fun hx => ⟨hx, ?_⟩, And.left⟩
  intro δ
  obtain ⟨w, rfl⟩ := hr δ
  exact mul_left_cancel (((mem_dualCentralizer_iff σ x.val).mp x.property w).symm.trans
    (Subgroup.mem_center_iff.mp hx (σ w).left).symm)

/-- A tuple detecting the whole centralizer, even for infinitely generated W. -/
def IsTest {t : ℕ} (f : Fin t → W) : Prop :=
  ∀ x : M, (∀ j, Commute (σ (f j)) (inl x)) → x ∈ dualCentralizer σ

private theorem conjugate_mul (x : M) (w : W) :
    inl ((σ w).left * τ (σ w).right x * (σ w).left⁻¹) * σ w = σ w * inl x := by
  apply SemidirectProduct.ext
  · simp only [mul_left, left_inl, right_inl, map_one, MulAut.one_apply, inv_mul_cancel_right]
  · simp only [mul_right, right_inl, one_mul, mul_one]

theorem exists_test {k : Type*} [Field k] {n : ℕ}
    (X : M ⋊[τ] Δ →* Matrix (Fin n) (Fin n) k)
    (hX : Function.Injective (X.comp inl)) :
    ∃ t ≤ n ^ 2, ∃ f : Fin t → W, IsTest σ f := by
  let s := Set.range (fun w => X (σ w))
  obtain ⟨b, hb, hspan, _⟩ := Submodule.exists_fun_fin_finrank_span_eq k s
  choose f hf using hb
  refine ⟨Module.finrank k (Submodule.span k s), ?_, f, ?_⟩
  · simpa only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]
      using (Submodule.span k s).finrank_le
  intro x hx
  apply (mem_dualCentralizer_commute τ σ x).mpr
  intro w
  have hmem : X (σ w) ∈ Submodule.span k (Set.range b) := by
    rw [hspan]
    exact Submodule.subset_span (show X (σ w) ∈ s from ⟨w, rfl⟩)
  have hc : Commute (X (σ w)) (X (inl x)) := by
    generalize X (σ w) = Y at hmem ⊢
    induction hmem using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      rw [← hf j]
      exact (hx j).map X
    | zero => exact Commute.zero_left _
    | add _ _ _ _ h₁ h₂ => exact h₁.add_left h₂
    | smul a _ _ h => exact h.smul_left a
  -- Cancel the image of σ w by multiplying by the image of its inverse.
  -- This never requires X to be faithful away from M.
  have he : (σ w).left * τ (σ w).right x * (σ w).left⁻¹ = x := by
    apply hX
    simp only [MonoidHom.comp_apply]
    have h := congrArg X (conjugate_mul σ x w)
    rw [map_mul X, map_mul X (σ w), hc.eq] at h
    simpa only [mul_assoc, ← map_mul X (σ w), mul_inv_cancel, map_one, mul_one] using
      congrArg (fun a => a * X ((σ w)⁻¹)) h
  have h := conjugate_mul σ x w
  rw [he] at h
  exact h.symm

/-- The difference between a lift and its conjugate, in the indicated order. -/
def defect (x : M) (w : W) : M :=
  (σ w).left * τ (σ w).right x * (σ w).left⁻¹ * x⁻¹

theorem defect_mem (x : M) (hx : p.π x ∈ dualCentralizer (project p σ)) (w : W) :
    defect σ x w ∈ Subgroup.center M := by
  rw [← p.ker, MonoidHom.mem_ker]
  have h := (mem_dualCentralizer_iff (project p σ) _).mp hx w
  change p.π x * p.π (σ w).left = p.π (σ w).left * υ (σ w).right (p.π x) at h
  rw [defect, map_mul, map_mul, map_mul, p.compat, ← h, map_inv, map_inv,
    mul_inv_cancel_right, mul_inv_cancel]

private theorem defect_one_iff (x : M) (w : W) :
    defect σ x w = 1 ↔ Commute (σ w) (inl x) := by
  rw [defect, mul_inv_eq_one]
  have h := conjugate_mul σ x w
  constructor
  · intro he
    rw [he] at h
    exact h.symm
  · intro hc
    rw [hc.eq] at h
    exact inl_injective (mul_right_cancel h)

/-- It suffices that the defect of the second factor be central. -/
private theorem defect_mul (x y : M) (w : W) (hy : defect σ y w ∈ Subgroup.center M) :
    defect σ (x * y) w = defect σ x w * defect σ y w := by
  calc
    defect σ (x * y) w = defect σ x w * (x * defect σ y w * x⁻¹) := by
      unfold defect
      rw [map_mul]
      group
    _ = _ := by rw [Subgroup.mem_center_iff.mp hy x, mul_inv_cancel_right]

variable {t : ℕ} (f : Fin t → W)

private theorem central_defect (z : ↥(Subgroup.center M)) (w : W) :
    defect σ z.val w ∈ Subgroup.center M := by
  have h : τ (σ w).right z.val ∈ Subgroup.center M := by
    apply Subgroup.mem_center_iff.mpr
    intro x
    obtain ⟨y, rfl⟩ := (τ (σ w).right).surjective x
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp z.property y]
  rw [defect, Subgroup.mem_center_iff.mp h, mul_inv_cancel_right]
  exact (Subgroup.center M).mul_mem h ((Subgroup.center M).inv_mem z.property)

def boundary (σ : W →* M ⋊[τ] Δ) (f : Fin t → W) :
    ↥(Subgroup.center M) →* (Fin t → ↥(Subgroup.center M)) where
  toFun z j := ⟨defect σ z.val (f j), central_defect σ z (f j)⟩
  map_one' := by
    funext j
    apply Subtype.ext
    change defect σ 1 (f j) = 1
    simp [defect]
  map_mul' x y := funext fun j => Subtype.ext
    (defect_mul σ x.val y.val (f j) (central_defect σ y (f j)))

theorem boundary_apply (z : ↥(Subgroup.center M)) (j : Fin t) :
    (boundary σ f z j).val = defect σ z.val (f j) := rfl

/-- Coordinates of the defect for any lift whose image centralizes. -/
private def coords (x : M) (hx : p.π x ∈ dualCentralizer (project p σ)) :
    Fin t → ↥(Subgroup.center M) :=
  fun j => ⟨defect σ x (f j), defect_mem p σ x hx (f j)⟩

private theorem change_lift (x y : M) (h : p.π x = p.π y) :
    x⁻¹ * y ∈ Subgroup.center M := by
  rw [← p.ker, MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]

private noncomputable def pick (a : ↥(dualCentralizer (project p σ))) : M :=
  (p.onto a.val).choose

private theorem pick_eq (a : ↥(dualCentralizer (project p σ))) :
    p.π (pick p σ a) = a.val := (p.onto a.val).choose_spec

private theorem pick_mem (a : ↥(dualCentralizer (project p σ))) :
    p.π (pick p σ a) ∈ dualCentralizer (project p σ) :=
  (pick_eq p σ a).symm ▸ a.property

private noncomputable def obsClass (a : ↥(dualCentralizer (project p σ))) :
    (Fin t → ↥(Subgroup.center M)) ⧸ (boundary σ f).range :=
  QuotientGroup.mk (coords p σ f (pick p σ a) (pick_mem p σ a))

private theorem obsClass_eq (a : ↥(dualCentralizer (project p σ))) (x : M)
    (hx : p.π x = a.val) (z : Fin t → ↥(Subgroup.center M))
    (hz : ∀ j, (z j).val = defect σ x (f j)) :
    obsClass p σ f a = QuotientGroup.mk z := by
  let y := pick p σ a
  let c : ↥(Subgroup.center M) := ⟨y⁻¹ * x, change_lift p y x ((pick_eq p σ a).trans hx.symm)⟩
  have hy : y * c.val = x := mul_inv_cancel_left y x
  apply QuotientGroup.eq.mpr
  refine ⟨c, ?_⟩
  funext j
  apply Subtype.ext
  change defect σ c.val (f j) = (defect σ y (f j))⁻¹ * (z j).val
  rw [hz, ← hy, defect_mul σ y c.val _ (central_defect σ c _), inv_mul_cancel_left]

/-- The obstruction on the selected tuple. No cocycle condition is imposed on
the target tuples, so this quotient need not be a cohomology group. -/
noncomputable def obstruction (p : CentralProjection τ υ) (σ : W →* M ⋊[τ] Δ)
    (f : Fin t → W) : ↥(dualCentralizer (project p σ)) →*
      ((Fin t → ↥(Subgroup.center M)) ⧸ (boundary σ f).range) :=
  MonoidHom.mk' (obsClass p σ f) (by
    intro a b
    let u := coords p σ f (pick p σ a) (pick_mem p σ a)
    let v := coords p σ f (pick p σ b) (pick_mem p σ b)
    change obsClass p σ f (a * b) = QuotientGroup.mk u * QuotientGroup.mk v
    rw [← QuotientGroup.mk_mul]
    apply obsClass_eq p σ f (a * b) (pick p σ a * pick p σ b)
    · rw [map_mul, pick_eq, pick_eq, Subgroup.coe_mul]
    · intro j
      exact (defect_mul σ _ _ _ (v j).property).symm)

theorem obstruction_apply (a : ↥(dualCentralizer (project p σ))) (x : M)
    (hx : p.π x = a.val) (z : Fin t → ↥(Subgroup.center M))
    (hz : ∀ j, (z j).val = defect σ x (f j)) :
    obstruction p σ f a = QuotientGroup.mk z :=
  obsClass_eq p σ f a x hx z hz

theorem exact_obstruction (hf : IsTest σ f) :
    (obstruction p σ f).ker = (centralMap p σ).range := by
  ext a
  rw [MonoidHom.mem_ker, MonoidHom.mem_range]
  constructor
  · intro ha
    let x := pick p σ a
    have hx : p.π x = a.val := pick_eq p σ a
    let z := coords p σ f x (pick_mem p σ a)
    rw [obstruction_apply p σ f a x hx z (fun _ => rfl), QuotientGroup.eq_one_iff] at ha
    obtain ⟨c, hc⟩ := ha
    have hc' : p.π c.val = 1 := by
      rw [← MonoidHom.mem_ker, p.ker]
      exact c.property
    have hxc : x * c.val⁻¹ ∈ dualCentralizer σ := by
      apply hf
      intro j
      apply (defect_one_iff σ _ _).mp
      have h := defect_mul σ (x * c.val⁻¹) c.val (f j) (central_defect σ c (f j))
      have he : defect σ c.val (f j) = defect σ x (f j) :=
        congrArg Subtype.val (congrFun hc j)
      rw [inv_mul_cancel_right, he] at h
      exact mul_right_cancel (h.symm.trans (one_mul _).symm)
    refine ⟨⟨_, hxc⟩, Subtype.ext ?_⟩
    change p.π (x * c.val⁻¹) = a.val
    rw [map_mul, map_inv, hc', inv_one, mul_one, hx]
  · rintro ⟨x, rfl⟩
    rw [obstruction_apply p σ f _ x.val rfl 1, ← QuotientGroup.mk'_apply, map_one]
    intro j
    exact ((defect_one_iff σ _ _).mpr
      ((mem_dualCentralizer_commute τ σ x.val).mp x.property (f j))).symm

variable (D : Subgroup M)

/-- Every conjugation in M is a conjugation by an element of D. -/
theorem normal_of_cover (ho : Function.Surjective (p.π.comp D.subtype)) :
    D.Normal := by
  constructor
  intro x hx g
  obtain ⟨d, hd⟩ := ho (p.π g)
  have hz := change_lift p d.val g hd
  have he : g * x * g⁻¹ = d.val * x * d.val⁻¹ := by
    have h := Subgroup.mem_center_iff.mp hz x
    calc
      _ = d.val * (d.val⁻¹ * g * x) * g⁻¹ := by group
      _ = _ := by rw [← h]; group
  rw [he]
  exact D.mul_mem (D.mul_mem d.property hx) (D.inv_mem d.property)

/-- Include tuples in D ∩ Z(M) in the ambient tuple group. -/
private def includeTuple (t : ℕ) :
    (Fin t → ↥(D ⊓ Subgroup.center M : Subgroup M)) →*
      (Fin t → ↥(Subgroup.center M)) where
  toFun z j := ⟨(z j).val, (z j).property.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem index_dvd (hf : IsTest σ f)
    (hd : ∀ δ x, x ∈ D → τ δ x ∈ D)
    (ho : Function.Surjective (p.π.comp D.subtype))
    : (centralMap p σ).range.index ∣
      Nat.card ↥(D ⊓ Subgroup.center M : Subgroup M) ^ t := by
  let _ : D.Normal := normal_of_cover p D ho
  let q := (QuotientGroup.mk' (boundary σ f).range).comp (includeTuple D t)
  have hs : (obstruction p σ f).range ≤ q.range := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨d, hda⟩ := ho a.val
    change p.π d.val = a.val at hda
    have hdc : p.π d.val ∈ dualCentralizer (project p σ) := hda.symm ▸ a.property
    have he (w : W) : defect σ d.val w ∈ D := by
      exact D.mul_mem (Subgroup.Normal.conj_mem _ (hd _ _ d.property) _) (D.inv_mem d.property)
    let z : Fin t → ↥(D ⊓ Subgroup.center M : Subgroup M) :=
      fun j => ⟨_, he (f j), defect_mem p σ _ hdc (f j)⟩
    exact ⟨z, (obstruction_apply p σ f a d.val hda (includeTuple D t z) (fun _ => rfl)).symm⟩
  rw [← exact_obstruction p σ f hf, Subgroup.index_ker]
  have h := (Subgroup.card_dvd_of_le hs).trans (Subgroup.card_range_dvd q)
  rwa [Nat.card_fun, Nat.card_fin] at h

/-- For this direction containment of the fixed center in the kernel suffices.
In particular no surjectivity of the right projection is used. -/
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
  let Z := (fixedCenter τ).subgroupOf (dualCentralizer σ)
  let K := D ⊓ Subgroup.center M
  have hle : Z ≤ (centralMap p σ).ker := by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    apply Subtype.ext
    change p.π x.val = 1
    rw [← MonoidHom.mem_ker, p.ker]
    exact ((mem_fixedCenter_iff τ x.val).mp hx).1
  have hcard := Subgroup.index_dvd_of_le hle
  rw [Subgroup.index_ker] at hcard
  obtain ⟨t, ht, f, hf⟩ := exists_test σ X hX
  have hi := (index_dvd p σ f D hf hd ho).trans (pow_dvd_pow _ ht)
  have htot : Nat.card ↥(dualCentralizer (project p σ)) ∣ Z.index * Nat.card K ^ (n ^ 2) := by
    rw [← (centralMap p σ).range.card_mul_index]
    exact Nat.mul_dvd_mul hcard hi
  refine ⟨Nat.finite_of_card_ne_zero ?_, htot⟩
  have hZ : Z.index ≠ 0 := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_ne_zero.mpr ⟨inferInstance, h⟩
  exact ne_zero_of_dvd_ne_zero (mul_ne_zero hZ
    (pow_ne_zero _ (Nat.card_ne_zero.mpr ⟨inferInstance, hk⟩))) htot

theorem finiteModCenter_of_finite_project
    (hr : Function.Surjective (rightHom.comp σ))
    (h : Finite ↥(dualCentralizer (project p σ))) :
    FiniteModCenter τ σ := by
  unfold FiniteModCenter
  apply Nat.finite_of_card_ne_zero
  rw [← Subgroup.index_eq_card, ← centralMap_ker p σ hr, Subgroup.index_ker]
  exact Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩

theorem full_levi (T : Subgroup M) (hT : T ≤ dualCentralizer σ)
    (hd : IsDivisible T) (h : FiniteModCenter τ σ) :
    T ≤ fixedCenter τ ∧
      Subgroup.centralizer ((inl : M →* M ⋊[τ] Δ) '' (T : Set M)) = ⊤ := by
  let Z := (fixedCenter τ).subgroupOf (dualCentralizer σ)
  have hZ : Z ≤ Subgroup.center (dualCentralizer σ) := by
    intro z hz
    have hz' := ((mem_fixedCenter_iff τ z.val).mp hz).1
    exact Subgroup.mem_center_iff.mpr fun x =>
      Subtype.ext (Subgroup.mem_center_iff.mp hz' x.val)
  let _ : Z.Normal := Subgroup.normal_of_le_center hZ
  let q := (QuotientGroup.mk' Z).comp (Subgroup.inclusion hT)
  have htop : IsDivisible (⊤ : Subgroup T) := by
    intro n hn t _
    obtain ⟨u, hu, he⟩ := hd n hn t.val t.property
    exact ⟨⟨u, hu⟩, Subgroup.mem_top _, Subtype.ext he⟩
  let _ : Finite (dualCentralizer σ ⧸ Z) := h
  have he := eq_bot_of_isDivisible_of_finite (isDivisible_map q htop) (by infer_instance)
  have hle : T ≤ fixedCenter τ := by
    intro x hx
    let t : T := ⟨x, hx⟩
    have hq : q t ∈ (⊤ : Subgroup T).map q := ⟨t, Subgroup.mem_top _, rfl⟩
    rw [he, Subgroup.mem_bot] at hq
    exact (QuotientGroup.eq_one_iff (N := Z) (Subgroup.inclusion hT t)).mp hq
  exact ⟨hle, Subgroup.centralizer_eq_top_iff_subset.mpr (Set.image_subset_iff.mpr hle)⟩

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
  · intro h
    exact factor_descent σ D acts s₀ P ht X hX hd ho hk h
  · intro hall
    apply finiteModCenter_of_finite_project P σ hr
    let e := globalCentralizerEquiv (rightHom.comp σ) acts s₀ (project P σ)
      (fun w => congrArg SemidirectProduct.right (project_apply P σ w)) ht
    exact e.toEquiv.finite_iff.mpr (by infer_instance)

end Liuxiv.AdjointCentralizerDescent
