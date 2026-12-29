import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Lifting through a central invariant subgroup of a semidirect product

The algebraic step in liuxiv:2612.0205v2, Proposition 21.3, Steps 6–7
(pp. 311–312). A change of lift is controlled by a crossed homomorphism,
and the defect of any set section is a coboundary precisely when the
quotient homomorphism lifts. The section need not preserve the identity.

Centrality is required in the first factor only. Conjugation on the
kernel can still act nontrivially through the second factor. Continuity
and the cohomological vanishing inputs in Claim 21.6 are separate issues.
-/

namespace Liuxiv.CentralSemidirectLift

open SemidirectProduct

variable {G P Δ : Type*} [Group G] [Group P] [Group Δ]

section Crossed

/-- The crossed multiplication rule for the action pulled back along `t`. -/
def IsCrossedHom (φ : Δ →* MulAut P) (t : G →* Δ) (c : G → P) : Prop :=
  ∀ g₁ g₂ : G, c (g₁ * g₂) = c g₁ * φ (t g₁) (c g₂)

lemma IsCrossedHom.map_one {φ : Δ →* MulAut P} {t : G →* Δ} {c : G → P}
    (hc : IsCrossedHom φ t c) : c 1 = 1 := by
  have h := hc 1 1
  rw [one_mul, _root_.map_one t, _root_.map_one φ, MulAut.one_apply] at h
  exact mul_left_cancel ((mul_one (c 1)).trans h).symm

theorem section_crossedHom_mem_ker {Q T : Type*} [Group Q] [Group T]
    (π : Q →* T) (η : T →* Q) (hsec : π.comp η = MonoidHom.id T)
    (σ : G →* Q) (g : G) : σ g * (η (π (σ g)))⁻¹ ∈ π.ker := by
  have h : π (η (π (σ g))) = π (σ g) := DFunLike.congr_fun hsec _
  rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]

theorem section_crossedHom_mul {Q T : Type*} [Group Q] [Group T]
    (π : Q →* T) (η : T →* Q) (σ : G →* Q) (g₁ g₂ : G) :
    σ (g₁ * g₂) * (η (π (σ (g₁ * g₂))))⁻¹ =
      (σ g₁ * (η (π (σ g₁)))⁻¹) *
        (η (π (σ g₁)) * (σ g₂ * (η (π (σ g₂)))⁻¹) * (η (π (σ g₁)))⁻¹) := by
  simp only [map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- Pair a crossed homomorphism with the prescribed second component. -/
def homOfCrossedHom (φ : Δ →* MulAut P) (t : G →* Δ) (c : G → P)
    (hc : IsCrossedHom φ t c) : G →* P ⋊[φ] Δ where
  toFun g := ⟨c g, t g⟩
  map_one' := SemidirectProduct.ext hc.map_one (map_one t)
  map_mul' g h := SemidirectProduct.ext (hc g h) (map_mul t g h)

/-- Homomorphisms over `t` are classified by their first coordinates. -/
def crossedHomEquivSemidirectHom (φ : Δ →* MulAut P) (t : G →* Δ) :
    {c : G → P // IsCrossedHom φ t c} ≃
      {ρ : G →* P ⋊[φ] Δ // rightHom.comp ρ = t} where
  toFun c := ⟨homOfCrossedHom φ t c c.2, MonoidHom.ext fun _ => rfl⟩
  invFun ρ := ⟨fun g => (ρ.1 g).left, by
    intro g h
    have hg : (ρ.1 g).right = t g := DFunLike.congr_fun ρ.2 g
    change (ρ.1 (g * h)).left = _
    rw [map_mul, mul_left, hg]⟩
  left_inv _ := rfl
  right_inv ρ := Subtype.ext (MonoidHom.ext fun g =>
    SemidirectProduct.ext rfl (DFunLike.congr_fun ρ.2 g).symm)

theorem conj_inl_left_eq_coboundary (φ : Δ →* MulAut P) (t : G →* Δ)
    (ρ : G →* P ⋊[φ] Δ) (hρ : rightHom.comp ρ = t) (p : P) (g : G) :
    (inl p * ρ g * (inl p)⁻¹).left = p * (ρ g).left * (φ (t g) p)⁻¹ := by
  have hr : (ρ g).right = t g := DFunLike.congr_fun hρ g
  rw [← map_inv]
  simp [hr]

/-- A conjugacy on the restricted group can be corrected globally without changing the base. -/
theorem vertical_conjugacy_correction {H : Type*} [Group H] (φ : Δ →* MulAut P)
    (ι : H →* G) (ρ : G →* P ⋊[φ] Δ) (ρ_vert : H →* P ⋊[φ] Δ) (p : P)
    (hmatch : ∀ h : H, ρ_vert h = inl p * ρ (ι h) * (inl p)⁻¹) :
    let ρ' : G →* P ⋊[φ] Δ := (MulAut.conj (inl p)).toMonoidHom.comp ρ
    rightHom.comp ρ' = rightHom.comp ρ ∧ ρ'.comp ι = ρ_vert := by
  constructor
  · apply MonoidHom.ext
    intro g
    change (inl p * ρ g * (inl p)⁻¹).right = (ρ g).right
    simp
  · exact MonoidHom.ext fun h => (hmatch h).symm

end Crossed

/-- The subgroup is central in the first factor and stable under the second factor. -/
structure CentralInvariantSubgroup (φ : Δ →* MulAut P) where
  subgroup : Subgroup P
  central : ∀ v ∈ subgroup, ∀ p : P, v * p = p * v
  invariant : ∀ δ : Δ, ∀ v ∈ subgroup, φ δ v ∈ subgroup

instance {φ : Δ →* MulAut P} (S : CentralInvariantSubgroup φ) : S.subgroup.Normal where
  conj_mem v hv p := by
    rw [← S.central v hv p, mul_inv_cancel_right]
    exact hv

private theorem map_subgroup_eq {φ : Δ →* MulAut P} (S : CentralInvariantSubgroup φ)
    (δ : Δ) : S.subgroup.map (φ δ).toMonoidHom = S.subgroup := by
  apply le_antisymm
  · exact Subgroup.map_le_iff_le_comap.mpr fun v hv => S.invariant δ v hv
  · intro v hv
    refine ⟨φ δ⁻¹ v, S.invariant δ⁻¹ v hv, ?_⟩
    change φ δ (φ δ⁻¹ v) = v
    simp

/-- The action restricted to the central subgroup. -/
def centralAction {φ : Δ →* MulAut P} (S : CentralInvariantSubgroup φ) :
    Δ →* MulAut S.subgroup where
  toFun δ := ((φ δ).subgroupMap S.subgroup).trans (MulEquiv.subgroupCongr (map_subgroup_eq S δ))
  map_one' := by
    refine MulEquiv.ext fun v => Subtype.ext ?_
    change φ 1 (v : P) = v
    simp
  map_mul' δ ε := by
    refine MulEquiv.ext fun v => Subtype.ext ?_
    change φ (δ * ε) (v : P) = φ δ (φ ε v)
    rw [map_mul]
    rfl

/-- The action induced on the quotient. -/
def quotAction {φ : Δ →* MulAut P} (S : CentralInvariantSubgroup φ) :
    Δ →* MulAut (P ⧸ S.subgroup) where
  toFun δ := QuotientGroup.congr S.subgroup S.subgroup (φ δ) (map_subgroup_eq S δ)
  map_one' := by
    refine MulEquiv.ext fun q => QuotientGroup.induction_on q fun p => ?_
    change (QuotientGroup.mk (φ 1 p) : P ⧸ S.subgroup) = QuotientGroup.mk p
    simp
  map_mul' δ ε := by
    refine MulEquiv.ext fun q => QuotientGroup.induction_on q fun p => ?_
    change (QuotientGroup.mk (φ (δ * ε) p) : P ⧸ S.subgroup) = QuotientGroup.mk (φ δ (φ ε p))
    rw [map_mul]
    rfl

/-- Project the first factor to its quotient while retaining the second factor. -/
def quotProj {φ : Δ →* MulAut P} (S : CentralInvariantSubgroup φ) :
    P ⋊[φ] Δ →* (P ⧸ S.subgroup) ⋊[quotAction S] Δ :=
  SemidirectProduct.map (QuotientGroup.mk' S.subgroup) (MonoidHom.id Δ)
    (fun _ => MonoidHom.ext fun _ => rfl)

theorem quotProj_surjective {φ : Δ →* MulAut P} (S : CentralInvariantSubgroup φ) :
    Function.Surjective (quotProj S) := by
  intro x
  obtain ⟨p, hp⟩ := QuotientGroup.mk_surjective x.left
  exact ⟨⟨p, x.right⟩, SemidirectProduct.ext hp rfl⟩

theorem quotProj_ker {φ : Δ →* MulAut P} (S : CentralInvariantSubgroup φ) :
    (quotProj S).ker = S.subgroup.map SemidirectProduct.inl := by
  ext x
  rw [MonoidHom.mem_ker, Subgroup.mem_map]
  constructor
  · intro h
    have hl : x.left ∈ S.subgroup :=
      (QuotientGroup.eq_one_iff _).mp (congrArg SemidirectProduct.left h)
    exact ⟨x.left, hl, SemidirectProduct.ext rfl (congrArg SemidirectProduct.right h).symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact SemidirectProduct.ext ((QuotientGroup.eq_one_iff p).mpr hp) rfl

theorem conj_inl_mem_eq_delta_action {φ : Δ →* MulAut P} (S : CentralInvariantSubgroup φ)
    (x : P ⋊[φ] Δ) (v : S.subgroup) :
    x * SemidirectProduct.inl (v : P) * x⁻¹ = SemidirectProduct.inl (φ x.right v) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply SemidirectProduct.ext
  · simpa using (S.central _ (S.invariant x.right v v.property) x.left).symm
  · simp

variable {φ : Δ →* MulAut P} (S : CentralInvariantSubgroup φ)

/-- Embed the kernel without forgetting the group structure on its source. -/
private def incl : S.subgroup →* P ⋊[φ] Δ :=
  inl.comp S.subgroup.subtype

private theorem incl_injective : Function.Injective (incl S) :=
  fun _ _ h => Subtype.ext (congrArg SemidirectProduct.left h)

private theorem quot_incl (a : S.subgroup) : quotProj S (incl S a) = 1 :=
  SemidirectProduct.ext ((QuotientGroup.eq_one_iff _).mpr a.2) rfl

/-- Two elements in one quotient fiber differ by a unique kernel element on the left. -/
private def difference (x y : P ⋊[φ] Δ) (e : quotProj S x = quotProj S y) : S.subgroup :=
  ⟨(x * y⁻¹).left, by
    have h : x * y⁻¹ ∈ (quotProj S).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, e, mul_inv_cancel]
    rw [quotProj_ker] at h
    obtain ⟨v, hv, eq⟩ := h
    rw [← eq]
    exact hv⟩

private theorem difference_mul (x y : P ⋊[φ] Δ) (e : quotProj S x = quotProj S y) :
    incl S (difference S x y e) * y = x := by
  have h : (x * y⁻¹).right = 1 := by
    have hr := congrArg SemidirectProduct.right e
    change x.right = y.right at hr
    rw [mul_right, inv_right, hr, mul_inv_cancel]
  exact (eq_mul_inv_iff_mul_eq.mp (SemidirectProduct.ext rfl h.symm))

/-- Move a kernel factor to the left. This is where the residual action enters. -/
private theorem kernel_product (a b : S.subgroup) (x y : P ⋊[φ] Δ) :
    (incl S a * x) * (incl S b * y) =
      incl S (a * centralAction S x.right b) * (x * y) := by
  have h : x * incl S b = incl S (centralAction S x.right b) * x :=
    mul_inv_eq_iff_eq_mul.mp (conj_inl_mem_eq_delta_action S x b)
  rw [map_mul, mul_assoc, ← mul_assoc x, h, mul_assoc, mul_assoc]

section Obstruction

variable (t : G →* Δ) (ρbar : G →* (P ⧸ S.subgroup) ⋊[quotAction S] Δ)
  (hρbar : rightHom.comp ρbar = t) (s : P ⧸ S.subgroup → P)
  (hs : ∀ x, QuotientGroup.mk (s x) = x)

/-- The raw set-theoretic lift. Its multiplication error is measured below. -/
private def pointLift (g : G) : P ⋊[φ] Δ := ⟨s (ρbar g).left, t g⟩

include hρbar hs in
private theorem quot_pointLift (g : G) :
    quotProj S (pointLift S t ρbar s g) = ρbar g :=
  SemidirectProduct.ext (hs _) (DFunLike.congr_fun hρbar g).symm

/-- The factor on the left by which the product of two lifts differs from
the lift of the product. No normalization of the section is used. -/
def sectionDefect (g₁ g₂ : G) : S.subgroup :=
  difference S (pointLift S t ρbar s g₁ * pointLift S t ρbar s g₂)
    (pointLift S t ρbar s (g₁ * g₂)) (by
      rw [map_mul, quot_pointLift S t ρbar hρbar s hs, quot_pointLift S t ρbar hρbar s hs,
        quot_pointLift S t ρbar hρbar s hs, map_mul])

private theorem defect_mul (g h : G) :
    incl S (sectionDefect S t ρbar hρbar s hs g h) * pointLift S t ρbar s (g * h) =
      pointLift S t ρbar s g * pointLift S t ρbar s h :=
  difference_mul S _ _ _

/-- Associating the product of three pointwise lifts in two ways gives the cocycle law. -/
theorem sectionDefect_cocycle (g₁ g₂ g₃ : G) :
    let ω := sectionDefect S t ρbar hρbar s hs
    ω g₁ g₂ * ω (g₁ * g₂) g₃ =
      centralAction S (t g₁) (ω g₂ g₃) * ω g₁ (g₂ * g₃) := by
  let ω := sectionDefect S t ρbar hρbar s hs
  let L := pointLift S t ρbar s
  have h (g k : G) : incl S (ω g k) * L (g * k) = L g * L k :=
    defect_mul S t ρbar hρbar s hs g k
  have a : incl S (ω g₁ g₂ * ω (g₁ * g₂) g₃) * L ((g₁ * g₂) * g₃) =
      L g₁ * L g₂ * L g₃ := by
    rw [map_mul, mul_assoc, h, ← mul_assoc, h]
  have e : incl S (centralAction S (t g₁) (ω g₂ g₃)) * L g₁ = L g₁ * incl S (ω g₂ g₃) :=
    (mul_inv_eq_iff_eq_mul.mp (conj_inl_mem_eq_delta_action S (L g₁) (ω g₂ g₃))).symm
  have b : incl S (centralAction S (t g₁) (ω g₂ g₃) * ω g₁ (g₂ * g₃)) * L (g₁ * (g₂ * g₃)) =
      L g₁ * (L g₂ * L g₃) := by
    rw [map_mul, mul_assoc, h, ← mul_assoc, e, mul_assoc, h]
  rw [mul_assoc g₁, mul_assoc (L g₁)] at a
  exact incl_injective S (mul_right_cancel (a.trans b.symm))

/-- When the raw lift factors as α times R, the multiplicativity of R is
equivalent to the defect being the coboundary of α. -/
private theorem factor_iff (R : G → P ⋊[φ] Δ) (α : G → S.subgroup)
    (hr : ∀ g, (R g).right = t g)
    (fac : ∀ g, incl S (α g) * R g = pointLift S t ρbar s g) :
    (∀ g h, R (g * h) = R g * R h) ↔
    ∀ g h, sectionDefect S t ρbar hρbar s hs g h =
      α g * centralAction S (t g) (α h) * (α (g * h))⁻¹ := by
  have link (g h : G) :
      incl S (sectionDefect S t ρbar hρbar s hs g h * α (g * h)) * R (g * h) =
        incl S (α g * centralAction S (t g) (α h)) * (R g * R h) := by
    rw [map_mul, mul_assoc, fac, defect_mul, ← fac g, ← fac h, kernel_product, hr]
  constructor
  · intro hR g h
    have e := link g h
    rw [hR] at e
    exact eq_mul_inv_iff_mul_eq.mpr (incl_injective S (mul_right_cancel e))
  · intro hα g h
    have e := link g h
    rw [eq_mul_inv_iff_mul_eq.mp (hα g h)] at e
    exact mul_left_cancel e

/-- The obstruction vanishes exactly when a homomorphic lift exists. -/
theorem exists_lift_iff_coboundary :
    (∃ ρ : G →* P ⋊[φ] Δ, (quotProj S).comp ρ = ρbar) ↔
      ∃ α : G → S.subgroup, ∀ g₁ g₂ : G, sectionDefect S t ρbar hρbar s hs g₁ g₂ =
        α g₁ * centralAction S (t g₁) (α g₂) * (α (g₁ * g₂))⁻¹ := by
  let L := pointLift S t ρbar s
  have proj (g : G) : quotProj S (L g) = ρbar g := quot_pointLift S t ρbar hρbar s hs g
  constructor
  · rintro ⟨ρ, hρ⟩
    have e (g : G) : quotProj S (L g) = quotProj S (ρ g) :=
      (proj g).trans (DFunLike.congr_fun hρ g).symm
    let α (g : G) := difference S (L g) (ρ g) (e g)
    have hr (g : G) : (ρ g).right = t g := by
      have h := congrArg SemidirectProduct.right (e g).symm
      exact h
    refine ⟨α, (factor_iff S t ρbar hρbar s hs ρ α hr ?_).mp (map_mul ρ)⟩
    exact fun g => difference_mul S _ _ (e g)
  · rintro ⟨α, hα⟩
    let R (g : G) := (incl S (α g))⁻¹ * L g
    have hr (g : G) : (R g).right = t g := by
      change (1 : Δ)⁻¹ * t g = _
      rw [inv_one, one_mul]
    have fac (g : G) : incl S (α g) * R g = L g := mul_inv_cancel_left _ _
    have hm := (factor_iff S t ρbar hρbar s hs R α hr fac).mpr hα
    refine ⟨MonoidHom.mk' R hm, MonoidHom.ext fun g => ?_⟩
    change quotProj S ((incl S (α g))⁻¹ * L g) = ρbar g
    rw [map_mul, map_inv, quot_incl, inv_one, one_mul, proj]

end Obstruction

section Twisting

variable (t : G →* Δ)

/-- Left multiplication by a crossed homomorphism into the kernel. -/
def twistLift (ρ : G →* P ⋊[φ] Δ) (hρ : rightHom.comp ρ = t)
    (z : G → S.subgroup) (hz : IsCrossedHom (centralAction S) t z) :
    G →* P ⋊[φ] Δ where
  toFun g := incl S (z g) * ρ g
  map_one' := by rw [hz.map_one, map_one, map_one, mul_one]
  map_mul' g h := by
    have hr : (ρ g).right = t g := DFunLike.congr_fun hρ g
    rw [kernel_product, hr, hz g h, map_mul ρ]

variable (ρbar : G →* (P ⧸ S.subgroup) ⋊[quotAction S] Δ) (hρbar : rightHom.comp ρbar = t)

theorem quotProj_comp_twistLift (ρ : G →* P ⋊[φ] Δ) (hρ : (quotProj S).comp ρ = ρbar)
    (z : G → S.subgroup) (hz : IsCrossedHom (centralAction S) t z) :
    have hρt : rightHom.comp ρ = t := by
      apply MonoidHom.ext
      intro g
      exact (congrArg SemidirectProduct.right (DFunLike.congr_fun hρ g)).trans
        (DFunLike.congr_fun hρbar g)
    (quotProj S).comp (twistLift S t ρ hρt z hz) = ρbar := by
  apply MonoidHom.ext
  intro g
  change quotProj S (incl S (z g) * ρ g) = ρbar g
  rw [map_mul, quot_incl, one_mul]
  exact DFunLike.congr_fun hρ g

include hρbar in
/-- The difference of two lifts over the same quotient is a kernel-valued cocycle. -/
theorem lift_diff_isCrossedHom (ρ₁ ρ₂ : G →* P ⋊[φ] Δ)
    (h₁ : (quotProj S).comp ρ₁ = ρbar) (h₂ : (quotProj S).comp ρ₂ = ρbar) :
    ∃ z : G → S.subgroup, IsCrossedHom (centralAction S) t z ∧
      ∀ g, (ρ₁ g).left = (z g : P) * (ρ₂ g).left := by
  have e (g : G) : quotProj S (ρ₁ g) = quotProj S (ρ₂ g) :=
    DFunLike.congr_fun (h₁.trans h₂.symm) g
  let z (g : G) := difference S (ρ₁ g) (ρ₂ g) (e g)
  have fac (g : G) : incl S (z g) * ρ₂ g = ρ₁ g := difference_mul S _ _ (e g)
  refine ⟨z, ?_, ?_⟩
  · intro g h
    have hr : (ρ₂ g).right = t g :=
      (congrArg SemidirectProduct.right (DFunLike.congr_fun h₂ g)).trans
        (DFunLike.congr_fun hρbar g)
    have hmul := fac (g * h)
    rw [map_mul ρ₂, map_mul ρ₁, ← fac g, ← fac h, kernel_product, hr] at hmul
    exact incl_injective S (mul_right_cancel hmul)
  · intro g
    have h := congrArg SemidirectProduct.left (fac g).symm
    change (ρ₁ g).left = (z g : P) * φ 1 (ρ₂ g).left at h
    rwa [map_one, MulAut.one_apply] at h

end Twisting

end Liuxiv.CentralSemidirectLift
